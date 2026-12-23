import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.EndBand
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.SeparatedFamily
import Mathlib.Topology.Order.IntermediateValue

/-!
# Product ends straightened along the collars

An embedding with product ends is carried to one which is straight along the collars, through
embeddings with product ends and the same ends: first the time is moved to the collar coordinate,
the product lines keeping their images; then the position is read ever closer to the boundary, the
collar germ being contracted.

## Main results

* `Canon.Bordism.IsProductEnded.exists_family_isStraight`.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

open Canon.Manifold

variable {d : ℕ} {M N Z : ClosedManifold d} {W : UnorientedBordism M N}

/-- The time part of the schedule: from `0` at `0` to `1` from one half on. -/
def timePhase (t : ℝ) : ℝ := Real.smoothTransition (2 * t)

/-- The position part of the schedule: `1` up to one half, `0` from `1` on. -/
def positionPhase (t : ℝ) : ℝ := 1 - Real.smoothTransition (2 * t - 1)

/-- The phase of the time is smooth. -/
theorem contDiff_timePhase : ContDiff ℝ ∞ timePhase :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

/-- The phase of the position is smooth. -/
theorem contDiff_positionPhase : ContDiff ℝ ∞ positionPhase :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

/-- The phase of the time lies in the unit interval. -/
theorem timePhase_mem (t : ℝ) : timePhase t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The phase of the position lies in the unit interval. -/
theorem positionPhase_mem (t : ℝ) : positionPhase t ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

/-- The phase of the position is `1` until `1 / 2`. -/
theorem positionPhase_eq_one {t : ℝ} (h : t ≤ 1 / 2) : positionPhase t = 1 := by
  rw [positionPhase, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

/-- The phase of the time is `1` from `1 / 2` on. -/
theorem timePhase_eq_one {t : ℝ} (h : 1 / 2 ≤ t) : timePhase t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- At every moment one of the two phases is `1`. -/
theorem positionPhase_eq_one_or (t : ℝ) : positionPhase t = 1 ∨ timePhase t = 1 :=
  (le_total t (1 / 2)).imp positionPhase_eq_one timePhase_eq_one

variable (R : ℕ) (c : Z.Collar → W.carrier) (ι : W.carrier → (ℕ → ℝ) × ℝ) (b σ δ : ℝ)

/-- What straightening adds in a collar. -/
def endShift (t : ℝ) (p : Z.Collar) : (Fin R → ℝ) × ℝ :=
  ((truncate R (ι (c (collarSqueeze (positionPhase t) p)))).1 - (truncate R (ι (c p))).1,
    timePhase t * endCutoff (halfLineCoord p.2 / δ) *
      (b + σ * halfLineCoord p.2 - (ι (c p)).2))

variable {R c ι b σ δ} {η : ℝ}

/-- From the distance `1 / 2` on the shift of an end vanishes. -/
theorem endShift_eq_zero (hδ : 0 < δ) (hδ1 : δ ≤ 1) {t : ℝ} {p : Z.Collar}
    (h : 1 / 2 ≤ halfLineCoord p.2) : endShift R c ι b σ δ t p = 0 := by
  rw [endShift, collarSqueeze_of_ge h, endCutoff_eq_zero ((le_div_iff₀ hδ).2 (by linarith))]
  simp

/-- The shift of an end is smooth in the moment and the point together. -/
theorem contMDiff_endShift (hi : IsImmersedIn W R ι)
    (hc : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ c) :
    ContMDiff (𝓘(ℝ, ℝ).prod (collarModel d)) 𝓘(ℝ, (Fin R → ℝ) × ℝ) ∞
      fun q : ℝ × Z.Collar ↦ endShift R c ι b σ δ q.1 q.2 := by
  have hf : ContMDiff (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) ∞ fun p ↦ truncate R (ι (c p)) :=
    hi.contMDiff.comp hc.contMDiff
  have hsub : ContDiff ℝ ∞ fun x : (Fin R → ℝ) × (Fin R → ℝ) ↦ x.1 - x.2 :=
    contDiff_fst.sub contDiff_snd
  have hA : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ ↦
      timePhase x.1 * endCutoff (x.2.1 / δ) * (b + σ * x.2.1 - x.2.2) :=
    ((contDiff_timePhase.comp contDiff_fst).mul (contDiff_endCutoff.comp
      ((contDiff_fst.comp contDiff_snd).div_const δ))).mul
      ((contDiff_const.add (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).sub
        (contDiff_snd.comp contDiff_snd))
  exact (hsub.contMDiff.comp
      ((contDiff_fst.contMDiff.comp (hf.comp
        (contMDiff_collarSqueeze contDiff_positionPhase positionPhase_mem))).prodMk_space
      (contDiff_fst.contMDiff.comp (hf.comp contMDiff_snd)))).prodMk_space
    (hA.contMDiff.comp (contMDiff_fst.prodMk_space
      ((contMDiff_halfLineCoord.comp (contMDiff_snd.comp contMDiff_snd)).prodMk_space
        (contDiff_snd.contMDiff.comp (hf.comp contMDiff_snd)))))

variable {e : Z.carrier → ℕ → ℝ} {G : ℝ × W.carrier → (Fin R → ℝ) × ℝ}

/-- Near the boundary the straightened family is the straightening of the end. -/
theorem eq_straightening (hG : ∀ t p, G (t, c p) = truncate R (ι (c p)) + endShift R c ι b σ δ t p)
    (hδ : 0 < δ) (t : ℝ) {p : Z.Collar} (hp : halfLineCoord p.2 ≤ δ / 4) :
    G (t, c p) = IsEnd.straightening R c ι b σ (positionPhase t) (timePhase t) p := by
  rw [hG, endShift, IsEnd.straightening, endCutoff_eq_one ((div_le_iff₀ hδ).2 (by linarith))]
  refine Prod.ext ?_ ?_
  · simp
  · simp [truncate]
    ring

variable (hend : IsEnd W c e b σ η ι)
  (hG : ∀ t p, G (t, c p) = truncate R (ι (c p)) + endShift R c ι b σ δ t p)
include hend hG

/-- At the end the straightened family is the given one. -/
theorem apply_zero_of_eq (hδ : 0 < δ) (t : ℝ) (z : Z.carrier) :
    G (t, c (z, 0)) = truncate R (e z, b) := by
  rw [eq_straightening hG hδ t (by simp; positivity), IsEnd.straightening,
    collarSqueeze_of_le (by simp),
    show ((z, halfLineMk (positionPhase t * halfLineCoord (0 : EuclideanHalfSpace 1))) : Z.Collar) =
      (z, 0) from Prod.ext rfl (halfLineCoord_injective (by simp)), hend.apply_zero]
  refine Prod.ext rfl ?_
  simp [truncate]
  ring

/-- A straightened family has injective differential at the points of the end. -/
theorem injective_mfderiv_of_eq (hi : IsImmersedIn W R ι) (hδ : 0 < δ)
    (hGs : ContMDiff (𝓘(ℝ, ℝ).prod (collarModel d)) 𝓘(ℝ, (Fin R → ℝ) × ℝ) ∞ G) (t : ℝ)
    (z : Z.carrier) :
    Injective (mfderiv (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) (fun w ↦ G (t, w)) (c (z, 0))) := by
  have hGt : ContMDiff (collarModel d) 𝓘(ℝ, (Fin R → ℝ) × ℝ) ∞ fun w ↦ G (t, w) :=
    hGs.comp (contMDiff_const.prodMk contMDiff_id)
  refine (injective_mfderiv_comp_iff (hend.isLocalDiffeomorph (z, 0))
    ((hGt _).mdifferentiableAt (by simp))).1 ?_
  have hev : ((fun w ↦ G (t, w)) ∘ c) =ᶠ[𝓝 ((z, 0) : Z.Collar)]
      IsEnd.straightening R c ι b σ (positionPhase t) (timePhase t) := by
    filter_upwards [(isOpen_Iio.preimage (continuous_halfLineCoord.comp continuous_snd)).mem_nhds
      (show ((z, 0) : Z.Collar) ∈ (fun p : Z.Collar ↦ halfLineCoord p.2) ⁻¹' Iio (δ / 4) by
        simp [hδ])] with p hp
    exact eq_straightening hG hδ t (le_of_lt hp)
  rw [hev.mfderiv_eq]
  exact hend.injective_mfderiv_straightening hi (positionPhase_mem t) (timePhase_mem t)
    (positionPhase_eq_one_or t) z

/-- The straightened family has product ends: below some width `ε` it is the straightened end, and
its image there is the whole product. -/
theorem exists_product_of_eq (hi : IsImmersedIn W R ι) (hι : Injective ι) (hη : 0 < η)
    (hδ : 0 < δ) (hGc : Continuous G) {δ' : ℝ} (hδ' : 0 < δ') (hδ'δ : δ' ≤ δ / 4)
    (hδ'1 : δ' ≤ 1 / 4) (hη' : ∀ p, halfLineCoord p.2 ≤ δ' → σ * ((ι (c p)).2 - b) < η)
    (hpos : ∀ t w, positionPhase t = 1 → (G (t, w)).1 = (truncate R (ι w)).1)
    (hnn : ∀ t, ∀ w, 0 ≤ σ * ((G (t, w)).2 - b) ∧
      (σ * ((G (t, w)).2 - b) = 0 → ∃ z, c (z, 0) = w)) :
    ∃ ε > 0, ε ≤ δ' ∧ (∀ t ∈ Icc (0 : ℝ) 1, ∀ w, σ * ((G (t, w)).2 - b) < ε →
        ∃ p, halfLineCoord p.2 < δ' ∧ c p = w ∧ ∃ z, (G (t, w)).1 = fun j : Fin R ↦ e z j) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, ∀ u ∈ Ico 0 ε, ∃ p, halfLineCoord p.2 < δ' ∧
        G (t, c p) = truncate R (e z, b + σ * u) := by
  set h : ℝ × W.carrier → ℝ := fun q ↦ σ * ((G q).2 - b)
  have hh : Continuous h := continuous_const.mul ((continuous_snd.comp hGc).sub continuous_const)
  have hιc : Continuous ι := by
    have hu : Continuous fun q : (Fin R → ℝ) × ℝ ↦ untruncate R q :=
      (continuous_extendByZero.comp continuous_fst).prodMk continuous_snd
    exact (hu.comp hi.contMDiff.continuous).congr fun w ↦
      untruncate_truncate fun j hj ↦ hi.eq_zero w j hj
  have hιe : IsEmbedding ι := (hιc.isClosedEmbedding hι).isEmbedding
  set O := c '' {p | halfLineCoord p.2 < δ'}
  have hO : IsOpen O := hend.isOpenEmbedding.isOpenMap _
    (isOpen_Iio.preimage (continuous_halfLineCoord.comp continuous_snd))
  obtain ⟨ε₁, hε₁, hε₁le⟩ := exists_width hh (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (hO.isClosed_compl.isCompact) fun t _ w hw ↦ (hnn t w).1.lt_of_ne' fun h0 ↦ by
      obtain ⟨z, hz⟩ := (hnn t w).2 h0
      exact hw ⟨(z, 0), by simpa using hδ', hz⟩
  have hA : IsClosed {w | σ * ((ι w).2 - b) = η / 2} :=
    isClosed_eq (continuous_const.mul ((continuous_snd.comp hιc).sub continuous_const))
      continuous_const
  obtain ⟨ε₂, hε₂, hε₂le⟩ := exists_width hh (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    hA.isCompact fun t _ w hw ↦ (hnn t w).1.lt_of_ne' fun h0 ↦ by
      obtain ⟨z, rfl⟩ := (hnn t w).2 h0
      simp [hend.apply_zero] at hw
      linarith
  refine ⟨min δ' (min ε₁ ε₂), lt_min hδ' (lt_min hε₁ hε₂), min_le_left _ _, ?_, ?_⟩
  · intro t ht w hw
    have hwO : w ∈ O := by
      by_contra hwO
      linarith [hε₁le t ht w hwO, show h (t, w) = σ * ((G (t, w)).2 - b) from rfl,
        min_le_right δ' (min ε₁ ε₂), min_le_left ε₁ ε₂]
    obtain ⟨p, hp, rfl⟩ := hwO
    refine ⟨p, hp, rfl, ?_⟩
    have hθ := positionPhase_mem t
    have hs : halfLineCoord (collarSqueeze (positionPhase t) p).2 ≤ δ' := by
      rw [collarSqueeze_of_le (by linarith [show halfLineCoord p.2 < δ' from hp]), halfLineCoord_mk,
        max_eq_left (mul_nonneg hθ.1 (halfLineCoord_nonneg _))]
      nlinarith [show halfLineCoord p.2 < δ' from hp, halfLineCoord_nonneg p.2, hθ.2]
    obtain ⟨z, hz⟩ := hend.slice _ (hη' _ hs)
    refine ⟨z, ?_⟩
    rw [eq_straightening hG hδ t (by linarith [show halfLineCoord p.2 < δ' from hp])]
    funext j
    simp [IsEnd.straightening, truncate, hz]
  -- along the product lines the time takes every small value
  have hline : ∀ t ∈ Icc (0 : ℝ) 1, positionPhase t = 1 → ∀ z,
      ∀ u ∈ Ico 0 (min δ' (min ε₁ ε₂)), ∃ p, halfLineCoord p.2 < δ' ∧
        G (t, c p) = truncate R (e z, b + σ * u) := by
    intro t ht hpt z u hu
    have : Nonempty W.carrier := ⟨c (z, 0)⟩
    choose! γ hγ using hend.product z
    have hsub : Icc 0 (η / 2) ⊆ Ico 0 η := fun v hv ↦ ⟨hv.1, by linarith [hv.2]⟩
    have hγc : ContinuousOn γ (Icc 0 (η / 2)) := by
      rw [hιe.continuousOn_iff]
      exact (Continuous.continuousOn (by fun_prop : Continuous fun v : ℝ ↦ (e z, b + σ * v))
        ).congr fun v hv ↦ hγ v (hsub hv)
    have hcont : ContinuousOn (fun v ↦ h (t, γ v)) (Icc 0 (η / 2)) :=
      hh.comp_continuousOn (continuousOn_const.prodMk hγc)
    have hγ0 : γ 0 = c (z, 0) := hι (by rw [hγ 0 ⟨le_rfl, hη⟩, hend.apply_zero]; simp)
    have h0 : h (t, γ 0) = 0 := by
      simp [h, hγ0, apply_zero_of_eq hend hG hδ t z, truncate]
    have hend2 : ε₂ ≤ h (t, γ (η / 2)) := hε₂le t ht _ (by
      show σ * ((ι (γ (η / 2))).2 - b) = η / 2
      rw [hγ _ (hsub ⟨by linarith, le_rfl⟩)]
      simp only [add_sub_cancel_left, ← mul_assoc, hend.mul_self, one_mul])
    obtain ⟨v, hv, hvu⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ η / 2) hcont
      (show u ∈ Icc (h (t, γ 0)) (h (t, γ (η / 2))) from ⟨by rw [h0]; exact hu.1, by
        linarith [hu.2, min_le_right δ' (min ε₁ ε₂), min_le_right ε₁ ε₂]⟩)
    have hwO : γ v ∈ O := by
      by_contra hwO
      linarith [hε₁le t ht _ hwO, show h (t, γ v) = u from hvu, hu.2,
        min_le_right δ' (min ε₁ ε₂), min_le_left ε₁ ε₂]
    obtain ⟨p, hp, hpv⟩ := hwO
    refine ⟨p, hp, Prod.ext ?_ ?_⟩
    · rw [hpos t _ hpt, hpv, hγ v (hsub hv)]
      rfl
    · show (G (t, c p)).2 = b + σ * u
      rw [← hvu, hpv]
      show _ = b + σ * (σ * ((G (t, γ v)).2 - b))
      rw [← mul_assoc, hend.mul_self, one_mul]
      ring
  intro t ht z u hu
  rcases le_total t (1 / 2) with h2 | h2
  · exact hline t ht (positionPhase_eq_one h2) z u hu
  have hθ := positionPhase_mem t
  obtain ⟨q, hq, hqe⟩ := hline (1 / 2) ⟨by norm_num, by norm_num⟩
    (positionPhase_eq_one le_rfl) z (positionPhase t * u)
    ⟨mul_nonneg hθ.1 hu.1, lt_of_le_of_lt (mul_le_of_le_one_left hu.1 hθ.2) hu.2⟩
  rw [eq_straightening hG hδ _ (by linarith), IsEnd.straightening,
    positionPhase_eq_one le_rfl, timePhase_eq_one le_rfl, collarSqueeze_one] at hqe
  have hq1 := congrArg Prod.fst hqe
  have hσ : σ ≠ 0 := fun h0 ↦ by simpa [h0] using hend.mul_self
  have hq2 : halfLineCoord q.2 = positionPhase t * u := by
    have h2' := congrArg Prod.snd hqe
    simp [truncate] at h2'
    exact h2'.resolve_right hσ
  have hu2 : halfLineCoord (halfLineMk u) = u := by rw [halfLineCoord_mk, max_eq_left hu.1]
  have hu3 : u < δ' := lt_of_lt_of_le hu.2 (min_le_left _ _)
  refine ⟨(q.1, halfLineMk u), by rwa [hu2], ?_⟩
  have hsq : collarSqueeze (positionPhase t) ((q.1, halfLineMk u) : Z.Collar) = q := by
    rw [collarSqueeze_of_le (by rw [hu2]; linarith)]
    refine Prod.ext rfl ?_
    rw [hu2, ← hq2, halfLineMk_coord]
  rw [eq_straightening hG hδ t (by rw [hu2]; linarith), IsEnd.straightening, timePhase_eq_one h2,
    hsq]
  refine Prod.ext hq1 ?_
  simp [truncate, hu2]

omit hend hG

variable {e₀ : M.carrier → ℕ → ℝ} {e₁ : N.carrier → ℕ → ℝ} {c₀ c₁ : ℝ}

/-- An embedding with product ends is joined to a straight one, through embeddings with product
ends and the same ends. -/
theorem IsProductEnded.exists_family_isStraight (h : IsProductEnded W e₀ e₁ c₀ c₁ η ι) :
    ∃ (F : (Fin 1 → ℝ) → W.carrier → (ℕ → ℝ) × ℝ) (ε : ℝ), IsSmoothFamily W F ∧
      (∀ s, s 0 = 0 → F s = ι) ∧
      (∀ s, s 0 ∈ Icc (0 : ℝ) 1 → IsProductEnded W e₀ e₁ c₀ c₁ ε (F s)) ∧
      ∀ s, s 0 = 1 → IsStraight W e₀ e₁ c₀ c₁ ε (F s) := by
  obtain ⟨R, hi⟩ := h.exists_immersed
  have hη := h.pos
  have hsep := h.separated
  set δ₀ := min 1 η
  have hδ₀ : 0 < δ₀ := lt_min one_pos hη
  set G : ℝ × W.carrier → (Fin R → ℝ) × ℝ := fun q ↦ truncate R (ι q.2) +
    endsExtend W (endShift R W.inCollar ι c₀ 1 δ₀ q.1) (endShift R W.outCollar ι c₁ (-1) δ₀ q.1) q.2
  have hGs : ContMDiff (𝓘(ℝ, ℝ).prod (collarModel d)) 𝓘(ℝ, (Fin R → ℝ) × ℝ) ∞ G := by
    have hadd : ContDiff ℝ ∞ fun x : ((Fin R → ℝ) × ℝ) × ((Fin R → ℝ) × ℝ) ↦ x.1 + x.2 :=
      contDiff_fst.add contDiff_snd
    exact hadd.contMDiff.comp ((hi.contMDiff.comp contMDiff_snd).prodMk_space
      (contMDiff_endsExtend (contMDiff_endShift hi W.isLocalDiffeomorph_inCollar)
        (contMDiff_endShift hi W.isLocalDiffeomorph_outCollar)
        (fun t p hp ↦ endShift_eq_zero hδ₀ (min_le_left _ _) hp)
        (fun t p hp ↦ endShift_eq_zero hδ₀ (min_le_left _ _) hp)))
  have hGi : ∀ t p, G (t, W.inCollar p) =
      truncate R (ι (W.inCollar p)) + endShift R W.inCollar ι c₀ 1 δ₀ t p := fun t p ↦ by simp [G]
  have hGo : ∀ t p, G (t, W.outCollar p) =
      truncate R (ι (W.outCollar p)) + endShift R W.outCollar ι c₁ (-1) δ₀ t p := fun t p ↦ by
    simp [G]
  have hGn : ∀ t w, w ∉ range W.inCollar → w ∉ range W.outCollar → G (t, w) = truncate R (ι w) :=
    fun t w hwi hwo ↦ by simp [G, endsExtend_of_notMem hwi hwo]
  have hpos : ∀ t w, positionPhase t = 1 → (G (t, w)).1 = (truncate R (ι w)).1 := fun t w ht ↦ by
    by_cases hwi : w ∈ range W.inCollar
    · obtain ⟨p, rfl⟩ := hwi
      simp [hGi, endShift, ht, collarSqueeze_one]
    by_cases hwo : w ∈ range W.outCollar
    · obtain ⟨p, rfl⟩ := hwo
      simp [hGo, endShift, ht, collarSqueeze_one]
    rw [hGn t w hwi hwo]
  -- the time stays between the ends and meets them only on the boundary
  have htime : ∀ t w, (G (t, w)).2 ∈ Icc c₀ c₁ ∧
      ((G (t, w)).2 = c₀ → ∃ z, W.inCollar (z, 0) = w) ∧
      ((G (t, w)).2 = c₁ → ∃ z, W.outCollar (z, 0) = w) := by
    intro t w
    have hι0 := fun hw ↦ h.isEnd_in.eq_of_time_eq h.injective hη (w := w) hw
    have hι1 := fun hw ↦ h.isEnd_out.eq_of_time_eq h.injective hη (w := w) hw
    have htm := h.time_mem w
    obtain ⟨hk0, hk1⟩ := timePhase_mem t
    have key : ∀ s : ℝ, timePhase t * endCutoff (s / δ₀) ∈ Icc (0 : ℝ) 1 := fun s ↦
      ⟨mul_nonneg hk0 (endCutoff_nonneg _),
        mul_le_one₀ hk1 (endCutoff_nonneg _) (endCutoff_mem_Icc _).2⟩
    have small : ∀ s : ℝ, timePhase t * endCutoff (s / δ₀) ≠ 0 → s < c₁ - c₀ := fun s ha ↦ by
      by_contra hs
      refine ha (mul_eq_zero_of_right _ (endCutoff_eq_zero ((le_div_iff₀ hδ₀).2 ?_)))
      linarith [min_le_right (1 : ℝ) η]
    by_cases hwi : w ∈ range W.inCollar
    · obtain ⟨p, rfl⟩ := hwi
      have hs := halfLineCoord_nonneg p.2
      set a := timePhase t * endCutoff (halfLineCoord p.2 / δ₀)
      obtain ⟨ha0, ha1⟩ : a ∈ Icc (0 : ℝ) 1 := key (halfLineCoord p.2)
      have hT : (G (t, W.inCollar p)).2 = (1 - a) * (ι (W.inCollar p)).2 +
          a * (c₀ + halfLineCoord p.2) := by
        simp [hGi, endShift, truncate, a]
        ring
      rw [hT]
      rcases eq_or_ne a 0 with h0 | hn
      · simpa [h0] using ⟨htm, hι0, hι1⟩
      have hs1 := small _ hn
      have ha0' : 0 < a := lt_of_le_of_ne ha0 (Ne.symm hn)
      refine ⟨⟨by nlinarith [htm.1], by nlinarith [htm.2]⟩, fun he ↦ ⟨p.1, ?_⟩, fun he ↦ ?_⟩
      · have hp0 : halfLineCoord p.2 = 0 := by nlinarith [htm.1]
        exact congrArg _ (Prod.ext rfl (halfLineCoord_injective (by simp [hp0])))
      · nlinarith [htm.2]
    by_cases hwo : w ∈ range W.outCollar
    · obtain ⟨p, rfl⟩ := hwo
      have hs := halfLineCoord_nonneg p.2
      set a := timePhase t * endCutoff (halfLineCoord p.2 / δ₀)
      obtain ⟨ha0, ha1⟩ : a ∈ Icc (0 : ℝ) 1 := key (halfLineCoord p.2)
      have hT : (G (t, W.outCollar p)).2 = (1 - a) * (ι (W.outCollar p)).2 +
          a * (c₁ - halfLineCoord p.2) := by
        simp [hGo, endShift, truncate, a]
        ring
      rw [hT]
      rcases eq_or_ne a 0 with h0 | hn
      · simpa [h0] using ⟨htm, hι0, hι1⟩
      have hs1 := small _ hn
      have ha0' : 0 < a := lt_of_le_of_ne ha0 (Ne.symm hn)
      refine ⟨⟨by nlinarith [htm.1], by nlinarith [htm.2]⟩, fun he ↦ ?_, fun he ↦ ⟨p.1, ?_⟩⟩
      · nlinarith [htm.1]
      · have hp0 : halfLineCoord p.2 = 0 := by nlinarith [htm.2]
        exact congrArg _ (Prod.ext rfl (halfLineCoord_injective (by simp [hp0])))
    rw [hGn t w hwi hwo]
    exact ⟨htm, hι0, hι1⟩
  -- embedded near the boundary
  set C := range (fun x ↦ W.inCollar (x, 0)) ∪ range (fun y ↦ W.outCollar (y, 0))
  have hC : IsCompact C :=
    (isCompact_range (W.isOpenEmbedding_inCollar.continuous.comp (by fun_prop))).union
      (isCompact_range (W.isOpenEmbedding_outCollar.continuous.comp (by fun_prop)))
  have hGC : ∀ t, ∀ w ∈ C, G (t, w) = truncate R (ι w) := by
    rintro t _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · show G (t, W.inCollar (x, 0)) = truncate R (ι (W.inCollar (x, 0)))
      rw [apply_zero_of_eq h.isEnd_in hGi hδ₀ t x, h.apply_in]
    · show G (t, W.outCollar (y, 0)) = truncate R (ι (W.outCollar (y, 0)))
      rw [apply_zero_of_eq h.isEnd_out hGo hδ₀ t y, h.apply_out]
  have htr : Injective (truncate R ∘ ι) := fun v w hvw ↦ h.injective (by
    rw [← untruncate_truncate (hi.eq_zero v), ← untruncate_truncate (hi.eq_zero w)]
    exact congrArg (untruncate R) hvw)
  obtain ⟨U, hU, hCU, hUt⟩ := exists_isOpen_injOn_injective_mfderiv hGs
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hC
    (fun t _ v hv w hw hvw ↦ htr (((hGC t v hv).symm.trans hvw).trans (hGC t w hw)))
    (fun t _ w hw ↦ by
      rcases hw with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact injective_mfderiv_of_eq h.isEnd_in hGi hi hδ₀ hGs t x
      · exact injective_mfderiv_of_eq h.isEnd_out hGo hi hδ₀ hGs t y)
  have hιt : Continuous fun w ↦ (ι w).2 :=
    (continuous_snd.comp hi.contMDiff.continuous).congr fun _ ↦ rfl
  obtain ⟨δi, hδi, hiU⟩ := exists_collar_subset W.isOpenEmbedding_inCollar.continuous
    (hU.inter (isOpen_Iio.preimage (continuous_const.mul (hιt.sub continuous_const))))
    (fun x ↦ ⟨hCU (.inl ⟨x, rfl⟩), (by simp [h.apply_in, hη] :
      (1 : ℝ) * ((ι (W.inCollar (x, 0))).2 - c₀) < η)⟩)
  obtain ⟨δo, hδo, hoU⟩ := exists_collar_subset W.isOpenEmbedding_outCollar.continuous
    (hU.inter (isOpen_Iio.preimage (continuous_const.mul (hιt.sub continuous_const))))
    (fun y ↦ ⟨hCU (.inr ⟨y, rfl⟩), (by simp [h.apply_out, hη] :
      (-1 : ℝ) * ((ι (W.outCollar (y, 0))).2 - c₁) < η)⟩)
  set δ' := min (min δi δo) (δ₀ / 4)
  have hδ' : 0 < δ' := lt_min (lt_min hδi hδo) (by positivity)
  have hδ'δ : δ' ≤ δ₀ / 4 := min_le_right _ _
  have hδ'1 : δ' ≤ 1 / 4 := hδ'δ.trans (by linarith [min_le_left (1 : ℝ) η])
  have hδ'i : δ' ≤ δi := (min_le_left _ _).trans (min_le_left _ _)
  have hδ'o : δ' ≤ δo := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨χ, hχ, hχ0⟩ := exists_endsCutoff W hδ'
  have hzero : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, Real.smoothTransition t * χ w = 0 → t = 0 ∨ w ∈ U := by
    intro t ht w hw
    rcases mul_eq_zero.1 hw with h0 | h0
    · exact .inl (le_antisymm (Real.smoothTransition.zero_iff_nonpos.1 h0) ht.1)
    · rcases (hχ0 w).1 h0 with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · exact .inr (hiU p (hp.trans hδ'i)).1
      · exact .inr (hoU p (hp.trans hδ'o)).1
  have hG0 : ∀ w, G (0, w) = truncate R (ι w) := fun w ↦ by
    refine Prod.ext ?_ ?_
    · exact hpos 0 w (positionPhase_eq_one (by norm_num))
    · by_cases hwi : w ∈ range W.inCollar
      · obtain ⟨p, rfl⟩ := hwi
        simp [hGi, endShift, timePhase]
      by_cases hwo : w ∈ range W.outCollar
      · obtain ⟨p, rfl⟩ := hwo
        simp [hGo, endShift, timePhase]
      rw [hGn 0 w hwi hwo]
  have hG0' : (fun w ↦ G (0, w)) = truncate R ∘ ι := funext hG0
  obtain ⟨R', F, hF0, hFs, hFe, hFG, hFt⟩ := exists_separatedFamily hGs
    (K := Icc (0 : ℝ) 1) Real.smoothTransition.contDiff hχ
    (fun t ht v hv w hw hvw ↦ by
      rcases hzero t ht v hv with rfl | hvU
      · exact htr (hG0' ▸ hvw)
      rcases hzero t ht w hw with rfl | hwU
      · exact htr (hG0' ▸ hvw)
      exact (hUt t ht).1 hvU hwU hvw)
    (fun t ht w hw ↦ by
      rcases hzero t ht w hw with rfl | hwU
      · rw [hG0']
        exact hi.injective_mfderiv w
      exact (hUt t ht).2 w hwU)
  obtain ⟨εi, hεi, hεi', hsi, hpi⟩ := exists_product_of_eq h.isEnd_in hGi hi h.injective hη hδ₀
    hGs.continuous hδ' hδ'δ hδ'1 (fun p hp ↦ (hiU p (hp.trans hδ'i)).2) hpos fun t w ↦
      ⟨by linarith [(htime t w).1.1], fun h0 ↦ (htime t w).2.1 (by linarith)⟩
  obtain ⟨εo, hεo, hεo', hso, hpo⟩ := exists_product_of_eq h.isEnd_out hGo hi h.injective hη hδ₀
    hGs.continuous hδ' hδ'δ hδ'1 (fun p hp ↦ (hoU p (hp.trans hδ'o)).2) hpos fun t w ↦
      ⟨by linarith [(htime t w).1.2], fun h0 ↦ (htime t w).2.2 (by linarith)⟩
  -- near the ends the separated family is the straightened one
  have hFi : ∀ t p, halfLineCoord p.2 ≤ δ' →
      F t (W.inCollar p) = untruncate R (G (t, W.inCollar p)) := fun t p hp ↦
    hFG t _ (mul_eq_zero_of_right _ ((hχ0 _).2 (.inl ⟨p, hp, rfl⟩)))
  have hFo : ∀ t p, halfLineCoord p.2 ≤ δ' →
      F t (W.outCollar p) = untruncate R (G (t, W.outCollar p)) := fun t p hp ↦
    hFG t _ (mul_eq_zero_of_right _ ((hχ0 _).2 (.inr ⟨p, hp, rfl⟩)))
  set ε := min (min εi εo) ((c₁ - c₀) / 2)
  have hεi2 : ε ≤ εi := (min_le_left _ _).trans (min_le_left _ _)
  have hεo2 : ε ≤ εo := (min_le_left _ _).trans (min_le_right _ _)
  have hei := h.isEnd_in.eq_zero hi
  have heo := h.isEnd_out.eq_zero hi
  have hpe : ∀ t ∈ Icc (0 : ℝ) 1, IsProductEnded W e₀ e₁ c₀ c₁ ε (F t) := fun t ht ↦
    { exists_immersed := ⟨R', (hFe t ht).1⟩
      injective := (hFe t ht).2
      pos := lt_min (lt_min hεi hεo) (by linarith)
      separated := by linarith [min_le_right (min εi εo) ((c₁ - c₀) / 2)]
      apply_in := fun x ↦ by
        rw [hFi t _ (by simpa using hδ'.le), apply_zero_of_eq h.isEnd_in hGi hδ₀ t x,
          untruncate_truncate (hei x)]
      apply_out := fun y ↦ by
        rw [hFo t _ (by simpa using hδ'.le), apply_zero_of_eq h.isEnd_out hGo hδ₀ t y,
          untruncate_truncate (heo y)]
      time_mem := fun w ↦ by rw [hFt]; exact (htime t w).1
      product_in := fun x v hv ↦ by
        obtain ⟨p, hp, hpe⟩ := hpi t ht x (v - c₀) ⟨by linarith [hv.1], by linarith [hv.2]⟩
        refine ⟨W.inCollar p, ?_⟩
        rw [hFi t p hp.le, hpe, untruncate_truncate (hei x)]
        simp
      product_out := fun y v hv ↦ by
        obtain ⟨p, hp, hpe⟩ := hpo t ht y (c₁ - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
        refine ⟨W.outCollar p, ?_⟩
        rw [hFo t p hp.le, hpe, untruncate_truncate (heo y)]
        simp
      slice_in := fun w hw ↦ by
        rw [hFt] at hw
        obtain ⟨p, hp, rfl, x, hx⟩ := hsi t ht w (by linarith)
        refine ⟨x, funext fun j ↦ ?_⟩
        rw [hFi t p hp.le]
        simp only [untruncate, extendByZero, hx]
        split
        · rfl
        · exact hei x j (by omega)
      slice_out := fun w hw ↦ by
        rw [hFt] at hw
        obtain ⟨p, hp, rfl, y, hy⟩ := hso t ht w (by linarith)
        refine ⟨y, funext fun j ↦ ?_⟩
        rw [hFo t p hp.le]
        simp only [untruncate, extendByZero, hy]
        split
        · rfl
        · exact heo y j (by omega) }
  refine ⟨fun s ↦ F (s 0), ε, ⟨R', fun s ↦ hF0 (s 0), ?_⟩, fun s hs ↦ ?_, fun s hs ↦ hpe _ hs,
    fun s hs ↦ ?_⟩
  · exact hFs.comp (((contDiff_apply ℝ ℝ (0 : Fin 1)).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd)
  · funext w
    simp only [hs]
    rw [hFG 0 w (by simp), hG0, untruncate_truncate (hi.eq_zero w)]
  · simp only [hs]
    have hθ : positionPhase 1 = 0 := by
      rw [positionPhase, Real.smoothTransition.one_of_one_le (by norm_num), sub_self]
    refine { toIsProductEnded := hpe 1 ⟨zero_le_one, le_rfl⟩,
             straight_in := fun p hp ↦ ?_, straight_out := fun p hp ↦ ?_ }
    · have hp' : halfLineCoord p.2 ≤ δ' := by linarith
      rw [hFi 1 p hp', eq_straightening hGi hδ₀ 1 (hp'.trans hδ'δ), IsEnd.straightening, hθ,
        timePhase_eq_one (by norm_num), collarSqueeze_of_le (hp'.trans hδ'1),
        show halfLineMk (0 * halfLineCoord p.2) = 0 from halfLineCoord_injective (by simp),
        h.apply_in]
      conv_rhs => rw [← untruncate_truncate (R := R) (q := (e₀ p.1, c₀ + halfLineCoord p.2))
        (hei p.1)]
      congr 1
      exact Prod.ext rfl (by simp [truncate])
    · have hp' : halfLineCoord p.2 ≤ δ' := by linarith
      rw [hFo 1 p hp', eq_straightening hGo hδ₀ 1 (hp'.trans hδ'δ), IsEnd.straightening, hθ,
        timePhase_eq_one (by norm_num), collarSqueeze_of_le (hp'.trans hδ'1),
        show halfLineMk (0 * halfLineCoord p.2) = 0 from halfLineCoord_injective (by simp),
        h.apply_out]
      conv_rhs => rw [← untruncate_truncate (R := R) (q := (e₁ p.1, c₁ - halfLineCoord p.2))
        (heo p.1)]
      congr 1
      exact Prod.ext rfl (by simp [truncate]; ring)

end Canon.Bordism
