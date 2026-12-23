/-
Meetings of a disc with a folded Clifford sphere.
-/
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.CliffordCount
import Canon.Manifold.Orientation.Euclidean

/-!
# Meetings of a disc with a folded sphere

A surface which meets a capped torus properly, over interior points of the cap and at most at the
point over `(1, 1)`, meets the folded spheres for small parameters transversely, near those
points; the two sheets over the cap cancel and what is left is the count at the point `(1, 1)`.

## Main definitions

* `SimplyConnectedFour.eastMap`: the torus near `(1, 1)`, parametrised by the plane.
* `SimplyConnectedFour.DiscMeetings`: the hypotheses.

## Main results

* `SimplyConnectedFour.eventually_disc_meetings`: the meetings and their number.
* `SimplyConnectedFour.exists_preserves_eastPoint`: the orientation of the parametrisation.
-/

open Set Function Filter Topology Metric Module Manifold
open HandleCalculus.Wall (squash squash_zero norm_squash_lt isLocalDiffeomorph_squash)
open scoped Manifold ContDiff Real

noncomputable section

namespace SimplyConnectedFour

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

attribute [local instance] Manifold.HalfSpace.SphereModel.fact_finrank

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] {Γ : ℂ × ℂ → M} {f : EuclideanSpace ℝ (Fin 2) → M}

/-- The torus near `(1, 1)`, parametrised by the plane. -/
def eastMap {M : Type*} (Γ : ℂ × ℂ → M) (w : ℂ) : M := Γ (eastBranch w 0)

/-- A surface which meets a capped torus properly, only over the interior of the cap and at the
point `(1, 1)`, and there transversely. -/
structure DiscMeetings (f : EuclideanSpace ℝ (Fin 2) → M) (Γ : ℂ × ℂ → M) : Prop where
  smooth_disc : ContMDiff (𝓡 2) (𝓡∂ 4) 1 f
  smooth : ∀ w ∈ cappedTorus, ∀ᶠ v in 𝓝 w, ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) 1 Γ v
  proper : ∃ KA : Set (EuclideanSpace ℝ (Fin 2)), IsCompact KA ∧
    ∀ w ∈ cappedTorus, ∀ᶠ v in 𝓝 w, ∀ a, f a = Γ v → a ∈ KA
  meeting : ∀ a, ∀ w ∈ cappedTorus, f a = Γ w → w = (1, 1) ∨ w.1 = -1 ∧ ‖w.2‖ < 1
  transverse_cap : ∀ a z, f a = capMap Γ z →
    Surjective (sumDeriv (𝓡 2) 𝓘(ℝ, ℂ) (𝓡∂ 4) f (capMap Γ) a z)
  transverse_east : ∀ a, f a = eastMap Γ 0 →
    Surjective (sumDeriv (𝓡 2) 𝓘(ℝ, ℂ) (𝓡∂ 4) f (eastMap Γ) a 0)

/-- The part of the coordinate space near `(1, 1)`. -/
def nearOne : Set (ℂ × ℂ) := {w | 7 / 8 < w.1.re ∧ 3 / 4 < w.2.re}

theorem isOpen_nearOne : IsOpen nearOne :=
  (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd))

/-- Low points of the half sphere. -/
def eastDomain : Set ℂ := {w | 4 * w.im ^ 2 < 1 + Complex.normSq w}

theorem isOpen_eastDomain : IsOpen eastDomain :=
  isOpen_lt (continuous_const.mul (Complex.continuous_im.pow 2))
    (continuous_const.add Complex.continuous_normSq)

/-- Near `(1, 1)` the height is small. -/
theorem sq_height_lt {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {s : ℝ} (hs : s ^ 2 ≤ 1 / 4)
    (h : foldCore (s ^ 2) x ∈ nearOne) :
    9 * (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 < 1 ∧ 0 < (x : EuclideanSpace ℝ (Fin 3)) 0 := by
  obtain ⟨h1, h2⟩ := h
  rw [foldCore_apply] at h1 h2
  set a := (x : EuclideanSpace ℝ (Fin 3)) 2 with ha
  set θ := π * (1 - s ^ 2) * a with hθ
  have hcos : 7 / 8 < Real.cos θ := by simpa [Complex.exp_ofReal_mul_I_re] using h1
  have ha1 : a ^ 2 ≤ 1 := sq_height_le x
  have hθπ : |θ| ≤ π := by
    rw [hθ, abs_mul, abs_of_nonneg (mul_nonneg Real.pi_nonneg (by nlinarith))]
    nlinarith [Real.pi_pos, abs_nonneg a, sq_abs a, mul_le_mul_of_nonneg_left
      ((sq_le_one_iff_abs_le_one a).1 ha1) (mul_nonneg Real.pi_nonneg (by nlinarith : 0 ≤ 1 - s ^ 2)),
      mul_nonneg Real.pi_nonneg (sq_nonneg s)]
  have hq := Real.cos_le_one_sub_mul_cos_sq hθπ
  have hπ2 : 0 < π ^ 2 := by positivity
  have h16 : θ ^ 2 < π ^ 2 / 16 := by
    have : 2 / π ^ 2 * θ ^ 2 < 1 / 8 := by linarith
    rw [div_mul_eq_mul_div, div_lt_iff₀ hπ2] at this
    linarith
  refine ⟨?_, ?_⟩
  · have h3 : ((1 - s ^ 2) * a) ^ 2 < 1 / 16 := by
      have e : θ ^ 2 = π ^ 2 * ((1 - s ^ 2) * a) ^ 2 := by rw [hθ]; ring
      rw [e] at h16
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right (show (9 : ℝ) / 16 ≤ (1 - s ^ 2) ^ 2 by nlinarith)
      (sq_nonneg a)]
  · rcases le_or_gt ((x : EuclideanSpace ℝ (Fin 3)) 0) 0 with hx | hx
    · have : (((√(1 + s ^ 2 - a ^ 2))⁻¹ : ℝ) * (⟨(x : EuclideanSpace ℝ (Fin 3)) 0,
          (x : EuclideanSpace ℝ (Fin 3)) 1⟩ : ℂ)).re ≤ 0 := by
        rw [Complex.re_ofReal_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hx
      have h2' : (3 : ℝ) / 4 < (((√(1 + s ^ 2 - a ^ 2))⁻¹ : ℝ) *
          (⟨(x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1⟩ : ℂ)).re := h2
      linarith
    · exact hx

/-- A point of the half sphere near `(1, 1)` has a bounded parameter. -/
theorem bounds_of_mem_nearOne {w : ℂ} {s : ℝ} (hs : s ^ 2 ≤ 1 / 4)
    (h : eastBranch w s ∈ nearOne) : 9 * w.im ^ 2 ≤ 1 + Complex.normSq w ∧ w.re ^ 2 ≤ 1 := by
  have hN : 0 < 1 + Complex.normSq w := by linarith [Complex.normSq_nonneg w]
  refine ⟨?_, ?_⟩
  · have h' := (sq_height_lt (x := eastPoint w) hs (by rwa [foldCore_eastPoint])).1
    rw [(eastPoint_apply w).2.2, div_pow, Real.sq_sqrt hN.le, mul_div_assoc', div_lt_one hN] at h'
    exact h'.le
  · have h2 := h.2
    have hB : 0 < s ^ 2 * (1 + Complex.normSq w) + 1 + w.re ^ 2 := by
      nlinarith [sq_nonneg w.re, mul_nonneg (sq_nonneg s) hN.le]
    simp only [eastBranch, Complex.re_ofReal_mul, mul_one] at h2
    rw [lt_inv_comm₀ (by norm_num) (Real.sqrt_pos.2 hB), Real.sqrt_lt' (by norm_num)] at h2
    nlinarith [mul_nonneg (sq_nonneg s) hN.le]

/-- The half sphere as a plane with an orientation. -/
theorem exists_preserves_eastPoint : ∃ o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ,
    o.Preserves (sphereOrientation 2) eastPoint :=
  ⟨(sphereOrientation 2).comap eastPoint (contMDiff_eastPoint.of_le (by simp))
      bijective_mfderiv_eastPoint,
    Manifold.Orientation.preserves_comap _ _ (contMDiff_eastPoint.of_le (by simp))
      bijective_mfderiv_eastPoint⟩

/-- At the parameter zero the half sphere is in the torus. -/
theorem eastBranch_zero_mem (w : ℂ) : eastBranch w 0 ∈ sphere (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1 := by
  refine ⟨mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I _), ?_⟩
  have hp : (0 : ℝ) < 1 + w.re ^ 2 := by linarith [sq_nonneg w.re]
  rw [mem_sphere_zero_iff_norm, eastBranch]
  have hn : ‖(⟨1, w.re⟩ : ℂ)‖ = √(1 + w.re ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    ring_nf
  simp only [norm_mul, Complex.norm_real, norm_inv, Real.norm_eq_abs, hn]
  rw [show (0 : ℝ) ^ 2 * (1 + Complex.normSq w) + 1 + w.re ^ 2 = 1 + w.re ^ 2 by ring,
    abs_of_pos (Real.sqrt_pos.2 hp)]
  exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 hp)

omit [T2Space M] [IsManifold (𝓡∂ 4) ∞ M] in
/-- The half sphere as a smooth family. -/
theorem contMDiff_eastFamily {U : Set (ℂ × ℂ)}
    (hΓ : ∀ v ∈ U, ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) 1 Γ v) {c : ℝ} (hc : 0 < c)
    (hcU : ∀ w s, |s| < c → eastBranch w s ∈ U) :
    ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) 1
      (fun p : ℂ × ℝ => Γ (eastBranch p.1 (squash c p.2))) := by
  have hs : ContDiff ℝ ∞ (squash c : ℝ → ℝ) :=
    contMDiff_iff_contDiff.1 (isLocalDiffeomorph_squash hc).contMDiff
  have hf : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℂ) 1
      (fun p : ℂ × ℝ => eastBranch p.1 (squash c p.2)) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact ((contDiff_eastBranch.comp (contDiff_fst.prodMk (hs.comp contDiff_snd))).of_le
      (by simp)).contMDiff
  intro p
  exact (hΓ _ (hcU _ _ (by simpa [Real.norm_eq_abs] using norm_squash_lt hc p.2))).comp p (hf p)

omit [IsManifold (𝓡∂ 4) ∞ M] in
/-- **Meetings of the disc are localised.** -/
theorem DiscMeetings.exists_localisation (h : DiscMeetings f Γ) :
    ∃ (c R : ℝ) (U : Set (ℂ × ℂ)) (KA : Set (EuclideanSpace ℝ (Fin 2))), 0 < c ∧ c < 1 ∧ 0 < R ∧
      IsCompact KA ∧ (∀ v ∈ U, ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) 1 Γ v) ∧
      (∀ b z s, |s| < c → foldBranch b z s ∈ U) ∧ (∀ w s, |s| < c → eastBranch w s ∈ U) ∧
      (∀ (x : S2) (s : ℝ), 0 < s → s < c → foldCore (s ^ 2) x ∈ U) ∧
      (∀ (b : Bool) (z : ℂ) (s : ℝ), |s| < c → ‖z‖ < R + 1 →
        1 / 2 < |(hemisphere b (|s| • z) : EuclideanSpace ℝ (Fin 3)) 2|) ∧
      (∀ (b : Bool) (z : ℂ) (s : ℝ) a, |s| < c → ‖z‖ < R + 1 → f a = Γ (foldBranch b z s) →
        a ∈ KA ∧ ‖z‖ ≤ R) ∧
      (∀ (w : ℂ) (s : ℝ) a, |s| < c → w ∈ eastDomain → f a = Γ (eastBranch w s) →
        a ∈ KA ∧ 9 * w.im ^ 2 ≤ 1 + Complex.normSq w ∧ w.re ^ 2 ≤ 1) ∧
      ∀ (x : S2) (s : ℝ) a, 0 < s → s < c → f a = Γ (foldCore (s ^ 2) x) →
        (∃ b z, ‖z‖ < R + 1 ∧ hemisphere b (s • z) = x) ∨ ∃ w ∈ eastDomain, eastPoint w = x := by
  obtain ⟨U₁, hU₁, hKU₁, h₁⟩ := exists_isOpen_smooth h.smooth
  obtain ⟨KA, hKA, hprop⟩ := h.proper
  set U₂ := interior {v | ∀ a, f a = Γ v → a ∈ KA}
  have hKU₂ : cappedTorus ⊆ U₂ := fun w hw => mem_interior_iff_mem_nhds.2 (hprop w hw)
  -- the radius of the cap over which the disc meets
  set P : Set (EuclideanSpace ℝ (Fin 2) × (ℂ × ℂ)) :=
    {p ∈ (KA ×ˢ cappedTorus) | f p.1 = Γ p.2} \ {p | p.2 ∈ nearOne}
  have hPc : IsCompact P := by
    refine IsCompact.diff ((hKA.prod isCompact_cappedTorus).of_isClosed_subset ?_ fun p hp => hp.1)
      (isOpen_nearOne.preimage continuous_snd)
    exact (hKA.prod isCompact_cappedTorus).isClosed.isClosed_eq
      (h.smooth_disc.continuous.comp continuous_fst).continuousOn
      ((continuousOn_of_forall_continuousAt fun w hw => (h₁ w (hKU₁ hw)).continuousAt).comp
        continuous_snd.continuousOn fun p hp => hp.2)
  have h11 : ((1 : ℂ), (1 : ℂ)) ∈ nearOne := ⟨by norm_num, by norm_num⟩
  obtain ⟨ρ₀, hρ₀, hρP⟩ : ∃ ρ < 1, ∀ p ∈ P, ‖p.2.2‖ ≤ ρ := by
    rcases P.eq_empty_or_nonempty with he | hne
    · exact ⟨0, one_pos, by simp [he]⟩
    · obtain ⟨p, hp, hmax⟩ := hPc.exists_isMaxOn hne
        (f := fun p : EuclideanSpace ℝ (Fin 2) × (ℂ × ℂ) => ‖p.2.2‖) (by fun_prop)
      rcases h.meeting p.1 p.2 hp.1.1.2 hp.1.2 with h1 | h1
      · exact absurd (show p.2 ∈ nearOne by rw [h1]; exact h11) hp.2
      · exact ⟨_, h1.2, fun q hq => hmax hq⟩
  set ρ := max ((ρ₀ + 1) / 2) (1 / 2) with hρ
  have hρ1 : ρ < 1 := max_lt (by linarith) (by norm_num)
  have hρ0 : 0 < ρ := lt_max_of_lt_right (by norm_num)
  set G : Set (EuclideanSpace ℝ (Fin 2) × (ℂ × ℂ)) :=
    interior {p | f p.1 = Γ p.2 → p.2 ∈ nearOne ∨ p.2 ∈ nearCap ρ}
  have hKG : KA ×ˢ cappedTorus ⊆ G := by
    rintro ⟨a, w⟩ ⟨ha, hw⟩
    refine mem_interior_iff_mem_nhds.2 ?_
    by_cases hm : f a = Γ w
    · by_cases h1 : w ∈ nearOne
      · exact mem_of_superset (continuousAt_snd.preimage_mem_nhds (isOpen_nearOne.mem_nhds h1))
          fun p hp _ => Or.inl hp
      rcases h.meeting a w hw hm with h' | h'
      · exact absurd (show w ∈ nearOne by rw [h']; exact h11) h1
      · have hw' : w ∈ nearCap ρ := ⟨by simp [h'.1], (hρP (a, w) ⟨⟨⟨ha, hw⟩, hm⟩, h1⟩).trans_lt
          (lt_of_lt_of_le (by linarith) (le_max_left _ _))⟩
        exact mem_of_superset (continuousAt_snd.preimage_mem_nhds
          ((isOpen_nearCap ρ).mem_nhds hw')) fun p hp _ => Or.inr hp
    · have hc : ContinuousAt (fun p : EuclideanSpace ℝ (Fin 2) × (ℂ × ℂ) => (f p.1, Γ p.2)) (a, w) :=
        (h.smooth_disc.continuous.continuousAt.comp' continuousAt_fst).prodMk
          ((h₁ w (hKU₁ hw)).continuousAt.comp' continuousAt_snd)
      exact mem_of_superset (hc.preimage_mem_nhds
        ((isClosed_diagonal (X := M)).isOpen_compl.mem_nhds hm)) fun p hp he => absurd he hp
  obtain ⟨V₁, V₂, -, hV₂, hK₁, hK₂, hVG⟩ :=
    generalized_tube_lemma hKA isCompact_cappedTorus isOpen_interior hKG
  have hU : IsOpen (U₁ ∩ (U₂ ∩ V₂)) := hU₁.inter (isOpen_interior.inter hV₂)
  have hKU : cappedTorus ⊆ U₁ ∩ (U₂ ∩ V₂) := subset_inter hKU₁ (subset_inter hKU₂ hK₂)
  have hsep : ∀ a, ∀ v ∈ U₁ ∩ (U₂ ∩ V₂), f a = Γ v →
      a ∈ KA ∧ (v ∈ nearOne ∨ v ∈ nearCap ρ) := fun a v hv he => by
    have ha := interior_subset hv.2.1 a he
    exact ⟨ha, interior_subset (hVG (⟨hK₁ ha, hv.2.2⟩ : (a, v) ∈ V₁ ×ˢ V₂)) he⟩
  obtain ⟨c, hc, hc1, hbU, hxU⟩ := exists_fold_mem hU hKU
  set R := 2 / (1 - ρ ^ 2) with hR
  have hR0 : 0 < R := div_pos two_pos (by nlinarith)
  set c' := min c (min (1 / (2 * (R + 1))) (√((1 - ρ ^ 2) / 2))) with hc'
  have hc'0 : 0 < c' := lt_min hc (lt_min (by positivity) (Real.sqrt_pos.2 (by nlinarith)))
  have hsmall : ∀ s, |s| < c' → |s| < c ∧ |s| * (R + 1) < 1 / 2 ∧
      s ^ 2 ≤ (1 - ρ ^ 2) / 2 ∧ s ^ 2 ≤ 1 / 4 := fun s hs => by
    obtain ⟨h1, h2, h3⟩ : |s| < c ∧ |s| < 1 / (2 * (R + 1)) ∧ |s| < √((1 - ρ ^ 2) / 2) := by
      simpa [hc', lt_min_iff] using hs
    have h2' : |s| * (R + 1) < 1 / 2 := by
      rw [lt_div_iff₀ (by positivity)] at h2; linarith
    refine ⟨h1, h2', ?_, ?_⟩
    · rw [← sq_abs]
      exact (Real.lt_sqrt (abs_nonneg s)).1 h3 |>.le
    · rw [← sq_abs]
      nlinarith [abs_nonneg s]
  have heU : ∀ w s, |s| < c' → eastBranch w s ∈ U₁ ∩ (U₂ ∩ V₂) := fun w s hs => by
    rcases eq_or_ne s 0 with rfl | hs0
    · exact hKU (Or.inl (eastBranch_zero_mem w))
    · have hs2 : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
      rw [← foldCore_eastPoint, hs2]
      exact hxU _ _ (abs_pos.2 hs0) (hsmall s hs).1
  have hheight : ∀ (b : Bool) (z : ℂ) (s : ℝ), |s| < c' → ‖z‖ < R + 1 →
      1 / 2 < |(hemisphere b (|s| • z) : EuclideanSpace ℝ (Fin 3)) 2| := fun b z s hs hz => by
    obtain ⟨-, hsR, -, -⟩ := hsmall s hs
    have hht : 1 / 2 < |(hemisphere b (|s| • z) : EuclideanSpace ℝ (Fin 3)) 2| := by
      have hn : Complex.normSq (|s| • z) < 1 / 4 := by
        rw [Complex.normSq_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_abs]
        nlinarith [mul_le_mul_of_nonneg_left hz.le (abs_nonneg s), mul_nonneg (abs_nonneg s)
          (norm_nonneg z)]
      have hp : 0 < √(1 + Complex.normSq (|s| • z)) :=
        Real.sqrt_pos.2 (by linarith [Complex.normSq_nonneg (|s| • z)])
      have hlt : √(1 + Complex.normSq (|s| • z)) < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        linarith
      rw [(hemisphere_apply _ _).2.2, abs_div, abs_of_pos hp, lt_div_iff₀ hp,
        show |hemisphereSign b| = 1 by cases b <;> simp [hemisphereSign]]
      linarith
    exact hht
  refine ⟨c', R, U₁ ∩ (U₂ ∩ V₂), KA, hc'0, (min_le_left _ _).trans_lt hc1, hR0, hKA,
    fun v hv => h₁ v hv.1, fun b z s hs => hbU b z s (hsmall s hs).1, heU,
    fun x s h0 hs => hxU x s h0 (hs.trans_le (min_le_left _ _)), hheight, ?_, ?_, ?_⟩
  · intro b z s a hs hz he
    obtain ⟨hsc, hsR, hs2, hs4⟩ := hsmall s hs
    obtain ⟨ha, hv⟩ := hsep a _ (hbU b z s hsc) he
    have hht := hheight b z s hs hz
    refine ⟨ha, ?_⟩
    rcases hv with h1 | h1
    · exfalso
      rcases eq_or_ne s 0 with rfl | hs0
      · rw [foldBranch_zero] at h1
        have := h1.1
        norm_num at this
      · rw [← foldCore_hemisphere b z hs0] at h1
        have h9 := (sq_height_lt hs4 h1).1
        rw [← sq_abs] at h9
        nlinarith
    · exact norm_le_of_mem_nearCap hρ0 hρ1 hs2 h1
  · intro w s a hs hw he
    obtain ⟨hsc, -, hs2, hs4⟩ := hsmall s hs
    obtain ⟨ha, hv⟩ := hsep a _ (heU w s hs) he
    refine ⟨ha, bounds_of_mem_nearOne hs4 (hv.resolve_right fun h1 => ?_)⟩
    have hlt := h1.1
    have hN : 0 < 1 + Complex.normSq w := by linarith [Complex.normSq_nonneg w]
    have ha2 : (w.im / √(1 + Complex.normSq w)) ^ 2 < 1 / 4 := by
      rw [div_pow, Real.sq_sqrt hN.le, div_lt_iff₀ hN]
      linarith [show 4 * w.im ^ 2 < 1 + Complex.normSq w from hw]
    simp only [eastBranch, Complex.exp_ofReal_mul_I_re] at hlt
    refine absurd hlt (not_lt.2 (Real.cos_nonneg_of_mem_Icc ?_))
    have h1s : 0 ≤ 1 - s ^ 2 ∧ 1 - s ^ 2 ≤ 1 := ⟨by linarith, by linarith [sq_nonneg s]⟩
    have hab : |w.im / √(1 + Complex.normSq w)| ≤ 1 / 2 := by
      rw [← sq_abs] at ha2
      nlinarith [abs_nonneg (w.im / √(1 + Complex.normSq w))]
    rw [mem_Icc, ← abs_le, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg h1s.1]
    calc π * (1 - s ^ 2) * |w.im / √(1 + Complex.normSq w)| ≤ π * 1 * (1 / 2) := by
          gcongr
          exact h1s.2
      _ = π / 2 := by ring
  · intro x s a hs0 hs he
    obtain ⟨hsc, hsR, hs2, hs4⟩ := hsmall s (by rwa [abs_of_pos hs0])
    rw [abs_of_pos hs0] at hsc
    obtain ⟨-, hv⟩ := hsep a _ (hxU x s hs0 hsc) he
    rcases hv with h1 | h1
    · obtain ⟨h9, hx0⟩ := sq_height_lt hs4 h1
      obtain ⟨w, rfl⟩ := exists_eastPoint_eq hx0
      refine Or.inr ⟨w, ?_, rfl⟩
      rw [(eastPoint_apply w).2.2, div_pow,
        Real.sq_sqrt (by linarith [Complex.normSq_nonneg w]), mul_div_assoc',
        div_lt_one (by linarith [Complex.normSq_nonneg w])] at h9
      show 4 * w.im ^ 2 < 1 + Complex.normSq w
      linarith [sq_nonneg w.im]
    · obtain ⟨b, z, hz, hzb⟩ := exists_foldBranch_eq hs0 h1
      exact Or.inl ⟨b, z, (norm_le_of_mem_nearCap hρ0 hρ1 hs2 (hzb ▸ h1)).trans_lt (lt_add_one R),
        hz⟩

/-- The parameters of a sheet counted in a disc meeting. -/
private def sheetDomain (R : ℝ) : Set (EuclideanSpace ℝ (Fin 2) × ℂ) := univ ×ˢ ball (0 : ℂ) (R + 1)

/-- The three parts of the folded sphere. -/
private def piece (s : ℝ) : Option Bool → ℂ → S2
  | none => eastPoint
  | some b => fun z => hemisphere b (s • z)

/-- The parameters of the three parts. -/
private def pieceDomain (R : ℝ) : Option Bool → Set (EuclideanSpace ℝ (Fin 2) × ℂ)
  | none => univ ×ˢ eastDomain
  | some _ => sheetDomain R

/-- Different parts are disjoint. -/
private theorem ne_of_piece {s R : ℝ} {i j : Option Bool} (hij : i ≠ j)
    (hht : ∀ (b : Bool) (z : ℂ), ‖z‖ < R + 1 →
      1 / 2 < |(hemisphere b (s • z) : EuclideanSpace ℝ (Fin 3)) 2|)
    {q q' : EuclideanSpace ℝ (Fin 2) × ℂ} (hq : q ∈ pieceDomain R i) (hq' : q' ∈ pieceDomain R j) :
    piece s i q.2 ≠ piece s j q'.2 := by
  have key : ∀ (b : Bool) (z w : ℂ), ‖z‖ < R + 1 → w ∈ eastDomain →
      hemisphere b (s • z) ≠ eastPoint w := fun b z w hz hw e => by
    have h1 := hht b z hz
    rw [e, (eastPoint_apply w).2.2] at h1
    have hN : 0 < 1 + Complex.normSq w := by linarith [Complex.normSq_nonneg w]
    rw [abs_div, abs_of_pos (Real.sqrt_pos.2 hN), lt_div_iff₀ (Real.sqrt_pos.2 hN)] at h1
    nlinarith [Real.sq_sqrt hN.le, Real.sqrt_nonneg (1 + Complex.normSq w), sq_abs w.im,
      show 4 * w.im ^ 2 < 1 + Complex.normSq w from hw]
  cases i with
  | none =>
    cases j with
    | none => exact absurd rfl hij
    | some b => exact fun e => key b q'.2 q.2 (mem_ball_zero_iff.1 hq'.2) hq.2 e.symm
  | some b =>
    cases j with
    | none => exact key b q.2 q'.2 (mem_ball_zero_iff.1 hq.2) hq'.2
    | some b' => exact hemisphere_ne (fun h => hij (congrArg some h)) _ _

omit [T2Space M] [IsManifold (𝓡∂ 4) ∞ M] in
/-- A surjective sum of differentials after a reparametrisation of the second map. -/
theorem surjective_sumDeriv_of_comp_right {F : S2 → M} {h : ℂ → S2}
    {a : EuclideanSpace ℝ (Fin 2)} {z : ℂ}
    (hF : MDifferentiableAt (𝓡 2) (𝓡∂ 4) F (h z)) (hh : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) h z)
    (hs : Surjective (sumDeriv (𝓡 2) 𝓘(ℝ, ℂ) (𝓡∂ 4) f (F ∘ h) a z)) :
    Surjective (sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) f F a (h z)) := fun v => by
  obtain ⟨⟨u, u'⟩, hu⟩ := hs v
  refine ⟨(u, mfderiv 𝓘(ℝ, ℂ) (𝓡 2) h z u'), Eq.trans ?_ hu⟩
  exact (congrArg₂ (fun x y : EuclideanSpace ℝ (Fin 4) => x + y) rfl
    (congrArg (fun L => L u') (mfderiv_comp z hF hh))).symm

/-- **Meetings of the disc with a family of pieces persist.** -/
theorem eventually_disc_sheet_meetings (h : DiscMeetings f Γ)
    (oA : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
    (oC : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) (oM : Manifold.Orientation (𝓡∂ 4) M)
    {c : ℝ} {KA : Set (EuclideanSpace ℝ (Fin 2))} (hc : 0 < c) (hKA : IsCompact KA)
    {B : ℂ → ℝ → ℂ × ℂ} {D K : Set ℂ} {m : ℂ → M} (hD : IsOpen D) (hK : IsCompact K) (hKD : K ⊆ D)
    (hB : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) 1
      (fun p : ℂ × ℝ => Γ (B p.1 (squash c p.2))))
    (hm : ∀ z, Γ (B z 0) = m z)
    (hloc : ∀ z s a, |s| < c → z ∈ D → f a = Γ (B z s) → a ∈ KA ∧ z ∈ K)
    (htr : ∀ a, ∀ z ∈ D, f a = m z → Surjective (sumDeriv (𝓡 2) 𝓘(ℝ, ℂ) (𝓡∂ 4) f m a z)) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      {p ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ D | f p.1 = Γ (B p.2 s)}.Finite ∧
      (∀ p ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ D, f p.1 = Γ (B p.2 s) →
        Surjective (sumDeriv (𝓡 2) 𝓘(ℝ, ℂ) (𝓡∂ 4) f (fun z => Γ (B z s)) p.1 p.2)) ∧
      ∑ᶠ p ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ D,
        intersectionSign oA oC oM f (fun z => Γ (B z s)) p.1 p.2 =
      ∑ᶠ p ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ D,
        intersectionSign oA oC oM f m p.1 p.2 := by
  refine eventually_of_squash hc ?_
  have habs : ∀ τ : ℝ, |squash c τ| < c := fun τ => by
    simpa [Real.norm_eq_abs] using norm_squash_lt hc τ
  set F' : ℂ × ℝ → M := fun p => Γ (B p.1 (squash c p.2)) with hF'
  have hF0 : (fun z => F' (z, (0 : ℝ))) = m := funext fun z => by
    show Γ (B z (squash c (0 : ℝ))) = _
    rw [squash_zero]
    exact hm z
  have := DiscEmbedding.eventually_forall_meeting oA oC oM
    (F := fun p : EuclideanSpace ℝ (Fin 2) × ℝ => f p.1) (G := F')
    (h.smooth_disc.comp contMDiff_fst) hB (by simp [Complex.finrank_real_complex]) (w₀ := (0 : ℝ))
    (isOpen_univ.prod hD) (hKA.prod hK) (prod_mono (subset_univ _) hKD)
    (Eventually.of_forall fun τ p hp he => hloc _ _ _ (habs τ) hp.2 he)
    (fun p hp he => by
      rw [hF0]
      exact htr p.1 p.2 hp.2 (he.trans (congrFun hF0 p.2)))
  refine this.mono fun τ hτ => ⟨hτ.1, hτ.2.1, hτ.2.2.trans ?_⟩
  rw [hF0]

/-- Only the parameter zero is over `(1, 1)`. -/
theorem eq_zero_of_eastBranch_eq {w : ℂ} (hw : w ∈ eastDomain) (h1 : eastBranch w 0 = (1, 1)) :
    w = 0 := by
  have hp := congrArg Prod.snd h1
  have hr : w.re = 0 := by
    have := congrArg Complex.im hp
    simp [eastBranch] at this
    exact this.resolve_left (Real.sqrt_ne_zero'.2 (by positivity))
  have hp' := congrArg (fun v : ℂ × ℂ => v.1.im) h1
  simp only [eastBranch, Complex.exp_ofReal_mul_I_im, Complex.one_im] at hp'
  have hN : 0 < 1 + Complex.normSq w := by linarith [Complex.normSq_nonneg w]
  have hlt : |w.im / √(1 + Complex.normSq w)| < 1 / 2 := by
    rw [abs_div, abs_of_pos (Real.sqrt_pos.2 hN), div_lt_iff₀ (Real.sqrt_pos.2 hN)]
    nlinarith [Real.sq_sqrt hN.le, Real.sqrt_nonneg (1 + Complex.normSq w),
      show 4 * w.im ^ 2 < 1 + Complex.normSq w from hw, sq_abs w.im, abs_nonneg w.im]
  rw [abs_lt] at hlt
  have hπ := Real.pi_pos
  have hz := (Real.sin_eq_zero_iff_of_lt_of_lt (x := π * (1 - (0 : ℝ) ^ 2) *
    (w.im / √(1 + Complex.normSq w))) (by nlinarith) (by nlinarith)).1 hp'
  have hi : w.im = 0 := by
    simpa [Real.pi_ne_zero, Real.sqrt_ne_zero'.2 hN] using hz
  exact Complex.ext hr hi

omit [T2Space M] [IsManifold (𝓡∂ 4) ∞ M] in
/-- Transversality at `(1, 1)` is transversality in the domain of the half sphere. -/
theorem DiscMeetings.transverse_eastDomain (h : DiscMeetings f Γ)
    {a : EuclideanSpace ℝ (Fin 2)} {w : ℂ} (hw : w ∈ eastDomain) (he : f a = eastMap Γ w) :
    Surjective (sumDeriv (𝓡 2) 𝓘(ℝ, ℂ) (𝓡∂ 4) f (eastMap Γ) a w) := by
  have hw' := eastBranch_zero_mem w
  rcases h.meeting a _ (Or.inl hw') he with h1 | h1
  · obtain rfl := eq_zero_of_eastBranch_eq hw h1
    exact h.transverse_east a he
  · have := h1.2
    rw [mem_prod, mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm] at hw'
    linarith [hw'.2]

/-- The parameters near `(1, 1)` form a compact set. -/
theorem isCompact_eastBox :
    IsCompact {w : ℂ | 9 * w.im ^ 2 ≤ 1 + Complex.normSq w ∧ w.re ^ 2 ≤ 1} := by
  refine (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset ?_ fun w hw => ?_
  · exact (isClosed_le (continuous_const.mul (Complex.continuous_im.pow 2))
      (continuous_const.add Complex.continuous_normSq)).inter
      (isClosed_le (Complex.continuous_re.pow 2) continuous_const)
  · obtain ⟨h1, h2⟩ := hw
    rw [Complex.normSq_apply] at h1
    rw [mem_closedBall_zero_iff, Complex.norm_def, Real.sqrt_le_iff, Complex.normSq_apply]
    exact ⟨by norm_num, by nlinarith⟩

/-- **The disc meets the folded spheres as it meets the torus near `(1, 1)`.** -/
theorem eventually_disc_meetings (h : DiscMeetings f Γ)
    (oA : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
    {oT : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ} (hoT : oT.Preserves (sphereOrientation 2) eastPoint)
    (oM : Manifold.Orientation (𝓡∂ 4) M) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) f (fun x : S2 => Γ (foldCore (s ^ 2) x)) ∧
      {p : EuclideanSpace ℝ (Fin 2) × S2 | f p.1 = Γ (foldCore (s ^ 2) p.2)}.Finite ∧
      intersectionNumber oA (sphereOrientation 2) oM f (fun x : S2 => Γ (foldCore (s ^ 2) x)) =
        ∑ᶠ p ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ eastDomain,
          intersectionSign oA oT oM f (eastMap Γ) p.1 p.2 := by
  classical
  obtain ⟨oC, hoC⟩ := exists_preserves_hemisphere
  obtain ⟨c, R, U, KA, hc, hc1, hR, hKA, hsm, hbU, heU, hxU, hht, hsheet, heast, hcov⟩ :=
    h.exists_localisation
  have hS : ∀ b, ∀ᶠ s in 𝓝[>] (0 : ℝ), _ := fun b => eventually_disc_sheet_meetings h oA oC oM
    (B := foldBranch b) (m := capMap Γ) (D := ball (0 : ℂ) (R + 1)) (K := closedBall (0 : ℂ) R)
    hc hKA isOpen_ball (isCompact_closedBall _ _)
    (closedBall_subset_ball (lt_add_one R)) (contMDiff_branchFamily hsm hc b (hbU b))
    (apply_foldBranch_zero b)
    (fun z s a hs hz he => ⟨(hsheet b z s a hs (mem_ball_zero_iff.1 hz) he).1,
      mem_closedBall_zero_iff.2 (hsheet b z s a hs (mem_ball_zero_iff.1 hz) he).2⟩)
    (fun a z _ he => h.transverse_cap a z he)
  have hE := eventually_disc_sheet_meetings h oA oT oM (B := eastBranch) (m := eastMap Γ)
    (D := eastDomain) hc hKA isOpen_eastDomain isCompact_eastBox
    (fun w hw => show 4 * w.im ^ 2 < 1 + Complex.normSq w by
      nlinarith [hw.1, sq_nonneg w.im, Complex.normSq_nonneg w])
    (contMDiff_eastFamily hsm hc heU) (fun _ => rfl)
    (fun w s a hs hw he => ⟨(heast w s a hs hw he).1, (heast w s a hs hw he).2⟩)
    (fun a w hw he => h.transverse_eastDomain hw he)
  filter_upwards [eventually_all.2 hS, hE, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hc)] with s hsb hse (hs0 : 0 < s) (hsc : s < c)
  have habs : |s| < c := by rwa [abs_of_pos hs0]
  have hs1 : s ^ 2 < 1 := by nlinarith
  set G : S2 → M := fun x => Γ (foldCore (s ^ 2) x) with hG
  set br : Option Bool → ℂ → ℂ × ℂ := fun i =>
    i.elim (fun w => eastBranch w s) (fun b z => foldBranch b z s)
  have hcore : ∀ (i : Option Bool) (z : ℂ), foldCore (s ^ 2) (piece s i z) = br i z := fun i z => by
    cases i with
    | none => exact foldCore_eastPoint z s
    | some b =>
      show foldCore (s ^ 2) (hemisphere b (s • z)) = foldBranch b z s
      rw [← foldCore_hemisphere b z hs0.ne', abs_of_pos hs0]
  have hmeet : ∀ i, ∀ p ∈ pieceDomain R i, f p.1 = G (piece s i p.2) →
      f p.1 = Γ (br i p.2) := fun i p _ he => he.trans (congrArg Γ (hcore i p.2))
  have hGd : ContMDiff (𝓡 2) (𝓡∂ 4) 1 G := contMDiff_foldCore_comp hsm
    (by positivity) hs1 fun x => hxU x s hs0 hsc
  have hpd : ∀ (i : Option Bool) (z : ℂ), MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) (piece s i) z := by
    intro i z
    cases i with
    | none => exact contMDiff_eastPoint.mdifferentiableAt (by simp)
    | some b =>
      have h' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => s • w) z :=
        ((differentiableAt_id (𝕜 := ℝ) (x := z)).const_smul s).mdifferentiableAt
      have hb : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) (hemisphere b) (s • z) :=
        (contMDiff_hemisphere b).mdifferentiableAt (by simp)
      exact hb.comp z h'
  have hcomp : ∀ i, G ∘ piece s i = fun z => Γ (br i z) := fun i =>
    funext fun z => congrArg Γ (hcore i z)
  have hcov' : ∀ p : EuclideanSpace ℝ (Fin 2) × S2, f p.1 = G p.2 →
      ∃ i, ∃ q ∈ pieceDomain R i, (q.1, piece s i q.2) = p := fun p he => by
    rcases hcov p.2 s p.1 hs0 hsc he with ⟨b, z, hz, hzx⟩ | ⟨w, hw, hwx⟩
    · exact ⟨some b, (p.1, z), ⟨trivial, mem_ball_zero_iff.2 hz⟩, Prod.ext rfl hzx⟩
    · exact ⟨none, (p.1, w), ⟨trivial, hw⟩, Prod.ext rfl hwx⟩
  have hfin : ∀ i, {q ∈ pieceDomain R i | f q.1 = G (piece s i q.2)}.Finite := fun i => by
    cases i with
    | none => exact hse.1.subset fun q hq => ⟨hq.1, hmeet none q hq.1 hq.2⟩
    | some b => exact (hsb b).1.subset fun q hq => ⟨hq.1, hmeet (some b) q hq.1 hq.2⟩
  have hinj : ∀ i, Injective fun q : EuclideanSpace ℝ (Fin 2) × ℂ => (q.1, piece s i q.2) :=
    fun i q q' e => by
      refine Prod.ext (congrArg Prod.fst e :) ?_
      cases i with
      | none => exact injective_eastPoint (congrArg Prod.snd e)
      | some b =>
        exact smul_right_injective ℂ hs0.ne' (injective_hemisphere b (congrArg Prod.snd e))
  refine ⟨fun a x he => ?_, ?_, ?_⟩
  · obtain ⟨i, q, hq, hqp⟩ := hcov' (a, x) he
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hqp
    have hsur : Surjective (sumDeriv (𝓡 2) 𝓘(ℝ, ℂ) (𝓡∂ 4) f (fun z => Γ (br i z)) q.1 q.2) := by
      cases i with
      | none => exact hse.2.1 q hq (hmeet none q hq he)
      | some b => exact (hsb b).2.1 q hq (hmeet (some b) q hq he)
    rw [← hcomp i] at hsur
    exact surjective_sumDeriv_of_comp_right (F := G) (h := piece s i)
      (hGd.mdifferentiableAt one_ne_zero) (hpd i q.2) hsur
  · refine (finite_iUnion fun i => (hfin i).image
      (fun q : EuclideanSpace ℝ (Fin 2) × ℂ => (q.1, piece s i q.2))).subset fun p hp => ?_
    obtain ⟨i, q, hq, rfl⟩ := hcov' p hp
    exact mem_iUnion.2 ⟨i, q, ⟨hq, hp⟩, rfl⟩
  · unfold intersectionNumber
    rw [← finsum_mem_univ, finsum_mem_eq_sum_sheets univ _
      (fun i q => (q.1, piece s i q.2)) (pieceDomain R) (fun _ => mapsTo_univ _ _) hinj ?_
      (fun p _ hne => hcov' p (by
        by_contra he
        exact hne (intersectionSign_of_ne he)))
      (fun i => (hfin i).subset fun q hq => ⟨hq.1, by
        by_contra he
        exact hq.2 (intersectionSign_of_ne he)⟩)]
    · have hnone : ∑ᶠ q ∈ pieceDomain R none, intersectionSign oA (sphereOrientation 2) oM f G
          q.1 (piece s none q.2) = ∑ᶠ p ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ eastDomain,
            intersectionSign oA oT oM f (eastMap Γ) p.1 p.2 := by
        rw [← hse.2.2]
        refine finsum_mem_congr rfl fun q _ => ?_
        have hs' := DiscEmbedding.intersectionSign_comp oM (σ := id) (τ := piece s none)
          (f := f) (g := G) (oA.preservesAt_id q.1) (hoT q.2) mdifferentiableAt_id (hpd none q.2)
          (h.smooth_disc.mdifferentiableAt one_ne_zero) (hGd.mdifferentiableAt one_ne_zero)
        rw [comp_id, hcomp none] at hs'
        exact hs'.symm
      have hsome : ∀ b, ∑ᶠ q ∈ pieceDomain R (some b), intersectionSign oA (sphereOrientation 2)
          oM f G q.1 (piece s (some b) q.2) = cond b 1 (-1) * ∑ᶠ p ∈
            (univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ ball (0 : ℂ) (R + 1),
            intersectionSign oA oC oM f (capMap Γ) p.1 p.2 := fun b => by
        rw [← (hsb b).2.2, mul_finsum_mem]
        refine finsum_mem_congr rfl fun q _ => ?_
        have hs' := DiscEmbedding.intersectionSign_comp oM (σ := id) (τ := piece s (some b))
          (f := f) (g := G) (oA.preservesAt_id q.1) (hoC b s hs0 q.2) mdifferentiableAt_id
          (hpd (some b) q.2)
          (h.smooth_disc.mdifferentiableAt one_ne_zero) (hGd.mdifferentiableAt one_ne_zero)
        rw [comp_id, hcomp (some b)] at hs'
        rw [show intersectionSign oA oC oM f (fun z => Γ (foldBranch b z s)) q.1 q.2 = _ from hs']
        cases b <;> simp [intersectionSign_neg_right]
      simp only [Fintype.sum_option, Fintype.sum_bool, hnone, hsome, cond_true, cond_false]
      ring
    · intro i j hij q hq q' hq' e
      exact ne_of_piece hij (fun b z hz => by
        simpa [abs_of_pos hs0] using hht b z s habs hz) hq hq' (congrArg Prod.snd e)

end SimplyConnectedFour
