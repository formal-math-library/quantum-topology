/-
Coordinates of a cobordism with corners near its side and near its source.
-/
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.Unoriented.TwoFaces
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.HalfLineProd
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.CollapsedGluing

/-!
# Coordinates near the side and near the source

The collar of the outgoing side of a cobordism with corners `W`, read with the distance `t` from
the side, the height `u` and the point `y` of the end, and the collar of the source, read with
the height `u`, are maps of real coordinates; near the corner they agree.

## Main definitions

* `sideCoord W`, `faceCoord W`: the two maps.

## Main results

* `exists_sideCoord_eq_faceCoord`: the two maps agree near the corner.
* `isLocalDiffeomorphAt_sideCoord`, `isLocalDiffeomorphAt_faceCoord`: they are local
  diffeomorphisms inside.
* `exists_sideCoord_eq_faceCoord_imp`: near the corner they meet nowhere else.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

open BordismB

variable {M N : ClosedOrientedManifold 1} {S S' : BordismB M N} (W : BordismB.TwoBordism S S')

/-- The point at distance `q.1` from the outgoing side, at height `q.2.1` over `q.2.2`. -/
def sideCoord (q : ℝ × ℝ × N.carrier) : W.carrier :=
  W.outCollar (halfLineMk q.1,
    (cylinderDiffeomorph N).symm (projIcc (0 : ℝ) 1 zero_le_one q.2.1, q.2.2))

/-- The point at height `q.1` over the point `q.2` of the source. -/
def faceCoord (q : ℝ × S.carrier) : W.carrier :=
  W.sourceCollar (halfLineMk (collarProfileInv q.1), q.2)

theorem continuous_sideCoord : Continuous (sideCoord W) :=
  W.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
    ((continuous_halfLineMk.comp continuous_fst).prodMk
      ((cylinderDiffeomorph N).symm.continuous.comp
      ((continuous_projIcc.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd))))

theorem continuousOn_faceCoord : ContinuousOn (faceCoord W) {q | q.1 < 1 / 2} :=
  W.isLocalDiffeomorph_sourceCollar.contMDiff.continuous.comp_continuousOn
    ((continuous_halfLineMk.comp_continuousOn (contDiffOn_collarProfileInv.continuousOn.comp
      continuous_fst.continuousOn fun _ h => h)).prodMk continuous_snd.continuousOn)

theorem sideCoord_zero_left (u : ℝ) (y : N.carrier) :
    sideCoord W (0, u, y) = sidePoint W (projIcc 0 1 zero_le_one u) y :=
  rfl

theorem faceCoord_zero_left (p : S.carrier) :
    faceCoord W (0, p) = W.sourceCollar (halfLineMk 0, p) := by
  simp [faceCoord, collarProfileInv]

/-- Coordinates near the side are unique. -/
theorem sideCoord_inj {t t' u u' : ℝ} {y y' : N.carrier} (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1)
    (h : sideCoord W (t, u, y) = sideCoord W (t', u', y')) : t = t' ∧ u = u' ∧ y = y' := by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (W.injective_outCollar h)
  obtain ⟨h₂, rfl⟩ := Prod.mk.inj ((cylinderDiffeomorph N).symm.injective h₂)
  have h₁' := congrArg halfLineCoord h₁
  rw [halfLineCoord_mk_of_nonneg ht, halfLineCoord_mk_of_nonneg ht'] at h₁'
  exact ⟨h₁', by simpa [projIcc_of_mem _ hu, projIcc_of_mem _ hu'] using congrArg Subtype.val h₂,
    rfl⟩

/-- Coordinates near the source are unique. -/
theorem faceCoord_inj {u u' : ℝ} {p p' : S.carrier} (hu : u ∈ Ico (0 : ℝ) (1 / 2))
    (hu' : u' ∈ Ico (0 : ℝ) (1 / 2)) (h : faceCoord W (u, p) = faceCoord W (u', p')) :
    u = u' ∧ p = p' := by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (W.injective_sourceCollar h)
  have h₁' := congrArg (collarProfile ∘ halfLineCoord) h₁
  simp only [comp_apply] at h₁'
  rw [halfLineCoord_mk_of_nonneg (collarProfileInv_nonneg hu.1 hu.2),
    halfLineCoord_mk_of_nonneg (collarProfileInv_nonneg hu'.1 hu'.2),
    collarProfile_collarProfileInv hu.2, collarProfile_collarProfileInv hu'.2] at h₁'
  exact ⟨h₁', h₂⟩

/-- Inside, the coordinates near the side are a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_sideCoord {t u : ℝ} (ht : 0 < t) (hu : u ∈ Ioo (0 : ℝ) 1)
    (y : N.carrier) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞
      (sideCoord W) (t, u, y) := by
  have h₁ : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡∂ (1 + 1)) ∞
      ((cylinderDiffeomorph N).symm ∘ Prod.map (projIcc (0 : ℝ) 1 zero_le_one) id) (u, y) :=
    IsLocalDiffeomorphAt.comp _ _
      (isRealCoord_real.isLocalDiffeomorphAt_prod (I := 𝓡 1) (N := N.carrier)
        (isRealCoord_Icc (a := 0) (b := 1)) (U := Ioo 0 1) (V := Ioo 0 1) isOpen_Ioo isOpen_Ioo
        (φ := id) (ψ := id) contDiffOn_id contDiffOn_id
        (fun s hs _ => ⟨hs, Ioo_subset_Icc_self hs⟩) (fun s hs _ => ⟨hs, mem_univ _⟩)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) (p := (u, y)) hu)
      ((cylinderDiffeomorph N).symm.isLocalDiffeomorph _)
  exact IsLocalDiffeomorphAt.comp _ _
    (IsLocalDiffeomorphAt.comp _ _
      (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph t).prodMap h₁)
      (isRealCoord_real.isLocalDiffeomorphAt_prod (I := 𝓡∂ (1 + 1))
        (N := (cylinder N).carrier) isRealCoord_halfLine (U := Ioi 0) (V := Ioi 0) isOpen_Ioi
        isOpen_Ioi (φ := id) (ψ := id) contDiffOn_id contDiffOn_id
        (fun s (hs : 0 < s) _ => ⟨hs, hs.le⟩) (fun s hs _ => ⟨hs, mem_univ _⟩)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) ht))
    (W.isLocalDiffeomorph_outCollar _)

/-- Inside, the coordinates near the source are a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_faceCoord {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) (1 / 2)) (p : S.carrier) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞
      (faceCoord W) (u, p) := by
  have h := isRealCoord_real.isLocalDiffeomorphAt_prod (I := 𝓡∂ (1 + 1)) (N := S.carrier)
    isRealCoord_halfLine (U := Ioo 0 (1 / 2)) (V := Ioi 0) isOpen_Ioo isOpen_Ioi
    (φ := collarProfileInv) (ψ := collarProfile)
    (contDiffOn_collarProfileInv.mono fun _ h => h.2)
    (contDiffOn_collarProfile.mono fun s (hs : (0 : ℝ) < s) => show -(1 / 2) < s by linarith)
    (fun s hs _ => ⟨div_pos hs.1 (by linarith [hs.2]), (collarProfileInv_nonneg hs.1.le hs.2)⟩)
    (fun s (hs : (0 : ℝ) < s) _ => ⟨⟨div_pos hs (by linarith), collarProfile_lt_half hs.le⟩,
      mem_univ _⟩)
    (fun s hs _ => collarProfile_collarProfileInv hs.2)
    (fun s (hs : (0 : ℝ) < s) _ => collarProfileInv_collarProfile (by linarith))
    (p := (u, p)) hu
  exact IsLocalDiffeomorphAt.comp _ _ h (W.isLocalDiffeomorph_sourceCollar _)

/-- Inside, the coordinates near the side give interior points. -/
theorem isInteriorPoint_sideCoord {t u : ℝ} (ht : 0 < t) (hu : u ∈ Ioo (0 : ℝ) 1)
    (y : N.carrier) : ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).IsInteriorPoint (sideCoord W (t, u, y)) :=
  ((isLocalDiffeomorphAt_sideCoord W ht hu y).isInteriorPoint_iff (by simp)).1
    BoundarylessManifold.isInteriorPoint

theorem collarProfileInv_le_two_mul {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1 / 4) :
    collarProfileInv u ≤ 2 * u := by
  rw [collarProfileInv, div_le_iff₀ (by linarith)]
  nlinarith

theorem cylinder_inCollar_inv {u : ℝ} (hu : u ∈ Ico (0 : ℝ) (1 / 2)) (y : N.carrier) :
    (cylinder N).inCollar (halfLineMk (collarProfileInv u), y) =
      (cylinderDiffeomorph N).symm (projIcc 0 1 zero_le_one u, y) := by
  refine (cylinderDiffeomorph N).injective ?_
  refine (cylinderDiffeomorph_inCollar N _).trans (Eq.trans ?_
    ((cylinderDiffeomorph N).apply_symm_apply _).symm)
  refine Prod.ext (Subtype.ext ?_) rfl
  rw [cylinderInCollar_fst, halfLineCoord_mk_of_nonneg (collarProfileInv_nonneg hu.1 hu.2),
    collarProfile_collarProfileInv hu.2, projIcc_of_mem _ ⟨hu.1, by linarith [hu.2]⟩]

/-- Near the corner the coordinates near the side are those near the source. -/
theorem exists_sideCoord_eq_faceCoord : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
    ∀ (t u : ℝ) (y : N.carrier), 0 ≤ t → t < ε → 0 ≤ u → u < ε →
      sideCoord W (t, u, y) = faceCoord W (u, S.outCollar (halfLineMk t, y)) := by
  obtain ⟨ε, hε, h⟩ := W.exists_sourceCollar_outCollar
  refine ⟨min (ε / 2) (1 / 4), lt_min (by linarith) (by norm_num), min_le_right _ _,
    fun t u y ht ht' hu hu' => ?_⟩
  have h4 : u < 1 / 4 := hu'.trans_le (min_le_right _ _)
  have hi := collarProfileInv_le_two_mul hu h4.le
  rw [faceCoord, h _ _ _ (show halfLineCoord _ < ε by
      rw [halfLineCoord_mk_of_nonneg (collarProfileInv_nonneg hu (by linarith))]
      linarith [hu'.trans_le (min_le_left (ε / 2) (1 / 4))])
    (show halfLineCoord _ < ε by
      rw [halfLineCoord_mk_of_nonneg ht]
      linarith [ht'.trans_le (min_le_left (ε / 2) (1 / 4))]),
    cylinder_inCollar_inv ⟨hu, by linarith⟩]
  rfl

/-- Near the corner of the target the side ends on the target. -/
theorem exists_sideCoord_one_eq : ∃ ε : ℝ, 0 < ε ∧
    ∀ (t : ℝ) (y : N.carrier), 0 ≤ t → t < ε →
      sideCoord W (t, 1, y) =
        W.targetCollar (halfLineMk 0, S'.outCollar (halfLineMk t, y)) := by
  obtain ⟨ε, hε, h⟩ := W.exists_targetCollar_outCollar
  refine ⟨ε, hε, fun t y ht ht' => ?_⟩
  rw [h _ _ _ (Unoriented.BordismB.TwoBordism.halfLineMk_zero_coord_lt hε)
    (show halfLineCoord _ < ε by rw [halfLineCoord_mk_of_nonneg ht]; exact ht'),
    cylinder_outCollar_zero]
  show W.outCollar (halfLineMk t, (cylinderDiffeomorph N).symm (projIcc 0 1 zero_le_one 1, y)) = _
  rw [projIcc_right]
  rfl

/-- The points near the side meet those near the source only at the corner, where the coordinates
agree. -/
theorem exists_sideCoord_eq_faceCoord_imp : ∃ e c : ℝ, 0 < e ∧ 0 < c ∧ c ≤ 1 / 4 ∧
    (∀ (t u : ℝ) (y : N.carrier), 0 ≤ t → t ≤ e → 0 ≤ u → u ≤ c →
      sideCoord W (t, u, y) = faceCoord W (u, S.outCollar (halfLineMk t, y))) ∧
    ∀ (t u u' : ℝ) (y : N.carrier) (p : S.carrier), t ∈ Icc 0 e → u ∈ Icc (0 : ℝ) 1 →
      u' ∈ Icc 0 c → sideCoord W (t, u, y) = faceCoord W (u', p) →
        u = u' ∧ p = S.outCollar (halfLineMk t, y) := by
  obtain ⟨ε, hε, hε4, hc⟩ := exists_sideCoord_eq_faceCoord W
  obtain ⟨ε', hε', ht⟩ := exists_sideCoord_one_eq W
  set e := min ε ε' / 2 with he
  have he0 : 0 < e := half_pos (lt_min hε hε')
  have heε : e < ε := (half_lt_self (lt_min hε hε')).trans_le (min_le_left _ _)
  have heε' : e < ε' := (half_lt_self (lt_min hε hε')).trans_le (min_le_right _ _)
  -- the part of the source collar that the high part of the side reaches
  let K : Set W.carrier := sideCoord W '' (Icc 0 e ×ˢ (Icc (ε / 2) 1 ×ˢ univ))
  let H : Set (ℝ × S.carrier) := (Icc 0 (1 / 4) ×ˢ univ) ∩ faceCoord W ⁻¹' K
  have hK : IsCompact K :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_univ)).image (continuous_sideCoord W)
  have hH : IsClosed H :=
    ((continuousOn_faceCoord W).mono fun q hq => show q.1 < 1 / 2 by
      linarith [hq.1.2]).preimage_isClosed_of_isClosed
        (isClosed_Icc.prod isClosed_univ) hK.isClosed
  have hHc : IsCompact H :=
    (isCompact_Icc.prod isCompact_univ).of_isClosed_subset hH inter_subset_left
  have h0 : (0 : ℝ) ∉ Prod.fst '' H := by
    rintro ⟨⟨u', p⟩, ⟨-, q, ⟨hqt, hqu, -⟩, hq⟩, rfl : u' = 0⟩
    obtain ⟨t, u, y⟩ := q
    rw [faceCoord_zero_left] at hq
    rcases hqt.1.eq_or_lt with rfl | ht0
    · rw [sideCoord_zero_left] at hq
      have := congrArg Subtype.val (exists_of_sourceCollar_eq_sidePoint W hq.symm).2
      rw [projIcc_of_mem _ ⟨by linarith [hqu.1], hqu.2⟩] at this
      exact absurd this (by simp only [Icc.coe_zero]; linarith [hqu.1])
    rcases hqu.2.eq_or_lt with rfl | hu1
    · rw [ht t y hqt.1 (hqt.2.trans_lt heε')] at hq
      exact disjoint_left.1 W.disjoint_range_sourceCollar_targetCollar ⟨_, hq.symm⟩ ⟨_, rfl⟩
    · have hb : sideCoord W (t, u, y) ∈ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary W.carrier := by
        rw [hq, W.boundary_eq]
        exact Or.inl (Or.inl ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩)
      exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb
        (isInteriorPoint_sideCoord W ht0 ⟨by linarith [hqu.1], hu1⟩ y)
  obtain ⟨c₀, hc₀, hball⟩ := Metric.mem_nhds_iff.1
    ((hHc.image continuous_fst).isClosed.isOpen_compl.mem_nhds h0)
  refine ⟨e, min (c₀ / 2) (ε / 2), he0, lt_min (half_pos hc₀) (half_pos hε),
    (min_le_right _ _).trans (by linarith), fun t u y ht0 hte hu0 huc =>
      hc t u y ht0 (hte.trans_lt heε) hu0 (by linarith [huc.trans (min_le_right (c₀ / 2) (ε / 2))]),
    fun t u u' y p ht' hu hu' h => ?_⟩
  have hu'4 : u' ≤ 1 / 4 := (hu'.2.trans (min_le_right _ _)).trans (by linarith)
  by_cases hlow : u < ε / 2
  · rw [hc t u y ht'.1 (ht'.2.trans_lt heε) hu.1 (by linarith)] at h
    obtain ⟨rfl, rfl⟩ := faceCoord_inj W ⟨hu.1, by linarith⟩ ⟨hu'.1, by linarith⟩ h
    exact ⟨rfl, rfl⟩
  · have hmem : u' ∈ Prod.fst '' H := ⟨(u', p), ⟨⟨⟨hu'.1, hu'4⟩, mem_univ _⟩,
      (t, u, y), ⟨ht', ⟨not_lt.1 hlow, hu.2⟩, mem_univ _⟩, h⟩, rfl⟩
    refine absurd hmem (hball ?_)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu'.1]
    linarith [hu'.2.trans (min_le_left (c₀ / 2) (ε / 2))]

end ShortProofs.TuraevViroExtended
