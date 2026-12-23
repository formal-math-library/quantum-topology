/-
Collars in planar regions with corners.
-/
import Canon.Bordism.OpenClosed.Collared
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.Bordism.CylinderOrientation
import Canon.Lemmas.Manifold.LevelBicollar.LevelManifold
import Canon.Lemmas.Manifold.Orientation.ProdSum
import Canon.Lemmas.Manifold.ShrunkCollar
import Canon.Lemmas.PlanarDomain.Collar
import Canon.Lemmas.PlanarDomain.CornerRegion
import Canon.Lemmas.Surface.IntervalCircle

/-!
# Collars in planar regions with corners

A collar of a one-manifold `N` in a subset `K` of the plane is an injective smooth map
`[0, ∞) × N → K` with open range and smooth local inverses. Round circles have polar collars and
segments have collars made from a band, a parametrisation `P (s, u)` of a neighbourhood of the
segment in `K` by `[0, δ) × [0, 1]`. An open-closed cobordism is built from a cornered region and
collars of its ends.

## Main definitions and results

* `OpenClosedBordism.IsRegionCollar K c`: `c` is a collar in `K`.
* `OpenClosedBordism.IsBand K δ U P Q`: `P` and `Q` parametrise the band `K ∩ U`.
* `OpenClosedBordism.exists_of_region`: the cobordism of a cornered region with collars.
-/

open Set Function Filter Topology Manifold PlanarDomain Module
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedBordism

open CompactOrientedCurve (circleVal intervalVal)

/-- The map `c` is a collar of the one-manifold `N` in the subset `K` of the plane. -/
structure IsRegionCollar {N : CompactOrientedCurve} (K : Set ℂ)
    (c : EuclideanHalfSpace 1 × N.carrier → ℂ) : Prop where
  injective : Injective c
  contMDiff : ContMDiff quarterPlane 𝓘(ℝ, ℂ) ∞ c
  mem : ∀ p, c p ∈ K
  exists_inverse : ∀ p, ∃ (U : Set ℂ) (φ : ℂ → EuclideanHalfSpace 1 × N.carrier), IsOpen U ∧
    c p ∈ U ∧ K ∩ U ⊆ range c ∧ ContMDiffOn 𝓘(ℝ, ℂ) quarterPlane ∞ φ (K ∩ U) ∧
    ∀ q, c q ∈ U → φ (c q) = q

/-- The collar of an empty one-manifold. -/
theorem IsRegionCollar.of_isEmpty {N : CompactOrientedCurve} [IsEmpty N.carrier] (K : Set ℂ)
    (c : EuclideanHalfSpace 1 × N.carrier → ℂ) : IsRegionCollar K c :=
  ⟨fun p => isEmptyElim p.2, fun p => isEmptyElim p.2, fun p => isEmptyElim p.2,
    fun p => isEmptyElim p.2⟩

/-- A map out of a half-infinite cylinder over the empty one-manifold preserves orientation. -/
theorem preserves_of_isEmpty {N : CompactOrientedCurve} [IsEmpty N.carrier]
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) (c : EuclideanHalfSpace 1 × N.carrier → ℂ) :
    (BordismB.halfLine.prod N.orientation).Preserves o c :=
  fun p => isEmptyElim p.2

/-- Collars of two one-manifolds with disjoint ranges make up one of their disjoint union. -/
theorem IsRegionCollar.elim {N N' : CompactOrientedCurve} {K : Set ℂ}
    {c : EuclideanHalfSpace 1 × N.carrier → ℂ} {c' : EuclideanHalfSpace 1 × N'.carrier → ℂ}
    (h : IsRegionCollar K c) (h' : IsRegionCollar K c') (hd : Disjoint (range c) (range c')) :
    IsRegionCollar (N := N.sum N') K (BordismB.elimCollar c c') where
  injective := by
    rintro ⟨t, b | b⟩ ⟨s, a | a⟩ hab
    · exact congrArg (fun q => (q.1, Sum.inl q.2)) (h.injective hab)
    · exact absurd ⟨_, hab.symm⟩ (Set.disjoint_left.1 hd (mem_range_self (t, b)))
    · exact absurd ⟨_, hab⟩ (Set.disjoint_left.1 hd (mem_range_self (s, a)))
    · exact congrArg (fun q => (q.1, Sum.inr q.2)) (h'.injective hab)
  contMDiff := by
    have e : BordismB.elimCollar c c' = Sum.elim c c' ∘
        Diffeomorph.prodSumDistrib (𝓡∂ 1) (𝓡∂ 1) N.carrier N'.carrier (EuclideanHalfSpace 1) ∞ := by
      funext p
      rcases p with ⟨t, b | b⟩ <;> rfl
    rw [e]
    exact (ContMDiff.sumElim h.contMDiff h'.contMDiff).comp (Diffeomorph.contMDiff _)
  mem := by
    rintro ⟨t, b | b⟩
    · exact h.mem (t, b)
    · exact h'.mem (t, b)
  exists_inverse := by
    rintro ⟨t, b | b⟩
    · obtain ⟨U, φ, hU, hpU, hsub, hφ, hφc⟩ := h.exists_inverse (t, b)
      refine ⟨U, fun z => ((φ z).1, Sum.inl (φ z).2), hU, hpU, fun z hz => ?_, ?_, ?_⟩
      · obtain ⟨⟨s, a⟩, rfl⟩ := hsub hz
        exact ⟨(s, Sum.inl a), rfl⟩
      · exact (contMDiff_fst.comp_contMDiffOn hφ).prodMk
          ((ContMDiff.inl (I := 𝓡∂ 1)).comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn hφ))
      · rintro ⟨s, a | a⟩ hq
        · exact congrArg (fun q => (q.1, Sum.inl q.2)) (hφc (s, a) hq)
        · exact absurd (mem_range_self (s, a)) (Set.disjoint_left.1 hd (hsub ⟨h'.mem (s, a), hq⟩))
    · obtain ⟨U, φ, hU, hpU, hsub, hφ, hφc⟩ := h'.exists_inverse (t, b)
      refine ⟨U, fun z => ((φ z).1, Sum.inr (φ z).2), hU, hpU, fun z hz => ?_, ?_, ?_⟩
      · obtain ⟨⟨s, a⟩, rfl⟩ := hsub hz
        exact ⟨(s, Sum.inr a), rfl⟩
      · exact (contMDiff_fst.comp_contMDiffOn hφ).prodMk
          ((ContMDiff.inr (I := 𝓡∂ 1)).comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn hφ))
      · rintro ⟨s, a | a⟩ hq
        · exact absurd (hsub ⟨h.mem (s, a), hq⟩) (Set.disjoint_left.1 hd (mem_range_self (s, a)))
        · exact congrArg (fun q => (q.1, Sum.inr q.2)) (hφc (s, a) hq)

/-- A collar made of two preserves orientation when both do. -/
theorem preserves_elimCollar {N N' : CompactOrientedCurve} {o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ}
    {c : EuclideanHalfSpace 1 × N.carrier → ℂ} {c' : EuclideanHalfSpace 1 × N'.carrier → ℂ}
    (h : (BordismB.halfLine.prod N.orientation).Preserves o c)
    (h' : (BordismB.halfLine.prod N'.orientation).Preserves o c') :
    (BordismB.halfLine.prod (N.sum N').orientation).Preserves o (BordismB.elimCollar c c') :=
  (Manifold.Orientation.preserves_prod_sum_iff _ _ _ _ _).2 ⟨h, h'⟩

/-! ### Polar collars -/

/-- The polar collar of the circle of radius `r` about `a`, outwards. -/
def holeMap (a : ℂ) (r : ℝ) (p : EuclideanHalfSpace 1 × CompactOrientedCurve.circle.carrier) : ℂ :=
  polar a r (halfLineCoord p.1, (OverHalfSpace.diffeomorph 1 Circle ∞).symm p.2)

/-- The polar collar of the unit circle, inwards. -/
def rimMap (p : EuclideanHalfSpace 1 × CompactOrientedCurve.circle.carrier) : ℂ :=
  polar 0 1 (-halfLineCoord p.1, (OverHalfSpace.diffeomorph 1 Circle ∞).symm p.2)

/-- At height zero the collar of a hole is the circle of centre `a` and radius `r`. -/
theorem holeMap_zero (a : ℂ) (r : ℝ) (x : CompactOrientedCurve.circle.carrier) :
    holeMap a r (halfLineMk 0, x) = a + (r : ℂ) * circleVal x := by
  simp [holeMap, polar, circleVal, kappa_zero]

/-- At height zero the collar of the rim is the unit circle. -/
theorem rimMap_zero (x : CompactOrientedCurve.circle.carrier) :
    rimMap (halfLineMk 0, x) = circleVal x := by
  simp [rimMap, polar, circleVal, kappa_zero]

/-- The identification of the circle over the half line with the circle, on a product. -/
theorem contMDiff_circleProd :
    ContMDiff quarterPlane ((𝓡∂ 1).prod (𝓡 1)) ∞
      (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1)
        (OverHalfSpace.diffeomorph 1 Circle ∞).symm) :=
  contMDiff_id.prodMap (OverHalfSpace.diffeomorph 1 Circle ∞).symm.contMDiff

/-- The identification of the circle over the half line with the circle preserves orientation. -/
theorem preserves_circleProd :
    (BordismB.halfLine.prod CompactOrientedCurve.circle.orientation).Preserves
      (BordismB.halfLine.prod Surface.circleOrientation)
      (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1)
        (OverHalfSpace.diffeomorph 1 Circle ∞).symm) :=
  Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.Preserves.id BordismB.halfLine)
    (ModelChange.preserves_equiv_symm (contMDiffOn_expChart 1 1) (contMDiffOn_expChart_symm 1 1)
      Surface.circleOrientation)
    mdifferentiable_id ((OverHalfSpace.diffeomorph 1 Circle ∞).symm.mdifferentiable (by simp))

/-- The outward polar collar preserves orientation. -/
theorem preserves_holeMap (a : ℂ) {r : ℝ} (hr : 0 < r) :
    (BordismB.halfLine.prod CompactOrientedCurve.circle.orientation).Preserves planeOrientation
      (holeMap a r) := fun p =>
  Manifold.Orientation.PreservesAt.comp (f := fun q : EuclideanHalfSpace 1 ×
      CompactOrientedCurve.circle.carrier =>
        (q.1, (OverHalfSpace.diffeomorph 1 Circle ∞).symm q.2))
    (g := fun q : EuclideanHalfSpace 1 × Circle => polar a r (halfLineCoord q.1, q.2))
    (preservesAt_polar a hr _) (preserves_circleProd p)
    ((contMDiff_polar_halfLineCoord a r).mdifferentiableAt (by simp))
    (contMDiff_circleProd.mdifferentiableAt (by simp))

/-- The inward polar collar reverses orientation. -/
theorem reverses_rimMap :
    (BordismB.halfLine.prod CompactOrientedCurve.circle.orientation).Reverses planeOrientation
      rimMap := fun p =>
  Manifold.Orientation.PreservesAt.comp (f := fun q : EuclideanHalfSpace 1 ×
      CompactOrientedCurve.circle.carrier =>
        (q.1, (OverHalfSpace.diffeomorph 1 Circle ∞).symm q.2))
    (g := fun q : EuclideanHalfSpace 1 × Circle => polar 0 1 (-halfLineCoord q.1, q.2))
    (preservesAt_neg_polar 0 one_pos _) (preserves_circleProd p)
    ((contMDiff_polar_neg_halfLineCoord 0 1).mdifferentiableAt (by simp))
    (contMDiff_circleProd.mdifferentiableAt (by simp))

/-- The outward polar collar of a hole is a collar in every set which is, in the annulus of the
hole, the outside of the hole. -/
theorem isRegionCollar_holeMap {K : Set ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hK : ∀ z : ℂ, r / 2 < ‖z - a‖ → ‖z - a‖ < 3 * r / 2 → (z ∈ K ↔ r ≤ ‖z - a‖)) :
    IsRegionCollar K (holeMap a r) := by
  set e := OverHalfSpace.diffeomorph 1 Circle ∞ with he
  have hU : IsOpen {z : ℂ | r / 2 < ‖z - a‖ ∧ ‖z - a‖ < 3 * r / 2} :=
    (isOpen_lt continuous_const ((continuous_id.sub continuous_const).norm)).inter
      (isOpen_lt ((continuous_id.sub continuous_const).norm) continuous_const)
  have hnonneg : ∀ z : ℂ, z ∈ K → r / 2 < ‖z - a‖ → ‖z - a‖ < 3 * r / 2 →
      0 ≤ (polarInv a r z).1 := by
    intro z hz h1 h2
    refine kappaInv_nonneg ?_ ?_
    · rw [le_div_iff₀ hr]
      linarith [(hK z h1 h2).1 hz]
    · rw [div_lt_iff₀ hr]
      linarith
  refine ⟨?_, (contMDiff_polar_halfLineCoord a r).comp contMDiff_circleProd, fun p => ?_,
    fun p => ⟨_, fun z => (halfLineMk (polarInv a r z).1, e (polarInv a r z).2), hU,
      norm_polar_sub_mem_Ioo a hr _, ?_, ?_, ?_⟩⟩
  · rintro ⟨s, x⟩ ⟨t, y⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (polar_injective a hr h)
    exact Prod.ext (by rw [← halfLineMk_coord s, h1, halfLineMk_coord]) (e.symm.injective h2)
  · obtain ⟨h1, h2⟩ := norm_polar_sub_mem_Ioo a hr (halfLineCoord p.1, e.symm p.2)
    refine (hK _ h1 h2).2 ?_
    rw [norm_polar_sub a hr]
    nlinarith [one_le_kappa_iff.2 (halfLineCoord_nonneg p.1)]
  · rintro z ⟨hzK, h1, h2⟩
    refine ⟨(halfLineMk (polarInv a r z).1, e (polarInv a r z).2), ?_⟩
    show polar a r (halfLineCoord (halfLineMk _), e.symm (e _)) = z
    rw [halfLineCoord_mk_of_nonneg (hnonneg z hzK h1 h2), e.symm_apply_apply]
    exact polar_polarInv a hr h1 h2
  · rintro z ⟨hzK, h1, h2⟩
    have hsm := contMDiffAt_polarInv a hr h1 h2
    refine ContMDiffWithinAt.prodMk ?_
      (e.contMDiff.contMDiffAt.comp_contMDiffWithinAt z hsm.snd.contMDiffWithinAt)
    rw [contMDiffWithinAt_iff_halfLineCoord_comp]
    refine hsm.fst.contMDiffWithinAt.congr ?_ ?_
    · rintro w ⟨hwK, h1', h2'⟩
      exact halfLineCoord_mk_of_nonneg (hnonneg w hwK h1' h2')
    · exact halfLineCoord_mk_of_nonneg (hnonneg z hzK h1 h2)
  · rintro ⟨s, x⟩ -
    show (halfLineMk (polarInv a r (polar a r (halfLineCoord s, e.symm x))).1,
      e (polarInv a r (polar a r (halfLineCoord s, e.symm x))).2) = (s, x)
    rw [polarInv_polar a hr, halfLineMk_coord]
    exact Prod.ext rfl (e.apply_symm_apply x)

/-- The inward polar collar of the unit circle is a collar in every set which is, in the annulus
`1 / 2 < ‖z‖ < 3 / 2`, the closed disc. -/
theorem isRegionCollar_rimMap {K : Set ℂ}
    (hK : ∀ z : ℂ, 1 / 2 < ‖z‖ → ‖z‖ < 3 / 2 → (z ∈ K ↔ ‖z‖ ≤ 1)) :
    IsRegionCollar K rimMap := by
  set e := OverHalfSpace.diffeomorph 1 Circle ∞ with he
  have hU : IsOpen {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 3 / 2} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hb : ∀ z : ℂ, 1 / 2 < ‖z‖ → ‖z‖ < 3 / 2 →
      (1 : ℝ) / 2 < ‖z - 0‖ ∧ ‖z - 0‖ < 3 * 1 / 2 := fun z h1 h2 => by
    rw [sub_zero]
    exact ⟨h1, by linarith⟩
  have hnonneg : ∀ z : ℂ, z ∈ K → 1 / 2 < ‖z‖ → ‖z‖ < 3 / 2 → 0 ≤ -(polarInv 0 1 z).1 := by
    intro z hz h1 h2
    have h3 := norm_polar_zero_one (polarInv 0 1 z)
    rw [polar_polarInv 0 one_pos (hb z h1 h2).1 (hb z h1 h2).2] at h3
    exact neg_nonneg.2 (kappa_le_one_iff.1 (h3 ▸ (hK z h1 h2).1 hz))
  have hmem : ∀ p : EuclideanHalfSpace 1 × CompactOrientedCurve.circle.carrier,
      1 / 2 < ‖rimMap p‖ ∧ ‖rimMap p‖ < 3 / 2 := fun p => by
    have h := norm_polar_sub_mem_Ioo 0 one_pos (-halfLineCoord p.1, e.symm p.2)
    rw [sub_zero, mul_one] at h
    exact h
  refine ⟨?_, (contMDiff_polar_neg_halfLineCoord 0 1).comp contMDiff_circleProd, fun p => ?_,
    fun p => ⟨_, fun z => (halfLineMk (-(polarInv 0 1 z).1), e (polarInv 0 1 z).2), hU,
      hmem p, ?_, ?_, ?_⟩⟩
  · rintro ⟨s, x⟩ ⟨t, y⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (polar_injective 0 one_pos h)
    exact Prod.ext (by rw [← halfLineMk_coord s, neg_injective h1, halfLineMk_coord])
      (e.symm.injective h2)
  · refine (hK _ (hmem p).1 (hmem p).2).2 ?_
    rw [rimMap, norm_polar_zero_one]
    exact kappa_le_one_iff.2 (neg_nonpos.2 (halfLineCoord_nonneg p.1))
  · rintro z ⟨hzK, h1, h2⟩
    refine ⟨(halfLineMk (-(polarInv 0 1 z).1), e (polarInv 0 1 z).2), ?_⟩
    show polar 0 1 (-halfLineCoord (halfLineMk _), e.symm (e _)) = z
    rw [halfLineCoord_mk_of_nonneg (hnonneg z hzK h1 h2), neg_neg, e.symm_apply_apply]
    exact polar_polarInv 0 one_pos (hb z h1 h2).1 (hb z h1 h2).2
  · rintro z ⟨hzK, h1, h2⟩
    have hsm := contMDiffAt_polarInv 0 one_pos (hb z h1 h2).1 (hb z h1 h2).2
    refine ContMDiffWithinAt.prodMk ?_
      (e.contMDiff.contMDiffAt.comp_contMDiffWithinAt z hsm.snd.contMDiffWithinAt)
    rw [contMDiffWithinAt_iff_halfLineCoord_comp]
    refine (contDiff_neg.contMDiff.contMDiffAt.comp z hsm.fst).contMDiffWithinAt.congr ?_ ?_
    · rintro w ⟨hwK, h1', h2'⟩
      exact halfLineCoord_mk_of_nonneg (hnonneg w hwK h1' h2')
    · exact halfLineCoord_mk_of_nonneg (hnonneg z hzK h1 h2)
  · rintro ⟨s, x⟩ -
    show (halfLineMk (-(polarInv 0 1 (polar 0 1 (-halfLineCoord s, e.symm x))).1),
      e (polarInv 0 1 (polar 0 1 (-halfLineCoord s, e.symm x))).2) = (s, x)
    rw [polarInv_polar 0 one_pos, neg_neg, halfLineMk_coord]
    exact Prod.ext rfl (e.apply_symm_apply x)

/-! ### Collars cut down -/

/-- A collar cut down to the height `δ` is a collar in every set which agrees with the given one
on an open set holding the part of the collar below that height. -/
theorem IsRegionCollar.shrunkCollar {N : CompactOrientedCurve} {K₀ K : Set ℂ}
    {c : EuclideanHalfSpace 1 × N.carrier → ℂ} (h : IsRegionCollar K₀ c) {δ : ℝ} (hδ : 0 < δ)
    {U₀ : Set ℂ} (hU₀ : IsOpen U₀) (hc : ∀ p, halfLineCoord p.1 < δ → c p ∈ U₀)
    (hK : ∀ z ∈ U₀, z ∈ K ↔ z ∈ K₀) : IsRegionCollar K (Manifold.shrunkCollar c δ) := by
  set φ := SmoothReparam.shrink δ with hφdef
  obtain ⟨hopen, ψ, hψ, hψφ⟩ := SmoothReparam.exists_contDiffOn_leftInverse
    (SmoothReparam.contDiff_shrink δ) (SmoothReparam.deriv_shrink_pos hδ)
  have hlt : ∀ t, halfLineCoord (halfLineMap φ t) < δ := halfLineCoord_halfLineMap_shrink_lt hδ
  have hcoord : ∀ t, halfLineCoord (halfLineMap φ t) = φ (halfLineCoord t) := fun t =>
    halfLineCoord_mk_of_nonneg (SmoothReparam.shrink_nonneg hδ (halfLineCoord_nonneg t))
  refine ⟨injective_shrunkCollar h.injective hδ, h.contMDiff.comp
    (isLocalDiffeomorph_prodMap_halfLineMap (J := 𝓡∂ 1) (SmoothReparam.contDiff_shrink δ)
      (SmoothReparam.deriv_shrink_pos hδ) (SmoothReparam.shrink_zero hδ)).contMDiff,
    fun p => (hK _ (hc _ (hlt p.1))).2 (h.mem _), fun p => ?_⟩
  obtain ⟨U, χ, hU, hpU, hsub, hχ, hχc⟩ := h.exists_inverse (halfLineMap φ p.1, p.2)
  have hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun z => halfLineCoord (χ z).1) (K₀ ∩ U) :=
    (contMDiff_halfLineCoord.comp contMDiff_fst).comp_contMDiffOn hχ
  obtain ⟨u, hu, hueq⟩ := (continuousOn_iff'.1 hf.continuousOn) (range φ) hopen
  have hiff : ∀ z ∈ K₀ ∩ U, halfLineCoord (χ z).1 ∈ range φ ↔ z ∈ u := fun z hz =>
    ⟨fun hr => ((Set.ext_iff.1 hueq z).1 ⟨hr, hz⟩).1,
      fun hr => ((Set.ext_iff.1 hueq z).2 ⟨hr, hz⟩).1⟩
  have hself : halfLineCoord (χ (c (halfLineMap φ p.1, p.2))).1 ∈ range φ := by
    rw [hχc _ hpU, hcoord]
    exact mem_range_self _
  have hK' : ∀ z ∈ K ∩ (U ∩ U₀ ∩ u), z ∈ K₀ ∩ U ∧ 0 ≤ ψ (halfLineCoord (χ z).1) ∧
      φ (ψ (halfLineCoord (χ z).1)) = halfLineCoord (χ z).1 := by
    rintro z ⟨hz, ⟨hzU, hz₀⟩, hzu⟩
    have hz' : z ∈ K₀ ∩ U := ⟨(hK z hz₀).1 hz, hzU⟩
    obtain ⟨t, ht⟩ := (hiff z hz').2 hzu
    rw [← ht, hψφ]
    refine ⟨hz', ?_, rfl⟩
    by_contra hneg
    have := SmoothReparam.strictMono_shrink hδ (not_le.1 hneg)
    rw [SmoothReparam.shrink_zero hδ, ← hφdef, ht] at this
    exact absurd (halfLineCoord_nonneg _) (not_le.2 this)
  refine ⟨U ∩ U₀ ∩ u, fun z => (halfLineMk (ψ (halfLineCoord (χ z).1)), (χ z).2),
    (hU.inter hU₀).inter hu,
    ⟨⟨hpU, hc _ (hlt p.1)⟩, (hiff _ ⟨h.mem _, hpU⟩).1 hself⟩, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨hz', h0, hψ'⟩ := hK' z hz
    refine ⟨(halfLineMk (ψ (halfLineCoord (χ z).1)), (χ z).2), ?_⟩
    obtain ⟨r, hr⟩ := hsub hz'
    show c (halfLineMap φ (halfLineMk (ψ (halfLineCoord (χ z).1))), (χ z).2) = z
    rw [halfLineMap_mk _ h0, hψ', halfLineMk_coord]
    rw [← hr, hχc r (by rw [hr]; exact hz'.2)]
  · intro z hz
    obtain ⟨hz', h0, -⟩ := hK' z hz
    refine ContMDiffWithinAt.prodMk ?_ ((contMDiff_snd.comp_contMDiffOn hχ z hz').mono
      fun w hw => (hK' w hw).1)
    rw [contMDiffWithinAt_iff_halfLineCoord_comp]
    refine (ContMDiffWithinAt.comp (g := ψ) (t := range φ) z
      ((hψ _ ((hiff z hz').2 hz.2.2)).contMDiffWithinAt) ((hf z hz').mono
        fun w hw => (hK' w hw).1) fun w hw => (hiff w (hK' w hw).1).2 hw.2.2).congr ?_ ?_
    · exact fun w hw => halfLineCoord_mk_of_nonneg (hK' w hw).2.1
    · exact halfLineCoord_mk_of_nonneg h0
  · rintro ⟨t, y⟩ hq
    show (halfLineMk (ψ (halfLineCoord (χ (c (halfLineMap φ t, y))).1)),
      (χ (c (halfLineMap φ t, y))).2) = (t, y)
    rw [hχc _ hq.1.1, hcoord, hψφ, halfLineMk_coord]

/-- The inward collar of the unit circle, cut down to the height `1 / 4`. -/
def thinRimMap : EuclideanHalfSpace 1 × CompactOrientedCurve.circle.carrier → ℂ :=
  Manifold.shrunkCollar rimMap (1 / 4)

/-- Below the height `1 / 4` the collar of the rim stays near the unit circle. -/
theorem norm_rimMap_gt {p : EuclideanHalfSpace 1 × CompactOrientedCurve.circle.carrier}
    (hp : halfLineCoord p.1 < 1 / 4) : 7 / 8 < ‖rimMap p‖ := by
  have hb : Real.arctan (halfLineCoord p.1) ≤ halfLineCoord p.1 := by
    have h := Real.le_tan (Real.arctan_nonneg.2 (halfLineCoord_nonneg p.1))
      (Real.arctan_lt_pi_div_two (halfLineCoord p.1))
    rwa [Real.tan_arctan] at h
  have h3 : Real.arctan (halfLineCoord p.1) / Real.pi < 1 / 8 := by
    rw [div_lt_iff₀ Real.pi_pos]
    linarith [Real.two_le_pi]
  rw [rimMap, norm_polar_zero_one, kappa_neg, kappa]
  linarith

/-- The thin collar of the rim stays near the unit circle. -/
theorem norm_thinRimMap_gt (p : EuclideanHalfSpace 1 × CompactOrientedCurve.circle.carrier) :
    7 / 8 < ‖thinRimMap p‖ :=
  norm_rimMap_gt (halfLineCoord_halfLineMap_shrink_lt (by norm_num) p.1)

/-- At height zero the thin collar of the rim is the unit circle. -/
theorem thinRimMap_zero (x : CompactOrientedCurve.circle.carrier) :
    thinRimMap (halfLineMk 0, x) = circleVal x := by
  rw [thinRimMap, Manifold.shrunkCollar_of_lt (by norm_num) (by norm_num [halfLineMk])]
  exact rimMap_zero x

/-- The thin collar of the rim is a collar in every set which is, near the unit circle, the
closed disc. -/
theorem isRegionCollar_thinRimMap {K : Set ℂ}
    (hK : ∀ z : ℂ, 7 / 8 < ‖z‖ → (z ∈ K ↔ ‖z‖ ≤ 1)) : IsRegionCollar K thinRimMap :=
  IsRegionCollar.shrunkCollar (K₀ := {z | ‖z‖ ≤ 1})
    (isRegionCollar_rimMap fun _ _ _ => Iff.rfl) (by norm_num)
    (isOpen_lt continuous_const continuous_norm) (fun _ hp => norm_rimMap_gt hp) fun z hz => hK z hz

/-- The thin collar of the rim reverses orientation. -/
theorem reverses_thinRimMap :
    (BordismB.halfLine.prod CompactOrientedCurve.circle.orientation).Reverses planeOrientation
      thinRimMap := fun p =>
  Manifold.Orientation.PreservesAt.comp
    (f := Prod.map (halfLineMap (SmoothReparam.shrink (1 / 4)))
      (id : CompactOrientedCurve.circle.carrier → _)) (g := rimMap)
    (reverses_rimMap _)
    (Manifold.Orientation.preserves_prodMap_halfLineMap CompactOrientedCurve.circle.orientation
      (SmoothReparam.contDiff_shrink _) (SmoothReparam.deriv_shrink_pos (by norm_num))
      (by norm_num : (0 : ℝ) < 1 / 16) (fun t ht => SmoothReparam.shrink_of_le (by norm_num)
        (by linarith)) p)
    (((contMDiff_polar_neg_halfLineCoord 0 1).comp contMDiff_circleProd).mdifferentiableAt
      (by simp))
    ((isLocalDiffeomorph_prodMap_halfLineMap (J := 𝓡∂ 1) (SmoothReparam.contDiff_shrink _)
      (SmoothReparam.deriv_shrink_pos (by norm_num))
      (SmoothReparam.shrink_zero (by norm_num))).contMDiff.mdifferentiableAt (by simp))

/-! ### Bands along segments -/

/-- The maps `P` and `Q` are inverse smooth parametrisations of the part of `K` in the open set
`U` by `[0, δ) × [0, 1]`. -/
structure IsBand (K : Set ℂ) (δ : ℝ) (U : Set ℂ) (P : ℝ × ℝ → ℂ) (Q : ℂ → ℝ × ℝ) : Prop where
  pos : 0 < δ
  isOpen : IsOpen U
  contDiffAt : ∀ q ∈ Ico 0 δ ×ˢ Icc 0 1, ContDiffAt ℝ ∞ P q
  mapsTo : MapsTo P (Ico 0 δ ×ˢ Icc 0 1) (K ∩ U)
  contDiffAt_inv : ∀ z ∈ K ∩ U, ContDiffAt ℝ ∞ Q z
  mapsTo_inv : MapsTo Q (K ∩ U) (Ico 0 δ ×ˢ Icc 0 1)
  leftInv : LeftInvOn Q P (Ico 0 δ ×ˢ Icc 0 1)
  rightInv : RightInvOn Q P (K ∩ U)

/-- The collar of a segment given by a band. -/
def bandMap (δ : ℝ) (P : ℝ × ℝ → ℂ)
    (p : EuclideanHalfSpace 1 × CompactOrientedCurve.interval.carrier) : ℂ :=
  P (2 * δ * BordismB.collarProfile (halfLineCoord p.1), intervalVal p.2)

/-- At height zero the collar of a band is the segment `s = 0` of its parametrisation. -/
theorem bandMap_zero (δ : ℝ) (P : ℝ × ℝ → ℂ) (x : CompactOrientedCurve.interval.carrier) :
    bandMap δ P (halfLineMk 0, x) = P (0, intervalVal x) := by
  simp [bandMap, BordismB.collarProfile_zero]

/-- The arguments of a band collar lie in the band of width `δ`. -/
theorem bandArg_mem {δ : ℝ} (hδ : 0 < δ) (s : EuclideanHalfSpace 1)
    (x : CompactOrientedCurve.interval.carrier) :
    (2 * δ * BordismB.collarProfile (halfLineCoord s), intervalVal x) ∈
      Ico 0 δ ×ˢ Icc (0 : ℝ) 1 := by
  refine ⟨⟨?_, ?_⟩, Subtype.prop (p := fun t : ℝ => t ∈ Icc (0 : ℝ) 1) x⟩
  · exact mul_nonneg (by linarith) (BordismB.collarProfile_nonneg (halfLineCoord_nonneg s))
  · have := BordismB.collarProfile_lt_half (halfLineCoord_nonneg s)
    show 2 * δ * BordismB.collarProfile (halfLineCoord s) < δ
    nlinarith

variable {K : Set ℂ} {δ : ℝ} {U : Set ℂ} {P : ℝ × ℝ → ℂ} {Q : ℂ → ℝ × ℝ}

/-- The range of the collar of a band is the band. -/
theorem range_bandMap (h : IsBand K δ U P Q) : range (bandMap δ P) = K ∩ U := by
  refine Subset.antisymm (range_subset_iff.2 fun p => h.mapsTo (bandArg_mem h.pos p.1 p.2)) ?_
  intro z hz
  obtain ⟨⟨h1, h2⟩, h3⟩ := h.mapsTo_inv hz
  have h4 : (Q z).1 / (2 * δ) < 1 / 2 := by
    rw [div_lt_iff₀ (by linarith [h.pos])]
    linarith
  refine ⟨(halfLineMk (BordismB.collarProfileInv ((Q z).1 / (2 * δ))), (⟨(Q z).2, h3⟩ :
    Icc (0 : ℝ) 1)), ?_⟩
  show P (2 * δ * BordismB.collarProfile
    (halfLineCoord (halfLineMk (BordismB.collarProfileInv ((Q z).1 / (2 * δ))))), (Q z).2) = z
  rw [halfLineCoord_mk_of_nonneg (BordismB.collarProfileInv_nonneg (div_nonneg h1
    (by linarith [h.pos])) h4), BordismB.collarProfile_collarProfileInv h4,
    mul_div_cancel₀ _ (by linarith [h.pos] : (2 * δ) ≠ 0)]
  exact h.rightInv hz

/-- The collar of a band is smooth. -/
theorem contMDiff_bandMap (h : IsBand K δ U P Q) :
    ContMDiff quarterPlane 𝓘(ℝ, ℂ) ∞ (bandMap δ P) := by
  intro p
  have h1 : ContMDiffAt quarterPlane 𝓘(ℝ, ℝ) ∞
      (fun p : EuclideanHalfSpace 1 × CompactOrientedCurve.interval.carrier =>
        2 * δ * BordismB.collarProfile (halfLineCoord p.1)) p := by
    have hmem : halfLineCoord p.1 ∈ Ioi (-(1 / 2) : ℝ) :=
      lt_of_lt_of_le (by norm_num) (halfLineCoord_nonneg p.1)
    have hc : ContDiffAt ℝ ∞ (fun t => 2 * δ * BordismB.collarProfile t) (halfLineCoord p.1) :=
      contDiffAt_const.mul
        ((BordismB.contDiffOn_collarProfile _ hmem).contDiffAt (Ioi_mem_nhds hmem))
    exact ContMDiffAt.comp (g := fun t => 2 * δ * BordismB.collarProfile t)
      (f := fun p : EuclideanHalfSpace 1 × CompactOrientedCurve.interval.carrier =>
        halfLineCoord p.1) p hc.contMDiffAt
      (contMDiff_halfLineCoord.comp contMDiff_fst).contMDiffAt
  have h2 : ContMDiffAt quarterPlane 𝓘(ℝ, ℝ) ∞
      (fun p : EuclideanHalfSpace 1 × CompactOrientedCurve.interval.carrier =>
        intervalVal p.2) p :=
    ((contMDiff_subtypeVal_Icc (n := ∞)).comp contMDiff_snd).contMDiffAt
  exact (h.contDiffAt _ (bandArg_mem h.pos p.1 p.2)).contMDiffAt.comp p (h1.prodMk_space h2)

/-- The collar of a band is a collar. -/
theorem isRegionCollar_bandMap (h : IsBand K δ U P Q) :
    IsRegionCollar K (bandMap δ P) := by
  have hδ2 : (0 : ℝ) < 2 * δ := by linarith [h.pos]
  have hsimp : ∀ z ∈ K ∩ U, (Q z).1 / (2 * δ) < 1 / 2 := fun z hz => by
    rw [div_lt_iff₀ hδ2]
    linarith [(h.mapsTo_inv hz).1.2]
  have hinv : ∀ p, (halfLineMk (BordismB.collarProfileInv ((Q (bandMap δ P p)).1 / (2 * δ))),
      (projIcc 0 1 zero_le_one (Q (bandMap δ P p)).2 : CompactOrientedCurve.interval.carrier)) =
        p := by
    rintro ⟨s, x⟩
    rw [bandMap, h.leftInv (bandArg_mem h.pos s x)]
    refine Prod.ext ?_ (projIcc_val zero_le_one _)
    show halfLineMk (BordismB.collarProfileInv
      (2 * δ * BordismB.collarProfile (halfLineCoord s) / (2 * δ))) = s
    rw [mul_div_cancel_left₀ _ hδ2.ne', BordismB.collarProfileInv_collarProfile
      (lt_of_lt_of_le (by norm_num) (halfLineCoord_nonneg s)), halfLineMk_coord]
  refine ⟨LeftInverse.injective (g := fun z =>
    (halfLineMk (BordismB.collarProfileInv ((Q z).1 / (2 * δ))),
      (projIcc 0 1 zero_le_one (Q z).2 : CompactOrientedCurve.interval.carrier))) hinv,
    contMDiff_bandMap h, fun p =>
    (h.mapsTo (bandArg_mem h.pos p.1 p.2)).1, fun p => ⟨U,
      fun z => (halfLineMk (BordismB.collarProfileInv ((Q z).1 / (2 * δ))),
        (projIcc 0 1 zero_le_one (Q z).2 : CompactOrientedCurve.interval.carrier)),
      h.isOpen, (h.mapsTo (bandArg_mem h.pos p.1 p.2)).2, (range_bandMap h).symm.subset, ?_,
      fun q _ => hinv q⟩⟩
  intro z hz
  refine ContMDiffWithinAt.prodMk ?_ ?_
  · rw [contMDiffWithinAt_iff_halfLineCoord_comp]
    have hq : ContDiffAt ℝ ∞ (fun w => BordismB.collarProfileInv ((Q w).1 / (2 * δ))) z :=
      ((BordismB.contDiffOn_collarProfileInv _ (hsimp z hz)).contDiffAt
        (Iio_mem_nhds (hsimp z hz))).comp (g := BordismB.collarProfileInv)
        (f := fun w => (Q w).1 / (2 * δ)) z ((h.contDiffAt_inv z hz).fst.div_const _)
    refine hq.contMDiffAt.contMDiffWithinAt.congr (fun w hw => ?_) ?_
    · exact halfLineCoord_mk_of_nonneg (BordismB.collarProfileInv_nonneg
        (div_nonneg (h.mapsTo_inv hw).1.1 hδ2.le) (hsimp w hw))
    · exact halfLineCoord_mk_of_nonneg (BordismB.collarProfileInv_nonneg
        (div_nonneg (h.mapsTo_inv hz).1.1 hδ2.le) (hsimp z hz))
  · exact (contMDiffOn_projIcc (Q z).2 (h.mapsTo_inv hz).2).comp z
      (h.contDiffAt_inv z hz).snd.contMDiffAt.contMDiffWithinAt
      fun w hw => (h.mapsTo_inv hw).2

/-- The plane coordinates `(t, u) ↦ t + i u` of the half strip `[0, ∞) × [0, 1]`. -/
def stripCoord (p : EuclideanHalfSpace 1 × CompactOrientedCurve.interval.carrier) : ℂ :=
  Complex.equivRealProdCLM.symm (halfLineCoord p.1, intervalVal p.2)

/-- The plane coordinates of the half strip are differentiable. -/
theorem mdifferentiable_stripCoord : MDifferentiable quarterPlane 𝓘(ℝ, ℂ) stripCoord :=
  (Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp
    ((contMDiff_halfLineCoord.comp contMDiff_fst).prodMk_space
      ((contMDiff_subtypeVal_Icc (n := ∞)).comp contMDiff_snd))).mdifferentiable (by simp)

/-- The differential of the identification of pairs of reals with the plane. -/
theorem hasMFDerivAt_equivRealProd_symm (q : ℝ × ℝ) :
    HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ)
      (fun q : ℝ × ℝ => Complex.equivRealProdCLM.symm q) q
      (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) := by
  rw [← modelWithCornersSelf_prod]
  exact (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.hasMFDerivAt

/-- The identification of the plane with pairs of reals preserves the standard orientations. -/
theorem preserves_equivRealProd_symm :
    (lineOrientation.prod lineOrientation).Preserves planeOrientation
      (fun q : ℝ × ℝ => Complex.equivRealProdCLM.symm q) := by
  intro q
  refine Manifold.Orientation.preservesAt_of_basis_det_pos
    finrank_real_prod_real Complex.finrank_real_complex
    (Basis.finTwoProd ℝ) Complex.basisOneI
    (_root_.Orientation.prod_singleton_orientation (R := ℝ)) (planeOrientation_toFun _) ?_
  have h1 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ)
      (fun q : ℝ × ℝ => Complex.equivRealProdCLM.symm q) q =
        (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) :=
    (hasMFDerivAt_equivRealProd_symm q).mfderiv
  rw [h1]
  have h2 : (Complex.basisOneI.det fun i =>
      (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) (Basis.finTwoProd ℝ i)) = 1 := by
    rw [basisOneI_det]
    simp [Complex.equivRealProdCLM_symm_apply]
  exact h2.symm ▸ one_pos

/-- The plane coordinates of the half strip preserve orientation. -/
theorem preserves_stripCoord :
    (BordismB.halfLine.prod CompactOrientedCurve.interval.orientation).Preserves planeOrientation
      stripCoord := by
  intro p
  have h1 : (BordismB.halfLine.prod CompactOrientedCurve.interval.orientation).Preserves
      (lineOrientation.prod lineOrientation)
      (Prod.map halfLineCoord (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) :=
    Manifold.Orientation.Preserves.prodMap preservesAt_halfLineCoord
      Manifold.Orientation.preserves_subtypeVal_Icc
      (contMDiff_halfLineCoord.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0))
      ((contMDiff_subtypeVal_Icc (n := 1)).mdifferentiable one_ne_zero)
  exact Manifold.Orientation.PreservesAt.comp (preserves_equivRealProd_symm _) (h1 p)
    (hasMFDerivAt_equivRealProd_symm _).mdifferentiableAt
    ((contMDiff_halfLineCoord.prodMap (contMDiff_subtypeVal_Icc (n := ∞))).mdifferentiableAt
      (by simp))

/-- The collar of a band preserves orientation where the partial derivatives of its
parametrisation form a positive basis, and reverses it where they form a negative one. -/
theorem preservesAt_bandMap (h : IsBand K δ U P Q)
    (p : EuclideanHalfSpace 1 × CompactOrientedCurve.interval.carrier) {a b : ℂ}
    (hP : HasFDerivAt P ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b)
      (2 * δ * BordismB.collarProfile (halfLineCoord p.1), intervalVal p.2)) :
    (0 < ((starRingEnd ℂ) a * b).im →
      (BordismB.halfLine.prod CompactOrientedCurve.interval.orientation).PreservesAt
        planeOrientation (bandMap δ P) p) ∧
    (((starRingEnd ℂ) a * b).im < 0 →
      (BordismB.halfLine.prod CompactOrientedCurve.interval.orientation).PreservesAt
        (-planeOrientation) (bandMap δ P) p) := by
  let F : ℂ → ℂ := fun w => P (2 * δ * BordismB.collarProfile w.re, w.im)
  obtain ⟨d, hd0, hd⟩ := BordismB.exists_hasDerivAt_collarProfile (halfLineCoord_nonneg p.1)
  have hre : (stripCoord p).re = halfLineCoord p.1 := by simp [stripCoord]
  have him : (stripCoord p).im = intervalVal p.2 := by simp [stripCoord]
  have hg : HasFDerivAt (fun w : ℂ => (2 * δ * BordismB.collarProfile w.re, w.im))
      (((2 * δ * d) • Complex.reCLM).prod Complex.imCLM) (stripCoord p) :=
    ((hd.const_mul (2 * δ)).comp_hasFDerivAt_of_eq (stripCoord p)
      (Complex.reCLM.hasFDerivAt (x := stripCoord p)) (hre.symm :)).prodMk
      Complex.imCLM.hasFDerivAt
  have hP' := hP
  rw [← hre, ← him] at hP'
  have hF : HasFDerivAt F (Complex.reCLM.smulRight ((2 * δ * d) • a) + Complex.imCLM.smulRight b)
      (stripCoord p) := (HasFDerivAt.comp (g := P)
      (f := fun w : ℂ => (2 * δ * BordismB.collarProfile w.re, w.im)) (stripCoord p) hP' hg).congr_fderiv
        (by
    ext v
    simp
    ring)
  have hFd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F (stripCoord p) :=
    hF.differentiableAt.mdifferentiableAt
  have e : bandMap δ P = F ∘ stripCoord := funext fun q => by simp [F, bandMap, stripCoord]
  have hm : ∀ w : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F (stripCoord p) w : ℂ) =
      w.re • ((2 * δ * d) • a) + w.im • b := fun w => by
    rw [mfderiv_eq_fderiv, hF.fderiv]
    rfl
  have hdet : (Complex.basisOneI.det fun i =>
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F (stripCoord p) (Complex.basisOneI i)) =
        2 * δ * d * ((starRingEnd ℂ) a * b).im := by
    refine ((congrArg (fun f => Complex.basisOneI.det f) (funext fun i => hm _)).trans
      (basisOneI_det _)).trans ?_
    simp
    ring
  have hpos : 0 < 2 * δ * d := mul_pos (by linarith [h.pos]) hd0
  refine ⟨fun hab => ?_, fun hab => ?_⟩ <;> rw [e] <;>
    refine Manifold.Orientation.PreservesAt.comp ?_ (preserves_stripCoord p) hFd
      (mdifferentiable_stripCoord p)
  · exact Manifold.Orientation.preservesAt_of_basis_det_pos Complex.finrank_real_complex
      Complex.finrank_real_complex Complex.basisOneI Complex.basisOneI (planeOrientation_toFun _)
      (planeOrientation_toFun _) (lt_of_lt_of_eq (mul_pos hpos hab) hdet.symm)
  · exact Manifold.Orientation.preservesAt_neg_of_basis_det_neg Complex.finrank_real_complex
      Complex.finrank_real_complex Complex.basisOneI Complex.basisOneI (planeOrientation_toFun _)
      (planeOrientation_toFun _) (lt_of_eq_of_lt hdet (mul_neg_of_pos_of_neg hpos hab))

/-! ### The cobordism of a region -/

/-- A cornered region of the plane with collars of two one-manifolds, the one orientation
preserving and the other reversing, whose corners are end points of the ends, is an open-closed
cobordism. -/
theorem exists_of_region {ι : Type*} [Finite ι] {k : ι → ℝ × ℝ × ℝ × ℝ} (h : IsCornered k)
    {R : ℝ} (hR : circlineRegion k ⊆ Metric.closedBall 0 R) {X Y : CompactOrientedCurve}
    {cin : EuclideanHalfSpace 1 × X.carrier → ℂ} {cout : EuclideanHalfSpace 1 × Y.carrier → ℂ}
    (hin : IsRegionCollar (circlineRegion k) cin) (hout : IsRegionCollar (circlineRegion k) cout)
    (hino : (BordismB.halfLine.prod X.orientation).Preserves planeOrientation cin)
    (houto : (BordismB.halfLine.prod Y.orientation).Reverses planeOrientation cout)
    (hd : Disjoint (range cin) (range cout))
    (hcorner : ∀ z ∈ circlineRegion k, ∀ i j, i ≠ j → circline (k i) z = 0 →
      circline (k j) z = 0 → (∃ x ∈ (𝓡∂ 1).boundary X.carrier, cin (halfLineMk 0, x) = z) ∨
        ∃ y ∈ (𝓡∂ 1).boundary Y.carrier, cout (halfLineMk 0, y) = z) :
    ∃ (W : OpenClosedBordism X Y) (ι : W.carrier → ℂ),
      IsSmoothDomain quarterPlane ι ∧ W.orientation.Preserves planeOrientation ι ∧
      range ι = circlineRegion k ∧ (∀ x, ι (W.inEnd x) = cin (halfLineMk 0, x)) ∧
      ∀ y, ι (W.outEnd y) = cout (halfLineMk 0, y) := by
  let _ := h.chartedSpace
  have hm : IsManifold quarterPlane ∞ (circlineRegion k) := h.isManifold
  have hm1 : IsManifold quarterPlane 1 (circlineRegion k) := h.isManifold_one
  have hcl : IsClosed (circlineRegion k) := by
    have e : circlineRegion k = ⋂ i, circline (k i) ⁻¹' Ici 0 := by
      ext z
      simp [circlineRegion]
    rw [e]
    exact isClosed_iInter fun i => isClosed_Ici.preimage (contDiff_circline _).continuous
  have : CompactSpace (circlineRegion k) := isCompact_iff_compactSpace.1
    ((isCompact_closedBall 0 R).of_isClosed_subset hcl hR)
  have hS := h.isSmoothDomain
  have hloc : ∀ {N : CompactOrientedCurve} {c : EuclideanHalfSpace 1 × N.carrier → ℂ}
      (hc : IsRegionCollar (circlineRegion k) c),
      IsLocalDiffeomorph quarterPlane quarterPlane ∞
        (fun p => (⟨c p, hc.mem p⟩ : circlineRegion k)) := by
    intro N c hc p
    obtain ⟨U, φ, hU, hpU, hsub, hφ, hφc⟩ := hc.exists_inverse p
    refine hS.isLocalDiffeomorphAt (γ := fun z => φ z) (S := c ⁻¹' U)
      (U := Subtype.val ⁻¹' U) (hU.preimage hc.contMDiff.continuous)
      (hU.preimage continuous_subtype_val) (fun q hq => hq) (fun z hz => ?_)
      (fun q hq => hφc q hq) (fun z hz => ?_) hc.contMDiff.contMDiffOn ?_ hpU
    · obtain ⟨q, hq⟩ := hsub ⟨z.2, hz⟩
      show c (φ z) ∈ U
      rw [← hq, hφc q (show c q ∈ U from hq.symm ▸ hz), hq]
      exact hz
    · obtain ⟨q, hq⟩ := hsub ⟨z.2, hz⟩
      refine Subtype.ext ?_
      show c (φ z) = z
      rw [← hq, hφc q (show c q ∈ U from hq.symm ▸ hz)]
    · exact hφ.comp hS.contMDiff.contMDiffOn fun z hz => ⟨z.2, hz⟩
  have hval := h.preserves_val
  refine ⟨{
    carrier := circlineRegion k
    orientation := h.orientation
    inEnd := fun x => ⟨cin (halfLineMk 0, x), hin.mem _⟩
    outEnd := fun y => ⟨cout (halfLineMk 0, y), hout.mem _⟩
    exists_collars := ⟨fun p => ⟨cin p, hin.mem p⟩, fun p => ⟨cout p, hout.mem p⟩,
      ⟨hloc hin, fun p q hpq => hin.injective (congrArg Subtype.val hpq),
        fun p => Manifold.Orientation.PreservesAt.of_comp_left (hval _) (hino p)
          ((hS.contMDiff _).mdifferentiableAt (by simp)) ((hloc hin p).mdifferentiableAt (by simp)),
        fun _ => rfl⟩,
      ⟨hloc hout, fun p q hpq => hout.injective (congrArg Subtype.val hpq),
        fun p => Manifold.Orientation.PreservesAt.of_comp_left (hval _).neg (houto p)
          ((hS.contMDiff _).mdifferentiableAt (by simp))
          ((hloc hout p).mdifferentiableAt (by simp)),
        fun _ => rfl⟩,
      Set.disjoint_left.2 fun z ⟨p, hp⟩ ⟨q, hq⟩ =>
        Set.disjoint_left.1 hd ⟨p, congrArg Subtype.val hp⟩ ⟨q, congrArg Subtype.val hq⟩⟩
    corner_mem := fun w hw => by
      obtain ⟨i, j, hij, hi, hj⟩ := h.exists_two_of_isCornerPoint w hw
      rcases hcorner w w.2 i j hij hi hj with ⟨x, hx, hxw⟩ | ⟨y, hy, hyw⟩
      · exact Or.inl ⟨x, hx, Subtype.ext hxw⟩
      · exact Or.inr ⟨y, hy, Subtype.ext hyw⟩ }, Subtype.val, hS, hval,
    Subtype.range_coe, fun _ => rfl, fun _ => rfl⟩

end OpenClosedBordism
