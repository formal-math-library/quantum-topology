/-
The result of a Dehn surgery on a knot is a 3-manifold.
-/
import Canon.Lemmas.Manifold3.DehnSurgeryTube
import Canon.Lemmas.Knot.MeridianHomology
import Canon.Lemmas.Topology.SolidTorusRadial
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The result of a Dehn surgery on a knot is a 3-manifold

A result of a Dehn surgery on a knot in a Hausdorff 3-manifold is homeomorphic to the space
obtained by gluing a solid torus to the exterior along a parametrisation of the boundary torus of
the tube. Away from the seam this space looks like the exterior or like the open solid torus, and
the seam has a two-sided collar, built from the radial collar of the boundary torus in the
exterior and the radial collar of the boundary of the solid torus.

* `Manifold3.nonempty_chartedSpace_of_forall_exists`,
  `Manifold3.exists_openPartialHomeomorph_of_isOpenEmbedding`: charts from local homeomorphisms
  and along open embeddings.
* `Knot.Tube.radialCollar`, `Knot.Tube.exists_isOpenEmbedding_collar`: a boundary torus of a tube
  has an open collar in the exterior.
* `Manifold3.exists_openPartialHomeomorph_gluedSpace`: the glued space is locally homeomorphic to
  the Euclidean 3-space.
* `Manifold3.IsDehnSurgery.nonempty_chartedSpace`: a result of a Dehn surgery on a knot in a
  Hausdorff 3-manifold has an atlas of charts with values in `ℝ³`.
* `Manifold3.IsDehnSurgery.compactSpace_and_t2Space`: a result of a Dehn surgery on a knot in a
  compact Hausdorff 3-manifold is compact and Hausdorff.
-/

open scoped Manifold NNReal
open Set Metric Topology

namespace Manifold3

section Charts

variable {X Y H : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace H]

/-- A space that is locally homeomorphic to `H` carries an atlas of charts with values in `H`. -/
theorem nonempty_chartedSpace_of_forall_exists
    (h : ∀ y : Y, ∃ e : OpenPartialHomeomorph Y H, y ∈ e.source) : Nonempty (ChartedSpace H Y) := by
  choose e he using h
  exact ⟨{
    atlas := range e
    chartAt := e
    mem_chart_source := he
    chart_mem_atlas := fun y => mem_range_self y }⟩

/-- If a space is locally homeomorphic to `H`, so is the image of an open embedding of it, at
each of its points. -/
theorem exists_openPartialHomeomorph_of_isOpenEmbedding {f : X → Y} (hf : IsOpenEmbedding f)
    (x : X) (h : ∃ e : OpenPartialHomeomorph X H, x ∈ e.source) :
    ∃ e : OpenPartialHomeomorph Y H, f x ∈ e.source := by
  obtain ⟨e, he⟩ := h
  have : Nonempty X := ⟨x⟩
  refine ⟨(hf.toOpenPartialHomeomorph f).symm.trans e, ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨by simp, ?_⟩
  rw [mem_preimage, hf.toOpenPartialHomeomorph_left_inv]
  exact he

/-- A space with an open embedding into a space with charts in `H` is locally homeomorphic to
`H`. -/
theorem exists_openPartialHomeomorph_of_isOpenEmbedding_chartedSpace [ChartedSpace H Y]
    {f : X → Y} (hf : IsOpenEmbedding f) (x : X) :
    ∃ e : OpenPartialHomeomorph X H, x ∈ e.source := by
  have : Nonempty X := ⟨x⟩
  refine ⟨(hf.toOpenPartialHomeomorph f).trans (chartAt H (f x)), ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨by simp, by simp⟩

end Charts

/-- The product of the line and the torus `S¹ × S¹` is locally homeomorphic to the Euclidean
3-space. -/
theorem exists_openPartialHomeomorph_real_prod_torus (x : ℝ × (Circle × Circle)) :
    ∃ e : OpenPartialHomeomorph (ℝ × (Circle × Circle)) (EuclideanSpace ℝ (Fin 3)),
      x ∈ e.source := by
  have hrank : Module.finrank ℝ (ℝ × (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp
  let Φ : (ℝ × (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) ≃L[ℝ]
      EuclideanSpace ℝ (Fin 3) := ContinuousLinearEquiv.ofFinrankEq hrank
  let e₁ := chartAt (ModelProd ℝ (ModelProd (EuclideanSpace ℝ (Fin 1))
    (EuclideanSpace ℝ (Fin 1)))) x
  refine ⟨e₁.trans Φ.toHomeomorph.toOpenPartialHomeomorph, ?_⟩
  rw [OpenPartialHomeomorph.trans_source]
  exact ⟨mem_chart_source _ x, by simp⟩

end Manifold3

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The radial collar of the `i`-th solid torus of a tube: at time `s ≥ 0` the point
`T i (t, w)` is moved to `T i (t, (1 + s) w)`. -/
noncomputable def radialCollar (T : Tube L) (i : Fin n) (x : ℝ≥0 × Set.range (T i)) : M :=
  T.setDisc i (x.2, ((1 : ℝ) + x.1) • T.discCoord i x.2)

/-- The radial collar moves the point `T i (t, w)` to `T i (t, (1 + s) w)`. -/
theorem radialCollar_rangeMap (T : Tube L) (i : Fin n) (s : ℝ≥0) (p : ℝ × ℂ) :
    T.radialCollar i (s, T.rangeMap i p) = T i (p.1, ((1 : ℝ) + s) • p.2) := by
  rw [radialCollar, discCoord_rangeMap, setDisc_rangeMap]

/-- The radial collar is continuous. -/
theorem continuous_radialCollar (T : Tube L) (i : Fin n) : Continuous (T.radialCollar i) :=
  (T.continuous_setDisc i).comp (continuous_snd.prodMk
    ((continuous_const.add (NNReal.continuous_coe.comp continuous_fst)).smul
      ((T.continuous_discCoord i).comp continuous_snd)))

/-- In a Hausdorff manifold, a boundary torus of a tube has an open collar in the exterior: a
parametrisation `φ` of the torus by `S¹ × S¹` extends to an open embedding `κ` of
`[0, ∞) × (S¹ × S¹)` into the exterior with `κ (0, y) = φ y`, which pushes the torus radially
away from the link, inside the image of the `i`-th map of the tube. -/
theorem exists_isOpenEmbedding_collar [T2Space M] (T : Tube L) (i : Fin n)
    {φ : Circle × Circle → T.exterior} (hφ : Continuous φ) (hinj : Function.Injective φ)
    (hrange : range φ = Subtype.val ⁻¹' T.boundaryTorus i) :
    ∃ κ : ℝ≥0 × (Circle × Circle) → T.exterior, IsOpenEmbedding κ ∧ (∀ y, κ (0, y) = φ y) ∧
      ∀ x, (κ x : M) ∈ range (T i) := by
  have hrep : ∀ y, ∃ t w, ‖w‖ = 1 ∧ (φ y : M) = T i (t, w) := fun y => by
    have h : φ y ∈ Subtype.val ⁻¹' T.boundaryTorus i := hrange ▸ mem_range_self y
    obtain ⟨⟨t, w⟩, ⟨-, hw⟩, hp⟩ := h
    exact ⟨t, w, by simpa using hw, hp.symm⟩
  have hmem : ∀ y, (φ y : M) ∈ range (T i) := fun y => by
    obtain ⟨t, w, -, h⟩ := hrep y
    exact ⟨(t, w), h.symm⟩
  have hval : ∀ (s : ℝ≥0) y t w, (φ y : M) = T i (t, w) →
      T.radialCollar i (s, ⟨φ y, hmem y⟩) = T i (t, ((1 : ℝ) + s) • w) := by
    intro s y t w h
    have h' : (⟨φ y, hmem y⟩ : range (T i)) = T.rangeMap i (t, w) := Subtype.ext h
    rw [h', radialCollar_rangeMap]
  have hext : ∀ x : ℝ≥0 × (Circle × Circle),
      T.radialCollar i (x.1, ⟨φ x.2, hmem x.2⟩) ∈ T.exterior := by
    rintro ⟨s, y⟩
    obtain ⟨t, w, hw, h⟩ := hrep y
    have hs : (0 : ℝ) ≤ 1 + s := by positivity
    rw [hval s y t w h, T.apply_mem_exterior_iff, norm_smul, hw, mul_one,
      Real.norm_of_nonneg hs]
    linarith [s.coe_nonneg]
  let κ : ℝ≥0 × (Circle × Circle) → T.exterior := fun x =>
    ⟨T.radialCollar i (x.1, ⟨φ x.2, hmem x.2⟩), hext x⟩
  have hκ : ∀ (s : ℝ≥0) y t w, (φ y : M) = T i (t, w) →
      (κ (s, y) : M) = T i (t, ((1 : ℝ) + s) • w) := hval
  have hcont : Continuous κ :=
    Continuous.subtype_mk ((T.continuous_radialCollar i).comp (continuous_fst.prodMk
      (Continuous.subtype_mk (continuous_subtype_val.comp (hφ.comp continuous_snd)) _))) _
  have hκinj : Function.Injective κ := by
    rintro ⟨s, y⟩ ⟨s', y'⟩ h
    obtain ⟨t, w, hw, hy⟩ := hrep y
    obtain ⟨t', w', hw', hy'⟩ := hrep y'
    have h1 : T i (t, ((1 : ℝ) + s) • w) = T i (t', ((1 : ℝ) + s') • w') := by
      rw [← hκ s y t w hy, ← hκ s' y' t' w' hy', h]
    obtain ⟨-, h2, k, hk⟩ := T.injective h1
    have hs0 : (0 : ℝ) < 1 + s := by positivity
    have hs0' : (0 : ℝ) < 1 + s' := by positivity
    have h3 : (1 : ℝ) + s = 1 + s' := by
      have h4 := congrArg norm h2
      rwa [norm_smul, norm_smul, hw, hw', mul_one, mul_one, Real.norm_of_nonneg hs0.le,
        Real.norm_of_nonneg hs0'.le] at h4
    have hs : s = s' := NNReal.eq (by linarith)
    have hw2 : w = w' := by
      rw [h3] at h2
      exact smul_right_injective ℂ hs0'.ne' h2
    have hφy : φ y = φ y' := Subtype.ext (by
      rw [hy, hy', hw2, show t = t' + k * (2 * Real.pi) by linarith, T.apply_add_int_mul])
    rw [hs, hinj hφy]
  have hopen : IsOpenMap κ := by
    intro U hU
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨⟨s₀, y₀⟩, hp₀, rfl⟩
    let S : ℝ≥0 := s₀ + 1
    let K : Set (ℝ≥0 × (Circle × Circle)) := Iic S ×ˢ univ
    have hK : IsCompact K := by
      have h : Iic S = Icc 0 S := by
        ext x
        simp
      exact (h ▸ isCompact_Icc).prod isCompact_univ
    have hC : IsClosed (κ '' (K ∩ Uᶜ)) :=
      ((hK.inter_right hU.isClosed_compl).image hcont).isClosed
    let V : Set T.exterior := Subtype.val ⁻¹' (T i '' (univ ×ˢ ball (0 : ℂ) (1 + S)))
    have hV : IsOpen V :=
      ((T.isOpenMap i) _ (isOpen_univ.prod isOpen_ball)).preimage continuous_subtype_val
    have hsub : V ∩ (κ '' (K ∩ Uᶜ))ᶜ ⊆ κ '' U := by
      rintro x ⟨⟨⟨t, w⟩, ⟨-, hw⟩, hx⟩, hxC⟩
      have hw1 : 1 ≤ ‖w‖ := by
        have h := x.2
        rwa [← hx, T.apply_mem_exterior_iff] at h
      have hw2 : ‖w‖ < 1 + S := by simpa using hw
      have hw0 : ‖w‖ ≠ 0 := by linarith
      have hb : T i (t, (‖w‖⁻¹ : ℝ) • w) ∈ T.boundaryTorus i := by
        rw [T.apply_mem_boundaryTorus_iff]
        refine ⟨rfl, ?_⟩
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0]
      obtain ⟨y, hy⟩ : (⟨T i (t, (‖w‖⁻¹ : ℝ) • w),
          T.boundaryTorus_subset_exterior i hb⟩ : T.exterior) ∈ range φ := by
        rw [hrange]
        exact hb
      have hy' : (φ y : M) = T i (t, (‖w‖⁻¹ : ℝ) • w) := congrArg Subtype.val hy
      let s : ℝ≥0 := ⟨‖w‖ - 1, by linarith⟩
      have hκx : κ (s, y) = x := by
        refine Subtype.ext ?_
        rw [hκ s y t _ hy', ← hx, smul_smul]
        have h1 : ((1 : ℝ) + (s : ℝ)) * ‖w‖⁻¹ = 1 := by
          show ((1 : ℝ) + (‖w‖ - 1)) * ‖w‖⁻¹ = 1
          rw [add_sub_cancel, mul_inv_cancel₀ hw0]
        rw [h1, one_smul]
      have hsK : ((s, y) : ℝ≥0 × (Circle × Circle)) ∈ K := by
        refine ⟨?_, mem_univ _⟩
        show s ≤ S
        rw [← NNReal.coe_le_coe]
        show ‖w‖ - 1 ≤ (S : ℝ)
        linarith
      refine ⟨(s, y), ?_, hκx⟩
      by_contra hnU
      exact hxC ⟨(s, y), ⟨hsK, hnU⟩, hκx⟩
    refine Filter.mem_of_superset ((hV.inter hC.isOpen_compl).mem_nhds ⟨?_, ?_⟩) hsub
    · obtain ⟨t, w, hw, hy⟩ := hrep y₀
      have hs : (0 : ℝ) ≤ 1 + s₀ := by positivity
      refine ⟨(t, ((1 : ℝ) + s₀) • w), ⟨mem_univ _, ?_⟩, (hκ s₀ y₀ t w hy).symm⟩
      rw [mem_ball_zero_iff, norm_smul, hw, mul_one, Real.norm_of_nonneg hs]
      show (1 : ℝ) + s₀ < 1 + ((s₀ + 1 : ℝ≥0) : ℝ)
      push_cast
      linarith
    · rintro ⟨p, ⟨-, hpU⟩, hp⟩
      exact hpU (hκinj hp ▸ hp₀)
  refine ⟨κ, .of_continuous_injective_isOpenMap hcont hκinj hopen, fun y => Subtype.ext ?_,
    fun x => ?_⟩
  · show T.radialCollar i (0, ⟨φ y, hmem y⟩) = φ y
    rw [radialCollar]
    simp [T.setDisc_discCoord]
  · obtain ⟨t, w, -, h⟩ := hrep x.2
    exact ⟨(t, ((1 : ℝ) + x.1) • w), (hκ x.1 x.2 t w h).symm⟩

end Knot.Tube

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The space obtained by gluing a solid torus to the exterior of a knot in a Hausdorff
3-manifold, along a parametrisation of the boundary torus of a tube, is locally homeomorphic to
the Euclidean 3-space: away from the seam it looks like the exterior or like the open solid
torus, and the seam has a two-sided collar. -/
theorem exists_openPartialHomeomorph_gluedSpace [T2Space M] {K : Knot.Link (𝓡 3) M 1}
    (T : Knot.Tube K) {φ : Circle × Circle → T.exterior} (hφ : IsClosedEmbedding φ)
    (hrange : range φ = Subtype.val ⁻¹' T.boundaryTorus 0)
    (x : GluedSpace φ torusToSolidTorus) :
    ∃ e : OpenPartialHomeomorph (GluedSpace φ torusToSolidTorus) (EuclideanSpace ℝ (Fin 3)),
      x ∈ e.source := by
  have hb : IsClosedEmbedding torusToSolidTorus :=
    ⟨isEmbedding_torusToSolidTorus, by
      rw [range_torusToSolidTorus]
      exact isClosed_eq (by fun_prop) continuous_const⟩
  obtain ⟨κ, hκ, hκ0, -⟩ := T.exists_isOpenEmbedding_collar 0 hφ.continuous hφ.injective hrange
  rcases GluedSpace.exists_eq_inl_compl_or_bicollar_or_inr_compl (c₁ := κ)
    (c₂ := Complex.solidTorusCollar) hκ0 x with ⟨u, rfl⟩ | ⟨p, rfl⟩ | ⟨v, rfl⟩
  · refine exists_openPartialHomeomorph_of_isOpenEmbedding
      (GluedSpace.isOpenEmbedding_inl_compl hφ hb) u ?_
    have hf : IsOpenEmbedding
        (fun x : ((range φ)ᶜ : Set T.exterior) => ((x : T.exterior) : M)) := by
      refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
      have hr : range (fun x : ((range φ)ᶜ : Set T.exterior) => ((x : T.exterior) : M)) =
          T.closedTubeᶜ := by
        ext m
        constructor
        · rintro ⟨x, rfl⟩ hm
          rw [T.closedTube_eq] at hm
          rcases hm with hm | hm
          · exact x.1.2 hm
          · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
            rw [Subsingleton.elim i 0] at hi
            exact x.2 ((Set.ext_iff.1 hrange _).2 hi)
        · intro hm
          have hext : m ∈ T.exterior := fun h => hm (by
            rw [T.closedTube_eq]
            exact Or.inl h)
          refine ⟨⟨⟨m, hext⟩, fun h => hm ?_⟩, rfl⟩
          rw [hrange] at h
          rw [T.closedTube_eq]
          exact Or.inr (mem_iUnion.2 ⟨0, h⟩)
      rw [hr]
      exact T.isCompact_closedTube.isClosed.isOpen_compl
    exact exists_openPartialHomeomorph_of_isOpenEmbedding_chartedSpace hf u
  · exact exists_openPartialHomeomorph_of_isOpenEmbedding
      (GluedSpace.isOpenEmbedding_bicollar hφ.injective hb.injective hκ
        Complex.isOpenEmbedding_solidTorusCollar hκ0 Complex.solidTorusCollar_zero) p
      (exists_openPartialHomeomorph_real_prod_torus p)
  · refine exists_openPartialHomeomorph_of_isOpenEmbedding
      (GluedSpace.isOpenEmbedding_inr_compl hφ hb) v ?_
    have hf : IsOpenEmbedding
        (fun z : ((range torusToSolidTorus)ᶜ : Set (closedBall (0 : ℂ) 1 × Circle)) =>
          T.solidTorusMap 0 (z : closedBall (0 : ℂ) 1 × Circle)) := by
      refine ⟨(T.isClosedEmbedding_solidTorusMap 0).isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
      have hr : range (fun z : ((range torusToSolidTorus)ᶜ :
          Set (closedBall (0 : ℂ) 1 × Circle)) =>
            T.solidTorusMap 0 (z : closedBall (0 : ℂ) 1 × Circle)) =
          T 0 '' (univ ×ˢ ball (0 : ℂ) 1) := by
        ext m
        constructor
        · rintro ⟨z, rfl⟩
          have h1 : ‖(z.1.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.1.1.2
          have h2 : ‖(z.1.1 : ℂ)‖ ≠ 1 := fun h =>
            z.2 ((Set.ext_iff.1 range_torusToSolidTorus _).2 h)
          exact ⟨(Complex.arg (z.1.2 : ℂ), (z.1.1 : ℂ)),
            ⟨mem_univ _, mem_ball_zero_iff.2 (lt_of_le_of_ne h1 h2)⟩, rfl⟩
        · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
          have hw' : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
          refine ⟨⟨(⟨w, mem_closedBall_zero_iff.2 hw'.le⟩, Circle.exp t), fun h => ?_⟩, ?_⟩
          · rw [range_torusToSolidTorus] at h
            exact hw'.ne h
          · exact T.solidTorusMap_exp 0 _ t
      rw [hr]
      exact T.isOpenMap 0 _ (isOpen_univ.prod isOpen_ball)
    exact exists_openPartialHomeomorph_of_isOpenEmbedding_chartedSpace hf v

/-- A result of a Dehn surgery on a knot in a Hausdorff 3-manifold is homeomorphic to the space
obtained by gluing a solid torus to the exterior along a parametrisation of the boundary torus
of the tube. -/
theorem IsDehnSurgery.exists_homeomorph_gluedSpace [T2Space M] {K : Knot.Link (𝓡 3) M 1}
    {T : Knot.Tube K} {p q : Fin 1 → ℤ} {W : Type*} [TopologicalSpace W]
    (h : IsDehnSurgery T p q W) :
    ∃ φ : Circle × Circle → T.exterior, IsClosedEmbedding φ ∧
      range φ = Subtype.val ⁻¹' T.boundaryTorus 0 ∧
      Nonempty (GluedSpace φ torusToSolidTorus ≃ₜ W) := by
  obtain ⟨φ, hφ, hrange, hcurve⟩ := T.exists_isClosedEmbedding_torus 0 (h.isCoprime 0)
  have hp : p = fun _ => p 0 := funext fun i => by rw [Subsingleton.elim i 0]
  have hq : q = fun _ => q 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [hp, hq] at h
  exact ⟨φ, hφ, hrange, h.nonempty_homeomorph_gluedSpace hφ.isEmbedding hrange hcurve⟩

/-- A result of a Dehn surgery on a knot in a Hausdorff 3-manifold is locally homeomorphic to the
Euclidean 3-space: it carries an atlas of charts with values in `ℝ³`. -/
theorem IsDehnSurgery.nonempty_chartedSpace [T2Space M] {K : Knot.Link (𝓡 3) M 1}
    {T : Knot.Tube K} {p q : Fin 1 → ℤ} {W : Type*} [TopologicalSpace W]
    (h : IsDehnSurgery T p q W) : Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 3)) W) := by
  obtain ⟨φ, hφ, hrange, ⟨e⟩⟩ := h.exists_homeomorph_gluedSpace
  refine nonempty_chartedSpace_of_forall_exists fun w => ?_
  have h1 := exists_openPartialHomeomorph_of_isOpenEmbedding e.isOpenEmbedding (e.symm w)
    (exists_openPartialHomeomorph_gluedSpace T hφ hrange (e.symm w))
  rwa [e.apply_symm_apply] at h1

/-- A result of a Dehn surgery on a knot in a compact Hausdorff 3-manifold is compact and
Hausdorff. -/
theorem IsDehnSurgery.compactSpace_and_t2Space [CompactSpace M] [T2Space M]
    {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K} {p q : Fin 1 → ℤ} {W : Type*}
    [TopologicalSpace W] (h : IsDehnSurgery T p q W) : CompactSpace W ∧ T2Space W := by
  obtain ⟨φ, hφ, -, ⟨e⟩⟩ := h.exists_homeomorph_gluedSpace
  have hb : IsClosedEmbedding torusToSolidTorus :=
    ⟨isEmbedding_torusToSolidTorus, by
      rw [range_torusToSolidTorus]
      exact isClosed_eq (by fun_prop) continuous_const⟩
  have : CompactSpace T.exterior := isCompact_iff_compactSpace.1 T.isClosed_exterior.isCompact
  have : T2Space (GluedSpace φ torusToSolidTorus) := GluedSpace.t2Space hφ hb
  exact ⟨e.compactSpace, e.t2Space⟩

end Manifold3
