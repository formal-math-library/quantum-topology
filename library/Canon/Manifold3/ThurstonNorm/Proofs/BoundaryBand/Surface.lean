/-
The part of the boundary over an arc between two regular values of a map to the circle.
-/
import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold3.ThurstonNorm.Proofs.BandGeometry.Component
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundaryCircle
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelTopology
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.BoundarySurface

/-!
# The side of a band is an orientable surface

For a smooth map to the circle of a compact oriented 3-manifold and an arc between two values that
are regular, boundary included, the part of the boundary over the arc is a surface, bounded by its
points over the ends of the arc. Over an end it is the product of the boundary of the fibre and a
half-open interval. Its components are orientable, as their interiors lie in the boundary surface.

## Main results

* `Circle.exists_sideChart`
* `Circle.isTopologicalManifoldWithBoundary_side`, `Circle.mem_manifoldBoundary_side_iff`
* `Circle.isOrientableManifold_sideComponent`
-/

open Set Topology Metric Real Function MappingTorusB
open scoped unitInterval Manifold ContDiff

namespace Circle

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {F : C(N, Circle)}
  (hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (F y : ℂ)) {a b : ℝ} (hab : a < b) (hb : b < a + 1)
  (hreg : ∀ c, c = a ∨ c = b → ∀ x, F x = Circle.exp (2 * π * c) →
    ∃ X : EuclideanSpace ℝ (Fin 3),
      ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ angularSpeed (𝓡∂ 3) F x X ≠ 0)

omit [T2Space N] [CompactSpace N] [IsManifold (𝓡∂ 3) ∞ N] in
/-- The points of the boundary over the open arc form an open piece of the boundary surface. -/
theorem isOpenEmbedding_side_Ioo :
    IsOpenEmbedding (fun z : ↥(Subtype.val ⁻¹' (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) ''
        Ioo a b)) : Set ↥((𝓡∂ 3).boundary N ∩
          F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b))) =>
      (⟨z.1.1, Canon.manifoldBoundary_eq_boundary.ge z.1.2.1⟩ :
        ↥(Canon.manifoldBoundary 3 N))) := by
  refine ⟨IsEmbedding.of_comp (g := Subtype.val) (by fun_prop) continuous_subtype_val
    (by simpa only [Function.comp_def] using IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal),
    ?_⟩
  rw [show range _ = Subtype.val ⁻¹' (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Ioo a b))
    from Subset.antisymm (range_subset_iff.2 fun z => z.2) fun x hx =>
      ⟨⟨⟨x, Canon.manifoldBoundary_eq_boundary.le x.2, image_mono Ioo_subset_Icc_self hx⟩, hx⟩,
        rfl⟩]
  exact ((isOpen_image_exp_two_pi isOpen_Ioo).preimage F.continuous).preimage
    continuous_subtype_val

omit [IsManifold (𝓡∂ 3) ∞ N] in
/-- A point of the side off the ends is an interior point of it. -/
theorem mem_manifoldInterior_side_of_ne
    {z : ↥((𝓡∂ 3).boundary N ∩ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b))}
    (ha' : F z ≠ Circle.exp (2 * π * a)) (hb' : F z ≠ Circle.exp (2 * π * b)) :
    z ∈ Canon.manifoldInterior 2
      ↥((𝓡∂ 3).boundary N ∩ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) N
  have hB := (Canon.isTopologicalManifoldWithBoundary_of_chartedSpace (n := 3)
    (M := N)).isClosedTopologicalManifold_boundary (m := 1)
  let V : Set ↥((𝓡∂ 3).boundary N ∩ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) :=
    Subtype.val ⁻¹' (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Ioo a b))
  have hV : IsOpen V :=
    ((isOpen_image_exp_two_pi isOpen_Ioo).preimage F.continuous).preimage continuous_subtype_val
  have hzV : z ∈ V := mem_preimage_Ioo_of_ne z.2.2 ha' hb'
  have : Nonempty V := ⟨⟨z, hzV⟩⟩
  have h1 : (⟨z, hzV⟩ : V) ∈ Canon.manifoldInterior 2 V :=
    (Canon.OpenPartialHomeomorph.mem_manifoldInterior_iff
      (isOpenEmbedding_side_Ioo.toOpenPartialHomeomorph _) (by simp)).2
      (hB.interior_eq_univ.ge trivial)
  have h2 := (Canon.OpenPartialHomeomorph.mem_manifoldInterior_iff
    (hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _) (x := (⟨z, hzV⟩ : V)) (by simp)).1 h1
  rwa [IsOpenEmbedding.toOpenPartialHomeomorph_apply] at h2

include hF hab hb hreg in
/-- **The side of a band over an end.**  Near a point over an end of the arc the part of the
boundary over the arc has a chart in the half plane that sends the point to the line. -/
theorem exists_sideChart {c : ℝ} (hc : c = a ∨ c = b)
    (z : ↥((𝓡∂ 3).boundary N ∩ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)))
    (hz : F z = Circle.exp (2 * π * c)) :
    ∃ e : OpenPartialHomeomorph
        ↥((𝓡∂ 3).boundary N ∩ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b))
        (EuclideanHalfSpace 2), z ∈ e.source ∧ (e z).val 0 = 0 := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) N
  obtain ⟨U, h, hU, hcU, hh⟩ := exists_homeomorph_prod_of_regular hF _ (hreg c hc)
  obtain ⟨d, hd0, hd, hstep⟩ := exists_step hab hb hc hU hcU
  have hS := isSmoothTwoSidedSurface_fibre hF _ (hreg c hc)
  have hSm := hS.isTopologicalManifoldWithBoundary
  -- the collar keeps the boundary
  have hV : IsOpen (F ⁻¹' U) := hU.preimage F.continuous
  have hbdh : ∀ x : ↥(F ⁻¹' U), (x : N) ∈ (𝓡∂ 3).boundary N ↔
      (h x).2 ∈ Canon.manifoldBoundary 2 _ := fun x => by
    rw [← TopManifold.boundary_eq_modelBoundary,
      TopManifold.mem_boundary_iff_of_isOpenEmbedding hV.isOpenEmbedding_subtypeVal,
      ← TopManifold.mem_boundary_iff_of_isOpenEmbedding h.isOpenEmbedding,
      TopManifold.mem_boundary_prod_iff' (k := 2) (m := 1) (x := (h x).1) (y := (h x).2)
        (by
          obtain ⟨φ, hφ⟩ := TopManifold.exists_chart_circle (h x).1.1
          have : Nonempty ↥U := ⟨(h x).1⟩
          exact ⟨(hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans φ,
            trivial, hφ⟩)
        (hSm.exists_chart _),
      hSm.mem_manifoldBoundary_iff]
    rfl
  have hsym : ∀ v : ↥U × ↥(F ⁻¹' {Circle.exp (2 * π * c)}), F (h.symm v) = v.1 := fun v =>
    (hh (h.symm v)).symm.trans (by rw [h.apply_symm_apply])
  -- the arc through the foot
  have hzU : F z ∈ U := hz ▸ hcU
  obtain ⟨g, hg, s₀, hs₀⟩ :=
    hSm.hasArcs_manifoldBoundary ⟨(h ⟨z, hzU⟩).2, (hbdh _).1 z.2.1⟩
  obtain ⟨W, hW, hWg⟩ := isOpen_induced_iff.1 hg.isOpen_range
  -- short times
  have hmemI : ∀ t : I, (t : ℝ) ∈ Icc (-1 : ℝ) 1 := fun t => ⟨by linarith [t.2.1], t.2.2⟩
  let κ : I → ↥U := fun t => ⟨Circle.exp (2 * π * (c + t * d)), (hstep _ (hmemI t)).1⟩
  have hexp : ∀ {s t : ℝ}, |s - t| ≤ 2 →
      Circle.exp (2 * π * (c + s * d)) = Circle.exp (2 * π * (c + t * d)) → s = t := by
    intro s t hst he
    obtain ⟨n, hn⟩ := exp_two_pi_mul_eq_iff.1 he
    have h1 : |(n : ℝ)| ≤ 1 / 2 := by
      rw [show (n : ℝ) = (t - s) * d by linarith, abs_mul, abs_sub_comm]
      nlinarith [abs_nonneg d, abs_nonneg (s - t)]
    have h2 : n = 0 := by
      have : |(n : ℝ)| < 1 := by linarith
      exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    subst h2
    exact mul_right_cancel₀ hd0 (by push_cast at hn; linarith)
  have hκ : IsEmbedding κ := Continuous.isClosedEmbedding (by fun_prop) (fun s t hst =>
    Subtype.ext (hexp (abs_le.2 ⟨by linarith [s.2.1, t.2.2], by linarith [s.2.2, t.2.1]⟩)
      (congrArg Subtype.val hst))) |>.isEmbedding
  let T : TopologicalSpace.Opens (EuclideanHalfSpace 2) :=
    ⟨{v | v.val 0 < 1}, isOpen_lt (by fun_prop) continuous_const⟩
  let ι : T → I × ℝ := fun v => (⟨v.1.val 0, v.1.2, le_of_lt v.2⟩, v.1.val 1)
  let back : I × ℝ → EuclideanSpace ℝ (Fin 2) := fun p => WithLp.toLp 2 ![(p.1 : ℝ), p.2]
  have hback : ∀ v, back (ι v) = v.1.val := fun v => PiLp.ext fun i => by
    fin_cases i <;> rfl
  have hι : IsEmbedding ι := .of_comp (g := back) (by fun_prop) (by fun_prop) (by
    rw [show back ∘ ι = fun v => v.1.val from funext hback]
    exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  let w : T → ↥U × ↥(F ⁻¹' {Circle.exp (2 * π * c)}) := fun v => (κ (ι v).1, (g (ι v).2).1)
  have hw : IsEmbedding w :=
    (hκ.prodMap (IsEmbedding.subtypeVal.comp hg.isEmbedding)).comp hι
  let G : T → ↥((𝓡∂ 3).boundary N ∩ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) :=
    fun v => ⟨h.symm (w v), (hbdh _).2 (by rw [h.apply_symm_apply]; exact (g (ι v).2).2), by
      rw [mem_preimage, hsym]
      exact (hstep _ (hmemI (ι v).1)).2.2 (ι v).1.2.1⟩
  have hG : IsEmbedding G := .of_comp (g := Subtype.val)
    ((continuous_subtype_val.comp (h.symm.continuous.comp hw.continuous)).subtype_mk _)
    continuous_subtype_val (by
      rw [show Subtype.val ∘ G = Subtype.val ∘ h.symm ∘ w from rfl]
      exact IsEmbedding.subtypeVal.comp (h.symm.isEmbedding.comp hw))
  let O : Set Circle := (fun t : ℝ => Circle.exp (2 * π * (c + t * d))) '' Ioo (-1) 1
  have hO : IsOpen O := by
    have := isOpen_image_exp_two_pi (((Homeomorph.mulRight₀ d hd0).trans
      (Homeomorph.addLeft c)).isOpenMap (Ioo (-1) 1) isOpen_Ioo)
    rwa [image_image] at this
  let Ω : Set N := Subtype.val '' ((fun x => (h x).2) ⁻¹' W) ∩ F ⁻¹' O
  have hΩ : IsOpen Ω := (hV.isOpenMap_subtype_val _
    (hW.preimage (continuous_snd.comp h.continuous))).inter (hO.preimage F.continuous)
  have hrange : range G = Subtype.val ⁻¹' Ω := by
    refine Subset.antisymm (range_subset_iff.2 fun v => ⟨⟨h.symm (w v), ?_, rfl⟩,
      (ι v).1, ⟨by linarith [(ι v).1.2.1], v.2⟩, (hsym (w v)).symm⟩) fun x hx => ?_
    · show (h (h.symm (w v))).2 ∈ W
      rw [h.apply_symm_apply]
      exact hWg.ge ⟨(ι v).2, rfl⟩
    · obtain ⟨⟨x', hx'W, hxx'⟩, t, ht, hte⟩ := hx
      obtain ⟨s, hs⟩ :=
        (Set.ext_iff.1 hWg ⟨(h x').2, (hbdh x').1 (hxx' ▸ x.2.1)⟩).1 hx'W
      have hte' : Circle.exp (2 * π * (c + t * d)) = F x := hte
      have h0 : 0 ≤ t := (hstep t (Ioo_subset_Icc_self ht)).2.1 (hte'.symm ▸ x.2.2)
      refine ⟨⟨⟨WithLp.toLp 2 ![t, s], by simpa using h0⟩, ?_⟩, Subtype.ext ?_⟩
      · show (WithLp.toLp 2 ![t, s] : EuclideanSpace ℝ (Fin 2)) 0 < 1
        simpa using ht.2
      · refine Eq.trans (congrArg (fun v => (h.symm v : ↥(F ⁻¹' U)).1)
          (Prod.ext (Subtype.ext ?_) ?_ : _ = h x')) (by rw [h.symm_apply_apply]; exact hxx')
        · show Circle.exp (2 * π * (c + t * d)) = ((h x').1 : Circle)
          rw [hh, hte', hxx']
        · exact congrArg Subtype.val hs
  have hGo : IsOpenEmbedding G := ⟨hG, hrange ▸ hΩ.preimage continuous_subtype_val⟩
  have hz0 : (z : N) ∈ Ω := ⟨⟨⟨z, hzU⟩, by
    show (h ⟨z, hzU⟩).2 ∈ W
    exact (Set.ext_iff.1 hWg ⟨(h ⟨z, hzU⟩).2, (hbdh _).1 z.2.1⟩).2 ⟨s₀, hs₀⟩, rfl⟩,
    0, ⟨by norm_num, one_pos⟩, by simp [hz]⟩
  obtain ⟨v, hv⟩ := hrange.ge (show z ∈ Subtype.val ⁻¹' Ω from hz0)
  have : Nonempty T := ⟨v⟩
  refine ⟨(hGo.toOpenPartialHomeomorph _).symm.trans (T.openPartialHomeomorphSubtypeCoe this),
    by simp [← hv], ?_⟩
  rw [OpenPartialHomeomorph.trans_apply, ← hv, hGo.toOpenPartialHomeomorph_left_inv]
  show v.1.val 0 = 0
  refine hexp ?_ (t := 0) ?_
  · rw [sub_zero, abs_le]
    exact ⟨by linarith [v.1.2], by linarith [(show v.1.val 0 < 1 from v.2)]⟩
  · have h1 : F z = Circle.exp (2 * π * (c + v.1.val 0 * d)) := hv ▸ hsym (w v)
    simpa using h1.symm.trans hz

include hF hab hb hreg in
/-- The part of the boundary over the arc is a surface with boundary. -/
theorem isTopologicalManifoldWithBoundary_side : Canon.IsTopologicalManifoldWithBoundary 2
    ↥((𝓡∂ 3).boundary N ∩ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) N
  refine ⟨inferInstance, inferInstance, fun z => ?_⟩
  by_cases hend : ∃ c, (c = a ∨ c = b) ∧ F z = Circle.exp (2 * π * c)
  · obtain ⟨c, hc, hz⟩ := hend
    obtain ⟨e, he, -⟩ := exists_sideChart hF hab hb hreg hc z hz
    exact ⟨e, he⟩
  · push Not at hend
    exact Canon.exists_halfSpace_chart_of_mem_manifoldInterior
      (mem_manifoldInterior_side_of_ne (hend a (.inl rfl)) (hend b (.inr rfl)))

include hF hab hb hreg in
/-- **The boundary of the side** is made of its points over the ends of the arc. -/
theorem mem_manifoldBoundary_side_iff
    (z : ↥((𝓡∂ 3).boundary N ∩ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b))) :
    z ∈ Canon.manifoldBoundary 2
      ↥((𝓡∂ 3).boundary N ∩ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) ↔
      F z = Circle.exp (2 * π * a) ∨ F z = Circle.exp (2 * π * b) := by
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · by_contra h
    push Not at h
    exact hz (mem_manifoldInterior_side_of_ne h.1 h.2)
  · obtain ⟨c, hc, hzc⟩ : ∃ c, (c = a ∨ c = b) ∧ F z = Circle.exp (2 * π * c) :=
      hz.elim (fun h => ⟨a, .inl rfl, h⟩) fun h => ⟨b, .inr rfl, h⟩
    obtain ⟨e, he, he0⟩ := exists_sideChart hF hab hb hreg hc z hzc
    exact (Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff e he).2
      (Canon.mem_manifoldBoundary_halfSpace_iff.2 he0)

include hF hab hb hreg in
/-- A component of the side is a surface with boundary over the ends of the arc. -/
theorem isTopologicalManifoldWithBoundary_sideComponent {y : N}
    (hy : y ∈ (𝓡∂ 3).boundary N ∩ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) :
    Canon.IsTopologicalManifoldWithBoundary 2 ↥(connectedComponentIn
        ((𝓡∂ 3).boundary N ∩ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y) ∧
      ∀ x : ↥(connectedComponentIn
        ((𝓡∂ 3).boundary N ∩ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y),
        x ∈ Canon.manifoldBoundary 2 _ ↔
          F x = Circle.exp (2 * π * a) ∨ F x = Circle.exp (2 * π * b) := by
  have hB := isTopologicalManifoldWithBoundary_side hF hab hb hreg
  have := hB.locallyPathConnectedSpace
  have hι := isOpenEmbedding_inclusion_connectedComponentIn hy
  refine ⟨hB.of_isOpenEmbedding hι, fun x => ?_⟩
  have : Nonempty ↥(connectedComponentIn
      ((𝓡∂ 3).boundary N ∩ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y) := ⟨x⟩
  rw [Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff (hι.toOpenPartialHomeomorph _)
    (x := x) (by simp), IsOpenEmbedding.toOpenPartialHomeomorph_apply,
    mem_manifoldBoundary_side_iff hF hab hb hreg]

include hF hab hb hreg in
/-- A component of the side of a band of an oriented manifold is orientable. -/
theorem isOrientableManifold_sideComponent (o : Manifold.Orientation (𝓡∂ 3) N) {y : N}
    (hy : y ∈ (𝓡∂ 3).boundary N ∩ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) :
    Canon.IsOrientableManifold 2 ↥(connectedComponentIn
      ((𝓡∂ 3).boundary N ∩ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y) := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) N
  have : IsManifold (𝓡∂ 3) 1 N := .of_le (n := ∞) (by simp)
  obtain ⟨hC, hbd⟩ := isTopologicalManifoldWithBoundary_sideComponent hF hab hb hreg hy
  set B := (𝓡∂ 3).boundary N ∩ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)
  set C := connectedComponentIn B y
  have := (isTopologicalManifoldWithBoundary_side hF hab hb hreg).locallyPathConnectedSpace
  have hι := isOpenEmbedding_inclusion_connectedComponentIn hy
  set P : Set ↥B := Subtype.val ⁻¹' (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Ioo a b))
  let V : TopologicalSpace.Opens ↥C := ⟨inclusion (connectedComponentIn_subset B y) ⁻¹' P,
    (((isOpen_image_exp_two_pi isOpen_Ioo).preimage F.continuous).preimage
      continuous_subtype_val).preimage (continuous_inclusion _)⟩
  let y' : ↥(Canon.manifoldBoundary 3 N) := ⟨y, Canon.manifoldBoundary_eq_boundary.ge hy.1⟩
  have hM := Bridge.isOrientableManifold_of_isOrientableB_halfSpace (M := N) ⟨o⟩
  have hK := hM.isOrientableManifold_boundaryComponent y'
  have hyC : y ∈ C := mem_connectedComponentIn hy
  have hCK : ∀ x : ↥C,
      (⟨x.1, Canon.manifoldBoundary_eq_boundary.ge (connectedComponentIn_subset B y x.2).1⟩ :
        ↥(Canon.manifoldBoundary 3 N)) ∈ connectedComponent y' := fun x => by
    have : PreconnectedSpace ↥C :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponentIn
    exact (isPreconnected_range (f := fun x : ↥C =>
      (⟨x.1, Canon.manifoldBoundary_eq_boundary.ge (connectedComponentIn_subset B y x.2).1⟩ :
        ↥(Canon.manifoldBoundary 3 N))) (by fun_prop)).subset_connectedComponent ⟨⟨y, hyC⟩, rfl⟩
      ⟨x, rfl⟩
  let f : V → ↥(connectedComponent y') := fun v => ⟨_, hCK v.1⟩
  have hf : IsOpenEmbedding f := by
    let incl : V → ↥P := fun v => ⟨inclusion (connectedComponentIn_subset B y) v.1, v.2⟩
    have hincl : IsOpenEmbedding incl := hι.restrictPreimage P
    have hP : IsOpenEmbedding (fun v : ↥P =>
        (⟨v.1.1, Canon.manifoldBoundary_eq_boundary.ge v.1.2.1⟩ : ↥(Canon.manifoldBoundary 3 N))) :=
      isOpenEmbedding_side_Ioo
    have := (hM.1.isClosedTopologicalManifold_boundary
      (m := 1)).isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
    exact (IsOpenEmbedding.of_comp_iff f
      isOpen_connectedComponent.isOpenEmbedding_subtypeVal).1 (hP.comp hincl)
  have hint : Canon.manifoldInterior 2 ↥C ⊆ V := fun x hx => by
    have hnb := mt (hbd x).2 (not_not.2 hx)
    push Not at hnb
    exact mem_preimage_Ioo_of_ne (connectedComponentIn_subset B y x.2).2 hnb.1 hnb.2
  rcases isEmpty_or_nonempty V with hV0 | hV0
  · exact ⟨hC, ∅, fun x hx => (hV0.false ⟨x, hint hx⟩).elim, fun e he => he.elim⟩
  refine Canon.isOrientableManifold_of_partialHomeomorph hC hK
    ((V.openPartialHomeomorphSubtypeCoe hV0).symm.trans (hf.toOpenPartialHomeomorph _))
    fun x hx => ?_
  simpa using hint hx

end Circle
