import Canon.Lemmas.Bordism.Higher.TautologicalBundle
import Canon.Lemmas.Tangle.Higher.TangentSpaceAtKer
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Framings of products, and the slices of a product as framed submanifolds

Two operations on the stable framings `HigherTangle.StableFraming` of manifolds with corners:
the change of the target space along a linear isomorphism, and the product of two framings, a
framing of the product manifold.  The slice `X₁ × {b}` of a product with a factor `X₂` without
boundary is a submanifold in the sense of `HigherTangle.IsLocalEquationAt`, also along the
boundary and the corners of `X₁`, and for a product framing its Gauss map is constant.

## Main definitions

* `HigherTangle.StableFraming.mapEquiv τ e`: the framing `τ` followed by the isomorphism `e`.
* `HigherTangle.StableFraming.prod τ₁ τ₂`: the product framing of `X₁ × X₂`.
* `HigherTangle.slicePlane τ₂ e b`: the plane that is the value of the Gauss map of a slice.
* `HigherTangle.Framing.slice`: the framing of the slice by the constant homotopy.

## Main statements

* `HigherTangle.isLocalEquationAt_slice`: a local equation of the slice.
* `HigherTangle.tangentSpaceAt_slice`: its tangent space is `T X₁ × 0`.
* `HigherTangle.gaussPlane_slice`: its Gauss map is constant.
* `HigherTangle.mem_slicePlane_iff_fst_eq_zero`: for an unstabilised second factor and a
  Euclidean product as the target, the value of the Gauss map is the second factor.
-/

open scoped Manifold ContDiff Topology

open Set

namespace HigherTangle

section MapEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {W V V' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- A stable framing followed by a linear isomorphism of the target space. -/
noncomputable def StableFraming.mapEquiv (τ : StableFraming I X W V) (e : V ≃L[ℝ] V') :
    StableFraming I X W V' :=
  ⟨fun x => (τ.1 x).trans e, e.continuous.comp τ.2.1,
    τ.2.2.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))⟩

/-- The value of a framing followed by a linear isomorphism. -/
@[simp]
theorem StableFraming.mapEquiv_apply (τ : StableFraming I X W V) (e : V ≃L[ℝ] V') (x : X)
    (y : TangentSpace I x × W) : (τ.mapEquiv e).1 x y = e (τ.1 x y) :=
  rfl

end MapEquiv

section Prod

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {X₁ : Type*} [TopologicalSpace X₁]
  [ChartedSpace H₁ X₁] [IsManifold I₁ ∞ X₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {X₂ : Type*} [TopologicalSpace X₂]
  [ChartedSpace H₂ X₂] [IsManifold I₂ ∞ X₂]
  {W₁ V₁ W₂ V₂ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]

/-- The isomorphism of the product framing at a point `(x₁, x₂)`: the pair of a tangent vector
`(v₁, v₂)` of the product and of `(w₁, w₂)` goes to `(τ₁ (v₁, w₁), τ₂ (v₂, w₂))`. -/
noncomputable def prodFramingEquiv (τ₁ : StableFraming I₁ X₁ W₁ V₁) (τ₂ : StableFraming I₂ X₂ W₂ V₂)
    (x : X₁ × X₂) : (TangentSpace (I₁.prod I₂) x × (W₁ × W₂)) ≃L[ℝ] V₁ × V₂ :=
  (ContinuousLinearEquiv.prodProdProdComm ℝ (TangentSpace I₁ x.1) (TangentSpace I₂ x.2) W₁
    W₂).trans ((τ₁.1 x.1).prodCongr (τ₂.1 x.2))

/-- The product of two stable framings: a stable framing of the product manifold, stabilised by
the product of the stabilising spaces, with values in the product of the target spaces. -/
noncomputable def StableFraming.prod (τ₁ : StableFraming I₁ X₁ W₁ V₁)
    (τ₂ : StableFraming I₂ X₂ W₂ V₂) :
    StableFraming (I₁.prod I₂) (X₁ × X₂) (W₁ × W₂) (V₁ × V₂) :=
  ⟨prodFramingEquiv τ₁ τ₂, by
    have h := (contMDiff_equivTangentBundleProd (I := I₁) (M := X₁) (I' := I₂) (M' := X₂)
      (n := 0)).continuous
    have h1 : Continuous fun p : TangentBundle (I₁.prod I₂) (X₁ × X₂) × (W₁ × W₂) =>
        (((equivTangentBundleProd I₁ X₁ I₂ X₂ p.1).1, p.2.1) : TangentBundle I₁ X₁ × W₁) :=
      ((continuous_fst.comp h).comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)
    have h2 : Continuous fun p : TangentBundle (I₁.prod I₂) (X₁ × X₂) × (W₁ × W₂) =>
        (((equivTangentBundleProd I₁ X₁ I₂ X₂ p.1).2, p.2.2) : TangentBundle I₂ X₂ × W₂) :=
      ((continuous_snd.comp h).comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)
    exact (τ₁.2.1.comp h1).prodMk (τ₂.2.1.comp h2), by
    have h := (contMDiff_equivTangentBundleProd_symm (I := I₁) (M := X₁) (I' := I₂) (M' := X₂)
      (n := 0)).continuous
    have h1 : Continuous fun p : (X₁ × X₂) × (V₁ × V₂) => ((p.1.1, p.2.1) : X₁ × V₁) :=
      (continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)
    have h2 : Continuous fun p : (X₁ × X₂) × (V₁ × V₂) => ((p.1.2, p.2.2) : X₂ × V₂) :=
      (continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)
    have k1 := τ₁.2.2.comp h1
    have k2 := τ₂.2.2.comp h2
    have a1 : Continuous fun p : (X₁ × X₂) × (V₁ × V₂) =>
        (⟨p.1.1, ((τ₁.1 p.1.1).symm p.2.1).1⟩ : TangentBundle I₁ X₁) := continuous_fst.comp k1
    have a2 : Continuous fun p : (X₁ × X₂) × (V₁ × V₂) =>
        (⟨p.1.2, ((τ₂.1 p.1.2).symm p.2.2).1⟩ : TangentBundle I₂ X₂) := continuous_fst.comp k2
    have b1 := continuous_snd.comp k1
    have b2 := continuous_snd.comp k2
    exact (h.comp (a1.prodMk a2)).prodMk (b1.prodMk b2)⟩

/-- The value of the product framing. -/
@[simp]
theorem StableFraming.prod_apply (τ₁ : StableFraming I₁ X₁ W₁ V₁)
    (τ₂ : StableFraming I₂ X₂ W₂ V₂) (x : X₁ × X₂) (v : TangentSpace (I₁.prod I₂) x)
    (w : W₁ × W₂) :
    (τ₁.prod τ₂).1 x (v, w) = (τ₁.1 x.1 (v.1, w.1), τ₂.1 x.2 (v.2, w.2)) :=
  rfl

end Prod

section Slice

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {X₁ : Type*} [TopologicalSpace X₁]
  [ChartedSpace H₁ X₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {X₂ : Type*} [TopologicalSpace X₂]
  [ChartedSpace H₂ X₂] [I₂.Boundaryless]

/-- The slice `X₁ × {b}` of a product of manifolds, the second without boundary, has at each of
its points `(a, b)` a transverse local equation: in the product chart, a linear isomorphism `L`
of the model of `X₂` with `ℝ^c` applied to the difference of the second coordinate and the
coordinate of `b`.  The point `a` may lie on the boundary or at a corner of `X₁`. -/
theorem isLocalEquationAt_slice (a : X₁) (b : X₂) {c : ℕ} (L : E₂ ≃L[ℝ] (Fin c → ℝ)) :
    IsLocalEquationAt (I₁.prod I₂) {p : X₁ × X₂ | p.2 = b} (a, b)
      (fun u : E₁ × E₂ => L (u.2 - extChartAt I₂ b b)) := by
  have hchart : extChartAt (I₁.prod I₂) (a, b) = (extChartAt I₁ a).prod (extChartAt I₂ b) :=
    extChartAt_prod (a, b)
  have hp : extChartAt (I₁.prod I₂) (a, b) (a, b) = (extChartAt I₁ a a, extChartAt I₂ b b) := by
    rw [hchart]
    rfl
  have hderiv : ∀ p : E₁ × E₂, HasFDerivAt (fun u : E₁ × E₂ => L (u.2 - extChartAt I₂ b b))
      ((L : E₂ →L[ℝ] Fin c → ℝ).comp (ContinuousLinearMap.snd ℝ E₁ E₂)) p := fun p =>
    (L : E₂ →L[ℝ] Fin c → ℝ).hasFDerivAt.comp p (hasFDerivAt_snd.sub_const _)
  have hmem : extChartAt I₁ a a ∈ range I₁ :=
    extChartAt_target_subset_range a (mem_extChartAt_target a)
  have hcone : ∀ y : E₂, ((0 : E₁), y) ∈ posTangentConeAt (range (I₁.prod I₂))
      (extChartAt (I₁.prod I₂) (a, b) (a, b)) := by
    intro y
    rw [hp, ModelWithCorners.range_prod, ModelWithCorners.Boundaryless.range_eq_univ (I := I₂)]
    refine mem_posTangentConeAt_of_segment_subset
      ((I₁.convex_range.prod convex_univ).segment_subset ⟨hmem, mem_univ _⟩ ⟨?_, mem_univ _⟩)
    simp
  refine ⟨L.contDiff.comp (contDiff_snd.sub contDiff_const), fun w => ⟨(0, L.symm w), hcone _, ?_,
    ?_⟩, univ, isOpen_univ, mem_univ _, ?_⟩
  · have h := hcone (-(L.symm w))
    rwa [show ((0 : E₁), -(L.symm w)) = -((0 : E₁), L.symm w) by simp] at h
  · rw [(hderiv _).fderiv]
    simp
  · ext ⟨u, v⟩
    simp only [hchart, PartialEquiv.prod_symm, PartialEquiv.prod_target, mem_inter_iff,
      mem_preimage, PartialEquiv.prod_coe, mem_ofPred_eq, mem_prod, mem_univ, and_true,
      mem_singleton_iff, EmbeddingLike.map_eq_zero_iff, sub_eq_zero]
    refine and_congr_left fun h => ⟨fun hv => ?_, fun hv => ?_⟩
    · have h1 := (extChartAt I₂ b).right_inv h.2
      rw [hv] at h1
      exact h1.symm
    · rw [hv, (extChartAt I₂ b).left_inv (mem_extChartAt_source b)]

/-- The tangent space of the slice `X₁ × {b}` at the point `(a, b)` is `T_a X₁ × 0`, also for `a`
on the boundary or at a corner of `X₁`. -/
theorem tangentSpaceAt_slice [CompleteSpace E₁] [FiniteDimensional ℝ E₂] (a : X₁) (b : X₂) :
    tangentSpaceAt (I₁.prod I₂) {p : X₁ × X₂ | p.2 = b} (a, b) =
      (⊤ : Submodule ℝ E₁).prod (⊥ : Submodule ℝ E₂) := by
  have : CompleteSpace E₂ := FiniteDimensional.complete ℝ E₂
  let L : E₂ ≃L[ℝ] (Fin (Module.finrank ℝ E₂) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  rw [tangentSpaceAt_eq_ker (show ((a, b) : X₁ × X₂) ∈ {p : X₁ × X₂ | p.2 = b} from rfl)
    (isLocalEquationAt_slice a b L)]
  have hderiv : HasFDerivAt (fun u : E₁ × E₂ => L (u.2 - extChartAt I₂ b b))
      ((L : E₂ →L[ℝ] Fin (Module.finrank ℝ E₂) → ℝ).comp (ContinuousLinearMap.snd ℝ E₁ E₂))
      (extChartAt (I₁.prod I₂) (a, b) (a, b)) :=
    (L : E₂ →L[ℝ] Fin (Module.finrank ℝ E₂) → ℝ).hasFDerivAt.comp _ (hasFDerivAt_snd.sub_const _)
  rw [hderiv.fderiv]
  ext ⟨u, v⟩
  simp

end Slice

section SliceFraming

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] {H₁ : Type*}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {X₁ : Type*} [TopologicalSpace X₁]
  [ChartedSpace H₁ X₁] [IsManifold I₁ ∞ X₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {X₂ : Type*} [TopologicalSpace X₂]
  [ChartedSpace H₂ X₂] [IsManifold I₂ ∞ X₂] [I₂.Boundaryless]
  {W₁ V₁ W₂ V₂ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The plane of `V` that the Gauss map of a slice `X₁ × {b}` takes as its value at all points,
for a product framing followed by the isomorphism `e` of `V₁ × V₂` with `V`: the orthogonal
complement of the image under `e` of `V₁ × τ₂ (0 × W₂)`, with `τ₂` the framing of the second
factor at `b`. -/
noncomputable def slicePlane (τ₂ : StableFraming I₂ X₂ W₂ V₂) (e : (V₁ × V₂) ≃L[ℝ] V) (b : X₂) :
    Submodule ℝ V :=
  (((⊤ : Submodule ℝ V₁).prod
      (((⊥ : Submodule ℝ (TangentSpace I₂ b)).prod (⊤ : Submodule ℝ W₂)).map
        (τ₂.1 b : TangentSpace I₂ b × W₂ →ₗ[ℝ] V₂))).map (e : V₁ × V₂ →ₗ[ℝ] V))ᗮ

/-- **The Gauss map of a slice is constant.**  For a product framing of `X₁ × X₂`, followed by
an isomorphism `e` of the target with a Euclidean space, the Gauss plane of the slice `X₁ × {b}`
at the point `(a, b)` is the plane `HigherTangle.slicePlane`, whatever `a` is. -/
theorem gaussPlane_slice (τ₁ : StableFraming I₁ X₁ W₁ V₁) (τ₂ : StableFraming I₂ X₂ W₂ V₂)
    (e : (V₁ × V₂) ≃L[ℝ] V) (a : X₁) (b : X₂) :
    ((τ₁.prod τ₂).mapEquiv e).gaussPlane {p : X₁ × X₂ | p.2 = b} (a, b) = slicePlane τ₂ e b := by
  rw [StableFraming.gaussPlane, slicePlane, tangentSpaceAt_slice]
  congr 1
  ext u
  constructor
  · rintro ⟨⟨⟨v₁, v₂⟩, ⟨w₁, w₂⟩⟩, ⟨⟨-, hv₂⟩, -⟩, rfl⟩
    exact ⟨(τ₁.1 a (v₁, w₁), τ₂.1 b (v₂, w₂)),
      ⟨Submodule.mem_top, ⟨(v₂, w₂), ⟨hv₂, Submodule.mem_top⟩, rfl⟩⟩, rfl⟩
  · rintro ⟨⟨y₁, y₂⟩, ⟨-, ⟨⟨v₂, w₂⟩, ⟨hv₂, -⟩, rfl⟩⟩, rfl⟩
    refine ⟨((((τ₁.1 a).symm y₁).1, v₂), (((τ₁.1 a).symm y₁).2, w₂)),
      ⟨⟨Submodule.mem_top, hv₂⟩, Submodule.mem_top⟩, ?_⟩
    show e (τ₁.1 a (((τ₁.1 a).symm y₁).1, ((τ₁.1 a).symm y₁).2), τ₂.1 b (v₂, w₂)) = _
    rw [Prod.mk.eta, (τ₁.1 a).apply_symm_apply]
    rfl

variable [FiniteDimensional ℝ V]

/-- The plane of a slice has the dimension of the second factor, as soon as the first factor has
a point. -/
theorem finrank_slicePlane (τ₁ : StableFraming I₁ X₁ W₁ V₁) (τ₂ : StableFraming I₂ X₂ W₂ V₂)
    (e : (V₁ × V₂) ≃L[ℝ] V) (a : X₁) (b : X₂) {c : ℕ} (hc : Module.finrank ℝ E₂ = c) :
    Module.finrank ℝ (slicePlane τ₂ e b) = c := by
  have : CompleteSpace E₂ := FiniteDimensional.complete ℝ E₂
  rw [← gaussPlane_slice τ₁ τ₂ e a b]
  exact ((τ₁.prod τ₂).mapEquiv e).finrank_gaussPlane
    (show ((a, b) : X₁ × X₂) ∈ {p : X₁ × X₂ | p.2 = b} from rfl)
    (isLocalEquationAt_slice a b (ContinuousLinearEquiv.ofFinrankEq (by simp [hc])))

/-- **A slice of a framed product is a framed submanifold.**  Let `X₁` and `X₂` be framed
manifolds, `X₂` without boundary and of dimension `c`, and frame `X₁ × X₂` by the product
framing followed by an isomorphism `e` of the target with a Euclidean space.  The slice
`X₁ × {b}` is a submanifold of codimension `c`, transverse to the boundary and the corners, and
the constant homotopy is a framing of it with base plane `HigherTangle.slicePlane`. -/
noncomputable def Framing.slice (τ₁ : StableFraming I₁ X₁ W₁ V₁)
    (τ₂ : StableFraming I₂ X₂ W₂ V₂) (e : (V₁ × V₂) ≃L[ℝ] V) (b : X₂) {c : ℕ}
    (hc : Module.finrank ℝ E₂ = c) :
    Framing ((τ₁.prod τ₂).mapEquiv e) c {p : X₁ × X₂ | p.2 = b} (slicePlane τ₂ e b) where
  isSubmanifold := by
    rintro ⟨a, b'⟩ rfl
    exact ⟨_, isLocalEquationAt_slice a b' (ContinuousLinearEquiv.ofFinrankEq (by simp [hc]))⟩
  toFun x _ :=
    RealGrassmannian.ofSubmodule (slicePlane τ₂ e b) (finrank_slicePlane τ₁ τ₂ e x.1.1 b hc)
  continuous_toFun := Continuous.subtype_mk continuous_const _
  map_zero := by
    rintro ⟨⟨a, b'⟩, rfl⟩
    rw [RealGrassmannian.toSubmodule_ofSubmodule]
    exact (gaussPlane_slice τ₁ τ₂ e a b').symm
  map_one _ := RealGrassmannian.toSubmodule_ofSubmodule _ _

end SliceFraming

section SlicePlane

variable {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {X₂ : Type*} [TopologicalSpace X₂]
  [ChartedSpace H₂ X₂] [IsManifold I₂ ∞ X₂]
  {W₂ : Type*} [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [Subsingleton W₂]
  {V₁ V₂ : Type} [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]

/-- When nothing is added to the tangent bundle of the second factor and the target is the
Euclidean product `V₁ × V₂`, the plane of the slices `X₁ × {b}` is the second factor `0 × V₂`:
the vectors with first component zero. -/
theorem mem_slicePlane_iff_fst_eq_zero (τ₂ : StableFraming I₂ X₂ W₂ V₂) (b : X₂)
    (u : WithLp 2 (V₁ × V₂)) :
    u ∈ slicePlane (V₁ := V₁) τ₂ (WithLp.prodContinuousLinearEquiv 2 ℝ V₁ V₂).symm b ↔
      u.fst = 0 := by
  rw [slicePlane, Submodule.mem_orthogonal]
  constructor
  · intro h
    have h1 := h (WithLp.toLp 2 (u.fst, (0 : V₂)))
      ⟨(u.fst, (0 : V₂)), ⟨Submodule.mem_top, Submodule.zero_mem _⟩, rfl⟩
    rw [WithLp.prod_inner_apply] at h1
    simpa using h1
  · rintro h k ⟨⟨y₁, y₂⟩, ⟨-, ⟨⟨v, w⟩, ⟨hv, -⟩, rfl⟩⟩, rfl⟩
    have hv' : v = 0 := hv
    have h2 : τ₂.1 b (v, w) = 0 := by
      rw [hv', Subsingleton.elim w 0]
      exact map_zero _
    show inner ℝ (WithLp.toLp 2 (y₁, τ₂.1 b (v, w))) u = 0
    rw [h2, WithLp.prod_inner_apply]
    simp [h]

end SlicePlane

end HigherTangle
