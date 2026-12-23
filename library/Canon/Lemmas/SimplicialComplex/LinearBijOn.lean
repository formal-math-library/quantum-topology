/-
Piecewise linear homeomorphisms of polyhedra that are restrictions of linear maps.
-/
import Canon.Lemmas.SimplicialComplex.BasisRealization
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Piecewise linear homeomorphisms from linear maps

Let `Φ : E → F` be a linear map that restricts to a bijection from the polyhedron of a complex
`K` with finitely many faces onto the polyhedron of a complex `L` with finitely many faces.

* `Geometry.SimplicialComplex.isPLMap_of_linear`: the restriction of `Φ` is piecewise linear.
* `Geometry.SimplicialComplex.isPLMap_of_linear_bijOn`: its inverse is piecewise linear, being
  affine on the images of the faces of `K`.
* `Geometry.SimplicialComplex.PLEquiv.ofLinearBijOn`: the piecewise linear homeomorphism.
* `Geometry.SimplicialComplex.homeomorphOfLinearBijOn`: the homeomorphism, when `Φ` is
  continuous.
* `Geometry.SimplicialComplex.IsCombinatorialManifold.imageOfInjOn`: the image of a combinatorial
  manifold under an injective linear map is one.
-/

open Set

namespace Geometry.SimplicialComplex

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]

/-- A map on the polyhedron of a complex with finitely many faces that agrees with a linear map
is piecewise linear. -/
theorem isPLMap_of_linear {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) (Φ : E →ₗ[ℝ] F)
    {f : K.space → F} (hf : ∀ x, f x = Φ x) : K.IsPLMap f :=
  ⟨hK, K, hK, rfl, fun _ _ => ⟨Φ.toAffineMap, fun x _ => hf x⟩⟩

/-- If the linear map `Φ` restricts to a bijection from the polyhedron of `K` to that of `L`, a
map on the polyhedron of `L` that inverts `Φ` is piecewise linear: it is affine on the image of
each face of `K`. -/
theorem isPLMap_of_linear_bijOn {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    (hK : K.faces.Finite) (hL : L.faces.Finite) (Φ : E →ₗ[ℝ] F) (h : BijOn Φ K.space L.space)
    {g : L.space → E} (hg : ∀ y, g y ∈ K.space ∧ Φ (g y) = y) : L.IsPLMap g := by
  classical
  refine ⟨hL, K.imageOfInjOn Φ h.injOn, finite_faces_imageOfInjOn _ _ _ hK, ?_, ?_⟩
  · rw [space_imageOfInjOn, h.image_eq]
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨a, ha⟩ := (convex_convexHull ℝ (s : Set E)).exists_affineMap_leftInverse_of_injOn Φ
      (h.injOn.mono (K.convexHull_subset_space hs))
    refine ⟨a, fun y hy => ?_⟩
    rw [Finset.coe_image, ← Φ.image_convexHull] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    have hgy : g y = x :=
      h.injOn (hg y).1 (K.convexHull_subset_space hs hx) ((hg y).2.trans hxy.symm)
    rw [hgy, ← hxy, ha x hx]

/-- A linear map that restricts to a bijection between the polyhedra of two complexes with
finitely many faces is a piecewise linear homeomorphism between them. -/
noncomputable def PLEquiv.ofLinearBijOn {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    (hK : K.faces.Finite) (hL : L.faces.Finite) (Φ : E →ₗ[ℝ] F) (h : BijOn Φ K.space L.space) :
    PLEquiv K L where
  toEquiv := h.equiv Φ
  isPLMap_toFun := isPLMap_of_linear hK Φ fun _ => rfl
  isPLMap_invFun := isPLMap_of_linear_bijOn hK hL Φ h fun y =>
    ⟨((h.equiv Φ).symm y).2, congrArg Subtype.val ((h.equiv Φ).apply_symm_apply y)⟩

section Homeomorph

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  [TopologicalSpace F] [T2Space F]

/-- A continuous linear map that restricts to a bijection from the polyhedron of a complex with
finitely many faces onto a polyhedron in a Hausdorff space is a homeomorphism between them. -/
noncomputable def homeomorphOfLinearBijOn {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    (hK : K.faces.Finite) (Φ : E →ₗ[ℝ] F) (hΦ : Continuous Φ) (h : BijOn Φ K.space L.space) :
    K.space ≃ₜ L.space :=
  haveI : CompactSpace K.space := isCompact_iff_compactSpace.1 (isCompact_space_of_finite_faces hK)
  Continuous.homeoOfEquivCompactToT2 (f := h.equiv Φ)
    ((hΦ.comp continuous_subtype_val).subtype_mk _)

/-- The homeomorphism `homeomorphOfLinearBijOn` takes a point `x` of the polyhedron to `Φ x`. -/
@[simp]
theorem homeomorphOfLinearBijOn_apply {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    (hK : K.faces.Finite) (Φ : E →ₗ[ℝ] F) (hΦ : Continuous Φ) (h : BijOn Φ K.space L.space)
    (x : K.space) : (homeomorphOfLinearBijOn hK Φ hΦ h x : F) = Φ x :=
  rfl

/-- The map `Φ` takes the image of `y` under the inverse of `homeomorphOfLinearBijOn` back to `y`.
-/
@[simp]
theorem apply_homeomorphOfLinearBijOn_symm {K : SimplicialComplex ℝ E}
    {L : SimplicialComplex ℝ F} (hK : K.faces.Finite) (Φ : E →ₗ[ℝ] F) (hΦ : Continuous Φ)
    (h : BijOn Φ K.space L.space) (y : L.space) :
    Φ ((homeomorphOfLinearBijOn hK Φ hΦ h).symm y : E) = y :=
  congrArg Subtype.val ((homeomorphOfLinearBijOn hK Φ hΦ h).apply_symm_apply y)

/-- The homeomorphism of a linear bijection of polyhedra is piecewise linear. -/
theorem isPLMap_homeomorphOfLinearBijOn {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
    (hK : K.faces.Finite) (Φ : E →ₗ[ℝ] F) (hΦ : Continuous Φ) (h : BijOn Φ K.space L.space) :
    K.IsPLMap fun x => (homeomorphOfLinearBijOn hK Φ hΦ h x : F) :=
  isPLMap_of_linear hK Φ fun _ => rfl

/-- The inverse of the homeomorphism of a linear bijection of polyhedra is piecewise linear. -/
theorem isPLMap_homeomorphOfLinearBijOn_symm {K : SimplicialComplex ℝ E}
    {L : SimplicialComplex ℝ F} (hK : K.faces.Finite) (hL : L.faces.Finite) (Φ : E →ₗ[ℝ] F)
    (hΦ : Continuous Φ) (h : BijOn Φ K.space L.space) :
    L.IsPLMap fun y => ((homeomorphOfLinearBijOn hK Φ hΦ h).symm y : E) :=
  isPLMap_of_linear_bijOn hK hL Φ h fun y =>
    ⟨((homeomorphOfLinearBijOn hK Φ hΦ h).symm y).2,
      apply_homeomorphOfLinearBijOn_symm hK Φ hΦ h y⟩

end Homeomorph

/-! ### Images under injective linear maps -/

section Image

variable [DecidableEq E] [DecidableEq F] (K : SimplicialComplex ℝ E) (J : E →ₗ[ℝ] F)
  (hJ : Function.Injective J)

/-- The link of the image of a vertex in the image complex is the image of the link. -/
theorem link_imageOfInjOn (v : E) :
    (K.imageOfInjOn J hJ.injOn).link {J v} = (K.link {v}).imageOfInjOn J hJ.injOn := by
  have key : ∀ s : Finset E, s.image J ∈ ((K.imageOfInjOn J hJ.injOn).link {J v}).faces ↔
      s ∈ (K.link {v}).faces := by
    intro s
    have hmem : ∀ u : Finset E, u.image J ∈ (K.imageOfInjOn J hJ.injOn).faces ↔ u ∈ K.faces :=
      fun u => (Finset.image_injective hJ).mem_set_image
    show (s.image J ∈ (K.imageOfInjOn J hJ.injOn).faces ∧ Disjoint {J v} (s.image J) ∧
      {J v} ∪ s.image J ∈ (K.imageOfInjOn J hJ.injOn).faces) ↔
      (s ∈ K.faces ∧ Disjoint {v} s ∧ {v} ∪ s ∈ K.faces)
    rw [← Finset.image_singleton J v, Finset.disjoint_image hJ, ← Finset.image_union, hmem, hmem]
  refine SimplicialComplex.ext (Set.ext fun t => ⟨fun ht => ?_, ?_⟩)
  · obtain ⟨s, -, rfl⟩ := ht.1
    exact ⟨s, (key s).1 ht, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact (key s).2 hs

omit [DecidableEq E] in
/-- A piecewise linear homeomorphism from `K` to a complex `S` gives one from the image of `K`
under an injective linear map to `S`. -/
theorem nonempty_plEquiv_imageOfInjOn {S : SimplicialComplex ℝ G} (e : PLEquiv K S) :
    Nonempty (PLEquiv (K.imageOfInjOn J hJ.injOn) S) := by
  obtain ⟨Ψ, hΨ⟩ := J.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hJ)
  have hΨJ : ∀ x, Ψ (J x) = x := fun x => LinearMap.congr_fun hΨ x
  have hLK : (K.imageOfInjOn J hJ.injOn).space = J '' K.space := space_imageOfInjOn K J hJ.injOn
  have hmem : ∀ y : (K.imageOfInjOn J hJ.injOn).space, Ψ y ∈ K.space := by
    rintro ⟨y, hy⟩
    rw [hLK] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rwa [hΨJ]
  have hmem' : ∀ x : K.space, J x ∈ (K.imageOfInjOn J hJ.injOn).space :=
    fun x => hLK ▸ mem_image_of_mem J x.2
  have hJΨ : ∀ y : (K.imageOfInjOn J hJ.injOn).space, J (Ψ y) = y := by
    rintro ⟨y, hy⟩
    rw [hLK] at hy
    obtain ⟨x, -, rfl⟩ := hy
    rw [hΨJ]
  let e₀ : (K.imageOfInjOn J hJ.injOn).space ≃ K.space :=
    { toFun := fun y => ⟨Ψ y, hmem y⟩
      invFun := fun x => ⟨J x, hmem' x⟩
      left_inv := fun y => Subtype.ext (hJΨ y)
      right_inv := fun x => Subtype.ext (hΨJ x) }
  obtain ⟨hKfin, T, hTfin, hTK, hT⟩ := e.isPLMap_toFun
  obtain ⟨hSfin, T', hT'fin, hT'S, hT'⟩ := e.isPLMap_invFun
  refine ⟨⟨e₀.trans e.toEquiv, ⟨finite_faces_imageOfInjOn _ _ _ hKfin,
    T.imageOfInjOn J hJ.injOn, finite_faces_imageOfInjOn _ _ _ hTfin, ?_, ?_⟩,
    ⟨hSfin, T', hT'fin, hT'S, fun s hs => ?_⟩⟩⟩
  · rw [space_imageOfInjOn, hTK, hLK]
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨g, hg⟩ := hT s hs
    refine ⟨g.comp Ψ.toAffineMap, fun y hy => ?_⟩
    rw [Finset.coe_image, ← J.image_convexHull] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    have hx' : Ψ (y : F) ∈ convexHull ℝ (s : Set E) := by
      rw [← hxy, hΨJ]
      exact hx
    exact hg (e₀ y) hx'
  · obtain ⟨g, hg⟩ := hT' s hs
    refine ⟨J.toAffineMap.comp g, fun z hz => ?_⟩
    exact congrArg J (hg z hz)

/-- The image of a combinatorial manifold under an injective linear map is a combinatorial
manifold of the same dimension. -/
theorem IsCombinatorialManifold.imageOfInjOn {K : SimplicialComplex ℝ E} {n : ℕ}
    (hK : K.IsCombinatorialManifold n) (J : E →ₗ[ℝ] F) (hJ : Function.Injective J) :
    (K.imageOfInjOn J hJ.injOn).IsCombinatorialManifold n := by
  refine ⟨finite_faces_imageOfInjOn _ _ _ hK.1, fun w hw => ?_⟩
  obtain ⟨s, hs, hsw⟩ : ∃ s ∈ K.faces, s.image J = {w} := hw
  obtain ⟨v, rfl⟩ : ∃ v, s = {v} := by
    refine Finset.card_eq_one.1 ?_
    rw [← Finset.card_image_of_injective s hJ, hsw, Finset.card_singleton]
  obtain rfl : J v = w := by
    rw [Finset.image_singleton] at hsw
    exact Finset.singleton_injective hsw
  have hv := hK.2 v hs
  rw [link_imageOfInjOn K J hJ]
  cases n with
  | zero =>
    show ((K.link {v}).imageOfInjOn J hJ.injOn).faces = ∅
    have hv' : (K.link {v}).faces = ∅ := hv
    show (fun s : Finset E => s.image J) '' (K.link {v}).faces = ∅
    rw [hv', Set.image_empty]
  | succ m =>
    obtain ⟨e⟩ : (K.link {v}).IsCombinatorialSphere m := hv
    exact nonempty_plEquiv_imageOfInjOn (K.link {v}) J hJ e

omit [DecidableEq E] in
/-- A linear map `Φ` with `Φ ∘ J = R`, for injective linear maps `J` and `R`, restricts to a
bijection from the image of a complex under `J` to its image under `R`. -/
theorem bijOn_imageOfInjOn [DecidableEq G] (R : E →ₗ[ℝ] G) (hR : Function.Injective R)
    (Φ : F →ₗ[ℝ] G) (hΦ : ∀ x, Φ (J x) = R x) :
    BijOn Φ (K.imageOfInjOn J hJ.injOn).space (K.imageOfInjOn R hR.injOn).space := by
  rw [space_imageOfInjOn, space_imageOfInjOn]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, (hΦ x).symm⟩
  · rintro _ ⟨x, -, rfl⟩ _ ⟨x', -, rfl⟩ hxx'
    rw [hΦ, hΦ] at hxx'
    rw [hR hxx']
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨J x, ⟨x, hx, rfl⟩, hΦ x⟩

end Image

end Geometry.SimplicialComplex
