/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Geometry/Manifold/Diffeomorph.lean
  Copyright (c) 2020 Nicolò Cavalleri. Authors: Nicolò Cavalleri, Yury Kudryashov
-/
/-
Products of a manifold without boundary with a manifold with boundary, over the half-space.
-/
import Canon.Manifold.ModelChange
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# The product `ℝ^m × [0, ∞) × ℝ^(k-1)` as a half-space

The product of an `m`-manifold without boundary, charted over `EuclideanSpace ℝ (Fin m)`, and
a `k`-manifold with boundary, charted over `EuclideanHalfSpace k`, is charted by Mathlib over the
product of the two model spaces.  This file moves such a product to the single model space
`EuclideanHalfSpace n`, `n = m + k`, with `Manifold.ModelChange`.

The coordinates are distributed by an arbitrary bijection `e : Fin m ⊕ Fin k ≃ Fin n` which sends
the coordinate `0` of the half-space factor to the coordinate `0`, so that the result is literally
charted over `EuclideanHalfSpace n` for the numeral `n` chosen by the user.

* `Manifold.euclideanProdHalfSpace e he`: the homeomorphism of model spaces.
* `Manifold.EuclideanProdOverHalfSpace e he P`: a space `P` charted over the product model,
  charted over the half-space instead; it is a manifold of the same smoothness, the identity is a
  diffeomorphism, and the boundary is the same.

* `Manifold.prodCongrDiffeomorph`: the product of two diffeomorphisms between manifolds over
  arbitrary models, used to describe such products.

The companion case with the half-line factor first is `Manifold.ProdOverHalfSpace`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Manifold

/-- The homeomorphism `ℝ^m × {y ∈ ℝ^k | 0 ≤ y 0} ≃ₜ {z ∈ ℝ^n | 0 ≤ z 0}` which distributes the
coordinates of the two factors according to a bijection `e : Fin m ⊕ Fin k ≃ Fin n` sending the
coordinate `0` of the half-space factor to the coordinate `0`. -/
def euclideanProdHalfSpace {m k n : ℕ} [NeZero k] [NeZero n]
    (e : Fin m ⊕ Fin k ≃ Fin n) (he : e (Sum.inr 0) = 0) :
    ModelProd (EuclideanSpace ℝ (Fin m)) (EuclideanHalfSpace k) ≃ₜ EuclideanHalfSpace n where
  toFun p := ⟨WithLp.toLp 2 fun i => Sum.elim p.1.ofLp p.2.val.ofLp (e.symm i), by
    have h0 : e.symm 0 = Sum.inr 0 := by rw [← he, Equiv.symm_apply_apply]
    simpa [h0] using p.2.property⟩
  invFun z := (WithLp.toLp 2 fun j => z.val (e (Sum.inl j)),
    ⟨WithLp.toLp 2 fun j => z.val (e (Sum.inr j)), by simpa [he] using z.property⟩)
  left_inv p := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · ext j; simp
    · ext j; simp
  right_inv z := by
    refine Subtype.ext ?_
    ext i
    obtain ⟨s, rfl⟩ := e.surjective i
    cases s <;> simp
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    obtain ⟨s, rfl⟩ := e.surjective i
    cases s with
    | inl j =>
      simp only [Equiv.symm_apply_apply, Sum.elim_inl]
      exact (PiLp.continuous_apply 2 _ j).comp continuous_fst
    | inr j =>
      simp only [Equiv.symm_apply_apply, Sum.elim_inr]
      exact (PiLp.continuous_apply 2 _ j).comp (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := by
    refine Continuous.prodMk ?_ (Continuous.subtype_mk ?_ _)
    · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
      exact (PiLp.continuous_apply 2 _ _).comp continuous_subtype_val
    · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
      exact (PiLp.continuous_apply 2 _ _).comp continuous_subtype_val

section

variable {m k n : ℕ} [NeZero k] [NeZero n] (e : Fin m ⊕ Fin k ≃ Fin n) (he : e (Sum.inr 0) = 0)

/-- The coordinates of `euclideanProdHalfSpace e he (t, y)` coming from the first factor are
those of `t`. -/
theorem euclideanProdHalfSpace_apply_inl
    (p : ModelProd (EuclideanSpace ℝ (Fin m)) (EuclideanHalfSpace k)) (j : Fin m) :
    (euclideanProdHalfSpace e he p).val (e (Sum.inl j)) = p.1 j := by
  simp [euclideanProdHalfSpace]

/-- The coordinates of `euclideanProdHalfSpace e he (t, y)` coming from the half-space factor
are those of `y`. -/
theorem euclideanProdHalfSpace_apply_inr
    (p : ModelProd (EuclideanSpace ℝ (Fin m)) (EuclideanHalfSpace k)) (j : Fin k) :
    (euclideanProdHalfSpace e he p).val (e (Sum.inr j)) = p.2.val j := by
  simp [euclideanProdHalfSpace]

/-- The coordinate `0` of `euclideanProdHalfSpace e he (t, y)` is the coordinate `0` of `y`. -/
theorem euclideanProdHalfSpace_apply_zero
    (p : ModelProd (EuclideanSpace ℝ (Fin m)) (EuclideanHalfSpace k)) :
    (euclideanProdHalfSpace e he p).val 0 = p.2.val 0 := by
  rw [← euclideanProdHalfSpace_apply_inr e he p 0, he]

/-- `euclideanProdHalfSpace e he` is smooth from the product model to the half-space model. -/
theorem contMDiffOn_euclideanProdHalfSpace (K : WithTop ℕ∞)
    (s : Set (ModelProd (EuclideanSpace ℝ (Fin m)) (EuclideanHalfSpace k))) :
    ContMDiffOn ((𝓡 m).prod (𝓡∂ k)) (𝓡∂ n) K (euclideanProdHalfSpace e he) s := by
  refine contMDiffOn_of_model_eq (U := univ)
    (Φ := fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) =>
      (WithLp.toLp 2 fun i => Sum.elim p.1.ofLp p.2.ofLp (e.symm i) : EuclideanSpace ℝ (Fin n)))
    (euclideanProdHalfSpace e he).continuous.continuousOn ?_ (subset_univ _) fun x _ => rfl
  refine ContDiff.contDiffOn (contDiff_piLp' 2 fun i => ?_)
  obtain ⟨s, rfl⟩ := e.surjective i
  cases s with
  | inl j =>
    simp only [Equiv.symm_apply_apply, Sum.elim_inl]
    exact (contDiff_piLp_apply (𝕜 := ℝ) 2 (i := j)).comp contDiff_fst
  | inr j =>
    simp only [Equiv.symm_apply_apply, Sum.elim_inr]
    exact (contDiff_piLp_apply (𝕜 := ℝ) 2 (i := j)).comp contDiff_snd

/-- The inverse of `euclideanProdHalfSpace e he` is smooth from the half-space model to the
product model. -/
theorem contMDiffOn_euclideanProdHalfSpace_symm (K : WithTop ℕ∞)
    (s : Set (EuclideanHalfSpace n)) :
    ContMDiffOn (𝓡∂ n) ((𝓡 m).prod (𝓡∂ k)) K (euclideanProdHalfSpace e he).symm s := by
  refine contMDiffOn_of_model_eq (U := univ)
    (Φ := fun z : EuclideanSpace ℝ (Fin n) =>
      ((WithLp.toLp 2 fun j => z.ofLp (e (Sum.inl j)) : EuclideanSpace ℝ (Fin m)),
        (WithLp.toLp 2 fun j => z.ofLp (e (Sum.inr j)) : EuclideanSpace ℝ (Fin k))))
    (euclideanProdHalfSpace e he).symm.continuous.continuousOn ?_ (subset_univ _) fun x _ => rfl
  refine ContDiff.contDiffOn (ContDiff.prodMk ?_ ?_)
  · exact contDiff_piLp' 2 fun _ => contDiff_piLp_apply 2
  · exact contDiff_piLp' 2 fun _ => contDiff_piLp_apply 2

/-- The hypothesis of `ModelChange` for `euclideanProdHalfSpace e he`, which is defined
everywhere. -/
theorem chartAt_mem_source_euclideanProdHalfSpace (P : Type*) [TopologicalSpace P]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin m)) (EuclideanHalfSpace k)) P] (x : P) :
    chartAt (ModelProd (EuclideanSpace ℝ (Fin m)) (EuclideanHalfSpace k)) x x ∈
      (euclideanProdHalfSpace e he).toOpenPartialHomeomorph.source :=
  mem_univ _

/-- A space charted over `ℝ^m × [0, ∞) × ℝ^(k-1)` (such as `M × N` for an `m`-manifold `M`
without boundary and a `k`-manifold `N` with boundary), charted instead over the half-space of
dimension `n` through `euclideanProdHalfSpace e he`. -/
abbrev EuclideanProdOverHalfSpace (P : Type*) [TopologicalSpace P]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin m)) (EuclideanHalfSpace k)) P] : Type _ :=
  ModelChange (euclideanProdHalfSpace e he).toOpenPartialHomeomorph P
    (chartAt_mem_source_euclideanProdHalfSpace e he P)

namespace EuclideanProdOverHalfSpace

variable (P : Type*) [TopologicalSpace P]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin m)) (EuclideanHalfSpace k)) P]

/-- Over the half-space, the product is a manifold of the same smoothness. -/
instance instIsManifold {K : WithTop ℕ∞} [IsManifold ((𝓡 m).prod (𝓡∂ k)) K P] :
    IsManifold (𝓡∂ n) K (EuclideanProdOverHalfSpace e he P) :=
  ModelChange.isManifold ((𝓡 m).prod (𝓡∂ k)) (𝓡∂ n)
    (ψ := (euclideanProdHalfSpace e he).toOpenPartialHomeomorph)
    (contMDiffOn_euclideanProdHalfSpace e he K _) (contMDiffOn_euclideanProdHalfSpace_symm e he K _)
    P _

/-- The identity of `P`, as a diffeomorphism onto `EuclideanProdOverHalfSpace e he P`. -/
def diffeomorph (K : WithTop ℕ∞) [IsManifold ((𝓡 m).prod (𝓡∂ k)) K P] :
    P ≃ₘ^K⟮(𝓡 m).prod (𝓡∂ k), 𝓡∂ n⟯ EuclideanProdOverHalfSpace e he P :=
  ModelChange.diffeomorph ((𝓡 m).prod (𝓡∂ k)) (𝓡∂ n)
    (ψ := (euclideanProdHalfSpace e he).toOpenPartialHomeomorph)
    (contMDiffOn_euclideanProdHalfSpace e he K _) (contMDiffOn_euclideanProdHalfSpace_symm e he K _)
    P _

/-- The boundary of `EuclideanProdOverHalfSpace e he P` is the boundary of `P`. -/
theorem boundary_eq [IsManifold ((𝓡 m).prod (𝓡∂ k)) 1 P] :
    (𝓡∂ n).boundary (EuclideanProdOverHalfSpace e he P) =
      ModelChange.equiv _ P _ '' ((𝓡 m).prod (𝓡∂ k)).boundary P :=
  ModelChange.boundary_eq (ψ := (euclideanProdHalfSpace e he).toOpenPartialHomeomorph)
    (contMDiffOn_euclideanProdHalfSpace e he 1 _)
    (contMDiffOn_euclideanProdHalfSpace_symm e he 1 _) one_ne_zero P _

/-- If `P` has no boundary, neither has `EuclideanProdOverHalfSpace e he P`. -/
instance instBoundarylessManifold [IsManifold ((𝓡 m).prod (𝓡∂ k)) 1 P]
    [BoundarylessManifold ((𝓡 m).prod (𝓡∂ k)) P] :
    BoundarylessManifold (𝓡∂ n) (EuclideanProdOverHalfSpace e he P) := by
  apply ModelWithCorners.Boundaryless.of_boundary_eq_empty
  rw [boundary_eq, ModelWithCorners.Boundaryless.boundary_eq_empty, image_empty]

end EuclideanProdOverHalfSpace

end

/-! ### Products of diffeomorphisms

Mathlib's `Diffeomorph.prodCongr` asks the two models of the second factor to share their model
vector space.  `prodCongrDiffeomorph` is the product of two diffeomorphisms without that
restriction; it is needed when a factor is charted over a half-space on one side and over a
product of model spaces on the other. -/

section ProdCongr

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
  {G : Type*} [TopologicalSpace G] {G' : Type*} [TopologicalSpace G']
  {I : ModelWithCorners 𝕜 E H} {I' : ModelWithCorners 𝕜 E' H'}
  {J : ModelWithCorners 𝕜 F G} {J' : ModelWithCorners 𝕜 F' G'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace G' N'] {n : WithTop ℕ∞}

/-- The product of two diffeomorphisms, between products of manifolds over arbitrary models. -/
def prodCongrDiffeomorph (h₁ : M ≃ₘ^n⟮I, I'⟯ M') (h₂ : N ≃ₘ^n⟮J, J'⟯ N') :
    (M × N) ≃ₘ^n⟮I.prod J, I'.prod J'⟯ M' × N' where
  toEquiv := h₁.toEquiv.prodCongr h₂.toEquiv
  contMDiff_toFun := (h₁.contMDiff.comp contMDiff_fst).prodMk (h₂.contMDiff.comp contMDiff_snd)
  contMDiff_invFun :=
    (h₁.symm.contMDiff.comp contMDiff_fst).prodMk (h₂.symm.contMDiff.comp contMDiff_snd)

/-- The product of two diffeomorphisms acts on each factor. -/
@[simp]
theorem coe_prodCongrDiffeomorph (h₁ : M ≃ₘ^n⟮I, I'⟯ M') (h₂ : N ≃ₘ^n⟮J, J'⟯ N') :
    ⇑(prodCongrDiffeomorph h₁ h₂) = Prod.map h₁ h₂ :=
  rfl

/-- The inverse of a product of two diffeomorphisms is the product of the inverses. -/
@[simp]
theorem prodCongrDiffeomorph_symm (h₁ : M ≃ₘ^n⟮I, I'⟯ M') (h₂ : N ≃ₘ^n⟮J, J'⟯ N') :
    (prodCongrDiffeomorph h₁ h₂).symm = prodCongrDiffeomorph h₁.symm h₂.symm :=
  rfl

end ProdCongr

end Manifold
