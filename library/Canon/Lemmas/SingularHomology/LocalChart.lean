/-
The local homology of a space at a point with a chart.
-/
import Canon.Lemmas.SingularHomology.ChartBall
import Canon.Lemmas.SingularHomology.DetectionBoundary
import Canon.Lemmas.SingularHomology.DetectionGenerator
import Canon.Lemmas.SingularHomology.NormalizedRelative
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# The local homology at a point with a chart

For a point `x` of a space `X`, the local homology `H_i(X, X ∖ x; R)` is the relative singular
homology `TopCat.relativeSingularHomologyFunctor` of the pair of `X` and the complement of `x`.
This file gives its values at a point with a chart.

## Main results

* `TopCat.relativeSingularHomologyComplSingletonIso`: the local homology at `x` is the homology
  `AlgebraicTopology.homologyAlong` of `X` along `{x}`, for which excision is proved.
* `TopCat.nonempty_iso_relativeSingularHomology_of_isOpenEmbedding`,
  `TopCat.isZero_relativeSingularHomology_of_isOpenEmbedding`: if an open piece of `X` about `x`
  is also an open piece of a real normed space of dimension `n`, then `H_n(X, X ∖ x; R) ≅ R` and
  `H_i(X, X ∖ x; R) = 0` for `i ≠ n`.
* `TopCat.nonempty_iso_relativeSingularHomology_of_mem_source`,
  `TopCat.isZero_relativeSingularHomology_of_mem_source`: the same for a point of the source of
  a chart.
* `TopCat.nonempty_iso_relativeSingularHomology_of_homeomorph`,
  `TopCat.isZero_relativeSingularHomology_of_homeomorph`: the same for a space homeomorphic to a
  manifold modelled on a real normed space of dimension `n`.
* `TopCat.isZero_relativeSingularHomology_of_mem_source_of_boundary`: at a point sent to the
  boundary hyperplane by a chart with values in a closed half space, `H_i(X, X ∖ x; R) = 0` for
  all `i`.
* `TopCat.nonempty_iso_relativeSingularHomology_of_mem_source_of_interior`,
  `TopCat.isZero_relativeSingularHomology_of_mem_source_of_interior`: at a point sent to the
  open half space by such a chart, the values are those of a point of `ℝⁿ`.
* `Set.setOf_val_ne_eq_compl_singleton`: in a subspace `S`, the set of the points other than `x`
  is the complement of the point `x` of `S`.
-/

universe u

open CategoryTheory Limits Set Topology

/-- In a subspace `S`, the points whose value is not `x` form the complement of the point `x` of
`S`. -/
theorem Set.setOf_val_ne_eq_compl_singleton {α : Type*} {S : Set α} {x : α} (hx : x ∈ S) :
    {p : S | (p : α) ≠ x} = {(⟨x, hx⟩ : S)}ᶜ :=
  Set.ext fun p => not_congr (Subtype.ext_iff (a1 := p) (a2 := ⟨x, hx⟩)).symm

namespace ModuleCat

variable {R : Type u} [CommRing R]

/-- A module in which the multiples of one element `μ` by the scalars are all the elements, each
once, is isomorphic to the ring of scalars. -/
theorem nonempty_iso_of_bijective_smul {M : ModuleCat.{u} R} (μ : M)
    (h : Function.Bijective fun r : R => r • μ) : Nonempty (M ≅ ModuleCat.of R R) :=
  ⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton R M μ) h).symm.toModuleIso⟩

end ModuleCat

namespace TopCat

/-- The dimension of `ℝⁿ`, taken in any universe. -/
theorem finrank_ulift_euclideanSpace (n : ℕ) :
    Module.finrank ℝ (ULift.{u} (EuclideanSpace ℝ (Fin n))) = n := by
  rw [(ULift.moduleEquiv (R := ℝ) (M := EuclideanSpace ℝ (Fin n))).finrank_eq,
    finrank_euclideanSpace_fin]

variable (R : Type u) [CommRing R] {X : Type u} [TopologicalSpace X]

/-- The local homology `H_i(X, X ∖ x; R)` of `TopCat.relativeSingularHomologyFunctor` is the
homology `AlgebraicTopology.homologyAlong` of `X` along `{x}`. -/
noncomputable def relativeSingularHomologyComplSingletonIso {A : Set X} {x : X}
    (hA : A = {x}ᶜ) (i : ℕ) :
    (relativeSingularHomologyFunctor R (i : ℤ)).obj (pair (of X) A) ≅
      AlgebraicTopology.homologyAlong R ({x} : Set X) i :=
  relativeSingularHomologyPairIso R (of X) A i ≪≫ eqToIso (by rw [hA])

section Chart

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {W : Type u} [TopologicalSpace W] [T1Space X]

/-- **Local homology in the dimension of a chart.**  Let `g₁ : W → X` and `g₂ : W → F` be open
embeddings of one space into a space `X` with closed points and into a real normed space `F` of
finite dimension `n`.  At a point `x = g₁ w`, the local homology `H_n(X, X ∖ x; R)` is
isomorphic to `R`. -/
theorem nonempty_iso_relativeSingularHomology_of_isOpenEmbedding (g₁ : W → X)
    (hg₁ : IsOpenEmbedding g₁) (g₂ : W → F) (hg₂ : IsOpenEmbedding g₂) (w : W) {A : Set X}
    (hA : A = {g₁ w}ᶜ) :
    Nonempty ((relativeSingularHomologyFunctor R ((Module.finrank ℝ F : ℕ) : ℤ)).obj
      (pair (of X) A) ≅ ModuleCat.of R R) := by
  obtain ⟨μ, hμ⟩ := AlgebraicTopology.homologyAlong.exists_bijective_smul_singleton_of_isOpenEmbedding
    R (⟨g₁, hg₁.continuous⟩ : C(W, X)) hg₁ (⟨g₂, hg₂.continuous⟩ : C(W, F)) hg₂ w
    isClosed_singleton
  obtain ⟨e⟩ := ModuleCat.nonempty_iso_of_bijective_smul μ hμ
  exact ⟨relativeSingularHomologyComplSingletonIso R hA _ ≪≫ e⟩

/-- **Local homology off the dimension of a chart.**  Let `g₁ : W → X` and `g₂ : W → F` be open
embeddings of one space into a space `X` with closed points and into a real normed space `F` of
finite dimension `n`.  At a point `x = g₁ w`, the local homology `H_i(X, X ∖ x; R)` vanishes for
`i ≠ n`. -/
theorem isZero_relativeSingularHomology_of_isOpenEmbedding (g₁ : W → X)
    (hg₁ : IsOpenEmbedding g₁) (g₂ : W → F) (hg₂ : IsOpenEmbedding g₂) (w : W) {A : Set X}
    (hA : A = {g₁ w}ᶜ) {i : ℕ} (hi : i ≠ Module.finrank ℝ F) :
    IsZero ((relativeSingularHomologyFunctor R (i : ℤ)).obj (pair (of X) A)) := by
  have h1 := ModuleCat.isZero_iff_subsingleton.1
    (AlgebraicTopology.homologyAlong.isZero_singleton_of_isOpenEmbedding_of_ne_finrank R g₂ hg₂ w
      hi)
  have h2 := (AlgebraicTopology.homologyAlong.bijective_map R g₁ hg₁ w i).2.subsingleton
  exact (ModuleCat.isZero_iff_subsingleton.2 h2).of_iso
    (relativeSingularHomologyComplSingletonIso R hA i)

/-- At a point `x` of the source of a chart of `X` with values in a real normed space of finite
dimension `n`, the local homology `H_n(X, X ∖ x; R)` is isomorphic to `R`. -/
theorem nonempty_iso_relativeSingularHomology_of_mem_source (e : OpenPartialHomeomorph X F)
    {x : X} (hx : x ∈ e.source) {A : Set X} (hA : A = {x}ᶜ) :
    Nonempty ((relativeSingularHomologyFunctor R ((Module.finrank ℝ F : ℕ) : ℤ)).obj
      (pair (of X) A) ≅ ModuleCat.of R R) :=
  nonempty_iso_relativeSingularHomology_of_isOpenEmbedding R (Subtype.val : e.source → X)
    e.open_source.isOpenEmbedding_subtypeVal (e.source.domRestrict e) e.isOpenEmbedding_restrict
    ⟨x, hx⟩ hA

/-- At a point `x` of the source of a chart of `X` with values in a real normed space of finite
dimension `n`, the local homology `H_i(X, X ∖ x; R)` vanishes for `i ≠ n`. -/
theorem isZero_relativeSingularHomology_of_mem_source (e : OpenPartialHomeomorph X F)
    {x : X} (hx : x ∈ e.source) {A : Set X} (hA : A = {x}ᶜ) {i : ℕ}
    (hi : i ≠ Module.finrank ℝ F) :
    IsZero ((relativeSingularHomologyFunctor R (i : ℤ)).obj (pair (of X) A)) :=
  isZero_relativeSingularHomology_of_isOpenEmbedding R (Subtype.val : e.source → X)
    e.open_source.isOpenEmbedding_subtypeVal (e.source.domRestrict e) e.isOpenEmbedding_restrict
    ⟨x, hx⟩ hA hi

/-- At a point `x` of a space `X` with closed points that is homeomorphic to a manifold modelled
on a real normed space of finite dimension `n`, the local homology `H_n(X, X ∖ x; R)` is
isomorphic to `R`. -/
theorem nonempty_iso_relativeSingularHomology_of_homeomorph {M : Type u} [TopologicalSpace M]
    [ChartedSpace F M] (h : X ≃ₜ M) {x : X} {A : Set X} (hA : A = {x}ᶜ) :
    Nonempty ((relativeSingularHomologyFunctor R ((Module.finrank ℝ F : ℕ) : ℤ)).obj
      (pair (of X) A) ≅ ModuleCat.of R R) :=
  nonempty_iso_relativeSingularHomology_of_mem_source R
    (h.toOpenPartialHomeomorph.trans (chartAt F (h x))) (by simp) hA

/-- At a point `x` of a space `X` with closed points that is homeomorphic to a manifold modelled
on a real normed space of finite dimension `n`, the local homology `H_i(X, X ∖ x; R)` vanishes
for `i ≠ n`. -/
theorem isZero_relativeSingularHomology_of_homeomorph {M : Type u} [TopologicalSpace M]
    [ChartedSpace F M] (h : X ≃ₜ M) {x : X} {A : Set X} (hA : A = {x}ᶜ) {i : ℕ}
    (hi : i ≠ Module.finrank ℝ F) :
    IsZero ((relativeSingularHomologyFunctor R (i : ℤ)).obj (pair (of X) A)) :=
  isZero_relativeSingularHomology_of_mem_source R
    (h.toOpenPartialHomeomorph.trans (chartAt F (h x))) (by simp) hA hi

end Chart

section HalfSpace

variable [T2Space X] {n : ℕ} [NeZero n]

/-- **Local homology at a boundary point.**  If a chart of a Hausdorff space `X`, an open
embedding of an open subset into the closed half space of `ℝⁿ`, sends the point `y` to the
boundary hyperplane, then the local homology `H_i(X, X ∖ y; R)` vanishes in every degree. -/
theorem isZero_relativeSingularHomology_of_boundary {U : Set X}
    (hU : IsOpen U) (φ : U → EuclideanHalfSpace n) (hφ : IsOpenEmbedding φ) (y : U)
    (hy : (φ y).1 0 = 0) {A : Set X} (hA : A = {(y : X)}ᶜ) (i : ℕ) :
    IsZero ((relativeSingularHomologyFunctor R (i : ℤ)).obj (pair (of X) A)) :=
  (AlgebraicTopology.relativeHomology.isZero_compl_singleton_of_boundary R hU φ hφ y hy i).of_iso
    (relativeSingularHomologyComplSingletonIso R hA i)

/-- At a point `x` which a chart of the Hausdorff space `X` with values in the closed half space
of `ℝⁿ` sends to the boundary hyperplane, the local homology `H_i(X, X ∖ x; R)` vanishes in
every degree. -/
theorem isZero_relativeSingularHomology_of_mem_source_of_boundary
    (e : OpenPartialHomeomorph X (EuclideanHalfSpace n)) {x : X} (hx : x ∈ e.source)
    (h0 : (e x).1 0 = 0) {A : Set X} (hA : A = {x}ᶜ) (i : ℕ) :
    IsZero ((relativeSingularHomologyFunctor R (i : ℤ)).obj (pair (of X) A)) :=
  isZero_relativeSingularHomology_of_boundary R e.open_source (e.source.domRestrict e)
    e.isOpenEmbedding_restrict ⟨x, hx⟩ h0 hA i

/-- At a point `x` which a chart of the Hausdorff space `X` with values in the closed half space
of `ℝⁿ` sends to the open half space, the local homology `H_n(X, X ∖ x; R)` is isomorphic to
`R`. -/
theorem nonempty_iso_relativeSingularHomology_of_mem_source_of_interior
    (e : OpenPartialHomeomorph X (EuclideanHalfSpace n)) {x : X} (hx : x ∈ e.source)
    (h0 : 0 < (e x).1 0) {A : Set X} (hA : A = {x}ᶜ) :
    Nonempty ((relativeSingularHomologyFunctor R (n : ℤ)).obj (pair (of X) A) ≅
      ModuleCat.of R R) := by
  obtain ⟨g₁, g₂, hg₁, hg₂, h₁, -⟩ := AlgebraicTopology.exists_isOpenEmbedding_of_interior
    e.open_source (e.source.domRestrict e) e.isOpenEmbedding_restrict
  have h := nonempty_iso_relativeSingularHomology_of_isOpenEmbedding R g₁ hg₁ g₂ hg₂
    ⟨⟨x, hx⟩, h0⟩ (A := A) (by rw [h₁]; exact hA)
  rwa [finrank_ulift_euclideanSpace] at h

/-- At a point `x` which a chart of the Hausdorff space `X` with values in the closed half space
of `ℝⁿ` sends to the open half space, the local homology `H_i(X, X ∖ x; R)` vanishes for
`i ≠ n`. -/
theorem isZero_relativeSingularHomology_of_mem_source_of_interior
    (e : OpenPartialHomeomorph X (EuclideanHalfSpace n)) {x : X} (hx : x ∈ e.source)
    (h0 : 0 < (e x).1 0) {A : Set X} (hA : A = {x}ᶜ) {i : ℕ} (hi : i ≠ n) :
    IsZero ((relativeSingularHomologyFunctor R (i : ℤ)).obj (pair (of X) A)) := by
  obtain ⟨g₁, g₂, hg₁, hg₂, h₁, -⟩ := AlgebraicTopology.exists_isOpenEmbedding_of_interior
    e.open_source (e.source.domRestrict e) e.isOpenEmbedding_restrict
  exact isZero_relativeSingularHomology_of_isOpenEmbedding R g₁ hg₁ g₂ hg₂
    ⟨⟨x, hx⟩, h0⟩ (A := A) (by rw [h₁]; exact hA) (by rwa [finrank_ulift_euclideanSpace])

end HalfSpace

end TopCat
