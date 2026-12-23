import Canon.Models.LocalHomologyPairs
import Canon.Models.PuncturedEuclidean
import Canon.Models.ConvexLocalHomology

open CategoryTheory CategoryTheory.Limits Set

noncomputable section

namespace ConvexUnionLocalHomology

universe u

open LocalHomologyPairs

section Reconcile

variable (R : Type u) [CommRing R] {M : Type u} [TopologicalSpace M]

/-- The local homology of `ConvexLocalHomology` is that of `LocalHomologyPairs`. -/
theorem LH_eq (K : Set M) (k : ℕ) :
    ConvexLocalHomology.LH R M K k = LocalHomologyPairs.LH R M K k :=
  rfl

/-- The restriction of `ConvexLocalHomology` is that of `LocalHomologyPairs`. -/
theorem restrict_eq_restrict {K L : Set M} (h : K ⊆ L) (k : ℕ) :
    ConvexLocalHomology.restrict R h k = LocalHomologyPairs.restrict R h k :=
  rfl

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {x : E}

/-- For `K` compact and convex in a real normed space `E` and `x ∈ K`, the restriction
`H_k(E, E ∖ K; R) → H_k(E, E ∖ x; R)` is bijective in every degree `k`. -/
theorem bijective_restrict_of_convex (hK : Convex ℝ K) (hKc : IsCompact K) (hx : x ∈ K)
    (k : ℕ) : Function.Bijective (restrict R (M := E) (singleton_subset_iff.2 hx) k) :=
  ConvexLocalHomology.bijective_restrict_of_convex R hK hKc hx k

/-- For `K` compact and convex and `x ∈ K`, the restriction as a linear equivalence
`H_k(E, E ∖ K; R) ≃ H_k(E, E ∖ x; R)`. -/
def convexRestrictEquiv (hK : Convex ℝ K) (hKc : IsCompact K) (hx : x ∈ K) (k : ℕ) :
    LH R E K k ≃ₗ[R] LH R E {x} k :=
  LinearEquiv.ofBijective _ (bijective_restrict_of_convex R hK hKc hx k)

/-- The restriction `H_k(E, E ∖ K; R) → H_k(E, E ∖ x; R)` is injective for `K` compact convex
and `x ∈ K`. -/
theorem injective_restrict_of_convex (hK : Convex ℝ K) (hKc : IsCompact K) (hx : x ∈ K)
    (k : ℕ) : Function.Injective (restrict R (M := E) (singleton_subset_iff.2 hx) k) :=
  (bijective_restrict_of_convex R hK hKc hx k).1

end Reconcile

section Points

variable (R : Type u) [CommRing R] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The segment `[x, y]`, as the convex hull of `{x, y}`, is convex. -/
theorem convex_hullPair (x y : E) : Convex ℝ (convexHull ℝ ({x, y} : Set E)) :=
  convex_convexHull ℝ _

/-- The convex hull of `{x, y}` is compact. -/
theorem isCompact_hullPair (x y : E) : IsCompact (convexHull ℝ ({x, y} : Set E)) :=
  (toFinite _).isCompact_convexHull ℝ

/-- For any two points `x`, `y` of a real normed space `E`,
`H_k(E, E ∖ x; R) ≃ H_k(E, E ∖ y; R)`: both are restrictions of the local homology at the
segment `[x, y]`. -/
def pointEquiv (x y : E) (k : ℕ) : LH R E {x} k ≃ₗ[R] LH R E {y} k :=
  (convexRestrictEquiv R (convex_hullPair x y) (isCompact_hullPair x y)
    (subset_convexHull ℝ _ (mem_insert x _)) k).symm.trans
  (convexRestrictEquiv R (convex_hullPair x y) (isCompact_hullPair x y)
    (subset_convexHull ℝ _ (mem_insert_of_mem x (mem_singleton y))) k)

end Points

section Computation

variable (R : Type) [CommRing R] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- The local computation at any point `x` of a real normed space `F` of dimension `n`:
`H_n(F, F ∖ x; R) ≃ R`. -/
def localEquivAt {n : ℕ} (hF : Module.finrank ℝ F = n) (x : F) : LH R F {x} n ≃ₗ[R] R :=
  (pointEquiv R x 0 n).trans (PuncturedEuclidean.localEquiv R hF)

/-- At any point `x` of a real normed space `F` of dimension `n`, `H_k(F, F ∖ x; R)` vanishes
in every degree `k ≠ n`. -/
theorem subsingleton_LH_at {n k : ℕ} (hF : Module.finrank ℝ F = n) (hk : k ≠ n) (x : F) :
    Subsingleton (LH R F {x} k) :=
  have := PuncturedEuclidean.subsingleton_LH R hF hk
  (pointEquiv R x 0 k).toEquiv.subsingleton

end Computation

section Empty

variable (R : Type u) [CommRing R] {M : Type u} [TopologicalSpace M]

/-- The inclusion `M ∖ ∅ → M` is an isomorphism of spaces. -/
theorem isIso_complMap_empty :
    IsIso (TopPair.ofSubset ((∅ : Set (TopCat.of M))ᶜ : Set (TopCat.of M))).map := by
  let e : TopCat.of ↥((∅ : Set M)ᶜ) ≅ TopCat.of M :=
    TopCat.isoOfHomeo ((Homeomorph.setCongr compl_empty).trans (Homeomorph.Set.univ M))
  have h : (TopPair.ofSubset ((∅ : Set (TopCat.of M))ᶜ : Set (TopCat.of M))).map = e.hom := rfl
  rw [h]
  exact e.isIso_hom

/-- `H_k(M, M ∖ ∅; R)` vanishes in every degree. -/
theorem subsingleton_LH_empty (k : ℕ) : Subsingleton (LH R M ∅ k) := by
  have := isIso_complMap_empty (M := M)
  have : IsIso (complIncl R (∅ : Set M)) := Functor.map_isIso _ _
  exact ModuleCat.subsingleton_of_isZero
    ((HomologicalComplex.acyclic_of_isZero _ (isZero_cokernel_of_epi _) k).isZero_homology)

end Empty

section Convex

variable {R : Type u} [CommRing R] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set E} {n : ℕ}

/-- Let `x`, `y` be points of a convex `K` whose segment lies in a set `U`, and let `μU` be a
class over `U` restricting to `μ z` at every `z ∈ U ∩ K`. If a class `ν` over `K` restricts to
`μ x` at `x`, then it restricts to `μ y` at `y`. -/
theorem restrict_eq_of_segment (hK : Convex ℝ K) {μ : ∀ x : E, LH R E {x} n} {U : Set E}
    {μU : LH R E U n}
    (hμU : ∀ y (hy : y ∈ U), y ∈ K → restrict R (singleton_subset_iff.2 hy) n μU = μ y)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) (hU : convexHull ℝ {x, y} ⊆ U) (ν : LH R E K n)
    (h : restrict R (singleton_subset_iff.2 hx) n ν = μ x) :
    restrict R (singleton_subset_iff.2 hy) n ν = μ y := by
  have hSK : convexHull ℝ {x, y} ⊆ K :=
    convexHull_min (insert_subset_iff.2 ⟨hx, singleton_subset_iff.2 hy⟩) hK
  have hxS : x ∈ convexHull ℝ {x, y} := subset_convexHull ℝ _ (mem_insert x _)
  have hyS : y ∈ convexHull ℝ {x, y} :=
    subset_convexHull ℝ _ (mem_insert_of_mem x (mem_singleton y))
  have he : restrict R hSK n ν = restrict R hU n μU := by
    refine injective_restrict_of_convex R (convex_hullPair x y) (isCompact_hullPair x y) hxS n ?_
    rw [restrict_comp, restrict_comp, h, hμU x (hU hxS) hx]
  rw [← restrict_comp R (singleton_subset_iff.2 hyS) hSK, he, restrict_comp, hμU y (hU hyS) hy]

end Convex

end ConvexUnionLocalHomology
