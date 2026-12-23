import Canon.Lemmas.MainEquivalence.Reducible.Proofs.AffineCounits
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ReducedSystems

/-!
# Functions on the local systems reduced at a point

Let `Z` be a prestack with an open part `U`, the complement of the zeros of a family of ideals, and
`BM ⟶ U` a map that is affine over `Z`.  The direct image of functions from the local systems with
values in `U` that are reduced to `BM` at a point `x` is the value at `x` of the direct image of
functions from `BM` to `Z`.

## Main results

* `MainEquivalence.exists_couniversal_reducedSystems`: the functions.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Simplicial DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement LanglandsSpectral.RankOne
open SatakeTheory.CoarseFunctor (evaluationAt)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (x : point k ⟶ schemeDeRham X) {Z BP BM : Prestack k}
  {J : ∀ z : Z.points _⦋0⦌, Ideal (pointRing (animatedAlgebras.piZero k) Z.proj z)}
  (hJ : ∀ ⦃z z' : Z.points _⦋0⦌⦄ (e : SSet.Edge z z'),
    (J z).map (pointMap (animatedAlgebras.piZero k) Z.proj e).hom = J z')
  {S : Set (Z.points _⦋0⦌)} (hS : ∀ y z, SSet.Edge y z → y ∈ S → z ∈ S)
  (hSJ : ∀ z, z ∈ S ↔ J z = ⊤) {t : BP ⟶ subprestack Z hS}
  (ht : InfinityCat.IsEquivalence (Hom.points t)) {i : BM ⟶ BP}
  (hb : IsAffineMorphism (Hom.points (i ≫ t ≫ subprestackMap Z hS)))

include hJ hSJ ht hb

variable {T : ColoursQCoh hm Z}
  {α : (pullbackColourMap hm (i ≫ t ≫ subprestackMap Z hS)).obj T ⟶ 𝟙_ _}
  (hα : ∀ N, Function.Bijective fun φ : N ⟶ T =>
    (pullbackColourMap hm (i ≫ t ≫ subprestackMap Z hS)).map φ ≫ α)
  (N : ColoursQCoh hm (localSystems X Z))

include hα

/-- **Functions on the reduced local systems** are values at `x` of a sheaf on the prestack of
values. -/
theorem exists_couniversal_reducedSystems :
    ∃ β : (pullbackColourMap hm (fibreProduct.fst _ _ ≫ localSystemsMap X
        (t ≫ subprestackMap Z hS) : reducedSystems x i ⟶ _)).obj
          ((pullbackColourMap hm (evaluationAt x Z)).obj T ⊗ N) ⟶
        (pullbackColourMap hm (fibreProduct.fst _ _ ≫ localSystemsMap X
          (t ≫ subprestackMap Z hS) : reducedSystems x i ⟶ _)).obj N,
      ∀ M, Function.Bijective fun φ : M ⟶ (pullbackColourMap hm (evaluationAt x Z)).obj T ⊗ N =>
        (pullbackColourMap hm (fibreProduct.fst _ _ ≫ localSystemsMap X
          (t ≫ subprestackMap Z hS) : reducedSystems x i ⟶ _)).map φ ≫ β := by
  obtain ⟨θ, hθ, h, -⟩ := exists_isPointwiseEquivalence_reducedSystems x hJ hS hSJ ht (i := i)
  obtain ⟨β, hβ⟩ := exists_couniversal_fibreProduct hb hα (evaluationAt x Z) N
  exact exists_couniversal_comp hθ h hβ

end MainEquivalence

end
