/-
The equivariant intersection form of a compact four-manifold over a group.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Vanishing
import Canon.Lemmas.TopManifold.EquivariantHomology.CompactDuality
import Canon.Lemmas.TopManifold.EquivariantHomology.Integral

/-!
# The equivariant intersection form on `H₂(V; ℤ[Γ])`

Let `V` be a compact oriented 4-manifold with a cocycle in a group `Γ`.  Poincaré duality turns the
classes of `H₂(V; ℤ[Γ])` into relative twisted cocycles, and the value of the dual of one class on
another class is the equivariant intersection form `λ`.  For a PTFA group `Γ` the signature of `V`
is that of the matrix of `λ` on classes that generate the homology over the fractions of `ℤ[Γ]`.

## Main definitions

* `TopManifold.EquivariantHomology.IsIntersectionNumber a z x y r`: `λ(x, y) = r`.

## Main results

* `TopManifold.EquivariantHomology.existsUnique_isIntersectionNumber`: the form is defined.
* `TopManifold.EquivariantHomology.isEquivariantL2Signature_iff_isL2Signature`: its signature.
-/

open CategoryTheory Simplicial AlgebraicTopology GroupRing
open TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open TopologicalFour TopologicalFour.InfiniteRank TopologicalFour.LTwo FarTopology.Rho

noncomputable section

namespace TopManifold.EquivariantHomology

variable {V : Type} [TopologicalSpace V] {Γ : Type} [Group Γ] {a : singularCochain V Γ 1}
  {z : singularChain V 4} {x y : CoverChain ℤ V Γ 2} {r : MonoidAlgebra ℂ Γ} {s : ℝ}

/-- The element `r` of the group algebra is the **equivariant intersection number** `λ(x, y)` of two
`2`-cycles of the covering of `V` that `a` defines: it is the value on `x` of a relative cocycle `φ`
which is Poincaré dual to `y`, that is whose cap product with the relative fundamental cycle `z` is
homologous to `y`.  This form is linear in `x` and conjugate linear in `y`. -/
def IsIntersectionNumber (a : singularCochain V Γ 1) (z : singularChain V 4)
    (x y : CoverChain ℤ V Γ 2) (r : MonoidAlgebra ℂ Γ) : Prop :=
  ∃ φ ∈ equivariantCocycles a (boundary 4 V),
    (∃ w, capProduct a z φ - complexChain y = coverBoundary ℂ a 2 w) ∧
      r = Finsupp.linearCombination (MonoidAlgebra ℂ Γ) φ (complexChain x)

/-- A twisted cocycle is zero on boundaries. -/
theorem linearCombination_coverBoundary_eq_zero {n : ℕ}
    {φ : singularCochain V (MonoidAlgebra ℂ Γ) n} (hφ : equivariantCoboundary a φ = 0)
    (w : CoverChain ℂ V Γ (n + 1)) :
    Finsupp.linearCombination (MonoidAlgebra ℂ Γ) φ (coverBoundary ℂ a n w) = 0 := by
  rw [linearCombination_coverBoundary, hφ]
  simp

/-- The cap product of a relative cocycle with a relative cycle is a cycle. -/
theorem coverBoundary_capProduct (ha : IsGroupCocycle a) {S : Set V}
    (hz : singularChainBoundary V 4 z ∈ singularChainsIn V S 3)
    {φ : singularCochain V (MonoidAlgebra ℂ Γ) 2} (hφ : φ ∈ equivariantCocycles a S) :
    coverBoundary ℂ a 1 (capProduct a z φ) = 0 := by
  classical
  refine Finsupp.ext fun σ => ?_
  have h := linearCombination_coverBoundary a (Pi.single σ 1) (capProduct a z φ)
  rw [linearCombination_capProduct, equivariantPairing_eq_cupValue,
    cupValue_coboundary_eq_zero ha hz hφ] at h
  rw [Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.sum_eq_single σ (fun τ _ hτ => by simp [Pi.single_eq_of_ne hτ]) (fun hσ => by
      simp [Finsupp.notMem_support_iff.1 hσ])] at h
  simpa using h

/-- A cocycle has on a chain homologous to a cap product its intersection number with the other
cocycle. -/
theorem linearCombination_eq_of_sub_eq {φ ψ : singularCochain V (MonoidAlgebra ℂ Γ) 2}
    (hψ : equivariantCoboundary a ψ = 0) {c : CoverChain ℂ V Γ 2} {w : CoverChain ℂ V Γ 3}
    (h : capProduct a z φ - c = coverBoundary ℂ a 2 w) :
    Finsupp.linearCombination (MonoidAlgebra ℂ Γ) ψ c = equivariantPairing a z φ ψ := by
  have h1 := congrArg (Finsupp.linearCombination (MonoidAlgebra ℂ Γ) ψ) h
  rw [map_sub, linearCombination_capProduct, linearCombination_coverBoundary_eq_zero hψ,
    sub_eq_zero] at h1
  exact h1.symm

variable [CompactSpace V] (hV : IsTopologicalManifold 4 V) (ha : IsGroupCocycle a)
  (hz : IsRelativeFundamentalCycle z)
include hV ha hz

/-- Every integral cycle has a Poincaré dual relative cocycle. -/
theorem exists_capProduct_sub_complexChain (hy : coverBoundary ℤ a 1 y = 0) :
    ∃ φ ∈ equivariantCocycles a (boundary 4 V), ∃ w,
      capProduct a z φ - complexChain y = coverBoundary ℂ a 2 w :=
  exists_capProduct_sub_eq hV ha hz (by rw [coverBoundary_complexChain, hy, map_zero])

/-- **The intersection form is defined** on all pairs of classes: two cycles have exactly one
intersection number. -/
theorem existsUnique_isIntersectionNumber (hx : coverBoundary ℤ a 1 x = 0)
    (hy : coverBoundary ℤ a 1 y = 0) : ∃! r, IsIntersectionNumber a z x y r := by
  obtain ⟨φ, hφ, w, hw⟩ := exists_capProduct_sub_complexChain hV ha hz hy
  obtain ⟨χ, hχ, v, hv⟩ := exists_capProduct_sub_complexChain hV ha hz hx
  refine ⟨_, ⟨φ, hφ, ⟨w, hw⟩, rfl⟩, ?_⟩
  rintro _ ⟨φ', hφ', ⟨w', hw'⟩, rfl⟩
  rw [linearCombination_eq_of_sub_eq hφ'.2 hv, linearCombination_eq_of_sub_eq hφ.2 hv,
    equivariantPairing_symm ha hz.1 hχ hφ', equivariantPairing_symm ha hz.1 hχ hφ,
    ← linearCombination_eq_of_sub_eq hχ.2 hw', ← linearCombination_eq_of_sub_eq hχ.2 hw]

/-- The matrix of the intersection form on classes that generate the homology is hermitian, and its
`L²`-signature is that of the manifold. -/
theorem isEquivariantL2Signature_iff_isL2Signature (hΓ : Group.IsPolyTorsionFreeAbelian Γ) {k : ℕ}
    {x : Fin k → CoverChain ℤ V Γ 2} (hx : IsGenerating ℤ a x)
    {h : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ)}
    (hh : ∀ i j, IsIntersectionNumber a z (x i) (x j) (h i j)) :
    (∀ i j, h i j = adjointElement (h j i)) ∧
      (IsEquivariantL2Signature a z s ↔ IsL2Signature h s) := by
  have := uniqueProds_of_isPolyTorsionFreeAbelian hΓ
  have hF := hasFolnerSets_of_isPolyTorsionFreeAbelian hΓ
  have := hV.t2Space
  have := hV.1
  let _ := TopologicalSpace.metrizableSpaceMetric V
  have hB := cocyclePairing_symm ha hz.1
  choose φ hφ w hw using fun j => exists_capProduct_sub_complexChain hV ha hz (hx.1 j)
  have hij : h = Matrix.of fun i j => equivariantPairing a z (φ i) (φ j) :=
    Matrix.ext fun i j => ((existsUnique_isIntersectionNumber hV ha hz (hx.1 i) (hx.1 j)).unique
      (hh i j) ⟨φ j, hφ j, ⟨w j, hw j⟩, rfl⟩).trans (linearCombination_eq_of_sub_eq (hφ j).2 (hw i))
  have hspan : IsSpanning (cocyclePairing a z (boundary 4 V)) fun i => ⟨φ i, hφ i⟩ := fun ψ => by
    obtain ⟨r, hr, d, v, hv⟩ := (hx.complex hF).2 (capProduct a z ψ.1)
      (coverBoundary_capProduct ha hz.1 ψ.2)
    refine ⟨r, hr, d, fun χ => ?_⟩
    have h1 := congrArg (Finsupp.linearCombination (MonoidAlgebra ℂ Γ) χ.1) hv
    rw [map_sub, map_smul, linearCombination_capProduct,
      linearCombination_coverBoundary_eq_zero χ.2.2, sub_eq_zero, map_sum] at h1
    refine h1.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_smul, linearCombination_eq_of_sub_eq χ.2.2 (hw i)]
    rfl
  have hherm : ∀ i j, h i j = adjointElement (h j i) := fun i j => by
    rw [hij]
    exact hB ⟨φ i, hφ i⟩ ⟨φ j, hφ j⟩
  refine ⟨hherm, ?_⟩
  rw [isEquivariantL2Signature_iff hV hΓ ha hz.1 hB, hij]
  refine ⟨fun hs => ?_, fun hs => ⟨k, _, hspan, hs⟩⟩
  obtain ⟨t, ht⟩ := exists_isL2Signature (hij ▸ hherm)
  have h2 := hs.unique hF hB ⟨k, _, hspan, ht⟩
  exact h2 ▸ ht

end TopManifold.EquivariantHomology

end
