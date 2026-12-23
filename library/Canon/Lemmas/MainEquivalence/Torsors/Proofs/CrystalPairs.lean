import Canon.Lemmas.MainEquivalence.Atlas.GluedAtlas
import Canon.Lemmas.MainEquivalence.Chart.RootCocycles
import Canon.Lemmas.MainEquivalence.Groups.Frame
import Canon.Lemmas.MainEquivalence.Torsors.FramePairs
import Canon.Lemmas.MainEquivalence.Torsors.Proofs.CoefficientPairs

/-!
# The split pairs of a half-twisted crystal

The covectors of a half-twisted crystal at bundles induced from the torus are those of some split
pairs. These pairs do not depend on the rational frame. If the top coefficients of a crystal for one
split pair are not all zero, then all split pairs with the same divisor belong to the crystal.

## Main definition

* `SatakeTheory.MainEquivalence.splitPairs`: the split pairs of a crystal.

## Main results

* `SatakeTheory.MainEquivalence.mem_splitPairs_of_isEquivalent`: other rational frames.
* `LanglandsStatement.TorusFrame.IsPair.mem_splitPairs`: other differentials.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet DerivedGeometry DerivedGeometry.ClassicalPrestack
  ClassicalLanglands LanglandsStatement HopfAlgebra CurveField Opposite Limits
open CategoryTheory.MonoidalCategory CartesianMonoidalCategory

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {Λ : Type u} [AddCommGroup Λ] {L : StackLine (bunStack X (hopfGroup k H))}
  {ι Y : Type u} [Fintype ι] [AddCommGroup Y] {D : CellDatum k H ι Λ Y} {b : D.P.Base}
  {N : StableHomotopy (isStableCategory_halfTwisted L)} {K : Type u} [Field K] [Algebra k K]
  {α : K →ₐ[k] End ((ofHalfTwisted L).obj N)}

variable (D b α) in
/-- **The split pairs of a half-twisted crystal**: those whose covectors belong to it. -/
def splitPairs : Set (RootPair X D b) :=
  {p | ∃ (T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k))))
    (ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))),
    IsSplitCovector p ξ ∧ IsCovectorOf α ξ}

/-- They do not depend on the rational frame. -/
theorem mem_splitPairs_of_isEquivalent {p q : RootPair X D b} (hp : p ∈ splitPairs D b α)
    (h : p.IsEquivalent q) : q ∈ splitPairs D b α :=
  have ⟨T, ξ, hξ, hN⟩ := hp
  ⟨T, ξ, hξ.of_isEquivalent h, hN⟩

variable [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [ConnectedSpace (PrimeSpectrum H)]
  (hG : IsReductive k H) {P : HopfAlgebra.Pinning k H Λ} (hD : D.torus = P.torus)
  (hb : P.HasBasedRootDatum D.P b)

include hD hb in
/-- **One top coefficient gives all split pairs with the same divisor.** -/
theorem _root_.LanglandsStatement.TorusFrame.IsPair.mem_splitPairs
    {F : SchemeTorsor P.toBorelTorus.torusGroup X} {w : TorusFrame F} (c : w.RootCocycles D)
    (A : w.GluedAtlas D c.index c.value L) {l : ι → Module.Dual k w.curve.A} {p q : RootPair X D b}
    (hp : w.IsPair l p) (hl : ∀ j, w.coboundaries (D.P.root j) ≤ LinearMap.ker (l j))
    (hl₁ : ∀ j, l j ≠ 0 ↔ j ∈ b.support) {j : ℤ}
    (h : ¬ IsZero ((DerivedCategory.homologyFunctor _ (j + c.number)).obj
      ((A.coefficient l).obj (((halfTwistedTStructure hG L).truncGELE j j).obj N))))
    (hq : q.divisor = p.divisor) : q ∈ splitPairs D b α := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨-, R, hR⟩ := _root_.MainEquivalence.exists_rootVectors hG hb
  obtain ⟨l', hl', hl₁', hl₂'⟩ := TorusFrame.exists_isPair (w := w) (p := q)
    fun y ↦ ⟨fun hy ↦ hq ▸ hp.divisor_eq_zero hy, fun hy ↦ hq ▸ hp.divisor_eq hy⟩
  exact c.exists_isSplitCovector α hG hD hb (R.positiveRoots_eq hR) A hl hl₁ h hl₁' hl₂' hl'

include hD hb in
/-- **The split pairs with a given divisor**: if the top coefficients for one pair with this divisor
are not all zero, then all of them belong to the crystal. -/
theorem mem_splitPairs_of_divisor_eq {p q : RootPair X D b}
    (h : ∀ {F : SchemeTorsor P.toBorelTorus.torusGroup X} {w : TorusFrame F}
      (c : w.RootCocycles D) (A : w.GluedAtlas D c.index c.value L)
      {l : ι → Module.Dual k w.curve.A}, w.IsPair l p →
      (∀ j, w.coboundaries (D.P.root j) ≤ LinearMap.ker (l j)) → (∀ j, l j ≠ 0 ↔ j ∈ b.support) →
      ∃ j : ℤ, ¬ IsZero ((DerivedCategory.homologyFunctor _ (j + c.number)).obj
        ((A.coefficient l).obj (((halfTwistedTStructure hG L).truncGELE j j).obj N))))
    (hq : q.divisor = p.divisor) : q ∈ splitPairs D b α := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨F, w, hw⟩ := TorusFrame.exists_divisor_eq P.toBorelTorus p.divisor
  obtain ⟨l, hp, hl, hl₁⟩ := TorusFrame.exists_isPair hw
  obtain ⟨c⟩ := w.nonempty_rootCocycles D
  obtain ⟨A⟩ := TorusFrame.nonempty_gluedAtlas hG hD c.root_mem c.value L
  obtain ⟨j, hj⟩ := h c A hp hl hl₁
  exact hp.mem_splitPairs hG hD hb c A hl hl₁ hj hq

end SatakeTheory.MainEquivalence
