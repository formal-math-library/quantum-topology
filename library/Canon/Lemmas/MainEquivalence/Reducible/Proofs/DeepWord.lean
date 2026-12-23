import Canon.Lemmas.MainEquivalence.HighestParts.BoundedRepresentations
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LabelWord
import Canon.MainEquivalence.DeepTypes
import Canon.MainEquivalence.ParabolicLevel

/-!
# Words with room between two deep types

The labels of a word are graded representations of the dual group.  A word of total degree `d m`
takes the bundles of the deep type `N` to those of the type `N + d`, if its weights are small.

## Main definitions

* `SatakeTheory.MainEquivalence.levelValues`: graded representations without the grading.
* `SatakeTheory.MainEquivalence.IsDeepWord`: words with room.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack FDComod HopfAlgebra LanglandsStatement
  MainEquivalence

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k Hd : Type u} [Field k] [CommRing Hd] [HopfAlgebra k Hd]

/-- Representations with a level, without the level. -/
abbrev levelValues (φ : Hd →ₐc[k] AddMonoidAlgebra k ℤ) :
    (levelRepresentations φ).FullSubcategory ⥤ FDComod.{u, u} k Hd :=
  (levelRepresentations φ).ι ⋙ corestrict (graphHom (.id k Hd) 1).toCoalgHom

variable [IsAlgClosed k] [CharZero k] {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {H I Y Λ : Type u} [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [AddCommGroup Y] {C : CellDatum k H I Λ Y} {b : C.P.Base}
  {n : b.support → ℕ} {V : ∀ i : b.support, C.FundamentalRep b i (n i)} {q μ : Λ →+ ℤ}
  {j₀ : b.support} {φ : Hd →ₐc[k] AddMonoidAlgebra k ℤ}

/-- A word of total degree `d m` with room between the deep types `N` and `N + d`. -/
def IsDeepWord (Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ))
    (β : CellDatum.DeepTypes V q μ j₀) (m : ℤ) (N d : ℕ)
    (a : LabelWord x (levelRepresentations φ).FullSubcategory) : Prop :=
  let ω (i : b.support) := (AddMonoidAlgebra.mapDomainBialgHom k
    (-(Module.Dual.eval ℤ Λ ((V i).weight 0)).toAddMonoidHom)).comp Pd.torus
  (∃ (b : ℤ) (c : Fin a.length → ℤ), HasWeight (degreeCocharacter k Hd) b a.labels.1.obj ∧
    (∀ j, HasWeight (degreeCocharacter k Hd) (c j) (a.labels.2 j).obj) ∧ b + ∑ j, c j = d * m) ∧
  (∃ (p : b.support → ℤ) (q : Fin a.length → b.support → ℤ),
    (∀ i, HasWeightsLE (ω i) (p i) ((levelValues φ).obj a.labels.1).toComod) ∧
    (∀ j i, HasWeightsLE (ω i) (q j i) ((levelValues φ).obj (a.labels.2 j)).toComod) ∧
    ∀ i, β.type N i + (p i + ∑ j, q j i) ≤ β.type (N + d) i) ∧ compactCrystals X _ a.crystal

end SatakeTheory.MainEquivalence

end
