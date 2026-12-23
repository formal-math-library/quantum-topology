/-
The case split in the uniqueness of Seifert fibrations up to isotopy.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.ExistsNormalised
import Canon.Lemmas.NormalSurfaces.SeifertClass.BaseTypes
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Relation

/-!
# The cases of uniqueness up to isotopy

A symbol is excluded when its manifolds are on the list of exceptions of the uniqueness theorem,
small when its base is the sphere with three cone points and the Euler number is not zero, and
large otherwise. If no fibration of `M` has an excluded symbol, uniqueness follows from the large
case, in which one of the two fibrations is large, and from the small case, in which all
fibrations of `M` are small and `M` is not exceptional.

## Main definitions

* `Manifold3.SeifertSymbol.eulerSum`
* `Manifold3.SeifertSymbol.IsIsotopyExcluded`
* `Manifold3.SeifertSymbol.IsSmallBase`

## Main results

* `Manifold3.SeifertFibration.isotopicTo_of_cases`
-/

open scoped Manifold

namespace Manifold3

/-- The sum `b + ∑ βᵢ / αᵢ`, the Euler number up to sign. -/
def SeifertSymbol.eulerSum (I : SeifertSymbol) : ℚ :=
  I.b + (I.pairs.map fun x => (x.2 : ℚ) / x.1).sum

/-- The symbols of the manifolds on the list of exceptions: the sphere with at most two cone
points or with `(2, 2, n)`, the projective plane with at most one cone point, and with Euler
number zero the sphere with `(2, 2, 2, 2)`, the projective plane with `(2, 2)`, the Klein bottle
and the torus, both without cone points. -/
def SeifertSymbol.IsIsotopyExcluded (I : SeifertSymbol) : Prop :=
  (I.orientableBase = true ∧ I.genus = 0 ∧ Multiset.card I.pairs ≤ 2) ∨
  (I.orientableBase = true ∧ I.genus = 0 ∧ Multiset.card I.pairs = 3 ∧
    2 ≤ Multiset.count 2 (I.pairs.map Prod.fst)) ∨
  (I.orientableBase = false ∧ I.genus = 1 ∧ Multiset.card I.pairs ≤ 1) ∨
  (I.eulerSum = 0 ∧
    ((I.orientableBase = true ∧ I.genus = 0 ∧ Multiset.card I.pairs = 4 ∧
        ∀ x ∈ I.pairs, x.1 = 2) ∨
      (I.orientableBase = false ∧ I.genus = 1 ∧ Multiset.card I.pairs = 2 ∧
        ∀ x ∈ I.pairs, x.1 = 2) ∨
      (I.orientableBase = false ∧ I.genus = 2 ∧ Multiset.card I.pairs = 0) ∨
      (I.orientableBase = true ∧ I.genus = 1 ∧ Multiset.card I.pairs = 0)))

/-- The base is the sphere with three cone points and the Euler number is not zero. -/
def SeifertSymbol.IsSmallBase (I : SeifertSymbol) : Prop :=
  I.orientableBase = true ∧ I.genus = 0 ∧ Multiset.card I.pairs = 3 ∧ I.eulerSum ≠ 0

/-- A small symbol that is not excluded is not exceptional. -/
theorem SeifertSymbol.IsSmallBase.not_isExceptional {I : SeifertSymbol} (h : I.IsSmallBase)
    (he : ¬I.IsIsotopyExcluded) : ¬I.IsExceptional := by
  obtain ⟨ho, hg, hc, -⟩ := h
  rintro (⟨-, -, h'⟩ | h' | ⟨h', -, -⟩ | ⟨-, -, h', -⟩ | ⟨h', -, -⟩ | ⟨h', -, -⟩)
  · omega
  · exact he (Or.inr (Or.inl h'))
  · exact absurd (ho.symm.trans h') (by decide)
  · omega
  · exact absurd (ho.symm.trans h') (by decide)
  · exact absurd (ho.symm.trans h') (by decide)

namespace SeifertFibration

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Uniqueness up to isotopy from its cases. In the small case every fibration is small, so the
manifold is not exceptional. -/
theorem isotopicTo_of_cases (o : Manifold.Orientation (𝓡 3) M)
    (hexcl : ∀ (S : SeifertFibration M) (I : SeifertSymbol),
      I.IsNormalised → S.HasInvariants o I → ¬I.IsIsotopyExcluded)
    (hlarge : ∀ (S S' : SeifertFibration M) (I I' : SeifertSymbol),
      I.IsNormalised → S.HasInvariants o I → ¬I.IsIsotopyExcluded → ¬I.IsSmallBase →
      I'.IsNormalised → S'.HasInvariants o I' → ¬I'.IsIsotopyExcluded → S.IsotopicTo S')
    (hsmall : ¬HasExceptionalSymbol o → ∀ (S S' : SeifertFibration M) (I : SeifertSymbol),
      I.IsNormalised → S.HasInvariants o I → I.IsSmallBase → ¬I.IsIsotopyExcluded →
        S.IsotopicTo S')
    (S S' : SeifertFibration M) : S.IsotopicTo S' := by
  obtain ⟨I, ⟨hI, hS⟩, -⟩ := S.existsUnique_normalised o
  obtain ⟨I', ⟨hI', hS'⟩, -⟩ := S'.existsUnique_normalised o
  by_cases hL : ∃ (T : SeifertFibration M) (J : SeifertSymbol),
      J.IsNormalised ∧ T.HasInvariants o J ∧ ¬J.IsSmallBase
  · obtain ⟨T, J, hJ, hT, hns⟩ := hL
    exact (hlarge T S J I hJ hT (hexcl T J hJ hT) hns hI hS (hexcl S I hI hS)).symm.trans
      (hlarge T S' J I' hJ hT (hexcl T J hJ hT) hns hI' hS' (hexcl S' I' hI' hS'))
  · push Not at hL
    refine hsmall ?_ S S' I hI hS (hL S I hI hS) (hexcl S I hI hS)
    rintro ⟨T, J, hJ, hT, hX⟩
    exact (hL T J hJ hT).not_isExceptional (hexcl T J hJ hT) hX

end SeifertFibration

end Manifold3
