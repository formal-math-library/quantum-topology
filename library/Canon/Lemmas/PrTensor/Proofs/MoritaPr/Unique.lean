import Canon.Lemmas.HigherCat.RowsAmbient
import Canon.Lemmas.PrTensor.Proofs.MoritaPr.LevelwiseEquivalent

/-!
# The Morita category of algebras in `Pr` is unique

The composite algebras in the rows of a symmetric monoidal higher category are determined by the
rows, and two completions of them are joined by a zigzag of levelwise weak homotopy equivalences. So
any two Morita categories of the same rows are equivalent. In particular any two models of the
4-category `BrTens` of braided tensor categories are equivalent, and so are any two models of the
3-category `Tens` of tensor categories.

## Main results

* `HigherCat.IsMoritaRows.eqvGen`: Morita categories of the same rows.
* `PrTensor.IsMoritaPr.isLevelwiseEquivalent`: Morita categories of algebras in `Pr`.
-/

universe v v' u

open CategoryTheory Opposite HigherCat

namespace HigherCat

variable {m n : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj InfinityCat.NFin.{u}}
  {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}

/-- **Two Morita categories of the same rows are equivalent**: they are joined by a zigzag of
levelwise weak homotopy equivalences. -/
theorem IsMoritaRows.eqvGen (h : IsMoritaRows π n B) (h' : IsMoritaRows π n B') :
    Relation.EqvGen (fun X Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m) =>
      ∃ f : X ⟶ Y, ∀ k K, IsWeakEquivalence ((f.app k).app K)) B B' := by
  obtain ⟨-, Y, i, ⟨ι, hι⟩, hi⟩ := h
  obtain ⟨-, Y', i', ⟨ι', hι'⟩, hi'⟩ := h'
  obtain ⟨e, -⟩ := exists_iso_of_range_eq ι ι' (fun k K => (hι k K.unop).1)
    (fun k K => (hι' k K.unop).1) fun k K => (hι k K.unop).2.trans (hι' k K.unop).2.symm
  refine ComparisonTheorems.TCPresentation.eqvGen_of_isCompletion
    (.rel _ _ ⟨Functor.whiskerRight e.hom (underlyingSegal (n + 1 + m)), fun k K => ?_⟩)
    (fun k K => (hi k).1.1.kanComplex_obj ⟨0, by omega⟩ K.unop)
    (fun k K => (hi' k).1.1.kanComplex_obj ⟨0, by omega⟩ K.unop) i i' hi hi'
  exact isWeakEquivalence_of_isIso _

end HigherCat

namespace PrTensor

/-- **The Morita category of algebras in `Pr` is unique.** Two functors on Segal's category `Γ`
that are the Morita category of algebras with `n` compatible multiplications in the 2-category of
locally presentable `k`-linear categories are levelwise equivalent. For `n = 2` these are the models
of the 4-category `BrTens` of braided tensor categories, and for `n = 1` those of the 3-category
`Tens` of tensor categories. -/
theorem IsMoritaPr.isLevelwiseEquivalent {k : Type u} [Field k] {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} (n + 1 + 1)}
    {A' : SegalGamma ⥤ NUpleSimplicialSpace.{v'} (n + 1 + 1)}
    (h : IsMoritaPr k n A) (h' : IsMoritaPr k n A') : IsLevelwiseEquivalent A A' :=
  let ⟨_, _, hB, hA⟩ := h
  let ⟨_, _, hB', hA'⟩ := h'
  hA.trans ((isLevelwiseEquivalent_of_eqvGen (hB.eqvGen hB')).trans hA'.symm)

/-- A functor on Segal's category `Γ`, with Kan complexes as its spaces, that is levelwise
equivalent to the Morita category of algebras in `Pr` is one as well. -/
theorem IsMoritaPr.of_isLevelwiseEquivalent {k : Type u} [Field k] {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} (n + 1 + 1)}
    {A' : SegalGamma ⥤ NUpleSimplicialSpace.{v'} (n + 1 + 1)}
    (h : IsMoritaPr k n A) (kA' : ∀ m K, SSet.KanComplex ((A'.obj m).obj K))
    (h' : IsLevelwiseEquivalent A' A) : IsMoritaPr k n A' :=
  let ⟨_, B, hB, hA⟩ := h
  ⟨kA', B, hB, h'.trans hA⟩

end PrTensor
