import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.DualisingInputs
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.ClassTensor
import Canon.Lemmas.SatakeTheory.Unique.AdjointEquivalences

/-!
# The projection formula for tensor products with a class of sheaves

Let `f` be a morphism of perfect stacks.  The pushforward of the tensor product with the inverse
image of a sheaf `E` is the tensor product of the pushforward with `E`, naturally in the sheaf on
the source.

## Main definitions and results

* `SatakeTheory.MainEquivalence.tensorRightAdjointIso`: the general formula, along equivalences with
  monoidal categories.
* `SatakeTheory.MainEquivalence.nonempty_tensorClass_comp_pushforward_iso`: the formula for sheaves.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite SSet InfinityCat InfinityCat.Operators
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral SatakeTheory.CoarseFunctor
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.MainEquivalence

section General

variable {C C' D D' : Type*} [Category* C] [Category* C'] [Category* D] [Category* D']
  [MonoidalCategory C'] [MonoidalCategory D'] {F : C ⥤ D} {R : D ⥤ C} (adj : F ⊣ R) {F' : C' ⥤ D'}
  [F'.Monoidal] {R' : D' ⥤ C'} (adj' : F' ⊣ R') [∀ A B, IsIso (adj'.projectionMapRight A B)]
  {E : C ⥤ C'} {E' : D ⥤ D'} [E.IsEquivalence] [E'.IsEquivalence] (e : E ⋙ F' ≅ F ⋙ E')
  {T : C ⥤ C} {T' : D ⥤ D} {o : C'} {o' : D'} (t : o' ≅ F'.obj o)
  (i : E ⋙ tensorRight o ≅ T ⋙ E) (i' : E' ⋙ tensorRight o' ≅ T' ⋙ E')

/-- The projection formula, with one variable fixed. -/
def projectionFormulaIso : tensorRight o' ⋙ R' ≅ R' ⋙ tensorRight o :=
  Functor.isoWhiskerRight (NatIso.ofComponents (fun A => whiskerLeftIso A t)
      fun f => (whisker_exchange f t.hom).symm) R' ≪≫
    (NatIso.ofComponents (F := R' ⋙ tensorRight o) (G := tensorRight (F'.obj o) ⋙ R')
      (fun A => asIso (adj'.projectionMapRight A o)) fun f =>
        ProperPushforward.projectionMapRight_naturality_left adj' f o).symm

/-- The projection formula along equivalences with monoidal categories. -/
def tensorRightAdjointIso : T' ⋙ R ≅ R ⋙ T :=
  have j : R ⋙ E ≅ E' ⋙ R' := rightAdjointIso adj adj' e
  Functor.fullyFaithfulCancelRight E (Functor.isoWhiskerLeft T' j ≪≫
    Functor.isoWhiskerRight i'.symm R' ≪≫ Functor.isoWhiskerLeft E' (projectionFormulaIso adj' t) ≪≫
      Functor.isoWhiskerRight j.symm (tensorRight o) ≪≫ Functor.isoWhiskerLeft R i)

end General

variable {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k}

/-- **The projection formula** for tensor products with a class of sheaves. -/
theorem nonempty_tensorClass_comp_pushforward_iso (hY : IsPerfectArtinStack Y)
    (hZ : IsPerfectArtinStack Z) {f : Y ⟶ Z}
    {R : StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy (isStableCategory_qcoh Z)}
    (adj : hoPull f ⊣ R) (c : SheafClasses Z) :
    Nonempty ((Tori.tensorClass (pullbackClass f c) :
      StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy (isStableCategory_qcoh Y)) ⋙ R ≅
        R ⋙ Tori.tensorClass c) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨G₀, a, hpf, hl⟩ := exists_pushforward_perfect hm f hY hZ
  have : (colourPullback f).IsLeftAdjoint := hl
  let adjC := CategoryTheory.Adjunction.ofIsLeftAdjoint (colourPullback f)
  have : ∀ A B, IsIso (adjC.projectionMapRight A B) := isIso_projectionMapRight _ a hpf adjC
  obtain ⟨x, rfl⟩ := exists_sheafClass_eq c
  rw [pullbackClass_sheafClass]
  obtain ⟨i⟩ := Tori.nonempty_toSheafColours_comp_tensorRight_iso ((toColours hm Z).obj (hoObj x))
  obtain ⟨j⟩ := Tori.nonempty_toSheafColours_comp_tensorRight_iso
    ((toColours hm Y).obj (hoObj ((underlyingPullback f).app _ x)))
  exact ⟨tensorRightAdjointIso adj adjC (toColoursPull hm f).symm
    ((toColoursPull hm f).app (hoObj x)) i j⟩

end SatakeTheory.MainEquivalence

end
