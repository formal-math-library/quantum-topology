import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FamilyBoxesPieces
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FramedMember

/-!
# Framed pieces over boxes

The pieces of a family of framed bordisms over boxes are framed families: maps of labels and of
boxes make them open parts of one another, and reindexing the family does not change them.
-/

open CategoryTheory Opposite Set

namespace Canon.Bordism.FamilyBoxes

variable {n m m' : ℕ} {k k' : MultiSimplex n} {a a' : SimplexCategory} {Y Y' : SegalGamma}
  (b : StructuredFamily (framingStructure n) m (fun i ↦ (k i).len) a)

/-- A piece of a family of framed bordisms, with the restricted framing. -/
noncomputable def framedMember (f : SegalGamma.mk m ⟶ Y) (X : FamilyBoxes k b.family.intervals)
    (β : Fin (Y.card * ∏ i, (X.index i).len)) : FramedMember n X.base where
  carrier := member b.family f X β
  exists_chart :=
    ⟨(exists_chart_member b.family).choose, (exists_chart_member b.family).choose_spec f X β⟩
  framing := memberFraming b.str f X β

/-- A piece is an open part of the piece to which maps of labels and boxes send it. -/
theorem isOpenPart_framedMember {f : SegalGamma.mk m ⟶ Y} {f' : SegalGamma.mk m ⟶ Y'}
    {r : Y ⟶ Y'} (hr : f ≫ r = f') {X X' : FamilyBoxes k b.family.intervals} (u : X ⟶ X')
    {β : Fin (Y.card * ∏ i, (X.index i).len)} {β' : Fin (Y'.card * ∏ i, (X'.index i).len)}
    (h : (SegalGamma.smash.map ((r, (SegalGamma.ofSimplices n).map u.index.op) :
      (Y, (SegalGamma.ofSimplices n).obj (op X.index)) ⟶
        (Y', (SegalGamma.ofSimplices n).obj (op X'.index)))).toFun β = some β') :
    (framedMember b f X β).IsOpenPart u.base (framedMember b f' X' β') := by
  obtain ⟨h₁, h₂⟩ := (SegalGamma.smashMap_eq_some_iff (p := (Y,
      (SegalGamma.ofSimplices n).obj (op X.index)))
    (q := (Y', (SegalGamma.ofSimplices n).obj (op X'.index)))
    (r, (SegalGamma.ofSimplices n).map u.index.op) β β').1 h
  exact ⟨isOpenPullback_member_of_hom b.family hr u h₁ h₂, (memberFraming_pull b.str u _).symm⟩

/-- Framed pieces of a reindexed family are framed pieces of the family. -/
theorem framedMember_reindex (φ : SegalGamma.mk m ⟶ SegalGamma.mk m') (g : k' ⟶ k)
    (δ : a' ⟶ a) (f : SegalGamma.mk m' ⟶ Y)
    (X : FamilyBoxes k' (b.reindex φ.toFun (fun i ↦ (g i).toOrderHom) δ).family.intervals)
    (β : Fin (Y.card * ∏ i, (X.index i).len)) :
    framedMember (b.reindex φ.toFun (fun i ↦ (g i).toOrderHom) δ) f X β =
      framedMember b (φ ≫ f) ((transport g δ rfl).obj X) β := by
  have key : ∀ {T T' : FramedMember n X.base}, T.carrier = T'.carrier →
      HEq T.framing T'.framing → T = T' := by
    rintro ⟨c, _, ψ⟩ ⟨c', _, ψ'⟩ (rfl : c = c') h
    obtain rfl := eq_of_heq h
    rfl
  exact key (member_reindex b.family φ g δ f X β) (memberFraming_reindex b.str φ g δ f X β)

end Canon.Bordism.FamilyBoxes
