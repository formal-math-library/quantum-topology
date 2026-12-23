import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Choices
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscsAndFamilies
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FamilyBoxesMember
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.MemberTame

/-!
# Pieces of framed bordisms as tuples of tame members

The pieces of a family of framed bordisms over boxes have transports, so they form tuples,
functorially in the boxes and in maps of labels and strictly naturally in the family. A section over
discs and families thereby gives values on the pieces of framed bordisms.

## Main definitions

* `Canon.Bordism.FamilyBoxes.pieces`: the functor to tuples.
* `Canon.Bordism.PieceValues.ofSection`: the values on pieces of a section.
-/

open CategoryTheory Opposite Set

universe u

namespace Canon

/-- Tuples with the same members are equal. -/
theorem FamilyTuple.mk_eq_of_member {n : ℕ} {a : SimplexCategory} {I : SegalGamma}
    {t t' : Fin I.card → FramedMember n a} {h : ∀ i, (t i).HasTransports}
    {h' : ∀ i, (t' i).HasTransports}
    (e : t = t') : (⟨a, I, t, h⟩ : FamilyTuple n) = ⟨a, I, t', h'⟩ := by
  subst e; rfl

/-- Maps of equal tuples are equal when their parts are. -/
theorem FamilyTuple.hom_heq {n : ℕ} {T T' S S' : FamilyTuple n} (hT : T = S) (hT' : T' = S')
    {u : T ⟶ T'} {v : S ⟶ S'} (h : HEq u.simplexMap v.simplexMap)
    (h' : HEq u.map v.map) : HEq u v := by
  subst hT hT'
  exact heq_of_eq (FamilyTuple.Hom.ext (eq_of_heq h) (eq_of_heq h'))

namespace FamilyTuple

/-- The finite pointed set of a tuple, functorially. -/
def toGamma (n : ℕ) : FamilyTuple n ⥤ SegalGamma where
  obj T := T.index
  map φ := φ.map

/-- Tuples inside discs and families lie over their finite pointed sets. -/
theorem ofNerve_toNerve (n : ℕ) :
    (DiscsAndFamilies.ofFamilies n).ofNerve ≫ (DiscsAndFamilies.toGamma n).toNerve =
      nerveMap (toGamma n) :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
      ((Category.id_comp _).trans (Category.comp_id _)).symm

end FamilyTuple

namespace Bordism.FamilyBoxes

variable {n : ℕ} {m m' Y Y' : SegalGamma} {k k' : MultiSimplex n} {a a' : SimplexCategory}
  {b : StructuredFamily (framingStructure n) m.card (fun i ↦ (k i).len) a}

/-- The pieces over a family of boxes, the parts with one label under a map of labels united. -/
noncomputable def tuple (f : m ⟶ Y)
    (X : FamilyBoxes k b.family.intervals) : FamilyTuple n where
  simplex := X.base
  index := SegalGamma.smash.obj (Y, (SegalGamma.ofSimplices n).obj (op X.index))
  member β := framedMember b f X β
  transports β := hasTransports_framedMember b f X β

/-- The map of pieces induced by maps of labels and of boxes. -/
noncomputable def tupleMap {f : m ⟶ Y} {f' : m ⟶ Y'} {r : Y ⟶ Y'}
    (hr : f ≫ r = f') {X X' : FamilyBoxes k b.family.intervals} (u : X ⟶ X') :
    FamilyTuple.Hom (tuple f X) (tuple f' X') where
  simplexMap := u.base
  map := SegalGamma.smash.map ((r, (SegalGamma.ofSimplices n).map u.index.op) :
    (Y, (SegalGamma.ofSimplices n).obj (op X.index)) ⟶
      (Y', (SegalGamma.ofSimplices n).obj (op X'.index)))
  isOpenPart _ _ h := isOpenPart_framedMember b hr u h
  disjoint _ _ _ hne _ _ := disjoint_member b.family f X hne

/-- The pieces of a family of framed bordisms, functorially in the boxes and in the map of
labels. -/
noncomputable def pieces
    (b : StructuredFamily (framingStructure n) m.card (fun i ↦ (k i).len) a) :
    FamilyBoxes k b.family.intervals × Under m ⥤ FamilyTuple n where
  obj q := tuple (b := b) q.2.hom q.1
  map u := tupleMap (Under.w u.2) u.1
  map_id q := FamilyTuple.Hom.ext rfl ((boxesIndex m k b.family.intervals).map_id q :)
  map_comp u v := FamilyTuple.Hom.ext rfl ((boxesIndex m k b.family.intervals).map_comp u v :)

/-- The index of the pieces is the smash product of labels and tuples of edges. -/
theorem pieces_toGamma : pieces b ⋙ FamilyTuple.toGamma n = boxesIndex m k b.family.intervals :=
  rfl

/-- The pieces of a reindexed family are the pieces of the family at the transported boxes. -/
theorem pieces_reindex (φ : m ⟶ m') (g : k' ⟶ k) (δ : a' ⟶ a) :
    pieces (b.reindex φ.toFun (fun i ↦ (g i).toOrderHom) δ) = boxesMap φ g δ rfl ⋙ pieces b := by
  have h : ∀ {Y : SegalGamma} (f : m' ⟶ Y)
      (X : FamilyBoxes k' (b.reindex φ.toFun (fun i ↦ (g i).toOrderHom) δ).family.intervals),
      tuple f X = tuple (b := b) (φ ≫ f) ((transport g δ rfl).obj X) := fun f X ↦
    FamilyTuple.mk_eq_of_member (funext fun β ↦ framedMember_reindex b φ g δ f X β)
  exact Functor.hext (fun q ↦ h q.2.hom q.1) fun q q' u ↦
    FamilyTuple.hom_heq (h q.2.hom q.1) (h q'.2.hom q'.1) HEq.rfl HEq.rfl

end Bordism.FamilyBoxes

/-- Values on discs and families give values on the pieces of framed bordisms. -/
noncomputable def Bordism.PieceValues.ofSection {n : ℕ}
    {S : SymmetricMonoidalQuasicategory.{u}}
    (H : NerveSection (DiscsAndFamilies.toGamma n).toNerve S.diagram) :
    Bordism.PieceValues n S where
  value b := NerveSection.restrictAlong
    (G := FamilyTuple.toGamma n)
    (FamilyTuple.ofNerve_toNerve n ▸ H.pullback (DiscsAndFamilies.ofFamilies n).ofNerve)
    (Bordism.FamilyBoxes.pieces b) Bordism.FamilyBoxes.pieces_toGamma
  value_reindex {_ _ _ _ _ _} b φ g δ b' hb {d} σ := by
    subst hb
    refine (NerveSection.restrictAlong_app _ _ _ _).trans
      (HEq.trans ?_ (NerveSection.restrictAlong_app _ _ _ _).symm)
    exact NerveSection.app_heq _ (congrArg (fun F ↦ (nerveMap F).app d σ)
      (Bordism.FamilyBoxes.pieces_reindex φ g δ))

end Canon
