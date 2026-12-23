import Canon.LanglandsStatement.HeckeActionOperad.Slots
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.CommonLabels

/-!
# Operators of Hecke actions with labels in a common set

Let the labels of each colour of an operator of Hecke actions have one cluster, and let all labels,
also those of the module, map to a given set.  The operations that keep these labels are the
morphisms of a category over the operators.

## Main definitions

* `SatakeTheory.MainEquivalence.CommonSlots`: the category, with `CommonSlots.forget`.
* `SatakeTheory.MainEquivalence.CommonSlots.relabel`: the functor of a map of labels.
* `SatakeTheory.MainEquivalence.CommonSlots.colours`: the colours without the module.
-/

universe w

open CategoryTheory LanglandsStatement LanglandsStatement.HeckeActionOperad
open SatakeTheory.CoarseFunctor (CommonLabels)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- An operator of Hecke actions whose colours have one cluster, with labels in `ι`. -/
structure CommonSlots (ι : Type) : Type w where
  /-- The operator. -/
  operator : HeckeActionOperad.{w}
  cluster (s : Slot operator) (i j : Fin s.labels) : s.SameCluster i j
  /-- Its labels in `ι`. -/
  mark (s : Slot operator) : Fin s.labels → ι

namespace CommonSlots

variable {ι : Type}

instance : Category.{0} (CommonSlots.{w} ι) where
  Hom x y := {f : x.operator ⟶ y.operator // ∀ s t (h : slotMap f s = some t) i,
    y.mark t (slotLabel f s t h i) = x.mark s i}
  id x := ⟨𝟙 x.operator, fun s t h i => by
    obtain rfl := Option.some_injective _ ((slotMap_id s).symm.trans h)
    exact congrArg _ (slotLabel_id s h i)⟩
  comp {x y z} f g := ⟨f.1 ≫ g.1, fun s r h i => by
    obtain ⟨t, ht, hr⟩ := Option.bind_eq_some_iff.1 ((slotMap_comp f.1 g.1 s).symm.trans h)
    exact (congrArg (z.mark r) (slotLabel_comp f.1 g.1 ht hr h i)).trans
      ((g.2 t r hr _).trans (f.2 s t ht i))⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

variable (ι) in
/-- The labels are forgotten. -/
@[simps]
def forget : CommonSlots.{w} ι ⥤ HeckeActionOperad.{w} where
  obj x := x.operator
  map f := f.1

/-- The functor of a map of labels. -/
@[simps obj]
def relabel {κ : Type} (φ : ι → κ) : CommonSlots.{w} ι ⥤ CommonSlots.{w} κ where
  obj x := ⟨x.operator, x.cluster, fun s i => φ (x.mark s i)⟩
  map f := ⟨f.1, fun s t h i => congrArg φ (f.2 s t h i)⟩

/-- The colours without the module. -/
@[simps obj]
def colours : CommonSlots.{w} ι ⥤ CommonLabels.{w} ι where
  obj x := ⟨x.operator.points, fun a => x.cluster (.colour a), fun a => x.mark (.colour a)⟩
  map {x y} f := ⟨HeckeActionOperad.Hom.points f.1, fun a b h i => f.2 (.colour a) (.colour b) (by
    have ha : ¬ (HeckeActionOperad.Hom.act f.1 a).isSome := fun ha =>
      nomatch (HeckeActionOperad.Hom.index_of_act f.1 a ha).symm.trans h
    exact (if_neg ha).trans (congrArg (Option.map _) h)) i⟩

end CommonSlots

end SatakeTheory.MainEquivalence

end
