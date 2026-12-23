import Canon.LanglandsStatement.SatakeFunctor.FactorisationOperad

/-!
# Colours labelled by one fixed set

Fix a set.  We consider objects of the factorisation operad in which every colour consists of a
single cluster and has its labels mapped to the fixed set.  Together with the maps of the operad
compatible with these labellings, they form a category over the operad, and this category depends
covariantly on the set.

## Main definitions

* `SatakeTheory.CoarseFunctor.CommonLabels`: the category just described; its projection to the
  operad is `CommonLabels.forget`.
* `SatakeTheory.CoarseFunctor.CommonLabels.relabel`: the functor induced by a map between sets.
-/

universe w

open CategoryTheory
open LanglandsStatement

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- An object of the factorisation operad, each of whose colours is a single cluster
with its labels marked by elements of `ι`. -/
structure CommonLabels
    (ι : Type) : Type w where
  /-- The underlying object of the operad. -/
  colours : FactorisationOperad.{w}
  cluster : ∀ (c : Fin colours.index.card) (x y : (colours.colour c).Label),
    (colours.colour c).cluster x y
  /-- The element of `ι` that marks
  each label of a colour. -/
  mark : ∀ c : Fin colours.index.card, (colours.colour c).Label → ι

namespace CommonLabels

variable {S T : Type}

instance : Category.{0} (CommonLabels.{w} S) where
  Hom P Q :=
    {f : P.colours ⟶ Q.colours //
      ∀ i j (hij : FactorisationOperad.Hom.index f i = some j) x,
        Q.mark j (FactorisationOperad.Hom.label f i j hij x) = P.mark i x}
  id P := ⟨𝟙 P.colours, fun i j hij x => by
    obtain rfl : i = j := Option.some.inj (show some i = some j from hij)
    rfl⟩
  comp {P Q R} f g := ⟨f.1 ≫ g.1, fun i k hik x => by
    obtain ⟨j, hij, hjk⟩ := FactorisationOperad.exists_of_comp_eq_some hik
    have hx := FactorisationOperad.compLabel_eq f.1 g.1 hij hjk x
    refine (congrArg (R.mark k) hx).trans ?_
    exact (g.2 j k hjk _).trans (f.2 i j hij x)⟩
  id_comp f := Subtype.ext <| Category.id_comp f.1
  comp_id f := Subtype.ext <| Category.comp_id f.1
  assoc f g h := Subtype.ext <| Category.assoc f.1 g.1 h.1

/-- The projection to the factorisation operad, which drops the marking by `S`. -/
@[simps]
def forget (S : Type) :
    CommonLabels.{w} S ⥤ FactorisationOperad.{w} where
  obj P := P.colours
  map f := f.1

/-- Composing the markings with a map `f` of sets, as a functor. -/
@[simps obj]
def relabel (f : S → T) :
    CommonLabels.{w} S ⥤ CommonLabels.{w} T where
  obj P :=
    { colours := P.colours
      cluster := P.cluster
      mark := fun i x => f (P.mark i x) }
  map g := ⟨g.1, fun i j hij x => congrArg f (g.2 i j hij x)⟩

end CommonLabels

end SatakeTheory.CoarseFunctor

end
