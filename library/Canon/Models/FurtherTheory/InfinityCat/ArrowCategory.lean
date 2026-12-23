import Canon.Lemmas.FoundationalLemmas.CoCartesianExamples.ArrowTarget
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Models.FurtherTheory.InfinityCat.GrothendieckConstruction
import Canon.Models.FurtherTheory.InfinityCat.OrderedPairs

/-!
# The category of arrows as a category of elements

An object `i` of a category `I` has the category over it, and a morphism `i ⟶ j` takes the arrows
to `i` to arrows to `j` by composition.  The coCartesian fibration of this functor is the category
of arrows with its target functor.  For an ordered set the arrows are the pairs `i ≤ j`, and the
category over `j` is the initial segment of `j`.

## Main definitions

* `FurtherTheory.ArrowCategory.overDiagram I`: the category over each object.

## Main results

* `FurtherTheory.ArrowCategory.exists_isClassifyingEquivalence`
* `FurtherTheory.ArrowCategory.exists_isEquivalenceOver_pairs`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat
open FoundationalLemmas.CoCartesianExamples

namespace FurtherTheory.ArrowCategory

section Functors

variable {J I : Type} [SmallCategory J] [SmallCategory I]

/-- A natural transformation as a functor to the category of arrows. -/
def ofTrans {L R : J ⥤ I} (α : L ⟶ R) : J ⥤ Arrow I where
  obj k := Arrow.mk (α.app k)
  map f := Arrow.homMk (L.map f) (R.map f) (α.naturality f)

/-- A natural transformation to a constant functor as a functor to the category over an object. -/
def ofCocone {L : J ⥤ I} {i : I} (α : L ⟶ (Functor.const J).obj i) : J ⥤ Over i where
  obj k := Over.mk (α.app k)
  map f := Over.homMk (L.map f) ((α.naturality f).trans (Category.comp_id _))

/-- The composites of the arrows to an object with the arrows from it. -/
def composites (i : I) : Over i × Under i ⥤ Arrow I where
  obj x := Arrow.mk (x.1.hom ≫ x.2.hom)
  map f := Arrow.homMk f.1.left f.2.right (by simp)

end Functors

/-- The category over each object, as a functor to infinity-categories. -/
noncomputable abbrev overDiagram (I : Type) [SmallCategory I] : I ⥤ CatObj.{0} :=
  GrothendieckConstruction.nerves (Over.mapFunctor I)

variable {I : Type} [SmallCategory I]

/-- The target functor is a coCartesian fibration. -/
theorem isCoCartesianFibration_rightFunc :
    IsCoCartesianFibration (nerveMap (Arrow.rightFunc : Arrow I ⥤ I)) := by
  refine ⟨innerFibration_nerveMap _, fun x f hxf => ?_⟩
  obtain ⟨c, b, w, rfl⟩ := ComposableArrows.mk₁_surjective f
  obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain rfl : c = a.right := congrArg (fun s : ComposableArrows I 0 => s.obj 0) hxf
  refine ⟨ComposableArrows.mk₁ (pushforward a w), ComposableArrows.ext₀ rfl, ?_,
    (isCoCartesianEdge_rightFunc_iff _).2 (inferInstanceAs (IsIso (𝟙 a.left)))⟩
  rw [nerveMap_app_mk₁]
  rfl

/-- The coCartesian edges are the squares with invertible source side. -/
theorem isCoCartesianEdge_iff (e : ComposableArrows (Arrow I) 1) :
    IsCoCartesianEdge (nerveMap (Arrow.rightFunc : Arrow I ⥤ I)) e ↔
      IsIso (e.map (homOfLE (Fin.zero_le (1 : Fin 2)))).left := by
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact isCoCartesianEdge_rightFunc_iff f

/-- The arrows to an object act on the arrows from it by composition. -/
noncomputable def compositesMap (i : I) :
    ((overDiagram I).obj i).carrier ⊗ nerve (Under i) ⟶ nerve (Arrow I) where
  app _ := ↾fun x => Functor.prod' (show ComposableArrows (Over i) _ from x.1)
    (show ComposableArrows (Under i) _ from x.2) ⋙ composites i
  naturality _ _ _ := rfl

theorem compositesMap_proj (i : I) :
    compositesMap i ≫ nerveMap Arrow.rightFunc = snd _ _ ≫ nerveMap (Under.forget i) :=
  rfl

theorem compositesMap_natural {i j : I} (f : i ⟶ j) :
    (show ((overDiagram I).obj i).carrier ⟶ ((overDiagram I).obj j).carrier from
        (overDiagram I).map f) ▷ nerve (Under j) ≫ compositesMap j =
      ((overDiagram I).obj i).carrier ◁ nerveMap (Under.map f) ≫ compositesMap i := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  obtain ⟨(x : ComposableArrows (Over i) d.unop.len),
    (y : ComposableArrows (Under j) d.unop.len)⟩ := x
  let α : x ⋙ Over.forget i ⟶ y ⋙ Under.forget j :=
    Functor.whiskerLeft (Functor.prod' (x ⋙ Over.map f) y ⋙ composites j) Arrow.leftToRight
  let β : x ⋙ Over.forget i ⟶ y ⋙ Under.forget j :=
    Functor.whiskerLeft (Functor.prod' x (y ⋙ Under.map f) ⋙ composites i) Arrow.leftToRight
  exact congrArg ofTrans (show α = β from NatTrans.ext (funext fun k => Category.assoc _ _ _))

/-- The category over an object, in the category of arrows. -/
noncomputable def overMap (i : I) : ((overDiagram I).obj i).carrier ⟶ nerve (Arrow I) :=
  lift (𝟙 _) (SSet.const (nerveEquiv.symm (Under.mk (𝟙 i)))) ≫ compositesMap i

theorem overMap_app (i : I) (d : SimplexCategoryᵒᵖ) {L : Fin (d.unop.len + 1) ⥤ I}
    (α : L ⟶ (Functor.const _).obj i) : (overMap i).app d (ofCocone α) = ofTrans α := by
  refine Eq.trans (b := ofTrans (α ≫ 𝟙 _)) ?_ (by rw [Category.comp_id])
  rfl

/-- The simplices over an object `i` are the simplices of the category over `i`. -/
theorem existsUnique_overMap (i : I) (d : SimplexCategoryᵒᵖ) (c : (nerve (Arrow I)).obj d)
    (hc : c ∈ (fibre (nerveMap Arrow.rightFunc) (nerveEquiv.symm i)).obj d) :
    ∃! x, (overMap i).app d x = c := by
  obtain ⟨g, hg⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hc
  have key {L R : Fin (d.unop.len + 1) ⥤ I} (α : L ⟶ R) (h : R = (Functor.const _).obj i) :
      ∃! x, (overMap i).app d x = ofTrans α := by
    subst h
    refine ⟨ofCocone α, overMap_app i d α, fun (y : Fin (d.unop.len + 1) ⥤ Over i) hy => ?_⟩
    have key' {L' : Fin (d.unop.len + 1) ⥤ I} (β : L' ⟶ (Functor.const _).obj i)
        (h : ofTrans β = ofTrans α) : ofCocone β = ofCocone α := by
      obtain rfl : L' = L := congrArg (· ⋙ Arrow.leftFunc) h
      exact congrArg ofCocone (NatTrans.ext (funext fun k =>
        (Arrow.mk_inj _ _).1 (congrArg (fun c => c.obj k) h)))
    let β : y ⋙ Over.forget i ⟶ (Functor.const _).obj i :=
      ⟨fun k => (y.obj k).hom, fun _ _ g => (Over.w (y.map g)).trans (Category.comp_id _).symm⟩
    exact key' β ((overMap_app i d β).symm.trans hy)
  exact key (Functor.whiskerLeft (show Fin (d.unop.len + 1) ⥤ Arrow I from c) Arrow.leftToRight)
    hg.symm

/-- The category over an object is the fibre of the target functor. -/
theorem exists_fibre_equivalence (i : I) :
    ∃ J : ((overDiagram I).obj i).carrier ⟶
        (fibre (nerveMap Arrow.rightFunc) (nerveEquiv.symm i : (nerve I) _⦋0⦌) : SSet.{0}),
      IsEquivalence J ∧
        J ≫ (fibre (nerveMap Arrow.rightFunc) (nerveEquiv.symm i : (nerve I) _⦋0⦌)).ι =
          overMap i := by
  let J := Subcomplex.lift (overMap i)
    (range_le_fibre (nerveMap (Arrow.rightFunc : Arrow I ⥤ I)) (nerveEquiv.symm i) _ rfl)
  have : IsIso J := by
    refine (NatTrans.isIso_iff_isIso_app J).2 fun d => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
    · exact fun x y h => (existsUnique_overMap i d (J.app d x).1 (J.app d x).2).unique rfl
        (congrArg Subtype.val h).symm
    · exact fun c => (existsUnique_overMap i d c.1 c.2).exists.imp fun _ h => Subtype.ext h
  exact ⟨J, isEquivalence_of_isIso J, Subcomplex.lift_ι _ _⟩

/-- **The category of arrows, with the target functor, is the category of elements of the
categories over the objects.** -/
theorem exists_isClassifyingEquivalence :
    ∃ f : catElements (strictDiagram (overDiagram I)) ⟶ nerve (Arrow I),
      IsClassifyingEquivalence (strictDiagram (overDiagram I)) (nerveMap Arrow.rightFunc) f := by
  have hc : ∀ (i : I) (x : ((overDiagram I).obj i).carrier _⦋1⦌) (v : (nerve (Under i)) _⦋1⦌),
      ((overDiagram I).obj i).carrier.IsInvertibleEdge x →
        IsCoCartesianEdge (nerveMap Arrow.rightFunc) ((compositesMap i).app _ (x, v)) := by
    intro i x v hx
    obtain ⟨a, b, u, rfl⟩ :=
      ComposableArrows.mk₁_surjective (show ComposableArrows (Over i) 1 from x)
    have := SSet.isIso_of_isInvertibleEdge_nerve_mk₁ u hx
    exact (isCoCartesianEdge_iff _).2 (inferInstanceAs (IsIso ((Over.forget i).map u)))
  obtain ⟨f, hf, -⟩ := exists_isClassifyingEquivalence_strictDiagram (G := overDiagram I)
    isCoCartesianFibration_rightFunc compositesMap compositesMap_proj compositesMap_natural hc
    exists_fibre_equivalence
  exact ⟨f, hf⟩

section Pairs

variable (P : Type) [PartialOrder P]

/-- The arrows of an ordered set as its pairs `i ≤ j`. -/
def toPairs : Arrow P ⥤ OrderedPair P where
  obj a := ⟨(a.left, a.right), leOfHom a.hom⟩
  map f := homOfLE ⟨leOfHom f.left, leOfHom f.right⟩

/-- The pairs `i ≤ j` of an ordered set as its arrows. -/
def ofPairs : OrderedPair P ⥤ Arrow P where
  obj x := Arrow.mk (homOfLE x.2)
  map f := Arrow.homMk (homOfLE (leOfHom f).1) (homOfLE (leOfHom f).2) (Subsingleton.elim _ _)

/-- **The pairs `i ≤ j` of an ordered set, over `j`, are the elements of the initial segments.** -/
theorem exists_isEquivalenceOver_pairs :
    ∃ f : catElements (strictDiagram (overDiagram P)) ⟶ nerve (OrderedPair P),
      IsEquivalenceOver (catElements.proj (strictDiagram (overDiagram P)))
        (nerveMap (OrderedPair.second P)) f := by
  obtain ⟨f, -, h₀, g, hg, h₁, h₂⟩ := exists_isClassifyingEquivalence (I := P)
  have := innerFibration_nerveMap (OrderedPair.second P)
  exact ⟨f ≫ nerveMap (toPairs P), h₀, nerveMap (ofPairs P) ≫ g,
    congrArg (nerveMap (ofPairs P) ≫ ·) hg, h₁,
    CatTransfer.areNaturallyEquivalentOver_comp_left (nerveMap (ofPairs P))
      (CatTransfer.areNaturallyEquivalentOver_comp_right (r := nerveMap (OrderedPair.second P))
        (nerveMap (toPairs P)) rfl h₂)⟩

end Pairs

end FurtherTheory.ArrowCategory
