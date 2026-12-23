import Canon.InfinityCat.CatInfty

/-!
# Small sets of infinity-categories

A small family of infinity-categories spans a full subcategory of the infinity-category of
infinity-categories.  Every small diagram of infinity-categories is a map to such a subcategory.

## Main definitions

* `FurtherTheory.SmallFamily X`: the members of a family `X` of infinity-categories.
* `FurtherTheory.SmallFamily.diagram X`: the infinity-category that they span, as a diagram.

## Main results

* `FurtherTheory.SmallFamily.exists_map_comp_diagram`
-/

universe w v

open CategoryTheory Simplicial SimplicialCategory Opposite InfinityCat

namespace FurtherTheory

/-- The members of a family `X` of infinity-categories. -/
structure SmallFamily {S : Type v} (X : S → CatObj.{v}) where
  /-- The index of a member. -/
  index : S

namespace SmallFamily

variable {S : Type v} (X : S → CatObj.{v})

noncomputable instance : Category.{v} (SmallFamily X) where
  Hom a b := X a.index ⟶ X b.index
  id a := 𝟙 (X a.index)
  comp f g := f ≫ g

/-- The members have the mapping spaces of infinity-categories. -/
noncomputable instance : SimplicialCategory (SmallFamily X) where
  Hom a b := X a.index ⟶[SSet.{v}] X b.index
  id a := eId SSet.{v} (X a.index)
  comp a b c := eComp SSet.{v} (X a.index) (X b.index) (X c.index)
  id_comp a b := e_id_comp SSet.{v} (X a.index) (X b.index)
  comp_id a b := e_comp_id SSet.{v} (X a.index) (X b.index)
  assoc a b c d := e_assoc SSet.{v} (X a.index) (X b.index) (X c.index) (X d.index)
  homEquiv {a b} := eHomEquiv SSet.{v} (X := X a.index) (Y := X b.index)
  homEquiv_id a := eHomEquiv_id SSet.{v} (X a.index)
  homEquiv_comp f g := eHomEquiv_comp SSet.{v} (C := CatObj.{v}) f g

/-- The members among all infinity-categories. -/
noncomputable def inclusion : EnrichedFunctor SSet.{v} (SmallFamily X) CatObj.{v} where
  obj a := X a.index
  map _ _ := 𝟙 _
  map_id _ := by rw [Category.comp_id]; rfl
  map_comp _ _ _ := by rw [Category.comp_id, MonoidalCategory.id_tensorHom_id, Category.id_comp]; rfl

/-- The infinity-category that the members span, in the infinity-category of infinity-categories. -/
noncomputable def diagram :
    SSet.uliftFunctor.{v + 1, v}.obj (SimplicialNerve (SmallFamily X)) ⟶ CatInfty.{v} where
  app _ := ↾fun s => s.down.comp SSet.{v} (inclusion X)
  naturality _ _ _ := rfl

variable {X}

/-- A simplicial functor to infinity-categories whose values are members is one to the members. -/
theorem existsUnique_comp_inclusion {T : Type w} [Category.{v} T] [SimplicialCategory T]
    (G : EnrichedFunctor SSet.{v} T CatObj.{v}) (o : T → S) (h : ∀ t, X (o t) = G.obj t) :
    ∃! G' : EnrichedFunctor SSet.{v} T (SmallFamily X),
      (∀ t, (G'.obj t).index = o t) ∧ G'.comp SSet.{v} (inclusion X) = G := by
  obtain ⟨obj, map, h₁, h₂⟩ := G
  obtain rfl : (fun t => X (o t)) = obj := funext h
  refine ⟨⟨fun t => ⟨o t⟩, map, h₁, h₂⟩, ⟨fun _ => rfl, ?_⟩, ?_⟩
  · exact EnrichedFunctor.ext SSet.{v} (fun _ => rfl) fun s t =>
      (Category.comp_id _).trans (Category.comp_id (map s t))
  · rintro ⟨obj', map', h₁', h₂'⟩ ⟨ho, hG⟩
    obtain rfl : obj' = fun t => ⟨o t⟩ := funext fun t => congrArg SmallFamily.mk (ho t)
    refine EnrichedFunctor.ext SSet.{v} (fun _ => rfl) fun s t => ?_
    rw [eqToHom_refl, Category.comp_id]
    have h := eq_of_heq (EnrichedFunctor.mk.inj hG).2
    exact (Category.comp_id (map' s t)).symm.trans (congrFun (congrFun h s) t)

/-- The vertex of a simplex at an index. -/
def vertexOf {K : SSet.{v}} {d : SimplexCategoryᵒᵖ} (s : K.obj d)
    (j : SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1)))) : K _⦋0⦌ :=
  K.map (SimplexCategory.const ⦋0⦌ d.unop j.as.down).op s

/-- **Every small diagram of infinity-categories is a map to the infinity-category that its values
span.** -/
theorem exists_map_comp_diagram {K : SSet.{v}}
    (p : SSet.uliftFunctor.{v + 1, v}.obj K ⟶ CatInfty.{v}) :
    ∃ (X : K _⦋0⦌ → CatObj.{v}) (q : K ⟶ SimplicialNerve (SmallFamily X)),
      SSet.uliftFunctor.{v + 1, v}.map q ≫ diagram X = p := by
  let X : K _⦋0⦌ → CatObj.{v} := fun k =>
    (show EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) CatObj.{v} from
      p.app _ ⟨k⟩).obj ⟨⟨0⟩⟩
  have hX {d : SimplexCategoryᵒᵖ} (s : K.obj d)
      (j : SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1)))) :
      X (vertexOf s j) = (show EnrichedFunctor SSet.{v} _ CatObj.{v} from p.app d ⟨s⟩).obj j :=
    congrArg (fun t : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1)))
      CatObj.{v} => t.obj ⟨⟨0⟩⟩) (NatTrans.naturality_apply p
        (SimplexCategory.const ⦋0⦌ d.unop j.as.down).op ⟨s⟩)
  choose q hq hq' using fun (d : SimplexCategoryᵒᵖ) (s : K.obj d) =>
    existsUnique_comp_inclusion (X := X) (p.app d ⟨s⟩) (vertexOf s) (hX s)
  refine ⟨X, ⟨fun d => ↾q d, fun d d' g => ConcreteCategory.hom_ext _ _ fun s =>
    (hq' d' (K.map g s) _ ⟨fun t => ?_, ?_⟩).symm⟩, ?_⟩
  · refine ((hq d s).1 _).trans (Eq.trans ?_ (Functor.map_comp_apply K g _ s))
    exact congrArg (fun f : ⦋0⦌ ⟶ d.unop => K.map f.op s)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl)))
  · exact (congrArg (CatInfty.{v}.map g) (hq d s).2).trans (NatTrans.naturality_apply p g ⟨s⟩).symm
  · exact NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun s => (hq d s.down).2)

end SmallFamily

end FurtherTheory
