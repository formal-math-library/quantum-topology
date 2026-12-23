import Canon.Other.Proofs.Lemmas.Category.Semisimple.Tensor

/-!
# Presentations of finite semisimple categories by labels

A presentation of a finite semisimple category is a functor from a category of labels along which
restriction of linear functors is fully faithful. The identity is one, and the tensor product of
two presentations presents the tensor product of the categories by pairs of labels.
-/

universe u

noncomputable section

namespace Canon.SemisimpleLinearCategory

open CategoryTheory Limits

variable {k : Type u} [Field k]

/-- A category of labels with a functor to a finite semisimple category along which natural
transformations of linear functors restrict bijectively. -/
structure Presentation (A : SemisimpleLinearCategory.{u, u, u + 1} k) where
  /-- The category of labels. -/
  Label : Type (u + 1)
  [category : Category.{u} Label]
  /-- The object presented by a label. -/
  functor : Label ⥤ A.carrier
  bijective_whiskerLeft : ∀ (E : SemisimpleLinearCategory.{u, u, u + 1} k) (G G' : A ⟶ E),
    Function.Bijective fun η : G.functor ⟶ G'.functor => Functor.whiskerLeft functor η

instance {A : SemisimpleLinearCategory.{u, u, u + 1} k} (P : Presentation A) :
    Category.{u} P.Label :=
  P.category

namespace Presentation

/-- A category presents itself. -/
@[simps, implicit_reducible]
def self (A : SemisimpleLinearCategory.{u, u, u + 1} k) : Presentation A where
  Label := A.carrier
  functor := 𝟭 A.carrier
  bijective_whiskerLeft _ _ _ :=
    ⟨fun _ _ e => NatTrans.ext (funext fun X => congr_app e X),
      fun θ => ⟨⟨fun X => θ.app X, fun _ _ f => θ.naturality f⟩, rfl⟩⟩

/-- Two natural transformations that agree on the labels are equal. -/
theorem natTrans_ext {A E : SemisimpleLinearCategory.{u, u, u + 1} k} (P : Presentation A)
    {G G' : A ⟶ E} {η η' : G.functor ⟶ G'.functor}
    (h : ∀ x, η.app (P.functor.obj x) = η'.app (P.functor.obj x)) : η = η' :=
  (P.bijective_whiskerLeft E G G').1 (NatTrans.ext (funext h))

/-- A natural transformation may be prescribed on the labels. -/
theorem exists_natTrans {A E : SemisimpleLinearCategory.{u, u, u + 1} k} (P : Presentation A)
    (G G' : A ⟶ E) (θ : P.functor ⋙ G.functor ⟶ P.functor ⋙ G'.functor) :
    ∃ η : G.functor ⟶ G'.functor, ∀ x, η.app (P.functor.obj x) = θ.app x :=
  ((P.bijective_whiskerLeft E G G').2 θ).imp fun _ h x => congr_app h x

end Presentation

variable [IsAlgClosed k] {A B E : SemisimpleLinearCategory.{u, u, u + 1} k}

/-- A linear functor restricted to one slot of the first variable. -/
abbrev restrictLeft (G : tensor A B ⟶ E) (b : B.carrier) : A ⟶ E :=
  { functor := (boxTimes A B).flip.obj b ⋙ G.functor
    additive :=
      have := ((isRightExactBilinear_boxTimes A B).rightExactLinear_right b).additive
      inferInstance
    linear :=
      have := ((isRightExactBilinear_boxTimes A B).rightExactLinear_right b).linear
      inferInstance }

/-- A linear functor restricted to one slot of the second variable. -/
abbrev restrictRight (G : tensor A B ⟶ E) (a : A.carrier) : B ⟶ E :=
  { functor := (boxTimes A B).obj a ⋙ G.functor
    additive :=
      have := ((isRightExactBilinear_boxTimes A B).rightExactLinear_left a).additive
      inferInstance
    linear :=
      have := ((isRightExactBilinear_boxTimes A B).rightExactLinear_left a).linear
      inferInstance }

/-- A linear functor between finite semisimple categories is right exact. -/
theorem Hom.isRightExactLinear (G : A ⟶ E) : IsRightExactLinear k G.functor :=
  ⟨inferInstance, inferInstance, preservesFiniteColimits_of_isSemisimpleCategory _⟩

/-- Restriction along pairs of labels is bijective on natural transformations of linear functors
out of the tensor product. -/
theorem Presentation.bijective_whiskerLeft_prod (P : Presentation A) (Q : Presentation B)
    (E : SemisimpleLinearCategory.{u, u, u + 1} k)
        (G G' : SemisimpleLinearCategory.tensor A B ⟶ E) :
    Function.Bijective fun η : G.functor ⟶ G'.functor =>
      Functor.whiskerLeft (P.functor.prod Q.functor ⋙ Functor.uncurry.obj (boxTimes A B)) η := by
  refine ⟨fun η η' e => ?_, fun θ => ?_⟩
  · have hQ : ∀ (a : A.carrier) (y : Q.Label),
        η.app (((boxTimes A B).obj a).obj (Q.functor.obj y)) =
          η'.app (((boxTimes A B).obj a).obj (Q.functor.obj y)) := fun a y => by
      have := P.natTrans_ext (G := restrictLeft G (Q.functor.obj y))
        (G' := restrictLeft G' (Q.functor.obj y))
        (η := Functor.whiskerLeft _ η) (η' := Functor.whiskerLeft _ η')
        fun x => congr_app e (x, y)
      exact congr_app this a
    refine ((isDeligneProduct_boxTimes A B).map_bijective E.carrier G.functor G'.functor
      G.isRightExactLinear G'.isRightExactLinear).1 ?_
    refine NatTrans.ext (funext fun a => NatTrans.ext (funext fun b => ?_))
    exact congr_app (Q.natTrans_ext (G := restrictRight G a) (G' := restrictRight G' a)
      (η := Functor.whiskerLeft _ η) (η' := Functor.whiskerLeft _ η') (hQ a)) b
  · have hη : ∀ y, ∃ η : (restrictLeft G (Q.functor.obj y)).functor ⟶
        (restrictLeft G' (Q.functor.obj y)).functor,
          ∀ x, η.app (P.functor.obj x) = θ.app (x, y) := fun y =>
      P.exists_natTrans (restrictLeft G (Q.functor.obj y)) (restrictLeft G' (Q.functor.obj y))
        { app := fun x => θ.app (x, y)
          naturality := fun x x' f => by
            simpa using θ.naturality ((f, 𝟙 y) : (x, y) ⟶ (x', y)) }
    choose η hη using hη
    have natY : ∀ {y y' : Q.Label} (g : y ⟶ y') (a : A.carrier),
        G.functor.map (((boxTimes A B).obj a).map (Q.functor.map g)) ≫ (η y').app a =
          (η y).app a ≫ G'.functor.map (((boxTimes A B).obj a).map (Q.functor.map g)) := by
      intro y y' g a
      have := P.natTrans_ext (G := restrictLeft G (Q.functor.obj y))
        (G' := restrictLeft G' (Q.functor.obj y'))
        (η := Functor.whiskerRight ((boxTimes A B).flip.map (Q.functor.map g)) G.functor ≫ η y')
        (η' := η y ≫ Functor.whiskerRight ((boxTimes A B).flip.map (Q.functor.map g)) G'.functor)
        fun x => by
          simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.flip_map_app, hη]
          simpa using θ.naturality ((𝟙 x, g) : (x, y) ⟶ (x, y'))
      exact congr_app this a
    have hξ : ∀ a, ∃ ξ : (restrictRight G a).functor ⟶ (restrictRight G' a).functor,
        ∀ y, ξ.app (Q.functor.obj y) = (η y).app a := fun a =>
      Q.exists_natTrans (restrictRight G a) (restrictRight G' a)
          { app := fun y => (η y).app a, naturality := fun _ _ g => natY g a }
    choose ξ hξ using hξ
    obtain ⟨ζ, hζ⟩ := ((isDeligneProduct_boxTimes A B).map_bijective E.carrier G.functor G'.functor
      G.isRightExactLinear G'.isRightExactLinear).2
      { app := fun a => ξ a
        naturality := fun a a' f => by
          refine Q.natTrans_ext (G := restrictRight G a) (G' := restrictRight G' a')
            (η := Functor.whiskerRight ((boxTimes A B).map f) G.functor ≫ ξ a')
            (η' := ξ a ≫ Functor.whiskerRight ((boxTimes A B).map f) G'.functor) fun y => ?_
          simp only [NatTrans.comp_app, Functor.whiskerRight_app, hξ]
          exact (η y).naturality f }
    refine ⟨ζ, NatTrans.ext (funext fun ⟨x, y⟩ => ?_)⟩
    exact (congr_app (congr_app hζ _) _).trans ((hξ _ y).trans (hη y x))

/-- Pairs of labels present the tensor product. -/
@[implicit_reducible]
def Presentation.tensor (P : Presentation A) (Q : Presentation B) :
    Presentation (SemisimpleLinearCategory.tensor A B) where
  Label := P.Label × Q.Label
  functor := P.functor.prod Q.functor ⋙ Functor.uncurry.obj (boxTimes A B)
  bijective_whiskerLeft := P.bijective_whiskerLeft_prod Q

end Canon.SemisimpleLinearCategory
