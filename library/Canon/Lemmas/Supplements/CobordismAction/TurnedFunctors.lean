import Canon.HigherFusion.Ribbon.FixedPoint.RigidBraided
import Canon.Lemmas.HigherCat.Equivariant

/-!
# The rotations act on the functors between rigid braided categories

The rotations of `ℝ³` act on the ∞-groupoid `Brd` of rigid braided monoidal (∞,1)-categories by
turning the framings of the boxes on which their calculi take values.  In the same way they act on
all functors between such categories, invertible or not.  So the functors from a turned category are
those from the category itself, once the target is turned as well.

## Main definitions

* `Supplements.Brd.functors`: the functors between rigid braided categories.

## Main results

* `Supplements.Brd.functors.bijOn_smulApp`: turning takes the functors from `Y` to `Φ x` to those
  from `g Y` to `Φ (g x)`, for every map `Φ` to `Brd` that respects the actions.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat HigherFusion

noncomputable section

namespace Supplements

/-- The functors between rigid braided monoidal (∞,1)-categories: a simplex is a natural
transformation between two families of calculi over it.  As these are injectively fibrant, every
homotopy coherent transformation between them is homotopic to a natural one. -/
def Brd.functors : SSet.{1} where
  obj n := {f : Arrow ((solidFramings n.unop).Elements ⥤ SSet.{0}) //
    IsCalculusFamily f.left ∧ IsCalculusFamily f.right}
  map {n m} θ := ↾fun f =>
    ⟨((Functor.whiskeringLeft _ _ _).obj
        (CategoryOfElements.map (solidFramings.map θ.unop))).mapArrow.obj f.1,
      (Brd.map θ ⟨f.1.left, f.2.1⟩).2, (Brd.map θ ⟨f.1.right, f.2.2⟩).2⟩

namespace Brd.functors

/-- The category in which a functor begins. -/
def source : Brd.functors ⟶ Brd where
  app _ := ↾fun f => ⟨f.1.left, f.2.1⟩

/-- The category in which a functor ends. -/
def target : Brd.functors ⟶ Brd where
  app _ := ↾fun f => ⟨f.1.right, f.2.2⟩

/-- The rotations act on functors as they do on the categories: they turn the framings of the boxes
on which the calculi take their values. -/
instance modObj : ModObj rotations Brd.functors where
  smul :=
    { app n := ↾fun x => ⟨((Functor.whiskeringLeft _ _ _).obj
          (CategoryOfElements.map (solidFramings.turn (ULift.down x.1)))).mapArrow.obj x.2.1,
        (Brd.rotationAction.smul.app n (x.1, source.app n x.2)).2,
        (Brd.rotationAction.smul.app n (x.1, target.app n x.2)).2⟩
      naturality n m θ := by
        apply ConcreteCategory.hom_ext
        intro x
        exact Subtype.ext (congrArg (fun α => ((Functor.whiskeringLeft _ _ _).obj
          (CategoryOfElements.map α)).mapArrow.obj x.2.1)
            (solidFramings.turn_map θ.unop (ULift.down x.1))) }
  one_smul := NatTrans.ext <| funext fun _ => by
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (congrArg (fun α => ((Functor.whiskeringLeft _ _ _).obj
      (CategoryOfElements.map α)).mapArrow.obj x.2.1) solidFramings.turn_one)
  mul_smul := NatTrans.ext <| funext fun _ => by
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (congrArg (fun α => ((Functor.whiskeringLeft _ _ _).obj
      (CategoryOfElements.map α)).mapArrow.obj x.2.1)
        (solidFramings.turn_mul (ULift.down x.1.1) (ULift.down x.1.2)))

/-- A turned functor begins in the turned category. -/
theorem source_smulApp {n : SimplexCategoryᵒᵖ} (g : rotations.obj n) (f : Brd.functors.obj n) :
    source.app n (smulApp rotations Brd.functors g f) =
      smulApp rotations Brd g (source.app n f) := rfl

/-- A turned functor ends in the turned category. -/
theorem target_smulApp {n : SimplexCategoryᵒᵖ} (g : rotations.obj n) (f : Brd.functors.obj n) :
    target.app n (smulApp rotations Brd.functors g f) =
      smulApp rotations Brd g (target.app n f) := rfl

/-- Turning respects the composition of functors. -/
theorem smulApp_comp {n : SimplexCategoryᵒᵖ} (g : rotations.obj n)
    {F G H : (solidFramings n.unop).Elements ⥤ SSet.{0}} (hF : IsCalculusFamily F)
    (hG : IsCalculusFamily G) (hH : IsCalculusFamily H) (α : F ⟶ G) (β : G ⟶ H) :
    (smulApp rotations Brd.functors g ⟨Arrow.mk (α ≫ β), hF, hH⟩).1.hom =
      (smulApp rotations Brd.functors g ⟨Arrow.mk α, hF, hG⟩).1.hom ≫
        (smulApp rotations Brd.functors g ⟨Arrow.mk β, hG, hH⟩).1.hom := rfl

/-- **The twisted action.**  Let the rotations act on a space `X`, and let `Φ` be a map from `X` to
the ∞-groupoid of rigid braided categories that respects the actions.  For every rigid braided
category `Y` turning is a bijection from the functors from `Y` to `Φ x` to those from `g Y` to
`Φ (g x)`. -/
theorem bijOn_smulApp {X : SSet.{1}} [ModObj rotations X] (Φ : X ⟶ Brd)
    (hΦ : ∀ {n} (g : rotations.obj n) (x : X.obj n),
      Φ.app n (smulApp rotations X g x) = smulApp rotations Brd g (Φ.app n x))
    {n : SimplexCategoryᵒᵖ} (g : rotations.obj n) (Y : Brd.obj n) (x : X.obj n) :
    Set.BijOn (smulApp rotations Brd.functors g)
      {f | source.app n f = Y ∧ target.app n f = Φ.app n x}
      {f | source.app n f = smulApp rotations Brd g Y ∧
        target.app n f = Φ.app n (smulApp rotations X g x)} := by
  refine Set.InvOn.bijOn (f' := smulApp rotations Brd.functors (invApp rotations g))
    ⟨fun f _ => ?_, fun f _ => ?_⟩ ?_ ?_
  · rw [← mulApp_smulApp, invApp_mulApp, oneApp_smulApp]
  · rw [← mulApp_smulApp, mulApp_invApp, oneApp_smulApp]
  · rintro f ⟨rfl, h⟩
    exact ⟨source_smulApp g f, by rw [target_smulApp, h, hΦ]⟩
  · rintro f ⟨h, h'⟩
    refine ⟨?_, ?_⟩
    · rw [source_smulApp, h, ← mulApp_smulApp, invApp_mulApp, oneApp_smulApp]
    · rw [target_smulApp, h', hΦ, ← mulApp_smulApp, invApp_mulApp, oneApp_smulApp]

end Brd.functors

end Supplements

end
