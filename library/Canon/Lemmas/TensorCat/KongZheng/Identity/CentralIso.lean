/-
The central functors of the regular bimodule and of the identity bimodule.
-/
import Canon.Lemmas.TensorCat.KongZheng.Identity.RegularEval
import Canon.Lemmas.TensorCat.KongZheng.Identity.Tensorator
import Canon.TensorCat.BimoduleEndBimodule
import Canon.TensorCat.CentralBimoduleIdentity

/-!
# The central functors of the regular bimodule and of the identity bimodule

Evaluation at the unit object carries `(a, b) ↦ (a ⊗ -) ⊗ b` to `(a, b) ↦ a ⊗ b`, through
`(a ⊗ 1) ⊗ b ≅ a ⊗ b`, and the half-braidings to the half-braidings.

* `TensorCat.FinBimodCat.regularCentralIso`, `TensorCat.FinBimodCat.regularCentralIso_comm`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

namespace RegularEnd

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The left unit inside a product, cancelled against two opposite exchanges. -/
theorem unit_exchange {a b U : C} (i : b ⊗ U ≅ U ⊗ b) :
    ((a ◁ (λ_ U).inv) ▷ b ≫ (α_ a (𝟙_ C) U).inv ▷ b ≫
        (α_ (a ⊗ 𝟙_ C) U b).hom ≫ (a ⊗ 𝟙_ C) ◁ i.inv ≫ (α_ (a ⊗ 𝟙_ C) b U).inv) ≫
      ((ρ_ a).hom ▷ b) ▷ U ≫ (α_ a b U).hom ≫ a ◁ i.hom ≫ (α_ a U b).inv = 𝟙 _ := by
  have h : (α_ (a ⊗ 𝟙_ C) b U).inv ≫ ((ρ_ a).hom ▷ b) ▷ U ≫ (α_ a b U).hom =
      (ρ_ a).hom ▷ (b ⊗ U) := by monoidal
  simp only [Category.assoc]
  rw [reassoc_of% h, whisker_exchange_assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id]
  monoidal

/-- The left exchange seen through the right unit constraint. -/
theorem exchange_unit {a b U : C} (f : a ⊗ U ⟶ U ⊗ a) :
    f ▷ b ≫ (α_ U a b).hom =
      (a ◁ (ρ_ U).inv) ▷ b ≫ ((α_ a U (𝟙_ C)).inv ≫ f ▷ 𝟙_ C ≫ (α_ U a (𝟙_ C)).hom) ▷ b ≫
        (α_ U (a ⊗ 𝟙_ C) b).hom ≫ U ◁ ((ρ_ a).hom ▷ b) := by
  monoidal

/-- The exchanges of `(a ⊗ 1) ⊗ b` followed by a morphism at `a`. -/
theorem unit_exchange_inv {a b U : C} (i : b ⊗ U ≅ U ⊗ b) (f : a ⊗ U ⟶ U ⊗ a) :
    ((a ◁ (λ_ U).inv) ▷ b ≫ (α_ a (𝟙_ C) U).inv ▷ b ≫
        (α_ (a ⊗ 𝟙_ C) U b).hom ≫ (a ⊗ 𝟙_ C) ◁ i.inv ≫ (α_ (a ⊗ 𝟙_ C) b U).inv) ≫
      ((ρ_ a).hom ▷ b) ▷ U ≫ (α_ a b U).hom ≫ a ◁ i.hom ≫ (α_ a U b).inv ≫ f ▷ b ≫
        (α_ U a b).hom = f ▷ b ≫ (α_ U a b).hom := by
  have h := unit_exchange (a := a) i
  simp only [Category.assoc] at h ⊢
  rw [reassoc_of% h]

/-- The half-braiding of `(a ⊗ 1) ⊗ b` is that of `a ⊗ b`. -/
theorem unit_exchange_comm {a b U : C} (i : b ⊗ U ≅ U ⊗ b) (f : a ⊗ U ⟶ U ⊗ a) :
    ((a ◁ (λ_ U).inv) ▷ b ≫ (α_ a (𝟙_ C) U).inv ▷ b ≫
        (α_ (a ⊗ 𝟙_ C) U b).hom ≫ (a ⊗ 𝟙_ C) ◁ i.inv ≫ (α_ (a ⊗ 𝟙_ C) b U).inv) ≫
      ((ρ_ a).hom ▷ b) ▷ U ≫ (α_ a b U).hom ≫ a ◁ i.hom ≫ (α_ a U b).inv ≫ f ▷ b ≫
        (α_ U a b).hom =
      ((a ◁ (ρ_ U).inv) ▷ b ≫ ((α_ a U (𝟙_ C)).inv ≫ f ▷ 𝟙_ C ≫ (α_ U a (𝟙_ C)).hom) ▷ b ≫
        (α_ U (a ⊗ 𝟙_ C) b).hom) ≫ U ◁ ((ρ_ a).hom ▷ b) := by
  have h := unit_exchange (a := a) i
  simp only [Category.assoc] at h ⊢
  rw [reassoc_of% h]
  exact exchange_unit f

/-- The underlying morphism of the half-braiding of a product of the two embeddings of the
centre in its own centre. -/
theorem forget_map_exchange (a b V : DrinfeldCenter C) :
    (DrinfeldCenter.forget C).map
        ((α_ a b V).hom ≫ a ◁ (β_ b V).hom ≫ (α_ a V b).inv ≫ (β_ V a).inv ▷ b ≫
          (α_ V a b).hom) =
      (α_ _ _ _).hom ≫ (DrinfeldCenter.forget C).obj a ◁
          (DrinfeldCenter.halfBraiding b ((DrinfeldCenter.forget C).obj V)).hom ≫
        (α_ _ _ _).inv ≫ (DrinfeldCenter.halfBraiding V ((DrinfeldCenter.forget C).obj a)).inv ▷
            (DrinfeldCenter.forget C).obj b ≫ (α_ _ _ _).hom := by
  simp only [Functor.map_comp, DrinfeldCenter.forget_map_associator_hom,
    DrinfeldCenter.forget_map_associator_inv, DrinfeldCenter.forget_map_whiskerLeft,
    DrinfeldCenter.forget_map_whiskerRight, DrinfeldCenter.forget_map_braiding_hom,
    DrinfeldCenter.forget_map_braiding_inv]
  rfl

section Endofunctor

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] (G : BimoduleFunctor k C C C C)

/-- The two lineators of an endofunctor at `(A ⊗ 1) ⊗ B` give the inverse half-braiding of
its central object at `A`. -/
theorem lineators_comp_rightIso (A B : C) :
    Functor.LaxLeftLinear.μₗ G.toFunctor A (𝟙_ C) ▷ B ≫
        Functor.LaxRightLinear.μᵣ G.toFunctor (A ⊗ 𝟙_ C) B ≫
          (rightIso G ((A ⊗ 𝟙_ C) ⊗ B)).hom ≫
            G.toFunctor.obj (𝟙_ C) ◁ ((ρ_ A).hom ▷ B) =
      (DrinfeldCenter.halfBraiding (toCenter G) A).inv ▷ B ≫ (α_ _ _ _).hom := by
  have h2 : Functor.LaxRightLinear.μᵣ G.toFunctor (A ⊗ 𝟙_ C) B ≫
      (rightIso G ((A ⊗ 𝟙_ C) ⊗ B)).hom = (rightIso G (A ⊗ 𝟙_ C)).hom ▷ B ≫ (α_ _ _ _).hom := by
    rw [← Category.comp_id (rightIso G ((A ⊗ 𝟙_ C) ⊗ B)).hom,
      ← (α_ (G.toFunctor.obj (𝟙_ C)) (A ⊗ 𝟙_ C) B).inv_hom_id,
      ← Category.assoc (rightIso G _).hom, ← δᵣ_comp_rightIso]
    refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans ?_)
    exact (congrArg (· ≫ _) (Functor.RightLinear.μᵣ_comp_δᵣ G.toFunctor _ _)).trans
      (Category.id_comp _)
  have h3 : (leftIso G A).inv =
      Functor.LaxLeftLinear.μₗ G.toFunctor A (𝟙_ C) ≫ G.toFunctor.map (ρ_ A).hom := rfl
  rw [reassoc_of% h2, ← associator_naturality_middle, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc, Category.assoc]
  refine congrArg (fun t => t ▷ B ≫ _) ?_
  exact (congrArg (_ ≫ ·) (rightIso_naturality G (ρ_ A).hom).symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h3.symm))

end Endofunctor

end RegularEnd

namespace FinBimodCat

open DrinfeldCenter (linearMonoidalCat)

variable {k : Type w} [Field k] (C : FinTensorCat.{w, v, u} k)

/-- The endofunctor `m ↦ (a ⊗ m) ⊗ b` of the regular bimodule category. -/
abbrev regularCentralFun (x : linearMonoidalCat k C.carrier × linearMonoidalCat k C.carrier) :
    BimoduleFunctor k C.carrier C.carrier C.carrier C.carrier :=
  regularFun C ((DrinfeldCenter.forget (regular C).endCat).obj
    ((regular C).endBimodule.functor.obj x))

variable (a b : DrinfeldCenter C.carrier)

/-- The right lineator isomorphism of `m ↦ (a ⊗ m) ⊗ b`. -/
theorem rightIso_regularCentralFun (U : C.carrier) :
    (RegularEnd.rightIso (regularCentralFun C (a, b)) U).hom =
      ((DrinfeldCenter.forget C.carrier).obj a ◁ (λ_ U).inv) ▷
          (DrinfeldCenter.forget C.carrier).obj b ≫
        (α_ ((DrinfeldCenter.forget C.carrier).obj a) (𝟙_ C.carrier) U).inv ▷
          (DrinfeldCenter.forget C.carrier).obj b ≫
        (α_ ((DrinfeldCenter.forget C.carrier).obj a ⊗ 𝟙_ C.carrier) U
          ((DrinfeldCenter.forget C.carrier).obj b)).hom ≫
        ((DrinfeldCenter.forget C.carrier).obj a ⊗ 𝟙_ C.carrier) ◁
          (DrinfeldCenter.halfBraiding b U).inv ≫
        (α_ ((DrinfeldCenter.forget C.carrier).obj a ⊗ 𝟙_ C.carrier)
          ((DrinfeldCenter.forget C.carrier).obj b) U).inv :=
  rfl

/-- The left lineator isomorphism of `m ↦ (a ⊗ m) ⊗ b`. -/
theorem leftIso_regularCentralFun (U : C.carrier) :
    (RegularEnd.leftIso (regularCentralFun C (a, b)) U).hom =
      ((DrinfeldCenter.forget C.carrier).obj a ◁ (ρ_ U).inv) ▷
          (DrinfeldCenter.forget C.carrier).obj b ≫
        ((α_ ((DrinfeldCenter.forget C.carrier).obj a) U (𝟙_ C.carrier)).inv ≫
            (DrinfeldCenter.halfBraiding a U).hom ▷ 𝟙_ C.carrier ≫
              (α_ U ((DrinfeldCenter.forget C.carrier).obj a) (𝟙_ C.carrier)).hom) ▷
          (DrinfeldCenter.forget C.carrier).obj b ≫
        (α_ U ((DrinfeldCenter.forget C.carrier).obj a ⊗ 𝟙_ C.carrier)
          ((DrinfeldCenter.forget C.carrier).obj b)).hom :=
  rfl

/-- The value at the unit of `m ↦ (a ⊗ m) ⊗ b` is `a ⊗ b` in the centre. -/
def regularCentralObjIso : RegularEnd.toCenter (regularCentralFun C (a, b)) ≅ a ⊗ b :=
  RegularEnd.isoOfComm (whiskerRightIso (ρ_ ((DrinfeldCenter.forget C.carrier).obj a))
    ((DrinfeldCenter.forget C.carrier).obj b)) fun U => by
    refine (cancel_epi (RegularEnd.rightIso (regularCentralFun C (a, b)) U).hom).1 ?_
    refine Eq.trans ?_ (congrArg
      ((RegularEnd.rightIso (regularCentralFun C (a, b)) U).hom ≫ ·) (Category.assoc _ _ _)).symm
    refine Eq.trans ?_ (Iso.hom_inv_id_assoc _ _).symm
    rw [rightIso_regularCentralFun, leftIso_regularCentralFun,
      DrinfeldCenter.halfBraiding_tensorObj]
    exact RegularEnd.unit_exchange_comm (DrinfeldCenter.halfBraiding b U) _

/-- Evaluation at the unit carries the canonical functor of the regular bimodule to that of
the identity bimodule. -/
def regularCentralIso :
    (regular C).endBimodule.functor ⋙ DrinfeldCenter.forget (regular C).endCat ⋙ regularEval C ≅
      (CentralBimodule.identity (linearMonoidalCat k C.carrier)).functor ⋙
        DrinfeldCenter.forget (linearMonoidalCat k C.carrier) :=
  NatIso.ofComponents (fun x => regularCentralObjIso C x.1 x.2) fun {x y} f =>
    DrinfeldCenter.hom_ext (by
      let g : (DrinfeldCenter.forget C.carrier).obj x.1 ⟶ (DrinfeldCenter.forget C.carrier).obj y.1 :=
        (DrinfeldCenter.forget C.carrier).map f.1
      let g' : (DrinfeldCenter.forget C.carrier).obj x.2 ⟶ (DrinfeldCenter.forget C.carrier).obj y.2 :=
        (DrinfeldCenter.forget C.carrier).map f.2
      change ((g ▷ 𝟙_ C.carrier) ▷ (DrinfeldCenter.forget C.carrier).obj x.2 ≫
          ((DrinfeldCenter.forget C.carrier).obj y.1 ⊗ 𝟙_ C.carrier) ◁ g') ≫
            (ρ_ _).hom ▷ (DrinfeldCenter.forget C.carrier).obj y.2 =
        (ρ_ _).hom ▷ (DrinfeldCenter.forget C.carrier).obj x.2 ≫ (g ⊗ₘ g')
      rw [Category.assoc, whisker_exchange, ← comp_whiskerRight_assoc, rightUnitor_naturality,
        comp_whiskerRight_assoc, MonoidalCategory.tensorHom_def])

/-- The isomorphism carries the half-braidings to the half-braidings. -/
theorem regularCentralIso_comm
    (x : linearMonoidalCat k C.carrier × linearMonoidalCat k C.carrier)
    (U : (regular C).endBimodule.carrier) :
    (regularCentralIso C).hom.app x ▷ (regularEval C).obj U ≫
        (DrinfeldCenter.halfBraiding
          ((CentralBimodule.identity (linearMonoidalCat k C.carrier)).functor.obj x)
          ((regularEval C).obj U)).hom =
      μ (regularEval C) ((DrinfeldCenter.forget (regular C).endCat).obj
          ((regular C).endBimodule.functor.obj x)) U ≫
        (regularEval C).map
          (DrinfeldCenter.halfBraiding ((regular C).endBimodule.functor.obj x) U).hom ≫
          δ (regularEval C) U ((DrinfeldCenter.forget (regular C).endCat).obj
            ((regular C).endBimodule.functor.obj x)) ≫
            (regularEval C).obj U ◁ (regularCentralIso C).hom.app x := by
  obtain ⟨a, b⟩ := x
  apply DrinfeldCenter.hom_ext
  let G := regularFun C U
  let V : DrinfeldCenter C.carrier := RegularEnd.toCenter G
  let A : C.carrier := (DrinfeldCenter.forget C.carrier).obj a
  let B : C.carrier := (DrinfeldCenter.forget C.carrier).obj b
  let P : C.carrier := G.toFunctor.obj (𝟙_ C.carrier)
  have hP : (((endCat.toHom (regular C)).map
      (DrinfeldCenter.halfBraiding ((regular C).endBimodule.functor.obj (a, b)) U).hom)).1.app
        (𝟙_ C.carrier) =
      Functor.LaxLeftLinear.μₗ G.toFunctor A (𝟙_ C.carrier) ▷ B ≫
        Functor.LaxRightLinear.μᵣ G.toFunctor (A ⊗ 𝟙_ C.carrier) B :=
    halfBraiding_oppositeEndCentreFunctor_inv_app (regular C) a b (𝟙_ C.carrier) U.unmop
  change ((ρ_ A).hom ▷ B) ▷ P ≫ (DrinfeldCenter.forget C.carrier).map
      ((α_ a b V).hom ≫ a ◁ (β_ b V).hom ≫ (α_ a V b).inv ≫ (β_ V a).inv ▷ b ≫ (α_ V a b).hom) =
    (RegularEnd.rightIso (regularCentralFun C (a, b)) P).inv ≫
      (((endCat.toHom (regular C)).map
        (DrinfeldCenter.halfBraiding ((regular C).endBimodule.functor.obj (a, b)) U).hom)).1.app
          (𝟙_ C.carrier) ≫
        (RegularEnd.rightIso G ((A ⊗ 𝟙_ C.carrier) ⊗ B)).hom ≫ P ◁ ((ρ_ A).hom ▷ B)
  rw [hP]
  refine (congrArg (_ ≫ ·) (RegularEnd.forget_map_exchange a b V)).trans ?_
  refine (cancel_epi (RegularEnd.rightIso (regularCentralFun C (a, b)) P).hom).1
    (Eq.trans ?_ ((Iso.hom_inv_id_assoc _ _).trans ((Category.assoc _ _ _).trans
      (RegularEnd.lineators_comp_rightIso G A B))).symm)
  exact RegularEnd.unit_exchange_inv (DrinfeldCenter.halfBraiding b P) _

end FinBimodCat

end TensorCat
