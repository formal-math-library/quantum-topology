import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.Monoidal.Isos

/-!
# The action at a puncture as a boundary action

At a puncture of an oriented surface the slides of marked discs satisfy the pentagon and the unit
laws, so on a universal cocone of the punctured surface the functor by which objects act is monoidal
and makes a boundary action.

## Main definitions

* `Canon.MarkedInterval.shiftMonoidal`: the monoidal structure of the action at a puncture.
* `Canon.MarkedInterval.shiftBoundaryAction`: the boundary action.
-/

open CategoryTheory Limits MonoidalCategory Topology

noncomputable section

namespace Canon.MarkedInterval

universe w v u uD uS

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {D : PresentableLinearCategory.{w, v, uD} k}
  {S : Type uS} [TopologicalSpace S] [T2Space S] {o : SurfaceOrientation S}
  {d : DiscEmbeddings o 1}
  {σ : DiscCocone k A D (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl)}
  (hσ : σ.IsUniversal)

theorem shiftTensorIso_associativity (a b c : A) :
    Functor.whiskerRight (shiftTensorIso d.punctureInterval hσ a b).hom
        ((shiftAct d.punctureInterval hσ).obj c) ≫
      (shiftTensorIso d.punctureInterval hσ (a ⊗ b) c).hom ≫
        (shiftAct d.punctureInterval hσ).map (α_ a b c).hom =
      (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft ((shiftAct d.punctureInterval hσ).obj a)
          (shiftTensorIso d.punctureInterval hσ b c).hom ≫
        (shiftTensorIso d.punctureInterval hσ a (b ⊗ c)).hom := by
  set T := shiftInsertion d.punctureInterval hσ
  obtain ⟨_, _, _⟩ := shiftAct_comp_property d.punctureInterval hσ a b
  obtain ⟨_, _, _⟩ := shiftAct_property d.punctureInterval hσ c
  refine DiscCocone.natTrans_ext_values hσ ⟨inferInstance, inferInstance, inferInstance⟩
    (shiftAct_property d.punctureInterval hσ _) fun r e X => ?_
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.id_comp, shiftTensorIso_value]
  refine (T.assocIso_pentagon e a b c X).trans ?_
  rw [← shiftTensorIso_value d.punctureInterval hσ (d.punctureInterval.join r e) b c]
  refine ((shiftTensorIso d.punctureInterval hσ b c).hom.naturality_assoc
    (T.comparisonAt e a X).hom _).trans ?_
  exact congrArg (_ ≫ ·) (Iso.map_hom_inv_id_assoc _ _ _)

theorem shiftTensorIso_leftUnitality (a : A) :
    (Functor.leftUnitor ((shiftAct d.punctureInterval hσ).obj a)).hom =
      Functor.whiskerRight (shiftUnitIso d.punctureInterval hσ).hom
          ((shiftAct d.punctureInterval hσ).obj a) ≫
        (shiftTensorIso d.punctureInterval hσ (𝟙_ A) a).hom ≫
          (shiftAct d.punctureInterval hσ).map (λ_ a).hom := by
  set T := shiftInsertion d.punctureInterval hσ
  obtain ⟨_, _, _⟩ := shiftAct_property d.punctureInterval hσ a
  refine DiscCocone.natTrans_ext_values hσ ⟨inferInstance, inferInstance, inferInstance⟩
    (shiftAct_property d.punctureInterval hσ _) fun r e X => ?_
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    shiftTensorIso_value, shiftUnitIso_value]
  exact (T.assocIso_unit_left e a X).symm

theorem shiftTensorIso_rightUnitality (a : A) :
    (Functor.rightUnitor ((shiftAct d.punctureInterval hσ).obj a)).hom =
      Functor.whiskerLeft ((shiftAct d.punctureInterval hσ).obj a)
          (shiftUnitIso d.punctureInterval hσ).hom ≫
        (shiftTensorIso d.punctureInterval hσ a (𝟙_ A)).hom ≫
          (shiftAct d.punctureInterval hσ).map (ρ_ a).hom := by
  set T := shiftInsertion d.punctureInterval hσ
  obtain ⟨_, _, _⟩ := shiftAct_property d.punctureInterval hσ a
  refine DiscCocone.natTrans_ext_values hσ ⟨inferInstance, inferInstance, inferInstance⟩
    (shiftAct_property d.punctureInterval hσ _) fun r e X => ?_
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
    shiftTensorIso_value]
  have h := (Iso.inv_comp_eq _).1
    ((shiftUnitIso d.punctureInterval hσ).hom.naturality (T.comparisonAt e a X).inv)
  rw [shiftUnitIso_value] at h
  refine Eq.trans ?_ (congrArg (· ≫ _) h).symm
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
  exact (T.assocIso_unit_right e a X).symm

attribute [local instance] endofunctorMonoidalCategory

/-- The monoidal structure of the action at a puncture. -/
@[instance_reducible]
def shiftMonoidal : (shiftAct d.punctureInterval hσ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := shiftUnitIso d.punctureInterval hσ
      μIso := shiftTensorIso d.punctureInterval hσ
      μIso_hom_natural_left := fun {a a'} f b => by
        refine Eq.trans ?_ ((shiftTensorIso_natural d.punctureInterval hσ f (𝟙 b)).trans ?_)
        · ext Y; simp
        · rw [tensorHom_id]
      μIso_hom_natural_right := fun {a a'} b f => by
        refine Eq.trans ?_ ((shiftTensorIso_natural d.punctureInterval hσ (𝟙 b) f).trans ?_)
        · ext Y; simp
        · rw [id_tensorHom]
      associativity := shiftTensorIso_associativity hσ
      left_unitality := shiftTensorIso_leftUnitality hσ
      right_unitality := shiftTensorIso_rightUnitality hσ }

/-- The action at a puncture of a universal cocone of the punctured surface. -/
def shiftBoundaryAction : BoundaryAction d.punctureInterval σ where
  act := shiftAct d.punctureInterval hσ
  colinear := shiftAct_colinear d.punctureInterval hσ
  insertion := shiftInsertion d.punctureInterval hσ
  monoidal := shiftMonoidal hσ
  μ_value e a b X := shiftTensorIso_value d.punctureInterval hσ e a b X
  ε_distinguished := by
    rw [← JoinCoconeIso.unitIsoAt_empty]
    exact shiftUnitIso_value d.punctureInterval hσ (DiscEmbeddings.empty _) Fin.elim0

end Canon.MarkedInterval

end
