import Canon.Lemmas.StatementNotions.Supercohomology.Ising.Charge
import Canon.Lemmas.StatementNotions.Supercohomology.Ising.Reading

/-!
# The linear Gray category of charged words

The words of a braided fusion category under super vector spaces are steps between signs: a word of
charge `s` is a step from `a` to `s * a`.  Super vector spaces map to the centre of the linear Gray
category of these steps.  The half-braiding of a super vector space past a sign is the action of
this sign.

## Main definitions

* `StatementNotions.chargeSteps j`: the words as steps between signs.
* `StatementNotions.chargeCat j ι`: their linear Gray category under super vector spaces.
-/

open CategoryTheory MonoidalCategory DouglasReutter HigherFusion TensorCat FurtherProofs
open EmergentFermions StepDelooping MultifusionClassification

namespace StatementNotions

variable {k : Type} [Field k] {C : Type} [Category.{0} C] [MonoidalCategory C]
  [RightRigidCategory C] [BraidedCategory C] (j : (SuperVec k).1 ⥤ SignedWord C)

/-- The words as steps between signs: the charge is the quotient of the signs. -/
def chargeSteps : StepRelation (SignedWord C) (Multiplicative (ZMod 2)) where
  IsStep a b V := HasCharge j (b / a) V
  unit a := div_self' a ▸ HasCharge.unit
  comp {a b c _ _} h h' := div_mul_div_cancel c b a ▸ mul_comm (b / a) (c / b) ▸ h.tensor h'
  tensor {a a' b b' _ _} h h' := div_mul_div_comm a' a b' b ▸ h.tensor h'

variable (ι : Type) [Preadditive C] [Linear k C] [IsFusion k C] [j.Braided]

/-- Super vector spaces as endomorphisms of a unit. -/
noncomputable def toChargeUnit (i : ι) :
    (SuperVec k).1 ⥤ (gray k (chargeSteps j) ι).EndUnit i where
  obj e := (⟨j.obj e, div_self' (1 : Multiplicative (ZMod 2)) ▸ HasCharge.obj e⟩ :
    StepDelooping.Hom (R := chargeSteps j) ⟨1⟩ ⟨1⟩)
  map f := j.map f
  map_id e := j.map_id e
  map_comp f g := j.map_comp f g

open Functor.Monoidal in
noncomputable instance (i : ι) : (toChargeUnit j ι i).Monoidal :=
  CategoryTheory.Functor.CoreMonoidal.toMonoidal
    { εIso := ⟨(εIso j).hom, (εIso j).inv, (εIso j).hom_inv_id, (εIso j).inv_hom_id⟩
      μIso := fun e e' => ⟨(μIso j e e').hom, (μIso j e e').inv, (μIso j e e').hom_inv_id,
        (μIso j e e').inv_hom_id⟩
      μIso_hom_natural_left := fun f e => Functor.LaxMonoidal.μ_natural_left j f e
      μIso_hom_natural_right := fun f e => Functor.LaxMonoidal.μ_natural_right j f e
      associativity := fun u v w => Functor.LaxMonoidal.associativity j u v w
      left_unitality := fun u => Functor.LaxMonoidal.left_unitality j u
      right_unitality := fun u => Functor.LaxMonoidal.right_unitality j u }

noncomputable instance (i : ι) : (toChargeUnit j ι i).Braided where
  braided u v := (Functor.LaxBraided.braided (F := j) u v).trans (congrArg (· ≫ _) (eq_of_heq
    (((gray k (chargeSteps j) ι).grayMonoid i).endUnitBraiding_inv
      ((toChargeUnit j ι i).obj v) ((toChargeUnit j ι i).obj u))).symm)

variable {ι}

/-- The half-braiding of a super vector space past a sign. -/
noncomputable def chargeBraiding (e : (SuperVec k).1) {i l : ι}
    (x : (gray k (chargeSteps j) ι).hom i l) :
    ((gray k (chargeSteps j) ι).actRight x).obj ((toChargeUnit j ι i).obj e) ≅
      ((gray k (chargeSteps j) ι).actLeft x).obj ((toChargeUnit j ι l).obj e) :=
  Reads.ofIso (actRight_word x _) (actLeft_word x _) (j.mapIso (signIso k x.elt e))

theorem reads_chargeBraiding (e : (SuperVec k).1) {i l : ι}
    (x : (gray k (chargeSteps j) ι).hom i l) :
    Reads (chargeBraiding j e x).hom (j.map (signHom k x.elt e)) :=
  Reads.hom_ofIso (actRight_word x ((toChargeUnit j ι i).obj e))
    (actLeft_word x ((toChargeUnit j ι l).obj e)) (j.mapIso (signIso k x.elt e))

variable (ι) [j.Additive] [j.Linear k]

/-- The linear Gray category of charged words, constant on a set of objects, under super vector
spaces. -/
noncomputable def chargeCat : CentralCat.{0, 0} k ι (SuperVec k).1 where
  toGrayCat := gray k (chargeSteps j) ι
  central :=
    { fn := toChargeUnit j ι
      linear := fun i => ⟨⟨fun {_ _ f g} => j.map_add (f := f) (g := g)⟩,
        ⟨fun f r => j.map_smul r f⟩⟩
      halfBraiding := fun e {_ _} x => chargeBraiding j e x
      natural := fun e {i l x y} f => by
        refine (((reads_chargeBraiding j e x).whiskerRight rfl).comp (reads_swapLeft _ f)).eq ?_
        have h : j.map (signHom k x.elt e) ▷ word f ≫ (β_ (j.obj e) (word f)).hom =
            (β_ (word f) (j.obj e)).inv ≫ word f ◁ j.map (signHom k y.elt e) := by
          have h' : HasCharge j (y.elt / x.elt) (word f) := Hom.isStep f
          rw [Iso.eq_inv_comp, ← BraidedCategory.braiding_naturality_right_assoc, h'.symm,
            ← MonoidalCategory.whiskerLeft_comp, ← j.map_comp, signHom_comp, mul_div_cancel]
        exact h ▸ (reads_swapRight _ f).comp ((reads_chargeBraiding j e y).whiskerLeft rfl)
      tensor := fun e {i l m} x y => by
        refine (reads_chargeBraiding j e _).eq ?_
        have h : j.map (signHom k (x.elt * y.elt) e) =
            j.map (signHom k x.elt e) ≫ j.map (signHom k y.elt e) := by
          rw [← signHom_comp, j.map_comp]
        exact h ▸ (((reads_chargeBraiding j e x).right_map y).comp
          (((reads_chargeBraiding j e y).left_map x).comp_eqToHom _
            |>.eqToHom_comp _)).eqToHom_comp _
      natural_hom := fun {e e'} a {i l} x => by
        refine ((reads_actRight x _).comp (reads_chargeBraiding j e' x)).eq ?_
        have h : j.map a ≫ j.map (signHom k x.elt e') = j.map (signHom k x.elt e) ≫ j.map a := by
          rw [← j.map_comp, signHom_naturality, j.map_comp]
        exact h ▸ (reads_chargeBraiding j e x).comp (reads_actLeft x _)
      monoidal := fun e e' {i l} x => by
        refine ((reads_actRight x _).comp (reads_chargeBraiding j (e ⊗ e') x)).eq ?_
        have h : Functor.LaxMonoidal.μ j e e' ≫ j.map (signHom k x.elt (e ⊗ e')) =
            j.map (signHom k x.elt e) ▷ j.obj e' ≫ j.obj e ◁ j.map (signHom k x.elt e') ≫
              Functor.LaxMonoidal.μ j e e' := by
          rw [signHom_tensor, MonoidalCategory.tensorHom_def, j.map_comp,
            ← Functor.LaxMonoidal.μ_natural_left_assoc, ← Functor.LaxMonoidal.μ_natural_right]
        refine (congrArg (Reads _) h).mpr ?_
        exact (((reads_chargeBraiding j e x).whiskerRight (actRight_word x _)).comp
          (((reads_chargeBraiding j e' x).whiskerLeft (actLeft_word x _)).comp
            ((reads_actLeft x _).eqToHom_comp _))).eqToHom_comp _ }

end StatementNotions
