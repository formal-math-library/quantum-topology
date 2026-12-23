import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.Factor

/-!
# Retracting the objects of simplices of coherent nerves

If each object of a simplex of a coherent nerve has a retract and the maps of the simplex, followed
by the projection onto the retract of their target, do not change under the idempotent of their
source, then the retracts carry a simplex whose maps are those of the given one between an
inclusion and a projection. Retracting some of the objects along identities keeps them.

## Main definitions

* `Canon.coherentNerve.Retract`
* `Canon.coherentNerve.retractSimplex`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace Canon.coherentNerve

variable {C : Type u} [EnrichedCategory SSet.{0} C]

/-- A retract of an object, by vertices of mapping spaces. -/
structure Retract (B : C) where
  /-- The retract. -/
  obj : C
  /-- The inclusion. -/
  incl : (obj ⟶[SSet.{0}] B).obj (op ⦋0⦌)
  /-- The projection. -/
  proj : (B ⟶[SSet.{0}] obj).obj (op ⦋0⦌)
  incl_proj : compAt incl proj = (eId SSet.{0} obj).app (op ⦋0⦌) PUnit.unit

/-- An object as a retract of itself. -/
def Retract.refl (B : C) : Retract B where
  obj := B
  incl := (eId SSet.{0} B).app (op ⦋0⦌) PUnit.unit
  proj := (eId SSet.{0} B).app (op ⦋0⦌) PUnit.unit
  incl_proj := coherentTriangle.eId_comp_apply _

namespace Retract

variable {B X Y : C} (D : Retract B) {L : SimplexCategoryᵒᵖ}

/-- The inclusion followed by the projection is the identity, in each degree. -/
theorem constAt_incl_proj :
    compAt (constAt D.incl L) (constAt D.proj L) = (eId SSet.{0} D.obj).app L PUnit.unit := by
  rw [← constAt_eId D.obj L, ← D.incl_proj]
  exact (map_compAt _ D.incl D.proj).symm

/-- The idempotent of a retract, in each degree. -/
abbrev idem (L : SimplexCategoryᵒᵖ) : (B ⟶[SSet.{0}] B).obj L :=
  compAt (constAt D.proj L) (constAt D.incl L)

theorem idem_refl (L : SimplexCategoryᵒᵖ) :
    (Retract.refl B).idem L = (eId SSet.{0} B).app L PUnit.unit :=
  (congrArg₂ compAt (constAt_eId B L) (constAt_eId B L)).trans (coherentTriangle.eId_comp_apply _)

theorem compAt_incl_refl (f : (B ⟶[SSet.{0}] Y).obj L) :
    compAt (constAt (Retract.refl B).incl L) f = f :=
  (congrArg (compAt · f) (constAt_eId B L)).trans (coherentTriangle.eId_comp_apply f)

theorem compAt_proj_refl (f : (X ⟶[SSet.{0}] B).obj L) :
    compAt f (constAt (Retract.refl B).proj L) = f :=
  (congrArg (compAt f) (constAt_eId B L)).trans (coherentTriangle.comp_eId_apply f)

end Retract

variable {m m' : SimplexCategoryᵒᵖ}

/-- The maps of a simplex, followed by the projection at their target, do not change under the
idempotent at their source. -/
def Absorbs (σ : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m)
    (D : ∀ x, Retract (objAt σ x)) : Prop :=
  ∀ (x y : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1)))) (L : SimplexCategoryᵒᵖ)
    (p : (nerve (x ⟶ y)).obj L),
      compAt ((D x).idem L) (compAt ((σ.map x y).app L p) (constAt (D y).proj L)) =
        compAt ((σ.map x y).app L p) (constAt (D y).proj L)

variable {σ : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m}
  {D : ∀ x, Retract (objAt σ x)}

/-- The simplex on the retracts. -/
noncomputable def retractSimplex (σ : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m)
    (D : ∀ x, Retract (objAt σ x)) (h : Absorbs σ D) :
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m where
  obj x := ForgetEnrichment.of SSet.{0} (D x).obj
  map x y :=
    { app := fun L ↦ ↾fun p ↦
        compAt (constAt (D x).incl L) (compAt ((σ.map x y).app L p) (constAt (D y).proj L))
      naturality := fun L L' v ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
        change compAt _ _ = ((D x).obj ⟶[SSet.{0}] (D y).obj).map v (compAt _ (compAt _ _))
        refine Eq.trans ?_ (map_compAt v _ _).symm
        refine congrArg₂ compAt (map_constAt _ v).symm ?_
        refine Eq.trans ?_ (map_compAt v _ _).symm
        exact congrArg₂ compAt (NatTrans.naturality_apply (σ.map x y) v p) (map_constAt _ v).symm }
  map_id x := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
    change compAt _ (compAt _ _) = (eId SSet.{0} (D x).obj).app L PUnit.unit
    refine Eq.trans (congrArg (fun f ↦ compAt _ (compAt f _))
      (congr_arg (fun F ↦ F.app L z) (σ.map_id x))) ?_
    exact (congrArg (compAt _) (coherentTriangle.eId_comp_apply _)).trans
      (D x).constAt_incl_proj)
  map_comp x y z := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
    change compAt _ (compAt _ _) = compAt (compAt _ (compAt _ _)) (compAt _ (compAt _ _))
    refine Eq.trans (congrArg (fun f ↦ compAt _ (compAt f _))
      (congr_arg (fun F ↦ F.app L p) (σ.map_comp x y z))) ?_
    refine Eq.trans ?_ (compAt_assoc _ _ _).symm
    refine congrArg (compAt _) ?_
    refine (compAt_assoc _ _ _).trans (Eq.trans ?_ (compAt_assoc _ _ _).symm)
    refine congrArg (compAt _) ?_
    exact (h y z L p.2).symm.trans (compAt_assoc _ _ _))

/-- The retracts are the objects of the simplex on them. -/
@[simp]
theorem objAt_retractSimplex (h : Absorbs σ D) (x) :
    objAt (retractSimplex σ D h) x = (D x).obj :=
  rfl

/-- Simplices on equal retracts of equal simplices are equal. -/
theorem retractSimplex_congr {σ' : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m}
    {D' : ∀ x, Retract (objAt σ' x)} (e : σ = σ') (hD : ∀ x, D x ≍ D' x) (h : Absorbs σ D)
    (h' : Absorbs σ' D') : retractSimplex σ D h = retractSimplex σ' D' h' := by
  subst e
  obtain rfl : D = D' := funext fun x ↦ eq_of_heq (hD x)
  rfl

/-- A simplex is the one on its own objects. -/
theorem retractSimplex_refl (h : Absorbs σ fun x ↦ Retract.refl (objAt σ x)) :
    retractSimplex σ (fun x ↦ Retract.refl (objAt σ x)) h = σ :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ (Category.comp_id _).trans
    (NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
      (Retract.compAt_incl_refl _).trans (Retract.compAt_proj_refl _)))

/-- The retracts at the objects of a restricted simplex. -/
abbrev restrictRetract (g : m ⟶ m') (D : ∀ x, Retract (objAt σ x))
    (x : SimplicialThickening (ULift.{0} (Fin (m'.unop.len + 1)))) :
    Retract (objAt ((SimplicialNerve (ForgetEnrichment SSet.{0} C)).map g σ) x) :=
  D ((SimplicialThickening.functor g.unop.toOrderHom.uliftMap).obj x)

theorem Absorbs.restrict (g : m ⟶ m') (h : Absorbs σ D) :
    Absorbs ((SimplicialNerve (ForgetEnrichment SSet.{0} C)).map g σ) (restrictRetract g D) :=
  fun x y L p ↦ h _ _ L
    (((SimplicialThickening.functor g.unop.toOrderHom.uliftMap).map x y).app L p)

/-- Restriction commutes with retracting. -/
theorem map_retractSimplex (g : m ⟶ m') (h : Absorbs σ D) :
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map g (retractSimplex σ D h) =
      retractSimplex _ (restrictRetract g D) (h.restrict g) :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ (Category.comp_id _).trans
    (NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl))

end Canon.coherentNerve
