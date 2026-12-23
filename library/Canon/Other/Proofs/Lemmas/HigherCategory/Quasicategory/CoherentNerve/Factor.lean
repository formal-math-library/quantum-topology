import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.EquivalenceEdge

/-!
# Factoring simplices of coherent nerves

If each object of a simplex of a coherent nerve is the target of an arrow composing with which is
injective and the maps of the simplex factor through these arrows, the sources of the arrows carry
one simplex which they carry to the given one. Restriction of simplices commutes with this.

## Main definitions

* `Canon.coherentNerve.Sub`
* `Canon.coherentNerve.lift`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace Canon.coherentNerve

variable {C : Type u} [EnrichedCategory SSet.{0} C]

/-- The composite of simplices of mapping spaces. -/
abbrev compAt {X Y Z : C} {L : SimplexCategoryᵒᵖ} (f : (X ⟶[SSet.{0}] Y).obj L)
    (g : (Y ⟶[SSet.{0}] Z).obj L) : (X ⟶[SSet.{0}] Z).obj L :=
  (eComp SSet.{0} X Y Z).app L (f, g)

/-- Composition of simplices of mapping spaces is associative. -/
theorem compAt_assoc {W X Y Z : C} {L : SimplexCategoryᵒᵖ} (f : (W ⟶[SSet.{0}] X).obj L)
    (g : (X ⟶[SSet.{0}] Y).obj L) (h : (Y ⟶[SSet.{0}] Z).obj L) :
    compAt (compAt f g) h = compAt f (compAt g h) :=
  congr_arg (fun F ↦ F.app L (f, (g, h))) (e_assoc SSet.{0} W X Y Z)

/-- Composition commutes with restriction. -/
theorem map_compAt {X Y Z : C} {L L' : SimplexCategoryᵒᵖ} (v : L ⟶ L')
    (f : (X ⟶[SSet.{0}] Y).obj L) (g : (Y ⟶[SSet.{0}] Z).obj L) :
    (X ⟶[SSet.{0}] Z).map v (compAt f g) =
      compAt ((X ⟶[SSet.{0}] Y).map v f) ((Y ⟶[SSet.{0}] Z).map v g) :=
  (NatTrans.naturality_apply (eComp SSet.{0} X Y Z) v
    ((f, g) : ((X ⟶[SSet.{0}] Y) ⊗ (Y ⟶[SSet.{0}] Z)).obj L)).symm

/-- The simplices of an identity vertex are identities. -/
theorem constAt_eId (B : C) (L : SimplexCategoryᵒᵖ) :
    constAt ((eId SSet.{0} B).app (op ⦋0⦌) PUnit.unit) L = (eId SSet.{0} B).app L PUnit.unit :=
  (NatTrans.naturality_apply (eId SSet.{0} B) _ PUnit.unit).symm

/-- An arrow to an object which can be cancelled on the right. -/
structure Sub (B : C) where
  /-- The source of the arrow. -/
  obj : C
  /-- The arrow. -/
  hom : (obj ⟶[SSet.{0}] B).obj (op ⦋0⦌)
  injective : ∀ (X : C) (L : SimplexCategoryᵒᵖ),
    Function.Injective fun ψ : (X ⟶[SSet.{0}] obj).obj L ↦ compAt ψ (constAt hom L)

/-- The identity, as an arrow which can be cancelled. -/
def Sub.refl (B : C) : Sub B where
  obj := B
  hom := (eId SSet.{0} B).app (op ⦋0⦌) PUnit.unit
  injective X L f g h := by
    have e : constAt ((eId SSet.{0} B).app (op ⦋0⦌) PUnit.unit) L =
        (eId SSet.{0} B).app L PUnit.unit :=
      (NatTrans.naturality_apply (eId SSet.{0} B) _ PUnit.unit).symm
    simpa only [e, compAt, coherentTriangle.comp_eId_apply] using h

variable {m m' : SimplexCategoryᵒᵖ}

/-- The objects of a simplex of the coherent nerve, in `C`. -/
abbrev objAt (σ : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m)
    (x : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1)))) : C :=
  ForgetEnrichment.to SSet.{0} (σ.obj x)

/-- The maps of a simplex factor through the arrows at its objects. -/
def Lifts (σ : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m)
    (D : ∀ x, Sub (objAt σ x)) : Prop :=
  ∀ (x y : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1)))) (L : SimplexCategoryᵒᵖ)
    (p : (nerve (x ⟶ y)).obj L), ∃ ψ : ((D x).obj ⟶[SSet.{0}] (D y).obj).obj L,
      compAt ψ (constAt (D y).hom L) = compAt (constAt (D x).hom L) ((σ.map x y).app L p)

variable {σ : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m}
  {D : ∀ x, Sub (objAt σ x)}

/-- The map of the factored simplex at a simplex of paths. -/
noncomputable def Lifts.map (h : Lifts σ D) {x y} {L : SimplexCategoryᵒᵖ}
    (p : (nerve (x ⟶ y)).obj L) : ((D x).obj ⟶[SSet.{0}] (D y).obj).obj L :=
  (h x y L p).choose

theorem Lifts.map_comp_hom (h : Lifts σ D) {x y} {L : SimplexCategoryᵒᵖ}
    (p : (nerve (x ⟶ y)).obj L) :
    compAt (h.map p) (constAt (D y).hom L) =
      compAt (constAt (D x).hom L) ((σ.map x y).app L p) :=
  (h x y L p).choose_spec

/-- The simplex on the sources of the arrows which they carry to the given simplex. -/
noncomputable def lift (σ : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m)
    (D : ∀ x, Sub (objAt σ x)) (h : Lifts σ D) :
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m where
  obj x := ForgetEnrichment.of SSet.{0} (D x).obj
  map x y :=
    { app := fun L ↦ ↾fun p ↦ h.map p
      naturality := fun L L' v ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
        refine (D y).injective _ L' ?_
        change compAt (h.map _) _ = compAt (((D x).obj ⟶[SSet.{0}] (D y).obj).map v (h.map p)) _
        refine ((h.map_comp_hom _).trans ?_).trans
          (congrArg (compAt _) (map_constAt (D y).hom v))
        refine Eq.trans ?_ (map_compAt v (h.map p) _)
        refine Eq.trans ?_ (congrArg _ (h.map_comp_hom p).symm)
        refine Eq.trans ?_ (map_compAt v _ _).symm
        exact congrArg₂ compAt (map_constAt _ v).symm
          (NatTrans.naturality_apply (σ.map x y) v p) }
  map_id x := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine (D x).injective _ L ?_
    change compAt (h.map _) _ = compAt ((eId SSet.{0} (D x).obj).app L PUnit.unit) _
    rw [h.map_comp_hom]
    refine Eq.trans (congrArg (compAt _) (congr_arg (fun F ↦ F.app L z) (σ.map_id x))) ?_
    exact (coherentTriangle.comp_eId_apply _).trans (coherentTriangle.eId_comp_apply _).symm)
  map_comp x y z := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
    refine (D z).injective _ L ?_
    change compAt (h.map _) _ = compAt (compAt (h.map p.1) (h.map p.2)) _
    refine (h.map_comp_hom _).trans (Eq.trans ?_ (compAt_assoc _ _ _).symm)
    refine Eq.trans ?_ (congrArg (compAt _) (h.map_comp_hom p.2).symm)
    refine Eq.trans ?_ (compAt_assoc _ _ _)
    refine Eq.trans ?_ (congrArg (fun q ↦ compAt q _) (h.map_comp_hom p.1).symm)
    refine Eq.trans ?_ (compAt_assoc _ _ _).symm
    exact congrArg (compAt _) (congr_arg (fun F ↦ F.app L p) (σ.map_comp x y z)))

/-- The sources of the arrows are the objects of the factored simplex. -/
@[simp]
theorem objAt_lift (h : Lifts σ D) (x) : objAt (lift σ D h) x = (D x).obj :=
  rfl

/-- A simplex carried to `σ` by arrows which can be cancelled is the factored simplex. -/
theorem eq_lift (τ : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m)
    (ι : ∀ x, (objAt τ x ⟶[SSet.{0}] objAt σ x).obj (op ⦋0⦌))
    (hι : ∀ x (X : C) (L : SimplexCategoryᵒᵖ),
      Function.Injective fun ψ : (X ⟶[SSet.{0}] objAt τ x).obj L ↦ compAt ψ (constAt (ι x) L))
    (hτ : ∀ x y L (p : (nerve (x ⟶ y)).obj L),
      compAt ((τ.map x y).app L p) (constAt (ι y) L) =
        compAt (constAt (ι x) L) ((σ.map x y).app L p)) :
    ∃ h : Lifts σ (fun x ↦ ⟨objAt τ x, ι x, hι x⟩), τ = lift σ _ h := by
  refine ⟨fun x y L p ↦ ⟨_, hτ x y L p⟩, EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ ?_⟩
  refine (Category.comp_id _).trans ?_
  refine NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ hι y _ L ?_)
  exact (hτ x y L p).trans
    (Lifts.map_comp_hom (D := fun x ↦ ⟨objAt τ x, ι x, hι x⟩) (fun x y L p ↦ ⟨_, hτ x y L p⟩)
      p).symm

/-- Factored simplices of equal simplices along equal arrows are equal. -/
theorem lift_congr {σ' : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m}
    {D' : ∀ x, Sub (objAt σ' x)} (e : σ = σ') (hD : ∀ x, D x ≍ D' x) (h : Lifts σ D)
    (h' : Lifts σ' D') : lift σ D h = lift σ' D' h' := by
  subst e
  obtain rfl : D = D' := funext fun x ↦ eq_of_heq (hD x)
  rfl

/-- The arrows at the objects of a restricted simplex. -/
abbrev restrictSub (g : m ⟶ m') (D : ∀ x, Sub (objAt σ x))
    (x : SimplicialThickening (ULift.{0} (Fin (m'.unop.len + 1)))) :
    Sub (objAt ((SimplicialNerve (ForgetEnrichment SSet.{0} C)).map g σ) x) :=
  D ((SimplicialThickening.functor g.unop.toOrderHom.uliftMap).obj x)

theorem Lifts.restrict (g : m ⟶ m') (h : Lifts σ D) :
    Lifts ((SimplicialNerve (ForgetEnrichment SSet.{0} C)).map g σ) (restrictSub g D) :=
  fun x y L p ↦ h _ _ L
    (((SimplicialThickening.functor g.unop.toOrderHom.uliftMap).map x y).app L p)

/-- Restriction commutes with factoring. -/
theorem map_lift (g : m ⟶ m') (h : Lifts σ D) :
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map g (lift σ D h) =
      lift _ (restrictSub g D) (h.restrict g) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ ?_
  refine (Category.comp_id _).trans ?_
  refine NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
  refine (restrictSub g D y).injective _ L ?_
  exact (h.map_comp_hom _).trans ((h.restrict g).map_comp_hom p).symm

end Canon.coherentNerve
