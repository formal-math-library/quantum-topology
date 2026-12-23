import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.Retraction

/-!
# Twisting simplices of coherent nerves by endomorphisms

Let each object of a simplex of a coherent nerve have an endomorphism, commuting with the maps
between the objects outside a final segment of the vertices. Composing the maps entering the
segment from outside with the endomorphisms of their sources gives another simplex on the same
objects. As the segment grows this deforms one twist of a simplex into the simplex itself.

## Main definitions

* `Canon.coherentNerve.IsTwist`
* `Canon.coherentNerve.twist`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace Canon.coherentNerve

variable {C : Type u} [EnrichedCategory SSet.{0} C] {m m' : SimplexCategoryᵒᵖ}

/-- Endomorphisms of the objects of a simplex which commute with its maps outside a final segment
of its vertices. -/
structure IsTwist (σ : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m)
    (e : ∀ x, (objAt σ x ⟶[SSet.{0}] objAt σ x).obj (op ⦋0⦌))
    (S : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1))) → Prop) : Prop where
  mono : ∀ {x y}, (x ⟶ y) → S x → S y
  comm : ∀ {x y} {L : SimplexCategoryᵒᵖ} (p : (nerve (x ⟶ y)).obj L), ¬S x → ¬S y →
    compAt (constAt (e x) L) ((σ.map x y).app L p) = compAt ((σ.map x y).app L p) (constAt (e y) L)

variable {σ : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m}
  {e : ∀ x, (objAt σ x ⟶[SSet.{0}] objAt σ x).obj (op ⦋0⦌)}
  {S : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1))) → Prop}

open scoped Classical in
/-- A map of a simplex, composed with the endomorphism of its source if it enters the segment. -/
noncomputable def twistMap (σ : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m)
    (e : ∀ x, (objAt σ x ⟶[SSet.{0}] objAt σ x).obj (op ⦋0⦌))
    (S : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1))) → Prop)
    {x y : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1)))} {L : SimplexCategoryᵒᵖ}
    (p : (nerve (x ⟶ y)).obj L) : (objAt σ x ⟶[SSet.{0}] objAt σ y).obj L :=
  if ¬S x ∧ S y then compAt (constAt (e x) L) ((σ.map x y).app L p) else (σ.map x y).app L p

theorem twistMap_of_enters {x y : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1)))}
    {L : SimplexCategoryᵒᵖ} (p : (nerve (x ⟶ y)).obj L) (hx : ¬S x) (hy : S y) :
    twistMap σ e S p = compAt (constAt (e x) L) ((σ.map x y).app L p) :=
  if_pos ⟨hx, hy⟩

theorem twistMap_of_not {x y : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1)))}
    {L : SimplexCategoryᵒᵖ} (p : (nerve (x ⟶ y)).obj L) (h : ¬(¬S x ∧ S y)) :
    twistMap σ e S p = (σ.map x y).app L p :=
  if_neg h

/-- The twisted simplex. -/
noncomputable def twist (σ : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m)
    (e : ∀ x, (objAt σ x ⟶[SSet.{0}] objAt σ x).obj (op ⦋0⦌))
    (S : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1))) → Prop) (h : IsTwist σ e S) :
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m where
  obj x := σ.obj x
  map x y :=
    { app := fun L ↦ ↾fun p ↦ twistMap σ e S p
      naturality := fun L L' v ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
        change twistMap σ e S ((nerve (x ⟶ y)).map v p) =
          (objAt σ x ⟶[SSet.{0}] objAt σ y).map v (twistMap σ e S p)
        have hp := NatTrans.naturality_apply (σ.map x y) v p
        by_cases hxy : ¬S x ∧ S y
        · rw [twistMap_of_enters _ hxy.1 hxy.2, twistMap_of_enters _ hxy.1 hxy.2]
          exact (congrArg₂ compAt (map_constAt _ v).symm hp).trans (map_compAt v _ _).symm
        · rw [twistMap_of_not _ hxy, twistMap_of_not _ hxy]
          exact hp }
  map_id x := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine (twistMap_of_not _ fun hx ↦ hx.1 hx.2).trans ?_
    exact congr_arg (fun F ↦ F.app L z) (σ.map_id x))
  map_comp x y z := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
    have hc := congr_arg (fun F ↦ F.app L p) (σ.map_comp x y z)
    change twistMap σ e S _ = compAt (twistMap σ e S p.1) (twistMap σ e S p.2)
    by_cases hxz : ¬S x ∧ S z
    · refine (twistMap_of_enters _ hxz.1 hxz.2).trans ((congrArg (compAt _) hc).trans ?_)
      by_cases hy : S y
      · rw [twistMap_of_enters _ hxz.1 hy, twistMap_of_not _ fun hyz ↦ hyz.1 hy]
        exact (compAt_assoc _ _ _).symm
      · rw [twistMap_of_not _ fun hxy ↦ hy hxy.2, twistMap_of_enters _ hy hxz.2]
        refine (compAt_assoc _ _ _).symm.trans
            ((congrArg (compAt · _) (h.comm p.1 hxz.1 hy)).trans ?_)
        exact compAt_assoc _ _ _
    · refine (twistMap_of_not _ hxz).trans (hc.trans (congrArg₂ compAt ?_ ?_))
      · exact (twistMap_of_not _ fun hxy ↦ hxz ⟨hxy.1, h.mono (p.2.obj 0) hxy.2⟩).symm
      · exact (twistMap_of_not _ fun hyz ↦
          hxz ⟨fun hx ↦ hyz.1 (h.mono (p.1.obj 0) hx), hyz.2⟩).symm)

/-- Twisting keeps the objects. -/
@[simp]
theorem objAt_twist (h : IsTwist σ e S) (x) : objAt (twist σ e S h) x = objAt σ x :=
  rfl

/-- A simplex is its own twist at the segment of all vertices. -/
theorem twist_of_forall (h : IsTwist σ e S) (hS : ∀ x, S x) : twist σ e S h = σ :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x _ ↦ (Category.comp_id _).trans
    (NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun p ↦
      twistMap_of_not p fun hxy ↦ hxy.1 (hS x)))

/-- Restriction commutes with twisting. -/
theorem IsTwist.restrict (g : m ⟶ m') (h : IsTwist σ e S) :
    IsTwist ((SimplicialNerve (ForgetEnrichment SSet.{0} C)).map g σ)
      (fun x ↦ e ((SimplicialThickening.functor g.unop.toOrderHom.uliftMap).obj x))
      (fun x ↦ S ((SimplicialThickening.functor g.unop.toOrderHom.uliftMap).obj x)) where
  mono {x y} p hx := h.mono
    ((SimplicialThickening.functorMap g.unop.toOrderHom.uliftMap x y).obj p) hx
  comm {x y} L p hx hy := h.comm
    (((SimplicialThickening.functor g.unop.toOrderHom.uliftMap).map x y).app L p) hx hy

/-- Restriction commutes with twisting. -/
theorem map_twist (g : m ⟶ m') (h : IsTwist σ e S) :
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map g (twist σ e S h) =
      twist _ _ _ (h.restrict g) :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ (Category.comp_id _).trans
    (NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl))

/-- Twists of equal simplices by equal endomorphisms at equal segments are equal. -/
theorem twist_congr {σ' : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m}
    {e' : ∀ x, (objAt σ' x ⟶[SSet.{0}] objAt σ' x).obj (op ⦋0⦌)}
    {S' : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1))) → Prop} (hσ : σ = σ')
    (he : ∀ x, e x ≍ e' x) (hS : ∀ x, S x ↔ S' x) (h : IsTwist σ e S) (h' : IsTwist σ' e' S') :
    twist σ e S h = twist σ' e' S' h' := by
  subst hσ
  obtain rfl : e = e' := funext fun x ↦ eq_of_heq (he x)
  obtain rfl : S = S' := funext fun x ↦ propext (hS x)
  rfl

end Canon.coherentNerve
