import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.SlicePush

/-!
# The simplices landing in a part are the slice over the part

Composing the maps to the last vertex with the arrow of a part turns the slice over the part into
the simplices of the slice over the vertex which land in the part, inversely to factoring.

## Main results

* `Canon.coherentNerve.isIso_toPart`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace Canon.coherentNerve

variable {C : Type u} [EnrichedCategory SSet.{0} C] {m : SimplexCategoryᵒᵖ}
  {v : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌)} {D : Sub (point v)}

/-- A simplex of the slice over a part, composed with the arrow, as one over the vertex. -/
noncomputable abbrev pushedOver (x' : (SSet.overVertex (partVertex D)).obj m) :
    (SSet.overVertex v).obj m :=
  (push (w := partVertex D) D.hom).app m x'

theorem Sub.ofEq_obj {B B' : C} (e : B = B') (E : Sub B) : (E.ofEq e).obj = E.obj := by
  subst e
  rfl

theorem Sub.ofEq_hom_heq {B B' : C} (e : B = B') (E : Sub B) : (E.ofEq e).hom ≍ E.hom := by
  subst e
  rfl

theorem Sub.exists_eq {A B : C} (E : Sub B) (ι : (A ⟶[SSet.{0}] B).obj (op ⦋0⦌))
    (e : E.obj = A) (h : E.hom ≍ ι) : ∃ h, (⟨A, ι, h⟩ : Sub B) = E := by
  subst e
  obtain rfl := eq_of_heq h
  exact ⟨E.injective, rfl⟩

theorem Sub.out_eq_of_eq_refl {B : C} (E : Sub B) (e : E = Sub.refl B) :
    (⟨E.obj, (eId SSet.{0} E.obj).app (op ⦋0⦌) PUnit.unit⟩ : Out E.obj) = ⟨B, E.hom⟩ := by
  subst e
  rfl

variable (x' : (SSet.overVertex (partVertex D)).obj m)

/-- The arrows of a composed simplex are those it factors through again. -/
theorem lastCorner_pushedOver
    (a : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1)))) :
    ∃ h, (⟨objAt x'.1 a, (outArrow (w := partVertex D) D.hom x' a).hom, h⟩ :
        Sub (objAt (pushedOver x').1 a)) = lastCorner D (pushedOver x') a := by
  have he : (lastCorner D (pushedOver x') a).obj = objAt x'.1 a ∧
      (lastCorner D (pushedOver x') a).hom ≍ (outArrow (w := partVertex D) D.hom x' a).hom := by
    by_cases h : a.as.down = Fin.last _
    · rw [show lastCorner D (pushedOver x') a =
        D.ofEq (point_eq (pushedOver x') a h) from dif_pos h]
      have e : D.obj = objAt x'.1 a := point_eq x' a h
      refine ⟨(Sub.ofEq_obj (point_eq (pushedOver x') a h) D).trans e,
        (Sub.ofEq_hom_heq (point_eq (pushedOver x') a h) D).trans ?_⟩
      rw [show outArrow (w := partVertex D) D.hom x' a = Out.ofEq e ⟨point v, D.hom⟩ from dif_pos h]
      exact (Out.ofEq_hom_heq e ⟨point v, D.hom⟩).symm
    · rw [show lastCorner D (pushedOver x') a = Sub.refl _ from dif_neg h]
      have e : outArrow (w := partVertex D) D.hom x' a =
          ⟨_, (eId SSet.{0} (objAt x'.1 a)).app (op ⦋0⦌) PUnit.unit⟩ := dif_neg h
      refine ⟨congrArg Out.obj e, ?_⟩
      show (eId SSet.{0} (outArrow (w := partVertex D) D.hom x' a).obj).app (op ⦋0⦌) PUnit.unit ≍ _
      rw [e]
  exact Sub.exists_eq _ _ he.1 he.2

/-- A composed simplex lands in the part. -/
theorem pushedOver_mem : pushedOver x' ∈ (landing D).obj m := by
  intro z w e hw hz L p
  obtain ⟨_, ew⟩ := lastCorner_pushedOver x' w
  rw [← (show lastCorner D (pushedOver x') w = D.ofEq e from dif_pos hw), ← ew]
  have hobj : objAt (pushedOver x').1 z = objAt x'.1 z := congrArg Out.obj (dif_neg hz)
  refine ⟨cast (congrArg (fun A ↦ (A ⟶[SSet.{0}] objAt x'.1 w).obj L) hobj.symm)
    ((x'.1.map z w).app L p), eq_of_heq ?_⟩
  refine HEq.trans ?_ ((constAt_outArrow_comp (w := partVertex D) D.hom x' hz _).symm.trans
    (heq_of_eq (isPushed_map (w := partVertex D) D.hom x' p).1)).symm
  have aux : ∀ {A A' : C} (e : A = A') (f : (A ⟶[SSet.{0}] objAt x'.1 w).obj L)
      (f' : (A' ⟶[SSet.{0}] objAt x'.1 w).obj L), f ≍ f' →
      compAt f (constAt (outArrow (w := partVertex D) D.hom x' w).hom L) ≍
        compAt f' (constAt (outArrow (w := partVertex D) D.hom x' w).hom L) := by
    rintro A _ rfl f f' hf
    rw [eq_of_heq hf]
  exact aux hobj _ _ (cast_heq _ _)

/-- Factoring a composed simplex gives it back. -/
theorem toPart_pushedOver :
    (toPart D).app m ⟨pushedOver x', pushedOver_mem x'⟩ = x' := by
  refine Subtype.ext ?_
  obtain ⟨h, e⟩ := eq_lift (σ := (pushedOver x').1) x'.1
    (fun a ↦ (outArrow (w := partVertex D) D.hom x' a).hom)
    (fun a ↦ (lastCorner_pushedOver x' a).1)
    fun a b L p ↦ (isPushed_map (w := partVertex D) D.hom x' p).1.symm
  refine (e.trans ?_).symm
  exact lift_congr rfl (fun a ↦ heq_of_eq (lastCorner_pushedOver x' a).2) _ _

/-- Composing a factored simplex gives it back. -/
theorem pushed_toPart (x : (landing D : SSet.{u}).obj m) :
    pushed (w := partVertex D) D.hom ((toPart D).app m x) = x.1.1 := by
  let x' := (toPart D).app m x
  refine eq_pushed D.hom x' (fun a ↦ ⟨objAt x.1.1 a, (lastCorner D x.1 a).hom⟩) (fun a ↦ ?_)
    (fun _ ↦ rfl) fun a b L p ↦ ⟨_, HEq.rfl, ((lifts_lastCorner x.2).map_comp_hom p).symm⟩
  by_cases h : a.as.down = Fin.last _
  · refine (dif_pos h : outArrow D.hom x' a = _).trans ?_
    exact Out.ofEq_eq _ (point_eq x.1 a h)
      ((congr_arg_heq Sub.hom (dif_pos h : lastCorner D x.1 a = _)).trans (Sub.ofEq_hom_heq _ _))
  · exact (dif_neg h : outArrow D.hom x' a = _).trans
      (Sub.out_eq_of_eq_refl (lastCorner D x.1 a) (dif_neg h))

/-- The simplices landing in a part are the slice over the part. -/
theorem isIso_toPart (D : Sub (point v)) : IsIso (toPart D) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro m
  rw [isIso_iff_bijective]
  refine ⟨fun x y h ↦ Subtype.ext (Subtype.ext ?_),
    fun x' ↦ ⟨⟨pushedOver x', pushedOver_mem x'⟩, toPart_pushedOver x'⟩⟩
  exact (pushed_toPart x).symm.trans ((congrArg (pushed (w := partVertex D) D.hom) h).trans
      (pushed_toPart y))

/-- A map onto the simplices landing in a part over a subcomplex of the base goes onto the simplices
of the slice over the part over that subcomplex. -/
theorem range_comp_toPart {D : Sub (point v)}
    (P : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).Subcomplex) {K : SSet.{u}}
    (k : K ⟶ (landing D : SSet.{u}))
    (hk : Subfunctor.range (k ≫ (landing D).ι) =
      landing D ⊓ P.preimage (SSet.overVertex.forget v)) :
    Subfunctor.range (k ≫ toPart D) = P.preimage (SSet.overVertex.forget (partVertex D)) := by
  ext m y
  have hf : ∀ x : (landing D : SSet.{u}).obj m,
      (SSet.overVertex.forget (partVertex D)).app m ((toPart D).app m x) =
        (SSet.overVertex.forget v).app m x.1 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (toPart_comp_forget D) m)
  constructor
  · rintro ⟨x, rfl⟩
    exact (congrArg (· ∈ P.obj m) (hf (k.app m x))).mpr ((hk.le m ⟨x, rfl⟩).2)
  · intro hy
    have := isIso_toPart D
    let x := (inv (toPart D)).app m y
    have hx : (toPart D).app m x = y :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id (toPart D)) m) y
    obtain ⟨z, hz⟩ := hk.ge m ⟨x.2,
      (congrArg (· ∈ P.obj m) ((congrArg _ hx).symm.trans (hf x))).mp hy⟩
    exact ⟨z, (congrArg ((toPart D).app m) (Subtype.ext hz)).trans hx⟩

end Canon.coherentNerve
