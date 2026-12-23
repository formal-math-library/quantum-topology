import Canon.Other.Proofs.HopfAlgebra.ModuleCategory.Semisimple
import Canon.Other.Proofs.Lemmas.Algebra.IrreducibleSurjective
import Canon.Other.Proofs.Lemmas.HopfAlgebra.Involutory.Modules

/-!
# Simple modules separate a semisimple Hopf algebra

Over an algebraically closed field the actions on the simple modules, one of each class, are
jointly onto, so their traces are linearly independent; an element of a semisimple algebra acting
as zero on all simple modules is zero.

## Main results

* `Canon.FinDimModule.surjective_action_simpleClass`
* `Canon.FinDimModule.linearIndependent_trace_simpleClass`
* `Canon.FinDimModule.eq_zero_of_forall_action_eq_zero`
-/

noncomputable section

open CategoryTheory

namespace Canon.FinDimModule

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]

/-- A simple object is an irreducible representation. -/
theorem isIrreducible_action (X : FinDimModule k H) [Simple X] :
    Representation.IsIrreducible (X.action : H →* Module.End k X) := by
  have := InvolutoryHopf.isSimpleModule_of_simple X
  have := IsSimpleModule.nontrivial H X
  have hnt : Nontrivial (Subrepresentation (X.action : H →* Module.End k X)) :=
    ⟨⊥, ⊤, fun e => bot_ne_top (α := Submodule k X)
      (congrArg Subrepresentation.toSubmodule e :)⟩
  refine ⟨fun S => ?_⟩
  let W : Submodule H X :=
    { S.toSubmodule.toAddSubmonoid with
      smul_mem' := fun h x hx => S.apply_mem_toSubmodule h hx }
  rcases eq_bot_or_eq_top W with e | e
  · exact Or.inl (Subrepresentation.toSubmodule_injective
      (SetLike.ext' (congrArg (fun T : Submodule H X => (T : Set X)) e :)))
  · exact Or.inr (Subrepresentation.toSubmodule_injective
      (SetLike.ext' (congrArg (fun T : Submodule H X => (T : Set X)) e :)))

/-- An equivalence of the representations is an isomorphism of the modules. -/
theorem isEmpty_equiv {X Y : FinDimModule k H} (h : IsEmpty (X ≅ Y)) :
    IsEmpty (Representation.Equiv (X.action : H →* Module.End k X)
      (Y.action : H →* Module.End k Y)) :=
  ⟨fun e => h.false (isoMk e.toLinearEquiv.toFGModuleCatIso
      fun a => e.toIntertwiningMap.isIntertwining' a)⟩

variable [IsAlgClosed k]

/-- The actions on simple modules, one of each class, are jointly onto. -/
theorem surjective_action_simpleClass [Fintype (SimpleClass (FinDimModule k H))] :
    Function.Surjective fun (a : H) (s : SimpleClass (FinDimModule k H)) => s.rep.action a :=
  surjective_pi_of_pairwise_not_equiv (fun s => s.rep.action) (fun s => isIrreducible_action s.rep)
    fun _ _ hne => isEmpty_equiv ⟨fun e => hne (SimpleClass.eq_of_iso e)⟩

/-- The traces in the simple modules, one of each class, are linearly independent. -/
theorem linearIndependent_trace_simpleClass [Fintype (SimpleClass (FinDimModule k H))] :
    LinearIndependent k fun s : SimpleClass (FinDimModule k H) =>
      LinearMap.trace k s.rep ∘ₗ s.rep.action.toLinearMap := by
  classical
  refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
  have := InvolutoryHopf.isSimpleModule_of_simple i.rep
  have := IsSimpleModule.nontrivial H i.rep
  let b := Module.finBasis k i.rep
  have hb : 0 < Module.finrank k i.rep := Module.finrank_pos
  obtain ⟨a, ha⟩ := surjective_action_simpleClass (k := k) (H := H)
    (Pi.single i ((b.coord ⟨0, hb⟩).smulRight (b ⟨0, hb⟩)))
  have h := LinearMap.congr_fun hc a
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, LinearMap.zero_apply, smul_eq_mul] at h
  have hi : i.rep.action a = _ := (congrFun ha i).trans (Pi.single_eq_same i _)
  rw [Finset.sum_eq_single i (fun j _ hj => ?_) (fun h' => absurd (Finset.mem_univ i) h'),
    hi] at h
  · simpa [LinearMap.trace_smulRight] using h
  · have hz : j.rep.action a = 0 := (congrFun ha j).trans (Pi.single_eq_of_ne hj _)
    rw [hz, map_zero, mul_zero]

omit [IsAlgClosed k] in
/-- An element of a semisimple algebra that is zero on all simple modules is zero. -/
theorem eq_zero_of_forall_action_eq_zero [FiniteDimensional k H] [IsSemisimpleRing H] {z : H}
    (hz : ∀ s : SimpleClass (FinDimModule k H), s.rep.action z = 0) : z = 0 := by
  have hsimple : ∀ X : FinDimModule k H, Simple X → ∀ x : X, X.action z x = 0 := fun X _ x => by
    obtain ⟨e⟩ := SimpleClass.rep_mk X
    have h : X.action z x = e.hom.hom.hom.hom
        ((SimpleClass.mk X).rep.action z (e.inv.hom.hom.hom x)) := by
      refine Eq.trans ?_ (comm_apply e.hom z _).symm
      exact congrArg _ (congrArg (fun m : X ⟶ X => m.hom.hom.hom x) e.inv_hom_id).symm
    rw [h, hz]
    exact map_zero _
  let X := InvolutoryHopf.regular k H
  suffices h : ∀ x : X, z • x = 0 by
    have := h (InvolutoryHopf.toRegular k H 1)
    change X.action z _ = 0 at this
    rw [InvolutoryHopf.regular_action, mul_one] at this
    exact (InvolutoryHopf.toRegular k H).map_eq_zero_iff.1 this
  intro x
  have hx : x ∈ (⊤ : Submodule H X) := trivial
  rw [← IsSemisimpleModule.sSup_simples_eq_top H X, sSup_eq_iSup'] at hx
  refine Submodule.iSup_induction _
      (motive := fun y => z • y = 0) hx (fun S y hy => ?_) (smul_zero z)
    fun y w hy hw => by rw [smul_add, hy, hw, add_zero]
  have : IsSimpleModule H S.1 := S.2
  have hS : Simple (InvolutoryHopf.submoduleObj S.1) :=
    have := IsSimpleModule.congr (InvolutoryHopf.toSubmoduleObj S.1).symm
    InvolutoryHopf.simple_of_isSimpleModule _
  exact congrArg Subtype.val (hsimple _ hS (⟨y, hy⟩ : S.1))

end Canon.FinDimModule

end
