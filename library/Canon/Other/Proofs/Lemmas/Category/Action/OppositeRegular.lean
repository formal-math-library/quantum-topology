import Canon.Other.Proofs.Lemmas.Category.Action.BaseChange
import Canon.Other.Proofs.Lemmas.Category.Linear.Opposite
import Mathlib.CategoryTheory.Abelian.Opposite
import Mathlib.CategoryTheory.Abelian.Subobject
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# The regular action of an opposite category

The opposite of the category of finitely generated modules over the dual numbers acts on itself
left exactly, but not right exactly, in the acting object.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Opposite

namespace Canon.ModuleActions

section LocallyFinite

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]

/-- The opposite of a locally finite category is locally finite. -/
theorem isLocallyFinite_opposite [IsLocallyFinite k C] :
    letI := linearOpposite k C
    IsLocallyFinite k Cᵒᵖ := by
  let := linearOpposite k C
  refine ⟨fun X Y => ?_, fun X => ?_⟩
  · have := IsLocallyFinite.finiteDimensional_hom (k := k) Y.unop X.unop
    exact Module.Finite.equiv
      ({ toFun := fun f => f.op
         invFun := fun f => f.unop
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : (Y.unop ⟶ X.unop) ≃ₗ[k] (X ⟶ Y))
  · obtain ⟨hA, hN⟩ := IsLocallyFinite.hasFiniteLength (k := k) X.unop
    let e := (Abelian.subobjectIsoSubobjectOp X.unop).symm
    refine ⟨(isArtinianObject_iff_not_strictAnti _).2 fun f hf => ?_,
      (isNoetherianObject_iff_not_strictMono _).2 fun f hf => ?_⟩
    · exact not_strictMono_of_isNoetherianObject (fun n => e (OrderDual.toDual (f n)))
        fun _ _ h => e.strictMono (OrderDual.toDual_lt_toDual.2 (hf h))
    · exact (isArtinianObject_iff_not_strictAnti X.unop).1 hA
        (fun n => e (OrderDual.toDual (f n)))
        fun _ _ h => e.strictMono (OrderDual.toDual_lt_toDual.2 (hf h))

end LocallyFinite

section DualNumber

variable (k : Type u) [Field k]

open scoped ModuleCat

/-- The regular action of the opposite of the modules over the dual numbers is left exact in the
acting object. -/
theorem preservesFiniteLimits_oppositeRegular (m : (FGModuleCat.{u} (DualNumber k))ᵒᵖ) :
    PreservesFiniteLimits (actionRight (FGModuleCat.{u} (DualNumber k))ᵒᵖ m) := by
  have := isNoetherianRing_dualNumber k
  have : PreservesFiniteLimits (tensorRight m.unop).op := preservesFiniteLimits_op _
  exact preservesFiniteLimits_of_natIso
    (NatIso.ofComponents (fun c => Iso.refl _) :
      (tensorRight m.unop).op ≅ actionRight (FGModuleCat.{u} (DualNumber k))ᵒᵖ m)

/-- The residue module of the dual numbers. -/
noncomputable abbrev residue : FGModuleCat.{u} (DualNumber k) :=
  FGModuleCat.of (DualNumber k) (DualNumber k ⧸ Ideal.span {(DualNumber.eps : DualNumber k)})

open TensorProduct in
/-- Tensoring with the residue module is not left exact, so the regular action of the opposite
category is not right exact. -/
theorem not_preservesFiniteColimits_oppositeRegular :
    haveI := isNoetherianRing_dualNumber k
    ¬ PreservesFiniteColimits
      (actionRight (FGModuleCat.{u} (DualNumber k))ᵒᵖ (op (residue k))) := by
  have := isNoetherianRing_dualNumber k
  intro h
  let T := tensorRight (residue k)
  have : PreservesFiniteColimits T.op := preservesFiniteColimits_of_natIso
    (NatIso.ofComponents (fun c => Iso.refl _) :
      actionRight (FGModuleCat.{u} (DualNumber k))ᵒᵖ (op (residue k)) ≅ T.op)
  have : PreservesFiniteLimits T := preservesFiniteLimits_of_op T
  let f : FGModuleCat.of (DualNumber k) (DualNumber k) ⟶
      FGModuleCat.of (DualNumber k) (DualNumber k) :=
    FGModuleCat.ofHom (LinearMap.toSpanSingleton _ _ DualNumber.eps)
  have hm : ∀ y : DualNumber k ⧸ Ideal.span {(DualNumber.eps : DualNumber k)},
      (DualNumber.eps : DualNumber k) • y = 0 := by
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)))
  have key : ∀ {W : FGModuleCat.{u} (DualNumber k)}
      (g : W ⟶ FGModuleCat.of (DualNumber k) (DualNumber k)),
      (∀ x, ∃ c : DualNumber k, (g.hom.hom x : DualNumber k) = c * DualNumber.eps) →
        T.map g = 0 := by
    intro W g hg
    refine ObjectProperty.hom_ext _ (ModuleCat.MonoidalCategory.tensor_ext
      fun (x : W.obj) (y : (residue k).obj) => ?_)
    obtain ⟨c, hc⟩ := hg x
    change (g.hom.hom x : DualNumber k) ⊗ₜ[DualNumber k] y = 0
    rw [hc, mul_comm, ← smul_eq_mul, TensorProduct.smul_tmul, hm, TensorProduct.tmul_zero]
  have hι : T.map (kernel.ι f) = 0 := key _ fun x =>
    ⟨_, eq_smul_eps k (congrArg (fun t : kernel f ⟶ _ => t.hom.hom x) (kernel.condition f))⟩
  have hf : T.map f = 0 := key _ fun x => ⟨x, rfl⟩
  have h0 : kernel.ι (T.map f) = 0 := by
    rw [← cancel_epi (kernelComparison f T), kernelComparison_comp_ι, hι, comp_zero]
  have hz : IsZero (T.obj (FGModuleCat.of (DualNumber k) (DualNumber k))) := by
    rw [IsZero.iff_id_eq_zero, ← kernel.lift_ι (T.map f) (𝟙 _) (by rw [hf, comp_zero]), h0,
      comp_zero]
  have hu : IsZero (residue k) := hz.of_iso (λ_ (residue k)).symm
  have h1 := congrArg (fun t : residue k ⟶ residue k =>
    t.hom.hom (Ideal.Quotient.mk _ (1 : DualNumber k))) (hu.eq_of_src (𝟙 _) 0)
  have h2 : (1 : DualNumber k) ∈ Ideal.span {(DualNumber.eps : DualNumber k)} :=
    Ideal.Quotient.eq_zero_iff_mem.1 h1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h2
  exact one_ne_zero (α := k) (by simpa using (congrArg TrivSqZeroExt.fst hc).symm)

end DualNumber

end Canon.ModuleActions
