/-
The standard completion of `U_t(sl_N)` from a ribbon element.
-/
import Canon.Lemmas.FurtherTheory.RibbonCompletion.SlNSeparation
import Canon.Lemmas.QuantumGroup.QuantumDModule.LOperators

/-!
# The standard completion of `U_t(sl_N)` from a ribbon element

The modules of type 1 with their L-operators satisfy every axiom of a universal R-matrix in a
completion. So a natural central family `ν` with `Δ(ν) R₂₁ R = ν ⊗ ν`, `S ν = ν` and the value
`q ^ (-N (x, x + 2ρ))` on highest weight vectors gives a standard ribbon structure.

## Main results

* `SlN.isTypeOne_trivial`, `SlN.isTypeOne_tensor`, `SlN.isTypeOne_dual`, `SlN.isTypeOne_prod`,
  `SlN.isTypeOne_of_injective`: the closure of the class.
* `SlN.exists_isStandard_of_ribbon`: the standard structure of a ribbon element.
-/

universe u

open TensorProduct

namespace QuantumGroup

namespace SlN

variable {k : Type u} [Field k] {m : ℕ} {q : kˣ} (hgen : ∀ r : ℕ, 0 < r → q ^ r ≠ 1)
include hgen

/-- The trivial module is of type 1. -/
theorem isTypeOne_trivial : IsTypeOne m q (Hopf.FDRep.trivial k (Algebra m (q ^ (m + 1)))) :=
  (isTypeOne_iff _).mpr (Uq.isTypeOne_trivialRep (isTorusForm_torusForm hgen))

/-- Tensor products of modules of type 1 are of type 1. -/
theorem isTypeOne_tensor {V W : Hopf.FDRep k (Algebra m (q ^ (m + 1)))} (hV : IsTypeOne m q V)
    (hW : IsTypeOne m q W) : IsTypeOne m q (V.tensor W) :=
  (isTypeOne_iff _).mpr
    (((isTypeOne_iff V).mp hV).tensor (isTorusForm_torusForm hgen) ((isTypeOne_iff W).mp hW))

/-- Duals of modules of type 1 are of type 1. -/
theorem isTypeOne_dual {V : Hopf.FDRep k (Algebra m (q ^ (m + 1)))} (hV : IsTypeOne m q V) :
    IsTypeOne m q V.dual :=
  (isTypeOne_iff _).mpr (((isTypeOne_iff V).mp hV).dual (isTorusForm_torusForm hgen))

omit hgen in
/-- Direct sums of modules of type 1 are of type 1. -/
theorem isTypeOne_prod {V W : Hopf.FDRep k (Algebra m (q ^ (m + 1)))} (hV : IsTypeOne m q V)
    (hW : IsTypeOne m q W) : IsTypeOne m q ⟨V.V × W.V, Hopf.prodRep V.ρ W.ρ⟩ :=
  (isTypeOne_iff _).mpr (((isTypeOne_iff V).mp hV).prod ((isTypeOne_iff W).mp hW))

/-- Submodules of modules of type 1 are of type 1. -/
theorem isTypeOne_of_injective {V W : Hopf.FDRep k (Algebra m (q ^ (m + 1)))} {f : V.V →ₗ[k] W.V}
    (hf : Hopf.IsRepHom V.ρ W.ρ f) (hinj : Function.Injective f) (hW : IsTypeOne m q W) :
    IsTypeOne m q V :=
  (isTypeOne_iff V).mpr
    (Uq.IsTypeOne.of_injective (isTorusForm_torusForm hgen) hf hinj ((isTypeOne_iff W).mp hW))

open Hopf in
/-- A ribbon element for the L-operators of the modules of type 1, with the standard value on
highest weight vectors, gives a standard ribbon structure with L-operators. -/
theorem exists_isStandard_of_ribbon
    (ν : ∀ W : FDRep k (Algebra m (q ^ (m + 1))), IsTypeOne m q W → (Module.End k W.V)ˣ)
    (hrep : ∀ V (hV : IsTypeOne m q V), IsRepHom V.ρ V.ρ (ν V hV : Module.End k V.V))
    (hnat : ∀ V W (hV : IsTypeOne m q V) (hW : IsTypeOne m q W) (f : V.V →ₗ[k] W.V),
      IsRepHom V.ρ W.ρ f →
        f ∘ₗ (ν V hV : Module.End k V.V) = (ν W hW : Module.End k W.V) ∘ₗ f)
    (htensor : ∀ V W (hV : IsTypeOne m q V) (hW : IsTypeOne m q W),
      (ν (V.tensor W) (isTypeOne_tensor hgen hV hW) : Module.End k (V.V ⊗[k] W.V)) *
          ((TensorProduct.comm k W.V V.V).conj (actOn k W.V (Algebra m (q ^ (m + 1))) V.ρ
              (lPlusUnit hgen hW : Module.End k W.V ⊗[k] Algebra m (q ^ (m + 1)))) *
            actOn k V.V (Algebra m (q ^ (m + 1))) W.ρ
              (lPlusUnit hgen hV : Module.End k V.V ⊗[k] Algebra m (q ^ (m + 1)))) =
        TensorProduct.map (ν V hV : Module.End k V.V) (ν W hW : Module.End k W.V))
    (hdual : ∀ V (hV : IsTypeOne m q V),
      (ν V.dual (isTypeOne_dual hgen hV) : Module.End k (Module.Dual k V.V)) =
        (ν V hV : Module.End k V.V).dualMap)
    (hval : ∀ W (hW : IsTypeOne m q W) (x : Fin m → ℤ) (v : W.V), IsHighestVector m q W x v →
      (ν W hW : Module.End k W.V) v = ((q ^ (-form m x (fun i => x i + 2)) : kˣ) : k) • v) :
    ∃ 𝓡 : RibbonCompletion k (Algebra m (q ^ (m + 1))),
      Nonempty 𝓡.LOperators ∧ IsStandard m q 𝓡 := by
  have hC := CartanDatum.isFiniteType_typeA m
  have hq := pow_ne_one (m := m) hgen
  have hχ := isTorusForm_torusForm (m := m) hgen
  have hswap : ∀ V W (hV : IsTypeOne m q V) (hW : IsTypeOne m q W),
      actOn k V.V (Algebra m (q ^ (m + 1))) W.ρ
          (lPlusUnit hgen hV : Module.End k V.V ⊗[k] Algebra m (q ^ (m + 1))) =
        (TensorProduct.comm k W.V V.V).conj (actOn k W.V (Algebra m (q ^ (m + 1))) V.ρ
          (lMinusUnit hgen hW : Module.End k W.V ⊗[k] Algebra m (q ^ (m + 1)))) := fun V W hV hW =>
    Uq.lPlusOp_act_eq_conj_lMinusOp_act hC hq hχ ((isTypeOne_iff V).mp hV) ((isTypeOne_iff W).mp hW)
  let 𝓡 : RibbonCompletion k (Algebra m (q ^ (m + 1))) :=
    { category := IsTypeOne m q
      trivial_mem := isTypeOne_trivial hgen
      tensor_mem := fun _ _ hV hW => isTypeOne_tensor hgen hV hW
      dual_mem := fun _ hV => isTypeOne_dual hgen hV
      prod_mem := fun _ _ hV hW => isTypeOne_prod hV hW
      sub_mem := fun _ _ _ hf hinj hW => isTypeOne_of_injective hgen hf hinj hW
      rMatrix := fun V W hV _ =>
        Units.map (actOn k V.V (Algebra m (q ^ (m + 1))) W.ρ).toMonoidHom (lPlusUnit hgen hV)
      ribbon := ν
      rMatrix_natural := fun V W V' W' hV hW hV' hW' f g hf hg =>
        RibbonCompletion.map_comp_actOn hg (Uq.lPlusOp_natural hC hq hχ _ _ hf)
      rMatrix_comul := fun V W hV hW x =>
        RibbonCompletion.actOn_mul_tensorRep (Uq.lPlusOp_mul_comul hC hq hχ _ x) W
      rMatrix_tensor_left := fun V V' W hV hV' hW =>
        RibbonCompletion.actOn_eq_of_firstLeg_mul_secondLeg (Uq.lPlusOp_tensor hC hq hχ _ _) W
      rMatrix_tensor_right := fun V W W' hV hW hW' =>
        RibbonCompletion.actOn_tensor_of_comul (Uq.comul_lPlusOp hC hq hχ _) W W'
      ribbon_isRepHom := hrep
      ribbon_natural := hnat
      ribbon_tensor := htensor
      ribbon_dual := hdual }
  have hsep : 𝓡.HasEnoughModules := fun x hx =>
    FurtherTheory.RibbonCompletion.eq_zero_of_forall_isTypeOne_slN hgen hx
  refine ⟨𝓡, ⟨Supplements.lOperatorsOfActing hsep (fun _ hV => lPlusUnit hgen hV)
      (fun _ hV => lMinusUnit hgen hV) (fun _ _ _ _ => rfl) fun V W hV hW => ?_⟩,
    fun W => Iff.rfl, fun V W hV hW v w => ⟨fun x hv => ?_, fun y hw => ?_⟩, hval⟩
  · refine Eq.trans ?_ (congrArg (TensorProduct.comm k W.V V.V).conj (hswap W V hW hV)).symm
    exact TensorProduct.ext' fun v w => by simp [LinearEquiv.conj_apply]
  · refine (RibbonCompletion.actOn_apply_tmul W.ρ _ v w).trans ?_
    rw [rTensor_applyₗ_lPlusUnit hgen hV hv.1 hv.2]
    rfl
  · refine (LinearMap.congr_fun (hswap V W hV hW) (v ⊗ₜ[k] w)).trans ?_
    refine (congrArg (TensorProduct.comm k W.V V.V)
      (RibbonCompletion.actOn_apply_tmul V.ρ _ w v)).trans ?_
    rw [rTensor_applyₗ_lMinusUnit hgen hW hw.1 hw.2]
    rfl

end SlN

end QuantumGroup
