/-
The other ribbon elements of `U_t(sl_N)`: the standard one times a sign on the weights.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.SlNLOperators
import Canon.Lemmas.QuantumGroup.QuantumDModule.RibbonBasics

/-!
# The ribbon element times a sign of the weights

Let `s` be a character of the weight lattice with values `±1` that is trivial on the roots. On
every module of type 1 it gives an operator, multiplication by `s x` on the vectors of weight `x`,
which is natural, central, group-like and self-dual. The ribbon element times this operator is
again a ribbon element for the same universal R-matrix.

## Main results

* `QuantumGroup.SlN.exists_ribbon_mul_sign`: the twisted ribbon structure.
-/

universe u

open TensorProduct

noncomputable section

namespace Hopf.RibbonCompletion

variable {k : Type u} {U : Type*} [Field k] [Ring U] [HopfAlgebra k U]

/-- A natural, central, group-like and self-dual operator on the modules of the class changes the
ribbon element of a ribbon structure into another one with the same R-matrix. -/
theorem exists_ribbon_mul (𝓡 : RibbonCompletion k U)
    (ε : ∀ W, 𝓡.category W → (Module.End k W.V)ˣ)
    (hrep : ∀ V hV, IsRepHom V.ρ V.ρ (ε V hV).val)
    (hnat : ∀ V W (hV : 𝓡.category V) (hW : 𝓡.category W) (f : V.V →ₗ[k] W.V),
      IsRepHom V.ρ W.ρ f → f ∘ₗ (ε V hV).val = (ε W hW).val ∘ₗ f)
    (hten : ∀ V W (hV : 𝓡.category V) (hW : 𝓡.category W),
      ((ε _ (𝓡.tensor_mem V W hV hW)).val : Module.End k (V.V ⊗[k] W.V)) =
        TensorProduct.map (ε V hV).val (ε W hW).val)
    (hdual : ∀ V (hV : 𝓡.category V),
      ((ε V.dual (𝓡.dual_mem V hV)).val : Module.End k (Module.Dual k V.V)) =
        (ε V hV).val.dualMap) :
    ∃ 𝓡' : RibbonCompletion k U, (∀ W, 𝓡'.category W ↔ 𝓡.category W) ∧
      (∀ V W (hV : 𝓡.category V) (hW : 𝓡.category W) (hV' : 𝓡'.category V) (hW' : 𝓡'.category W),
        𝓡'.rMatrix V W hV' hW' = 𝓡.rMatrix V W hV hW) ∧
      ∀ W (hW : 𝓡.category W) (hW' : 𝓡'.category W),
        𝓡'.ribbon W hW' = 𝓡.ribbon W hW * ε W hW := by
  refine ⟨{ 𝓡 with
    ribbon := fun W hW => 𝓡.ribbon W hW * ε W hW
    ribbon_isRepHom := fun V hV => (𝓡.ribbon_isRepHom V hV).comp (hrep V hV)
    ribbon_natural := fun V W hV hW f hf => by
      rw [Units.val_mul, Units.val_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.comp_assoc, 𝓡.ribbon_natural V W hV hW f hf, LinearMap.comp_assoc,
        LinearMap.comp_assoc, hnat V W hV hW f hf]
    ribbon_tensor := fun V W hV hW => by
      have hM : Commute
          ((TensorProduct.comm k W.V V.V).conj
              (𝓡.rMatrix W V hW hV : Module.End k (W.V ⊗[k] V.V)) *
            (𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)))
          (ε _ (𝓡.tensor_mem V W hV hW) : Module.End k (V.V ⊗[k] W.V)) :=
        hnat _ _ _ _ _ (𝓡.monodromy_isRepHom V W hV hW)
      rw [Units.val_mul, Units.val_mul, Units.val_mul, TensorProduct.map_mul,
        ← 𝓡.ribbon_tensor V W hV hW, ← hten V W hV hW]
      exact (mul_assoc _ _ _).trans ((congrArg _ hM.eq.symm).trans (mul_assoc _ _ _).symm)
    ribbon_dual := fun V hV => by
      have hc : Commute (𝓡.ribbon _ (𝓡.dual_mem V hV)).val (ε _ (𝓡.dual_mem V hV)).val :=
        hnat _ _ _ _ _ (𝓡.ribbon_isRepHom _ _)
      rw [Units.val_mul, Units.val_mul, hc.eq, hdual V hV]
      refine (congrArg _ (𝓡.ribbon_dual V hV)).trans ?_
      exact LinearMap.dualMap_comp_dualMap _ _ }, fun W => Iff.rfl,
    fun V W hV hW hV' hW' => rfl, fun W hW hW' => rfl⟩

end Hopf.RibbonCompletion

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] [DecidableEq Λ] {k : Type*} [Field k]
  {C : CartanDatum I} {q : kˣ} {R : LatticeDatum C Λ} {χ : Λ → Λ → kˣ}
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {π : Uq k q R →ₐ[k] Module.End k V} {σ : Uq k q R →ₐ[k] Module.End k W}
  (hχ : IsTorusForm q R χ) (s : Λ → kˣ)

/-- The operator that multiplies the vectors of weight `x` by `s x`. -/
def weightSign (hπ : IsTypeOne χ π) : Module.End k V :=
  (hπ.isInternal hχ).lsum fun y => (s y : k) • (torusWeightSpace χ π y).subtype

/-- The value on a weight vector. -/
theorem weightSign_apply_of_mem (hπ : IsTypeOne χ π) {y : Λ} {v : V}
    (hv : v ∈ torusWeightSpace χ π y) : weightSign hχ s hπ v = (s y : k) • v := by
  rw [weightSign, DirectSum.IsInternal.lsum_apply_of_mem _ _ hv]
  rfl

/-- It commutes with every map that preserves the weights. -/
theorem weightSign_comp (hπ : IsTypeOne χ π) (hσ : IsTypeOne χ σ) {f : V →ₗ[k] W}
    (hf : Hopf.IsRepHom π σ f) :
    f ∘ₗ weightSign hχ s hπ = weightSign hχ s hσ ∘ₗ f :=
  (hπ.isInternal hχ).linearMap_ext fun y v hv => by
    simp only [LinearMap.comp_apply, weightSign_apply_of_mem hχ s hπ hv,
      weightSign_apply_of_mem hχ s hσ (map_mem_torusWeightSpace hf hv), map_smul]

/-- It is an involution when `s x * s x = 1`. -/
theorem weightSign_mul_self (hs : ∀ x, s x * s x = 1) (hπ : IsTypeOne χ π) :
    weightSign hχ s hπ * weightSign hχ s hπ = 1 :=
  (hπ.isInternal hχ).linearMap_ext fun y v hv => by
    rw [Module.End.mul_apply, weightSign_apply_of_mem hχ s hπ hv, map_smul,
      weightSign_apply_of_mem hχ s hπ hv, smul_smul, ← Units.val_mul, hs, Units.val_one, one_smul,
      Module.End.one_apply]

/-- It is central when `s` is additive and trivial on the roots. -/
theorem isRepHom_weightSign (hadd : ∀ x y, s (x + y) = s x * s y) (hroot : ∀ i, s (R.root i) = 1)
    (hπ : IsTypeOne χ π) : Hopf.IsRepHom π π (weightSign hχ s hπ) := by
  refine Hopf.isRepHom_of_adjoin_eq_top adjoin_generators fun a ha => ?_
  refine (hπ.isInternal hχ).linearMap_ext fun y v hv => ?_
  simp only [LinearMap.comp_apply, weightSign_apply_of_mem hχ s hπ hv, map_smul]
  rcases ha with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩
  · rw [weightSign_apply_of_mem hχ s hπ (E_mem_torusWeightSpace hχ i hv), hadd, hroot, mul_one]
  · rw [weightSign_apply_of_mem hχ s hπ (F_mem_torusWeightSpace hχ i hv)]
    have h := hadd (y - R.root i) (R.root i)
    rw [sub_add_cancel, hroot, mul_one] at h
    rw [h]
  · rw [K_apply_of_mem hv, map_smul, weightSign_apply_of_mem hχ s hπ hv, smul_comm]

omit [DecidableEq Λ] in
/-- On a tensor product the sign operator is the tensor product of the sign operators of the
factors. -/
theorem sign_tensor (hadd : ∀ x y, s (x + y) = s x * s y) (hπ : IsTypeOne χ π)
    (hσ : IsTypeOne χ σ) (hχ : IsTorusForm q R χ) {a : Module.End k V} {b : Module.End k W}
    {c : Module.End k (V ⊗[k] W)}
    (ha : ∀ x v, v ∈ torusWeightSpace χ π x → a v = (s x : k) • v)
    (hb : ∀ x v, v ∈ torusWeightSpace χ σ x → b v = (s x : k) • v)
    (hc : ∀ x v, v ∈ torusWeightSpace χ (Hopf.tensorRep π σ) x → c v = (s x : k) • v) :
    c = TensorProduct.map a b := by
  refine TensorProduct.ext' fun v w => ?_
  rw [TensorProduct.map_tmul]
  have hv : v ∈ ⨆ x, torusWeightSpace χ π x := hπ ▸ trivial
  induction hv using Submodule.iSup_induction' with
  | mem x v hv =>
    have hw : w ∈ ⨆ y, torusWeightSpace χ σ y := hσ ▸ trivial
    induction hw using Submodule.iSup_induction' with
    | mem y w hw =>
      rw [hc _ _ (tmul_mem_torusWeightSpace hχ hv hw), ha _ _ hv, hb _ _ hw, hadd,
        TensorProduct.smul_tmul_smul, Units.val_mul]
    | zero => simp
    | add a b _ _ ha hb => simp [TensorProduct.tmul_add, map_add, ha, hb]
  | zero => simp
  | add a b _ _ ha hb => simp [TensorProduct.add_tmul, map_add, ha, hb]

/-- On the dual module the sign operator is the transpose when `s (-x) = s x`. -/
theorem sign_dual [FiniteDimensional k V] (hneg : ∀ x, s (-x) = s x) (hπ : IsTypeOne χ π)
    (hχ : IsTorusForm q R χ) {a : Module.End k V} {c : Module.End k (Module.Dual k V)}
    (ha : ∀ x v, v ∈ torusWeightSpace χ π x → a v = (s x : k) • v)
    (hc : ∀ x v, v ∈ torusWeightSpace χ (Hopf.dualRep π) x → c v = (s x : k) • v) :
    c = a.dualMap := by
  refine ((hπ.dual hχ).isInternal hχ).linearMap_ext fun z φ hφ => ?_
  rw [hc _ _ hφ]
  refine (hπ.isInternal hχ).linearMap_ext fun y v hv => ?_
  rw [LinearMap.dualMap_apply, ha _ _ hv, map_smul,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  by_cases h0 : φ v = 0
  · rw [h0, mul_zero, mul_zero]
  · have hz : z = -y := hχ.separating _ _ fun μ => by
      have h := LinearMap.congr_fun (K_apply_of_mem hφ μ) v
      rw [Hopf.dualRep_apply_apply, antipode_apply, antipode_K, MulOpposite.unop_op,
        K_apply_of_mem hv, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at h
      rw [hχ.neg_right, ← hχ.neg_left]
      exact (Units.ext (mul_right_cancel₀ h0 h)).symm
    rw [hz, hneg]

set_option maxHeartbeats 1000000 in
/-- In a ribbon structure on modules of type one the ribbon element may be multiplied by a sign
of the weights that is trivial on the roots. -/
theorem exists_ribbon_mul_weightSign (hχ : IsTorusForm q R χ)
    (𝓡 : Hopf.RibbonCompletion k (Uq k q R))
    (typ : ∀ W, 𝓡.category W → IsTypeOne χ W.ρ) (s : Λ → kˣ)
    (hadd : ∀ x y, s (x + y) = s x * s y) (hroot : ∀ i, s (R.root i) = 1)
    (hneg : ∀ x, s (-x) = s x) :
    ∃ 𝓡' : Hopf.RibbonCompletion k (Uq k q R),
      (∀ W, 𝓡'.category W ↔ 𝓡.category W) ∧
      (∀ V W (hV : 𝓡.category V) (hW : 𝓡.category W) (hV' : 𝓡'.category V) (hW' : 𝓡'.category W),
        𝓡'.rMatrix V W hV' hW' = 𝓡.rMatrix V W hV hW) ∧
      ∀ W (hW : 𝓡.category W) (hW' : 𝓡'.category W) (x : Λ) (v : W.V),
        v ∈ torusWeightSpace χ W.ρ x → (𝓡'.ribbon W hW' : Module.End k W.V) v =
          (s x : k) • (𝓡.ribbon W hW : Module.End k W.V) v := by
  have hs : ∀ x, s x * s x = 1 := fun x => by
    have h0 := hadd 0 0
    rw [add_zero] at h0
    calc s x * s x = s x * s (-x) := by rw [hneg]
      _ = s 0 := by rw [← hadd, add_neg_cancel]
      _ = 1 := left_eq_mul.mp h0
  obtain ⟨ε, hε, hrep, hnat⟩ : ∃ ε : ∀ W, 𝓡.category W → (Module.End k W.V)ˣ,
      (∀ W hW (x : Λ) (v : W.V), v ∈ torusWeightSpace χ W.ρ x →
        (ε W hW).val v = (s x : k) • v) ∧
      (∀ V hV, Hopf.IsRepHom V.ρ V.ρ (ε V hV).val) ∧
      ∀ V W (hV : 𝓡.category V) (hW : 𝓡.category W) (f : V.V →ₗ[k] W.V),
        Hopf.IsRepHom V.ρ W.ρ f → f ∘ₗ (ε V hV).val = (ε W hW).val ∘ₗ f :=
    ⟨fun W hW => ⟨weightSign hχ s (typ W hW), weightSign hχ s (typ W hW),
      weightSign_mul_self hχ s hs (typ W hW), weightSign_mul_self hχ s hs (typ W hW)⟩,
      fun W hW x v hv => by
        have h := weightSign_apply_of_mem hχ s (typ W hW) hv
        exact h,
      fun V hV => isRepHom_weightSign hχ s hadd hroot (typ V hV),
      fun V W hV hW f hf => weightSign_comp hχ s (typ V hV) (typ W hW) hf⟩
  obtain ⟨𝓡', hcat', hR, h'⟩ := 𝓡.exists_ribbon_mul ε hrep hnat
    (fun V W hV hW => sign_tensor s hadd (typ V hV) (typ W hW) hχ (hε V hV) (hε W hW)
      (hε (V.tensor W) (𝓡.tensor_mem V W hV hW)))
    (fun V hV => sign_dual s hneg (typ V hV) hχ (hε V hV) (hε V.dual (𝓡.dual_mem V hV)))
  refine ⟨𝓡', hcat', hR, fun W hW hW' x v hv => ?_⟩
  rw [h' W hW hW', Units.val_mul, Module.End.mul_apply, hε W hW x v hv, map_smul]

end Uq

namespace SlN

variable {k : Type u} [Field k] {m : ℕ} {q : kˣ}

/-- The ribbon element of a structure on the modules of type 1, multiplied by a sign of the
weights that is trivial on the roots, is the ribbon element of a structure with the same class and
the same R-matrix. -/
theorem exists_ribbon_mul_sign (hgen : ∀ r : ℕ, 0 < r → q ^ r ≠ 1)
    {𝓡 : Hopf.RibbonCompletion k (Algebra m (q ^ (m + 1)))}
    (hcat : ∀ W, 𝓡.category W ↔ IsTypeOne m q W) (s : (Fin m → ℤ) → kˣ)
    (hadd : ∀ x y, s (x + y) = s x * s y)
    (hroot : ∀ i, s ((CartanDatum.typeA m).weightDatum.root i) = 1) (hneg : ∀ x, s (-x) = s x) :
    ∃ 𝓡' : Hopf.RibbonCompletion k (Algebra m (q ^ (m + 1))),
      (∀ W, 𝓡'.category W ↔ 𝓡.category W) ∧
      (∀ V W (hV : 𝓡.category V) (hW : 𝓡.category W) (hV' : 𝓡'.category V) (hW' : 𝓡'.category W),
        𝓡'.rMatrix V W hV' hW' = 𝓡.rMatrix V W hV hW) ∧
      ∀ W (hW : 𝓡.category W) (hW' : 𝓡'.category W) (x : Fin m → ℤ) (v : W.V),
        IsWeightVector m q W x v → (𝓡'.ribbon W hW' : Module.End k W.V) v =
          (s x : k) • (𝓡.ribbon W hW : Module.End k W.V) v := by
  classical
  obtain ⟨𝓡', hcat', hR, h'⟩ := Uq.exists_ribbon_mul_weightSign (isTorusForm_torusForm hgen) 𝓡
    (fun W hW => (isTypeOne_iff W).mp ((hcat W).mp hW)) s hadd hroot hneg
  exact ⟨𝓡', hcat', hR, fun W hW hW' x v hv => h' W hW hW' x v ((isWeightVector_iff W x v).mp hv)⟩

end SlN

end QuantumGroup

end
