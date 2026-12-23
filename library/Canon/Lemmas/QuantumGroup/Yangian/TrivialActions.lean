/-
Modules of Yangians and quantum loop algebras on which the currents act as zero.
-/
import Canon.Lemmas.QuantumGroup.GTL.Action
import Canon.Lemmas.QuantumGroup.QuantumAffine.Trivial
import Canon.Lemmas.QuantumGroup.SmallModules
import Canon.Lemmas.QuantumGroup.Yangian.TrivialModule
import Canon.QuantumGroup.CartanSlTwo
import Canon.QuantumGroup.QuantumAffine.DrinfeldTensor
import Canon.QuantumGroup.Yangian.DrinfeldTensor
import Canon.QuantumGroup.Yangian.GautamToledanoLaredo
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.LinearAlgebra.Contraction
import Mathlib.Topology.DiscreteSubset

/-!
# Trivial actions of Yangians and quantum loop algebras

If all currents of the Yangian act as `0`, so do those of a deformed Drinfeld tensor product, and
the action of Gautam and Toledano Laredo is the augmentation, which every linear map respects.

The examples over `sl(2)` are on the modules `YangianTrivial.module n`.
-/

noncomputable section

open Filter Topology TensorProduct
open scoped ModuleCat

namespace QuantumGroup.YangianTrivial

universe v

/-- The poles of the zero series. -/
theorem poles_zero {M : Type*} [AddCommGroup M] [Module ℂ M] {c : ℕ → M} (h : ∀ n, c n = 0) :
    RationalSeries.poles c = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun a ha => ?_
  have := ha 1 fun i => by simp [funext h, LinearRecurrence.starProd, Polynomial.sum]
  simp at this

/-- The value of the zero series. -/
theorem value_zero {M : Type*} [AddCommGroup M] [Module ℂ M] {c : ℕ → M} (h : ∀ n, c n = 0)
    (u : ℂ) : RationalSeries.value c u = 0 := by
  unfold RationalSeries.value
  split <;> simp [RationalSeries.numerator, h, Polynomial.sum]

/-- Pairings with elementary tensors separate finite-dimensional tensor products. -/
theorem eq_zero_of_pairing {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] [Module.Finite ℂ V] [Module.Finite ℂ W] {z : V ⊗[ℂ] W}
    (h : ∀ φ ψ, dualDistrib ℂ V W (φ ⊗ₜ ψ) z = 0) : z = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff ℂ z).1 fun Φ => ?_
  obtain ⟨X, rfl⟩ := (dualDistribEquiv ℂ V W).surjective Φ
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul φ ψ => exact h φ ψ
  | add X Y hX hY => rw [map_add, LinearMap.add_apply, hX, hY, add_zero]

/-- The augmentation on the Cartan–Drinfeld elements. -/
def delta (n : ℕ) : ℂ :=
  if n = 0 then 1 else 0

section Loop

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

/-- The currents act as `0`, the central element as `1` and the `φ^±` by the augmentation. -/
structure IsAugmented (C : CartanDatum I) (q : ℂˣ) (G : Type*) [AddCommGroup G] [Module ℂ G]
    [Module (QuantumAffine C q) G] : Prop where
  /-- The currents. -/
  x (s : ℤˣ) (i : I) (k : ℤ) (g : G) : QuantumAffine.x C q s i k • g = 0
  /-- The central element. -/
  cHalf (g : G) : QuantumAffine.cHalf C q 1 • g = g
  /-- The Cartan–Drinfeld elements. -/
  phi (s : ℤˣ) (i : I) (n : ℕ) (g : G) :
    QuantumAffine.phi C q s i ((s : ℤ) * n) • g = delta n • g

/-- Every linear map between augmented modules is a map of modules. -/
theorem IsAugmented.comm_smul
    (hq : ∀ i, (QuantumAffine.qPow C q i : ℂ) - ((QuantumAffine.qPow C q i)⁻¹ : ℂˣ) ≠ 0)
    {T G : Type*} [AddCommGroup T] [Module ℂ T] [Module (QuantumAffine C q) T]
    [IsScalarTower ℂ (QuantumAffine C q) T] [AddCommGroup G] [Module ℂ G]
    [Module (QuantumAffine C q) G] [IsScalarTower ℂ (QuantumAffine C q) G]
    (hT : IsAugmented C q T) (hG : IsAugmented C q G) (Θ : T →ₗ[ℂ] G)
    (a : QuantumAffine C q) (y : T) : Θ (a • y) = a • Θ y := by
  let S : (T × G) ≃ₗ[ℂ] T × G := (LinearEquiv.refl ℂ T).skewProd (LinearEquiv.refl ℂ G) Θ
  let f : QuantumAffine C q →ₐ[ℂ] Module.End ℂ (T × G) := Algebra.lsmul ℂ ℂ (T × G)
  have hfg : (S.conjAlgEquiv ℂ).toAlgHom.comp f = f := by
    have key : ∀ (z : QuantumAffine C q) (r : ℂ), f z = r • 1 →
        (S.conjAlgEquiv ℂ).toAlgHom.comp f z = f z := fun z r h => by simp [h]
    refine GTL.algHom_eq_of_phi hq (fun s i k => key _ 0 ?_) (key _ 1 ?_)
      (fun s i n => key _ (delta n) ?_) <;> refine LinearMap.ext fun p => ?_
    · simp [f, Prod.smul_def, hT.x, hG.x, Prod.mk_zero_zero]
    · simp [f, Prod.smul_def, hT.cHalf, hG.cHalf]
    · simp [f, Prod.smul_def, hT.phi, hG.phi]
  have := congrArg (fun φ : QuantumAffine C q →ₐ[ℂ] Module.End ℂ (T × G) => (φ a (S (y, 0))).2) hfg
  simpa [S, f, LinearEquiv.skewProd, Prod.smul_def] using this

end Loop

section Yangian

open Yangian

variable {I : Type} (C : CartanDatum I) (ħ : ℂ)

/-- All currents act as `0`. -/
def IsKilled (V : Type*) [AddCommGroup V] [Module (Yangian C ħ) V] : Prop :=
  ∀ (v : V) (i : I) (r : ℕ), xi C ħ i r • v = 0 ∧ ∀ s, x C ħ s i r • v = 0

variable {C ħ}
variable {V W U : Type v} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V] [AddCommGroup W] [Module ℂ W] [Module (Yangian C ħ) W]
  [IsScalarTower ℂ (Yangian C ħ) W] [AddCommGroup U] [Module ℂ U] [Module (Yangian C ħ) U]

/-- The operators `ξ_{i,r}` of a killed module. -/
theorem xiOp_eq_zero (hV : IsKilled C ħ V) (i : I) (r : ℕ) : xiOp C ħ V i r = 0 :=
  LinearMap.ext fun v => (hV v i r).1

/-- The operators `x^±_{i,r}` of a killed module. -/
theorem xOp_eq_zero (hV : IsKilled C ħ V) (s : Bool) (i : I) (r : ℕ) : xOp C ħ V s i r = 0 :=
  LinearMap.ext fun v => (hV v i r).2 s

omit [AddCommGroup W] [Module ℂ W] [Module (Yangian C ħ) W] [IsScalarTower ℂ (Yangian C ħ) W]
  [AddCommGroup U] [Module ℂ U] [Module (Yangian C ħ) U] in
/-- A killed module has no poles. -/
theorem poleSet_eq_empty (hV : IsKilled C ħ V) : poleSet C ħ V = ∅ := by
  have hinv : ∀ i r, xiInvOp C ħ V i r = 0 := fun i r => by
    have h1 : (PowerSeries.mk fun n => if n = 0 then (1 : Module.End ℂ V)
        else ħ • xiOp C ħ V i (n - 1)) = 1 := by
      ext n
      simp [xiOp_eq_zero hV, PowerSeries.coeff_one]
    have h2 := PowerSeries.mul_invOfUnit (1 : PowerSeries (Module.End ℂ V)) 1 (by simp)
    rw [one_mul] at h2
    simp [xiInvOp, h1, h2, PowerSeries.coeff_one]
  simp [poleSet, xiPoles, xPoles, poles_zero, xiOp_eq_zero hV, xOp_eq_zero hV, hinv]

/-- An identification of killed modules is a deformed Drinfeld tensor product at every point. -/
theorem isDrinfeldTensor [IsScalarTower ℂ (Yangian C ħ) U] [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W] (hV : IsKilled C ħ V) (hW : IsKilled C ħ W) (hU : IsKilled C ħ U)
    (s : ℂ) (e : V ⊗[ℂ] W ≃ₗ[ℂ] U) : IsDrinfeldTensor C ħ s e where
  finiteDimensional := ⟨inferInstance, inferInstance⟩
  disjoint_poleSet := by simp [poleSet_eq_empty hV]
  xi_apply i r v w := by simp [(hU _ i r).1, shiftedOp, xiOp_eq_zero hV, (hW w i _).1]
  xPlus_apply i r φ ψ v w := by
    rw [poles_zero (xOp_eq_zero hW true i)]
    simp [(hU _ i r).2, shiftedOp, xOp_eq_zero hV]
  xMinus_apply i r φ ψ v w := by
    rw [poles_zero (xOp_eq_zero hV false i)]
    simp [(hU _ i r).2, (hW w i r).2]

/-- The action of Gautam and Toledano Laredo on a killed module is augmented. -/
theorem isAugmented_of_isGTLAction [Module.Finite ℂ V] (hV : IsKilled C ħ V) {q : ℂˣ}
    {c : Bool → I → ℂ} {G : Type v} [AddCommGroup G] [Module ℂ G]
    [Module (QuantumAffine C q) G] [IsScalarTower ℂ (QuantumAffine C q) G] {g : V ≃ₗ[ℂ] G}
    (h : IsGTLAction (q := q) C ħ c g) : IsAugmented C q G := by
  have hfield : ∀ i u, xiField C ħ V i u = 1 := fun i u => by
    rw [xiField, value_zero (xiOp_eq_zero hV i), smul_zero, add_zero]
  have hmono : ∀ i (φ : Module.Dual ℂ V) v u, monodromyCoeff C ħ i φ v u = φ v := fun i φ v u => by
    refine Tendsto.limUnder_eq (Tendsto.congr (fun N => ?_) tendsto_const_nhds)
    simp [shiftedProduct, hfield]
  refine ⟨fun s i k z => ?_, h.cHalf_smul, fun s i n z => ?_⟩
  · obtain ⟨b, rfl⟩ : ∃ b : Bool, (if b then 1 else -1 : ℤˣ) = s := by
      rcases Int.units_eq_one_or s with rfl | rfl
      exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
    obtain ⟨v, rfl⟩ := g.surjective z
    refine g.symm.map_eq_zero_iff.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_)
    obtain ⟨ε, hε⟩ := (h.apply_x b i k 0 v (by simp [(hV v i 0).1]) φ).exists
    rw [hε, poles_zero (xOp_eq_zero hV b i)]
    simp
  · obtain ⟨v, rfl⟩ := g.surjective z
    rw [← map_smul g, ← sub_eq_zero, ← g.symm.map_eq_zero_iff, map_sub, g.symm_apply_apply]
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_
    obtain ⟨T, hT⟩ := h.apply_phi i v φ
    rw [map_sub]
    refine GTL.coeff_eq_zero_of_hasSum (c := fun n : ℕ =>
      φ (g.symm (QuantumAffine.phi C q s i ((s : ℤ) * n) • g v)) - φ (delta n • v)) ?_ n
    filter_upwards [GTL.eventually_exists_cycExp_eq T, self_mem_nhdsWithin] with w ⟨u, hu, hum⟩ hw
    have hd : HasSum (fun n : ℕ => w ^ n • φ (delta n • v)) (φ v) := by
      convert hasSum_ite_eq (α := ℂ) 0 (φ v) using 2 with n
      rcases eq_or_ne n 0 with rfl | hn <;> simp [delta, *]
    rcases Int.units_eq_one_or s with rfl | rfl
    · have h1 := (hT (-u)).1 (by simpa using hum)
      rw [hmono, show Complex.exp (2 * Real.pi * Complex.I * -u) = w⁻¹ from
        (GTL.cycExp_neg u).trans (by rw [hu]), inv_inv] at h1
      refine (((sub_self (φ v)) ▸ (h1.sub hd)).congr_fun fun n => ?_)
      simp [mul_comm, mul_sub]
    · have h1 := (hT u).2 hum
      rw [hmono, show Complex.exp (2 * Real.pi * Complex.I * u) = w from hu] at h1
      refine (((sub_self (φ v)) ▸ (h1.sub hd)).congr_fun fun n => ?_)
      simp [mul_comm, mul_sub]

/-- An augmented module is the image of a killed one under the functor of Gautam and Toledano
Laredo. -/
theorem isGTLAction_of_isAugmented [FiniteDimensional ℂ V] (hV : IsKilled C ħ V) {q : ℂˣ}
    {c : Bool → I → ℂ} (hħ : ∀ r : ℚ, ħ ≠ r)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ))
    (hc : ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2) {G : Type v}
    [AddCommGroup G] [Module ℂ G] [Module (QuantumAffine C q) G]
    [IsScalarTower ℂ (QuantumAffine C q) G] (hG : IsAugmented C q G) (g : V ≃ₗ[ℂ] G) :
    IsGTLAction (q := q) C ħ c g := by
  refine ⟨hħ, ⟨inferInstance, fun s i a ha => ?_⟩, hq, hG.cHalf, hc, fun s i k m v _ φ =>
      Eventually.of_forall fun ε => ?_,
    fun i v φ => ⟨0, fun u => ?_⟩, fun a w => algebraMap_smul _ a w⟩
  · rw [xPoles, poles_zero fun r => by simp [xOp_eq_zero hV]] at ha
    exact ha.elim
  · rw [poles_zero (xOp_eq_zero hV s i)]
    simp [hG.x]
  · have hmono : monodromyCoeff C ħ i φ v u = φ v := by
      refine Tendsto.limUnder_eq (Tendsto.congr (fun N => ?_) tendsto_const_nhds)
      simp [shiftedProduct, xiField, value_zero (xiOp_eq_zero hV i)]
    have h1 : ∀ k : ℕ, φ (g.symm (QuantumAffine.phi C q 1 i (k : ℤ) • g v)) = delta k * φ v :=
      fun k => by simpa using congrArg (fun z => φ (g.symm z)) (hG.phi 1 i k (g v))
    have h2 : ∀ k : ℕ, φ (g.symm (QuantumAffine.phi C q (-1) i (-(k : ℤ)) • g v)) = delta k * φ v :=
      fun k => by simpa using congrArg (fun z => φ (g.symm z)) (hG.phi (-1) i k (g v))
    rw [hmono]
    constructor <;> intro <;>
    · simp only [h1, h2]
      convert hasSum_ite_eq (α := ℂ) 0 (φ v) using 2 with k
      rcases eq_or_ne k 0 with rfl | hk <;> simp [delta, *]

end Yangian

/-- An augmented module has no poles. -/
theorem IsAugmented.poleSet_eq_empty {I : Type} {C : CartanDatum I} {q : ℂˣ} {V : Type v}
    [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
    [IsScalarTower ℂ (QuantumAffine C q) V] (hV : IsAugmented C q V) :
    QuantumAffine.poleSet C q V = ∅ := by
  have hphi : ∀ i n, QuantumAffine.phiOp C q V 1 i n = delta n • (1 : Module.End ℂ V) :=
    fun i n => LinearMap.ext fun v => hV.phi 1 i n v
  have h1 : ∀ i, PowerSeries.mk (QuantumAffine.phiOp C q V 1 i) = 1 := fun i => by
    ext n : 1
    rcases eq_or_ne n 0 with rfl | hn <;> simp [hphi, delta, PowerSeries.coeff_one, *]
  have hx : ∀ s i r, QuantumAffine.xModeOp C q V s i r = 0 :=
    fun s i r => LinearMap.ext fun v => hV.x s i r v
  simp [QuantumAffine.poleSet, h1, hphi, delta, poles_zero, hx, PowerSeries.coeff_one]

/-- An identification of augmented modules is a deformed tensor product at every point. -/
theorem IsAugmented.isDrinfeldTensor {I : Type} {C : CartanDatum I} {q : ℂˣ} {V W U : Type v}
    [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
    [IsScalarTower ℂ (QuantumAffine C q) V] [AddCommGroup W] [Module ℂ W]
    [Module (QuantumAffine C q) W] [IsScalarTower ℂ (QuantumAffine C q) W] [AddCommGroup U]
    [Module ℂ U] [Module (QuantumAffine C q) U] [IsScalarTower ℂ (QuantumAffine C q) U]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hV : IsAugmented C q V) (hW : IsAugmented C q W) (hU : IsAugmented C q U) (ζ : ℂˣ)
    (e : V ⊗[ℂ] W ≃ₗ[ℂ] U) : QuantumAffine.IsDrinfeldTensor C q ζ e where
  finiteDimensional := ⟨inferInstance, inferInstance⟩
  cHalf_smul_factors := ⟨hV.cHalf, hW.cHalf⟩
  disjoint_poleSet := by simp [hV.poleSet_eq_empty]
  cHalf_smul := hU.cHalf
  phi_apply s i m v w := by
    have hp : ∀ p, QuantumAffine.phiOp C q V s i p v = delta p • v := fun p => hV.phi s i p v
    have hp' : ∀ p, QuantumAffine.phiOp C q W s i p w = delta p • w := fun p => hW.phi s i p w
    rw [hU.phi, Finset.sum_eq_single 0 (fun p _ hp0 => by simp [hp, delta, hp0]) (by simp), hp, hp']
    rcases eq_or_ne m 0 with rfl | hm <;> simp [delta, *]
  xPlus_apply i k φ ψ v w := by
    rw [poles_zero (c := QuantumAffine.xModeOp C q W 1 i)
      fun r => LinearMap.ext fun w => hW.x 1 i r w]
    simp [hU.x, hV.x]
  xMinus_apply i k φ ψ v w := by
    rw [poles_zero (c := QuantumAffine.xModeOp C q V (-1) i)
      fun r => LinearMap.ext fun v => hV.x (-1) i r v]
    simp [hU.x, hW.x]

/-- A deformed tensor product of augmented modules is augmented. -/
theorem IsAugmented.tensor {I : Type} {C : CartanDatum I} {q : ℂˣ} {V W U : Type v}
    [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
    [IsScalarTower ℂ (QuantumAffine C q) V] [Module.Finite ℂ V] [AddCommGroup W] [Module ℂ W]
    [Module (QuantumAffine C q) W] [IsScalarTower ℂ (QuantumAffine C q) W] [Module.Finite ℂ W]
    [AddCommGroup U] [Module ℂ U] [Module (QuantumAffine C q) U] {ζ : ℂˣ}
    [IsScalarTower ℂ (QuantumAffine C q) U]
    (hV : IsAugmented C q V) (hW : IsAugmented C q W) {e : V ⊗[ℂ] W ≃ₗ[ℂ] U}
    (h : QuantumAffine.IsDrinfeldTensor C q ζ e) : IsAugmented C q U := by
  refine ⟨fun s i k u => ?_, h.cHalf_smul, fun s i n u => ?_⟩
  · obtain ⟨z, rfl⟩ := e.surjective u
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, smul_add, ha, hb, add_zero]
    | tmul v w =>
      refine e.symm.map_eq_zero_iff.1 (eq_zero_of_pairing fun φ ψ => ?_)
      rcases Int.units_eq_one_or s with rfl | rfl
      · obtain ⟨ε, hε⟩ := (h.xPlus_apply i k φ ψ v w).exists
        rw [hε, poles_zero (c := QuantumAffine.xModeOp C q W 1 i)
          fun r => LinearMap.ext fun w => hW.x 1 i r w]
        simp [hV.x]
      · obtain ⟨ε, hε⟩ := (h.xMinus_apply i k φ ψ v w).exists
        rw [hε, poles_zero (c := QuantumAffine.xModeOp C q V (-1) i)
          fun r => LinearMap.ext fun v => hV.x (-1) i r v]
        simp [hW.x]
  · obtain ⟨z, rfl⟩ := e.surjective u
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | tmul v w =>
      rw [h.phi_apply, ← map_smul e]
      refine congrArg e ?_
      have hp : ∀ p, QuantumAffine.phiOp C q V s i p v = delta p • v := fun p => hV.phi s i p v
      have hp' : ∀ p, QuantumAffine.phiOp C q W s i p w = delta p • w := fun p => hW.phi s i p w
      rw [Finset.sum_eq_single 0 (fun p _ hp0 => by simp [hp, delta, hp0]) (by simp), hp, hp']
      rcases n with _ | n <;> simp [delta]

/-! ### Examples over `sl(2)` -/

open Yangian

/-- The parameter `ħ = i`, which is not rational. -/
theorem I_ne_ratCast (r : ℚ) : Complex.I ≠ r := fun h => by
  simpa using congrArg Complex.im h

/-- The parameter `q = exp(πiħ)` at `ħ = i`. -/
def qI : ℂˣ :=
  Units.mk0 (Complex.exp (Real.pi * Complex.I * Complex.I)) (Complex.exp_ne_zero _)

/-- At `q = exp(πiħ)` no `q_i - q_i⁻¹` vanishes. -/
theorem qPow_sub_inv_ne_zero (i : Fin 1) :
    (QuantumAffine.qPow CartanDatum.slTwo qI i : ℂ) -
      ((QuantumAffine.qPow CartanDatum.slTwo qI i)⁻¹ : ℂˣ) ≠ 0 :=
  GTL.qPow_sub_inv_ne_zero rfl I_ne_ratCast i

/-- The trivial module is killed. -/
theorem isKilled_module (n : ℕ) : IsKilled CartanDatum.slTwo Complex.I (module n) :=
  smul_module n

instance (n : ℕ) : Module.Finite ℂ (module n) :=
  Module.Finite.equiv (moduleEquiv n)

/-- The trivial line is a trivial module. -/
theorem isTrivialModule_module :
    IsTrivialModule CartanDatum.slTwo Complex.I (module 1) :=
  ⟨finrank_module 1, isKilled_module 1⟩

/-- The augmentation on `Fin n → ℂ`. -/
def loopAction (n : ℕ) :
    QuantumAffine CartanDatum.slTwo qI →ₐ[ℂ] Module.End ℂ (Fin n → ℂ) :=
  (Algebra.ofId ℂ (Module.End ℂ (Fin n → ℂ))).comp
    (QuantumAffine.trivialHom CartanDatum.slTwo qI)

/-- The augmented module on `Fin n → ℂ`. -/
def loopModule (n : ℕ) : ModuleCat.{0} (QuantumAffine CartanDatum.slTwo qI) :=
  ModuleCat.of _ (RepModule (loopAction n))

/-- The augmented module is `Fin n → ℂ`. -/
def loopModuleEquiv (n : ℕ) : (Fin n → ℂ) ≃ₗ[ℂ] loopModule n where
  toFun v := RepModule.of (loopAction n) v
  invFun v := (RepModule.of (loopAction n)).symm v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r v := by
    change r • v = loopAction n (algebraMap ℂ _ r) v
    rw [AlgHom.commutes]
    rfl

instance (n : ℕ) : Module.Finite ℂ (loopModule n) :=
  Module.Finite.equiv (loopModuleEquiv n)

/-- The augmented module is augmented. -/
theorem isAugmented_loopModule (n : ℕ) :
    IsAugmented CartanDatum.slTwo qI (loopModule n) := by
  refine ⟨fun s i k g => ?_, fun g => ?_, fun s i m g => ?_⟩ <;>
    obtain ⟨v, rfl⟩ := (loopModuleEquiv n).surjective g
  · change loopAction n (QuantumAffine.x _ _ s i k) v = 0
    simp [loopAction, QuantumAffine.trivialHom, QuantumAffine.x, QuantumAffine.freeX,
      QuantumAffine.trivialGen]
  · change loopAction n (QuantumAffine.cHalf _ _ 1) v = v
    simp [loopAction, QuantumAffine.trivialHom, QuantumAffine.cHalf, QuantumAffine.freeC,
      QuantumAffine.trivialGen]
  · rw [← LinearEquiv.map_smul]
    change loopAction n (QuantumAffine.phi _ _ s i _) v = delta m • v
    simp [loopAction, QuantumAffine.trivialHom, QuantumAffine.phi, QuantumAffine.trivial_freePhi,
      delta]
    rcases eq_or_ne m 0 with rfl | hm <;> simp [*]

/-- A killed module of dimension `n + 1` is non-congruent and has an image under the functor of
Gautam and Toledano Laredo. -/
theorem exists_image_of_isKilled {n : ℕ} {V : ModuleCat.{0} (Yangian CartanDatum.slTwo Complex.I)}
    (hV : IsKilled CartanDatum.slTwo Complex.I V) (hn : Module.finrank ℂ V = n + 1)
    {c : Bool → Fin 1 → ℂ} (hc : ∀ i, c true i * c false i =
      CartanDatum.slTwo.d i * Complex.Gamma (Complex.I * CartanDatum.slTwo.d i) ^ 2) :
    IsNonCongruentModule CartanDatum.slTwo Complex.I V ∧
      ∃ (G : ModuleCat.{0} (QuantumAffine CartanDatum.slTwo qI)) (g : V ≃ₗ[ℂ] G),
        IsGTLAction (q := qI) CartanDatum.slTwo Complex.I c g := by
  have hfin : FiniteDimensional ℂ V := Module.finite_of_finrank_eq_succ hn
  have hG := isGTLAction_of_isAugmented hV I_ne_ratCast rfl hc
    (isAugmented_loopModule (n + 1))
    ((Module.finBasisOfFinrankEq ℂ V hn).equivFun.trans (loopModuleEquiv (n + 1)))
  exact ⟨hG.nonCongruent, _, _, hG⟩

/-- `Γ(ħ)` are admissible constants at `ħ = i`. -/
theorem gamma_const (i : Fin 1) : Complex.Gamma Complex.I * Complex.Gamma Complex.I =
    CartanDatum.slTwo.d i * Complex.Gamma (Complex.I * CartanDatum.slTwo.d i) ^ 2 := by
  simp [show CartanDatum.slTwo.d i = 1 from Subsingleton.elim 0 i ▸ rfl, sq]

/-- A statement that holds outside a discrete set holds arbitrarily near every point. -/
theorem eventually_nhdsNE {p : ℂ → Prop} (h : ∀ᶠ s in codiscrete ℂ, p s) (z : ℂ) :
    ∀ᶠ s in 𝓝[≠] z, p s := by
  have := mem_codiscrete.1 h z
  simpa [Filter.disjoint_principal_right] using! this

end QuantumGroup.YangianTrivial

end
