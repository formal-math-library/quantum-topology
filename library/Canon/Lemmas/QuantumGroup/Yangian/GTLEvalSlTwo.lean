/-
Images of evaluation modules under the functor, and their products with augmented modules.
-/
import Canon.Lemmas.Analysis.RationalSeriesGeometric
import Canon.Lemmas.QuantumGroup.GTL.CartanRelations
import Canon.Lemmas.QuantumGroup.Yangian.EvalSlTwo
import Canon.Lemmas.QuantumGroup.Yangian.TrivialActions
import Canon.Lemmas.SpecialFunctions.RegularisedProduct
import Canon.QuantumGroup.QuantumAffine.DrinfeldTensor
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Evaluation modules of `𝔰𝔩₂` under the functor of Gautam and Toledano Laredo

On a module over the Yangian of `𝔰𝔩₂` with `ξ_r = a ^ r ξ_0`, such as the evaluation module at
`a`, a vector `v` with `ξ_0 v = v` is sent by `φ^+_1` to `(q - q⁻¹) exp(2πia) v` on an image under
the functor.  Hence the tensor products with an augmented module at two parameters of different
absolute values are not isomorphic.

## Main results

* `YangianEvalSlTwo.phi_one_smul`
* `YangianEvalSlTwo.false_of_comm_smul`
-/

noncomputable section

open Filter Topology TensorProduct
open scoped ModuleCat

namespace YangianEvalSlTwo

open QuantumGroup QuantumGroup.Yangian YangianTrivial RegularisedProduct

variable {h a : ℂ}

/-- The evaluation module at `a` as an object of the category of modules. -/
def evalModule (h a : ℂ) : ModuleCat.{0} (Yangian CartanDatum.slTwo h) :=
  ModuleCat.of _ (Eval h a)

/-- The evaluation module and its object are the same space. -/
def evalModuleEquiv (h a : ℂ) : Eval h a ≃ₗ[ℂ] evalModule h a where
  toFun v := v
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r v := (algebraMap_smul (Yangian CartanDatum.slTwo h) r v).symm.trans
    (algebraMap_smul (Yangian CartanDatum.slTwo h) r (M := evalModule h a) v)

/-- The evaluation modules are finite-dimensional over `ℂ`, as modules of the category. -/
theorem finiteDimensional_eval :
    FiniteDimensional ℂ (evalModule h a) :=
  have : FiniteDimensional ℂ (Eval h a) := inferInstanceAs (FiniteDimensional ℂ (Fin 2 → ℂ))
  Module.Finite.equiv (evalModuleEquiv h a)

/-- The operators `ξ_r` of an evaluation module in the category are `a ^ r ξ_0`. -/
theorem xiOp_evalModule (r : ℕ) :
    xiOp CartanDatum.slTwo h (evalModule h a) 0 r =
      a ^ r • xiOp CartanDatum.slTwo h (evalModule h a) 0 0
        := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨v, rfl⟩ := (evalModuleEquiv h a).surjective v
  refine (evalModuleEquiv h a).symm.injective ?_
  rw [LinearMap.smul_apply, map_smul]
  change xiOp CartanDatum.slTwo h (Eval h a) 0 r v =
    a ^ r • xiOp CartanDatum.slTwo h (Eval h a) 0 0 v
  rw [xiOp_eval, xiOp_eval, pow_zero, one_smul, LinearMap.smul_apply]

/-- The highest weight vector is fixed by `ξ_0`. -/
theorem xiOp_evalModule_topVector :
    xiOp CartanDatum.slTwo h (evalModule h a) 0 0
      (evalModuleEquiv h a (topVector h a)) = evalModuleEquiv h a (topVector h a) := by
  refine (evalModuleEquiv h a).symm.injective ?_
  change xiOp CartanDatum.slTwo h (Eval h a) 0 0 (topVector h a) = topVector h a
  rw [xiOp_eval, pow_zero, one_smul]
  change Matrix.mulVec !![(1 : ℂ), 0; 0, -1] ![1, 0] = (![1, 0] : Fin 2 → ℂ)
  ext j
  fin_cases j <;> simp [Matrix.mulVec, dotProduct]

section

variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module (Yangian CartanDatum.slTwo h) V]
  [IsScalarTower ℂ (Yangian CartanDatum.slTwo h) V]
  (hξ : ∀ r, xiOp CartanDatum.slTwo h V 0 r = a ^ r • xiOp CartanDatum.slTwo h V 0 0)
  {v₀ : V} (hv₀ : xiOp CartanDatum.slTwo h V 0 0 v₀ = v₀)

include hξ

/-- The field `ξ(u)` has no two congruent poles. -/
theorem isNonCongruent_xiPoles (hh : h ≠ 0) (i : Fin 1) :
    Complex.IsNonCongruent (xiPoles CartanDatum.slTwo h V i) := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [xiPoles, RationalSeries.poles_const_smul hh,
    show xiOp CartanDatum.slTwo h V 0 = _ from funext hξ]
  by_cases h0 : xiOp CartanDatum.slTwo h V 0 0 = 0
  · simp [h0, RationalSeries.poles_zero, Complex.IsNonCongruent, Complex.AreNonCongruent]
  rw [RationalSeries.poles_pow_smul a h0]
  intro x hx y hy n hn
  rw [Set.mem_singleton_iff] at hx hy
  rw [hx, hy, sub_self] at hn
  exact_mod_cast hn.symm

include hv₀

/-- The vector is an eigenvector of `ξ(u)`. -/
theorem xiField_apply_eigenvector {u : ℂ} (hu : u ≠ a) :
    xiField CartanDatum.slTwo h V 0 u v₀ = ((u - a + h) / (u - a)) • v₀ := by
  rw [xiField, show xiOp CartanDatum.slTwo h V 0 = _ from funext hξ,
    RationalSeries.value_pow_smul a _ hu, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, Module.End.one_apply, hv₀, smul_smul]
  have hd := sub_ne_zero.2 hu
  nth_rw 1 [← one_smul ℂ v₀]
  rw [← add_smul]
  congr 1
  field_simp

/-- The monodromy on the eigenvector. -/
theorem monodromyCoeff_eigenvector (φ : Module.Dual ℂ V) {u : ℂ} (him : u.im ≠ a.im) :
    monodromyCoeff CartanDatum.slTwo h 0 φ v₀ u =
      (Complex.exp (Real.pi * Complex.I * h) * Complex.exp (2 * Real.pi * Complex.I * (u - a)) -
          (Complex.exp (Real.pi * Complex.I * h))⁻¹) /
        (Complex.exp (2 * Real.pi * Complex.I * (u - a)) - 1) * φ v₀ := by
  have hw : (u - a).im ≠ 0 := by simpa [sub_eq_zero] using him
  have hlim := tendsto_monodromy (u - a) h hw
  rw [sin_div_sin] at hlim
  refine Filter.Tendsto.limUnder_eq ((hlim.mul_const (φ v₀)).congr fun N => ?_)
  have hne : ∀ η : ℂ, η = 1 ∨ η = -1 → ∀ n : ℕ, u + η * ((n : ℂ) + 1) ≠ a := by
    rintro η (rfl | rfl) n e <;> exact him (by simpa using congrArg Complex.im e)
  have hprod : ∀ η : ℂ, η = 1 ∨ η = -1 → ∀ M : ℕ,
      shiftedProduct CartanDatum.slTwo h V 0 u η M v₀ =
        (∏ n ∈ Finset.range M, (u - a + h + η * ((n : ℂ) + 1)) / (u - a + η * ((n : ℂ) + 1))) •
          v₀ := fun η hη M => by
    rw [shiftedProduct]
    induction M with
    | zero => simp
    | succ M ih =>
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, Module.End.mul_apply, xiField_apply_eigenvector hξ hv₀ (hne η hη M), map_smul, ih,
        smul_smul, Finset.prod_range_succ, mul_comm]
      congr 3 <;> ring
  simp only [Module.End.mul_apply, hprod _ (Or.inr rfl), map_smul,
    xiField_apply_eigenvector hξ hv₀ (fun e => him (congrArg Complex.im e)), hprod _ (Or.inl rfl), smul_eq_mul,
    Finset.prod_mul_distrib, one_mul, neg_one_mul]
  ring

variable {q : ℂˣ} {c : Bool → Fin 1 → ℂ}

/-- **`φ^+_1` on the eigenvector in an image under the functor.** -/
theorem phi_one_smul {G : Type} [AddCommGroup G] [Module ℂ G]
    [Module (QuantumAffine CartanDatum.slTwo q) G]
    [IsScalarTower ℂ (QuantumAffine CartanDatum.slTwo q) G] {g : V ≃ₗ[ℂ] G}
    (hg : IsGTLAction (q := q) CartanDatum.slTwo h c g) :
    QuantumAffine.phi CartanDatum.slTwo q 1 0 1 • g v₀ =
      ((Complex.exp (Real.pi * Complex.I * h) - (Complex.exp (Real.pi * Complex.I * h))⁻¹) *
        Complex.exp (2 * Real.pi * Complex.I * a)) • g v₀ := by
  set Q := Complex.exp (Real.pi * Complex.I * h)
  set A := Complex.exp (2 * Real.pi * Complex.I * a) with hA
  rw [← sub_eq_zero, ← g.symm.map_eq_zero_iff, map_sub, g.symm.map_smul, g.symm_apply_apply]
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_
  rw [map_sub, φ.map_smul, smul_eq_mul]
  obtain ⟨T, hT⟩ := hg.apply_phi 0 v₀ φ
  have key := GTL.coeff_eq_zero_of_hasSum (c := fun n : ℕ =>
    φ (g.symm (QuantumAffine.phi CartanDatum.slTwo q 1 0 n • g v₀)) -
      (if n = 0 then Q else Q - Q⁻¹) * A ^ n * φ v₀) ?_ 1
  · simpa using key
  filter_upwards [GTL.eventually_exists_cycExp_eq (max T |a.im|)] with w ⟨u, hu, hum⟩
  have hw : Complex.exp (2 * Real.pi * Complex.I * -u) = w⁻¹ :=
    (GTL.cycExp_neg u).trans (by rw [hu])
  have him : (-u).im < a.im := by
    have := le_max_right T |a.im|
    rw [Complex.neg_im]
    linarith [neg_le_abs a.im]
  have h1 := (hT (-u)).1 (by have := le_max_left T |a.im|; rw [Complex.neg_im]; linarith)
  rw [monodromyCoeff_eigenvector hξ hv₀ φ him.ne, hw, inv_inv] at h1
  set y := Complex.exp (2 * Real.pi * Complex.I * (-u - a)) with hy
  have hyA : y⁻¹ = A * w := by
    rw [hy, show 2 * Real.pi * Complex.I * (-u - a) =
      2 * Real.pi * Complex.I * -u - 2 * Real.pi * Complex.I * a by ring, Complex.exp_sub, hw,
      ← hA, inv_div, div_inv_eq_mul]
  have hy1 : 1 < ‖y‖ := by
    rw [hy, Complex.norm_exp, Real.one_lt_exp_iff]
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im, Complex.re_ofNat,
      Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    nlinarith [Real.pi_pos]
  have h2 := ((hasSum_top Q y hy1).mul_right (φ v₀))
  rw [hyA] at h2
  refine (sub_self (((Q * y - Q⁻¹) / (y - 1)) * φ v₀) ▸ h1.sub h2).congr_fun
    fun n => ?_
  simp only [smul_eq_mul, mul_pow]
  ring

/-- **Tensor products with an augmented module at two parameters of different absolute values are
not isomorphic.** -/
theorem false_of_comm_smul (hh : ∀ n : ℤ, h ≠ n) (h0 : v₀ ≠ 0) {GV GW T T' : Type}
    [AddCommGroup GV] [Module ℂ GV] [Module (QuantumAffine CartanDatum.slTwo q) GV]
    [IsScalarTower ℂ (QuantumAffine CartanDatum.slTwo q) GV]
    [AddCommGroup GW] [Module ℂ GW] [Module (QuantumAffine CartanDatum.slTwo q) GW]
    [IsScalarTower ℂ (QuantumAffine CartanDatum.slTwo q) GW] [Nontrivial GW]
    [AddCommGroup T] [Module ℂ T] [Module (QuantumAffine CartanDatum.slTwo q) T]
    [IsScalarTower ℂ (QuantumAffine CartanDatum.slTwo q) T]
    [AddCommGroup T'] [Module ℂ T'] [Module (QuantumAffine CartanDatum.slTwo q) T']
    [IsScalarTower ℂ (QuantumAffine CartanDatum.slTwo q) T']
    {g : V ≃ₗ[ℂ] GV} (hg : IsGTLAction (q := q) CartanDatum.slTwo h c g)
    (hW : IsAugmented CartanDatum.slTwo q GW) {ζ ζ' : ℂˣ} (hζ : ‖(ζ : ℂ)‖ ≠ ‖(ζ' : ℂ)‖)
    {t : GV ⊗[ℂ] GW ≃ₗ[ℂ] T} {t' : GV ⊗[ℂ] GW ≃ₗ[ℂ] T'}
    (ht : QuantumAffine.IsDrinfeldTensor CartanDatum.slTwo q ζ t)
    (ht' : QuantumAffine.IsDrinfeldTensor CartanDatum.slTwo q ζ' t')
    (Θ : T →ₗ[ℂ] T') (hΘ : Function.Injective Θ)
    (hcomm : ∀ (b : QuantumAffine CartanDatum.slTwo q) (x : T), Θ (b • x) = b • Θ x) : False := by
  have := ht.finiteDimensional.1
  have := ht.finiteDimensional.2
  set p := QuantumAffine.phi CartanDatum.slTwo q 1 0 1 with hp
  set A : Module.End ℂ (GV ⊗[ℂ] GW) := LinearMap.rTensor GW (Algebra.lsmul ℂ ℂ GV p)
  have hact : ∀ {S : Type} [AddCommGroup S] [Module ℂ S]
      [Module (QuantumAffine CartanDatum.slTwo q) S]
      [IsScalarTower ℂ (QuantumAffine CartanDatum.slTwo q) S] {η : ℂˣ}
      {u : GV ⊗[ℂ] GW ≃ₗ[ℂ] S}, QuantumAffine.IsDrinfeldTensor CartanDatum.slTwo q η u →
      ∀ x, p • u x = u ((η : ℂ) • A x) := by
    intro S _ _ _ _ η u hu x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
    | tmul v w =>
      have e := hu.phi_apply 1 0 1 v w
      simp only [Units.val_one, one_mul, Nat.cast_one] at e
      rw [hp, e, Finset.sum_range_succ, Finset.sum_range_one]
      have e0 := hW.phi 1 0 0 w
      have e1 := hW.phi 1 0 1 w
      simp only [Units.val_one, one_mul, Nat.cast_one, Nat.cast_zero, delta] at e0 e1
      simp [QuantumAffine.phiOp, A, hp, e0, e1]
  set Φ : Module.End ℂ (GV ⊗[ℂ] GW) := t'.symm.toLinearMap ∘ₗ Θ ∘ₗ t.toLinearMap
  have hΦ : ∀ x, (ζ : ℂ) • Φ (A x) = (ζ' : ℂ) • A (Φ x) := fun x => by
    have e := congrArg t'.symm ((hcomm p (t x)).trans (congrArg (p • ·)
      (t'.apply_symm_apply (Θ (t x))).symm))
    rw [hact ht x, hact ht' (t'.symm (Θ (t x))), t'.symm_apply_apply, map_smul, map_smul,
      map_smul] at e
    exact e
  set r : ℂ := (ζ : ℂ) / ζ'
  have hΦinj : Function.Injective Φ := t'.symm.injective.comp (hΘ.comp t.injective)
  set μ : ℂ := (Complex.exp (Real.pi * Complex.I * h) -
    (Complex.exp (Real.pi * Complex.I * h))⁻¹) * Complex.exp (2 * Real.pi * Complex.I * a)
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : GW)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual ℂ GW, ψ w₀ ≠ 0 := by
    by_contra! hall
    exact hw₀ ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 hall)
  have hv : g v₀ ⊗ₜ[ℂ] w₀ ≠ 0 := fun e => by
    have e' := congrArg (fun z => g.symm (TensorProduct.rid ℂ GV
      (LinearMap.lTensor GV ψ z))) e
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, g.symm_apply_apply,
      map_zero, smul_eq_zero, hψ, false_or] at e'
    exact h0 e'
  have heig : ∀ n : ℕ, Module.End.HasEigenvalue A (r ^ n * μ) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, one_mul]
      refine Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.2 ?_, hv⟩
      simp [A, phi_one_smul hξ hv₀ hg, TensorProduct.smul_tmul', p, μ]
    | succ n ih =>
      obtain ⟨x, hx⟩ := ih.exists_hasEigenvector
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := Φ x)
        ⟨Module.End.mem_eigenspace_iff.2 ?_, fun e => hx.2 (hΦinj (e.trans (map_zero Φ).symm))⟩
      have e := hΦ x
      rw [hx.apply_eq_smul, map_smul, smul_smul] at e
      refine smul_right_injective _ ζ'.ne_zero (e.symm.trans ?_)
      simp only [smul_smul]
      rw [pow_succ, show (ζ' : ℂ) * (r ^ n * r * μ) = (ζ' * r) * (r ^ n * μ) by ring,
        mul_div_cancel₀ _ ζ'.ne_zero]
  have hμ : μ ≠ 0 := mul_ne_zero (fun e => by
    rw [sub_eq_zero, ← Complex.exp_neg, Complex.exp_eq_exp_iff_exists_int] at e
    obtain ⟨n, hn⟩ := e
    exact hh n (mul_left_cancel₀ Complex.two_pi_I_ne_zero (by linear_combination hn)))
    (Complex.exp_ne_zero _)
  refine Set.infinite_range_of_injective (f := fun n : ℕ => r ^ n * μ) (fun m n e => ?_)
    ((Module.End.finite_hasEigenvalue A).subset (Set.range_subset_iff.2 heig))
  have e' := congrArg (‖·‖) (mul_right_cancel₀ hμ e)
  simp only [norm_pow] at e'
  refine pow_right_injective₀ (norm_pos_iff.2 (div_ne_zero ζ.ne_zero ζ'.ne_zero)) ?_ e'
  rwa [norm_div, Ne, div_eq_one_iff_eq (norm_ne_zero_iff.2 ζ'.ne_zero)]

end

end YangianEvalSlTwo

end
