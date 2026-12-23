/-
The transfer matrix of the universal R-matrix on highest vectors.
-/
import Canon.Lemmas.ComparisonTheorems.QuantumAffine.Modes.Half
import Canon.Lemmas.FurtherTheory.TransferNaturality.Naturality
import Canon.Lemmas.GarsideBaxter.Transfer.SpectraAssembly
import Canon.Lemmas.GarsideBaxter.Transfer.SpectraSimple
import Canon.Lemmas.Published5.QCharacterTrace.TraceCharacter
import Canon.Lemmas.QuantumAffine.Borel.QuasiRMatrix

/-!
# The q-character and the transfer matrix on highest vectors

Frenkel and Reshetikhin's q-character `χ_q(V)` is the part over `H` of the transfer matrix `t_V(z)`
of the universal R-matrix with the twist `q^{2ρ}`.  On a highest vector of a tensor product of
simple modules, which the raising generators kill, `t_V(z)` therefore acts by `χ_q(V)`.  Here this
is proved from the spectra of the transfer matrices.

## Main results

* `Published5.QCharacterTrace.torusSum_twistedTrace_highest`: on a highest vector the transfer
  matrix acts, at every twist, by the q-character with the `Y_{i,a}` replaced by ratios of Baxter's
  series.
* `Published5.QCharacterTrace.map_traceCharacter`: so does `χ_q(V)`, at the twist `q^{2ρ}`.
* `Published5.QCharacterTrace.transferMatrix_highest`: the transfer matrix acts by `χ_q(V)`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine GarsideBaxter.Transfer
open FurtherNotions.TransferMatrixCharacter StatementNotions.MeromorphicTensor
open scoped ModuleCat

namespace Published5.QCharacterTrace

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- A Laurent polynomial that vanishes wherever some nonzero polynomial does not is zero. -/
theorem eq_zero_of_forall_torusEval {f : TorusAlgebra I} {P : MvPolynomial I ℂ} (hP : P ≠ 0)
    (h : ∀ u : I → ℂˣ, MvPolynomial.eval (fun i => (u i : ℂ)) P ≠ 0 → torusEval u f = 0) :
    f = 0 := by
  by_contra hf
  obtain ⟨R, hR, hRu⟩ := exists_eval_polynomial hf
  have h0 : P * R * ∏ i, MvPolynomial.X i ≠ 0 := mul_ne_zero (mul_ne_zero hP hR)
    (Finset.prod_ne_zero_iff.2 fun i _ => MvPolynomial.X_ne_zero i)
  obtain ⟨x, hx⟩ : ∃ x, MvPolynomial.eval x (P * R * ∏ i, MvPolynomial.X i) ≠ 0 := by
    by_contra hne
    push Not at hne
    exact h0 (MvPolynomial.funext fun x => by rw [hne, map_zero])
  rw [map_mul, map_mul, map_prod] at hx
  simp only [MvPolynomial.eval_X] at hx
  have hx' := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hx)
  exact hRu (fun i => Units.mk0 (x i) (hx' i (Finset.mem_univ i)))
    (right_ne_zero_of_mul (left_ne_zero_of_mul hx))
    (h _ (left_ne_zero_of_mul (left_ne_zero_of_mul hx)))

/-- The highest weight space of a tensor product of simple modules is a line. -/
theorem exists_smul_eq_of_mem_highest (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {W : TypeOneModule C q} (hW : IsTensorOfSimples C q W) {ω : I → ℤ}
    {top : I × ℂˣ →₀ ℤ} (htop : IsHighestMonomial C q W ω top) {w w' : W} (hw0 : w ≠ 0)
    (hw : w ∈ QuantumAffine.weightSpace C q W ω) (hw' : w' ∈ QuantumAffine.weightSpace C q W ω) :
    ∃ c : ℂ, w' = c • w := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero'
    (⟨w, hw⟩ : QuantumAffine.weightSpace C q W ω) fun h => hw0 (congrArg Subtype.val h)).1
    (finrank_weightSpace_highest hC hind hq hW htop) ⟨w', hw'⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- **Transfer matrices on highest vectors.**  On a highest vector of a tensor product `W` of simple
modules, with the highest monomial `top`, the transfer matrix of a type 1 module `V` acts at every
point `u` of the torus by the q-character of `V` with `Y_{i,a}` replaced by
`q^{-(ω_i, ω)} u_i f_i(z a q_i⁻¹) / f_i(z a q_i)`. -/
theorem torusSum_twistedTrace_highest (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hgcd : Finset.univ.gcd C.d = 1) (hq : ¬ IsOfFinOrder q) {h : ℂ} (hh : Complex.exp h = q)
    {e₀ : borel C q} {f₀ : QuantumLoop C q}
    {Θ : (Option I → ℕ) → TensorProduct ℂ (borel C q) (QuantumLoop C q)}
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) {W : TypeOneModule C q} (hW : IsTensorOfSimples C q W)
    {ω : I → ℤ} {top : I × ℂˣ →₀ ℤ} (htop : IsHighestMonomial C q W ω top) {w : W}
    (hw : w ∈ QuantumAffine.weightSpace C q W ω) (V : TypeOneModule C q) (u : I → ℂˣ) (m : ℕ) :
    torusSum (twistedTrace C q Θ h (QuantumAffine.Borel.restrict C q V) W m) u w =
      PowerSeries.coeff m (eigenSeries C q h ω top 0 u (fun x => x.2.elim0) V) • w := by
  classical
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [map_zero, smul_zero]
  -- the coefficients act by scalars
  choose s hs using fun (V : TypeOneModule C q) (m : ℕ) (y : I → ℤ) =>
    exists_smul_eq_of_mem_highest hC hind hq hW htop hw0 hw
      (transferCoefficient_mem_weightSpace hq hΘ h (QuantumAffine.Borel.restrict C q V) W m y hw)
  set Y := fun V : TypeOneModule C q => (finite_setOf_weightSpace_ne_bot V hq).toFinset
  let f : TypeOneModule C q → ℕ → TorusAlgebra I := fun V m =>
    ∑ y ∈ Y V, AddMonoidAlgebra.single y (s V m y)
  have hf : ∀ (V : TypeOneModule C q) (u : I → ℂˣ) (m : ℕ),
      torusSum (twistedTrace C q Θ h (QuantumAffine.Borel.restrict C q V) W m) u w =
        torusEval u (f V m) • w := fun V u m => by
    rw [transferMatrix_restrict_eq_sum h W u m (S := Y V)
      fun y hy => (Set.Finite.mem_toFinset _).2 hy, LinearMap.sum_apply, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [LinearMap.smul_apply, hs, torusEval_single, smul_smul, smul_eq_mul, mul_comm]
  -- the values at almost every point
  let Ω := AlgebraicClosure (FractionRing (MvPowerSeries I ℂ))
  obtain ⟨v, hvinj, hv⟩ := exists_genericPoint_seriesField hC
    (IsScalarTower.toAlgHom ℂ (MvPowerSeries I ℂ) Ω) (by
      rw [IsScalarTower.coe_toAlgHom', IsScalarTower.algebraMap_eq (MvPowerSeries I ℂ)
        (FractionRing (MvPowerSeries I ℂ)) Ω, RingHom.coe_comp]
      exact (RingHom.injective _).comp (IsFractionRing.injective _ _))
  choose L hL _ using fun i a =>
    GarsideBaxter.Prefundamental.exists_prefundamental hC hind hq i a 1
  obtain ⟨P, hP, hPu⟩ := exists_mvPolynomial_forall_spectrum_of_simple hC hind hq hgcd hh
    hΘ (IsScalarTower.toAlgHom ℂ (MvPowerSeries I ℂ) Ω) hvinj hv L hL
    (fun _ hS _ _ htop' _ _ hht _ b _ bz => exists_baxterPolynomials_simple hC hind hgcd hq
      hh hΘ _ hvinj hv L hL hS htop' hht b bz) hW htop
  let c : (Σ i : I, Fin ((0 : I → ℕ) i)) → TorusAlgebra I := fun x => x.2.elim0
  have hmap : ∀ u : I → ℂˣ, PowerSeries.map (torusEval u).toRingHom
      (eigenSeries C q h ω top 0 (fun i => coordUnit i) c V) =
      eigenSeries C q h ω top 0 u (fun x => x.2.elim0) V := fun u => by
    rw [map_eigenSeries]
    refine congrArg₂ (fun a b => eigenSeries C q h ω top 0 a b V) (funext fun i => Units.ext ?_)
      (funext fun x => x.2.elim0)
    exact torusEval_coordUnit u i
  have key : f V m = PowerSeries.coeff m
      (eigenSeries C q h ω top 0 (fun i => coordUnit i) c V) := by
    refine sub_eq_zero.1 (eq_zero_of_forall_torusEval hP fun u hu => ?_)
    obtain ⟨Q, hQ, hid⟩ := hPu u hu ω 0 (fun j => by simp) (fun V m => torusEval u (f V m)) w hw0 hw
      fun V m => (End.mem_maxGenEigenspace _ _ _).2 ⟨1, by
        rw [pow_one, LinearMap.sub_apply, hf]
        simp⟩
    have hQ1 : Q = polyOf 0 fun x => x.2.elim0 := funext fun i => by
      rw [Polynomial.eq_C_of_natDegree_eq_zero (hQ i).2, (hQ i).1, polyOf]
      simp
    have h1 := hid V
    rw [hQ1, ← ofPowerSeries_eigenSeries] at h1
    have h2 := congrArg (PowerSeries.coeff m) (HahnSeries.ofPowerSeries_injective h1)
    rw [PowerSeries.coeff_mk] at h2
    rw [map_sub, h2, ← hmap, PowerSeries.coeff_map]
    exact sub_self _
  rw [hf, key, ← hmap, PowerSeries.coeff_map]
  rfl

/-- Highest vectors of tensor products of simple modules are eigenvectors of `H`, on which `k̃_λ`
acts by `q^{(λ,ω)}`. -/
theorem exists_algHom_highest (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {W : TypeOneModule C q} (hW : IsTensorOfSimples C q W) {ω : I → ℤ}
    {top : I × ℂˣ →₀ ℤ} (htop : IsHighestMonomial C q W ω top) {w : W}
    (hw : w ∈ QuantumAffine.weightSpace C q W ω) (h : ℂ) : ∃ χ : CartanHalf I →ₐ[ℂ] ℂ,
      (∀ y, χ (kTilde y) = Complex.exp (h * (weightPairing C y ω : ℂ))) ∧
      ∀ j (n : ℕ+), (qInt q (C.d j) • QuantumAffine.h C q j ⟨-(n : ℤ), by simp⟩) • w =
        χ (hNeg j n) • w := by
  have hb : ∀ x : I × ℕ+, ∃ c : ℂ,
      (qInt q (C.d x.1) • QuantumAffine.h C q x.1 ⟨-(x.2 : ℤ), by simp⟩) • w = c • w := fun x => by
    rcases eq_or_ne w 0 with rfl | hw0
    · exact ⟨0, by simp⟩
    · exact exists_smul_eq_of_mem_highest hC hind hq hW htop hw0 hw
        (smul_mem_weightSpace_of_mem_cartanPart
          ((cartanPart C q).smul_mem
            ⟨_, Algebra.subset_adjoin (.inr ⟨(x.1, _), rfl⟩), rfl⟩ _) hw)
  choose b hb using hb
  obtain ⟨κ, hκ⟩ : ∃ κ : Multiplicative (I → ℤ) →* ℂ,
      ∀ y, κ (.ofAdd y) = Complex.exp (h * (weightPairing C y ω : ℂ)) :=
    ⟨Complex.expMonoidHom.comp (AddMonoidHom.toMultiplicative ((AddMonoidHom.mulLeft h).comp
      ((Rat.castHom ℂ).toAddMonoidHom.comp
        (AddMonoidHom.mk' (weightPairing C · ω) fun y z => weightPairing_add_left y z ω)))),
      fun _ => rfl⟩
  refine ⟨AddMonoidAlgebra.liftNCAlgHom (MvPolynomial.aeval b) κ fun _ _ => Commute.all _ _,
    fun y => ?_, fun j n => ?_⟩
  · simp [kTilde, hκ]
  · rw [hb (j, n)]
    simp [hNeg]

/-- The pairs of an element of an algebra and its eigenvalue on a vector. -/
def eigenvaluePairs {A W : Type*} [Ring A] [Algebra ℂ A] [AddCommGroup W] [Module ℂ W] [Module A W]
    [IsScalarTower ℂ A W] (w : W) : Subalgebra ℂ (A × ℂ) where
  carrier := {p | p.1 • w = p.2 • w}
  mul_mem' {p r} hp hr := by
    have := IsScalarTower.to_smulCommClass (R := ℂ) (A := A) (M := W)
    change (p.1 * r.1) • w = (p.2 * r.2) • w
    rw [mul_smul, show r.1 • w = r.2 • w from hr, smul_comm, show p.1 • w = p.2 • w from hp,
      smul_smul, mul_comm]
  add_mem' {p r} hp hr := by
    change (p.1 + r.1) • w = (p.2 + r.2) • w
    rw [add_smul, add_smul, show p.1 • w = p.2 • w from hp, show r.1 • w = r.2 • w from hr]
  algebraMap_mem' c := by
    change algebraMap ℂ A c • w = c • w
    rw [algebraMap_smul]

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hgcd : Finset.univ.gcd C.d = 1)
  (hq : ¬ IsOfFinOrder q) {W : TypeOneModule C q} (hW : IsTensorOfSimples C q W) {ω : I → ℤ}
  {top : I × ℂˣ →₀ ℤ} (htop : IsHighestMonomial C q W ω top) {w : W} (hw0 : w ≠ 0)
  (hw : w ∈ QuantumAffine.weightSpace C q W ω) {χ : CartanHalf I →ₐ[ℂ] ℂ}
  (hχ : ∀ j (n : ℕ+), (qInt q (C.d j) • QuantumAffine.h C q j ⟨-(n : ℤ), by simp⟩) • w =
    χ (hNeg j n) • w)
include hC hind hgcd hq hW htop hw0 hw hχ

/-- The value of `h̃_{i,-m}` on a highest vector. -/
theorem map_hTilde (i : I) {m : ℕ} (hm : m ≠ 0) :
    χ (hTilde C q i m.toPNat') = qInt q (C.d i) * qInt (qPow C q i) m * baxterLog C q top i m := by
  have hm' : (m.toPNat' : ℕ) = m := by rw [Nat.toPNat'_coe, if_pos (Nat.pos_of_ne_zero hm)]
  have h1 := mem_of_expCoeff_mem (eigenvaluePairs w)
    (a := fun m => ((Checks.QuantumAffine.cartanLog C q i m, baxterLog C q top i m) :
      QuantumAffine C q × ℂ)) (fun n => ?_) m hm
  · change Checks.QuantumAffine.cartanLog C q i m • w = baxterLog C q top i m • w at h1
    have h2 : Checks.QuantumAffine.cartanLog C q i m • w =
        ((qInt q (C.d i) * qInt (qPow C q i) m)⁻¹ * χ (hTilde C q i m.toPNat')) • w := by
      rw [Checks.QuantumAffine.cartanLog, smul_assoc, Finset.sum_smul, hTilde, map_sum, hm',
        mul_smul, Finset.sum_smul]
      refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
      have h5 := hχ j m.toPNat'
      rw [show QuantumAffine.h C q j ⟨-(m.toPNat' : ℤ),
          neg_ne_zero.2 (Nat.cast_ne_zero.2 m.toPNat'.ne_zero)⟩ = hMode C q (-1) j m by
        rw [hMode, dif_neg hm]
        exact congrArg (QuantumAffine.h C q j) (Subtype.ext (by simp [hm']))] at h5
      rw [map_smul, smul_assoc _ (χ _), ← h5, mul_comm, mul_smul, smul_assoc]
    have h3 := smul_left_injective ℂ hw0 (h2.symm.trans h1)
    have h4 : qInt q (C.d i) * qInt (qPow C q i) m ≠ 0 := mul_ne_zero
      (qInt_ne_zero hq (Nat.cast_ne_zero.2 (C.d_pos i).ne'))
      (qInt_ne_zero (fun h => hq (h.of_pow (C.d_pos i).ne')) (Nat.cast_ne_zero.2 hm))
    rw [← h3, mul_inv_cancel_left₀ h4]
  · have h2 := Checks.QuantumAffine.cartanSeries_smul_highest hC hind hgcd hq hW htop hw i n
    rw [baxterSeries_eq_expUnit, coe_expUnit, PowerSeries.coeff_mk] at h2
    set a : ℕ → QuantumAffine C q × ℂ := fun m =>
      (Checks.QuantumAffine.cartanLog C q i m, baxterLog C q top i m)
    have e1 := map_expCoeff (AlgHom.fst ℂ (QuantumAffine C q) ℂ) a n
    have e2 := map_expCoeff (AlgHom.snd ℂ (QuantumAffine C q) ℂ) a n
    change (expCoeff a n).1 • w = (expCoeff a n).2 • w
    exact (congrArg (· • w) e1).trans (h2.trans (congrArg (· • w) e2.symm))

/-- The value of the series `Y_{i,a}` on a highest vector. -/
theorem map_yVariable {h : ℂ}
    (hκ : ∀ y, χ (kTilde y) = Complex.exp (h * (weightPairing C y ω : ℂ))) (i : I) (a : ℂˣ) :
    PowerSeries.map χ.toRingHom (yVariable C q i a) =
      (ratioUnit (Units.map (algebraMap ℂ ℂ).toMonoidHom (shiftConst C q h ω 0 i) *
          q ^ C.form C.twoRho (Pi.single i 1))
        (algebraMap ℂ ℂ ((a : ℂ) * ((q : ℂ) ^ C.d i)⁻¹))
        (algebraMap ℂ ℂ ((a : ℂ) * (q : ℂ) ^ C.d i))
        (modelSeries C q top 0 (fun x => x.2.elim0) i)
        (constantCoeff_modelSeries C q top 0 _ i) : PowerSeries ℂ) := by
  have hmodel : modelSeries C q top 0 (fun x => x.2.elim0) i = baxterSeries C q top i := by
    ext n
    simp [modelSeries, polyOf]
  have hr : ∀ (κ : ℂˣ) (G : PowerSeries ℂ) (hG : PowerSeries.constantCoeff G = 1),
      G = baxterSeries C q top i →
      (ratioUnit κ (algebraMap ℂ ℂ ((a : ℂ) * ((q : ℂ) ^ C.d i)⁻¹))
        (algebraMap ℂ ℂ ((a : ℂ) * (q : ℂ) ^ C.d i)) G hG : PowerSeries ℂ) =
        PowerSeries.C (κ : ℂ) * PowerSeries.mk (expCoeff fun r =>
          (((a : ℂ) * ((q : ℂ) ^ C.d i)⁻¹) ^ r - ((a : ℂ) * (q : ℂ) ^ C.d i) ^ r) *
            baxterLog C q top i r) := by
    rintro κ _ hG rfl
    have h1 := ofMul_ratioUnit_baxterSeries (C := C) (q := q) top (i, a)
    rw [← coe_expUnit, ← h1, toMul_ofMul, ratioUnit, ratioUnit, map_one, one_mul, mul_div_assoc,
      Units.val_mul]
    rfl
  rw [hr _ _ _ hmodel, yVariable, map_mul]
  refine congrArg₂ _ ?_ ?_
  · have h1 : weightPairing C (-Pi.single i 1) ω = -weightPairing C (Pi.single i 1) ω :=
      map_neg (AddMonoidHom.mk' (weightPairing C · ω) fun y z => weightPairing_add_left y z ω) _
    refine (PowerSeries.map_C _ _).trans (congrArg _ ?_)
    change χ _ = _
    rw [map_smul, hκ, h1, Units.val_mul, smul_eq_mul, mul_comm]
    refine congrArg (· * _) ?_
    change _ = (shiftConst C q h ω 0 i : ℂ)
    rw [coe_shiftConst]
    simp
  · ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    refine (map_expCoeff χ _ n).trans (ComparisonTheorems.QuantumAffine.expCoeff_congr (fun m hm => ?_) n)
    have h1 := sub_inv_mul_qInt q (C.d i)
    have h2 := sub_inv_mul_qInt (qPow C q i) m
    rw [map_smul, map_hTilde hC hind hgcd hq hW htop hw0 hw hχ i hm, smul_eq_mul]
    simp only [qPow, zpow_neg, zpow_natCast, Units.val_pow_eq_pow_val,
      Units.val_inv_eq_inv_val] at *
    linear_combination (-(a : ℂ) ^ m * baxterLog C q top i m) * (h1 * qInt (q ^ C.d i) m + h2)

/-- The value of the series `χ_q(V)` on a highest vector is the q-character of `V` with
`Y_{i,a}` replaced by `q^{(2ρ, ω_i)} q^{-(ω_i, ω)} f_i(z a q_i⁻¹) / f_i(z a q_i)`. -/
theorem map_traceCharacter {h : ℂ}
    (hκ : ∀ y, χ (kTilde y) = Complex.exp (h * (weightPairing C y ω : ℂ)))
    (V : TypeOneModule C q) : PowerSeries.map χ.toRingHom (traceCharacter C q V) =
      eigenSeries C q h ω top 0 (fun i => q ^ C.form C.twoRho (Pi.single i 1))
        (fun x => x.2.elim0) V := by
  have hF : ∀ (x : I × ℂˣ →₀ ℤ) (r : I × ℂˣ → (PowerSeries ℂ)ˣ),
      (∀ p, PowerSeries.map χ.toRingHom (yVariable C q p.1 p.2) = r p) →
      PowerSeries.map χ.toRingHom (yMonomial C q (.ofAdd x)) =
        (x.prod fun p e => r p ^ e : (PowerSeries ℂ)ˣ) := fun x r hr => by
    let F := ((PowerSeries.map χ.toRingHom).toMonoidHom.comp (yMonomial C q)).toHomUnits
    have h1 : ∀ p e, F (.ofAdd (Finsupp.single p e)) = r p ^ e := fun p e => by
      rw [← Finsupp.smul_single_one, ofAdd_zsmul, map_zpow]
      exact congrArg (· ^ e) (Units.ext ((congrArg _ (yMonomial_single C q p.1 p.2)).trans (hr p)))
    change ((F (.ofAdd x) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = _
    conv_lhs => rw [← Finsupp.sum_single x, Finsupp.sum, ofAdd_sum, map_prod]
    exact congrArg _ (Finset.prod_congr rfl fun p _ => h1 p _)
  rw [traceCharacter_eq_lift hC hind hgcd hq, AddMonoidAlgebra.lift_apply, map_finsuppSum,
    eigenSeries, ratioSum]
  refine Finsupp.sum_congr fun x _ => ?_
  rw [Algebra.smul_def, map_mul, eq_intCast, map_intCast]
  exact congrArg _ (hF x _ fun p => map_yVariable hC hind hgcd hq hW htop hw0 hw hχ hκ p.1 p.2)

omit hC hind hgcd hw0 in
/-- **The transfer matrix of the universal R-matrix acts on highest vectors by `χ_q(V)`**, at the
twist `q^{2ρ}`. -/
theorem transferMatrix_highest (hC : C.IsSimple) {h : ℂ} (hh : Complex.exp h = q)
    (hκ : ∀ y, χ (kTilde y) = Complex.exp (h * (weightPairing C y ω : ℂ)))
    (V : TypeOneModule C q) (m : ℕ) :
    (transferMatrix C q hh (QuantumAffine.Borel.restrict C q V)
        (fun i => q ^ C.form C.twoRho (Pi.single i 1)) m).1 W w =
      χ (PowerSeries.coeff m (traceCharacter C q V)) • w := by
  obtain ⟨hfin, hind, i₀, hi₀⟩ := hC
  have hgcd : Finset.univ.gcd C.d = 1 :=
    Nat.dvd_one.1 (hi₀ ▸ Finset.gcd_dvd (Finset.mem_univ i₀))
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [map_zero, smul_zero]
  obtain ⟨e₀, f₀, hΘ⟩ := exists_isRaisingIntertwiner_quasiRMatrix
    (existsUnique_quasiRMatrix hfin hind hq).exists
  rw [FurtherTheory.TransferNaturality.transferMatrix_eq_torusSum]
  refine (torusSum_twistedTrace_highest hfin hind hgcd hq hh hΘ hW htop hw V _ m).trans ?_
  rw [← map_traceCharacter hfin hind hgcd hq hW htop hw0 hw hχ hκ, PowerSeries.coeff_map]
  rfl

end Published5.QCharacterTrace
