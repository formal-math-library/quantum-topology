/-
The action of the quantum loop algebra given by the formulas of Gautam and Toledano Laredo.
-/
import Canon.Lemmas.Analysis.RationalSeriesGeometric
import Canon.Lemmas.QuantumGroup.GTL.Contour
import Canon.Lemmas.QuantumGroup.GTL.Expansion
import Canon.Lemmas.QuantumGroup.GTL.Loop
import Canon.QuantumGroup.Yangian.GautamToledanoLaredo
import Mathlib.LinearAlgebra.Lagrange

/-!
# The action given by the formulas

`GTL.loopHom` is the homomorphism from the quantum affine algebra.  Moved to any representation
through which `ρ` factors it is the action of `Yangian.IsGTLAction`, and the only one.
-/

noncomputable section

open Filter Topology Finset
open scoped Real

namespace QuantumGroup.GTL

open Yangian

/-- The coefficient of `uⁿ` of a power, from the coefficients below `n`. -/
theorem coeff_pow_congr {R : Type*} [Semiring R] {f g : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 0) (hg : PowerSeries.constantCoeff g = 0) {n : ℕ}
    (h : ∀ m < n, PowerSeries.coeff m f = PowerSeries.coeff m g) {l : ℕ} (hl : l ≠ 1) :
    PowerSeries.coeff n (f ^ l) = PowerSeries.coeff n (g ^ l) := by
  rcases l with _ | _ | l
  · simp
  · exact absurd rfl hl
  have hlow : ∀ k, ∀ m < n, PowerSeries.coeff m (f ^ k) = PowerSeries.coeff m (g ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro m hm
      simp only [pow_succ, PowerSeries.coeff_mul]
      refine sum_congr rfl fun x hx => ?_
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      rw [ih _ (by omega), h _ (by omega)]
  rw [pow_succ f (l + 1), pow_succ g (l + 1)]
  simp only [PowerSeries.coeff_mul]
  refine sum_congr rfl fun x hx => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  have z : ∀ f : PowerSeries R, PowerSeries.constantCoeff f = 0 →
      PowerSeries.coeff 0 (f ^ (l + 1)) = 0 := fun f hf => by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hf, zero_pow (by omega)]
  rcases eq_or_ne x.1 0 with h1 | h1
  · rw [h1, z f hf, z g hg, zero_mul, zero_mul]
  rcases eq_or_ne x.2 0 with h2 | h2
  · rw [h2, PowerSeries.coeff_zero_eq_constantCoeff_apply, hf,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hg, mul_zero, mul_zero]
  rw [hlow _ _ (by omega), h _ (by omega)]

/-- The coefficient of an exponential determines the last exponent. -/
theorem eq_of_expCoeff_eq {R : Type*} [Ring R] [Algebra ℂ R] {a b : ℕ → R} {n : ℕ} (hn : n ≠ 0)
    (h : ∀ m < n, a m = b m)
    (he : QuantumAffine.expCoeff a n = QuantumAffine.expCoeff b n) : a n = b n := by
  unfold QuantumAffine.expCoeff at he
  have h1 : 1 ∈ range (n + 1) := mem_range.2 (by omega)
  rw [← add_sum_erase _ _ h1, ← add_sum_erase _ _ h1, sum_congr rfl fun l hl => by
    rw [coeff_pow_congr (g := PowerSeries.mk fun m => if m = 0 then 0 else b m)
      (by simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply])
      (by simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply])
      (fun m hm => by simp [h m hm]) (mem_erase.1 hl).1]] at he
  simpa [hn] using add_right_cancel he

universe u v w

variable {I : Type u} {C : CartanDatum I} {q : ℂˣ}

/-- **Maps out of the quantum loop algebra that agree on the currents and on the `φ^±` agree.** -/
theorem algHom_eq_of_phi {B : Type*} [Ring B] [Algebra ℂ B]
    (hq : ∀ i, (QuantumAffine.qPow C q i : ℂ) - ((QuantumAffine.qPow C q i)⁻¹ : ℂˣ) ≠ 0)
    {f g : QuantumAffine C q →ₐ[ℂ] B}
    (hx : ∀ s i k, f (QuantumAffine.x C q s i k) = g (QuantumAffine.x C q s i k))
    (hc : f (QuantumAffine.cHalf C q 1) = g (QuantumAffine.cHalf C q 1))
    (hphi : ∀ (s : ℤˣ) (i : I) (n : ℕ),
      f (QuantumAffine.phi C q s i ((s : ℤ) * n)) = g (QuantumAffine.phi C q s i ((s : ℤ) * n))) :
    f = g := by
  have hk : ∀ s i, f (QuantumAffine.k C q s i) = g (QuantumAffine.k C q s i) := fun s i => by
    simpa [QuantumAffine.phi_zero] using hphi s i 0
  refine QuantumAffine.algHom_ext fun a => ?_
  rcases a with ⟨s, i, k⟩ | ⟨i, r⟩ | ⟨s, i⟩ | s
  · exact hx s i k
  · obtain ⟨r, hr⟩ := r
    obtain ⟨s, hs⟩ : ∃ s : ℤˣ, r = (s : ℤ) * r.natAbs := by
      rcases lt_or_gt_of_ne hr with h | h
      · exact ⟨-1, by simp [abs_of_neg h]⟩
      · exact ⟨1, by simp [abs_of_pos h]⟩
    set n := r.natAbs
    set a : ℕ → FreeAlgebra ℂ (QuantumAffine.Gen I) := fun m =>
      if hm : m = 0 then 0
      else (((s : ℤ) : ℂ) * ((QuantumAffine.qPow C q i : ℂ) -
        ((QuantumAffine.qPow C q i)⁻¹ : ℂˣ))) •
          QuantumAffine.freeH i ⟨(s : ℤ) * m, mul_ne_zero s.ne_zero (Nat.cast_ne_zero.2 hm)⟩
    have hexp : ∀ m : ℕ, QuantumAffine.expCoeff (fun j => f (QuantumAffine.mk C q (a j))) m =
        QuantumAffine.expCoeff (fun j => g (QuantumAffine.mk C q (a j))) m := by
      intro m
      have hsm : 0 ≤ (s : ℤ) * ((s : ℤ) * m) := by
        rw [← mul_assoc, Int.units_coe_mul_self, one_mul]; positivity
      have e := hphi s i m
      rw [QuantumAffine.phi, QuantumAffine.freePhi, if_pos hsm, map_mul, map_mul, map_mul,
        show ((s : ℤ) * ((s : ℤ) * m)).toNat = m by
          rw [← mul_assoc, Int.units_coe_mul_self, one_mul, Int.toNat_natCast],
        map_expCoeff, map_expCoeff, map_expCoeff] at e
      have hu : f (QuantumAffine.k C q (-s) i) * f (QuantumAffine.k C q s i) = 1 := by
        rw [← map_mul, ← neg_neg s, neg_neg (-s), QuantumAffine.k_mul_k_neg (-s) i |>.trans rfl,
          map_one]
      have hu' : g (QuantumAffine.k C q (-s) i) * g (QuantumAffine.k C q s i) = 1 := by
        rw [← hk, ← hk, hu]
      have := congrArg (f (QuantumAffine.k C q (-s) i) * ·) e
      simp only [← mul_assoc] at this
      rw [show f (QuantumAffine.k C q (-s) i) * f (QuantumAffine.mk C q (QuantumAffine.freeK s i))
        = 1 from hu, one_mul, hk (-s) i,
        show g (QuantumAffine.k C q (-s) i) * g (QuantumAffine.mk C q (QuantumAffine.freeK s i))
        = 1 from hu', one_mul] at this
      exact this
    have key : ∀ m, f (QuantumAffine.mk C q (a m)) = g (QuantumAffine.mk C q (a m)) := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        rcases eq_or_ne m 0 with rfl | hm
        · simp [a]
        · exact eq_of_expCoeff_eq hm ih (hexp m)
    have hn : n ≠ 0 := Int.natAbs_ne_zero.2 hr
    have := key n
    simp only [a, dif_neg hn, map_smul] at this
    have e := smul_right_injective B
      (mul_ne_zero (Int.cast_ne_zero.2 s.ne_zero) (hq i)) this
    simpa [QuantumAffine.freeH, ← hs] using e
  · exact hk s i
  · rcases Int.units_eq_one_or s with rfl | rfl
    · exact hc
    · have h1 : QuantumAffine.cHalf C q (-1) * QuantumAffine.cHalf C q 1 = 1 := by
        rw [QuantumAffine.cHalf, QuantumAffine.cHalf, ← map_mul, ← map_one (QuantumAffine.mk C q)]
        exact QuantumAffine.mk_eq_of_rel (.inl ⟨-1, by simp, rfl⟩)
      have h2 : QuantumAffine.cHalf C q 1 * QuantumAffine.cHalf C q (-1) = 1 := by
        rw [QuantumAffine.cHalf, QuantumAffine.cHalf, ← map_mul, ← map_one (QuantumAffine.mk C q)]
        exact QuantumAffine.mk_eq_of_rel (.inl ⟨1, rfl, rfl⟩)
      refine left_inv_eq_right_inv (a := f (QuantumAffine.cHalf C q 1)) ?_ ?_
      · rw [← map_mul]; exact (congrArg f h1).trans (map_one f)
      · rw [hc, ← map_mul]; exact (congrArg g h2).trans (map_one g)

variable {ħ : ℂ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [FiniteDimensional ℂ A]
  [CompleteSpace A] {ρ : Yangian C ħ →ₐ[ℂ] A} {P : I → Finset ℂ} {K : ℕ} {c : Bool → I → ℂ}

omit [CompleteSpace A] in
/-- The image of `ξ_{i,0}` is semisimple with eigenvalues in `d_i ℤ`. -/
theorem exists_aeval_xiSeq_zero (ρ : Yangian C ħ →ₐ[ℂ] A) (i : I) :
    ∃ S : Finset ℤ, Polynomial.aeval (xiSeq ρ i 0)
      (∏ m ∈ S, (Polynomial.X - Polynomial.C ((C.d i : ℂ) * m))) = 0 := by
  have hd : (C.d i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
  have hp : (C.pairing i i : ℂ) = 2 * C.d i := by
    rw [CartanDatum.pairing, C.cartan_diag]
    push_cast
    ring
  have h0 : ∀ s, xiSeq ρ i 0 * xSeq ρ s i 0 =
      xSeq ρ s i 0 * xiSeq ρ i 0 + (sgn s * (2 * C.d i)) • xSeq ρ s i 0 := fun s => by
    rw [← hp]; exact xiSeq_zero_mul_xSeq ρ s i i 0
  set h : A := (C.d i : ℂ)⁻¹ • xiSeq ρ i 0 with hh
  have t : IsTriple (LinearMap.mulLeft ℂ ((C.d i : ℂ)⁻¹ • xSeq ρ true i 0))
      (LinearMap.mulLeft ℂ (xSeq ρ false i 0)) (LinearMap.mulLeft ℂ h) := by
    refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩
    · simp only [LinearMap.mulLeft_apply, hh, smul_mul_assoc, mul_smul_comm, ← mul_assoc, h0 true,
        add_mul, smul_add, smul_smul, sgn, if_true]
      congr 2
      field_simp
    · simp only [LinearMap.mulLeft_apply, hh, smul_mul_assoc, mul_smul_comm, ← mul_assoc, h0 false,
        add_mul, smul_add, smul_smul, sgn, if_false, Bool.false_eq_true]
      rw [sub_eq_add_neg, ← neg_smul]
      congr 2
      field_simp
    · have e := xSeq_commutator ρ i i 0 0
      rw [if_pos rfl, add_zero, sub_eq_iff_eq_add] at e
      simp only [LinearMap.mulLeft_apply, hh, smul_mul_assoc, mul_smul_comm, ← mul_assoc, e,
        add_mul, smul_add]
      abel
  obtain ⟨S, hS⟩ := t.exists_aeval_eq_zero
  refine ⟨S, ?_⟩
  have he : ∀ f : Polynomial ℂ, Polynomial.aeval (LinearMap.mulLeft ℂ h) f 1 =
      Polynomial.aeval h f := fun f => by
    rw [show LinearMap.mulLeft ℂ h = Algebra.lmul ℂ A h from rfl, Polynomial.aeval_algHom_apply]
    simp
  have h1 : Polynomial.aeval h (∏ m ∈ S, (Polynomial.X - Polynomial.C (m : ℂ))) = 0 := by
    rw [← he, hS, LinearMap.zero_apply]
  have hcomp : (∏ m ∈ S, (Polynomial.X - Polynomial.C ((C.d i : ℂ) * m))) =
      ((C.d i : ℂ) ^ S.card) • (∏ m ∈ S, (Polynomial.X - Polynomial.C (m : ℂ))).comp
        (Polynomial.C (C.d i : ℂ)⁻¹ * Polynomial.X) := by
    rw [Polynomial.prod_comp, Polynomial.smul_eq_C_mul, map_pow, ← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun m _ => ?_
    rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, mul_sub, ← mul_assoc,
      ← Polynomial.C_mul, mul_inv_cancel₀ hd, Polynomial.C_1, one_mul, ← Polynomial.C_mul]
  rw [hcomp, map_smul, Polynomial.aeval_comp, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    ← Algebra.smul_def, ← hh, h1, smul_zero]

section Hom

variable (h : IsPoleBound ρ P K) (hP : ∀ i, Complex.IsNonCongruent (P i : Set ℂ))
  (hq : (q : ℂ) = Complex.exp (π * Complex.I * ħ)) (hħ : ∀ r : ℚ, ħ ≠ r)
  (hc : ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2)

/-- The homomorphism from the quantum affine algebra. -/
def loopHom : QuantumAffine C q →ₐ[ℂ] A :=
  QuantumAffine.lift (loopGen q ρ P K c) (h.lift_rel hP (fun i => h.hasSum_loopPsi (hP i))
    (fun i => h.residueSum_zero (hP i)) hq hħ hc)

/-- The value on a current. -/
theorem loopHom_x (s : ℤˣ) (i : I) (k : ℤ) :
    loopHom h hP hq hħ hc (QuantumAffine.x C q s i k) = loopX ρ P K c (signBool s) i k := by
  simp [loopHom, QuantumAffine.x, QuantumAffine.freeX, loopGen]

/-- The value on `c^{1/2}`. -/
theorem loopHom_cHalf (s : ℤˣ) : loopHom h hP hq hħ hc (QuantumAffine.cHalf C q s) = 1 := by
  simp [loopHom, QuantumAffine.cHalf, QuantumAffine.freeC, loopGen]

/-- The value on the Cartan–Drinfeld elements. -/
theorem loopHom_phi (s : ℤˣ) (i : I) (n : ℕ) :
    loopHom h hP hq hħ hc (QuantumAffine.phi C q s i ((s : ℤ) * n)) =
      (loopPsi ρ P K (signBool s) i n : A) := by
  rw [loopHom, QuantumAffine.phi, QuantumAffine.lift_mk, lift_freePhi hq hħ,
    ← mul_assoc, Int.units_coe_mul_self, one_mul, if_pos (by positivity), Int.toNat_natCast]

/-- The values lie in the image of the Yangian. -/
theorem loopHom_mem_range (a : QuantumAffine C q) : loopHom h hP hq hħ hc a ∈ ρ.range := by
  obtain ⟨u, rfl⟩ := QuantumAffine.mk_surjective a
  rw [loopHom, QuantumAffine.lift_mk]
  exact lift_loopGen_mem_range u

end Hom

variable {V : Type v} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V] {π' : A →ₐ[ℂ] Module.End ℂ V}

omit [FiniteDimensional ℂ A] [CompleteSpace A] in
/-- The operators of the module, through `ρ`. -/
theorem map_xSeq (hπ : ∀ y, π' (ρ y) = Algebra.lsmul ℂ ℂ V y) (s : Bool) (i : I) (r : ℕ) :
    π' (xSeq ρ s i r) = xOp C ħ V s i r :=
  hπ _

omit [FiniteDimensional ℂ A] [CompleteSpace A] in
/-- The value of `ξ_i(u)` on the module. -/
theorem IsPoleBound.xiField_eq (h : IsPoleBound ρ P K)
    (hπ : ∀ y, π' (ρ y) = Algebra.lsmul ℂ ℂ V y) (i : I) {u : ℂ} (hu : u ∉ P i) :
    xiField C ħ V i u = π' (xiVal ρ P K i u) := by
  have had := (h.xiSeq_adapted i).map π'.toLinearMap
  rw [xiField, show xiOp C ħ V i = fun r => π'.toLinearMap (xiSeq ρ i r) from
      funext fun r => (hπ _).symm,
          show RationalSeries.value (fun r => π'.toLinearMap (xiSeq ρ i r)) u =
      π'.toLinearMap (evalSeq (xiSeq ρ i) (resolvent (P i) K u)) from
      (had.value_eq hu).trans (map_evalSeq π'.toLinearMap _ _).symm, evalSeq_resolvent]
  simp [xiVal, xiPart]

omit [FiniteDimensional ℂ A] [CompleteSpace A] in
/-- The value of `x^±_i(u)` on the module. -/
theorem IsPoleBound.xField_eq (h : IsPoleBound ρ P K)
    (hπ : ∀ y, π' (ρ y) = Algebra.lsmul ℂ ℂ V y) (s : Bool) (i : I) {u : ℂ} (hu : u ∉ P i) :
    xField C ħ V s i u =
      π' (ħ • ∑ p ∈ P i, ∑ l ∈ range K, ((u - p) ^ (l + 1))⁻¹ • xPart ρ P K s i p l) := by
  have had := (h s i).map π'.toLinearMap
  rw [xField, show xOp C ħ V s i = fun r => π'.toLinearMap (xSeq ρ s i r) from
      funext fun r => (hπ _).symm,
          show RationalSeries.value (fun r => π'.toLinearMap (xSeq ρ s i r)) u =
      π'.toLinearMap (evalSeq (xSeq ρ s i) (resolvent (P i) K u)) from
      (had.value_eq hu).trans (map_evalSeq π'.toLinearMap _ _).symm, evalSeq_resolvent]
  simp [xPart]

/-- An exponential on an eigenvector. -/
theorem apply_exp_of_eigen (x : A) {μ : ℂ} {w : V} (hw : π' x w = μ • w)
    (L : V →ₗ[ℂ] ℂ) : L (π' (NormedSpace.exp x) w) = Complex.exp μ * L w := by
  set Λ : A →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    (L ∘ₗ (LinearMap.applyₗ w) ∘ₗ π'.toLinearMap)
  have hpow : ∀ n : ℕ, π' (x ^ n) w = μ ^ n • w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, map_mul, Module.End.mul_apply, hw, map_smul, ih, smul_smul,
        pow_succ']
  have h1 := Λ.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) x)
  have h2 := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) μ).mul_right (L w))
  rw [← Complex.exp_eq_exp_ℂ] at h2
  refine h1.unique (h2.congr_fun fun n => ?_)
  simp [Λ, hpow, mul_assoc, -map_pow]

/-- **The coefficients of `g^±_i(u) x^±_i(u)`.** -/
theorem IsPoleBound.gxCoeff_eq (h : IsPoleBound ρ P K)
    (hπ : ∀ y, π' (ρ y) = Algebra.lsmul ℂ ℂ V y) (s : Bool) (i : I) {m : ℂ} {v : V}
    (hv : xi C ħ i 0 • v = ((C.d i : ℂ) * m) • v) (φ : Module.Dual ℂ V) {z : ℂ}
    (hz : z ∉ P i) (hz' : z ∈ regSet (sgn s) (P i)) :
    gxCoeff C ħ s i m φ v z = φ (π' ((gCartan ρ P K (sgn s) i z : A) *
      (ħ • ∑ p ∈ P i, ∑ l ∈ range K, ((z - p) ^ (l + 1))⁻¹ • xPart ρ P K s i p l)) v) := by
  set η := sgn s
  set X : A := ħ • ∑ p ∈ P i, ∑ l ∈ range K, ((z - p) ^ (l + 1))⁻¹ • xPart ρ P K s i p l
  set μ := (C.d i : ℂ) * (m + 2 * η)
  have hv' : π' (xiSeq ρ i 0) v = ((C.d i : ℂ) * m) • v := by rw [xiSeq, hπ]; exact hv
  have hM : ∀ f : Polynomial ℂ, xiSeq ρ i 0 * evalSeq (xSeq ρ s i) f =
      evalSeq (xSeq ρ s i) f * xiSeq ρ i 0 + (η * (2 * C.d i)) • evalSeq (xSeq ρ s i) f := by
    intro f
    induction f using Polynomial.induction_on' with
    | add a b ha hb =>
      simp only [map_add, mul_add, add_mul, smul_add, ha, hb]
      abel
    | monomial n b =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul,
        evalSeq_X_pow, mul_smul_comm, smul_mul_assoc, smul_comm _ b, ← smul_add,
        xiSeq_zero_mul_xSeq, CartanDatum.pairing, C.cartan_diag]
      push_cast
      rw [show η * (2 * (C.d i : ℂ)) = sgn s * ((C.d i : ℂ) * 2) by simp only [η]; ring]
  have hw : π' (xiSeq ρ i 0) (π' X v) = μ • π' X v := by
    simp only [X, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, smul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun l _ => ?_
    rw [← Module.End.mul_apply, ← map_mul, xPart, part, hM, map_add, map_mul, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, hv', map_smul,
      ← add_smul, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    simp only [μ]
    ring
  have hN : ∀ N : ℕ, Complex.exp (η * (ħ * C.d i * (m + 2 * η)) *
        ((Real.eulerMascheroniConstant : ℂ) - (harmonic N : ℂ))) *
      φ (((List.range N).map fun n : ℕ => xiField C ħ V i (z + η * (n + 1))).prod
        (xField C ħ V s i z v)) =
      φ (π' (((regPartial η (xiCartan ρ P K i) (xiResidue ρ i) N z : cartan ρ) : A) * X) v) := by
    intro N
    set cN := η * ((Real.eulerMascheroniConstant : ℂ) - (harmonic N : ℂ))
    set Pr : cartan ρ := ∏ n ∈ range N, xiCartan ρ P K i (z + η * (n + 1))
    have hlist : ((List.range N).map fun n : ℕ => xiField C ħ V i (z + η * (n + 1))).prod =
        π' (Pr : A) := by
      rw [show Pr = ((List.range N).map fun n : ℕ => xiCartan ρ P K i (z + η * (n + 1))).prod by
          simp only [Pr]
          rw [← List.prod_toFinset _ (List.nodup_range), List.toFinset_range],
        SubmonoidClass.coe_list_prod, map_list_prod, List.map_map, List.map_map]
      refine congrArg _ (List.map_congr_left fun n _ => ?_)
      simp only [Function.comp_apply, coe_xiCartan]
      exact h.xiField_eq hπ i (hz' n)
    have hexp : ((NormedSpace.exp (cN • xiResidue ρ i) : cartan ρ) : A) =
        NormedSpace.exp (cN • ħ • xiSeq ρ i 0) := by
      let := NormedAlgebra.restrictScalars ℚ ℂ (cartan ρ)
      let := NormedAlgebra.restrictScalars ℚ ℂ A
      exact NormedSpace.map_exp (cartan ρ).val continuous_subtype_val (cN • xiResidue ρ i)
    rw [hlist, h.xField_eq hπ s i hz, regPartial_of_sign (sgn_eq_one_or s),
      mul_comm (NormedSpace.exp _) Pr,
      MulMemClass.coe_mul, mul_assoc, map_mul, map_mul, Module.End.mul_apply,
      Module.End.mul_apply, hexp]
    have := apply_exp_of_eigen (π' := π') (cN • ħ • xiSeq ρ i 0) (μ := cN * ħ * μ)
      (w := π' X v) (by rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hw,
        smul_smul, smul_smul, mul_assoc]) (φ ∘ₗ π' (Pr : A))
    simp only [LinearMap.coe_comp, Function.comp_apply] at this
    rw [this]
    congr 2
    simp only [cN, μ]
    ring
  refine Tendsto.limUnder_eq (Tendsto.congr (fun N => (hN N).symm) ?_)
  set Λ : A →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    (φ ∘ₗ (LinearMap.applyₗ v) ∘ₗ π'.toLinearMap)
  exact (Λ.continuous.tendsto _).comp ((((incl ρ).continuous.tendsto _).comp
    ((h.isRegular_xiCartan i).tendsto_regProd (sgn_eq_one_or s) hz')).mul_const X)

omit [CompleteSpace A] in
/-- The coefficients of the monodromy. -/
theorem IsPoleBound.monodromyCoeff_eq (h : IsPoleBound ρ P K)
    (hπ : ∀ y, π' (ρ y) = Algebra.lsmul ℂ ℂ V y) (i : I) (φ : Module.Dual ℂ V) (v : V) {u : ℂ}
    (hu : u ∈ perSet (P i)) :
    monodromyCoeff C ħ i φ v u = φ (π' (sCartan ρ P K i u : A) v) := by
  refine Tendsto.limUnder_eq ?_
  set Λ : A →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    (φ ∘ₗ (LinearMap.applyₗ v) ∘ₗ π'.toLinearMap)
  refine Tendsto.congr (fun N => ?_) ((Λ.continuous.tendsto _).comp
    (((incl ρ).continuous.tendsto _).comp ((h.isRegular_xiCartan i).tendsto_monodromy hu)))
  simp only [Function.comp_apply, Λ, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp,
    AlgHom.toLinearMap_apply, LinearMap.applyₗ_apply_apply, incl_apply, window_eq_mul]
  congr 2
  have hside : ∀ η : ℂ, η = 1 ∨ η = -1 → shiftedProduct C ħ V i u η N =
      π' ((∏ n ∈ range N, xiCartan ρ P K i (u + η * (n + 1)) : cartan ρ) : A) := by
    intro η hη
    rw [shiftedProduct, ← List.toFinset_range, List.prod_toFinset _ List.nodup_range,
      SubmonoidClass.coe_list_prod, map_list_prod, List.map_map, List.map_map]
    refine congrArg _ (List.map_congr_left fun n _ => ?_)
    simp only [Function.comp_apply, coe_xiCartan]
    exact h.xiField_eq hπ i (perSet_subset_regSet hη _ hu n)
  rw [hside 1 (Or.inl rfl), hside (-1) (Or.inr rfl),
    h.xiField_eq hπ i (by simpa using add_intCast_notMem_of_mem_perSet hu 0), ← coe_xiCartan,
    MulMemClass.coe_mul, MulMemClass.coe_mul, map_mul, map_mul]

/-- **The contour integrals of a current.** -/
theorem IsPoleBound.eventually_apply_loopX (h : IsPoleBound ρ P K)
    (hπ : ∀ y, π' (ρ y) = Algebra.lsmul ℂ ℂ V y) {i : I}
    (hP : Complex.IsNonCongruent (P i : Set ℂ)) (s : Bool) (k : ℤ) {m : ℂ} {v : V}
    (hv : xi C ħ i 0 • v = ((C.d i : ℂ) * m) • v) (φ : Module.Dual ℂ V) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), φ (π' (loopX ρ P K c s i k) v) = c s i *
      ∑ᶠ p ∈ RationalSeries.poles (xOp C ħ V s i),
        (2 * π * Complex.I)⁻¹ * ∮ z in C(p, ε),
          Complex.exp (2 * π * Complex.I * k * z) * gxCoeff C ħ s i m φ v z := by
  classical
  set Λ : A →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    (φ ∘ₗ (LinearMap.applyₗ v) ∘ₗ π'.toLinearMap)
  have had : IsAdapted (xOp C ħ V s i) (P i) K := by
    rw [show xOp C ħ V s i = fun r => π'.toLinearMap (xSeq ρ s i r) from
      funext fun r => (hπ _).symm]
    exact (h s i).map _
  set S := (P i).filter fun p => p ∈ RationalSeries.poles (xOp C ħ V s i)
  have hS : RationalSeries.poles (xOp C ħ V s i) = (S : Set ℂ) := by
    ext p
    simpa [S] using fun hp => had.poles_subset hp
  set G := gCartan ρ P K (sgn s) i
  set g : ℂ → ℕ → ℂ → ℂ := fun q l z => (ħ * cycExp (k * z)) *
    Λ ((G z : A) * xPart ρ P K s i q l)
  have hGan : ∀ p ∈ P i, AnalyticAt ℂ G p := fun p hp =>
    (h.isRegular_xiCartan i).analyticAt_regProd (sgn_eq_one_or s)
      (mem_regSet_of_mem hP (sgn_eq_one_or s) hp)
  have hg : ∀ p ∈ P i, ∀ q ∈ P i, ∀ l, AnalyticAt ℂ (g q l) p := fun p hp q _ l =>
    (analyticAt_const.mul ((analyticAt_cycExp _).comp_of_eq (f := fun z => (k : ℂ) * z)
      (by fun_prop) rfl)).mul ((Λ.analyticAt _).comp ((analyticAt_incl (hGan p hp)).mul
        analyticAt_const))
  have hev : ∀ p ∈ P i, ∀ᶠ ε in 𝓝[>] (0 : ℝ), (2 * π * Complex.I)⁻¹ * (∮ z in C(p, ε),
      Complex.exp (2 * π * Complex.I * k * z) * gxCoeff C ħ s i m φ v z) =
      ∑ l ∈ range K, jet (g p l) p l := by
    intro p hp
    have hgood : ∀ᶠ z in 𝓝[≠] p, z ∉ P i ∧ z ∈ regSet (sgn s) (P i) := by
      refine Filter.Eventually.and ?_ (nhdsWithin_le_nhds
        ((isOpen_regSet (sgn_eq_one_or s) _).mem_nhds
          (mem_regSet_of_mem hP (sgn_eq_one_or s) hp)))
      filter_upwards [eventually_mem_perSet (P i) p] with z hz hmem
      exact hz z hmem 0 (by simp)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hgood)
    filter_upwards [eventually_circleIntegral_partialFractions (P i) hp K (hg p hp),
      Ioo_mem_nhdsGT hr] with ε hint hε
    rw [← hint, smul_eq_mul]
    congr 1
    refine circleIntegral.integral_congr hε.1.le fun z hz => ?_
    obtain ⟨hz1, hz2⟩ := hball (by rw [Metric.mem_sphere.1 hz]; exact hε.2)
      (Metric.ne_of_mem_sphere hz hε.1.ne')
    simp only [g, smul_eq_mul]
    rw [h.gxCoeff_eq hπ s i hv φ hz1 hz2, cycExp]
    simp only [map_smul, map_sum, mul_sum, LinearMap.smul_apply, LinearMap.sum_apply,
      mul_smul_comm, smul_eq_mul, Λ, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp,
      AlgHom.toLinearMap_apply, LinearMap.applyₗ_apply_apply, Function.comp_apply]
    refine sum_congr rfl fun q _ => sum_congr rfl fun l _ => ?_
    rw [mul_assoc (2 * (π : ℂ) * Complex.I) (k : ℂ) z]
    ring
  have hS' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ S, (2 * π * Complex.I)⁻¹ * (∮ z in C(p, ε),
      Complex.exp (2 * π * Complex.I * k * z) * gxCoeff C ħ s i m φ v z) =
      ∑ l ∈ range K, jet (g p l) p l := by
    rw [Filter.eventually_all_finset]
    exact fun p hp => hev p (mem_filter.1 hp).1
  filter_upwards [hS'] with ε hε
  rw [hS, finsum_mem_coe_finset, sum_congr rfl hε]
  have hterm : ∀ p ∈ P i, ∀ l, jet (g p l) p l = ħ *
      Λ (jet (fun u => (current ρ P K s i k u : A)) p l * xPart ρ P K s i p l) := by
    intro p hp l
    have hcur := analyticAt_incl (h.analyticAt_current hP s (k : ℂ) hp)
    have he : g p l = fun u => (ħ • Λ.comp ((ContinuousLinearMap.mul ℂ A).flip
        (xPart ρ P K s i p l))) (current ρ P K s i k u : A) := by
      funext u
      simp only [g, current, G, SetLike.val_smul, map_smul, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
      ring
    rw [he, jet_clm _ hcur]
    rfl
  have hmiss : ∀ p ∈ P i, p ∉ S → ∀ l, π' (xPart ρ P K s i p l) = 0 := by
    intro p hp hpS l
    rw [show π' (xPart ρ P K s i p l) = part (fun r => π'.toLinearMap (xSeq ρ s i r)) (P i) K p l
      from map_part π'.toLinearMap p l]
    simp only [AlgHom.toLinearMap_apply, map_xSeq hπ]
    exact had.part_eq_zero_of_notMem (fun hmem => hpS (mem_filter.2 ⟨hp, hmem⟩)) l
  rw [show φ (π' (loopX ρ P K c s i k) v) = Λ (loopX ρ P K c s i k) from rfl, loopX, map_smul,
    smul_eq_mul, applyFun, map_sum, mul_assoc, mul_sum]
  congr 1
  rw [← sum_subset (filter_subset _ _ : S ⊆ P i)]
  · refine sum_congr rfl fun p hp => ?_
    rw [map_sum, mul_sum]
    exact sum_congr rfl fun l _ => (hterm p (mem_filter.1 hp).1 l).symm
  · intro p hp hpS
    rw [map_sum, mul_sum]
    refine sum_eq_zero fun l _ => mul_eq_zero_of_right _ ?_
    simp [Λ, map_mul, hmiss p hp hpS l]

variable {W : Type w} [AddCommGroup W] [Module ℂ W] [Module (QuantumAffine C q) W]
  [IsScalarTower ℂ (QuantumAffine C q) W]

variable (h : IsPoleBound ρ P K) (hP : ∀ i, Complex.IsNonCongruent (P i : Set ℂ))
  (hq : (q : ℂ) = Complex.exp (π * Complex.I * ħ)) (hħ : ∀ r : ℚ, ħ ≠ r)
  (hc : ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2)

include h hP hq hħ hc

omit [IsScalarTower ℂ (QuantumAffine C q) W] in
/-- **An action through `loopHom` is given by the formulas.** -/
theorem isGTLAction_of_loopHom [FiniteDimensional ℂ V] (hπ : ∀ y, π' (ρ y) = Algebra.lsmul ℂ ℂ V y)
    {e : V ≃ₗ[ℂ] W}
    (he : ∀ a v, e.symm (a • e v) = π' (loopHom h hP hq hħ hc a) v) :
    IsGTLAction (q := q) C ħ c e := by
  refine ⟨hħ, ⟨inferInstance, fun s i => ?_⟩, hq, fun w => ?_, hc, fun s i k m v hv φ => ?_,
    fun i v φ => ?_, fun a w => ?_⟩
  on_goal 1 =>
    have had := (h s i).map π'.toLinearMap
    simp only [AlgHom.toLinearMap_apply, map_xSeq hπ] at had
    rw [xPoles, RationalSeries.poles_const_smul (by simpa using hħ 0)]
    exact fun x hx y hy => hP i x (had.poles_subset hx) y (had.poles_subset hy)
  on_goal 4 =>
    have := he (algebraMap ℂ _ a) (e.symm w)
    rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, e.apply_symm_apply,
      ← map_smul] at this
    exact e.symm.injective this
  · have := he (QuantumAffine.cHalf C q 1) (e.symm w)
    rw [loopHom_cHalf, map_one, Module.End.one_apply, e.apply_symm_apply] at this
    exact e.symm.injective this
  · rw [he, loopHom_x, show signBool (if s then 1 else -1 : ℤˣ) = s by
      cases s <;> simp [signBool]]
    exact h.eventually_apply_loopX hπ (hP i) s k hv φ
  · obtain ⟨R, hR⟩ := h.hasSum_loopPsi (hP i)
    obtain ⟨T, hT, hT'⟩ : ∃ T : ℝ, R ≤ T ∧ ∀ p ∈ P i, |p.im| ≤ T :=
      ⟨max R (∑ p ∈ P i, |p.im|), le_max_left _ _, fun p hp => le_max_of_le_right
        (single_le_sum (f := fun p : ℂ => |p.im|) (fun p _ => abs_nonneg _) hp)⟩
    have hper : ∀ u : ℂ, T < |u.im| → u ∈ perSet (P i) := fun u hu p hp n e =>
      absurd hu (not_lt.2 (by simpa [e] using hT' p hp))
    set Λ : A →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
      (φ ∘ₗ (LinearMap.applyₗ v) ∘ₗ π'.toLinearMap)
    refine ⟨T, fun u => ⟨fun hu => ?_, fun hu => ?_⟩⟩
    · rw [h.monodromyCoeff_eq hπ i φ v (hper u (by
        have := neg_le_abs u.im
        linarith))]
      refine (Λ.hasSum ((incl ρ).hasSum ((hR u).1 (by linarith)))).congr_fun fun n => ?_
      have e1 := loopHom_phi h hP hq hħ hc 1 i n
      simp only [Units.val_one, one_mul] at e1
      rw [he, e1]
      simp [Λ, signBool, cycExp, mul_comm]
    · rw [h.monodromyCoeff_eq hπ i φ v (hper u (lt_of_lt_of_le hu (le_abs_self _)))]
      refine (Λ.hasSum ((incl ρ).hasSum ((hR u).2 (by linarith)))).congr_fun fun n => ?_
      have e1 := loopHom_phi h hP hq hħ hc (-1) i n
      simp only [Units.val_neg, Units.val_one, neg_mul, one_mul] at e1
      rw [he, e1]
      simp [Λ, signBool, cycExp, mul_comm]

/-- **The action given by the formulas is unique.** -/
theorem eq_loopHom_of_isGTLAction (hπ : ∀ y, π' (ρ y) = Algebra.lsmul ℂ ℂ V y) {e : V ≃ₗ[ℂ] W}
    (he : IsGTLAction (q := q) C ħ c e) (a : QuantumAffine C q) (v : V) :
    e.symm (a • e v) = π' (loopHom h hP hq hħ hc a) v := by
  set f : QuantumAffine C q →ₐ[ℂ] Module.End ℂ V :=
    (e.symm.conjAlgEquiv ℂ).toAlgHom.comp (Algebra.lsmul ℂ ℂ W)
  have hf : ∀ a v, f a v = e.symm (a • e v) := fun a v => rfl
  clear_value f
  suffices hfg : f = π'.comp (loopHom h hP hq hħ hc) by
    rw [← hf, hfg]; rfl
  refine algHom_eq_of_phi (fun i => qPow_sub_inv_ne_zero hq hħ i) (fun s i k => ?_) ?_
    fun s i n => ?_
  · obtain ⟨b, rfl⟩ : ∃ b : Bool, (if b then 1 else -1 : ℤˣ) = s :=
      ⟨signBool s, by rcases Int.units_eq_one_or s with rfl | rfl <;> simp [signBool]⟩
    obtain ⟨S, hS⟩ := exists_aeval_xiSeq_zero ρ i
    set T : Module.End ℂ V := π' (xiSeq ρ i 0)
    have hT : Polynomial.aeval T
        (∏ m ∈ S, (Polynomial.X - Polynomial.C ((C.d i : ℂ) * m))) = 0 := by
      rw [Polynomial.aeval_algHom_apply, hS, map_zero]
    suffices hker : ∀ m : ℤ, ∀ v : V, T v = ((C.d i : ℂ) * m) • v →
        f (QuantumAffine.x C q (if b then 1 else -1) i k) v =
          π' (loopX ρ P K c b i k) v by
      refine LinearMap.ext fun v => ?_
      rw [AlgHom.comp_apply, loopHom_x, show signBool (if b then 1 else -1 : ℤˣ) = b by
        cases b <;> simp [signBool]]
      have hinj : Set.InjOn (fun m : ℤ => (C.d i : ℂ) * m) S := fun x _ y _ hxy => by
        simpa [(C.d_pos i).ne'] using hxy
      rcases S.eq_empty_or_nonempty with hSe | hSne
      · rw [hSe, prod_empty, map_one] at hT
        rw [show v = 0 by simpa using LinearMap.congr_fun hT v, map_zero, map_zero]
      have h1 : ∑ m ∈ S, Lagrange.basis S (fun m : ℤ => (C.d i : ℂ) * m) m = 1 :=
        Lagrange.sum_basis hinj hSne
      have hv : v = ∑ m ∈ S,
          Polynomial.aeval T (Lagrange.basis S (fun m : ℤ => (C.d i : ℂ) * m) m) v := by
        rw [← LinearMap.sum_apply, ← map_sum, h1, map_one, Module.End.one_apply]
      rw [hv, map_sum, map_sum]
      refine sum_congr rfl fun m hm => hker m _ ?_
      rw [← sub_eq_zero]
      have hdvd : ∏ m ∈ S, (Polynomial.X - Polynomial.C ((C.d i : ℂ) * m)) ∣
          (Polynomial.X - Polynomial.C ((C.d i : ℂ) * m)) *
            Lagrange.basis S (fun m : ℤ => (C.d i : ℂ) * m) m := by
        rw [← mul_prod_erase _ _ hm, Lagrange.basis]
        refine mul_dvd_mul_left _ ?_
        refine Finset.prod_dvd_prod_of_dvd _ _ fun j hj => ?_
        simp only [Lagrange.basisDivisor]
        exact Dvd.intro_left _ rfl
      obtain ⟨r, hr⟩ := hdvd
      have key : Polynomial.aeval T ((Polynomial.X - Polynomial.C ((C.d i : ℂ) * m)) *
          Lagrange.basis S (fun m : ℤ => (C.d i : ℂ) * m) m) v = 0 := by
        rw [hr, map_mul, hT, zero_mul, LinearMap.zero_apply]
      simpa only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Module.End.mul_apply,
        LinearMap.sub_apply, Module.algebraMap_end_apply, smul_smul] using key
    intro m v hv
    refine sub_eq_zero.1 ?_
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_
    rw [map_sub, sub_eq_zero, hf]
    have hv' : xi C ħ i 0 • v = ((C.d i : ℂ) * (m : ℂ)) • v := by
      rw [← hv]; exact (LinearMap.congr_fun (hπ (xi C ħ i 0)) v).symm
    obtain ⟨ε, h1, h2⟩ := ((he.apply_x b i k _ v hv' φ).and
      (h.eventually_apply_loopX (c := c) hπ (hP i) b k hv' φ)).exists
    rw [h1, h2]
  · refine LinearMap.ext fun v => ?_
    rw [AlgHom.comp_apply, loopHom_cHalf, map_one, hf, he.cHalf_smul, e.symm_apply_apply,
      Module.End.one_apply]
  · rw [AlgHom.comp_apply, loopHom_phi]
    refine LinearMap.ext fun v => ?_
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_)
    rw [map_sub]
    obtain ⟨R, hR⟩ := h.hasSum_loopPsi (hP i)
    obtain ⟨T', hT'⟩ := he.apply_phi i v φ
    obtain ⟨T, hT1, hT2, hT3⟩ : ∃ T : ℝ, R ≤ T ∧ T' ≤ T ∧ ∀ p ∈ P i, |p.im| ≤ T :=
      ⟨max R (max T' (∑ p ∈ P i, |p.im|)), le_max_left _ _,
        le_max_of_le_right (le_max_left _ _), fun p hp => le_max_of_le_right (le_max_of_le_right
          (single_le_sum (f := fun p : ℂ => |p.im|) (fun p _ => abs_nonneg _) hp))⟩
    have hper : ∀ u : ℂ, T < |u.im| → u ∈ perSet (P i) := fun u hu p hp n e =>
      absurd hu (not_lt.2 (by simpa [e] using hT3 p hp))
    set Λ : A →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
      (φ ∘ₗ (LinearMap.applyₗ v) ∘ₗ π'.toLinearMap)
    refine coeff_eq_zero_of_hasSum (c := fun n : ℕ =>
      φ (f (QuantumAffine.phi C q s i ((s : ℤ) * n)) v) -
        φ (π' (loopPsi ρ P K (signBool s) i n : A) v)) ?_ n
    filter_upwards [eventually_exists_cycExp_eq T] with w ⟨u, hu, hum⟩
    rcases Int.units_eq_one_or s with rfl | rfl
    · have hneg : (-u).im < -T := by simpa using hum
      have h1 := (hT' (-u)).1 (by linarith)
      have h2 := Λ.hasSum ((incl ρ).hasSum ((hR (-u)).1 (by linarith)))
      rw [h.monodromyCoeff_eq hπ i φ v (hper _ (by
        rw [Complex.neg_im, abs_neg]; exact lt_of_lt_of_le hum (le_abs_self _)))] at h1
      rw [cycExp_neg, hu, inv_inv] at h2
      rw [show Complex.exp (2 * π * Complex.I * -u) = w⁻¹ from
        (cycExp_neg u).trans (by rw [hu]), inv_inv] at h1
      have h3 := h1.sub h2
      simp only [Λ, incl_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp,
        Function.comp_apply, AlgHom.toLinearMap_apply, LinearMap.applyₗ_apply_apply, sub_self]
        at h3
      refine h3.congr_fun fun n => ?_
      simp [signBool, hf, mul_comm, mul_sub]
    · have h1 := (hT' u).2 (by linarith)
      have h2 := Λ.hasSum ((incl ρ).hasSum ((hR u).2 (by linarith)))
      rw [h.monodromyCoeff_eq hπ i φ v (hper _ (lt_of_lt_of_le hum (le_abs_self _)))] at h1
      rw [hu] at h2
      rw [show Complex.exp (2 * π * Complex.I * u) = w from hu] at h1
      have h3 := h1.sub h2
      simp only [Λ, incl_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp,
        Function.comp_apply, AlgHom.toLinearMap_apply, LinearMap.applyₗ_apply_apply, sub_self]
        at h3
      refine h3.congr_fun fun n => ?_
      simp [signBool, hf, mul_comm, mul_sub]

end QuantumGroup.GTL
