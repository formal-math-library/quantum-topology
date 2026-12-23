/-
The residue pairing of two sequences with disjoint poles.
-/
import Canon.Lemmas.QuantumGroup.GTL.Sequence

/-!
# Products of two rational series with disjoint poles

For sequences `c`, `z` with poles in the disjoint sets `P`, `Q`,
`QuantumGroup.GTL.residuePairing c z P Q K g f` is the sum over the poles `q` of `z` of the residues
of `g(u) f(v) c(u) z(v) / (v - u)` in both variables, written with the Taylor coefficients of
`∑ c_r v^(-r-1)` at `q`.  `QuantumGroup.GTL.dressed ħ c z P Q K` gives the residues of
`f(v) (1 + ħ c(v)) z(v)` at the poles of `z`, and `QuantumGroup.GTL.tensorXi ħ c z` the product
of the series `1 + ħ c(v)` and `1 + ħ z(v)`.
-/

noncomputable section

open Polynomial Finset

namespace QuantumGroup.GTL

/-- A linear map on polynomials is evaluation on its values at the powers of the variable. -/
theorem evalSeq_linearMap {M : Type*} [AddCommGroup M] [Module ℂ M] (L : ℂ[X] →ₗ[ℂ] M) :
    evalSeq (fun r => L (X ^ r)) = L :=
  Polynomial.lhom_ext' fun n => LinearMap.ext_ring (by simp [monomial_one_right_eq_X_pow])

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {c : ℕ → M} {P Q : Finset ℂ} {K : ℕ}

/-- Polynomial multiples of an adapted sequence are adapted. -/
theorem IsAdapted.mulRight (hc : IsAdapted c P K) (f : ℂ[X]) :
    IsAdapted (fun r => evalSeq c (f * X ^ r)) P K := fun h => by
  rw [show (fun r => evalSeq c (f * X ^ r)) =
    fun r => (evalSeq c).comp (LinearMap.mulLeft ℂ f) (X ^ r) from rfl, evalSeq_linearMap]
  simpa [mul_assoc] using hc (f * h)

/-- The values of the multiple. -/
theorem evalSeq_mulRight (c : ℕ → M) (f h : ℂ[X]) :
    evalSeq (fun r => evalSeq c (f * X ^ r)) h = evalSeq c (f * h) := by
  rw [show (fun r => evalSeq c (f * X ^ r)) =
    fun r => (evalSeq c).comp (LinearMap.mulLeft ℂ f) (X ^ r) from rfl, evalSeq_linearMap]
  rfl

/-- The polynomial inducing `(-1)^l (u - X)^(-l-1)` on sequences with poles in `P`. -/
def dPoly (P : Finset ℂ) (K : ℕ) (u : ℂ) (l : ℕ) : ℂ[X] :=
  (-1 : ℂ) ^ l • resolvent P K u ^ (l + 1)

/-- A polynomial inverse to `u - X` on the sequence induces the same powers as `resolvent`. -/
theorem IsAdapted.evalSeq_mul_dPoly (hc : IsAdapted c P K) {u : ℂ} (hu : u ∉ P) {S : ℂ[X]}
    (hS : ∀ h, evalSeq c (S * (C u - X) * h) = evalSeq c h) (l : ℕ) (g : ℂ[X]) :
    evalSeq c (g * dPoly P K u l) = (-1 : ℂ) ^ l • evalSeq c (g * S ^ (l + 1)) := by
  rw [dPoly, mul_smul_comm, map_smul]
  congr 1
  have h1 : ∀ h, evalSeq c (h * resolvent P K u) = evalSeq c (h * S) := fun h => by
    rw [← hS (h * resolvent P K u), ← hc.evalSeq_resolvent_mul hu (h * S)]
    exact congrArg _ (by ring)
  induction l generalizing g with
  | zero => simpa using h1 g
  | succ l ih =>
    rw [pow_succ, ← mul_assoc, h1, mul_assoc, mul_comm _ S, ← mul_assoc, ih, mul_assoc, ← pow_succ']

/-- Multiplication by the variable of the inverse of `u - X`. -/
theorem IsAdapted.evalSeq_X_mul_dPoly_zero (hc : IsAdapted c P K) {u : ℂ} (hu : u ∉ P)
    (g : ℂ[X]) : evalSeq c (X * (g * dPoly P K u 0)) =
      u • evalSeq c (g * dPoly P K u 0) - evalSeq c g := by
  rw [← hc.evalSeq_resolvent_mul hu g, ← map_smul, ← map_sub, dPoly, smul_eq_C_mul (R := ℂ) u]
  simp only [pow_zero, one_smul, zero_add, pow_one]
  exact congrArg _ (by ring)

/-- Multiplication by the variable of the powers of that inverse. -/
theorem IsAdapted.evalSeq_X_mul_dPoly_succ (hc : IsAdapted c P K) {u : ℂ} (hu : u ∉ P) (n : ℕ)
    (g : ℂ[X]) : evalSeq c (X * (g * dPoly P K u (n + 1))) =
      u • evalSeq c (g * dPoly P K u (n + 1)) + evalSeq c (g * dPoly P K u n) := by
  have h := hc.evalSeq_resolvent_mul hu (g * dPoly P K u n)
  rw [← h, ← map_smul, ← map_add, smul_eq_C_mul (R := ℂ) u]
  simp only [dPoly, smul_eq_C_mul, map_pow, map_neg, map_one]
  exact congrArg _ (by ring)

/-- The powers of the inverse do not depend on the pole set. -/
theorem IsAdapted.evalSeq_mul_dPoly_mono (hc : IsAdapted c P K) {P' : Finset ℂ} {K' : ℕ}
    (hP : P ⊆ P') (hK : K ≤ K') {u : ℂ} (hu : u ∉ P') (l : ℕ) (g : ℂ[X]) :
    evalSeq c (g * dPoly P' K' u l) = evalSeq c (g * dPoly P K u l) := by
  rw [hc.evalSeq_mul_dPoly (fun h => hu (hP h))
      (fun h => (hc.mono hP hK).evalSeq_resolvent_mul hu h),
    dPoly, mul_smul_comm, map_smul]

/-- The sequence of the series `c(v - s)`. -/
def shiftedSeq (c : ℕ → M) (s : ℂ) (r : ℕ) : M :=
  evalSeq c ((X + C s) ^ r)

/-- The values of a shifted sequence. -/
theorem evalSeq_shiftedSeq (c : ℕ → M) (s : ℂ) (f : ℂ[X]) :
    evalSeq (shiftedSeq c s) f = evalSeq c (f.comp (X + C s)) := by
  rw [show shiftedSeq c s = fun r => (evalSeq c).comp (taylor s) (X ^ r) by
    funext r; simp [shiftedSeq, taylor_apply], evalSeq_linearMap]
  simp [taylor_apply]

/-- Shifting moves the poles. -/
theorem IsAdapted.shiftedSeq (hc : IsAdapted c P K) (s : ℂ) :
    IsAdapted (shiftedSeq c s) (P.image (· + s)) K := fun h => by
  have hp : (polesPoly (P.image (· + s)) K).comp (X + C s) = polesPoly P K := by
    rw [polesPoly, polesPoly, prod_image fun x _ y _ h => add_right_cancel h, Polynomial.prod_comp]
    exact prod_congr rfl fun p _ => by simp
  rw [evalSeq_shiftedSeq, mul_comp, hp]
  exact hc _

/-- A sequence adapted to two sets is adapted to their intersection. -/
theorem IsAdapted.inter (hc : IsAdapted c P K) {P' : Finset ℂ} {K' : ℕ}
    (hc' : IsAdapted c P' K') : IsAdapted c (P ∩ P') K := fun h => by
  rw [hc.evalSeq_eq_sum]
  refine sum_eq_zero fun p hp => sum_eq_zero fun n hn => ?_
  by_cases hp' : p ∈ P'
  · have hd : (X - C p) ^ K ∣ h * polesPoly (P ∩ P') K :=
      (dvd_prod_of_mem (fun x => (X - C x) ^ K) (mem_inter.2 ⟨hp, hp'⟩)).mul_left h
    rw [(X_sub_C_pow_dvd_iff _ p K).1 hd n (mem_range.1 hn), zero_smul]
  · rw [hc.part_eq_zero_of_notMem (fun h => hp' (hc'.poles_subset h)), smul_zero]

variable {R : Type*} [Ring R] [Algebra ℂ R] {ħ : ℂ} {c z d : ℕ → R}

/-- Values of commuting sequences commute. -/
theorem commute_evalSeq (h : ∀ r s, Commute (c r) (z s)) (f g : ℂ[X]) :
    Commute (evalSeq c f) (evalSeq z g) := by
  simp only [evalSeq_apply, LinearRecurrence.starProd, Polynomial.sum]
  exact Commute.sum_left _ _ _ fun r _ => Commute.sum_right _ _ _ fun s _ =>
    ((h r s).smul_left _).smul_right _

/-- A bilinear form on the polynomials, of balanced type and with poles in disjoint sets, is
zero. -/
theorem eq_zero_of_balanced (hPQ : Disjoint P Q) (Φ : ℂ[X] →ₗ[ℂ] ℂ[X] →ₗ[ℂ] R)
    (hl : ∀ h f, Φ (h * polesPoly P K) f = 0) (hr : ∀ g h, Φ g (h * polesPoly Q K) = 0)
    (hbal : ∀ g f, Φ g (X * f) = Φ (X * g) f) : Φ = 0 := by
  have hall : ∀ h g f, Φ g (h * f) = Φ (h * g) f := by
    intro h
    induction h using Polynomial.induction_on' with
    | add a b ha hb => intro g f; simp [add_mul, ha, hb]
    | monomial n a =>
      intro g f
      rw [← C_mul_X_pow_eq_monomial, mul_assoc, mul_assoc, ← smul_eq_C_mul, ← smul_eq_C_mul,
        map_smul, map_smul, LinearMap.smul_apply]
      congr 1
      induction n generalizing g with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_assoc, hbal, ih, ← mul_assoc, ← pow_succ]; ring_nf
  obtain ⟨a, b, hab⟩ : IsCoprime (polesPoly P K) (polesPoly Q K) :=
    IsCoprime.prod_left fun p hp => IsCoprime.prod_right fun q hq =>
      (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 fun e : p = q =>
        disjoint_left.1 hPQ hp (e.symm ▸ hq)).isUnit).pow
  refine LinearMap.ext fun g => LinearMap.ext fun f => ?_
  rw [show f = (a * polesPoly P K) * f + b * f * polesPoly Q K by
    linear_combination -f * hab, map_add, hr, hall,
    show a * polesPoly P K * g = a * g * polesPoly P K by ring, hl]
  simp

/-- The residue pairing: the sum over `q ∈ Q` of the residues of `g(u) f(v) c(u) z(v) / (v - u)`.
-/
def residuePairing (c z : ℕ → R) (P Q : Finset ℂ) (K : ℕ) :
    ℂ[X] →ₗ[ℂ] ℂ[X] →ₗ[ℂ] R :=
  ∑ q ∈ Q, ∑ l ∈ range K, (LinearMap.mul ℂ R).compl₁₂
    ((evalSeq c).comp (LinearMap.mulRight ℂ (dPoly P K q l)))
    ((evalSeq z).comp (LinearMap.mulRight ℂ (interp Q K q l)))

/-- The residue pairing, written out. -/
theorem residuePairing_apply (c z : ℕ → R) (P Q : Finset ℂ) (K : ℕ) (g f : ℂ[X]) :
    residuePairing c z P Q K g f = ∑ q ∈ Q, ∑ l ∈ range K,
      evalSeq c (g * dPoly P K q l) * evalSeq z (f * interp Q K q l) := by
  simp [residuePairing, LinearMap.sum_apply]

/-- The first argument of the residue pairing has the poles of the first sequence. -/
theorem residuePairing_left_eq_zero (hc : IsAdapted c P K) (h f : ℂ[X]) :
    residuePairing c z P Q K (h * polesPoly P K) f = 0 := by
  rw [residuePairing_apply]
  refine sum_eq_zero fun q _ => sum_eq_zero fun l _ => ?_
  rw [mul_right_comm, hc, zero_mul]

/-- The second argument of the residue pairing has the poles of the second sequence. -/
theorem residuePairing_right_eq_zero (hz : IsAdapted z Q K) (g h : ℂ[X]) :
    residuePairing c z P Q K g (h * polesPoly Q K) = 0 := by
  rw [residuePairing_apply]
  refine sum_eq_zero fun q _ => sum_eq_zero fun l _ => ?_
  rw [mul_right_comm, hz, mul_zero]

/-- The value of `f` is the sum of the values at the unit jets at the poles. -/
theorem IsAdapted.evalSeq_eq_sum_interp_zero (hz : IsAdapted c P K) (f : ℂ[X]) :
    evalSeq c f = ∑ q ∈ P, ∑ l ∈ range K,
      (if l = 0 then evalSeq c (f * interp P K q l) else 0) := by
  have h := (hz.mulRight f).evalSeq_eq_sum 1
  simp only [evalSeq_mulRight, mul_one, part] at h
  rw [h]
  refine sum_congr rfl fun q _ => sum_congr rfl fun l _ => ?_
  simp only [taylor_one, coeff_C]
  split_ifs <;> simp [*]

/-- Multiplication by the variable of the unit jets. -/
theorem IsAdapted.evalSeq_mul_X_mul_interp (hz : IsAdapted c P K) {q : ℂ} (hq : q ∈ P) (l : ℕ)
    (f : ℂ[X]) : evalSeq c (X * f * interp P K q l) =
      q • evalSeq c (f * interp P K q l) + evalSeq c (f * interp P K q (l + 1)) := by
  have h := (hz.mulRight f).evalSeq_X_mul_interp hq l
  simpa [evalSeq_mulRight, part, mul_left_comm, mul_assoc] using h

/-- **The defect of the residue pairing from being balanced is the product.** -/
theorem residuePairing_X (hc : IsAdapted c P K) (hz : IsAdapted z Q K) (hPQ : Disjoint P Q)
    (g f : ℂ[X]) :
    residuePairing c z P Q K g (X * f) - residuePairing c z P Q K (X * g) f =
      evalSeq c g * evalSeq z f := by
  simp only [residuePairing_apply, ← sum_sub_distrib]
  rw [hz.evalSeq_eq_sum_interp_zero f, mul_sum]
  refine sum_congr rfl fun q hq => ?_
  have hu : q ∉ P := fun h => disjoint_left.1 hPQ h hq
  set b : ℕ → R := fun l => evalSeq z (f * interp Q K q l)
  set a : ℕ → R := fun l => evalSeq c (g * dPoly P K q l)
  have hbK : b K = 0 := by simp [b, interp]
  rw [mul_sum]
  calc _ = ∑ l ∈ range K, ((if l = 0 then evalSeq c g * b l else 0) +
        (a l * b (l + 1) - if l = 0 then 0 else a (l - 1) * b l)) := by
        refine sum_congr rfl fun l _ => ?_
        rw [hz.evalSeq_mul_X_mul_interp hq, mul_assoc X g]
        cases l with
        | zero =>
          rw [hc.evalSeq_X_mul_dPoly_zero hu]
          simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, if_true, sub_zero, a, b]
          abel
        | succ n =>
          rw [hc.evalSeq_X_mul_dPoly_succ hu]
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, if_neg n.succ_ne_zero, a, b,
            Nat.add_sub_cancel]
          abel
    _ = ∑ l ∈ range K, (if l = 0 then evalSeq c g * b l else 0) := by
        rw [sum_add_distrib, sum_sub_distrib, add_eq_left, sub_eq_zero]
        cases K with
        | zero => simp
        | succ k =>
          rw [sum_range_succ _ k, sum_range_succ' _ k, hbK]
          simp
    _ = _ := sum_congr rfl fun l _ => by split_ifs <;> simp [b]

/-- **The residues in the other order.** -/
theorem residuePairing_swap (hc : IsAdapted c P K) (hz : IsAdapted z Q K) (hPQ : Disjoint P Q)
    (hcz : ∀ r s, Commute (c r) (z s)) (g f : ℂ[X]) :
    residuePairing z c Q P K f g = -residuePairing c z P Q K g f := by
  have h := eq_zero_of_balanced (K := K) hPQ
    (residuePairing c z P Q K + (residuePairing z c Q P K).flip)
    (fun h f => by
      simp [residuePairing_left_eq_zero hc, residuePairing_right_eq_zero hc])
    (fun g h => by
      simp [residuePairing_right_eq_zero hz, residuePairing_left_eq_zero hz])
    fun g f => by
      have h1 := residuePairing_X hc hz hPQ g f
      have h2 := residuePairing_X hz hc hPQ.symm f g
      rw [← (commute_evalSeq hcz g f).eq] at h2
      simp only [LinearMap.add_apply, LinearMap.flip_apply]
      linear_combination (norm := abel) h1 - h2
  exact eq_neg_of_add_eq_zero_right (LinearMap.congr_fun (LinearMap.congr_fun h g) f)

/-- The `l`-th Taylor coefficient at `u` of the function `1 + ħ c(v)`. -/
def xiJet (ħ : ℂ) (c : ℕ → R) (P : Finset ℂ) (K : ℕ) (u : ℂ) (l : ℕ) : R :=
  (if l = 0 then 1 else 0) + ħ • evalSeq c (dPoly P K u l)

/-- The residues of `f(v) (1 + ħ c(v)) z(v)` at the poles of `z`. -/
def dressed (ħ : ℂ) (c z : ℕ → R) (P Q : Finset ℂ) (K : ℕ) : ℂ[X] →ₗ[ℂ] R :=
  ∑ q ∈ Q, ∑ l ∈ range K, (LinearMap.mulLeft ℂ (xiJet ħ c P K q l)).comp
    ((evalSeq z).comp (LinearMap.mulRight ℂ (interp Q K q l)))

/-- The residues, written out. -/
theorem dressed_apply (ħ : ℂ) (c z : ℕ → R) (P Q : Finset ℂ) (K : ℕ) (f : ℂ[X]) :
    dressed ħ c z P Q K f = ∑ q ∈ Q, ∑ l ∈ range K,
      xiJet ħ c P K q l * evalSeq z (f * interp Q K q l) := by
  simp [dressed, LinearMap.sum_apply]

/-- The residues in terms of the pairing. -/
theorem dressed_eq (hz : IsAdapted z Q K) (f : ℂ[X]) :
    dressed ħ c z P Q K f = evalSeq z f + ħ • residuePairing c z P Q K 1 f := by
  rw [dressed_apply, residuePairing_apply, hz.evalSeq_eq_sum_interp_zero f]
  simp only [xiJet, one_mul, add_mul, ite_mul, zero_mul, smul_mul_assoc, sum_add_distrib, smul_sum]

/-- The residues have the poles of `z`. -/
theorem dressed_polesPoly (hz : IsAdapted z Q K) (h : ℂ[X]) :
    dressed ħ c z P Q K (h * polesPoly Q K) = 0 := by
  rw [dressed_eq hz, hz, residuePairing_right_eq_zero hz, smul_zero, add_zero]

/-- The residues are linear in `z`. -/
theorem dressed_add (ħ : ℂ) (c z d : ℕ → R) (P Q : Finset ℂ) (K : ℕ) :
    dressed ħ c (z + d) P Q K = dressed ħ c z P Q K + dressed ħ c d P Q K := by
  refine LinearMap.ext fun f => ?_
  have h : ∀ g, evalSeq (z + d) g = evalSeq z g + evalSeq d g := fun g => by
    simp [evalSeq_apply, LinearRecurrence.starProd, Polynomial.sum, smul_add, sum_add_distrib]
  simp only [LinearMap.add_apply, dressed_apply, h, mul_add, sum_add_distrib]

/-- The Taylor coefficients do not depend on the pole set. -/
theorem xiJet_mono (hc : IsAdapted c P K) {P' : Finset ℂ} {K' : ℕ} (hP : P ⊆ P') (hK : K ≤ K')
    {u : ℂ} (hu : u ∉ P') (l : ℕ) : xiJet ħ c P' K' u l = xiJet ħ c P K u l := by
  have h := hc.evalSeq_mul_dPoly_mono hP hK hu l 1
  rw [one_mul, one_mul] at h
  rw [xiJet, xiJet, h]

/-- The residues do not depend on the pole sets. -/
theorem dressed_mono (hc : IsAdapted c P K) (hz : IsAdapted z Q K) {P' Q' : Finset ℂ} {K' : ℕ}
    (hP : P ⊆ P') (hQ : Q ⊆ Q') (hK : K ≤ K') (hPQ : Disjoint P' Q') :
    dressed ħ c z P' Q' K' = dressed ħ c z P Q K := by
  refine LinearMap.ext fun f => ?_
  rw [dressed_apply, dressed_apply]
  have hval : ∀ q ∈ Q', ∀ l < K', evalSeq z (f * interp Q' K' q l) =
      if q ∈ Q ∧ l < K then evalSeq z (f * interp Q K q l) else 0 := by
    intro q hq l hl
    rw [← evalSeq_mulRight, ← evalSeq_mulRight z f (interp Q K q l)]
    split_ifs with h
    · refine (hz.mulRight f).evalSeq_congr fun r hr n hn => ?_
      rw [taylor_interp (hQ hr) (hn.trans_le hK), taylor_interp hr hn]
    · rw [← map_zero (evalSeq fun r => evalSeq z (f * X ^ r))]
      refine (hz.mulRight f).evalSeq_congr fun r hr n hn => ?_
      rw [taylor_interp (hQ hr) (hn.trans_le hK), if_neg (by rintro ⟨rfl, rfl⟩; exact h ⟨hr, hn⟩)]
      simp
  rw [← sum_subset hQ fun q hq hqQ => sum_eq_zero fun l hl => by
    rw [hval q hq l (mem_range.1 hl), if_neg fun h => hqQ h.1, mul_zero]]
  refine sum_congr rfl fun q hq => ?_
  rw [← sum_subset (range_mono hK) fun l hl hlK => by
    rw [hval q (hQ hq) l (mem_range.1 hl), if_neg fun h => hlK (mem_range.2 h.2), mul_zero]]
  refine sum_congr rfl fun l hl => ?_
  rw [hval q (hQ hq) l ((mem_range.1 hl).trans_le hK), if_pos ⟨hq, mem_range.1 hl⟩,
    xiJet_mono hc hP hK fun h => disjoint_left.1 hPQ h (hQ hq)]

/-- Taylor coefficients of a shifted series. -/
theorem xiJet_shiftedSeq (hc : IsAdapted c P K) (s : ℂ) {u : ℂ} (hu : u ∉ P) (l : ℕ) :
    xiJet ħ (shiftedSeq c s) (P.image (· + s)) K (u + s) l = xiJet ħ c P K u l := by
  have hu' : u + s ∉ P.image (· + s) := by simpa using hu
  have h := hc.evalSeq_mul_dPoly hu
    (S := (resolvent (P.image (· + s)) K (u + s)).comp (X + C s)) (fun g => ?_) l 1
  · rw [one_mul, one_mul] at h
    rw [xiJet, xiJet, h, evalSeq_shiftedSeq, dPoly, smul_comp, pow_comp, map_smul]
  · have h := (hc.shiftedSeq s).evalSeq_resolvent_mul hu' (g.comp (X - C s))
    rw [evalSeq_shiftedSeq, evalSeq_shiftedSeq, mul_comp, mul_comp, comp_assoc] at h
    simpa [add_sub_cancel_right, comp_X] using h

/-- Residues of shifted series. -/
theorem dressed_shiftedSeq (hc : IsAdapted c P K) (hz : IsAdapted z Q K) (hPQ : Disjoint P Q)
    (s : ℂ) (f : ℂ[X]) :
    dressed ħ (shiftedSeq c s) (shiftedSeq z s) (P.image (· + s)) (Q.image (· + s)) K f =
      dressed ħ c z P Q K (f.comp (X + C s)) := by
  rw [dressed_apply, dressed_apply, sum_image fun x _ y _ h => add_right_cancel h]
  refine sum_congr rfl fun q hq => sum_congr rfl fun l _ => ?_
  rw [xiJet_shiftedSeq hc s (fun h => disjoint_left.1 hPQ h hq), evalSeq_shiftedSeq, mul_comp,
    ← evalSeq_mulRight, ← evalSeq_mulRight z (f.comp (X + C s)) (interp Q K q l)]
  congr 1
  refine (hz.mulRight _).evalSeq_congr fun r hr n hn => ?_
  rw [← taylor_apply, taylor_taylor, taylor_interp hr hn,
    taylor_interp (P := Q.image (· + s)) (mem_image_of_mem (· + s) hr) hn]
  simp

/-- The coefficients of the product of the series `1 + ħ c(v)` and `1 + ħ z(v)`. -/
def tensorXi (ħ : ℂ) (c z : ℕ → R) (r : ℕ) : R :=
  c r + z r + ħ • ∑ p ∈ range r, c p * z (r - 1 - p)

/-- The product of commuting series does not depend on their order. -/
theorem tensorXi_comm (hcz : ∀ r s, Commute (c r) (z s)) : tensorXi ħ c z = tensorXi ħ z c := by
  funext r
  rw [tensorXi, tensorXi, add_comm (c r), ← sum_range_reflect]
  congr 2
  refine sum_congr rfl fun p hp => ?_
  rw [mem_range] at hp
  rw [(hcz _ _).eq, show r - 1 - (r - 1 - p) = p by omega]

private theorem evalSeq_tensorXi_aux (hc : IsAdapted c P K) (hz : IsAdapted z Q K)
    (hPQ : Disjoint P Q) (f : ℂ[X]) :
    evalSeq (tensorXi ħ c z) f = evalSeq c f + evalSeq z f +
      ħ • (residuePairing c z P Q K 1 f - residuePairing c z P Q K f 1) := by
  suffices h : evalSeq (tensorXi ħ c z) = evalSeq c + evalSeq z +
      ħ • (residuePairing c z P Q K 1 - (residuePairing c z P Q K).flip 1) by
    exact LinearMap.congr_fun h f
  rw [← evalSeq_linearMap (evalSeq c + evalSeq z +
    ħ • (residuePairing c z P Q K 1 - (residuePairing c z P Q K).flip 1))]
  congr 1
  funext r
  set F : ℕ → R := fun p => residuePairing c z P Q K (X ^ p) (X ^ (r - p))
  have hs : ∑ p ∈ range r, c p * z (r - 1 - p) = ∑ p ∈ range r, (F p - F (p + 1)) := by
    refine sum_congr rfl fun p hp => ?_
    rw [mem_range] at hp
    have h := residuePairing_X hc hz hPQ (X ^ p) (X ^ (r - 1 - p))
    rw [← pow_succ', ← pow_succ', evalSeq_X_pow, evalSeq_X_pow,
      show r - 1 - p + 1 = r - p by omega, show r - 1 - p = r - (p + 1) by omega] at h
    rw [show r - 1 - p = r - (p + 1) by omega, ← h]
  rw [sum_range_sub' F r] at hs
  simp only [tensorXi, hs, F, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.flip_apply, evalSeq_X_pow, pow_zero, Nat.sub_zero, Nat.sub_self]

/-- **The product of the series, by the residues at the poles of the factors.** -/
theorem evalSeq_tensorXi (hc : IsAdapted c P K) (hz : IsAdapted z Q K) (hPQ : Disjoint P Q)
    (hcz : ∀ r s, Commute (c r) (z s)) (f : ℂ[X]) :
    evalSeq (tensorXi ħ c z) f = dressed ħ c z P Q K f + dressed ħ z c Q P K f := by
  rw [evalSeq_tensorXi_aux hc hz hPQ, dressed_eq hz, dressed_eq hc,
    residuePairing_swap hc hz hPQ hcz, smul_sub, smul_neg]
  abel

/-- The first argument of the pairing, at a multiple of the powers of `(u - X)⁻¹`. -/
private theorem residuePairing_dPoly_left (hc : IsAdapted c P K) {u : ℂ} (hu : u ∉ P) (l : ℕ)
    (f : ℂ[X]) : residuePairing c z P Q K (X * dPoly P K u l) f =
      u • residuePairing c z P Q K (dPoly P K u l) f +
        residuePairing c z P Q K (if l = 0 then -1 else dPoly P K u (l - 1)) f := by
  set b := fun r => (residuePairing c z P Q K).flip f (X ^ r)
  have hb : ∀ g, evalSeq b g = residuePairing c z P Q K g f := fun g => by
    rw [show b = fun r => (residuePairing c z P Q K).flip f (X ^ r) from rfl, evalSeq_linearMap]
    rfl
  have ha : IsAdapted b P K := fun h => by rw [hb, residuePairing_left_eq_zero hc]
  cases l with
  | zero =>
    have h := ha.evalSeq_X_mul_dPoly_zero hu 1
    simp only [one_mul, hb] at h
    simp [h, sub_eq_add_neg]
  | succ n =>
    have h := ha.evalSeq_X_mul_dPoly_succ hu n 1
    simp only [one_mul, hb] at h
    simp [h]

/-- The second argument of the pairing, at a multiple of the powers of `(u - X)⁻¹`. -/
private theorem residuePairing_dPoly_right (hz : IsAdapted z Q K) {u : ℂ} (hu : u ∉ Q) (l : ℕ)
    (g : ℂ[X]) : residuePairing c z P Q K g (X * dPoly Q K u l) =
      u • residuePairing c z P Q K g (dPoly Q K u l) +
        residuePairing c z P Q K g (if l = 0 then -1 else dPoly Q K u (l - 1)) := by
  set b := fun r => residuePairing c z P Q K g (X ^ r)
  have hb : ∀ f, evalSeq b f = residuePairing c z P Q K g f := fun f => by
    rw [show b = fun r => residuePairing c z P Q K g (X ^ r) from rfl, evalSeq_linearMap]
  have ha : IsAdapted b Q K := fun h => by rw [hb, residuePairing_right_eq_zero hz]
  cases l with
  | zero =>
    have h := ha.evalSeq_X_mul_dPoly_zero hu 1
    simp only [one_mul, hb] at h
    simp [h, sub_eq_add_neg]
  | succ n =>
    have h := ha.evalSeq_X_mul_dPoly_succ hu n 1
    simp only [one_mul, hb] at h
    simp [h]

/-- **The Taylor coefficients of the product follow the rule of Leibniz.** -/
theorem xiJet_tensorXi (hc : IsAdapted c P K) (hz : IsAdapted z Q K) (hPQ : Disjoint P Q)
    {u : ℂ} (hu : u ∉ P ∪ Q) (l : ℕ) :
    xiJet ħ (tensorXi ħ c z) (P ∪ Q) K u l =
      ∑ m ∈ range (l + 1), xiJet ħ c P K u m * xiJet ħ z Q K u (l - m) := by
  have huP : u ∉ P := fun h => hu (mem_union_left _ h)
  have huQ : u ∉ Q := fun h => hu (mem_union_right _ h)
  set a : ℕ → R := fun m => evalSeq c (dPoly P K u m)
  set b : ℕ → R := fun m => evalSeq z (dPoly Q K u m)
  set F : ℕ → R := fun m => residuePairing c z P Q K
    (if m = 0 then -1 else dPoly P K u (m - 1))
    (if l + 1 - m = 0 then -1 else dPoly Q K u (l + 1 - m - 1))
  have htel : ∀ m ∈ range (l + 1), a m * b (l - m) = F (m + 1) - F m := by
    intro m hm
    rw [mem_range] at hm
    simp only [a, b]
    rw [← residuePairing_X hc hz hPQ, residuePairing_dPoly_right hz huQ,
      residuePairing_dPoly_left hc huP]
    simp only [F, if_neg m.succ_ne_zero, Nat.add_sub_cancel,
      if_neg (show l + 1 - m ≠ 0 by omega), show l + 1 - m - 1 = l - m by omega,
      show l + 1 - (m + 1) = l - m by omega]
    abel
  have hd : evalSeq (tensorXi ħ c z) (dPoly (P ∪ Q) K u l) =
      a l + b l + ħ • ∑ m ∈ range (l + 1), a m * b (l - m) := by
    rw [evalSeq_tensorXi_aux hc hz hPQ, sum_congr rfl htel, sum_range_sub]
    have h1 := hc.evalSeq_mul_dPoly_mono subset_union_left le_rfl hu l
    have h2 := hz.evalSeq_mul_dPoly_mono subset_union_right le_rfl hu l
    have h3 := h1 1
    have h4 := h2 1
    rw [one_mul, one_mul] at h3 h4
    have h5 : residuePairing c z P Q K 1 (dPoly (P ∪ Q) K u l) =
        residuePairing c z P Q K 1 (dPoly Q K u l) := by
      simp only [residuePairing_apply, mul_comm (dPoly (P ∪ Q) K u l), h2, mul_comm (dPoly Q K u l)]
    have h6 : residuePairing c z P Q K (dPoly (P ∪ Q) K u l) 1 =
        residuePairing c z P Q K (dPoly P K u l) 1 := by
      simp only [residuePairing_apply, mul_comm (dPoly (P ∪ Q) K u l), h1, mul_comm (dPoly P K u l)]
    rw [h3, h4, h5, h6]
    simp only [a, b, F, Nat.sub_zero, Nat.add_sub_cancel, Nat.sub_self, Nat.add_one_ne_zero, if_true,
      if_false, map_neg, LinearMap.neg_apply, neg_sub_neg]
  have hsum : ∀ m ∈ range (l + 1), xiJet ħ c P K u m * xiJet ħ z Q K u (l - m) =
      (if m = 0 then xiJet ħ z Q K u l else 0) + (if m = l then ħ • a l else 0) +
        ħ • ħ • (a m * b (l - m)) := by
    intro m hm
    rw [mem_range] at hm
    have hlm : l - m = 0 ↔ m = l := by omega
    simp only [xiJet, a, b, hlm, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ite_mul,
      mul_ite, one_mul, mul_one, zero_mul, mul_zero]
    split_ifs <;> subst_vars <;> first | omega | (simp <;> module)
  rw [sum_congr rfl hsum, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq',
    if_pos (mem_range.2 l.succ_pos), if_pos (mem_range.2 l.lt_succ_self), ← smul_sum, ← smul_sum,
    xiJet, xiJet, hd]
  simp only [a, b, smul_add]
  abel

/-- **Dressing twice is dressing by the product.** -/
theorem dressed_dressed (hc : IsAdapted c P K) (hd : IsAdapted d Q K) (hPQ : Disjoint P Q)
    {S : Finset ℂ} (hz : IsAdapted z S K) (hPS : Disjoint P S) (hQS : Disjoint Q S) :
    dressed ħ c (fun r => dressed ħ d z Q S K (X ^ r)) P S K =
      dressed ħ (tensorXi ħ c d) z (P ∪ Q) S K := by
  refine LinearMap.ext fun f => ?_
  rw [dressed_apply, dressed_apply]
  refine sum_congr rfl fun q hq => ?_
  have hu : q ∉ P ∪ Q := by
    simpa using ⟨fun h => disjoint_left.1 hPS h hq, fun h => disjoint_left.1 hQS h hq⟩
  set J : ℕ → R := fun l => xiJet ħ c P K q l
  set J' : ℕ → R := fun l => xiJet ħ d Q K q l
  set v : ℕ → R := fun n => evalSeq z (f * interp S K q n)
  have hin : ∀ l, dressed ħ d z Q S K (f * interp S K q l) =
      ∑ m ∈ range K, J' m * v (l + m) := by
    intro l
    rw [dressed_apply, sum_eq_single q]
    · refine sum_congr rfl fun m _ => ?_
      have h := (hz.mulRight f).evalSeq_interp_mul q q l m
      rw [evalSeq_mulRight, if_pos rfl, part, evalSeq_mulRight] at h
      rw [mul_assoc, h]
    · refine fun p _ hp => sum_eq_zero fun m _ => ?_
      have h := (hz.mulRight f).evalSeq_interp_mul q p l m
      rw [evalSeq_mulRight, if_neg (Ne.symm hp)] at h
      rw [mul_assoc f, h, mul_zero]
    · exact fun h => absurd hq h
  simp only [evalSeq_linearMap, hin, xiJet_tensorXi hc hd hPQ hu, sum_mul, mul_sum, ← mul_assoc]
  have hv : ∀ n, K ≤ n → v n = 0 := fun n hn => by simp [v, interp, not_lt.2 hn]
  symm
  calc _ = ∑ n ∈ range K, ∑ m ∈ range (n + 1), J m * J' (n - m) * v (m + (n - m)) :=
        sum_congr rfl fun n _ => sum_congr rfl fun m hm => by
          rw [Nat.add_sub_cancel' (Nat.le_of_lt_succ (mem_range.1 hm))]
    _ = ∑ m ∈ range K, ∑ j ∈ range (K - m), J m * J' j * v (m + j) :=
        sum_range_diag_flip K fun m j => J m * J' j * v (m + j)
    _ = _ := sum_congr rfl fun m _ => sum_subset (range_mono (Nat.sub_le K m)) fun j _ hj => by
        rw [hv (m + j) (by rw [mem_range] at hj; omega), mul_zero]

end QuantumGroup.GTL

end
