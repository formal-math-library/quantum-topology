/-
The commutation formulas for divided powers in the idempotented quantum group.
-/
import Canon.Lemmas.QuantumGroup.IdempotentedTriangular
import Canon.Lemmas.QuantumGroup.KBinomial
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.QuantumGroup.RestrictedWeight

/-!
# Commutation of divided powers in the idempotented quantum group

In the idempotented quantum group `U̇` of a root datum, for `q` not a root of unity,

* `E_i^(a) F_i^(b) 1_λ = ∑_t [a - b + ⟨h_i, λ⟩ choose t]_(q_i) F_i^(b-t) E_i^(a-t) 1_λ`,
* `F_i^(b) E_i^(a) 1_λ = ∑_t [b - a - ⟨h_i, λ⟩ choose t]_(q_i) E_i^(a-t) F_i^(b-t) 1_λ`,

the sums over `0 ≤ t ≤ min a b`, with Gaussian binomial coefficients whose upper argument is an
integer.  Both are the case of the letters `(e, i)`, `(-e, i)`, `e = ± 1`, of one formula.

The proof transports the commutation formula of a quantum `sl₂`-triple `E`, `F`, `K`
(`QuantumGroup.KBinomial.dividedPower_mul_dividedPower`) to `U̇ 1_λ`, which has no element `K_i`:
on the families `(f μ)` of elements of `U̇ 1_λ` with `f μ` of left weight `μ`, the letters
`(e, i)` and `(-e, i)` act by shifting the weight by `± e α_i`, and the operator that multiplies
the member of weight `μ` by `q_i ^ (e ⟨h_i, μ⟩)` plays the role of `K_i ^ e`.

## Main results

* `QuantumGroup.UdotOver.mkFrom_dividedPower_mul_dividedPower`: the formula in `U̇ 1_λ`.
* `QuantumGroup.AUdotOver.divWord_E_F`, `QuantumGroup.AUdotOver.divWord_F_E`: the two formulas
  for the products of divided powers of the integral form.
-/

namespace QuantumGroup

/-- The first two Gaussian binomial coefficients with an integer upper argument:
`[m choose 0] = 1` and `[m choose 1] = [m]`. -/
theorem qBinomialInt_zero_and_one {R : Type*} [CommRing R] (v : Rˣ) (m : ℤ) :
    qBinomialInt v m 0 = 1 ∧ qBinomialInt v m 1 = qInt v m := by
  unfold qBinomialInt
  split_ifs with hm
  · refine ⟨qBinomial_zero_right v _, ?_⟩
    rw [qBinomial_one_right, Int.toNat_of_nonneg hm]
  · refine ⟨by rw [qBinomial_zero_right, pow_zero, mul_one], ?_⟩
    rw [qBinomial_one_right, pow_one, neg_one_mul, ← qInt_neg, Nat.add_sub_cancel,
      Int.toNat_of_nonneg (by omega), neg_neg]

namespace UdotOver

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ) (k : Type*) [Field k] (q : kˣ)

/-- A letter `(e, i)` raises the left weight of an element of `U̇ 1_lam` by `e • α i`. -/
theorem ι_smul_mem_homSubmodule (lam mu : X) (s : ℤˣ × I) {y : From C α h k q lam}
    (hy : y ∈ homSubmodule C α h k q lam mu) :
    FreeAlgebra.ι k s • y ∈ homSubmodule C α h k q lam (mu + ((s.1 : ℤˣ) : ℤ) • α s.2) := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    rw [← mkFrom_word_cons]
    exact Submodule.subset_span ⟨s :: v, by rw [wt_cons, ← hv]; abel, rfl⟩
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [smul_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_comm]; exact Submodule.smul_mem _ c ha

/-- On the elements of `U̇ 1_lam` of left weight `mu` the commutator of the letters `(e, i)` and
`(-e, i)` acts as the quantum integer `[e ⟨h_i, mu⟩]` at `q_i`. -/
theorem commutator_smul_eq (lam mu : X) (e : ℤˣ) (i : I) {y : From C α h k q lam}
    (hy : y ∈ homSubmodule C α h k q lam mu) :
    (FreeAlgebra.ι k (e, i) * FreeAlgebra.ι k (-e, i) -
        FreeAlgebra.ι k (-e, i) * FreeAlgebra.ι k (e, i)) • y =
      qInt (q ^ C.d i) (((e : ℤˣ) : ℤ) * h i mu) • y := by
  classical
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    have hswap := mkFrom_swap C α h k q lam e i i v
    rw [if_pos rfl, hv] at hswap
    rw [sub_smul, mul_smul, mul_smul]
    simp only [← mkFrom_word_cons]
    rw [hswap, sub_sub_cancel]
    congr 1
    rcases Int.units_eq_one_or e with rfl | rfl
    · simp
    · simp [qInt_neg]
  | zero => rw [smul_zero, smul_zero]
  | add a b _ _ ha hb => rw [smul_add, ha, hb, smul_add]
  | smul c a _ ha => rw [smul_comm, ha, smul_comm]

/-- The families `(f mu)` of elements of `U̇ 1_lam` in which `f mu` has left weight `mu`. -/
noncomputable def wtFamily (lam : X) : Submodule k (X → From C α h k q lam) where
  carrier := {f | ∀ mu, f mu ∈ homSubmodule C α h k q lam mu}
  add_mem' hf hg mu := Submodule.add_mem _ (hf mu) (hg mu)
  zero_mem' _ := Submodule.zero_mem _
  smul_mem' c _ hf mu := Submodule.smul_mem _ c (hf mu)

/-- The operator of a letter `(e, i)` on the families of elements of `U̇ 1_lam`: the member of
left weight `mu` of the image is the letter applied to the member of left weight
`mu - e • α i`. -/
noncomputable def letterOp (lam : X) (s : ℤˣ × I) : Module.End k (wtFamily C α h k q lam) where
  toFun f := ⟨fun mu => FreeAlgebra.ι k s • f.1 (mu - ((s.1 : ℤˣ) : ℤ) • α s.2), fun mu => by
    have hmem := ι_smul_mem_homSubmodule C α h k q lam _ s (f.2 (mu - ((s.1 : ℤˣ) : ℤ) • α s.2))
    rwa [sub_add_cancel] at hmem⟩
  map_add' f g := by
    apply Subtype.ext
    funext mu
    simp [smul_add]
  map_smul' c f := by
    apply Subtype.ext
    funext mu
    exact smul_comm _ c _

theorem letterOp_apply (lam : X) (s : ℤˣ × I) (f : wtFamily C α h k q lam) (mu : X) :
    (letterOp C α h k q lam s f).1 mu =
      FreeAlgebra.ι k s • f.1 (mu - ((s.1 : ℤˣ) : ℤ) • α s.2) :=
  rfl

/-- The operator on the families of elements of `U̇ 1_lam` that multiplies the member of left
weight `mu` by `q_i ^ (s ⟨h_i, mu⟩)`; for `s = 1` it plays the role of `K_i`. -/
noncomputable def weightOp (lam : X) (i : I) (s : ℤ) : Module.End k (wtFamily C α h k q lam) where
  toFun f := ⟨fun mu => ((q ^ C.d i : kˣ) : k) ^ (s * h i mu) • f.1 mu,
    fun mu => Submodule.smul_mem _ _ (f.2 mu)⟩
  map_add' f g := by
    apply Subtype.ext
    funext mu
    simp [smul_add]
  map_smul' c f := by
    apply Subtype.ext
    funext mu
    exact smul_comm _ c _

theorem weightOp_apply (lam : X) (i : I) (s : ℤ) (f : wtFamily C α h k q lam) (mu : X) :
    (weightOp C α h k q lam i s f).1 mu = ((q ^ C.d i : kˣ) : k) ^ (s * h i mu) • f.1 mu :=
  rfl

section Relations

variable (lam : X) (i : I)

/-- The weight operators of opposite exponents are inverse to each other. -/
theorem weightOp_mul_weightOp_neg (s : ℤ) :
    weightOp C α h k q lam i s * weightOp C α h k q lam i (-s) = 1 := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext mu
  rw [Module.End.mul_apply, weightOp_apply, weightOp_apply, smul_smul,
    ← zpow_add₀ (Units.ne_zero _), neg_mul, add_neg_cancel, zpow_zero, one_smul]
  rfl

/-- The weight operator and the operator of a letter `(e, i)` commute up to the factor
`q_i ^ (2 s e)`, when `⟨h_i, α_i⟩ = 2`. -/
theorem weightOp_mul_letterOp (hi : h i (α i) = 2) (s : ℤ) (e : ℤˣ) :
    weightOp C α h k q lam i s * letterOp C α h k q lam (e, i) =
      ((q ^ C.d i : kˣ) : k) ^ (2 * s * ((e : ℤˣ) : ℤ)) •
        (letterOp C α h k q lam (e, i) * weightOp C α h k q lam i s) := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext mu
  rw [Module.End.mul_apply, weightOp_apply, letterOp_apply]
  show _ = ((q ^ C.d i : kˣ) : k) ^ (2 * s * ((e : ℤˣ) : ℤ)) • (FreeAlgebra.ι k (e, i) •
    (((q ^ C.d i : kˣ) : k) ^ (s * h i (mu - ((e : ℤˣ) : ℤ) • α i)) •
      f.1 (mu - ((e : ℤˣ) : ℤ) • α i)))
  rw [smul_comm (FreeAlgebra.ι k (e, i)), smul_smul, ← zpow_add₀ (Units.ne_zero _), map_sub,
    map_zsmul, hi]
  congr 2
  simp only [smul_eq_mul]
  ring

/-- The commutator of the operators of the letters `(e, i)` and `(-e, i)` is
`(K - K⁻¹) / (q_i - q_i⁻¹)` for the weight operator `K` of exponent `e`. -/
theorem letterOp_commutator
    (hv : ((q ^ C.d i : kˣ) : k) - ((q ^ C.d i : kˣ) : k)⁻¹ ≠ 0) (e : ℤˣ) :
    letterOp C α h k q lam (e, i) * letterOp C α h k q lam (-e, i) -
        letterOp C α h k q lam (-e, i) * letterOp C α h k q lam (e, i) =
      (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i : kˣ) : k)⁻¹)⁻¹ •
        (weightOp C α h k q lam i ((e : ℤˣ) : ℤ) -
          weightOp C α h k q lam i (-((e : ℤˣ) : ℤ))) := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext mu
  have e1 : mu - ((e : ℤˣ) : ℤ) • α i - (((-e : ℤˣ) : ℤˣ) : ℤ) • α i = mu := by
    rw [Units.val_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have e2 : mu - (((-e : ℤˣ) : ℤˣ) : ℤ) • α i - ((e : ℤˣ) : ℤ) • α i = mu := by
    rw [Units.val_neg, neg_smul, sub_neg_eq_add, add_sub_cancel_right]
  have hcomm := commutator_smul_eq C α h k q lam mu e i (f.2 mu)
  rw [sub_smul, mul_smul, mul_smul] at hcomm
  show FreeAlgebra.ι k (e, i) • (FreeAlgebra.ι k (-e, i) •
      f.1 (mu - ((e : ℤˣ) : ℤ) • α i - (((-e : ℤˣ) : ℤˣ) : ℤ) • α i)) -
    FreeAlgebra.ι k (-e, i) • (FreeAlgebra.ι k (e, i) •
      f.1 (mu - (((-e : ℤˣ) : ℤˣ) : ℤ) • α i - ((e : ℤˣ) : ℤ) • α i)) =
    (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i : kˣ) : k)⁻¹)⁻¹ •
      (((q ^ C.d i : kˣ) : k) ^ (((e : ℤˣ) : ℤ) * h i mu) • f.1 mu -
        ((q ^ C.d i : kˣ) : k) ^ (-((e : ℤˣ) : ℤ) * h i mu) • f.1 mu)
  rw [e1, e2, hcomm, qInt_eq_div _ hv, ← sub_smul, smul_smul, neg_mul, div_eq_inv_mul]

/-- A power of the operator of a letter, on the member of left weight `mu`. -/
theorem letterOp_pow_apply (s : ℤˣ × I) (n : ℕ) (f : wtFamily C α h k q lam) (mu : X) :
    ((letterOp C α h k q lam s ^ n) f).1 mu =
      FreeAlgebra.ι k s ^ n • f.1 (mu - ((n : ℤ) * ((s.1 : ℤˣ) : ℤ)) • α s.2) := by
  induction n generalizing f mu with
  | zero => simp
  | succ n ih =>
    have harg : mu - ((n : ℤ) * ((s.1 : ℤˣ) : ℤ)) • α s.2 - ((s.1 : ℤˣ) : ℤ) • α s.2 =
        mu - (((n + 1 : ℕ) : ℤ) * ((s.1 : ℤˣ) : ℤ)) • α s.2 := by
      push_cast
      rw [add_mul, add_smul, one_mul]
      abel
    rw [pow_succ, Module.End.mul_apply, ih, letterOp_apply, harg, pow_succ,
      mul_smul (FreeAlgebra.ι k s ^ n) (FreeAlgebra.ι k s)]

/-- A divided power of the operator of a letter, on the member of left weight `mu`. -/
theorem dividedPower_letterOp_apply (v : kˣ) (s : ℤˣ × I) (n : ℕ)
    (f : wtFamily C α h k q lam) (mu : X) :
    ((dividedPowerB v (letterOp C α h k q lam s) n) f).1 mu =
      dividedPowerB v (FreeAlgebra.ι k s) n •
        f.1 (mu - ((n : ℤ) * ((s.1 : ℤˣ) : ℤ)) • α s.2) := by
  unfold dividedPowerB
  rw [LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, letterOp_pow_apply, smul_assoc]

/-- The element `[K; c]` of the weight operators multiplies the member of left weight `mu` by
the quantum integer `[s ⟨h_i, mu⟩ + c]`. -/
theorem kBracket_weightOp_apply
    (hv : ((q ^ C.d i : kˣ) : k) - ((q ^ C.d i : kˣ) : k)⁻¹ ≠ 0) (s c : ℤ)
    (f : wtFamily C α h k q lam) (mu : X) :
    ((kBracket (q ^ C.d i) (weightOp C α h k q lam i s) (weightOp C α h k q lam i (-s)) c) f).1
        mu = qInt (q ^ C.d i) (s * h i mu + c) • f.1 mu := by
  have hv0 : ((q ^ C.d i : kˣ) : k) ≠ 0 := Units.ne_zero _
  show (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i : kˣ) : k)⁻¹)⁻¹ •
    (((q ^ C.d i : kˣ) : k) ^ c • (((q ^ C.d i : kˣ) : k) ^ (s * h i mu) • f.1 mu) -
      ((q ^ C.d i : kˣ) : k) ^ (-c) • (((q ^ C.d i : kˣ) : k) ^ (-s * h i mu) • f.1 mu)) = _
  rw [smul_smul, smul_smul, ← sub_smul, smul_smul, qInt_eq_div _ hv, ← zpow_add₀ hv0,
    ← zpow_add₀ hv0, div_eq_inv_mul]
  congr 4 <;> ring

/-- The element `[K; c choose t]` of the weight operators multiplies the member of left weight
`mu` by `∏_{j < t} [s ⟨h_i, mu⟩ + c - j] / [j + 1]`. -/
theorem kBinom_weightOp_apply
    (hv : ((q ^ C.d i : kˣ) : k) - ((q ^ C.d i : kˣ) : k)⁻¹ ≠ 0) (s c : ℤ) (t : ℕ)
    (f : wtFamily C α h k q lam) (mu : X) :
    ((kBinom (q ^ C.d i) (weightOp C α h k q lam i s) (weightOp C α h k q lam i (-s)) c t) f).1
        mu = (∏ j ∈ Finset.range t, (qInt (q ^ C.d i) ((j : ℤ) + 1))⁻¹ *
          qInt (q ^ C.d i) (s * h i mu + c - j)) • f.1 mu := by
  induction t generalizing f with
  | zero => simp [kBinom]
  | succ t ih =>
    rw [kBinom, Module.End.mul_apply, ih, LinearMap.smul_apply, Submodule.coe_smul,
      Pi.smul_apply, kBracket_weightOp_apply C α h k q lam i hv, smul_smul, smul_smul,
      Finset.prod_range_succ, add_sub_assoc, mul_assoc]

end Relations

section Formula

variable (lam : X)

/-- A divided power of the operator of a letter carries the member of left weight `nu` to the
member of left weight `nu + (n e) • α i`. -/
theorem dividedPower_letterOp_apply_of_eq (v : kˣ) (s : ℤˣ × I) (n : ℕ)
    (f : wtFamily C α h k q lam) {mu nu : X}
    (hnu : nu + ((n : ℤ) * ((s.1 : ℤˣ) : ℤ)) • α s.2 = mu) :
    ((dividedPowerB v (letterOp C α h k q lam s) n) f).1 mu =
      dividedPowerB v (FreeAlgebra.ι k s) n • f.1 nu := by
  subst hnu
  rw [dividedPower_letterOp_apply, add_sub_cancel_right]

/-- The family with the class of the empty word in left weight `lam` and zero elsewhere. -/
noncomputable def vacFamily [DecidableEq X] : wtFamily C α h k q lam :=
  ⟨Pi.single lam (mkFrom C α h k q lam 1), fun mu => by
    by_cases hmu : mu = lam
    · subst hmu
      rw [Pi.single_eq_same]
      exact one_mem C α h k q mu
    · rw [Pi.single_eq_of_ne hmu]
      exact Submodule.zero_mem _⟩

theorem vacFamily_apply_self [DecidableEq X] :
    (vacFamily C α h k q lam).1 lam = mkFrom C α h k q lam 1 :=
  Pi.single_eq_same (M := fun _ => From C α h k q lam) lam (mkFrom C α h k q lam 1)

/-- The commutation formula for divided powers in `U̇ 1_lam`, for a root datum and `q_i` not a
root of unity: with `x = (e, i)` and `y = (-e, i)`,
`x^(a) y^(b) 1_lam = ∑_t c_t y^(b-t) x^(a-t) 1_lam`, the sum over `0 ≤ t ≤ min a b`, where
`c_t = ∏_{j < t} [e ⟨h_i, lam⟩ + a - b - j] / [j + 1]` at `q_i`. -/
theorem mkFrom_dividedPower_mul_dividedPower_of_rootDatum
    (hroot : ∀ i j, h i (α j) = C.cartan i j) (e : ℤˣ) (i : I)
    (hv : ∀ n : ℕ, n ≠ 0 → (q ^ C.d i) ^ n ≠ 1) (a b : ℕ) :
    mkFrom C α h k q lam (dividedPowerB (q ^ C.d i) (FreeAlgebra.ι k (e, i)) a *
        dividedPowerB (q ^ C.d i) (FreeAlgebra.ι k (-e, i)) b) =
      ∑ t ∈ Finset.range (min a b + 1),
        (∏ j ∈ Finset.range t, (qInt (q ^ C.d i) ((j : ℤ) + 1))⁻¹ *
          qInt (q ^ C.d i) (((e : ℤˣ) : ℤ) * h i lam + a - b - j)) •
          mkFrom C α h k q lam (dividedPowerB (q ^ C.d i) (FreeAlgebra.ι k (-e, i)) (b - t) *
            dividedPowerB (q ^ C.d i) (FreeAlgebra.ι k (e, i)) (a - t)) := by
  classical
  have hd := KBinomial.sub_inv_ne_zero hv
  have hi : h i (α i) = 2 := by rw [hroot, C.cartan_diag]
  have hee : ((e : ℤˣ) : ℤ) * ((e : ℤˣ) : ℤ) = 1 := by
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp
  have hKE := weightOp_mul_letterOp C α h k q lam i hi ((e : ℤˣ) : ℤ) e
  have hKF := weightOp_mul_letterOp C α h k q lam i hi ((e : ℤˣ) : ℤ) (-e)
  rw [show 2 * ((e : ℤˣ) : ℤ) * ((e : ℤˣ) : ℤ) = 2 by rw [mul_assoc, hee, mul_one]] at hKE
  rw [show 2 * ((e : ℤˣ) : ℤ) * (((-e : ℤˣ) : ℤˣ) : ℤ) = -2 by
    rw [Units.val_neg, mul_neg, mul_assoc, hee, mul_one]] at hKF
  have hK'K : weightOp C α h k q lam i (-((e : ℤˣ) : ℤ)) *
      weightOp C α h k q lam i ((e : ℤˣ) : ℤ) = 1 := by
    have := weightOp_mul_weightOp_neg C α h k q lam i (-((e : ℤˣ) : ℤ))
    rwa [neg_neg] at this
  have key := KBinomial.dividedPower_mul_dividedPower
    (U := Module.End k (wtFamily C α h k q lam)) (E := letterOp C α h k q lam (e, i))
    (F := letterOp C α h k q lam (-e, i)) (K := weightOp C α h k q lam i ((e : ℤˣ) : ℤ))
    (K' := weightOp C α h k q lam i (-((e : ℤˣ) : ℤ))) hv
    (weightOp_mul_weightOp_neg C α h k q lam i ((e : ℤˣ) : ℤ)) hK'K hKE hKF
    (letterOp_commutator C α h k q lam i hd e) a b
  -- evaluate on the family of `1_lam`, at the left weight `lam + ((a - b) e) • α i`
  have key2 := congrArg (fun T : Module.End k (wtFamily C α h k q lam) =>
    (T (vacFamily C α h k q lam)).1 (lam + (((a : ℤ) - b) * ((e : ℤˣ) : ℤ)) • α i)) key
  have hL : lam + ((b : ℤ) * (((-e : ℤˣ) : ℤˣ) : ℤ)) • α i + ((a : ℤ) * ((e : ℤˣ) : ℤ)) • α i =
      lam + (((a : ℤ) - b) * ((e : ℤˣ) : ℤ)) • α i := by
    rw [Units.val_neg]
    module
  rw [Module.End.mul_apply,
    dividedPower_letterOp_apply_of_eq C α h k q lam _ (e, i) a _ hL,
    dividedPower_letterOp_apply_of_eq C α h k q lam _ (-e, i) b _ rfl,
    vacFamily_apply_self, smul_mkFrom, smul_mkFrom, mul_one] at key2
  rw [key2, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t ≤ min a b := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have hta : t ≤ a := le_trans ht' (min_le_left a b)
  have htb : t ≤ b := le_trans ht' (min_le_right a b)
  have hR : lam + (((a - t : ℕ) : ℤ) * ((e : ℤˣ) : ℤ)) • α i +
      (((b - t : ℕ) : ℤ) * (((-e : ℤˣ) : ℤˣ) : ℤ)) • α i =
      lam + (((a : ℤ) - b) * ((e : ℤˣ) : ℤ)) • α i := by
    rw [Units.val_neg, Nat.cast_sub hta, Nat.cast_sub htb]
    module
  rw [Module.End.mul_apply, Module.End.mul_apply,
    dividedPower_letterOp_apply_of_eq C α h k q lam _ (-e, i) (b - t) _ hR,
    kBinom_weightOp_apply C α h k q lam i hd,
    dividedPower_letterOp_apply_of_eq C α h k q lam _ (e, i) (a - t) _ rfl,
    vacFamily_apply_self,
    smul_comm (dividedPowerB (q ^ C.d i) (FreeAlgebra.ι k (-e, i)) (b - t)),
    smul_mkFrom, smul_mkFrom, mul_one]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 2
  rw [map_add, map_zsmul, hi, Nat.cast_sub hta]
  simp only [smul_eq_mul]
  linear_combination (2 * ((a : ℤ) - t)) * hee

/-- Outside root data every class in `U̇ 1_lam` is zero. -/
theorem mkFrom_eq_zero_of_not_rootDatum (hroot : ¬ ∀ i j, h i (α j) = C.cartan i j)
    (x : FreeAlgebra k (ℤˣ × I)) : mkFrom C α h k q lam x = 0 :=
  (mkFrom_eq_zero_iff C α h k q lam x).2 (Submodule.subset_span (Or.inr hroot))

/-- The commutation formula for divided powers in `U̇ 1_lam`, for `q_i` not a root of unity:
with `x = (e, i)` and `y = (-e, i)`,
`x^(a) y^(b) 1_lam = ∑_t [e ⟨h_i, lam⟩ + a - b choose t]_(q_i) y^(b-t) x^(a-t) 1_lam`,
the sum over `0 ≤ t ≤ min a b`. -/
theorem mkFrom_dividedPower_mul_dividedPower (e : ℤˣ) (i : I)
    (hv : ∀ n : ℤ, (q ^ C.d i) ^ n = 1 → n = 0) (a b : ℕ) :
    mkFrom C α h k q lam (dividedPowerB (q ^ C.d i) (FreeAlgebra.ι k (e, i)) a *
        dividedPowerB (q ^ C.d i) (FreeAlgebra.ι k (-e, i)) b) =
      ∑ t ∈ Finset.range (min a b + 1),
        qBinomialInt (q ^ C.d i) (((e : ℤˣ) : ℤ) * h i lam + a - b) t •
          mkFrom C α h k q lam (dividedPowerB (q ^ C.d i) (FreeAlgebra.ι k (-e, i)) (b - t) *
            dividedPowerB (q ^ C.d i) (FreeAlgebra.ι k (e, i)) (a - t)) := by
  have hv' : ∀ n : ℕ, n ≠ 0 → (q ^ C.d i) ^ n ≠ 1 := fun n hn h1 =>
    hn (by exact_mod_cast hv n (by rw [zpow_natCast]; exact h1))
  by_cases hroot : ∀ i j, h i (α j) = C.cartan i j
  · rw [mkFrom_dividedPower_mul_dividedPower_of_rootDatum C α h k q lam hroot e i hv' a b]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [KBinomial.prod_qInt_eq_ite hv']
    rfl
  · simp [mkFrom_eq_zero_of_not_rootDatum C α h k q lam hroot]

/-- The ring homomorphism `T ↦ q` sends the Gaussian binomial with integer upper argument at
`T ^ d` to the one at `q ^ d`. -/
theorem laurentEval_qBinomialInt (d : ℕ) (m : ℤ) (t : ℕ) :
    laurentEval k q (qBinomialInt ((LaurentPolynomial.isUnit_T 1).unit ^ d) m t) =
      qBinomialInt (q ^ d) m t := by
  unfold qBinomialInt
  split_ifs
  · exact laurentEval_qBinomial k q d _ t
  · rw [map_mul, map_pow, map_neg, map_one, laurentEval_qBinomial]

/-- The product of divided powers of a sequence with two terms. -/
theorem divWordFree_pair (s s' : ℤˣ × I × ℕ) :
    divWordFree C k q [s, s'] =
      dividedPowerB (q ^ C.d s.2.1) (FreeAlgebra.ι k (s.1, s.2.1)) s.2.2 *
        dividedPowerB (q ^ C.d s'.2.1) (FreeAlgebra.ι k (s'.1, s'.2.1)) s'.2.2 := by
  simp [divWordFree]

end Formula

end UdotOver

namespace AUdotOver

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ) (k : Type*) [Field k] (q : kˣ)

/-- The commutation formula for divided powers in the integral form `AU̇`, for `q` not a root of
unity: for the letters `x = (e, i)` and `y = (e', i)` of opposite signs,
`x^(a) y^(b) 1_lam = ∑_t [e ⟨h_i, lam⟩ + a - b choose t]_(q_i) y^(b-t) x^(a-t) 1_lam`, the sum
over `0 ≤ t ≤ min a b`, with the Gaussian binomial coefficients taken in `ℤ[T, T⁻¹]` at
`T ^ d i`. -/
theorem divWord_commutation (hq : ∀ n : ℤ, q ^ n = 1 → n = 0) {e e' : ℤˣ} (he : e' = -e) (i : I)
    (a b : ℕ) (lam mu : X) (hw : lam + Udot.wtDiv α [(e, i, a), (e', i, b)] = mu)
    (hw' : ∀ t : Fin (min a b + 1),
      lam + Udot.wtDiv α [(e', i, b - t), (e, i, a - t)] = mu) :
    divWord C α h k q [(e, i, a), (e', i, b)] lam mu hw =
      ∑ t : Fin (min a b + 1),
        qBinomialInt ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i)
            (((e : ℤˣ) : ℤ) * h i lam + a - b) t •
          divWord C α h k q [(e', i, b - t), (e, i, a - t)] lam mu (hw' t) := by
  subst he
  apply val_injective
  apply UdotOver.valₗ_injective
  rw [map_sum, map_sum, val_divWord, UdotOver.valₗ_divWord, UdotOver.divWordFree_pair,
    UdotOver.mkFrom_dividedPower_mul_dividedPower C α h k q lam e i
      (pow_zpow_eq_one _ hq (C.d_pos i).ne') a b,
    Finset.sum_range fun t => qBinomialInt (q ^ C.d i) (((e : ℤˣ) : ℤ) * h i lam + a - b) t •
      UdotOver.mkFrom C α h k q lam
        (dividedPowerB (q ^ C.d i) (FreeAlgebra.ι k (-e, i)) (b - t) *
          dividedPowerB (q ^ C.d i) (FreeAlgebra.ι k (e, i)) (a - t))]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul, val_divWord, UdotOver.laurent_smul_def, UdotOver.laurentEval_qBinomialInt,
    map_smul, UdotOver.valₗ_divWord, UdotOver.divWordFree_pair]

/-- In `AU̇`, for `q` not a root of unity,
`E_i^(a) F_i^(b) 1_lam = ∑_t [a - b + ⟨h_i, lam⟩ choose t]_(q_i) F_i^(b-t) E_i^(a-t) 1_lam`,
the sum over `0 ≤ t ≤ min a b`. -/
theorem divWord_E_F (hq : ∀ n : ℤ, q ^ n = 1 → n = 0) (i : I) (a b : ℕ) (lam mu : X)
    (hw : lam + Udot.wtDiv α [((1 : ℤˣ), i, a), ((-1 : ℤˣ), i, b)] = mu)
    (hw' : ∀ t : Fin (min a b + 1),
      lam + Udot.wtDiv α [((-1 : ℤˣ), i, b - t), ((1 : ℤˣ), i, a - t)] = mu) :
    divWord C α h k q [(1, i, a), (-1, i, b)] lam mu hw =
      ∑ t : Fin (min a b + 1),
        qBinomialInt ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i)
            ((a : ℤ) - b + h i lam) t •
          divWord C α h k q [(-1, i, b - t), (1, i, a - t)] lam mu (hw' t) := by
  rw [divWord_commutation C α h k q hq rfl i a b lam mu hw hw']
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 2
  rw [Units.val_one, one_mul]
  ring

/-- In `AU̇`, for `q` not a root of unity,
`F_i^(a) E_i^(b) 1_lam = ∑_t [a - b - ⟨h_i, lam⟩ choose t]_(q_i) E_i^(b-t) F_i^(a-t) 1_lam`,
the sum over `0 ≤ t ≤ min a b`. -/
theorem divWord_F_E (hq : ∀ n : ℤ, q ^ n = 1 → n = 0) (i : I) (a b : ℕ) (lam mu : X)
    (hw : lam + Udot.wtDiv α [((-1 : ℤˣ), i, a), ((1 : ℤˣ), i, b)] = mu)
    (hw' : ∀ t : Fin (min a b + 1),
      lam + Udot.wtDiv α [((1 : ℤˣ), i, b - t), ((-1 : ℤˣ), i, a - t)] = mu) :
    divWord C α h k q [(-1, i, a), (1, i, b)] lam mu hw =
      ∑ t : Fin (min a b + 1),
        qBinomialInt ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i)
            ((a : ℤ) - b - h i lam) t •
          divWord C α h k q [(1, i, b - t), (-1, i, a - t)] lam mu (hw' t) := by
  rw [divWord_commutation C α h k q hq (neg_neg 1).symm i a b lam mu hw hw']
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 2
  rw [Units.val_neg, Units.val_one, neg_one_mul]
  ring

/-- In `AU̇`, for `q` not a root of unity,
`E_i^(2) F_i 1_lam = F_i E_i^(2) 1_lam + [⟨h_i, lam⟩ + 1]_(q_i) E_i 1_lam`. -/
theorem divWord_E_two_F (hq : ∀ n : ℤ, q ^ n = 1 → n = 0) (i : I) (lam mu : X)
    (hw : lam + Udot.wtDiv α [((1 : ℤˣ), i, 2), ((-1 : ℤˣ), i, 1)] = mu)
    (hw₁ : lam + Udot.wtDiv α [((-1 : ℤˣ), i, 1), ((1 : ℤˣ), i, 2)] = mu)
    (hw₂ : lam + Udot.wtDiv α [((1 : ℤˣ), i, 1)] = mu) :
    divWord C α h k q [(1, i, 2), (-1, i, 1)] lam mu hw =
      divWord C α h k q [(-1, i, 1), (1, i, 2)] lam mu hw₁ +
        qInt ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i) (h i lam + 1) •
          divWord C α h k q [(1, i, 1)] lam mu hw₂ := by
  apply val_injective
  apply UdotOver.valₗ_injective
  rw [map_add, map_add, map_smul, val_divWord, val_divWord, val_divWord,
    UdotOver.laurent_smul_def, UdotOver.laurentEval_qInt, map_smul, UdotOver.valₗ_divWord,
    UdotOver.valₗ_divWord, UdotOver.valₗ_divWord, UdotOver.divWordFree_pair,
    UdotOver.divWordFree_pair, UdotOver.divWordFree_singleton,
    UdotOver.mkFrom_dividedPower_mul_dividedPower C α h k q lam 1 i
      (pow_zpow_eq_one _ hq (C.d_pos i).ne') 2 1,
    show min 2 1 + 1 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one,
    (qBinomialInt_zero_and_one _ _).1, (qBinomialInt_zero_and_one _ _).2, one_smul,
    dividedPower_zero, one_mul]
  congr 3
  rw [Units.val_one, one_mul]
  push_cast
  ring

/-- In `AU̇`, for `q` not a root of unity,
`E_i F_i^(2) 1_lam = F_i^(2) E_i 1_lam + [⟨h_i, lam⟩ - 1]_(q_i) F_i 1_lam`. -/
theorem divWord_E_F_two (hq : ∀ n : ℤ, q ^ n = 1 → n = 0) (i : I) (lam mu : X)
    (hw : lam + Udot.wtDiv α [((1 : ℤˣ), i, 1), ((-1 : ℤˣ), i, 2)] = mu)
    (hw₁ : lam + Udot.wtDiv α [((-1 : ℤˣ), i, 2), ((1 : ℤˣ), i, 1)] = mu)
    (hw₂ : lam + Udot.wtDiv α [((-1 : ℤˣ), i, 1)] = mu) :
    divWord C α h k q [(1, i, 1), (-1, i, 2)] lam mu hw =
      divWord C α h k q [(-1, i, 2), (1, i, 1)] lam mu hw₁ +
        qInt ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i) (h i lam - 1) •
          divWord C α h k q [(-1, i, 1)] lam mu hw₂ := by
  apply val_injective
  apply UdotOver.valₗ_injective
  rw [map_add, map_add, map_smul, val_divWord, val_divWord, val_divWord,
    UdotOver.laurent_smul_def, UdotOver.laurentEval_qInt, map_smul, UdotOver.valₗ_divWord,
    UdotOver.valₗ_divWord, UdotOver.valₗ_divWord, UdotOver.divWordFree_pair,
    UdotOver.divWordFree_pair, UdotOver.divWordFree_singleton,
    UdotOver.mkFrom_dividedPower_mul_dividedPower C α h k q lam 1 i
      (pow_zpow_eq_one _ hq (C.d_pos i).ne') 1 2,
    show min 1 2 + 1 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one,
    (qBinomialInt_zero_and_one _ _).1, (qBinomialInt_zero_and_one _ _).2, one_smul,
    dividedPower_zero, mul_one]
  congr 3
  rw [Units.val_one, one_mul]
  push_cast
  ring

/-- The formula `divWord_E_F` as a product in `AU̇`: `(E_i^(a) 1_mu) (F_i^(b) 1_lam)` is
`∑_t [a - b + ⟨h_i, lam⟩ choose t]_(q_i) F_i^(b-t) E_i^(a-t) 1_lam`. -/
theorem comp_divWord_E_F (hq : ∀ n : ℤ, q ^ n = 1 → n = 0) (i : I) (a b : ℕ) (lam mu nu : X)
    (hb : lam + Udot.wtDiv α [((-1 : ℤˣ), i, b)] = mu)
    (ha : mu + Udot.wtDiv α [((1 : ℤˣ), i, a)] = nu)
    (hw' : ∀ t : Fin (min a b + 1),
      lam + Udot.wtDiv α [((-1 : ℤˣ), i, b - t), ((1 : ℤˣ), i, a - t)] = nu) :
    comp C α h k q lam mu nu (divWord C α h k q [(1, i, a)] mu nu ha)
        (divWord C α h k q [(-1, i, b)] lam mu hb) =
      ∑ t : Fin (min a b + 1),
        qBinomialInt ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i)
            ((a : ℤ) - b + h i lam) t •
          divWord C α h k q [(-1, i, b - t), (1, i, a - t)] lam nu (hw' t) := by
  have hw : lam + Udot.wtDiv α ([((1 : ℤˣ), i, a)] ++ [((-1 : ℤˣ), i, b)]) = nu := by
    rw [UdotOver.wtDiv_append, add_comm (Udot.wtDiv α _), ← add_assoc, hb, ha]
  rw [comp_divWord' C α h k q lam mu nu _ _ ha hb hw]
  exact divWord_E_F C α h k q hq i a b lam nu hw hw'

/-- The formula `divWord_F_E` as a product in `AU̇`: `(F_i^(a) 1_mu) (E_i^(b) 1_lam)` is
`∑_t [a - b - ⟨h_i, lam⟩ choose t]_(q_i) E_i^(b-t) F_i^(a-t) 1_lam`. -/
theorem comp_divWord_F_E (hq : ∀ n : ℤ, q ^ n = 1 → n = 0) (i : I) (a b : ℕ) (lam mu nu : X)
    (hb : lam + Udot.wtDiv α [((1 : ℤˣ), i, b)] = mu)
    (ha : mu + Udot.wtDiv α [((-1 : ℤˣ), i, a)] = nu)
    (hw' : ∀ t : Fin (min a b + 1),
      lam + Udot.wtDiv α [((1 : ℤˣ), i, b - t), ((-1 : ℤˣ), i, a - t)] = nu) :
    comp C α h k q lam mu nu (divWord C α h k q [(-1, i, a)] mu nu ha)
        (divWord C α h k q [(1, i, b)] lam mu hb) =
      ∑ t : Fin (min a b + 1),
        qBinomialInt ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i)
            ((a : ℤ) - b - h i lam) t •
          divWord C α h k q [(1, i, b - t), (-1, i, a - t)] lam nu (hw' t) := by
  have hw : lam + Udot.wtDiv α ([((-1 : ℤˣ), i, a)] ++ [((1 : ℤˣ), i, b)]) = nu := by
    rw [UdotOver.wtDiv_append, add_comm (Udot.wtDiv α _), ← add_assoc, hb, ha]
  rw [comp_divWord' C α h k q lam mu nu _ _ ha hb hw]
  exact divWord_F_E C α h k q hq i a b lam nu hw hw'

end AUdotOver

end QuantumGroup
