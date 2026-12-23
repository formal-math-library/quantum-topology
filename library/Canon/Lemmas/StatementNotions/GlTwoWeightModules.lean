/-
Modules of the idempotented quantum group of gl_2 with weight spaces of dimension at most one.
-/
import Canon.QuantumGroup.GlDatum
import Canon.Lemmas.QuantumGroup.Idempotented
import Canon.Lemmas.QuantumGroup.GenericParameter

/-!
# Weight modules of `U̇_q(gl_2)` with lines as weight spaces

Two coefficient functions `c`, `d` on the weights let `E` and `F` act on the functions on the
weights by weighted shifts. If the coefficients respect a set `P` of weights and satisfy the
commutator relation on it, the matrix entries of this action are linear functionals on the
morphism spaces of `U̇_q(gl_2)` that are multiplicative. They separate elements of `U̇_q(gl_2)`.

* `StatementNotions.GlTwo.value`: the matrix entry.
* `StatementNotions.GlTwo.value_one`, `value_comp`, `value_of_not`: units, products, the support.
* `StatementNotions.GlTwo.value_divWord_one`: the value at a generator.
* `StatementNotions.GlTwo.level`: coefficients that satisfy the relation on all weights.
-/

open QuantumGroup

namespace StatementNotions.GlTwo

noncomputable section

/-- The weights of `gl_2`. -/
abbrev Weight : Type := Fin 2 → ℤ

/-- The simple root of `gl_2`. -/
abbrev alpha : Weight := (ReductiveDatum.gl 2).root 0

/-- `gl_2` has one node. -/
theorem node_eq (i : Fin (2 - 1)) : i = 0 := Fin.ext (by omega)

/-- The coroot of `gl_2` takes the difference of the entries. -/
theorem coroot_apply (ν : Weight) : (ReductiveDatum.gl 2).coroot 0 ν = ν 0 - ν 1 := rfl

/-- The morphism spaces of `U̇_q(gl_2)`. -/
abbrev H (lam mu : Weight) : Type _ :=
  Udot.Hom (glCartan 2) (ReductiveDatum.gl 2).root (ReductiveDatum.gl 2).coroot lam mu

variable (P : Weight → Prop) (c d : Weight → RatFunc ℚ)

/-- The coefficient of a letter. -/
def coef (e : ℤˣ) : Weight → RatFunc ℚ := if e = 1 then c else d

/-- A letter as a weighted shift of the functions on the weights. -/
def letterOp (s : ℤˣ × Fin (2 - 1)) : Module.End (RatFunc ℚ) (Weight → RatFunc ℚ) where
  toFun f μ := coef c d s.1 (μ - (s.1 : ℤ) • alpha) * f (μ - (s.1 : ℤ) • alpha)
  map_add' f g := by funext μ; simp [mul_add]
  map_smul' a f := by funext μ; simp [mul_left_comm]

/-- The free algebra on `E`, `F` acting by shifts. -/
def rep : FreeAlgebra (RatFunc ℚ) (ℤˣ × Fin (2 - 1)) →ₐ[RatFunc ℚ]
    Module.End (RatFunc ℚ) (Weight → RatFunc ℚ) :=
  FreeAlgebra.lift (RatFunc ℚ) (letterOp c d)

/-- The value of a letter. -/
theorem rep_ι_apply (s : ℤˣ × Fin (2 - 1)) (f : Weight → RatFunc ℚ) (μ : Weight) :
    rep c d (FreeAlgebra.ι (RatFunc ℚ) s) f μ =
      coef c d s.1 (μ - (s.1 : ℤ) • alpha) * f (μ - (s.1 : ℤ) • alpha) := by
  rw [rep, FreeAlgebra.lift_ι_apply]
  rfl

open Classical in
/-- A letter moves a vector of one weight. -/
theorem rep_ι_single (s : ℤˣ × Fin (2 - 1)) (ν : Weight) (x : RatFunc ℚ) :
    rep c d (FreeAlgebra.ι (RatFunc ℚ) s) (Pi.single ν x) =
      Pi.single (ν + (s.1 : ℤ) • alpha) (coef c d s.1 ν * x) := by
  funext μ
  rw [rep_ι_apply]
  by_cases h : μ - (s.1 : ℤ) • alpha = ν
  · obtain rfl : μ = ν + (s.1 : ℤ) • alpha := by rw [← h, sub_add_cancel]
    rw [h]; simp
  · rw [Pi.single_eq_of_ne h, mul_zero, Pi.single_eq_of_ne]
    intro e
    exact h (by rw [e, add_sub_cancel_right])

/-- The functions supported at a weight of the set. -/
def weightSpace (ν : Weight) : Submodule (RatFunc ℚ) (Weight → RatFunc ℚ) where
  carrier := {f | ∀ μ, ¬ (μ = ν ∧ P μ) → f μ = 0}
  add_mem' hf hg μ hμ := by simp [hf μ hμ, hg μ hμ]
  zero_mem' _ _ := rfl
  smul_mem' a f hf μ hμ := by simp [hf μ hμ]

/-- The coefficients keep the set and satisfy the commutator relation on it. -/
def IsModule : Prop :=
  (∀ (e : ℤˣ) (ν : Weight), P ν → coef c d e ν ≠ 0 → P (ν + (e : ℤ) • alpha)) ∧
    ∀ ν : Weight, P ν → c (ν - alpha) * d ν - d (ν + alpha) * c ν =
      qInt Udot.indeterminate (ν 0 - ν 1)

variable {P c d}

/-- A letter shifts the supports. -/
theorem rep_ι_mem (hM : IsModule P c d) (s : ℤˣ × Fin (2 - 1)) (μ : Weight)
    (f : Weight → RatFunc ℚ) (hf : f ∈ weightSpace P μ) :
    rep c d (FreeAlgebra.ι (RatFunc ℚ) s) f ∈
      weightSpace P (μ + (s.1 : ℤ) • (ReductiveDatum.gl 2).root s.2) := by
  obtain ⟨e, i⟩ := s
  obtain rfl := node_eq i
  intro x hx
  rw [rep_ι_apply]
  by_cases hy : x - (e : ℤ) • alpha = μ ∧ P (x - (e : ℤ) • alpha)
  · by_contra hne
    refine hx ⟨by rw [← hy.1, sub_add_cancel], ?_⟩
    simpa using hM.1 e _ hy.2 (left_ne_zero_of_mul hne)
  · rw [hf _ hy, mul_zero]

/-- The relations of `U̇_q(gl_2) 1_λ` act by zero. -/
theorem rep_eq_zero (hM : IsModule P c d) {lam : Weight} {f : Weight → RatFunc ℚ}
    (hf : f ∈ weightSpace P lam) {a : FreeAlgebra (RatFunc ℚ) (ℤˣ × Fin (2 - 1))}
    (ha : a ∈ UdotOver.relIdeal (glCartan 2) (ReductiveDatum.gl 2).root
      (ReductiveDatum.gl 2).coroot (RatFunc ℚ) Udot.indeterminate lam) : rep c d a f = 0 := by
  refine UdotOver.rep_apply_eq_zero_of_mem_relIdeal (C := glCartan 2) (rep c d) (weightSpace P)
    (ReductiveDatum.gl 2).coroot_root (rep_ι_mem hM) ?_ ?_ ?_ hf ha
  · intro i μ g hg
    obtain rfl := node_eq i
    rw [show (glCartan 2).d (0 : Fin (2 - 1)) = 1 from rfl, pow_one]
    funext x
    simp only [map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply, Pi.sub_apply,
      rep_ι_apply, Pi.smul_apply, smul_eq_mul, coef]
    rw [coroot_apply]
    norm_num
    by_cases hx : x = μ ∧ P x
    · obtain ⟨rfl, hP⟩ := hx
      linear_combination g x * hM.2 x hP
    · simp [hg x hx]
  · exact fun i j hij => absurd ((node_eq i).trans (node_eq j).symm) hij
  · exact fun e i j hij => absurd ((node_eq i).trans (node_eq j).symm) hij

open Classical in
/-- The vector of a weight of the set. -/
def vec (P : Weight → Prop) (lam : Weight) : Weight → RatFunc ℚ :=
  if P lam then Pi.single lam 1 else 0

/-- The vector is supported at its weight. -/
theorem vec_mem (P : Weight → Prop) (lam : Weight) : vec P lam ∈ weightSpace P lam := by
  intro x hx
  unfold vec
  split_ifs with h
  · exact Pi.single_eq_of_ne (fun e => hx ⟨e, e ▸ h⟩) _
  · rfl

/-- A matrix entry as a functional on a morphism space. -/
def value (hM : IsModule P c d) (lam mu : Weight) : H lam mu →ₗ[RatFunc ℚ] RatFunc ℚ :=
  (LinearMap.proj mu).comp
    ((UdotOver.evalFrom (rep c d) lam (vec P lam)
        (fun _ ha => rep_eq_zero hM (vec_mem P lam) ha)).comp
      (UdotOver.valₗ (glCartan 2) (ReductiveDatum.gl 2).root (ReductiveDatum.gl 2).coroot
        (RatFunc ℚ) Udot.indeterminate lam mu))

/-- The value at the class of a combination of words. -/
theorem value_mk (hM : IsModule P c d) (lam mu ν : Weight) (hν : lam + ν = mu)
    (a : UdotOver.wtSpan (ReductiveDatum.gl 2).root (RatFunc ℚ) ν) :
    value hM lam mu (UdotOver.mk (glCartan 2) (ReductiveDatum.gl 2).root
      (ReductiveDatum.gl 2).coroot (RatFunc ℚ) Udot.indeterminate lam mu ν hν a) =
        rep c d a.1 (vec P lam) mu :=
  rfl

/-- A combination of words of one weight moves the vector to the target. -/
theorem rep_vec_mem (hM : IsModule P c d) {lam mu ν : Weight} (hν : lam + ν = mu)
    {a : FreeAlgebra (RatFunc ℚ) (ℤˣ × Fin (2 - 1))}
    (ha : a ∈ UdotOver.wtSpan (ReductiveDatum.gl 2).root (RatFunc ℚ) ν) :
    rep c d a (vec P lam) ∈ weightSpace P mu := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    have h := UdotOver.rep_word_apply_mem (rep c d) (weightSpace P) (rep_ι_mem hM) w lam _
      (vec_mem P lam)
    rwa [hw, hν] at h
  | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r hx

/-- The values vanish outside the set. -/
theorem value_of_not (hM : IsModule P c d) {lam mu : Weight} (h : ¬ (P lam ∧ P mu)) :
    value hM lam mu = 0 := by
  ext x
  obtain ⟨a, rfl⟩ := UdotOver.mk_surjective _ (ReductiveDatum.gl 2).root
    (ReductiveDatum.gl 2).coroot (RatFunc ℚ) Udot.indeterminate lam mu (mu - lam) (by abel) x
  rw [value_mk]
  change _ = 0
  by_cases hl : P lam
  · exact rep_vec_mem hM (mu := mu) (by abel) a.2 mu fun hx => h ⟨hl, hx.2⟩
  · simp [vec, hl]

/-- The idempotent of a weight of the set has the value one. -/
theorem value_one (hM : IsModule P c d) {lam : Weight} (h : P lam) :
    value hM lam lam (UdotOver.one (glCartan 2) (ReductiveDatum.gl 2).root
      (ReductiveDatum.gl 2).coroot (RatFunc ℚ) Udot.indeterminate lam) = 1 := by
  rw [UdotOver.one_eq_mk, value_mk, map_one, Module.End.one_apply, vec, if_pos h,
    Pi.single_eq_same]

/-- The values are multiplicative. -/
theorem value_comp (hM : IsModule P c d) (lam mu nu : Weight) (x : H mu nu) (y : H lam mu) :
    value hM lam nu (UdotOver.comp (glCartan 2) (ReductiveDatum.gl 2).root
      (ReductiveDatum.gl 2).coroot (RatFunc ℚ) Udot.indeterminate lam mu nu x y) =
        value hM mu nu x * value hM lam mu y := by
  obtain ⟨a, rfl⟩ := UdotOver.mk_surjective _ (ReductiveDatum.gl 2).root
    (ReductiveDatum.gl 2).coroot (RatFunc ℚ) Udot.indeterminate mu nu (nu - mu) (by abel) x
  obtain ⟨b, rfl⟩ := UdotOver.mk_surjective _ (ReductiveDatum.gl 2).root
    (ReductiveDatum.gl 2).coroot (RatFunc ℚ) Udot.indeterminate lam mu (mu - lam) (by abel) y
  rw [UdotOver.comp_mk, value_mk, value_mk, value_mk, map_mul, Module.End.mul_apply]
  have h := rep_vec_mem hM (lam := lam) (mu := mu) (by abel) b.2
  have e : rep c d b.1 (vec P lam) = rep c d b.1 (vec P lam) mu • vec P mu := by
    funext z
    by_cases hz : z = mu ∧ P z
    · obtain ⟨rfl, hP⟩ := hz
      simp [vec, hP]
    · rw [Pi.smul_apply, h z hz, vec_mem P mu z hz, smul_zero]
  rw [e, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  congr 1
  rw [← smul_eq_mul, ← Pi.smul_apply, ← e]

/-- The value at a generator. -/
theorem value_divWord_one (hM : IsModule P c d) (e : ℤˣ) (i : Fin (2 - 1)) {lam mu : Weight}
    (h : lam + Udot.wtDiv (ReductiveDatum.gl 2).root [(e, i, 1)] = mu) (hl : P lam) :
    value hM lam mu (UdotOver.divWord (glCartan 2) (ReductiveDatum.gl 2).root
      (ReductiveDatum.gl 2).coroot (RatFunc ℚ) Udot.indeterminate [(e, i, 1)] lam mu h) =
        coef c d e lam := by
  obtain rfl := node_eq i
  obtain rfl : lam + (e : ℤ) • alpha = mu := by simpa [Udot.wtDiv] using h
  rw [UdotOver.divWord_eq_mk, value_mk]
  simp only [UdotOver.divWordFree_singleton]
  rw [dividedPower_one, vec,
    if_pos hl, rep_ι_single, Pi.single_eq_same, mul_one]

/-- The value at the empty divided power. -/
theorem value_divWord_zero (hM : IsModule P c d) (e : ℤˣ) (i : Fin (2 - 1)) {lam : Weight}
    (h : lam + Udot.wtDiv (ReductiveDatum.gl 2).root [(e, i, 0)] = lam) (hl : P lam) :
    value hM lam lam (UdotOver.divWord (glCartan 2) (ReductiveDatum.gl 2).root
      (ReductiveDatum.gl 2).coroot (RatFunc ℚ) Udot.indeterminate [(e, i, 0)] lam lam h) = 1 := by
  rw [UdotOver.divWord_eq_mk, value_mk]
  simp only [UdotOver.divWordFree_singleton]
  rw [vec, if_pos hl]
  simp [dividedPowerB]

/-- A divided power is not zero when the coefficient of its letter is one everywhere. -/
theorem value_divWord_ne_zero (hM : IsModule (fun _ => True) c d) (e : ℤˣ) (he : coef c d e = 1)
    (i : Fin (2 - 1)) (r : ℕ) {lam mu : Weight}
    (h : lam + Udot.wtDiv (ReductiveDatum.gl 2).root [(e, i, r)] = mu) :
    value hM lam mu (UdotOver.divWord (glCartan 2) (ReductiveDatum.gl 2).root
      (ReductiveDatum.gl 2).coroot (RatFunc ℚ) Udot.indeterminate [(e, i, r)] lam mu h) ≠ 0 := by
  obtain rfl := node_eq i
  have hp : ∀ s : ℕ, (rep c d (FreeAlgebra.ι (RatFunc ℚ) (e, 0)) ^ s) (Pi.single lam 1) =
      Pi.single (lam + ((s : ℤ) * (e : ℤ)) • alpha) 1 := fun s => by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ', Module.End.mul_apply, ih, rep_ι_single, he, Pi.one_apply, one_mul]
      congr 1
      rw [add_assoc, ← add_smul]
      congr 2
      push_cast
      ring
  obtain rfl : lam + ((r : ℤ) * (e : ℤ)) • alpha = mu := by simpa [Udot.wtDiv] using h
  rw [UdotOver.divWord_eq_mk, value_mk]
  simp only [UdotOver.divWordFree_singleton]
  rw [dividedPower_eq_inv_smul, vec, if_pos trivial, map_smul, LinearMap.smul_apply, map_pow, hp,
    Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  exact inv_ne_zero (qFactorial_ne_zero _ (pow_zpow_eq_one _
    (fun n hn => ratFuncX_zpow_eq_one n hn) (by decide)) _)

variable (C : RatFunc ℚ)

/-- `C - [ν_0] [1 - ν_1]`. -/
def level (ν : Weight) : RatFunc ℚ :=
  C - qInt Udot.indeterminate (ν 0) * qInt Udot.indeterminate (1 - ν 1)

/-- The difference of two neighbouring levels is the quantum integer of the weight. -/
theorem level_sub (ν : Weight) :
    level C (ν - alpha) - level C ν = qInt Udot.indeterminate (ν 0 - ν 1) := by
  have h := qInt_mul_qInt_sub_cyclic Udot.indeterminate (ν 0) (1 : ℤ) (ν 1)
  have e0 : (ν - alpha) 0 = ν 0 - 1 := by simp [alpha, ReductiveDatum.gl]
  have e1 : (ν - alpha) 1 = ν 1 + 1 := by simp [alpha, ReductiveDatum.gl]
  rw [level, level, e0, e1, show 1 - (ν 1 + 1) = -ν 1 by ring, qInt_neg]
  rw [qInt_one, one_mul, show ν 1 - ν 0 = -(ν 0 - ν 1) by ring, qInt_neg] at h
  linear_combination h

/-- Lowering with coefficient one. -/
theorem isModule_lower : IsModule (fun _ => True) (level C) (fun _ => 1) :=
  ⟨fun _ _ _ _ => trivial, fun ν _ => by rw [← level_sub C ν]; ring⟩

/-- Raising with coefficient one. -/
theorem isModule_raise : IsModule (fun _ => True) (fun _ => 1) (fun ν => level C (ν - alpha)) :=
  ⟨fun _ _ _ _ => trivial, fun ν _ => by
    simp only [← level_sub C ν, add_sub_cancel_right]; ring⟩

/-- Every divided power of a generator of `U̇_q(gl_2)` is non-zero. -/
theorem divWord_ne_zero (e : ℤˣ) (i : Fin (2 - 1)) (r : ℕ) {lam mu : Weight}
    (h : lam + Udot.wtDiv (ReductiveDatum.gl 2).root [(e, i, r)] = mu) :
    (UdotOver.divWord (glCartan 2) (ReductiveDatum.gl 2).root (ReductiveDatum.gl 2).coroot
      (RatFunc ℚ) Udot.indeterminate [(e, i, r)] lam mu h : H lam mu) ≠ 0 := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · exact fun h0 => value_divWord_ne_zero (isModule_raise 0) 1 (if_pos rfl) i r h
      ((congrArg _ h0).trans (map_zero _))
  · exact fun h0 => value_divWord_ne_zero (isModule_lower 0) (-1) (if_neg (by decide)) i r h
      ((congrArg _ h0).trans (map_zero _))

end

end StatementNotions.GlTwo
