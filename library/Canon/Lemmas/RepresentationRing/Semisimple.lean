/-
Every finite-dimensional representation of `U_h(sl₂)` is a direct sum of the modules `V_n`.
-/
import Canon.Lemmas.RepresentationRing.Weights

/-!
# Complete reducibility for `U_h(sl₂)`

Let `e`, `f`, `h` be operators on a free module `V` of finite rank over `ℚ⟦X⟧` that satisfy the
relations of the generators of `U_h(sl₂)`.  We show that `V` is a finite direct sum of modules
`V_n`, with the matrices `QuantumSl2.UhRibbon.repGen n` for the generators.

Let `n` be the greatest absolute value of a weight of `V`.  A basis vector `w` of the weight space
of `n` and its coordinate function `φ` are killed by `e` and by the transpose of `f`.  The vectors
`f ^ i w / [i]!` and the covectors `φ e ^ i / ([n] [n - 1] ⋯ [n - i + 1])`, `i ≤ n`, are dual to
each other, and they are an injection of `V_n` into `V` and a retraction.  The kernel of the
retraction has a smaller rank.

## Main results

* `ComparisonTheorems.RepresentationRing.decomposes`: complete reducibility.
-/

open PowerSeries QuantumSl2 QuantumSl2.CartanSeries QuantumSl2.StructureMaps QuantumSl2.UhRibbon
  SharedLemmasB.HadicSlTwo

noncomputable section

namespace ComparisonTheorems.RepresentationRing

/-- The quantum integer of a nonzero number has a nonzero constant term. -/
theorem constantCoeff_quantumScalar_ne_zero {c : ℚ} (hc : c ≠ 0) :
    constantCoeff (quantumScalar c) ≠ 0 := by
  rwa [constantCoeff_quantumScalar]

variable {V : Type*} [AddCommGroup V] [Module ℚ⟦X⟧ V]

/-- The vectors `f ^ i w / [i]!`. -/
def lowered (f : Module.End ℚ⟦X⟧ V) (w : V) : ℕ → V
  | 0 => w
  | i + 1 => (quantumScalar ((i : ℚ) + 1))⁻¹ • f (lowered f w i)

/-- The action of `f` on the vectors `f ^ i w / [i]!`. -/
theorem f_lowered (f : Module.End ℚ⟦X⟧ V) (w : V) (i : ℕ) :
    f (lowered f w i) = quantumScalar ((i : ℚ) + 1) • lowered f w (i + 1) := by
  rw [lowered, smul_smul, PowerSeries.mul_inv_cancel _
    (constantCoeff_quantumScalar_ne_zero (by positivity)), one_smul]

/-- The covectors `φ e ^ i / ([n] [n - 1] ⋯ [n - i + 1])`. -/
def raised (e : Module.End ℚ⟦X⟧ V) (n : ℕ) (φ : V →ₗ[ℚ⟦X⟧] ℚ⟦X⟧) : ℕ → V →ₗ[ℚ⟦X⟧] ℚ⟦X⟧
  | 0 => φ
  | i + 1 => (quantumScalar ((n : ℚ) - i))⁻¹ • (raised e n φ i ∘ₗ e)

/-- The next covector on a vector. -/
theorem raised_succ_apply (e : Module.End ℚ⟦X⟧ V) (n : ℕ) (φ : V →ₗ[ℚ⟦X⟧] ℚ⟦X⟧) (i : ℕ) (x : V) :
    raised e n φ (i + 1) x = (quantumScalar ((n : ℚ) - i))⁻¹ * raised e n φ i (e x) :=
  rfl

/-- The transpose of `e` on the covectors. -/
theorem raised_e (e : Module.End ℚ⟦X⟧ V) {n : ℕ} (φ : V →ₗ[ℚ⟦X⟧] ℚ⟦X⟧) {i : ℕ} (hi : i < n)
    (x : V) :
    raised e n φ i (e x) = quantumScalar ((n : ℚ) - i) * raised e n φ (i + 1) x := by
  rw [raised_succ_apply, ← mul_assoc, PowerSeries.mul_inv_cancel _
    (constantCoeff_quantumScalar_ne_zero (sub_ne_zero.2 (by exact_mod_cast hi.ne'))), one_mul]

variable [Module.Free ℚ⟦X⟧ V] [Module.Finite ℚ⟦X⟧ V] {e f h : Module.End ℚ⟦X⟧ V}

/-- The operators `f`, `e`, `-h` satisfy the relations as well. -/
theorem isTriple_swap (t : IsTriple e f h) : IsTriple f e (-h) where
  h_mul_e := by
    rw [neg_mul, t.h_mul_f, mul_neg, neg_add, map_neg, neg_smul, neg_neg]
  h_mul_f := by
    rw [neg_mul, t.h_mul_e, mul_neg, neg_add, map_neg, neg_smul]
  e_mul_f := by
    rw [t.e_mul_f, sinhQuot_neg, smul_neg, add_neg_cancel_right]

/-! ### Highest weight vectors -/

/-- The weight of `f ^ i w / [i]!`. -/
theorem lowered_mem (t : IsTriple e f h) {l : ℤ} {w : V} (hw : w ∈ weightSpace h l) (i : ℕ) :
    lowered f w i ∈ weightSpace h (l - 2 * i) := by
  induction i with
  | zero => simpa [lowered] using hw
  | succ i ih =>
    have h1 := Submodule.smul_mem _ (quantumScalar ((i : ℚ) + 1))⁻¹ (f_mem t ih)
    rwa [show l - 2 * (i : ℤ) - 2 = l - 2 * ((i + 1 : ℕ) : ℤ) by push_cast; ring] at h1

/-- The action of `e` on the vectors `f ^ i w / [i]!` for a highest weight vector `w`. -/
theorem e_lowered (t : IsTriple e f h) {l : ℤ} {w : V} (hw : w ∈ weightSpace h l) (he : e w = 0)
    (i : ℕ) : e (lowered f w (i + 1)) = quantumScalar ((l : ℚ) - i) • lowered f w i := by
  have key : ∀ i : ℕ, f (e (lowered f w i)) =
      (quantumScalar i * quantumScalar ((l : ℚ) - i + 1)) • lowered f w i →
      e (lowered f w (i + 1)) = quantumScalar ((l : ℚ) - i) • lowered f w i := fun i hi => by
    have h1 := e_f_apply t (lowered_mem t hw i)
    push_cast at h1
    rw [lowered, map_smul, h1, hi, ← add_smul, ← quantumScalar_relation l i, smul_smul,
      mul_comm (quantumScalar ((l : ℚ) - i)), ← mul_assoc,
      PowerSeries.inv_mul_cancel _ (constantCoeff_quantumScalar_ne_zero (by positivity)), one_mul]
  induction i with
  | zero =>
    exact key 0 (by rw [lowered, he, map_zero, Nat.cast_zero, quantumScalar_zero, zero_mul,
      zero_smul])
  | succ i ih =>
    refine key (i + 1) ?_
    rw [ih, map_smul, f_lowered, smul_smul, mul_comm]
    congr 3
    · push_cast
      ring
    · push_cast
      ring

/-! ### Highest weight covectors -/

/-- The commutator of `e` and `f` under a covector of weight `l`. -/
theorem apply_e_f (t : IsTriple e f h) {φ : V →ₗ[ℚ⟦X⟧] ℚ⟦X⟧} {l : ℤ}
    (hφ : ∀ x, φ (h x) = (l : ℚ⟦X⟧) * φ x) (x : V) :
    φ (e (f x)) = φ (f (e x)) + quantumScalar l * φ x := by
  refine Submodule.iSup_induction (weightSpace h) (motive := fun x => φ (e (f x)) =
    φ (f (e x)) + quantumScalar l * φ x) (iSup_weightSpace t ▸ Submodule.mem_top)
    (fun m x hx => ?_) (by simp) fun x y hx hy => by
      simp only [map_add, hx, hy]
      ring
  rw [e_f_apply t hx, map_add, map_smul, smul_eq_mul]
  congr 1
  have h1 := hφ x
  rw [mem_weightSpace.1 hx, map_smul, smul_eq_mul, ← sub_eq_zero, ← sub_mul, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · have h2 := congrArg constantCoeff h1
    rw [map_sub, map_intCast, map_intCast, map_zero, sub_eq_zero] at h2
    rw [h2]
  · rw [h1, mul_zero, mul_zero]

section Covector

variable {n : ℕ} {φ : V →ₗ[ℚ⟦X⟧] ℚ⟦X⟧}

/-- The weights of the covectors. -/
theorem raised_h (t : IsTriple e f h) (hφ : ∀ x, φ (h x) = (n : ℚ⟦X⟧) * φ x) (i : ℕ) (x : V) :
    raised e n φ i (h x) = (((n - 2 * i : ℤ)) : ℚ⟦X⟧) * raised e n φ i x := by
  induction i generalizing x with
  | zero => simpa [raised] using hφ x
  | succ i ih =>
    have e1 := LinearMap.congr_fun t.h_mul_e x
    rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, LinearMap.smul_apply,
      ← sub_eq_iff_eq_add, map_ofNat] at e1
    rw [raised_succ_apply, ← e1, map_sub, map_smul, ih, smul_eq_mul, ← sub_mul,
      raised_succ_apply, mul_left_comm]
    congr 2
    push_cast
    ring

/-- The transpose of `f` on the covectors. -/
theorem raised_f (t : IsTriple e f h) (hφ : ∀ x, φ (h x) = (n : ℚ⟦X⟧) * φ x)
    (hf : ∀ x, φ (f x) = 0) {i : ℕ} (hi : i < n) (x : V) :
    raised e n φ (i + 1) (f x) = quantumScalar ((i : ℚ) + 1) * raised e n φ i x := by
  have key : ∀ i : ℕ, i < n → ∀ x, raised e n φ i (f (e x)) =
      (quantumScalar i * quantumScalar ((n : ℚ) - i + 1)) * raised e n φ i x →
      raised e n φ (i + 1) (f x) = quantumScalar ((i : ℚ) + 1) * raised e n φ i x :=
    fun i hi x hx => by
      have h1 := apply_e_f t (raised_h t hφ i) x
      push_cast at h1
      rw [raised_succ_apply, h1, hx, ← add_mul, ← quantumScalar_relation n i, ← mul_assoc,
        ← mul_assoc, PowerSeries.inv_mul_cancel _
        (constantCoeff_quantumScalar_ne_zero (sub_ne_zero.2 (by exact_mod_cast hi.ne'))), one_mul]
  induction i generalizing x with
  | zero =>
    refine key 0 hi x ?_
    rw [raised, hf, Nat.cast_zero, quantumScalar_zero, zero_mul, zero_mul]
  | succ i ih =>
    refine key (i + 1) hi x ?_
    rw [ih (Nat.lt_of_succ_lt hi), raised_e e φ (Nat.lt_of_succ_lt hi), ← mul_assoc]
    congr 3
    · push_cast
      ring
    · push_cast
      ring

/-- The covectors are dual to the vectors `f ^ i w / [i]!`. -/
theorem raised_lowered (t : IsTriple e f h) (hf : ∀ x, φ (f x) = 0) {w : V}
    (hw : w ∈ weightSpace h n) (he : e w = 0) (h1 : φ w = 1) {i : ℕ} (hi : i ≤ n) (j : ℕ) :
    raised e n φ i (lowered f w j) = if i = j then 1 else 0 := by
  induction i generalizing j with
  | zero =>
    rcases j with _ | j
    · rw [raised, lowered, h1, if_pos rfl]
    · rw [raised, lowered, map_smul, hf, smul_zero, if_neg (Nat.succ_ne_zero j).symm]
  | succ i ih =>
    rcases j with _ | j
    · rw [raised_succ_apply, lowered, he, map_zero, mul_zero, if_neg (Nat.succ_ne_zero i)]
    · rw [raised_succ_apply, e_lowered t hw he, map_smul, ih (Nat.le_of_succ_le hi) j]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl, smul_eq_mul, mul_one, Int.cast_natCast,
          PowerSeries.inv_mul_cancel _ (constantCoeff_quantumScalar_ne_zero
            (sub_ne_zero.2 (by exact_mod_cast (Nat.lt_of_succ_le hi).ne')))]
      · rw [if_neg hij, if_neg fun h' => hij (Nat.succ_injective h'), smul_zero, mul_zero]

end Covector

/-! ### The modules `V_n` -/

section Matrices

variable {n : ℕ} (a : Fin (n + 1) → ℚ⟦X⟧)

/-- The action of `H` on the coordinates of `V_n`. -/
theorem repGen_H_mulVec (i : Fin (n + 1)) :
    (repGen n (0, .H)).mulVec a i = (((n - 2 * (i : ℕ) : ℤ)) : ℚ⟦X⟧) * a i := by
  rw [repGen, Matrix.mulVec_diagonal, ← map_intCast (C : ℚ →+* ℚ⟦X⟧)]
  push_cast
  rfl

/-- The action of `E` on the coordinates of `V_n`. -/
theorem repGen_E_mulVec_castSucc (i : Fin n) :
    (repGen n (0, .E)).mulVec a i.castSucc = quantumScalar ((n : ℚ) - (i : ℕ)) * a i.succ := by
  rw [repGen, Matrix.mulVec, dotProduct, Finset.sum_eq_single i.succ]
  · rw [Matrix.of_apply, if_pos (by simp), Fin.val_castSucc]
  · intro j _ hj
    rw [Matrix.of_apply, if_neg fun h' => hj (Fin.ext (by simpa using h')), zero_mul]
  · simp

/-- The last coordinate of `E x` in `V_n`. -/
theorem repGen_E_mulVec_last : (repGen n (0, .E)).mulVec a (Fin.last n) = 0 := by
  rw [repGen, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Matrix.of_apply, if_neg (by have := j.2; rw [Fin.val_last]; omega), zero_mul]

/-- The action of `F` on the coordinates of `V_n`. -/
theorem repGen_F_mulVec_succ (i : Fin n) :
    (repGen n (0, .F)).mulVec a i.succ = quantumScalar ((i : ℕ) + 1) * a i.castSucc := by
  rw [repGen, Matrix.mulVec, dotProduct, Finset.sum_eq_single i.castSucc]
  · rw [Matrix.of_apply, if_pos (by simp), Fin.val_succ]
    push_cast
    rfl
  · intro j _ hj
    rw [Matrix.of_apply, if_neg fun h' => hj (Fin.ext (by simpa using h'.symm)), zero_mul]
  · simp

/-- The first coordinate of `F x` in `V_n`. -/
theorem repGen_F_mulVec_zero : (repGen n (0, .F)).mulVec a 0 = 0 := by
  rw [repGen, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Matrix.of_apply, if_neg (by rw [Fin.val_zero]; omega), zero_mul]

end Matrices

/-! ### Splitting off a copy of `V_n` -/

/-- The operators `a` on `V` are those of a finite direct sum of modules `V_n`. -/
def Decomposes {V : Type*} [AddCommGroup V] [Module ℚ⟦X⟧ V]
    (a : Generator → Module.End ℚ⟦X⟧ V) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℕ) (Φ : V ≃ₗ[ℚ⟦X⟧] ((i : ι) → Fin (n i + 1) → ℚ⟦X⟧)),
    ∀ g x i, Φ (a g x) i = (repGen (n i) (0, g)).mulVec (Φ x i)

/-- A module with a direct summand `V_n` decomposes when the complement does. -/
theorem decomposes_of_split {V : Type*} [AddCommGroup V] [Module ℚ⟦X⟧ V]
    {a : Generator → Module.End ℚ⟦X⟧ V} {n : ℕ}
    {s : (Fin (n + 1) → ℚ⟦X⟧) →ₗ[ℚ⟦X⟧] V} {r : V →ₗ[ℚ⟦X⟧] Fin (n + 1) → ℚ⟦X⟧}
    (hrs : ∀ y, r (s y) = y) (hs : ∀ g y, s ((repGen n (0, g)).mulVec y) = a g (s y))
    (hr : ∀ g x, r (a g x) = (repGen n (0, g)).mulVec (r x))
    (hK : ∀ g, ∀ x ∈ LinearMap.ker r, a g x ∈ LinearMap.ker r)
    (d : Decomposes fun g => (a g).restrict (hK g)) : Decomposes a := by
  obtain ⟨ι, _, m, Φ, hΦ⟩ := d
  have hmem : ∀ x, x - s (r x) ∈ LinearMap.ker r := fun x => by
    rw [LinearMap.mem_ker, map_sub, hrs, sub_self]
  let p : V →ₗ[ℚ⟦X⟧] LinearMap.ker r := LinearMap.codRestrict _ (LinearMap.id - s ∘ₗ r) hmem
  have hp : ∀ x, (p x : V) = x - s (r x) := fun _ => rfl
  have hpa : ∀ g x, p (a g x) = (a g).restrict (hK g) (p x) := fun g x => Subtype.ext (by
    rw [hp, LinearMap.coe_restrict_apply, hp, map_sub, hr, hs])
  have hsurj : ∀ (y : Fin (n + 1) → ℚ⟦X⟧) (z : (i : ι) → Fin (m i + 1) → ℚ⟦X⟧),
      ∃ x, r x = y ∧ Φ (p x) = z := fun y z => by
    have h1 : r (s y + Φ.symm z) = y := by
      rw [map_add, hrs, LinearMap.mem_ker.1 (Φ.symm z).2, add_zero]
    refine ⟨s y + Φ.symm z, h1, Φ.symm.injective (Subtype.ext ?_)⟩
    rw [Φ.symm_apply_apply, hp, h1, add_sub_cancel_left]
  let k : Option ι → ℕ := fun i => i.elim n m
  let Ψ : V →ₗ[ℚ⟦X⟧] ((i : Option ι) → Fin (k i + 1) → ℚ⟦X⟧) := LinearMap.pi fun i => match i with
    | none => r
    | some i => LinearMap.proj i ∘ₗ Φ.toLinearMap ∘ₗ p
  have hΨ : Function.Bijective Ψ := by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · have h1 : r x = r y := congrFun hxy none
      have h2 : p x = p y := Φ.injective (funext fun i => congrFun hxy (some i))
      have h3 := congrArg Subtype.val h2
      rwa [hp, hp, h1, sub_left_inj] at h3
    · obtain ⟨x, h1, h2⟩ := hsurj (y none) fun i => y (some i)
      refine ⟨x, funext fun i => ?_⟩
      rcases i with _ | i
      · exact h1
      · exact congrFun h2 i
  refine ⟨Option ι, inferInstance, k, LinearEquiv.ofBijective Ψ hΨ, fun g x i => ?_⟩
  rcases i with _ | i
  · exact hr g x
  · change Φ (p (a g x)) i = (repGen (m i) (0, g)).mulVec (Φ (p x) i)
    rw [hpa, hΦ]

/-- A highest weight vector and a highest weight covector with the value one on it split off a copy
of `V_n`. -/
theorem exists_split {a : Generator → Module.End ℚ⟦X⟧ V} (t : IsTriple (a .E) (a .F) (a .H))
    {n : ℕ} {w : V} (hw : w ∈ weightSpace (a .H) n) (he : a .E w = 0)
    (hwn : a .F (lowered (a .F) w n) = 0) {φ : V →ₗ[ℚ⟦X⟧] ℚ⟦X⟧}
    (hφ : ∀ x, φ (a .H x) = (n : ℚ⟦X⟧) * φ x) (hf : ∀ x, φ (a .F x) = 0)
    (hφn : ∀ x, raised (a .E) n φ n (a .E x) = 0) (h1 : φ w = 1) :
    ∃ (s : (Fin (n + 1) → ℚ⟦X⟧) →ₗ[ℚ⟦X⟧] V) (r : V →ₗ[ℚ⟦X⟧] Fin (n + 1) → ℚ⟦X⟧),
      (∀ y, r (s y) = y) ∧ (∀ g y, s ((repGen n (0, g)).mulVec y) = a g (s y)) ∧
        ∀ g x, r (a g x) = (repGen n (0, g)).mulVec (r x) := by
  let s : (Fin (n + 1) → ℚ⟦X⟧) →ₗ[ℚ⟦X⟧] V :=
    Fintype.linearCombination ℚ⟦X⟧ fun i : Fin (n + 1) => lowered (a .F) w i
  have hs : ∀ y, s y = ∑ i, y i • lowered (a .F) w i := fun y =>
    Fintype.linearCombination_apply ..
  refine ⟨s, LinearMap.pi fun i => raised (a .E) n φ i, fun y => funext fun i => ?_,
    fun g y => ?_, fun g x => funext fun i => ?_⟩
  · rw [LinearMap.pi_apply, hs, map_sum, Finset.sum_eq_single i]
    · rw [map_smul, raised_lowered t hf hw he h1 (Nat.lt_succ_iff.1 i.2), if_pos rfl, smul_eq_mul,
        mul_one]
    · intro j _ hj
      rw [map_smul, raised_lowered t hf hw he h1 (Nat.lt_succ_iff.1 i.2),
        if_neg fun h' => hj (Fin.ext h'.symm), smul_zero]
    · simp
  · rw [hs, hs, map_sum]
    cases g with
    | H =>
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [repGen_H_mulVec, map_smul, mem_weightSpace.1 (lowered_mem t hw i), smul_smul, mul_comm]
    | E =>
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, repGen_E_mulVec_last, zero_smul, add_zero,
        map_smul, Fin.val_zero, lowered, he, smul_zero, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [repGen_E_mulVec_castSucc, map_smul, Fin.val_succ, e_lowered t hw he, smul_smul,
        mul_comm (y _), Fin.val_castSucc, Int.cast_natCast]
    | F =>
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, repGen_F_mulVec_zero, zero_smul, zero_add,
        map_smul _ (y (Fin.last n)), Fin.val_last, hwn, smul_zero, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [repGen_F_mulVec_succ, map_smul, Fin.val_succ, Fin.val_castSucc, f_lowered, smul_smul,
        mul_comm (y _)]
  · rw [LinearMap.pi_apply]
    cases g with
    | H => rw [repGen_H_mulVec, raised_h t hφ, LinearMap.pi_apply]
    | E =>
      induction i using Fin.lastCases with
      | last => rw [repGen_E_mulVec_last, Fin.val_last, hφn]
      | cast i =>
        rw [repGen_E_mulVec_castSucc, Fin.val_castSucc, raised_e _ _ i.2, LinearMap.pi_apply,
          Fin.val_succ]
    | F =>
      induction i using Fin.cases with
      | zero => rw [repGen_F_mulVec_zero, Fin.val_zero, raised, hf]
      | succ i =>
        rw [repGen_F_mulVec_succ, Fin.val_succ, raised_f t hφ hf i.2, LinearMap.pi_apply,
          Fin.val_castSucc]

/-! ### The extreme weight -/

/-- A covector of weight `m` vanishes when there are no vectors of weight `m`. -/
theorem covector_eq_zero (t : IsTriple e f h) {m : ℤ} (hm : weightSpace h m = ⊥)
    {χ : V →ₗ[ℚ⟦X⟧] ℚ⟦X⟧} (hχ : ∀ x, χ (h x) = (m : ℚ⟦X⟧) * χ x) (x : V) : χ x = 0 := by
  refine Submodule.iSup_induction (weightSpace h) (motive := fun x => χ x = 0)
    (iSup_weightSpace t ▸ Submodule.mem_top) (fun l x hx => ?_) (map_zero χ) fun x y hx hy => by
      rw [map_add, hx, hy, add_zero]
  rcases eq_or_ne l m with rfl | hlm
  · rw [hm, Submodule.mem_bot] at hx
    rw [hx, map_zero]
  · have h1 := hχ x
    rw [mem_weightSpace.1 hx, map_smul, smul_eq_mul, ← sub_eq_zero, ← sub_mul, mul_eq_zero] at h1
    refine h1.resolve_left fun h2 => hlm ?_
    have h3 := congrArg constantCoeff h2
    rw [map_sub, map_intCast, map_intCast, map_zero, sub_eq_zero] at h3
    exact_mod_cast h3

/-- A nonzero vector of weight `-n` that `f` kills gives a nonzero vector of weight `n`. -/
theorem weightSpace_ne_bot_of_neg (t : IsTriple e f h) {n : ℕ} {x : V}
    (hx : x ∈ weightSpace h (-n)) (hf : f x = 0) (h0 : x ≠ 0) : weightSpace h n ≠ ⊥ := by
  have ht := isTriple_swap t
  have hx' : x ∈ weightSpace (-h) n := by
    rw [mem_weightSpace] at hx ⊢
    rw [LinearMap.neg_apply, hx, Int.cast_neg, neg_smul, neg_neg]
  have key : ∀ i ≤ n, lowered e x i ≠ 0 := fun i hi => by
    induction i with
    | zero => exact h0
    | succ i ih =>
      intro h1
      have h2 := e_lowered ht hx' hf i
      rw [h1, map_zero, eq_comm, Int.cast_natCast] at h2
      refine ih (Nat.le_of_succ_le hi) ((isUnit_quantumScalar (sub_ne_zero.2 ?_)).smul_eq_zero.1 h2)
      exact_mod_cast (Nat.lt_of_succ_le hi).ne'
  refine fun h1 => key n le_rfl ?_
  have h2 := lowered_mem ht hx' n
  rw [mem_weightSpace, LinearMap.neg_apply, neg_eq_iff_eq_neg, ← neg_smul] at h2
  rw [← Submodule.mem_bot ℚ⟦X⟧, ← h1, mem_weightSpace, h2]
  congr 1
  push_cast
  ring

/-- A covector of weight `l` with the value one on a vector of weight `l`. -/
theorem exists_covector (t : IsTriple e f h) {l : ℤ} (hl : weightSpace h l ≠ ⊥) :
    ∃ w ∈ weightSpace h l, ∃ φ : V →ₗ[ℚ⟦X⟧] ℚ⟦X⟧, φ w = 1 ∧
      ∀ x, φ (h x) = (l : ℚ⟦X⟧) * φ x := by
  have hc : IsCompl (weightSpace h l) (⨆ (m) (_ : m ≠ l), weightSpace h m) := by
    refine ⟨iSupIndep_weightSpace h l, codisjoint_iff.2 (top_le_iff.1 ?_)⟩
    rw [← iSup_weightSpace t]
    refine iSup_le fun m => ?_
    rcases eq_or_ne m l with rfl | hm
    · exact le_sup_left
    · exact le_sup_of_le_right (le_iSup₂_of_le m hm le_rfl)
  have hn : Nontrivial (weightSpace h l) := Submodule.nontrivial_iff_ne_bot.2 hl
  let b := Module.Free.chooseBasis ℚ⟦X⟧ (weightSpace h l)
  obtain ⟨i⟩ := b.index_nonempty
  refine ⟨b i, (b i).2, b.coord i ∘ₗ Submodule.projectionOnto _ _ hc, ?_, fun x => ?_⟩
  · rw [LinearMap.comp_apply, Submodule.projectionOnto_apply_left, b.coord_apply, b.repr_self,
      Finsupp.single_eq_same]
  · refine Submodule.iSup_induction (weightSpace h) (motive := fun x =>
      (b.coord i ∘ₗ Submodule.projectionOnto _ _ hc) (h x) =
        (l : ℚ⟦X⟧) * (b.coord i ∘ₗ Submodule.projectionOnto _ _ hc) x)
      (iSup_weightSpace t ▸ Submodule.mem_top) (fun m x hx => ?_) (by simp) fun x y hx hy => by
        rw [map_add, map_add, map_add, hx, hy, mul_add]
    rw [mem_weightSpace.1 hx, map_smul, smul_eq_mul]
    rcases eq_or_ne m l with rfl | hm
    · rfl
    · have h1 : Submodule.projectionOnto _ _ hc x = 0 :=
        (Submodule.projectionOnto_apply_eq_zero_iff hc).2
          (Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem hm hx))
      rw [LinearMap.comp_apply, h1, map_zero, mul_zero, mul_zero]

/-- The greatest absolute value of a weight. -/
theorem exists_extreme [Nontrivial V] (t : IsTriple e f h) : ∃ n : ℕ, weightSpace h n ≠ ⊥ ∧
    weightSpace h (n + 2) = ⊥ ∧ weightSpace h (-n - 2) = ⊥ := by
  have hne : {l | weightSpace h l ≠ ⊥}.Nonempty := by
    by_contra h1
    rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at h1
    have h2 := iSup_weightSpace t
    simp only [Set.mem_ofPred_eq, not_not] at h1
    simp only [h1, iSup_bot] at h2
    exact bot_ne_top h2
  obtain ⟨l, hl, hmax⟩ := Set.exists_max_image _ Int.natAbs (finite_setOf_weightSpace_ne_bot h) hne
  have hbot : ∀ m : ℤ, l.natAbs < m.natAbs → weightSpace h m = ⊥ := fun m hm =>
    not_not.1 fun h1 => (hmax m h1).not_gt hm
  have h1 : weightSpace h (l.natAbs + 2) = ⊥ := hbot _ (by omega)
  have h2 : weightSpace h (-l.natAbs - 2) = ⊥ := hbot _ (by omega)
  refine ⟨l.natAbs, ?_, h1, h2⟩
  rcases Int.natAbs_eq l with h3 | h3
  · rwa [← h3]
  · rw [Set.mem_ofPred_eq, h3, Submodule.ne_bot_iff] at hl
    obtain ⟨x, hx, hx0⟩ := hl
    refine weightSpace_ne_bot_of_neg t hx ?_ hx0
    rw [← Submodule.mem_bot ℚ⟦X⟧, ← h2]
    exact f_mem t hx

/-! ### Complete reducibility -/

/-- The relations hold on a subrepresentation. -/
theorem isTriple_of_injective (t : IsTriple e f h) {W : Type*} [AddCommGroup W] [Module ℚ⟦X⟧ W]
    [Module.Free ℚ⟦X⟧ W] [Module.Finite ℚ⟦X⟧ W] {j : W →ₗ[ℚ⟦X⟧] V} (hj : Function.Injective j)
    {e' f' h' : Module.End ℚ⟦X⟧ W} (he : ∀ x, j (e' x) = e (j x)) (hf : ∀ x, j (f' x) = f (j x))
    (hh : ∀ x, j (h' x) = h (j x)) : IsTriple e' f' h' where
  h_mul_e := LinearMap.ext fun x => hj (by
    have h1 := LinearMap.congr_fun t.h_mul_e (j x)
    simpa [he, hh] using h1)
  h_mul_f := LinearMap.ext fun x => hj (by
    have h1 := LinearMap.congr_fun t.h_mul_f (j x)
    simpa [hf, hh] using h1)
  e_mul_f := LinearMap.ext fun x => hj (by
    have hpow : ∀ k, j ((h' ^ k) x) = (h ^ k) (j x) := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Module.End.mul_apply, hh, ih, pow_succ', Module.End.mul_apply]
    have e1 : j (sinhQuot h' x) = sinhQuot h (j x) := by
      refine (Hadic.map_hsum (X : ℚ⟦X⟧) (j ∘ₗ LinearMap.applyₗ (R := ℚ⟦X⟧) x) _).trans
        (Eq.trans (Hadic.hsum_congr _ fun k => ?_)
          (Hadic.map_hsum (X : ℚ⟦X⟧) (LinearMap.applyₗ (R := ℚ⟦X⟧) (j x)) _).symm)
      rw [map_smul, map_smul]
      exact congrArg _ (hpow (k + 1))
    have h1 := LinearMap.congr_fun t.e_mul_f (j x)
    simpa [he, hf, e1] using h1)

/-- **Complete reducibility**: every finite-dimensional representation of `U_h(sl₂)` is a finite
direct sum of modules `V_n`. -/
theorem decomposes {V : Type*} [AddCommGroup V] [Module ℚ⟦X⟧ V] [Module.Free ℚ⟦X⟧ V]
    [Module.Finite ℚ⟦X⟧ V] {a : Generator → Module.End ℚ⟦X⟧ V}
    (t : IsTriple (a .E) (a .F) (a .H)) : Decomposes a := by
  induction hN : Module.finrank ℚ⟦X⟧ V using Nat.strong_induction_on generalizing V with
  | h N ih =>
    rcases subsingleton_or_nontrivial V with hV | hV
    · exact ⟨PEmpty, inferInstance, PEmpty.elim, LinearEquiv.ofBijective 0
        ⟨fun x y _ => Subsingleton.elim x y, fun y => ⟨0, funext fun i => i.elim⟩⟩,
        fun g x i => i.elim⟩
    obtain ⟨n, hn, h1, h2⟩ := exists_extreme t
    obtain ⟨w, hw, φ, hφ1, hφ⟩ := exists_covector t hn
    rw [Int.cast_natCast] at hφ
    have he : a .E w = 0 := by
      rw [← Submodule.mem_bot ℚ⟦X⟧, ← h1]
      exact e_mem t hw
    have hwn : a .F (lowered (a .F) w n) = 0 := by
      rw [← Submodule.mem_bot ℚ⟦X⟧, ← h2]
      have h3 := f_mem t (lowered_mem t hw n)
      rwa [show (n : ℤ) - 2 * n - 2 = -n - 2 by ring] at h3
    have hf : ∀ x, φ (a .F x) = 0 := covector_eq_zero t h1 (χ := φ ∘ₗ a .F) fun x => by
      have h3 := LinearMap.congr_fun t.h_mul_f x
      rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, LinearMap.smul_apply,
        ← sub_eq_iff_eq_add] at h3
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← h3, map_sub, map_smul, hφ, smul_eq_mul,
        ← sub_mul]
      congr 1
      push_cast
      rw [map_neg, map_ofNat]
      ring
    have hφn : ∀ x, raised (a .E) n φ n (a .E x) = 0 :=
      covector_eq_zero t h2 (χ := raised (a .E) n φ n ∘ₗ a .E) fun x => by
        have h3 := LinearMap.congr_fun t.h_mul_e x
        rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, LinearMap.smul_apply,
          ← sub_eq_iff_eq_add] at h3
        rw [LinearMap.comp_apply, LinearMap.comp_apply, ← h3, map_sub, map_smul, raised_h t hφ,
          smul_eq_mul, ← sub_mul]
        congr 1
        push_cast
        rw [map_ofNat]
        ring
    obtain ⟨s, r, hrs, hs, hr⟩ := exists_split t hw he hwn hφ hf hφn hφ1
    have hK : ∀ g, ∀ x ∈ LinearMap.ker r, a g x ∈ LinearMap.ker r := fun g x hx => by
      rw [LinearMap.mem_ker] at hx ⊢
      rw [hr, hx, Matrix.mulVec_zero]
    refine decomposes_of_split hrs hs hr hK (ih _ ?_
      (isTriple_of_injective t (LinearMap.ker r).injective_subtype (fun _ => rfl) (fun _ => rfl)
        fun _ => rfl) rfl)
    have h3 := (LinearMap.quotKerEquivOfSurjective r fun y => ⟨s y, hrs y⟩).finrank_eq
    have h4 := Submodule.finrank_quotient_add_finrank (LinearMap.ker r)
    rw [h3, Module.finrank_fin_fun] at h4
    omega

end ComparisonTheorems.RepresentationRing

end
