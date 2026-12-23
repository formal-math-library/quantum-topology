/-
The roots of type `B_n`, its highest root and its dual Coxeter number.
-/
import Canon.Lemmas.RootSystem.TypeB.Coordinates
import Canon.Lemmas.RootSystem.Highest
import Canon.Lemmas.RootSystem.SmallRank
import Canon.RootSystem.Alcove
import Canon.QuantumInvariant.WeightForm

/-!
# The roots of type `B_n`

In the coordinates `ε` the roots of `so(2n + 1)` are the integral vectors of square length `1`
or `2`: the vectors `±ε_a` and `±ε_a ± ε_b`, `a ≠ b`.

* `CartanDatum.FiniteTypes.mem_roots_typeB_iff`: the roots are those with `∑ ε_a ^ 2 ∈ {1, 2}`.
* `CartanDatum.FiniteTypes.highestRoot_typeB`: the highest root is `ε_0 + ε_1`.
* `CartanDatum.FiniteTypes.corootPairing_highestRoot_typeB`:
  `2 ⟨x, θ^∨⟩ = L_0(x) + L_1(x)`.
* `CartanDatum.FiniteTypes.isSimple_typeB`, `CartanDatum.FiniteTypes.lacingNumber_typeB`,
  `CartanDatum.FiniteTypes.dualCoxeterNumber_typeB`: type `B_n`, `n ≥ 2`, is simple with lacing
  number `2` and dual Coxeter number `2n - 1`.
-/

namespace QuantumGroup

namespace CartanDatum

namespace FiniteTypes

variable {n : ℕ}

/-! ### Reflections in coordinates -/

/-- The coordinates of a reflected element of the root lattice. -/
theorem epsCoord_rootReflection (i : Fin n) (β : Fin n → ℤ) (a : Fin n) :
    epsCoord ((typeB n).rootReflection i β) a =
      epsCoord β a - (typeB n).toWeight β i * coordB n a i := by
  simp only [epsCoord, rootReflection, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  ring

/-- The reflection in `ε_i - ε_(i+1)` exchanges these two coordinates. -/
theorem epsCoord_rootReflection_of_lt {i j : Fin n} (h : i.val + 1 = j.val) (β : Fin n → ℤ) :
    epsCoord ((typeB n).rootReflection i β) = epsCoord β ∘ Equiv.swap i j := by
  have hc : (typeB n).toWeight β i = epsCoord β i - epsCoord β j := by
    have h1 := weightCoord_eq_add ((typeB n).toWeight β) i j h
    rw [weightCoord_toWeight, weightCoord_toWeight] at h1
    omega
  funext a
  rw [epsCoord_rootReflection, hc, Function.comp_apply]
  rcases eq_or_ne a i with rfl | hai
  · rw [Equiv.swap_apply_left]
    simp [coordB, stdVec]
  rcases eq_or_ne a j with rfl | haj
  · rw [Equiv.swap_apply_right]
    have hai' : a.val ≠ i.val := fun e => hai (Fin.ext e)
    simp [coordB, stdVec, h, hai']
  · rw [Equiv.swap_apply_of_ne_of_ne hai haj]
    have hai' : a.val ≠ i.val := fun e => hai (Fin.ext e)
    have haj' : a.val ≠ j.val := fun e => haj (Fin.ext e)
    simp [coordB, stdVec, hai', show a.val ≠ i.val + 1 by omega]

/-- The reflection in the short simple root changes the sign of the last coordinate. -/
theorem epsCoord_rootReflection_last {i : Fin n} (h : i.val + 1 = n) (β : Fin n → ℤ) :
    epsCoord ((typeB n).rootReflection i β) =
      Function.update (epsCoord β) i (-epsCoord β i) := by
  have hc : (typeB n).toWeight β i = 2 * epsCoord β i := by
    rw [← weightCoord_toWeight, weightCoord_last _ i h]
  funext a
  rw [epsCoord_rootReflection, hc, Function.update_apply]
  have := a.2
  rcases eq_or_ne a i with rfl | hai
  · simp [coordB, stdVec]
    ring
  · have hai' : a.val ≠ i.val := fun e => hai (Fin.ext e)
    simp [coordB, stdVec, hai', hai, show a.val ≠ i.val + 1 by omega]

/-- The coordinates of a simple root. -/
theorem epsCoord_single (i : Fin n) : epsCoord (Pi.single i 1) = fun a => coordB n a i := by
  funext a
  simp [epsCoord, Pi.single_apply]

/-- Negation in coordinates. -/
theorem epsRoot_neg (v : Fin n → ℤ) : epsRoot (-v) = -epsRoot v := by
  funext i
  simp only [epsRoot, Pi.neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp

/-- The element with the coordinates of a vector `ε_a`. -/
theorem epsRoot_single (a : Fin n) (c : ℤ) (i : Fin n) :
    epsRoot (Pi.single a c) i = if a ≤ i then c else 0 := by
  rw [epsRoot, Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp),
    Pi.single_eq_same]

/-- The elements with given coordinates are additive. -/
theorem epsRoot_add (v w : Fin n → ℤ) : epsRoot (v + w) = epsRoot v + epsRoot w := by
  funext i
  simp only [epsRoot, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp

/-! ### The roots -/

/-- The vectors `ε_a` are roots. -/
theorem epsRoot_single_mem_roots (a : Fin n) : epsRoot (Pi.single a 1) ∈ (typeB n).roots := by
  obtain ⟨k, hk⟩ : ∃ k, a.val + k + 1 = n := ⟨n - 1 - a.val, by omega⟩
  induction k generalizing a with
  | zero =>
    convert (typeB n).single_mem_roots a using 1
    refine epsCoord_injective ?_
    rw [epsCoord_epsRoot, epsCoord_single]
    funext b
    have := b.2
    simp only [Pi.single_apply, coordB, stdVec, Fin.ext_iff]
    split_ifs <;> omega
  | succ k ih =>
    have hb : a.val + 1 < n := by omega
    have h := (typeB n).rootReflection_mem_roots a (ih ⟨a.val + 1, hb⟩ (by simp only; omega))
    convert h using 1
    refine epsCoord_injective ?_
    rw [epsCoord_epsRoot, epsCoord_rootReflection_of_lt (j := ⟨a.val + 1, hb⟩) rfl,
      epsCoord_epsRoot]
    funext b
    simp only [Function.comp_apply, Pi.single_apply, Equiv.swap_apply_def, Fin.ext_iff,
      apply_ite Fin.val]
    split_ifs <;> omega

/-- The vectors `ε_a - ε_b`, `a < b`, are roots. -/
theorem epsRoot_sub_mem_roots {a b : Fin n} (hab : a < b) :
    epsRoot (Pi.single a 1 + Pi.single b (-1)) ∈ (typeB n).roots := by
  obtain ⟨k, hk⟩ : ∃ k, a.val + k + 1 = b.val := ⟨b.val - a.val - 1, by omega⟩
  induction k generalizing b with
  | zero =>
    convert (typeB n).single_mem_roots a using 1
    refine epsCoord_injective ?_
    rw [epsCoord_epsRoot, epsCoord_single]
    funext c
    simp only [Pi.add_apply, Pi.single_apply, coordB, stdVec, Fin.ext_iff]
    split_ifs <;> omega
  | succ k ih =>
    have hc : b.val - 1 < n := by omega
    have h := (typeB n).rootReflection_mem_roots ⟨b.val - 1, hc⟩
      (ih (b := ⟨b.val - 1, hc⟩) (Fin.lt_def.2 (by simp only; omega)) (by simp only; omega))
    convert h using 1
    refine epsCoord_injective ?_
    rw [epsCoord_epsRoot, epsCoord_rootReflection_of_lt (j := b) (by simp only; omega),
      epsCoord_epsRoot]
    funext c
    simp only [Function.comp_apply, Pi.add_apply, Pi.single_apply, Equiv.swap_apply_def,
      Fin.ext_iff, apply_ite Fin.val]
    split_ifs <;> omega

/-- The vectors `ε_a + ε_b`, `a < b`, are roots. -/
theorem epsRoot_add_mem_roots {a b : Fin n} (hab : a < b) :
    epsRoot (Pi.single a 1 + Pi.single b 1) ∈ (typeB n).roots := by
  obtain ⟨k, hk⟩ : ∃ k, b.val + k + 1 = n := ⟨n - 1 - b.val, by omega⟩
  induction k generalizing b with
  | zero =>
    have h := (typeB n).rootReflection_mem_roots b (epsRoot_sub_mem_roots hab)
    convert h using 1
    refine epsCoord_injective ?_
    rw [epsCoord_epsRoot, epsCoord_rootReflection_last (by omega), epsCoord_epsRoot]
    funext c
    simp only [Function.update_apply, Pi.add_apply, Pi.single_apply, Fin.ext_iff]
    have := Fin.lt_def.1 hab
    split_ifs <;> omega
  | succ k ih =>
    have hc : b.val + 1 < n := by omega
    have hab' := Fin.lt_def.1 hab
    have h := (typeB n).rootReflection_mem_roots b
      (ih (b := ⟨b.val + 1, hc⟩) (Fin.lt_def.2 (by simp only; omega)) (by simp only; omega))
    convert h using 1
    refine epsCoord_injective ?_
    rw [epsCoord_epsRoot, epsCoord_rootReflection_of_lt (j := ⟨b.val + 1, hc⟩) rfl,
      epsCoord_epsRoot]
    funext c
    simp only [Function.comp_apply, Pi.add_apply, Pi.single_apply, Equiv.swap_apply_def,
      Fin.ext_iff, apply_ite Fin.val]
    split_ifs <;> omega

/-- The indices of the positive roots of type `B_n`: the short roots `ε_a`, and the long roots
`ε_a - ε_b` and `ε_a + ε_b` for `a < b`. -/
def posRootVec (p : Fin n ⊕ (Σ _ : Fin n, Fin n) × Bool) : Fin n → ℤ :=
  match p with
  | .inl a => Pi.single a 1
  | .inr (⟨a, b⟩, s) => Pi.single a 1 + Pi.single b (if s then 1 else -1)

/-- An integral vector of square length `1` or `2` is, up to its sign, one of the vectors
`ε_a`, `ε_a ± ε_b` with `a < b`. -/
theorem exists_posRootVec_of_sum_sq {v : Fin n → ℤ}
    (h : ∑ a, v a ^ 2 = 1 ∨ ∑ a, v a ^ 2 = 2) :
    (∃ a, v = Pi.single a 1 ∨ v = -Pi.single a 1) ∨
      ∃ a b, a < b ∧ ∃ s : Bool, v = posRootVec (.inr (⟨a, b⟩, s)) ∨
        v = -posRootVec (.inr (⟨a, b⟩, s)) := by
  have hle : ∀ a, v a = 0 ∨ v a = 1 ∨ v a = -1 := fun a => by
    have h1 : v a ^ 2 ≤ ∑ b, v b ^ 2 :=
      Finset.single_le_sum (fun b _ => sq_nonneg (v b)) (Finset.mem_univ a)
    have h2 : v a ^ 2 ≤ 2 := by omega
    have h3 : -1 ≤ v a := by nlinarith
    have h4 : v a ≤ 1 := by nlinarith
    omega
  have hsq : ∀ a, v a ^ 2 = if v a = 0 then 0 else 1 := fun a => by
    rcases hle a with h1 | h1 | h1 <;> simp [h1]
  set S := Finset.univ.filter fun a => v a ≠ 0 with hS
  have hzero : ∀ a, a ∉ S → v a = 0 := fun a ha => by simpa [hS] using ha
  have hcard : ∑ a, v a ^ 2 = S.card := by
    simp only [hsq, hS, Finset.sum_ite, Finset.sum_const_zero, zero_add]
    simp
  rcases h with h | h
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (show S.card = 1 by omega)
    have hz : ∀ c, c ≠ a → v c = 0 := fun c hc => hzero c (by simp [ha, hc])
    have haS : v a ≠ 0 := by
      have : a ∈ S := by simp [ha]
      simpa [hS] using this
    refine Or.inl ⟨a, ?_⟩
    rcases (hle a).resolve_left haS with h1 | h1
    · left
      funext c
      by_cases hc : c = a
      · simp [hc, h1]
      · simp [hc, hz c hc]
    · right
      funext c
      by_cases hc : c = a
      · simp [hc, h1]
      · simp [hc, hz c hc]
  · obtain ⟨a', b', hne, hab⟩ := Finset.card_eq_two.1 (show S.card = 2 by omega)
    obtain ⟨a, b, hlt, hab⟩ : ∃ a b, a < b ∧ S = {a, b} := by
      rcases lt_or_gt_of_ne hne with h1 | h1
      · exact ⟨a', b', h1, hab⟩
      · exact ⟨b', a', h1, by rw [hab, Finset.pair_comm]⟩
    have hz : ∀ c, c ≠ a → c ≠ b → v c = 0 := fun c hc hc' => hzero c (by simp [hab, hc, hc'])
    have ha : v a ≠ 0 := by
      have : a ∈ S := by simp [hab]
      simpa [hS] using this
    have hb : v b ≠ 0 := by
      have : b ∈ S := by simp [hab]
      simpa [hS] using this
    refine Or.inr ⟨a, b, hlt, decide (v a = v b), ?_⟩
    have hv : v = fun c => if c = a then v a else if c = b then v b else 0 := by
      funext c
      split_ifs with h1 h2
      · rw [h1]
      · rw [h2]
      · exact hz c h1 h2
    rcases (hle a).resolve_left ha with h1 | h1
    · left
      funext c
      rw [congrFun hv c]
      rcases (hle b).resolve_left hb with h2 | h2 <;>
        simp [posRootVec, h1, h2, Pi.single_apply] <;>
        split_ifs <;> omega
    · right
      funext c
      rw [congrFun hv c]
      rcases (hle b).resolve_left hb with h2 | h2 <;>
        simp [posRootVec, h1, h2, Pi.single_apply] <;>
        split_ifs <;> omega

/-- The sum of squares of one of the vectors `ε_a`, `ε_a ± ε_b`. -/
theorem sum_sq_posRootVec {a b : Fin n} (hab : a < b) (s : Bool) :
    ∑ c, posRootVec (.inr (⟨a, b⟩, s)) c ^ 2 = 2 := by
  rw [Fintype.sum_eq_add a b hab.ne fun c hc => by simp [posRootVec, hc.1, hc.2]]
  cases s <;> simp [posRootVec, hab.ne, hab.ne']

/-- A positive vector `ε_a ± ε_b` is a root. -/
theorem epsRoot_posRootVec_mem_roots {a b : Fin n} (hab : a < b) (s : Bool) :
    epsRoot (posRootVec (.inr (⟨a, b⟩, s))) ∈ (typeB n).roots := by
  cases s
  · exact epsRoot_sub_mem_roots hab
  · exact epsRoot_add_mem_roots hab

/-- The negative of a root is a root. -/
theorem neg_mem_roots_typeB {β : Fin n → ℤ} (hβ : β ∈ (typeB n).roots) :
    -β ∈ (typeB n).roots := by
  classical
  refine (typeB n).roots_induction (P := fun β => -β ∈ (typeB n).roots) (fun i => ?_)
    (fun i γ _ h => ?_) hβ
  · have h := (typeB n).rootReflection_mem_roots i ((typeB n).single_mem_roots i)
    convert h using 1
    funext j
    have hd : (typeB n).toWeight (Pi.single i 1) i = 2 := by
      rw [toWeight_single]
      exact (typeB n).cartan_diag i
    simp only [rootReflection, hd, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · have h' := (typeB n).rootReflection_mem_roots i h
    convert h' using 1
    simp only [rootReflection, toWeight_neg, Pi.neg_apply]
    funext j
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- **The roots of type `B_n`**: the vectors of square length `1` or `2` of `ℤ ^ n`. -/
theorem mem_roots_typeB_iff (β : Fin n → ℤ) :
    β ∈ (typeB n).roots ↔ ∑ a, epsCoord β a ^ 2 = 1 ∨ ∑ a, epsCoord β a ^ 2 = 2 := by
  constructor
  · intro hβ
    obtain ⟨i, hi⟩ := (typeB n).exists_rootNorm_eq_of_mem_roots hβ
    rw [rootNorm_typeB, d_typeB] at hi
    split_ifs at hi <;> push_cast at hi <;> omega
  · intro h
    rw [← epsRoot_epsCoord β]
    rcases exists_posRootVec_of_sum_sq h with ⟨a, h1 | h1⟩ | ⟨a, b, hab, s, h1 | h1⟩ <;>
      rw [h1]
    · exact epsRoot_single_mem_roots a
    · rw [epsRoot_neg]
      exact neg_mem_roots_typeB (epsRoot_single_mem_roots a)
    · exact epsRoot_posRootVec_mem_roots hab s
    · rw [epsRoot_neg]
      exact neg_mem_roots_typeB (epsRoot_posRootVec_mem_roots hab s)

/-! ### The highest root -/

/-- The vector `ε_0 + ε_1`, the highest root, in root lattice coordinates: `(1, 2, …, 2)`. -/
theorem epsRoot_highest (i : Fin (n + 2)) :
    epsRoot (Pi.single 0 1 + Pi.single 1 1 : Fin (n + 2) → ℤ) i =
      if i = 0 then 1 else 2 := by
  rw [epsRoot_add, Pi.add_apply, epsRoot_single, epsRoot_single]
  simp only [Fin.le_def, Fin.ext_iff, Fin.val_zero, Fin.val_one]
  split_ifs <;> omega

/-- The highest root of type `B_n` is `ε_0 + ε_1`. -/
theorem highestRoot_typeB :
    (typeB (n + 2)).highestRoot = epsRoot (Pi.single 0 1 + Pi.single 1 1) := by
  have h01 : (0 : Fin (n + 2)) < 1 := Fin.zero_lt_one
  refine (typeB (n + 2)).highestRoot_eq_of_isGreatest
    ⟨epsRoot_add_mem_roots h01, fun β hβ i => ?_⟩
  have hone : (1 : Fin (n + 2)).val = 1 := rfl
  rw [epsRoot_highest, ← epsRoot_epsCoord β]
  rcases exists_posRootVec_of_sum_sq ((mem_roots_typeB_iff β).1 hβ) with
    ⟨a, h | h⟩ | ⟨a, b, hab, s, h | h⟩ <;> rw [h]
  · rw [epsRoot_single]
    simp only [Fin.le_def, Fin.ext_iff, Fin.val_zero]
    split_ifs <;> omega
  · rw [epsRoot_neg, Pi.neg_apply, epsRoot_single]
    simp only [Fin.le_def, Fin.ext_iff, Fin.val_zero]
    split_ifs <;> omega
  all_goals
    cases s <;>
      simp only [posRootVec, epsRoot_neg, epsRoot_add, Pi.neg_apply, Pi.add_apply, epsRoot_single,
        Bool.false_eq_true, if_false, if_true] <;>
      rw [Fin.lt_def] at hab <;>
      simp only [Fin.le_def, Fin.ext_iff, Fin.val_zero] <;>
      split_ifs <;> omega

/-- The pairing of a weight with the coroot of the highest root of type `B_n`:
`2 ⟨x, θ^∨⟩ = L_0 + L_1`. -/
theorem corootPairing_highestRoot_typeB (x : Fin (n + 2) → ℤ) :
    2 * (typeB (n + 2)).corootPairing (typeB (n + 2)).highestRoot x =
      weightCoord x 0 + weightCoord x 1 := by
  have h01 : (0 : Fin (n + 2)) ≠ 1 := Fin.zero_lt_one.ne
  rw [highestRoot_typeB, corootPairing, rootNorm_typeB, form_typeB, epsCoord_epsRoot]
  rw [Fintype.sum_eq_add 0 1 h01 fun c hc => by simp [hc.1, hc.2],
    Fintype.sum_eq_add 0 1 h01 fun c hc => by simp [hc.1, hc.2]]
  simp [h01.symm]
  have h2 := weightCoord_eq_add x 0 1 (by simp)
  omega

/-- Type `B_n`, `n ≥ 2`, is indecomposable. -/
theorem isIndecomposable_typeB : (typeB (n + 2)).IsIndecomposable :=
  isIndecomposable_of_cartan_eq_C cartan_typeB

/-- Type `B_n`, `n ≥ 2`, is the Cartan datum of a simple Lie algebra. -/
theorem isSimple_typeB : (typeB (n + 2)).IsSimple :=
  ⟨isFiniteType_typeB _, isIndecomposable_typeB, Fin.last (n + 1), by simp [d_typeB]⟩

/-- The lacing number of type `B_n` is `2`. -/
theorem lacingNumber_typeB : (typeB (n + 2)).lacingNumber = 2 :=
  lacingNumber_of_cartan_eq_C cartan_typeB

/-- Twice the coordinates of `ρ` are `2 (n - a) - 1`. -/
theorem weightCoord_rho (a : Fin n) :
    weightCoord (typeB n).rho a = 2 * ((n : ℤ) - a) - 1 := by
  obtain ⟨k, hk⟩ : ∃ k, a.val + k + 1 = n := ⟨n - 1 - a.val, by omega⟩
  induction k generalizing a with
  | zero =>
    rw [weightCoord_last _ a (by omega)]
    simp only [rho]
    omega
  | succ k ih =>
    have hb : a.val + 1 < n := by omega
    rw [weightCoord_eq_add _ a ⟨a.val + 1, hb⟩ rfl, ih ⟨a.val + 1, hb⟩ (by simp only; omega)]
    simp only [rho]
    push_cast
    ring

/-- `2 ⟨ρ, θ^∨⟩ = 4 (n - 1)` in type `B_n`. -/
theorem corootPairing_highestRoot_rho_typeB :
    (typeB (n + 2)).corootPairing (typeB (n + 2)).highestRoot (typeB (n + 2)).rho =
      2 * (n : ℤ) + 2 := by
  have h := corootPairing_highestRoot_typeB (typeB (n + 2)).rho
  rw [weightCoord_rho, weightCoord_rho] at h
  simp only [Fin.val_zero, Fin.val_one] at h
  push_cast at h
  omega

/-- The dual Coxeter number of type `B_n` is `2n - 1`. -/
theorem dualCoxeterNumber_typeB : (typeB (n + 2)).dualCoxeterNumber = 2 * n + 3 := by
  rw [dualCoxeterNumber, corootPairing_highestRoot_rho_typeB]
  omega

end FiniteTypes

end CartanDatum

end QuantumGroup
