import Canon.Lemmas.Hecke.TensorRep
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Module

/-!
# The two actions on the quantum tensor space

The free module on the words `Fin n → Fin N` is the `n`-th tensor power of the vector
representation.  This file gives the operators of both sides of quantum Schur–Weyl duality on it
and proves that they commute.

* `QuantumSchurWeyl.exchange`: Jimbo's operator at two positions, with eigenvalues `q`, `-q⁻¹`.
* `QuantumSchurWeyl.raise`, `QuantumSchurWeyl.lower`, `QuantumSchurWeyl.cartan`: the operators of
  the Chevalley generators, for the coproduct that puts the Cartan factor of a raising generator
  on the right and that of a lowering one, inverted, on the left.
* `QuantumSchurWeyl.raise_commute_exchange`, `QuantumSchurWeyl.lower_commute_exchange`: they
  commute with the exchange of two adjacent positions.
* `QuantumSchurWeyl.flipWord`: reading a word backwards in reversed letters, which exchanges
  raising and lowering operators.
-/

namespace QuantumSchurWeyl

open HeckeAlgebraB HeckeAlgebraB.TensorRep

variable {K : Type*} [Field K] {N n : ℕ}

/-- Jimbo's operator at the positions `u`, `v`: `q` on equal letters, the exchange of an
increasing pair, and the exchange plus `q - q⁻¹` times the word on a decreasing pair. -/
noncomputable def exchange (q : K) (u v : Fin n) : Module.End K ((Fin n → Fin N) →₀ K) :=
  q⁻¹ • op (q * q) q (fun _ => q * q) u v

/-- On equal letters the exchange operator is `q`. -/
theorem exchange_bas_of_eq {q : K} (hq : q ≠ 0) {u v : Fin n} {f : Fin n → Fin N}
    (h : f u = f v) : exchange q u v (bas f) = q • bas f := by
  rw [exchange, LinearMap.smul_apply, op_bas, h, alpha_self, beta_self, zero_smul, add_zero,
    smul_smul, inv_mul_cancel_left₀ hq]

/-- An increasing pair is exchanged. -/
theorem exchange_bas_of_lt {q : K} (hq : q ≠ 0) {u v : Fin n} {f : Fin n → Fin N}
    (h : f u < f v) : exchange q u v (bas f) = bas (f ∘ Equiv.swap u v) := by
  rw [exchange, LinearMap.smul_apply, op_bas, alpha_of_lt _ _ h, beta_of_lt _ h, zero_smul,
    zero_add, smul_smul, inv_mul_cancel₀ hq, one_smul]

/-- A decreasing pair is exchanged, and the word is added with the coefficient `q - q⁻¹`. -/
theorem exchange_bas_of_gt {q : K} (hq : q ≠ 0) {u v : Fin n} {f : Fin n → Fin N}
    (h : f v < f u) :
    exchange q u v (bas f) = (q - q⁻¹) • bas f + bas (f ∘ Equiv.swap u v) := by
  rw [exchange, LinearMap.smul_apply, op_bas, alpha_of_gt _ _ h, beta_of_gt _ h, smul_add,
    smul_smul, smul_smul, inv_mul_cancel₀ hq, one_smul]
  congr 2
  field_simp

/-- The coefficients of the image of a vector under an exchange operator. -/
theorem exchange_apply (q : K) (u v : Fin n) (y : (Fin n → Fin N) →₀ K) (f : Fin n → Fin N) :
    exchange q u v y f = q⁻¹ * (alpha (q * q) (fun _ => q * q) (f u) (f v) * y f +
      beta q (f u) (f v) * y (f ∘ Equiv.swap u v)) := by
  rw [exchange, LinearMap.smul_apply, Finsupp.smul_apply, op_apply, smul_eq_mul]

/-- The operator that multiplies every word by the value of `φ` at it. -/
noncomputable def diagonal :
    ((Fin n → Fin N) → K) →ₐ[K] Module.End K ((Fin n → Fin N) →₀ K) where
  toFun φ := Finsupp.linearCombination K fun f => φ f • bas f
  map_one' := hom_ext_bas fun f => by simp [bas]
  map_mul' φ ψ := hom_ext_bas fun f => by simp [bas, mul_comm]
  map_zero' := hom_ext_bas fun f => by simp [bas]
  map_add' φ ψ := hom_ext_bas fun f => by simp [bas]
  commutes' c := hom_ext_bas fun f => by simp [bas]

/-- The value of a diagonal operator on a word. -/
theorem diagonal_bas (φ : (Fin n → Fin N) → K) (f : Fin n → Fin N) :
    diagonal φ (bas f) = φ f • bas f := by
  simp [diagonal, bas]

/-- The number of times a letter occurs in a word. -/
def letterCount (f : Fin n → Fin N) (a : Fin N) : ℕ :=
  (Finset.univ.filter fun m => f m = a).card

/-- The operator of the Cartan generator of the letter `a`: `q` to the number of times it
occurs. -/
noncomputable def cartan (q : K) (a : Fin N) : Module.End K ((Fin n → Fin N) →₀ K) :=
  diagonal fun f => q ^ letterCount f a

/-- How much more often `a` occurs than `b` at the positions in `s`. -/
def excess (a b : Fin N) (s : Finset (Fin n)) (f : Fin n → Fin N) : ℤ :=
  ∑ p ∈ s, ((if f p = a then 1 else 0) - if f p = b then 1 else 0)

/-- The operator of the raising generator from the letter `b` to the letter `a`. -/
noncomputable def raise (q : K) (a b : Fin N) : Module.End K ((Fin n → Fin N) →₀ K) :=
  Finsupp.linearCombination K fun f => ∑ m,
    if f m = b then q ^ excess a b (Finset.Ioi m) f • bas (Function.update f m a) else 0

/-- The operator of the lowering generator from the letter `a` to the letter `b`. -/
noncomputable def lower (q : K) (a b : Fin N) : Module.End K ((Fin n → Fin N) →₀ K) :=
  Finsupp.linearCombination K fun f => ∑ m,
    if f m = a then q ^ (-excess a b (Finset.Iio m) f) • bas (Function.update f m b) else 0

/-- The value of a raising operator on a word. -/
theorem raise_bas (q : K) (a b : Fin N) (f : Fin n → Fin N) :
    raise q a b (bas f) = ∑ m,
      if f m = b then q ^ excess a b (Finset.Ioi m) f • bas (Function.update f m a) else 0 := by
  simp [raise, bas]

/-- The value of a lowering operator on a word. -/
theorem lower_bas (q : K) (a b : Fin N) (f : Fin n → Fin N) :
    lower q a b (bas f) = ∑ m,
      if f m = a then q ^ (-excess a b (Finset.Iio m) f) • bas (Function.update f m b) else 0 := by
  simp [lower, bas]

/-- An exchange of positions keeps the numbers of the letters. -/
theorem letterCount_comp (f : Fin n → Fin N) (σ : Equiv.Perm (Fin n)) (a : Fin N) :
    letterCount (f ∘ σ) a = letterCount f a :=
  Finset.card_equiv σ fun m => by simp

/-- A diagonal operator with a symmetric function commutes with every exchange. -/
theorem diagonal_commute_exchange (q : K) (u v : Fin n) {φ : (Fin n → Fin N) → K}
    (hφ : ∀ f : Fin n → Fin N, φ (f ∘ Equiv.swap u v) = φ f) :
    Commute (diagonal φ) (exchange q u v) := by
  refine hom_ext_bas fun f => ?_
  simp [Module.End.mul_apply, exchange, op_bas, diagonal_bas, hφ, smul_smul, mul_comm]

/-- Cartan operators commute with every exchange. -/
theorem cartan_commute_exchange (q : K) (a : Fin N) (u v : Fin n) :
    Commute (cartan q a) (exchange q u v) :=
  diagonal_commute_exchange q u v fun f => congrArg (q ^ ·) (letterCount_comp f _ a)

section Local

variable {u v : Fin n}

/-- The word with the letters `x`, `y` at the positions `u`, `v`. -/
def put₂ (f : Fin n → Fin N) (u v : Fin n) (x y : Fin N) : Fin n → Fin N :=
  Function.update (Function.update f u x) v y

/-- The letters written by `put₂`. -/
theorem put₂_apply (f : Fin n → Fin N) (huv : u ≠ v) (x y : Fin N) :
    put₂ f u v x y u = x ∧ put₂ f u v x y v = y ∧
      ∀ p, p ≠ u → p ≠ v → put₂ f u v x y p = f p :=
  ⟨by simp [put₂, huv], by simp [put₂], fun p hu hv => by simp [put₂, hu, hv]⟩

/-- Writing a word's own letters back changes nothing. -/
theorem put₂_self (f : Fin n → Fin N) : put₂ f u v (f u) (f v) = f := by
  simp [put₂]

/-- Exchanging the two positions exchanges the letters. -/
theorem put₂_swap (f : Fin n → Fin N) (huv : u ≠ v) (x y : Fin N) :
    put₂ f u v x y ∘ Equiv.swap u v = put₂ f u v y x := by
  funext p
  rcases eq_or_ne p u with rfl | hu
  · simp [put₂, huv]
  rcases eq_or_ne p v with rfl | hv
  · simp [put₂, huv]
  simp [put₂, Equiv.swap_apply_of_ne_of_ne hu hv, hu, hv]

/-- The term of a raising operator at the position `m`. -/
noncomputable def raiseAt (q : K) (a b : Fin N) (m : Fin n) :
    Module.End K ((Fin n → Fin N) →₀ K) :=
  Finsupp.linearCombination K fun f =>
    if f m = b then q ^ excess a b (Finset.Ioi m) f • bas (Function.update f m a) else 0

/-- The value of such a term on a word. -/
theorem raiseAt_bas (q : K) (a b : Fin N) (m : Fin n) (f : Fin n → Fin N) :
    raiseAt q a b m (bas f) =
      if f m = b then q ^ excess a b (Finset.Ioi m) f • bas (Function.update f m a) else 0 := by
  simp [raiseAt, bas]

/-- A raising operator is the sum of its terms. -/
theorem raise_eq_sum (q : K) (a b : Fin N) :
    raise (n := n) q a b = ∑ m, raiseAt q a b m :=
  hom_ext_bas fun f => by simp [raise_bas, raiseAt_bas, LinearMap.sum_apply]

/-- The excess at a set of positions is unchanged by an exchange that keeps the set. -/
theorem excess_comp (a b : Fin N) {s : Finset (Fin n)} (f : Fin n → Fin N)
    (σ : Equiv.Perm (Fin n)) (hs : ∀ p, σ p ∈ s ↔ p ∈ s) :
    excess a b s (f ∘ σ) = excess a b s f :=
  Finset.sum_equiv σ (fun p => (hs p).symm) fun _ _ => rfl

/-- A term away from two adjacent positions commutes with their exchange. -/
theorem raiseAt_commute_exchange (q : K) (a b : Fin N) (huv : (v : ℕ) = u + 1) {m : Fin n}
    (hmu : m ≠ u) (hmv : m ≠ v) : Commute (raiseAt q a b m) (exchange q u v) := by
  refine hom_ext_bas fun f => ?_
  have hmem : ∀ p, Equiv.swap u v p ∈ Finset.Ioi m ↔ p ∈ Finset.Ioi m := by
    intro p
    have hu : (u : ℕ) ≠ m := fun h => hmu (Fin.ext h.symm)
    have hv : (v : ℕ) ≠ m := fun h => hmv (Fin.ext h.symm)
    simp only [Finset.mem_Ioi, Fin.lt_def]
    rcases eq_or_ne p u with rfl | hpu
    · rw [Equiv.swap_apply_left]; omega
    rcases eq_or_ne p v with rfl | hpv
    · rw [Equiv.swap_apply_right]; omega
    rw [Equiv.swap_apply_of_ne_of_ne hpu hpv]
  have hupd : ∀ g : Fin n → Fin N, Function.update (g ∘ Equiv.swap u v) m a =
      Function.update g m a ∘ Equiv.swap u v := fun g => by
    funext p
    rcases eq_or_ne p m with rfl | hp
    · simp [Equiv.swap_apply_of_ne_of_ne hmu hmv]
    · have hp' : Equiv.swap u v p ≠ m := fun h => hp
        ((Equiv.swap u v).injective (h.trans (Equiv.swap_apply_of_ne_of_ne hmu hmv).symm))
      simp [hp, hp']
  have hsw : (f ∘ Equiv.swap u v) m = f m := by simp [Equiv.swap_apply_of_ne_of_ne hmu hmv]
  simp only [Module.End.mul_apply, exchange, LinearMap.smul_apply, op_bas, map_smul, map_add,
    raiseAt_bas, hsw, excess_comp a b f _ hmem, hupd]
  by_cases hb : f m = b
  · simp only [if_pos hb, map_smul, op_bas, Function.update_of_ne hmu.symm,
      Function.update_of_ne hmv.symm]
    module
  · simp [hb]

/-- The two terms at adjacent positions, on a word given by its letters there. -/
theorem raiseAt_add_put₂ {q : K} (hq : q ≠ 0) (a b : Fin N) (huv : (v : ℕ) = u + 1)
    (f : Fin n → Fin N) (x y : Fin N) :
    (raiseAt q a b u + raiseAt q a b v) (bas (put₂ f u v x y)) =
      q ^ excess a b (Finset.Ioi v) f •
        ((if x = b then q ^ (((if y = a then 1 else 0) - if y = b then 1 else 0) : ℤ) •
            bas (put₂ f u v a y) else 0) +
          if y = b then bas (put₂ f u v x a) else 0) := by
  have hne : u ≠ v := Fin.ne_of_val_ne (by omega)
  obtain ⟨hu, hv, ho⟩ := put₂_apply f hne x y
  have hC : excess a b (Finset.Ioi v) (put₂ f u v x y) = excess a b (Finset.Ioi v) f := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : (v : ℕ) < p := Fin.lt_def.1 (Finset.mem_Ioi.1 hp)
    rw [ho p (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))]
  have hIoi : Finset.Ioi u = insert v (Finset.Ioi v) := by
    ext p
    simp only [Finset.mem_Ioi, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]
    omega
  have hCu : excess a b (Finset.Ioi u) (put₂ f u v x y) =
      ((if y = a then 1 else 0) - if y = b then 1 else 0) + excess a b (Finset.Ioi v) f := by
    rw [← hC, excess, hIoi, Finset.sum_insert (by simp), hv]
    rfl
  have hupu : Function.update (put₂ f u v x y) u a = put₂ f u v a y := by
    rw [put₂, put₂, Function.update_comm hne.symm, Function.update_idem]
  have hupv : Function.update (put₂ f u v x y) v a = put₂ f u v x a := by
    rw [put₂, put₂, Function.update_idem]
  rw [LinearMap.add_apply, raiseAt_bas, raiseAt_bas, hu, hv, hCu, hC, hupu, hupv, zpow_add₀ hq,
    mul_comm, smul_add]
  split_ifs <;> simp [smul_smul]

/-- The exchange on a word given by its letters at the two positions. -/
theorem exchange_put₂ {q : K} (hq : q ≠ 0) (huv : u ≠ v) (f : Fin n → Fin N) (x y : Fin N) :
    exchange q u v (bas (put₂ f u v x y)) = if x = y then q • bas (put₂ f u v x y)
      else if x < y then bas (put₂ f u v y x)
      else (q - q⁻¹) • bas (put₂ f u v x y) + bas (put₂ f u v y x) := by
  obtain ⟨hu, hv, -⟩ := put₂_apply f huv x y
  rcases lt_trichotomy x y with h | h | h
  · rw [if_neg h.ne, if_pos h, exchange_bas_of_lt hq (by rw [hu, hv]; exact h), put₂_swap f huv]
  · rw [if_pos h, exchange_bas_of_eq hq (by rw [hu, hv]; exact h)]
  · rw [if_neg h.ne', if_neg h.not_gt, exchange_bas_of_gt hq (by rw [hu, hv]; exact h),
      put₂_swap f huv]

/-- The two terms at adjacent positions commute with the exchange, `b` being next to `a`. -/
theorem raiseAt_add_commute_exchange {q : K} (hq : q ≠ 0) {a b : Fin N} (hab : (b : ℕ) = a + 1)
    (huv : (v : ℕ) = u + 1) :
    Commute (raiseAt q a b u + raiseAt q a b v) (exchange q u v) := by
  have hne : u ≠ v := Fin.ne_of_val_ne (by omega)
  refine hom_ext_bas fun f => ?_
  rw [← put₂_self (u := u) (v := v) f, Module.End.mul_apply, Module.End.mul_apply]
  generalize f u = x
  generalize f v = y
  have hne' : a ≠ b := Fin.ne_of_val_ne (by omega)
  have hlt : a < b := Fin.lt_def.2 (by omega)
  have hcase : ∀ z : Fin N, z = a ∨ z = b ∨ (z ≠ a ∧ z ≠ b ∧ z < a ∧ z < b ∧ ¬ a < z ∧ ¬ b < z) ∨
      (z ≠ a ∧ z ≠ b ∧ a < z ∧ b < z ∧ ¬ z < a ∧ ¬ z < b) := fun z => by
    simp only [Fin.ext_iff, Fin.lt_def, ne_eq]
    omega
  simp only [exchange_put₂ hq hne, raiseAt_add_put₂ hq a b huv]
  rcases hcase x with hx | hx | ⟨hx, hx', hxa, hxb, hxa', hxb'⟩ | ⟨hx, hx', hxa, hxb, hxa', hxb'⟩ <;>
    rcases hcase y with hy | hy | ⟨hy, hy', hya, hyb, hya', hyb'⟩ |
      ⟨hy, hy', hya, hyb, hya', hyb'⟩ <;>
    rcases lt_trichotomy x y with hxy | hxy | hxy
  all_goals
    first | (exfalso; simp only [Fin.lt_def, Fin.ext_iff, ne_eq] at *; omega) | skip
  all_goals
    simp only [hne'.symm, hlt.not_gt, if_true, if_false, sub_zero, zero_sub,
      sub_self, zpow_zero, zpow_one, zpow_neg, map_smul, map_add, map_zero, one_smul, smul_zero,
      add_zero, zero_add, exchange_put₂ hq hne, raiseAt_add_put₂ hq a b huv, lt_irrefl, ne_of_lt, ne_of_gt, not_lt_of_gt, *]
  all_goals
    match_scalars <;> field_simp <;> ring

end Local

/-- Raising operators commute with the exchange of adjacent positions. -/
theorem raise_commute_exchange {q : K} (hq : q ≠ 0) {a b : Fin N} (hab : (b : ℕ) = a + 1)
    {u v : Fin n} (huv : (v : ℕ) = u + 1) : Commute (raise q a b) (exchange q u v) := by
  classical
  have hne : u ≠ v := Fin.ne_of_val_ne (by omega)
  rw [raise_eq_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ u),
    ← Finset.sum_erase_add _ _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ v⟩), add_assoc]
  refine (Commute.sum_left _ _ _ fun m hm => ?_).add_left ?_
  · simp only [Finset.mem_erase] at hm
    exact raiseAt_commute_exchange q a b huv hm.2.1 hm.1
  · rw [add_comm]
    exact raiseAt_add_commute_exchange hq hab huv

/-- A word read backwards in reversed letters. -/
def flipWord : (Fin n → Fin N) ≃ (Fin n → Fin N) where
  toFun f := Fin.rev ∘ f ∘ Fin.rev
  invFun f := Fin.rev ∘ f ∘ Fin.rev
  left_inv f := by funext p; simp
  right_inv f := by funext p; simp

/-- The automorphism of the tensor space that flips the words. -/
noncomputable def flipMap : ((Fin n → Fin N) →₀ K) ≃ₗ[K] ((Fin n → Fin N) →₀ K) :=
  Finsupp.domLCongr flipWord

/-- The flip of a word. -/
theorem flipMap_bas (f : Fin n → Fin N) :
    flipMap (bas f : (Fin n → Fin N) →₀ K) = bas (flipWord f) := by
  simp [flipMap, bas]

/-- The flipped word with one letter changed. -/
theorem flipWord_update (f : Fin n → Fin N) (m : Fin n) (x : Fin N) :
    flipWord (Function.update f m x) = Function.update (flipWord f) m.rev x.rev := by
  funext p
  simp only [flipWord, Equiv.coe_fn_mk, Function.comp_apply]
  rcases eq_or_ne p m.rev with rfl | hp
  · simp
  · have : p.rev ≠ m := fun h => hp (by rw [← h, Fin.rev_rev])
    simp [hp, this]

/-- The flip turns a lowering operator into the raising operator of the reversed letters. -/
theorem flipMap_lower (q : K) (a b : Fin N) (y : (Fin n → Fin N) →₀ K) :
    flipMap (lower q a b y) = raise q b.rev a.rev (flipMap y) := by
  suffices h : flipMap.toLinearMap ∘ₗ lower q a b = raise q b.rev a.rev ∘ₗ flipMap.toLinearMap from
    LinearMap.congr_fun h y
  refine hom_ext_bas fun f => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, flipMap_bas, lower_bas, raise_bas, map_sum]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun m => ?_
  have hm : flipWord f m.rev = a.rev ↔ f m = a := by simp [flipWord]
  have hex : excess b.rev a.rev (Finset.Ioi m.rev) (flipWord f) =
      -excess a b (Finset.Iio m) f := by
    rw [excess, excess, ← Finset.sum_neg_distrib]
    refine Finset.sum_equiv Fin.revPerm (fun p => ?_) fun p _ => ?_
    · simp only [Fin.revPerm_apply, Finset.mem_Ioi, Finset.mem_Iio]
      exact Fin.rev_lt_iff.symm
    · simp [flipWord]
  simp only [Fin.revPerm_apply, hm, hex]
  split_ifs <;> simp [flipMap_bas, flipWord_update]

/-- The flip turns an exchange into that of the reversed positions. -/
theorem flipMap_exchange (q : K) (u v : Fin n) (y : (Fin n → Fin N) →₀ K) :
    flipMap (exchange q u v y) = exchange q v.rev u.rev (flipMap y) := by
  suffices h : flipMap.toLinearMap ∘ₗ exchange q u v = exchange q v.rev u.rev ∘ₗ flipMap.toLinearMap
    from LinearMap.congr_fun h y
  refine hom_ext_bas fun f => ?_
  have hsw : flipWord (f ∘ Equiv.swap u v) = flipWord f ∘ Equiv.swap v.rev u.rev := by
    funext p
    simp only [flipWord, Equiv.coe_fn_mk, Function.comp_apply]
    rcases eq_or_ne p u.rev with rfl | hpu
    · simp
    rcases eq_or_ne p v.rev with rfl | hpv
    · simp
    have h1 : p.rev ≠ u := fun h => hpu (by rw [← h, Fin.rev_rev])
    have h2 : p.rev ≠ v := fun h => hpv (by rw [← h, Fin.rev_rev])
    simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hpv hpu]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, exchange, LinearMap.smul_apply, op_bas,
    map_smul, map_add, flipMap_bas, ← hsw]
  simp only [flipWord, Equiv.coe_fn_mk, Function.comp_apply, Fin.rev_rev]
  rcases lt_trichotomy (f u) (f v) with h | h | h
  · rw [alpha_of_lt _ _ h, alpha_of_lt _ _ (Fin.rev_lt_rev.2 h), beta_of_lt _ h,
      beta_of_lt _ (Fin.rev_lt_rev.2 h)]
  · simp [h, alpha_self, beta_self]
  · rw [alpha_of_gt _ _ h, alpha_of_gt _ _ (Fin.rev_lt_rev.2 h), beta_of_gt _ h,
      beta_of_gt _ (Fin.rev_lt_rev.2 h)]

/-- Lowering operators commute with the exchange of adjacent positions. -/
theorem lower_commute_exchange {q : K} (hq : q ≠ 0) {a b : Fin N} (hab : (b : ℕ) = a + 1)
    {u v : Fin n} (huv : (v : ℕ) = u + 1) : Commute (lower q a b) (exchange q u v) := by
  refine LinearMap.ext fun y => flipMap.injective ?_
  have h := raise_commute_exchange hq (a := b.rev) (b := a.rev) (by simp [Fin.val_rev]; omega)
    (u := v.rev) (v := u.rev) (by simp [Fin.val_rev]; omega)
  simp only [Module.End.mul_apply, flipMap_lower, flipMap_exchange]
  exact LinearMap.congr_fun h.eq (flipMap y)

end QuantumSchurWeyl
