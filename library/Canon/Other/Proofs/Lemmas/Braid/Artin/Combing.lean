import Canon.Other.Proofs.Lemmas.Braid.Artin.Action
import Canon.Other.Proofs.Lemmas.Braid.Word.NatGenerator
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Combing braids

The subgroup of `BraidGroup (n + 1)` of braids fixing the last position is the semidirect product
of the free group on the loops of the last strand around the other ones with `BraidGroup n`, which
acts through `loopAction`. The proof constructs the action of `BraidGroup (n + 1)` on the cosets
of this subgroup from the presentation.
-/

namespace Canon.BraidGroup

open SemidirectProduct (inl inr)

/-- The action by conjugation on the loops of an extra last strand: each generator acts by the
inverse of its automorphism in `artinAction`. -/
def loopAction {n : ℕ} : BraidGroup n →* MulAut (FreeGroup (Fin n)) :=
  lift (fun i => (artinAut i)⁻¹)
    (fun i j h => by
      rw [← mul_inv_rev, ← mul_inv_rev, inv_inj, ← artinAction_σ, ← artinAction_σ,
        ← _root_.map_mul, ← _root_.map_mul, σ_comm h])
    (fun i j h => by
      simp only [← mul_inv_rev, ← mul_assoc, ← artinAction_σ, ← _root_.map_mul,
        σ_braid h])

theorem loopAction_σ_of {n : ℕ} (i : Fin (n - 1)) (k : Fin n) :
    loopAction (σ i) (FreeGroup.of k) = artinImageInv i k := by
  simp [loopAction, artinAut, MonoidHom.toMulEquiv, MulAut.inv_def]

theorem artinImageInv_left {n : ℕ} (i : Fin (n - 1)) :
    artinImageInv i (left i) = FreeGroup.of (right i) := if_pos rfl

theorem artinImageInv_right {n : ℕ} (i : Fin (n - 1)) : artinImageInv i (right i) =
    (FreeGroup.of (right i))⁻¹ * FreeGroup.of (left i) * FreeGroup.of (right i) := by
  simp [artinImageInv, (left_ne_right i).symm]

theorem artinImageInv_of_ne {n : ℕ} (i : Fin (n - 1)) {k : Fin n} (h₁ : k ≠ left i)
    (h₂ : k ≠ right i) : artinImageInv i k = FreeGroup.of k := by
  simp [artinImageInv, h₁, h₂]

variable (n : ℕ)

/-- The product `σ (n-1) ⋯ σ j` in `BraidGroup (n + 1)`, which carries position `j` to the last. -/
def toLast (j : ℕ) : BraidGroup (n + 1) :=
  (List.ofFn fun k : Fin (n - j) => natGen (n + 1) (n - 1 - k)).prod

theorem toLast_of_le {j : ℕ} (h : n ≤ j) : toLast n j = 1 := by
  simp [toLast, Nat.sub_eq_zero_of_le h]

theorem toLast_succ {j : ℕ} (h : j < n) :
    toLast n j = toLast n (j + 1) * natGen (n + 1) j := by
  have e : n - j = n - (j + 1) + 1 := by omega
  rw [toLast, List.ofFn_congr e, List.ofFn_succ']
  simp only [List.concat_eq_append, List.prod_append, List.prod_singleton, Fin.val_cast,
    Fin.val_castSucc, Fin.val_last, toLast]
  congr 2
  omega

theorem commute_toLast {i j : ℕ} (h : i + 1 < j) :
    Commute (natGen (n + 1) i) (toLast n j) := by
  rcases le_or_gt n j with hj | hj
  · simp [toLast_of_le n hj]
  · rw [toLast_succ n hj]
    exact (commute_toLast (Nat.lt_succ_of_lt h)).mul_right (commute_natGen (Or.inl h))
termination_by n - j

theorem natGen_mul_toLast {i j : ℕ} (hj : j ≤ i) (hi : i + 1 < n) :
    natGen (n + 1) i * toLast n j = toLast n j * natGen (n + 1) (i + 1) := by
  rw [toLast_succ n (show j < n by omega)]
  rcases eq_or_lt_of_le hj with rfl | hlt
  · rw [toLast_succ n hi, ← mul_assoc, ← mul_assoc, (commute_toLast n (by omega)).eq]
    simp only [mul_assoc]
    rw [← mul_assoc (natGen (n + 1) j), natGen_braid (by omega), mul_assoc]
  · rw [← mul_assoc, natGen_mul_toLast (show j + 1 ≤ i by omega) hi, mul_assoc, mul_assoc,
      (commute_natGen (Or.inr (show j + 2 ≤ i + 1 by omega))).eq]
termination_by n - j

/-- The loop of the last strand around the strand in position `k`. -/
def lastLoop (k : Fin n) : BraidGroup (n + 1) :=
  toLast n (k + 1) * natGen (n + 1) k ^ 2 * (toLast n (k + 1))⁻¹

theorem conj_pair_left {G : Type*} [Group G] {a b c : G} (hb : a * b * a = b * a * b)
    (hc : Commute a c) : a * (c * b * a ^ 2 * (c * b)⁻¹) * a⁻¹ = c * b ^ 2 * c⁻¹ := by
  have e : a * b * a ^ 2 * b⁻¹ * a⁻¹ = b ^ 2 := by
    rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, pow_two, pow_two, ← mul_assoc, hb]
    calc b * a * b * a = b * (a * b * a) := by simp [mul_assoc]
      _ = _ := by rw [hb]; simp [mul_assoc]
  calc a * (c * b * a ^ 2 * (c * b)⁻¹) * a⁻¹ = a * c * b * a ^ 2 * b⁻¹ * (a * c)⁻¹ := by
        simp [mul_assoc]
    _ = c * a * b * a ^ 2 * b⁻¹ * (c * a)⁻¹ := by rw [hc.eq]
    _ = c * (a * b * a ^ 2 * b⁻¹ * a⁻¹) * c⁻¹ := by simp [mul_assoc]
    _ = _ := by rw [e]

theorem conj_pair_right {G : Type*} [Group G] {a b c : G} (hb : a * b * a = b * a * b)
    (hc : Commute a c) : a * (c * b ^ 2 * c⁻¹) * a⁻¹ =
      (c * b ^ 2 * c⁻¹)⁻¹ * (c * b * a ^ 2 * (c * b)⁻¹) * (c * b ^ 2 * c⁻¹) := by
  have e : a * b ^ 2 * a⁻¹ = b⁻¹ * a ^ 2 * b := by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq, pow_two, pow_two]
    calc b * (a * (b * b)) = b * a * b * b := by simp [mul_assoc]
      _ = a * (b * a * b) := by rw [← hb]; simp [mul_assoc, ← hb]
      _ = _ := by rw [← hb]; simp [mul_assoc]
  calc a * (c * b ^ 2 * c⁻¹) * a⁻¹ = a * c * b ^ 2 * (a * c)⁻¹ := by simp [mul_assoc]
    _ = c * a * b ^ 2 * (c * a)⁻¹ := by rw [hc.eq]
    _ = c * (a * b ^ 2 * a⁻¹) * c⁻¹ := by simp [mul_assoc]
    _ = _ := by rw [e]; simp [pow_two, mul_assoc]

theorem lastLoop_conj (i : Fin (n - 1)) (k : Fin n) :
    natGen (n + 1) i * lastLoop n k * (natGen (n + 1) i)⁻¹ =
      FreeGroup.lift (lastLoop n) (artinImageInv i k) := by
  have hi : (i : ℕ) + 1 < n := by omega
  have hl : (left i : ℕ) = i := rfl
  have hr : (right i : ℕ) = i + 1 := rfl
  have b := natGen_braid (n := n + 1) (i := i) (by omega)
  by_cases h₁ : k = left i
  · subst h₁
    rw [artinImageInv_left, FreeGroup.lift_apply_of, lastLoop, lastLoop, hl, hr, toLast_succ n hi]
    exact conj_pair_left b (commute_toLast n (by omega))
  by_cases h₂ : k = right i
  · subst h₂
    rw [artinImageInv_right, _root_.map_mul, _root_.map_mul, _root_.map_inv,
      FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, lastLoop, lastLoop, hl, hr,
      toLast_succ n hi]
    exact conj_pair_right b (commute_toLast n (by omega))
  · rw [artinImageInv_of_ne i h₁ h₂, FreeGroup.lift_apply_of, lastLoop]
    have k₁ : (k : ℕ) ≠ i := fun h => h₁ (Fin.ext h)
    have k₂ : (k : ℕ) ≠ i + 1 := fun h => h₂ (Fin.ext h)
    rcases lt_or_gt_of_ne k₁ with hk | hk
    · have c := natGen_mul_toLast n (show (k : ℕ) + 1 ≤ i by omega) hi
      have d : Commute (natGen (n + 1) (i + 1)) (natGen (n + 1) k ^ 2) :=
        (commute_natGen (Or.inr (show (k : ℕ) + 2 ≤ i + 1 by omega))).pow_right 2
      calc _ = toLast n (k + 1) * (natGen (n + 1) (i + 1) * natGen (n + 1) k ^ 2) *
            (natGen (n + 1) i * toLast n (k + 1))⁻¹ := by
            rw [← mul_assoc (toLast n _) (natGen (n + 1) (i + 1)), ← c]; simp [mul_assoc]
        _ = _ := by rw [d.eq, c]; simp [mul_assoc]
    · have c : Commute (natGen (n + 1) i) (toLast n (k + 1)) := commute_toLast n (by omega)
      have d : Commute (natGen (n + 1) i) (natGen (n + 1) k ^ 2) :=
        (commute_natGen (Or.inl (show (i : ℕ) + 2 ≤ k by omega))).pow_right 2
      rw [((c.mul_right d).mul_right (Commute.inv_right c)).eq]
      simp

/-- The semidirect product of the free group by the braid group acting by `loopAction`. -/
abbrev CombedBraid : Type :=
  SemidirectProduct (FreeGroup (Fin n)) (BraidGroup n) loopAction

theorem inclusion_conj (b : BraidGroup n) (x : FreeGroup (Fin n)) :
    FreeGroup.lift (lastLoop n) (loopAction b x) =
      inclusion n.le_succ b * FreeGroup.lift (lastLoop n) x * (inclusion n.le_succ b)⁻¹ := by
  have key : ∀ (i : Fin (n - 1)) x, FreeGroup.lift (lastLoop n) (loopAction (σ i) x) =
      natGen (n + 1) i * FreeGroup.lift (lastLoop n) x * (natGen (n + 1) i)⁻¹ := by
    intro i x
    refine DFunLike.congr_fun (f := (FreeGroup.lift (lastLoop n)).comp
      (loopAction (σ i)).toMonoidHom) (g := (MulAut.conj (natGen (n + 1) i)).toMonoidHom.comp
        (FreeGroup.lift (lastLoop n))) (FreeGroup.ext_hom _ _ fun k => ?_) x
    simp [loopAction_σ_of, lastLoop_conj]
  have hincl : ∀ i : Fin (n - 1), inclusion n.le_succ (σ i) = natGen (n + 1) i := fun i => by
    rw [inclusion_σ, natGen_of_lt]
  induction b using induction_on generalizing x with
  | one => simp
  | σ_mul i b ih => simp [key, ih, hincl, mul_assoc]
  | inv_σ_mul i b ih =>
    have := key i (loopAction (σ i)⁻¹ (loopAction b x))
    rw [← MulAut.mul_apply, ← _root_.map_mul, mul_inv_cancel] at this
    simp only [_root_.map_one, MulAut.one_apply, ih] at this
    rw [_root_.map_mul, MulAut.mul_apply, _root_.map_mul, _root_.map_inv]
    simp only [_root_.map_inv, hincl] at this ⊢
    have h2 := congrArg (fun y => (natGen (n + 1) i)⁻¹ * y * natGen (n + 1) i) this
    simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at h2
    simpa [mul_assoc] using h2.symm

/-- The homomorphism from combed braids to braids on one more strand. -/
def ofCombed : CombedBraid n →* BraidGroup (n + 1) :=
  SemidirectProduct.lift (FreeGroup.lift (lastLoop n)) (inclusion n.le_succ) fun b =>
    MonoidHom.ext fun x => by simp [inclusion_conj]

theorem ofCombed_inl (x : FreeGroup (Fin n)) :
    ofCombed n (inl x) = FreeGroup.lift (lastLoop n) x :=
  SemidirectProduct.lift_inl _ _ _ x

theorem ofCombed_inr (b : BraidGroup n) : ofCombed n (inr b) = inclusion n.le_succ b :=
  SemidirectProduct.lift_inr _ _ _ b

/-- The coefficient of the coset `j` under right multiplication by the generator `i`. -/
def cosetCocycle (i j : ℕ) : CombedBraid n :=
  if i + 1 < j then inr (natGen n i)
  else if h : i = j ∧ j < n then inl (FreeGroup.of ⟨j, h.2⟩)
  else if j < i then inr (natGen n (i - 1)) else 1

/-- The coset reached from the coset `j` by the generator `i`. -/
def cosetStep (i j : ℕ) : ℕ :=
  if i + 1 = j then i else if i = j then j + 1 else j

theorem toLast_mul_natGen {i j : ℕ} (hi : i < n) (hj : j ≤ n) :
    toLast n j * natGen (n + 1) i =
      ofCombed n (cosetCocycle n i j) * toLast n (cosetStep i j) := by
  have hincl : ∀ a, a + 1 < n → inclusion n.le_succ (natGen n a) = natGen (n + 1) a :=
    fun a ha => by rw [natGen_of_lt (show a < n - 1 by omega), inclusion_σ, natGen_of_lt]
  rcases lt_trichotomy (i + 1) j with h | h | h
  · rw [cosetCocycle, if_pos h, cosetStep, if_neg h.ne, if_neg (show i ≠ j by omega),
      ofCombed_inr, hincl i (by omega)]
    exact (commute_toLast n h).eq.symm
  · subst h
    rw [cosetCocycle, if_neg (lt_irrefl _), dif_neg (by omega), if_neg (by omega), cosetStep,
      if_pos rfl, _root_.map_one, one_mul, ← toLast_succ n hi]
  · rcases eq_or_lt_of_le (show j ≤ i by omega) with rfl | hlt
    · rw [cosetCocycle, if_neg (by omega), dif_pos ⟨rfl, hi⟩, cosetStep, if_neg (by omega),
        if_pos rfl, ofCombed_inl, FreeGroup.lift_apply_of, lastLoop, toLast_succ n hi]
      simp [pow_two, mul_assoc]
    · rw [cosetCocycle, if_neg (by omega), dif_neg (by omega), if_pos hlt, cosetStep,
        if_neg (by omega), if_neg (by omega), ofCombed_inr, hincl (i - 1) (by omega),
        natGen_mul_toLast n (show j ≤ i - 1 by omega) (show i - 1 + 1 < n by omega)]
      congr 2
      omega

/-- Right multiplication by the generator `i` on pairs of a combed braid and a coset. -/
def cosetMove (i : Fin n) : Equiv.Perm (CombedBraid n × Fin (n + 1)) where
  toFun p := (p.1 * cosetCocycle n i p.2, Equiv.swap i.castSucc i.succ p.2)
  invFun p := (p.1 * (cosetCocycle n i (Equiv.swap i.castSucc i.succ p.2 : Fin (n + 1)))⁻¹,
    Equiv.swap i.castSucc i.succ p.2)
  left_inv p := by simp
  right_inv p := by simp

theorem swap_val (i : Fin n) (j : Fin (n + 1)) :
    (Equiv.swap i.castSucc i.succ j : ℕ) = cosetStep i j := by
  simp only [Equiv.swap_apply_def, cosetStep, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  grind

theorem cosetCocycle_above {i j : ℕ} (h : i + 1 < j) :
    cosetCocycle n i j = inr (natGen n i) := if_pos h

theorem cosetCocycle_prev (i : ℕ) : cosetCocycle n i (i + 1) = 1 := by
  simp [cosetCocycle]

theorem cosetCocycle_diag {i : ℕ} (h : i < n) :
    cosetCocycle n i i = inl (FreeGroup.of ⟨i, h⟩) := by
  simp [cosetCocycle, h]

theorem cosetCocycle_below {i j : ℕ} (h : j < i) :
    cosetCocycle n i j = inr (natGen n (i - 1)) := by
  rw [cosetCocycle, if_neg (by omega), dif_neg (by omega), if_pos h]

theorem cosetStep_of_ne {i j : ℕ} (h₁ : j ≠ i) (h₂ : j ≠ i + 1) : cosetStep i j = j := by
  rw [cosetStep, if_neg h₂.symm, if_neg h₁.symm]

theorem cosetStep_prev (i : ℕ) : cosetStep i (i + 1) = i := by simp [cosetStep]

theorem cosetStep_diag (i : ℕ) : cosetStep i i = i + 1 := by simp [cosetStep]

/-- Conjugating a free generator by a braid in the semidirect product. -/
theorem inr_mul_inl {n : ℕ} (b : BraidGroup n) (x : FreeGroup (Fin n)) :
    (inr b * inl x : CombedBraid n) = inl (loopAction b x) * inr b := by
  rw [SemidirectProduct.inl_aut]
  simp [mul_assoc]

theorem inr_commute_inl {a b : ℕ} (hb : b < n) (h₁ : b ≠ a) (h₂ : b ≠ a + 1) :
    Commute (inr (natGen n a) : CombedBraid n) (inl (FreeGroup.of ⟨b, hb⟩)) := by
  rcases lt_or_ge a (n - 1) with ha | ha
  · rw [Commute, SemiconjBy, inr_mul_inl, natGen_of_lt ha, loopAction_σ_of, artinImageInv_of_ne]
      <;> simpa [left, right, Fin.ext_iff]
  · simp [natGen, not_lt.mpr ha]

theorem cosetCocycle_far {i k j : ℕ} (hik : i + 2 ≤ k) (hk : k < n) :
    cosetStep k (cosetStep i j) = cosetStep i (cosetStep k j) ∧
      cosetCocycle n i j * cosetCocycle n k (cosetStep i j) =
        cosetCocycle n k j * cosetCocycle n i (cosetStep k j) := by
  have cs {a c : ℕ} (h : a + 2 ≤ c) : (inr (natGen n a) : CombedBraid n) * inr (natGen n c) =
      inr (natGen n c) * inr (natGen n a) := by
    rw [← _root_.map_mul, ← _root_.map_mul, (commute_natGen (Or.inl h)).eq]
  obtain h | rfl | rfl | ⟨h₁, h₂⟩ | rfl | rfl | h :
      j < i ∨ j = i ∨ j = i + 1 ∨ (i + 1 < j ∧ j < k) ∨ j = k ∨ j = k + 1 ∨ k + 1 < j := by omega
  · simp (disch := omega) only [cosetStep_of_ne, cosetCocycle_below, true_and]
    exact cs (by omega)
  · simp (disch := omega) only [cosetStep_of_ne, cosetStep_diag, cosetCocycle_diag,
      cosetCocycle_below, true_and]
    exact (inr_commute_inl n _ (by omega) (by omega)).symm
  · simp (disch := omega) only [cosetStep_of_ne, cosetStep_prev, cosetCocycle_prev,
      cosetCocycle_below, true_and, one_mul, mul_one]
  · simp (disch := omega) only [cosetStep_of_ne, cosetCocycle_below, cosetCocycle_above, true_and]
    exact cs (by omega)
  · simp (disch := omega) only [cosetStep_of_ne, cosetStep_diag, cosetCocycle_diag,
      cosetCocycle_above, true_and]
    exact inr_commute_inl n _ (by omega) (by omega)
  · simp (disch := omega) only [cosetStep_of_ne, cosetStep_prev, cosetCocycle_prev,
      cosetCocycle_above, true_and, one_mul, mul_one]
  · simp (disch := omega) only [cosetStep_of_ne, cosetCocycle_above, true_and]
    exact cs hik

theorem cosetCocycle_braid {i j : ℕ} (hi : i + 1 < n) (hj : j ≤ n) :
    cosetStep i (cosetStep (i + 1) (cosetStep i j)) =
        cosetStep (i + 1) (cosetStep i (cosetStep (i + 1) j)) ∧
      cosetCocycle n i j * cosetCocycle n (i + 1) (cosetStep i j) *
          cosetCocycle n i (cosetStep (i + 1) (cosetStep i j)) =
        cosetCocycle n (i + 1) j * cosetCocycle n i (cosetStep (i + 1) j) *
          cosetCocycle n (i + 1) (cosetStep i (cosetStep (i + 1) j)) := by
  have el : (⟨i, by omega⟩ : Fin n) = left ⟨i, by omega⟩ := rfl
  have er : (⟨i + 1, hi⟩ : Fin n) = right ⟨i, by omega⟩ := rfl
  have hσ : natGen n i = σ ⟨i, by omega⟩ := natGen_of_lt (by omega)
  obtain h | rfl | rfl | rfl | h :
      j < i ∨ j = i ∨ j = i + 1 ∨ j = i + 1 + 1 ∨ i + 1 + 1 < j := by omega
  · obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
    simp (disch := omega) only [cosetStep_of_ne, cosetCocycle_below, Nat.add_sub_cancel, true_and,
      ← _root_.map_mul, natGen_braid]
  · simp (disch := omega) only [cosetStep_of_ne, cosetStep_diag, cosetCocycle_diag,
      cosetCocycle_above, cosetCocycle_below, Nat.add_sub_cancel, true_and]
    simp only [hσ, el, er, inr_mul_inl, loopAction_σ_of, artinImageInv_left]
    simp only [mul_assoc, inr_mul_inl, loopAction_σ_of, artinImageInv_right]
    simp only [← mul_assoc, ← _root_.map_mul]
    congr 1
    simp
  · simp (disch := omega) only [cosetStep_of_ne, cosetStep_prev, cosetStep_diag, cosetCocycle_prev,
      cosetCocycle_diag, cosetCocycle_above, cosetCocycle_below, Nat.add_sub_cancel, true_and,
      one_mul, mul_one]
    simp only [hσ, el, er, inr_mul_inl, loopAction_σ_of, artinImageInv_left]
  · simp (disch := omega) only [cosetStep_of_ne, cosetStep_prev, cosetCocycle_prev,
      cosetCocycle_above, cosetCocycle_below, Nat.add_sub_cancel, true_and, one_mul, mul_one]
  · simp (disch := omega) only [cosetStep_of_ne, cosetCocycle_above, true_and, ← _root_.map_mul,
      natGen_braid]

/-- The action of braids on pairs of a combed braid and a coset, inverse to right
multiplication. -/
def cosetAction : BraidGroup (n + 1) →* Equiv.Perm (CombedBraid n × Fin (n + 1)) :=
  lift (fun i => (cosetMove n ⟨i, i.2⟩)⁻¹)
    (fun i j h => by
      rw [← mul_inv_rev, ← mul_inv_rev, inv_inj]
      refine Equiv.ext fun ⟨g, c⟩ => ?_
      have := cosetCocycle_far n (j := c) h (by omega)
      simp only [Equiv.Perm.mul_apply, cosetMove, Equiv.coe_fn_mk, Prod.ext_iff, Fin.ext_iff,
        swap_val, mul_assoc, this, and_self])
    (fun i j h => by
      simp only [← mul_inv_rev, ← mul_assoc, inv_inj]
      refine Equiv.ext fun ⟨g, c⟩ => ?_
      have := cosetCocycle_braid n (i := i) (j := c) (by omega) (by omega)
      simp only [Equiv.Perm.mul_apply, cosetMove, Equiv.coe_fn_mk, Prod.ext_iff, Fin.ext_iff,
        swap_val, ← h]
      refine ⟨?_, this.1⟩
      simpa [mul_assoc] using congrArg (g * ·) this.2)

/-- The braid of a pair of a combed braid and a coset. -/
def cosetBraid (p : CombedBraid n × Fin (n + 1)) : BraidGroup (n + 1) :=
  ofCombed n p.1 * toLast n p.2

theorem cosetAction_σ (i : Fin n) :
    cosetAction n (σ (n := n + 1) i) = (cosetMove n i)⁻¹ := lift_σ (n := n + 1) _ _ _ i

theorem cosetBraid_cosetMove (i : Fin n) (p : CombedBraid n × Fin (n + 1)) :
    cosetBraid n (cosetMove n i p) = cosetBraid n p * σ (n := n + 1) i := by
  rw [cosetBraid, cosetBraid, mul_assoc _ (toLast n p.2), ← natGen_val (n := n + 1) i,
    toLast_mul_natGen n i.2 (Nat.lt_succ_iff.mp p.2.2), cosetMove, Equiv.coe_fn_mk,
    _root_.map_mul, swap_val, mul_assoc]

theorem cosetBraid_cosetAction (g : BraidGroup (n + 1)) (p : CombedBraid n × Fin (n + 1)) :
    cosetBraid n (cosetAction n g p) = cosetBraid n p * g⁻¹ := by
  induction g using induction_on generalizing p with
  | one => simp
  | σ_mul i g ih =>
    rw [_root_.map_mul, cosetAction_σ, Equiv.Perm.mul_apply, mul_inv_rev, ← mul_assoc, ← ih,
      eq_mul_inv_iff_mul_eq, ← cosetBraid_cosetMove, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
  | inv_σ_mul i g ih =>
    rw [_root_.map_mul, _root_.map_inv, cosetAction_σ, inv_inv, Equiv.Perm.mul_apply,
      cosetBraid_cosetMove, ih, mul_inv_rev, inv_inv, mul_assoc]

theorem cosetAction_mul_left (g : BraidGroup (n + 1)) (a x : CombedBraid n) (j : Fin (n + 1)) :
    cosetAction n g (a * x, j) =
      (a * (cosetAction n g (x, j)).1, (cosetAction n g (x, j)).2) := by
  induction g using induction_on with
  | one => simp
  | σ_mul i g ih =>
    rw [_root_.map_mul, cosetAction_σ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
    simp [cosetMove, Equiv.Perm.inv_def, mul_assoc]
  | inv_σ_mul i g ih =>
    rw [_root_.map_mul, _root_.map_inv, cosetAction_σ, inv_inv, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, ih]
    simp [cosetMove, mul_assoc]

/-- The coset of the identity moved by right multiplication with `g`: the unique `(a, j)` with
`g = ofCombed a * toLast j`. -/
def coordinates (g : BraidGroup (n + 1)) : CombedBraid n × Fin (n + 1) :=
  cosetAction n g⁻¹ (1, Fin.last n)

theorem cosetBraid_coordinates (g : BraidGroup (n + 1)) :
    cosetBraid n (coordinates n g) = g := by
  rw [coordinates, cosetBraid_cosetAction, inv_inv, cosetBraid]
  simp [toLast_of_le]

theorem coordinates_mul_σ (g : BraidGroup (n + 1)) (i : Fin n) :
    coordinates n (g * σ (n := n + 1) i) = cosetMove n i (coordinates n g) := by
  rw [coordinates, mul_inv_rev, _root_.map_mul, _root_.map_inv, cosetAction_σ, inv_inv,
    Equiv.Perm.mul_apply, coordinates]

theorem coordinates_toLast (j : Fin (n + 1)) : coordinates n (toLast n j) = (1, j) := by
  obtain ⟨j, hj⟩ := j
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | h
  · simp [toLast_of_le, coordinates, Fin.last]
  · rw [toLast_succ n h, show natGen (n + 1) j = σ (n := n + 1) (⟨j, h⟩ : Fin n) from
      natGen_of_lt (show j < n + 1 - 1 from h), coordinates_mul_σ,
      coordinates_toLast ⟨j + 1, by omega⟩]
    simp only [cosetMove, Equiv.coe_fn_mk, cosetCocycle_prev, one_mul, Prod.mk.injEq, true_and,
      Fin.ext_iff, swap_val, cosetStep_prev]
termination_by n - j.1

theorem coordinates_lastLoop (k : Fin n) :
    coordinates n (lastLoop n k) = (inl (FreeGroup.of k), Fin.last n) := by
  have hg : coordinates n (toLast n (k + 1) * natGen (n + 1) k ^ 2) =
      (inl (FreeGroup.of k), ⟨k + 1, by omega⟩) := by
    rw [pow_two, ← mul_assoc, natGen_val (n := n + 1) k, coordinates_mul_σ, coordinates_mul_σ,
      coordinates_toLast n ⟨k + 1, by omega⟩]
    simp (disch := omega) only [cosetMove, Equiv.coe_fn_mk, swap_val, cosetCocycle_prev,
      cosetCocycle_diag, cosetStep_prev, cosetStep_diag, one_mul, Prod.mk.injEq, Fin.eta,
      Fin.ext_iff, and_self]
  have h := coordinates_toLast n ⟨(k : ℕ) + 1, by omega⟩
  rw [coordinates, _root_.map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq] at h
  rw [coordinates, lastLoop, mul_inv_rev, inv_inv, _root_.map_mul, Equiv.Perm.mul_apply]
  rw [coordinates] at hg
  rw [hg, ← mul_one (inl (FreeGroup.of k) : CombedBraid n), cosetAction_mul_left, ← h]

theorem coordinates_ofCombed (h : CombedBraid n) :
    coordinates n (ofCombed n h) = (h, Fin.last n) := by
  let S : Subgroup (CombedBraid n) :=
    { carrier := {h | coordinates n (ofCombed n h) = (h, Fin.last n)}
      one_mem' := by simp [coordinates]; rfl
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, coordinates, _root_.map_mul, mul_inv_rev,
          Equiv.Perm.mul_apply] at ha hb ⊢
        rw [ha, ← mul_one a, cosetAction_mul_left, hb, mul_one]
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq, coordinates, _root_.map_inv, Equiv.Perm.inv_def,
          Equiv.symm_apply_eq] at ha ⊢
        rw [Equiv.eq_symm_apply]
        rw [← mul_one a, cosetAction_mul_left, Prod.mk.injEq, mul_one] at ha
        exact Prod.ext (eq_inv_of_mul_eq_one_right ha.1.symm) ha.2.symm }
  suffices hS : S = ⊤ from (hS ▸ Subgroup.mem_top h : h ∈ S)
  rw [eq_top_iff]
  rintro x -
  rw [← SemidirectProduct.inl_left_mul_inr_right x]
  refine S.mul_mem ?_ ?_
  · induction x.left using FreeGroup.induction_on with
    | C1 => exact S.one_mem
    | of k =>
      show coordinates n (ofCombed n (inl (FreeGroup.of k))) = _
      rw [ofCombed_inl, FreeGroup.lift_apply_of, coordinates_lastLoop]
    | inv_of k ih => rw [_root_.map_inv]; exact S.inv_mem ih
    | mul a b iha ihb => rw [_root_.map_mul]; exact S.mul_mem iha ihb
  · have key : ∀ i, inr (σ i) ∈ S := fun i => by
      show coordinates n (ofCombed n (inr (σ i))) = _
      rw [ofCombed_inr, inclusion_σ, ← one_mul (σ _), coordinates_mul_σ n 1 ⟨i, by omega⟩,
        coordinates, inv_one, _root_.map_one, Equiv.Perm.one_apply]
      simp (disch := omega) only [cosetMove, Equiv.coe_fn_mk, cosetCocycle_above, natGen_val,
        one_mul, Prod.mk.injEq, true_and, Fin.ext_iff, swap_val, Fin.val_last, cosetStep_of_ne]
    induction x.right using induction_on with
    | one => rw [_root_.map_one]; exact S.one_mem
    | σ_mul i b ih => rw [_root_.map_mul]; exact S.mul_mem (key i) ih
    | inv_σ_mul i b ih =>
      rw [_root_.map_mul, _root_.map_inv]; exact S.mul_mem (S.inv_mem (key i)) ih

theorem toPerm_natGen {a : ℕ} (h : a < n) :
    toPerm (natGen (n + 1) a) = Equiv.swap ⟨a, by omega⟩ ⟨a + 1, by omega⟩ := by
  rw [natGen_of_lt (show a < n + 1 - 1 from h), toPerm_σ]
  rfl

theorem toPerm_lastLoop (k : Fin n) : toPerm (lastLoop n k) = 1 := by
  rw [lastLoop, _root_.map_mul, _root_.map_mul, _root_.map_pow, toPerm_natGen n k.2, pow_two,
    Equiv.swap_mul_self, mul_one, _root_.map_inv, mul_inv_cancel]

theorem toPerm_ofCombed_inl (x : FreeGroup (Fin n)) : toPerm (ofCombed n (inl x)) = 1 := by
  have : toPerm.comp ((ofCombed n).comp inl) = 1 := FreeGroup.ext_hom _ _ fun k => by
    simp [ofCombed_inl, toPerm_lastLoop]
  exact DFunLike.congr_fun this x

theorem toPerm_inclusion_last (b : BraidGroup n) :
    toPerm (inclusion n.le_succ b) (Fin.last n) = Fin.last n := by
  have key : ∀ i : Fin (n - 1), toPerm (inclusion n.le_succ (σ i)) (Fin.last n) = Fin.last n :=
    fun i => by
      rw [inclusion_σ, toPerm_σ, Equiv.swap_apply_of_ne_of_ne] <;>
        simp [left, right, Fin.ext_iff] <;> omega
  induction b using induction_on with
  | one => simp
  | σ_mul i b ih =>
    rw [_root_.map_mul, _root_.map_mul, Equiv.Perm.mul_apply, ih, key]
  | inv_σ_mul i b ih =>
    rw [_root_.map_mul, _root_.map_mul, Equiv.Perm.mul_apply, ih, _root_.map_inv,
      _root_.map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq, key]

theorem toPerm_inclusion_castSucc (b : BraidGroup n) (j : Fin n) :
    toPerm (inclusion n.le_succ b) j.castSucc = (toPerm b j).castSucc := by
  have key : ∀ (i : Fin (n - 1)) j, toPerm (inclusion n.le_succ (σ i)) (Fin.castSucc j) =
      (toPerm (σ i) j).castSucc := fun i j => by
    rw [inclusion_σ, toPerm_σ, toPerm_σ]
    exact (Fin.castSucc_injective n).swap_apply (left i) (right i) j
  induction b using induction_on with
  | one => simp
  | σ_mul i b ih =>
    rw [_root_.map_mul, _root_.map_mul, Equiv.Perm.mul_apply, ih, key, _root_.map_mul,
      Equiv.Perm.mul_apply]
  | inv_σ_mul i b ih =>
    rw [_root_.map_mul, _root_.map_mul, Equiv.Perm.mul_apply, ih, _root_.map_inv,
      _root_.map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq, key, _root_.map_mul,
      Equiv.Perm.mul_apply, _root_.map_inv, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]

theorem toPerm_toLast (j : Fin (n + 1)) : toPerm (toLast n j) j = Fin.last n := by
  obtain ⟨j, hj⟩ := j
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | h
  · simp [toLast_of_le, Fin.last]
  · rw [toLast_succ n h, _root_.map_mul, toPerm_natGen n h, Equiv.Perm.mul_apply,
      Equiv.swap_apply_left]
    exact toPerm_toLast ⟨j + 1, by omega⟩
termination_by n - j.1

theorem exists_ofCombed_of_fixes_last {g : BraidGroup (n + 1)}
    (hg : toPerm g (Fin.last n) = Fin.last n) : ∃ h, ofCombed n h = g := by
  have e := cosetBraid_coordinates n g
  obtain ⟨⟨a, j⟩, hc⟩ : ∃ p, coordinates n g = p := ⟨_, rfl⟩
  rw [hc] at e
  refine ⟨a, ?_⟩
  have h₁ : toPerm g j = Fin.last n := by
    rw [← e, cosetBraid, _root_.map_mul, Equiv.Perm.mul_apply, toPerm_toLast,
      ← SemidirectProduct.inl_left_mul_inr_right a, _root_.map_mul, _root_.map_mul,
      toPerm_ofCombed_inl, one_mul, ofCombed_inr, toPerm_inclusion_last]
  obtain rfl := (toPerm g).injective (h₁.trans hg.symm)
  simpa [cosetBraid, toLast_of_le] using e

end Canon.BraidGroup
