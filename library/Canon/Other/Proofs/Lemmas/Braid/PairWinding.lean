import Canon.Other.Proofs.Lemmas.Analysis.SmoothLog
import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.GeometricStrands
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.Group

/-!
# The winding of two strands about one another

Each letter turns the two strands that it moves by half a turn. The braid group acts on ordered
pairs of positions with a counter of half turns, pure braids by translations of the counters; so a
product of commutators of pure braids turns no two strands, and the difference of any two strands
of such a word has a smooth argument that returns to its first value.
-/

noncomputable section

open scoped ContDiff
open Real (smoothTransition)

namespace Canon.BraidGroup

variable {n : ℕ}

/-- One when the letter exchanges the two positions, zero otherwise. -/
def halfTurn (i : Fin (n - 1)) (a b : Fin n) : ℤ :=
  if a = left i ∧ b = right i ∨ a = right i ∧ b = left i then 1 else 0

lemma halfTurn_swap (i : Fin (n - 1)) (a b : Fin n) :
    halfTurn i (Equiv.swap (left i) (right i) a) (Equiv.swap (left i) (right i) b) =
      halfTurn i a b := by
  simp only [halfTurn, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, Equiv.swap_apply_right]
  exact if_congr or_comm rfl rfl

/-- The action of a letter on pairs of positions with a counter of half turns. -/
def pairTurnAut (i : Fin (n - 1)) : Equiv.Perm (Fin n × Fin n × ℤ) where
  toFun x := (Equiv.swap (left i) (right i) x.1, Equiv.swap (left i) (right i) x.2.1,
    x.2.2 + halfTurn i x.1 x.2.1)
  invFun x := (Equiv.swap (left i) (right i) x.1, Equiv.swap (left i) (right i) x.2.1,
    x.2.2 - halfTurn i x.1 x.2.1)
  left_inv := fun ⟨a, b, k⟩ => by simp [halfTurn_swap]
  right_inv := fun ⟨a, b, k⟩ => by simp [halfTurn_swap]

/-- The action of the braid group on pairs of positions with a counter of half turns. -/
def pairTurn : BraidGroup n →* Equiv.Perm (Fin n × Fin n × ℤ) :=
  lift pairTurnAut
    (fun i j h => by
      refine Equiv.ext fun ⟨a, b, k⟩ => ?_
      simp only [Equiv.Perm.mul_apply, pairTurnAut, Equiv.coe_fn_mk, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;>
        simp [halfTurn, Equiv.swap_apply_def, left, right, Fin.ext_iff] <;> grind)
    (fun i j h => by
      have hj : left j = right i := by ext; simp [left, right, h]
      have e₁ : left i ≠ right i := by simp [left, right, Fin.ext_iff]
      have e₂ : left i ≠ right j := by simp [left, right, Fin.ext_iff]; omega
      have e₃ : right i ≠ right j := by simp [right, Fin.ext_iff]; omega
      refine Equiv.ext fun ⟨a, b, k⟩ => ?_
      have four : ∀ c, c = left i ∨ c = right i ∨ c = right j ∨
          c ≠ left i ∧ c ≠ right i ∧ c ≠ right j := fun c => by tauto
      rcases four a with rfl | rfl | rfl | ⟨a₁, a₂, a₃⟩ <;>
        rcases four b with rfl | rfl | rfl | ⟨b₁, b₂, b₃⟩ <;>
        simp [pairTurnAut, halfTurn, e₁.symm, e₂.symm, e₃.symm, Equiv.swap_apply_of_ne_of_ne, *])

@[simp]
lemma pairTurn_σ (i : Fin (n - 1)) : pairTurn (σ i) = pairTurnAut i := lift_σ _ _ _ i

lemma pairTurn_apply (β : BraidGroup n) : ∀ a b k, pairTurn β (a, b, k) =
    (toPerm β a, toPerm β b, k + (pairTurn β (a, b, 0)).2.2) := by
  induction β using BraidGroup.induction_on with
  | one => simp
  | σ_mul i β ih =>
    intro a b k
    have h1 : (pairTurn β (a, b, 0)).1 = toPerm β a := congrArg Prod.fst (ih a b 0)
    have h2 : (pairTurn β (a, b, 0)).2.1 = toPerm β b := congrArg (·.2.1) (ih a b 0)
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, pairTurn_σ, ih a b k]
    simp [pairTurnAut, h1, h2, add_assoc]
  | inv_σ_mul i β ih =>
    intro a b k
    have h1 : (pairTurn β (a, b, 0)).1 = toPerm β a := congrArg Prod.fst (ih a b 0)
    have h2 : (pairTurn β (a, b, 0)).2.1 = toPerm β b := congrArg (·.2.1) (ih a b 0)
    rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, pairTurn_σ,
      ih a b k]
    simp [pairTurnAut, h1, h2, Equiv.Perm.inv_def, add_sub_assoc]

/-- Commutators of pure braids turn no pair of strands. -/
lemma pairTurn_eq_one {k : ℕ} (hk : 1 ≤ k) {β : pureBraidGroup n}
    (h : β ∈ (⊤ : Subgroup (pureBraidGroup n)).lowerCentralSeries k) :
    pairTurn (β : BraidGroup n) = 1 := by
  set f := (pairTurn (n := n)).comp (pureBraidGroup n).subtype with hf
  have hker : (⊤ : Subgroup (pureBraidGroup n)).lowerCentralSeries 1 ≤ f.ker := by
    refine Subgroup.commutator_le.2 fun x _ y _ => ?_
    rw [MonoidHom.mem_ker, map_commutatorElement]
    refine commutatorElement_eq_one_iff_mul_comm.2 (Equiv.ext fun ⟨a, b, c⟩ => ?_)
    have hx : toPerm (x : BraidGroup n) = 1 := x.2
    have hy : toPerm (y : BraidGroup n) = 1 := y.2
    have e1 : ∀ a b c, f x (a, b, c) = (a, b, c + (f x (a, b, 0)).2.2) := fun a b c =>
      (pairTurn_apply (x : BraidGroup n) a b c).trans (by rw [hx]; rfl)
    have e2 : ∀ a b c, f y (a, b, c) = (a, b, c + (f y (a, b, 0)).2.2) := fun a b c =>
      (pairTurn_apply (y : BraidGroup n) a b c).trans (by rw [hy]; rfl)
    simp only [Equiv.Perm.mul_apply]
    rw [e2 a b c, e1 a b (c + _), e1 a b c, e2 a b (c + _)]
    simp only [Prod.mk.injEq, true_and]
    ring
  exact hker (Subgroup.lowerCentralSeries_antitone _ hk h)

end Canon.BraidGroup

namespace Canon.BraidWord

open BraidGroup Complex

variable {n : ℕ}

/-- The difference of two strands of a word at depth `u`, as a complex number. -/
def strandDiff (w : BraidWord n) (p q : Fin n) (u : ℝ) : ℂ :=
  ⟨strandX w p u - strandX w q u, strandY w p u - strandY w q u⟩

lemma strandDiff_ne_zero (w : BraidWord n) {p q : Fin n} (h : p ≠ q) (u : ℝ) :
    strandDiff w p q u ≠ 0 := fun h0 =>
  h (strandXY_injective w (sub_eq_zero.1 (congrArg Complex.re h0))
    (sub_eq_zero.1 (congrArg Complex.im h0)))

lemma continuous_strandDiff (w : BraidWord n) (p q : Fin n) : Continuous (strandDiff w p q) := by
  have hX : ∀ (v : BraidWord n) p, Continuous (strandX v p) ∧ Continuous (strandY v p) := by
    intro v
    induction v with
    | nil => exact fun p => ⟨continuous_const, continuous_const⟩
    | cons l v ih =>
      intro p
      have hs : Continuous fun u : ℝ => smoothTransition u := smoothTransition.continuous
      have hb : Continuous layerBump := by unfold layerBump; fun_prop
      exact ⟨(((ih _).1.comp (continuous_id.sub continuous_const)).add
          (continuous_const.mul (continuous_const.sub hs))),
        (((ih _).2.comp (continuous_id.sub continuous_const)).add
            (continuous_const.mul (hb.div_const 2)))⟩
  unfold strandDiff
  simp only [Complex.mk_eq_add_mul_I]
  exact (continuous_ofReal.comp ((hX w p).1.sub (hX w q).1)).add
    ((continuous_ofReal.comp ((hX w p).2.sub (hX w q).2)).mul continuous_const)

/-- A continuous logarithm of the difference of two strands, with the half turns read off the
action on pairs. -/
lemma exists_log_strandDiff (w : BraidWord n) : ∀ {p q : Fin n}, p ≠ q → ∃ L : ℝ → ℂ,
    Continuous L ∧ (∀ u, exp (L u) = strandDiff w p q u) ∧ ∀ k : ℤ,
      (L w.length).im - (L 0).im =
        Real.pi * ((((pairTurn (ofWord w))⁻¹ (p, q, k)).2.2 - k : ℤ) : ℝ) := by
  induction w with
  | nil =>
    intro p q h
    refine ⟨fun _ => log (strandDiff [] p q 0), continuous_const, fun u => ?_, fun k => ?_⟩
    · rw [exp_log (strandDiff_ne_zero _ h 0)]
      simp [strandDiff, strandX, strandY]
    · simp [ofWord]
  | cons l w ih =>
    intro p q h
    set τ := Equiv.swap (BraidGroup.left l.1) (BraidGroup.right l.1) with hτ
    obtain ⟨L, hLc, hLe, hLk⟩ := ih (τ.injective.ne h)
    have hlr : BraidGroup.left l.1 ≠ BraidGroup.right l.1 := by
      simp [BraidGroup.left, BraidGroup.right, Fin.ext_iff]
    have hval : ((BraidGroup.right l.1 : Fin n) : ℕ) = (BraidGroup.left l.1 : Fin n) + 1 := rfl
    have hd : ∀ u ≤ (1 : ℝ), strandDiff (l :: w) p q u =
        ⟨((τ p : ℕ) : ℝ) - (τ q : ℕ) + (((p : ℕ) : ℝ) - (τ p : ℕ) - ((q : ℕ) - (τ q : ℕ))) *
            (1 - smoothTransition u),
          ((if p = BraidGroup.left l.1 then (if l.2 then 1 else -1)
            else if p = BraidGroup.right l.1 then (if l.2 then -1 else 1) else 0) -
          (if q = BraidGroup.left l.1 then (if l.2 then 1 else -1)
            else if q = BraidGroup.right l.1 then (if l.2 then -1 else 1) else 0)) *
            (layerBump u / 2)⟩ := by
      intro u hu
      have h1 : u - 1 ≤ 0 := by linarith
      apply Complex.ext
      · simp only [strandDiff, strandX, ← hτ, strandX_above w _ h1]
        ring
      · simp only [strandDiff, strandY, ← hτ, strandY_above w _ h1]
        ring
    -- a half-plane that holds the difference in the first layer, and the turn there
    obtain ⟨c, hc0, hslit, hturn⟩ : ∃ c : ℂ, c ≠ 0 ∧
        (∀ u ≤ (1 : ℝ), c * strandDiff (l :: w) p q u ∈ slitPlane) ∧
        (log (c * strandDiff (l :: w) p q 1)).im - (log (c * strandDiff (l :: w) p q 0)).im =
          Real.pi * (((if l.2 then -1 else 1) * halfTurn l.1 p q : ℤ) : ℝ) := by
      by_cases hpair : p = BraidGroup.left l.1 ∧ q = BraidGroup.right l.1 ∨
          p = BraidGroup.right l.1 ∧ q = BraidGroup.left l.1
      · have hb0 : layerBump 0 = 0 := layerBump_outside (Or.inl le_rfl)
        have hb1 : layerBump 1 = 0 := layerBump_outside (Or.inr le_rfl)
        refine ⟨if (p = BraidGroup.left l.1) = (l.2 = true) then -I else I, by
          split_ifs <;> simp, fun u hu => ?_, ?_⟩
        · rw [hd u hu, mem_slitPlane_iff]
          by_cases hu0 : u ≤ 0
          · refine Or.inr ?_
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hb : l.2 <;>
              simp [hτ, hlr.symm, hval, smoothTransition.zero_of_nonpos hu0]
          · rcases eq_or_lt_of_le hu with rfl | hu1
            · refine Or.inr ?_
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hb : l.2 <;>
                simp [hτ, hlr.symm, hval, smoothTransition.one_of_one_le le_rfl]
            · refine Or.inl ?_
              have := layerBump_pos (not_le.1 hu0) hu1
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hb : l.2 <;>
                simp [hlr.symm] <;> linarith
        · rw [hd 1 le_rfl, hd 0 zero_le_one, halfTurn, if_pos hpair]
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hb : l.2 <;>
            simp [hτ, hlr.symm, hval, hb0, hb1, Complex.log_im, Complex.mk_eq_add_mul_I,
              Complex.arg_neg_I, Complex.arg_I, smoothTransition.zero_of_nonpos le_rfl,
              smoothTransition.one_of_one_le le_rfl] <;> ring
      · have hsign : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
            0 < ((if (q : ℕ) < p then 1 else -1 : ℝ)) * (((τ p : ℕ) : ℝ) - (τ q : ℕ) +
              (((p : ℕ) : ℝ) - (τ p : ℕ) - ((q : ℕ) - (τ q : ℕ))) * s) := by
          intro s h0 h1
          have key : ((q : ℕ) < p → (τ q : ℕ) < (τ p : ℕ)) ∧
              ((p : ℕ) < q → (τ p : ℕ) < (τ q : ℕ)) := by
            simp only [hτ, Equiv.swap_apply_def, Fin.ext_iff] at hpair ⊢
            refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> split_ifs <;> grind
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hlt
          · have a : ((p : ℕ) : ℝ) + 1 ≤ (q : ℕ) := by exact_mod_cast hlt
            have b : ((τ p : ℕ) : ℝ) + 1 ≤ (τ q : ℕ) := by exact_mod_cast key.2 hlt
            rw [if_neg (by omega)]
            nlinarith
          · have a : ((q : ℕ) : ℝ) + 1 ≤ (p : ℕ) := by exact_mod_cast hlt
            have b : ((τ q : ℕ) : ℝ) + 1 ≤ (τ p : ℕ) := by exact_mod_cast key.1 hlt
            rw [if_pos hlt]
            nlinarith
        refine ⟨((if (q : ℕ) < p then 1 else -1 : ℝ) : ℂ), by split_ifs <;> simp, fun u hu => ?_,
          ?_⟩
        · rw [hd u hu, mem_slitPlane_iff]
          refine Or.inl ?_
          simpa using hsign (1 - smoothTransition u) (by linarith [smoothTransition.le_one u])
            (by linarith [smoothTransition.nonneg u])
        · have a1 := hsign 0 le_rfl zero_le_one
          have a0 := hsign 1 zero_le_one le_rfl
          rw [hd 1 le_rfl, hd 0 zero_le_one, halfTurn, if_neg hpair]
          simp only [layerBump_outside (Or.inl le_rfl), layerBump_outside (Or.inr le_rfl),
            mul_zero, smoothTransition.zero_of_nonpos le_rfl,
            smoothTransition.one_of_one_le le_rfl, sub_zero, sub_self, Complex.log_im,
            Int.cast_zero]
          rw [Complex.arg_eq_zero_iff.2 ⟨by simpa using a1.le, by simp⟩,
            Complex.arg_eq_zero_iff.2 ⟨by simpa using a0.le, by simp⟩]
          simp
    set L₁ : ℝ → ℂ := fun u => log (c * strandDiff (l :: w) p q (min u 1)) - log c with hL₁
    have hL₁c : Continuous L₁ :=
      (continuous_iff_continuousAt.2 fun u => ((continuous_const.mul
        ((continuous_strandDiff _ p q).comp (continuous_id.min continuous_const))).continuousAt.clog
          (hslit _ (min_le_right u 1)))).sub continuous_const
    have hL₁e : ∀ u ≤ (1 : ℝ), exp (L₁ u) = strandDiff (l :: w) p q u := fun u hu => by
      simp only [hL₁, min_eq_left hu]
      rw [exp_sub, exp_log (mul_ne_zero hc0 (strandDiff_ne_zero _ h u)), exp_log hc0,
        mul_div_cancel_left₀ _ hc0]
    have hnext : ∀ u, 1 ≤ u → strandDiff (l :: w) p q u = strandDiff w (τ p) (τ q) (u - 1) :=
      fun u hu => by
        simp [strandDiff, strandX, strandY, ← hτ, smoothTransition.one_of_one_le hu,
          layerBump_outside (Or.inr hu)]
    set d := L₁ 1 - L 0 with hdd
    have hexp : exp d = 1 := by
      rw [hdd, exp_sub, hL₁e 1 le_rfl, hnext 1 le_rfl, sub_self, hLe,
        div_self (strandDiff_ne_zero _ (τ.injective.ne h) 0)]
    refine ⟨fun u => if u ≤ 1 then L₁ u else L (u - 1) + d, ?_, fun u => ?_, fun k => ?_⟩
    · refine hL₁c.if_le ((hLc.comp (continuous_id.sub continuous_const)).add continuous_const)
        continuous_id continuous_const fun u hu => ?_
      subst hu
      simp [hdd]
    · simp only
      split_ifs with hu
      · exact hL₁e u hu
      · rw [exp_add, hexp, mul_one, hLe, hnext u (not_le.1 hu).le]
    · have hlen : ((l :: w).length : ℝ) = w.length + 1 := by simp
      have hend : (if ((l :: w).length : ℝ) ≤ 1 then L₁ (l :: w).length
          else L (((l :: w).length : ℝ) - 1) + d) = L w.length + d := by
        rw [hlen, add_sub_cancel_right]
        split_ifs with hle
        · have : (w.length : ℝ) = 0 := le_antisymm (by linarith) (Nat.cast_nonneg _)
          simp [this, hdd]
        · rfl
      simp only [hend, if_pos (zero_le_one (α := ℝ))]
      have hstep : (pairTurn (ofWord (l :: w)))⁻¹ (p, q, k) = (pairTurn (ofWord w))⁻¹
          (τ p, τ q, k + (if l.2 then -1 else 1) * halfTurn l.1 p q) := by
        obtain ⟨i, b⟩ := l
        have e : ofWord ((i, b) :: w) = cond b (σ i) (σ i)⁻¹ * ofWord w := by
          cases b <;> simp [ofWord]
        rw [e, map_mul, mul_inv_rev, Equiv.Perm.mul_apply]
        cases b
        · simp [pairTurnAut, Equiv.Perm.inv_def, hτ]
        · simp [pairTurnAut, Equiv.Perm.inv_def, hτ]
          ring
      rw [hstep]
      have := hLk (k + (if l.2 then -1 else 1) * halfTurn l.1 p q)
      simp only [hL₁, hdd, add_im, sub_im, min_self, min_eq_left (zero_le_one (α := ℝ))]
        at this hturn ⊢
      push_cast at this hturn ⊢
      linarith

end Canon.BraidWord
