/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Truncated.Span
import Mathlib.Data.List.Perm.Basic

/-!
# The order of the nodes in words of projected currents

By the exchange relation of two lowering currents a projected current at `i` moves past one at
`j` unless `c i = t c j` for the degree `t` of the exchange.  So the truncation is spanned by the
words whose nodes come in a fixed order, and dually a vector killed by all words of raising
currents in that order is zero.

## Main definitions

* `QuantumAffine.LoopAction.HasCurrentExchange`: the exchange relation of the lowering currents.
* `QuantumAffine.LoopAction.Movable`: projected currents that may change places.

## Main statements

* `QuantumAffine.LoopAction.movable_of_exchange`.
* `QuantumAffine.LoopAction.truncSpace_eq_wordSpan`.
* `QuantumAffine.LoopAction.eq_zero_of_forall_foldl_eq_zero`.
-/

open Module Polynomial

namespace QuantumAffine

variable {K I V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {C : I → I → ℤ} {d : I → ℕ} {q : Kˣ}

namespace LoopAction

variable (A : LoopAction C d q V)

/-- The exchange relation of the modes of the lowering currents. -/
def HasCurrentExchange : Prop :=
  ∀ i j (a l : ℤ),
    A.xMinus i (a + 1) * A.xMinus j l -
        ((q ^ (-((d i : ℤ) * C i j)) : Kˣ) : K) • (A.xMinus j l * A.xMinus i (a + 1)) =
      ((q ^ (-((d i : ℤ) * C i j)) : Kˣ) : K) • (A.xMinus i a * A.xMinus j (l + 1)) -
        A.xMinus j (l + 1) * A.xMinus i a

/-- A projected current at `a` on one at `b` is a combination of the words in the other order. -/
def Movable (e : I → K[X]) (a b : I) : Prop :=
  ∀ M : Submodule K V,
    A.applied a (e a) (A.applied b (e b) M) ≤ A.applied b (e b) (A.applied a (e a) M)

/-- The exchange of two currents with polynomials. -/
theorem current_exchange (hx : A.HasCurrentExchange) {i j : I}
    (hi : ownDegree C d q i * ownDegree C d q i ≠ 1)
    (hj : ownDegree C d q j * ownDegree C d q j ≠ 1) (p r : K[X]) :
    A.current i (X * p) * A.current j r -
        ((q ^ (-((d i : ℤ) * C i j)) : Kˣ) : K) • (A.current i p * A.current j (X * r)) =
      ((q ^ (-((d i : ℤ) * C i j)) : Kˣ) : K) • (A.current j r * A.current i (X * p)) -
        A.current j (X * r) * A.current i p := by
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' =>
    simp only [mul_add, map_add, add_mul, mul_add, smul_add]
    linear_combination (norm := abel) hp + hp'
  | monomial a x =>
    induction r using Polynomial.induction_on' with
    | add r r' hr hr' =>
      simp only [mul_add, map_add, add_mul, smul_add] at hr hr' ⊢
      linear_combination (norm := abel) hr + hr'
    | monomial l y =>
      rw [← smul_X_eq_monomial, ← smul_X_eq_monomial, mul_smul_comm, mul_smul_comm, ← pow_succ',
        ← pow_succ', map_smul, map_smul, map_smul, map_smul, A.current_X_pow hi,
        A.current_X_pow hi, A.current_X_pow hj, A.current_X_pow hj]
      simp only [smul_mul_assoc, mul_smul_comm, Nat.cast_succ]
      linear_combination (norm := module) (x * y) • hx i j a l

/-- Currents at two nodes change places unless their points differ by the degree of their
exchange. -/
theorem movable_of_exchange [FiniteDimensional K V] (hx : A.HasCurrentExchange) {i j : I}
    (hi : ownDegree C d q i * ownDegree C d q i ≠ 1)
    (hj : ownDegree C d q j * ownDegree C d q j ≠ 1) {c : I → K} {e : I → K[X]}
    (hei : A.IsProjectorAt i (c i) (e i)) (hej : A.IsProjectorAt j (c j) (e j))
    (hc : c i ≠ ((q ^ (-((d i : ℤ) * C i j)) : Kˣ) : K) * c j) : A.Movable e i j := by
  intro M
  set t := ((q ^ (-((d i : ℤ) * C i j)) : Kˣ) : K)
  set S := A.applied j (e j) (A.applied i (e i) M)
  set N := finrank K (End K V)
  refine iSup_le fun p => ?_
  rintro _ ⟨w, hw, rfl⟩
  refine (iSup_le fun r => ?_ : A.applied j (e j) M ≤ S.comap (A.current i (e i * p))) hw
  rintro _ ⟨u, hu, rfl⟩
  -- the image in the quotient by the other order
  let F : K[X] → K[X] → V ⧸ S := fun p r =>
    S.mkQ (A.current i (e i * p) (A.current j (e j * r) u))
  have hrel : ∀ p r, F (X * p) r = t • F p (X * r) := by
    intro p r
    have h := LinearMap.congr_fun (A.current_exchange hx hi hj (e i * p) (e j * r)) u
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply] at h
    rw [mul_left_comm X (e i) p, mul_left_comm X (e j) r] at h
    simp only [F]
    rw [← map_smul S.mkQ]
    refine sub_eq_zero.mp ((map_sub _ _ _).symm.trans ((Submodule.Quotient.mk_eq_zero S).mpr ?_))
    rw [h]
    exact sub_mem (S.smul_mem _ (A.current_mem_applied (A.current_mem_applied hu i _ _) j _ _))
      (A.current_mem_applied (A.current_mem_applied hu i _ _) j _ _)
  have hzero : ∀ k p r, (X - Polynomial.C (c j)) ^ (N - k) ∣ r → F p r = 0 := by
    intro k
    induction k with
    | zero =>
      intro p r hr
      simp only [F, mul_comm (e j), hej.current_mul_eq_zero hr, LinearMap.zero_apply, map_zero]
    | succ k ih =>
      intro p r hr
      obtain ⟨a, b, hab⟩ : IsCoprime ((X - Polynomial.C (c i)) ^ N)
          (X - Polynomial.C (t * c j)) :=
        (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hc).isUnit).pow_left
      have h1 : F ((X - Polynomial.C (c i)) ^ N * (a * p)) r = 0 := by
        simp only [F]
        rw [mul_comm (e i), hei.current_mul_eq_zero (dvd_mul_right _ (a * p)),
          LinearMap.zero_apply, map_zero]
      have h2 : F ((X - Polynomial.C (t * c j)) * (b * p)) r = 0 := by
        have h3 := ih (b * p) ((X - Polynomial.C (c j)) * r) (by
          refine (pow_dvd_pow _ (show N - k ≤ N - (k + 1) + 1 by omega)).trans ?_
          rw [pow_succ']
          exact mul_dvd_mul_left _ hr)
        have h4 := hrel (b * p) r
        have h5 : F ((X - Polynomial.C (t * c j)) * (b * p)) r =
            t • F (b * p) ((X - Polynomial.C (c j)) * r) := by
          have hl : ∀ (x : K) y, F ((X - Polynomial.C x) * y) r = F (X * y) r - x • F y r := by
            intro x y
            simp only [F, sub_mul, mul_sub, map_sub, LinearMap.sub_apply]
            rw [← Polynomial.smul_eq_C_mul, mul_smul_comm, map_smul, LinearMap.smul_apply, map_smul]
          have hr' : F (b * p) ((X - Polynomial.C (c j)) * r) =
              F (b * p) (X * r) - c j • F (b * p) r := by
            simp only [F, sub_mul, mul_sub, map_sub, LinearMap.sub_apply]
            rw [← Polynomial.smul_eq_C_mul, mul_smul_comm, map_smul, LinearMap.smul_apply, map_smul,
              map_smul]
          rw [hl, hr', h4, smul_sub, smul_smul]
        rw [h5, h3, smul_zero]
      have hp : p = (X - Polynomial.C (c i)) ^ N * (a * p) +
          (X - Polynomial.C (t * c j)) * (b * p) := by linear_combination -p * hab
      have hadd : ∀ x y, F (x + y) r = F x r + F y r := fun x y => by
        simp only [F, mul_add, map_add, LinearMap.add_apply]
      rw [hp, hadd, h1, h2, add_zero]
  exact (Submodule.Quotient.mk_eq_zero S).mp (hzero N p r (by simp))

/-- Commuting currents change places. -/
theorem movable_of_commute {i j : I} (hi : ownDegree C d q i * ownDegree C d q i ≠ 1)
    (hj : ownDegree C d q j * ownDegree C d q j ≠ 1)
    (hc : ∀ a b, Commute (A.xMinus i a) (A.xMinus j b)) (e : I → K[X]) : A.Movable e i j := by
  intro M
  refine iSup_le fun p => ?_
  rintro _ ⟨w, hw, rfl⟩
  refine (iSup_le fun r => ?_ : A.applied j (e j) M ≤
    (A.applied j (e j) (A.applied i (e i) M)).comap (A.current i (e i * p))) hw
  rintro _ ⟨u, hu, rfl⟩
  have hcomm : Commute (A.current i (e i * p)) (A.current j (e j * r)) := by
    rw [A.current_apply hi, A.current_apply hj, Polynomial.sum_def, Polynomial.sum_def]
    exact Commute.sum_left _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ =>
      ((hc a b).smul_left _).smul_right _
  show A.current i (e i * p) (A.current j (e j * r) u) ∈ A.applied j (e j) (A.applied i (e i) M)
  rw [← Module.End.mul_apply, hcomm.eq, Module.End.mul_apply]
  exact A.current_mem_applied (A.current_mem_applied hu i _ _) j _ _

variable [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
/-- Words in other orders are combinations of those in an order behind whose later nodes the
earlier ones may move. -/
theorem wordSpan_le_of_perm {e : I → K[X]} {v : V} : ∀ {l l₀ : List I}, l.Perm l₀ →
    l₀.Pairwise (fun b a => a = b ∨ A.Movable e a b) → A.wordSpan e v l ≤ A.wordSpan e v l₀
  | [], l₀, hl, _ => by rw [hl.symm.eq_nil]
  | a :: l, l₀, hl, h => by
    obtain ⟨u, w, rfl⟩ := List.append_of_mem (hl.subset List.mem_cons_self)
    have hl' : l.Perm (u ++ w) := (List.perm_cons a).mp (hl.trans List.perm_middle)
    have hmove : ∀ u : List I, (∀ b ∈ u, a = b ∨ A.Movable e a b) →
        A.applied a (e a) (A.wordSpan e v (u ++ w)) ≤ A.wordSpan e v (u ++ a :: w) := by
      intro u
      induction u with
      | nil => exact fun _ => le_rfl
      | cons b u ih =>
        intro hu
        rw [List.forall_mem_cons] at hu
        refine le_trans ?_ (A.applied_mono (ih hu.2) b (e b))
        rcases hu.1 with rfl | hm
        · exact le_rfl
        · exact hm _
    refine le_trans (A.applied_mono (wordSpan_le_of_perm hl'
      (h.sublist (List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self _ _))))
      a (e a)) (hmove u fun b hb => ?_)
    exact (List.pairwise_append.mp h).2.2 b hb a List.mem_cons_self

variable [IsAlgClosed K] [FiniteDimensional K V]
  {m : I × Kˣ →₀ ℤ} {c : I → Kˣ} {v : V}
  (hdiag : ∀ i, C i i = 2) (hoff : ∀ i j, i ≠ j → C i j ≤ 0) (hd : ∀ i, 0 < d i)
  (hq : ¬ IsOfFinOrder q) (hinj : Function.Injective (rootSum C d q))
  (hv : ∀ x, A.cartan x v = monomialEigen d q m x • v) (htop : ⨆ k, A.layer v k = ⊤)
include hdiag hoff hd hq hinj hv htop

/-- **The truncation is spanned by the words in one order.** -/
theorem truncSpace_eq_wordSpan {e : I → K[X]} (he : ∀ i, A.IsProjectorAt i (c i) (e i))
    {l₀ : List I} (hl₀ : l₀.Pairwise fun b a => a = b ∨ A.Movable e a b) :
    A.truncSpace m c (fun i => l₀.count i) = A.wordSpan e v l₀ :=
  le_antisymm ((A.truncSpace_le_iSup_wordSpan hdiag hoff hd hq hinj he hv htop _).trans
      (iSup₂_le fun _ hl =>
        A.wordSpan_le_of_perm (List.perm_iff_count.mpr fun i => congrFun hl i) hl₀))
    (A.wordSpan_le_truncSpace hdiag hoff hd hq hv he l₀)

/-- **A vector of the truncation killed by the words of raising currents in one order is zero.** -/
theorem eq_zero_of_forall_foldl_eq_zero (hsh : ShortStrings C d) (hne : v ≠ 0) (hs : A.IsSimple)
    {e : I → K[X]} (he : ∀ i, A.swap.IsProjectorAt i (c i) (e i)) : ∀ {l : List I},
    l.Pairwise (fun b a => a = b ∨ A.swap.Movable e b a) → ∀ {u : V},
    u ∈ A.truncSpace m c (fun i => l.count i) →
    (∀ ps : List K[X], ps.length = l.length →
      (l.zip ps).foldl (fun w y => A.swap.current y.1 (e y.1 * y.2) w) u = 0) → u = 0
  | [], _, u, _, h => h [] rfl
  | b :: l, hl, u, hu, h => by
    rw [List.pairwise_cons] at hl
    -- the first letter vanishes
    have hb : ∀ p, A.swap.current b (e b * p) u = 0 := fun p => by
      refine eq_zero_of_forall_foldl_eq_zero hsh hne hs he hl.2 ?_ fun ps hps => ?_
      · exact (A.swap_current_eq hdiag hoff hd hq hinj hsh hv htop (he b) hu _).2.2 _ (count_cons_eq b l)
      · exact h (p :: ps) (by simp [hps])
    refine A.eq_zero_of_forall_raising_eq_zero hdiag hoff hd hq hinj hsh hv hne hs htop he ?_ hu
      fun a p => ?_
    · exact fun h0 => by simpa using congrFun h0 b
    rcases eq_or_ne a b with rfl | hab
    · exact hb p
    by_cases hal : a ∈ l
    swap
    · refine (A.swap_current_eq hdiag hoff hd hq hinj hsh hv htop (he a) hu _).2.1 ?_
      simp [List.count_eq_zero.mpr hal, Ne.symm hab]
    refine eq_zero_of_forall_foldl_eq_zero (l := b :: l.erase a) hsh hne hs he
      (List.pairwise_cons.mpr ⟨fun x hx => hl.1 x (List.mem_of_mem_erase hx),
        hl.2.sublist List.erase_sublist⟩) ?_ fun ps hps => ?_
    · refine (A.swap_current_eq hdiag hoff hd hq hinj hsh hv htop (he a) hu _).2.2 _ ?_
      rw [← count_cons_eq a (b :: l.erase a)]
      funext i
      exact ((List.perm_cons b).mpr (List.perm_cons_erase hal) |>.trans
        (List.Perm.swap a b _)).count_eq i
    · rcases ps with - | ⟨r, ps⟩
      · simp at hps
      have hkill : A.swap.current b (e b * r) (A.swap.current a (e a * p) u) = 0 := by
        have hbot : A.swap.applied b (e b) (Submodule.span K {u}) = ⊥ :=
          eq_bot_iff.mpr (iSup_le fun p => by
            rintro _ ⟨x, hx, rfl⟩
            obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
            simp [hb])
        have h1 := ((hl.1 a hal).resolve_left hab) _ (A.swap.current_mem_applied
          (A.swap.current_mem_applied (Submodule.mem_span_singleton_self u) a (e a) p) b (e b) r)
        rw [hbot, show A.swap.applied a (e a) (⊥ : Submodule K V) = ⊥ by simp [applied]] at h1
        exact (Submodule.mem_bot K).mp h1
      rw [List.zip_cons_cons, List.foldl_cons, hkill]
      have hzero : ∀ L : List (I × K[X]),
          L.foldl (fun w y => A.swap.current y.1 (e y.1 * y.2) w) (0 : V) = 0 := by
        intro L
        induction L with
        | nil => rfl
        | cons y L ih => simpa using ih
      exact hzero _
  termination_by l => l.length
  decreasing_by
    · simp
    · simp [List.length_erase_of_mem hal]
      have := List.length_pos_of_mem hal
      omega

end LoopAction

end QuantumAffine
