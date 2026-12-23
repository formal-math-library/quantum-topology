import Canon.Other.Proofs.Lemmas.Combinatorics.InvolutionPair
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Paths and cycles of two involutions

A fixed-point-free involution pairs the two ends of each segment, and a second involution glues
ends, leaving some free. The segments then form paths between free ends and cycles: each segment
lies, in one direction, on exactly one of finitely many chosen sequences.

## Main results

* `Canon.InvolutionPair.exists_paths_and_cycles`
-/

open Function Equiv

namespace Canon.InvolutionPair

variable {X : Type*} {a b : X → X} (ha : a.Involutive) (hb : b.Involutive)

/-- The second involution carries cycles of the composite to cycles. -/
private theorem sameCycle_map [Finite X] {x y : X} (h : (composite ha hb).SameCycle x y) :
    (composite ha hb).SameCycle (b x) (b y) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  exact Perm.SameCycle.symm ⟨(n : ℤ), by rw [zpow_natCast, apply_composite_pow]⟩

include ha hb in
/-- The two sequences on one orbit of `a ∘ b` and `b`: a path between free ends or a cycle. -/
private theorem exists_orbit_sequence [Finite X] (hb' : ∀ x, b x ≠ x) (x₀ : X) :
    ∃ (L : ℕ) (x : X), 0 < L ∧
      ((composite ha hb).SameCycle x₀ x ∨ (composite ha hb).SameCycle x₀ (b x)) ∧
      (∀ y, (composite ha hb).SameCycle x y ∨ (composite ha hb).SameCycle x (b y) →
        ∃! p : Fin L × Bool, cond p.2 (b ((composite ha hb ^ (p.1 : ℕ)) x))
          ((composite ha hb ^ (p.1 : ℕ)) x) = y) ∧
      (a x = x ∧ a (b ((composite ha hb ^ (L - 1)) x)) = b ((composite ha hb ^ (L - 1)) x) ∨
        (composite ha hb ^ L) x = x) := by
  classical
  set φ := composite ha hb
  have hflip := fun u v h => sameCycle_map ha hb (x := u) (y := v) h
  by_cases hfree : ∃ x, (φ.SameCycle x₀ x ∨ φ.SameCycle x₀ (b x)) ∧ a x = x
  · -- a free end: half of its cycle is a path
    obtain ⟨x, hx, hax⟩ := hfree
    set p := minimalPeriod φ x
    have hp : 0 < p := minimalPeriod_pos_of_mem_periodicPts
      (φ.injective.mem_periodicPts x)
    have hiter : ∀ n, (φ ^ n) x = φ^[n] x := fun n => by rw [Perm.coe_pow]
    have hinj : ∀ i < p, ∀ j < p, (φ ^ i) x = (φ ^ j) x → i = j := fun i hi j hj h => by
      rw [hiter, hiter] at h
      exact (iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).1 h
    have hper : (φ ^ p) x = x := by rw [hiter]; exact isPeriodicPt_minimalPeriod φ x
    have hbx : (φ ^ (p - 1)) x = b x := φ.injective <| by
      rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hp, hper,
        composite_apply, hb x, hax]
    have hback : ∀ i < p, b ((φ ^ i) x) = (φ ^ (p - 1 - i)) x := fun i hi =>
      (φ ^ i).injective <| by
        rw [apply_composite_pow, ← Perm.mul_apply, ← pow_add,
          show i + (p - 1 - i) = p - 1 by omega, hbx]
    have heven : p = 2 * (p / 2) := by
      rcases Nat.even_or_odd' p with ⟨m, e | e⟩
      · omega
      · refine absurd ((hback m (by omega)).trans ?_) (hb' _)
        rw [show p - 1 - m = m by omega]
    refine ⟨p / 2, x, by omega, hx, fun y hy => ?_, .inl ⟨hax, ?_⟩⟩
    · obtain ⟨n, hn, hny⟩ : ∃ n < p, (φ ^ n) x = y := by
        obtain ⟨n, hn⟩ : ∃ n, (φ ^ n) x = y := by
          rcases hy with hy | hy
          · exact hy.exists_nat_pow_eq
          · have h := (Perm.SameCycle.trans ⟨((p - 1 : ℕ) : ℤ), by rw [zpow_natCast, hbx]⟩
              (hflip _ _ hy) : φ.SameCycle x (b (b y)))
            rw [hb y] at h
            exact h.exists_nat_pow_eq
        exact ⟨n % p, Nat.mod_lt _ hp, by
          rw [hiter, iterate_mod_minimalPeriod_eq, ← hiter, hn]⟩
      have hval : ∀ q : Fin (p / 2) × Bool,
          cond q.2 (b ((φ ^ (q.1 : ℕ)) x)) ((φ ^ (q.1 : ℕ)) x) =
            (φ ^ (cond q.2 (p - 1 - q.1) (q.1 : ℕ))) x := by
        rintro ⟨i, _ | _⟩
        exacts [rfl, hback i (by omega)]
      by_cases hn2 : n < p / 2
      · refine ⟨(⟨n, hn2⟩, false), hny, ?_⟩
        rintro ⟨i, _ | _⟩ hq
        · rw [hval] at hq
          obtain rfl : (i : ℕ) = n := hinj _ (by omega) _ hn (hq.trans hny.symm)
          rfl
        · rw [hval] at hq
          have : p - 1 - (i : ℕ) = n := hinj _ (by omega) _ hn (hq.trans hny.symm)
          omega
      · refine ⟨(⟨p - 1 - n, by omega⟩, true), ?_, ?_⟩
        · show b ((φ ^ (p - 1 - n)) x) = y
          rw [hback _ (by omega), show p - 1 - (p - 1 - n) = n by omega, hny]
        rintro ⟨i, _ | _⟩ hq
        · rw [hval] at hq
          have : (i : ℕ) = n := hinj _ (by omega) _ hn (hq.trans hny.symm)
          omega
        · rw [hval] at hq
          have : p - 1 - (i : ℕ) = n := hinj _ (by omega) _ hn (hq.trans hny.symm)
          exact Prod.ext (Fin.ext (by simp only; omega)) rfl
    · have h1 : b ((φ ^ (p / 2 - 1)) x) = φ ((φ ^ (p / 2 - 1)) x) := by
        rw [← Perm.mul_apply, ← pow_succ', hback _ (by omega),
          show p - 1 - (p / 2 - 1) = p / 2 - 1 + 1 by omega]
      exact ((composite_apply ha hb _).symm.trans h1.symm)
  · -- no free end: the two directions of a cycle are different cycles
    push Not at hfree
    set p := minimalPeriod φ x₀
    have hp : 0 < p := minimalPeriod_pos_of_mem_periodicPts (φ.injective.mem_periodicPts x₀)
    have hiter : ∀ n, (φ ^ n) x₀ = φ^[n] x₀ := fun n => by rw [Perm.coe_pow]
    have hmem : ∀ n, φ.SameCycle x₀ ((φ ^ n) x₀) := fun n => ⟨(n : ℤ), by rw [zpow_natCast]⟩
    have hnot : ¬φ.SameCycle x₀ (b x₀) := by
      intro h
      obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · refine hb' ((φ ^ m) x₀) ((φ ^ m).injective ?_)
        rw [apply_composite_pow, ← Perm.mul_apply, ← pow_add, ← two_mul, hn]
      · have e : b ((φ ^ m) x₀) = φ ((φ ^ m) x₀) := (φ ^ m).injective <| by
          rw [apply_composite_pow, ← Perm.mul_apply, ← Perm.mul_apply, ← pow_succ, ← pow_add,
            show m + 1 + m = 2 * m + 1 by omega, hn]
        exact hfree _ (.inr (by rw [hb]; exact hmem m)) (e.trans (composite_apply ha hb _)).symm
    refine ⟨p, x₀, hp, .inl (Perm.SameCycle.refl _ _), fun y hy => ?_,
      .inr (by rw [hiter]; exact isPeriodicPt_minimalPeriod φ x₀)⟩
    have hidx : ∀ z, φ.SameCycle x₀ z → ∃ i : Fin p, (φ ^ (i : ℕ)) x₀ = z := fun z hz => by
      obtain ⟨n, hn⟩ := hz.exists_nat_pow_eq
      exact ⟨⟨n % p, Nat.mod_lt _ hp⟩, by
        rw [hiter, iterate_mod_minimalPeriod_eq, ← hiter, hn]⟩
    have hinj : ∀ i j : Fin p, (φ ^ (i : ℕ)) x₀ = (φ ^ (j : ℕ)) x₀ → i = j := fun i j h => by
      rw [hiter, hiter] at h
      exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod i.2 j.2).1 h)
    have hsep : ∀ i j : Fin p, (φ ^ (i : ℕ)) x₀ ≠ b ((φ ^ (j : ℕ)) x₀) := fun i j h =>
      hnot ((hmem i).trans (h ▸ (hflip _ _ (hmem j)).symm))
    rcases hy with hy | hy
    · obtain ⟨i, hi⟩ := hidx y hy
      refine ⟨(i, false), hi, ?_⟩
      rintro ⟨j, _ | _⟩ hq
      · rw [hinj j i (hq.trans hi.symm)]
      · exact absurd (hi.trans hq.symm) (hsep i j)
    · obtain ⟨i, hi⟩ := hidx (b y) hy
      refine ⟨(i, true), (congrArg b hi).trans (hb y), ?_⟩
      rintro ⟨j, _ | _⟩ hq
      · exact absurd (hq.trans ((congrArg b hi).trans (hb y)).symm) (hsep j i)
      · rw [hinj j i (hb.injective (hq.trans ((congrArg b hi).trans (hb y)).symm))]

include ha hb in
/-- The segments of a fixed-point-free involution, glued by an involution, form finitely many
sequences, each a path between free ends or a cycle, through which every segment runs once. -/
theorem exists_paths_and_cycles [Finite X] (hb' : ∀ x, b x ≠ x) :
    ∃ (m : ℕ) (L : Fin m → ℕ) (r : Fin m → ℕ → X),
      (∀ i, 0 < L i) ∧ (∀ i n, r i (n + 1) = a (b (r i n))) ∧
      Bijective (fun p : (Σ i, Fin (L i)) × Bool =>
        cond p.2 (b (r p.1.1 p.1.2)) (r p.1.1 p.1.2)) ∧
      ∀ i, a (r i 0) = r i 0 ∧ a (b (r i (L i - 1))) = b (r i (L i - 1)) ∨
        r i (L i) = r i 0 := by
  classical
  set φ := composite ha hb
  have hflip := fun u v h => sameCycle_map ha hb (x := u) (y := v) h
  let s : Setoid X :=
    { r := fun u v => φ.SameCycle u v ∨ φ.SameCycle u (b v)
      iseqv :=
        { refl := fun u => .inl (Perm.SameCycle.refl _ _)
          symm := fun {u v} h => h.imp Perm.SameCycle.symm fun h => by
            simpa [hb v] using (hflip _ _ h).symm
          trans := fun {u v w} h h' => by
            rcases h with h | h <;> rcases h' with h' | h'
            · exact .inl (h.trans h')
            · exact .inr (h.trans h')
            · exact .inr (h.trans (hflip _ _ h'))
            · exact .inl (h.trans (by simpa [hb w] using hflip _ _ h')) } }
  have := Fintype.ofFinite (Quotient s)
  choose L x hL hx huniq hend using
    fun i : Fin (Fintype.card (Quotient s)) =>
      exists_orbit_sequence ha hb hb' ((Fintype.equivFin (Quotient s)).symm i).out
  have hclass : ∀ i, Quotient.mk s (x i) = (Fintype.equivFin (Quotient s)).symm i := fun i =>
    (Quotient.sound (s := s) ((hx i))).symm.trans (Quotient.out_eq _)
  have hrel : ∀ i (n : ℕ) (c : Bool),
      s.r (x i) (cond c (b ((φ ^ n) (x i))) ((φ ^ n) (x i))) := fun i n c => by
    cases c
    · exact .inl ⟨(n : ℤ), by rw [zpow_natCast]; rfl⟩
    · exact .inr ⟨(n : ℤ), by rw [zpow_natCast]; exact (hb _).symm⟩
  refine ⟨_, L, fun i n => (φ ^ n) (x i), hL, fun i n => ?_, ⟨?_, fun y => ?_⟩, fun i => ?_⟩
  · show (φ ^ (n + 1)) (x i) = a (b ((φ ^ n) (x i)))
    rw [pow_succ', Perm.mul_apply, composite_apply]
  · rintro ⟨⟨i, n⟩, c⟩ ⟨⟨j, k⟩, d⟩ h
    simp only at h
    obtain rfl : i = j := (Fintype.equivFin (Quotient s)).symm.injective <| by
      rw [← hclass i, ← hclass j, Quotient.sound (s := s) (hrel i n c),
        Quotient.sound (s := s) (hrel j k d), h]
    obtain ⟨q, -, hq⟩ := huniq i _ (hrel i n c)
    have := (hq (n, c) rfl).trans (hq (k, d) h.symm).symm
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 this
    rfl
  · set i := Fintype.equivFin (Quotient s) (Quotient.mk s y)
    have hy : s.r (x i) y := Quotient.exact (s := s) (by
      rw [hclass i]
      exact (Fintype.equivFin (Quotient s)).symm_apply_apply _)
    obtain ⟨⟨n, c⟩, hn, -⟩ := huniq i y hy
    exact ⟨(⟨i, n⟩, c), hn⟩
  · simpa using hend i

end Canon.InvolutionPair
