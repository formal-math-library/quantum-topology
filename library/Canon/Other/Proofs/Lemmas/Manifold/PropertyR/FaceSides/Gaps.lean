import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.GoodLevel
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.ZMod.Basic

/-!
# The gaps of a good level on the knot

Finitely many points of the circle cut it into open arcs, numbered cyclically in circle order. On
the knot these are the gaps of a good level: the open solid cylinder over a gap misses the level,
and the gaps cover the knot off it.

## Main results

* `Canon.PropertyR.exists_circle_gaps`
* `Canon.PropertyR.SurgerySphere.GoodLevel.tube_notMem`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff Real

attribute [local instance] finrank_real_complex_fact'

namespace Canon.PropertyR

/-- Finitely many points of the circle, numbered in circle order by angles, and the open arcs from
each to the next, which are disjoint and fill the rest of the circle. -/
theorem exists_circle_gaps (Z : Finset Circle) [NeZero Z.card] :
    ∃ a b : ZMod Z.card → ℝ, BijOn (fun i => Circle.exp (a i)) univ Z ∧
      (∀ i, Circle.exp (b i) = Circle.exp (a (i + 1))) ∧
      (∀ i, a i < b i ∧ b i ≤ a i + 2 * π) ∧
      (∀ i, ∀ s ∈ Ioo (a i) (b i), Circle.exp s ∉ Z) ∧
      (Pairwise fun i k =>
        Disjoint (Circle.exp '' Ioo (a i) (b i)) (Circle.exp '' Ioo (a k) (b k))) ∧
      ∀ u, u ∉ Z → ∃ i, u ∈ Circle.exp '' Ioo (a i) (b i) := by
  classical
  have hinj : InjOn (fun u : Circle => Complex.arg u) Z := fun u _ v _ h => by
    rw [← Circle.exp_arg u, ← Circle.exp_arg v]; exact congrArg Circle.exp h
  let A : Finset ℝ := Z.image fun u : Circle => Complex.arg u
  have hA : A.card = Z.card := Finset.card_image_of_injOn hinj
  let e := A.orderEmbOfFin hA
  have heA : ∀ k, e k ∈ A := fun k => Finset.orderEmbOfFin_mem A hA k
  have hIoc : ∀ k, e k ∈ Ioc (-π) π := fun k => by
    obtain ⟨u, -, hu⟩ := Finset.mem_image.1 (heA k)
    exact hu ▸ ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have heZ : ∀ k, Circle.exp (e k) ∈ Z := fun k => by
    obtain ⟨u, hu, he⟩ := Finset.mem_image.1 (heA k)
    rw [← he, Circle.exp_arg]; exact hu
  have hmem : ∀ {u}, u ∈ Z → ∃ k, e k = Complex.arg u := fun {u} hu => by
    have h : Complex.arg u ∈ (A : Set ℝ) := Finset.mem_coe.2 (Finset.mem_image_of_mem _ hu)
    rwa [← A.range_orderEmbOfFin hA] at h
  let q : Fin Z.card ≃ ZMod Z.card := (ZMod.finEquiv Z.card).toEquiv
  let a : ZMod Z.card → ℝ := fun i => e (q.symm i)
  let b : ZMod Z.card → ℝ := fun i =>
    if h : (q.symm i : ℕ) + 1 < Z.card then e ⟨_, h⟩
    else e ⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩ + 2 * π
  have hq : ∀ k : Fin Z.card, q k + 1 = q (k + 1) := fun k => by simp [q]
  have hab : ∀ i, a i < b i ∧ b i ≤ a i + 2 * π := fun i => by
    simp only [a, b]
    have h1 := hIoc (q.symm i)
    split_ifs with h
    · exact ⟨e.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self _)), by
        linarith [(hIoc ⟨_, h⟩).2, h1.1]⟩
    · have h2 := e.monotone (show (⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩ : Fin Z.card) ≤ q.symm i
        from Fin.mk_le_mk.2 (Nat.zero_le _))
      exact ⟨by linarith [(hIoc ⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩).1, h1.2], by linarith⟩
  -- no angle of a point lies strictly between neighbours
  have hnone : ∀ i, ∀ s ∈ Ioo (a i) (b i), ∀ k, Circle.exp s ≠ Circle.exp (e k) := by
    intro i s hs k he
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 he
    have hk := hIoc k
    have hi := hIoc (q.symm i)
    have hs1 : e (q.symm i) < s := hs.1
    have hs2 := hs.2
    simp only [b] at hs2
    split_ifs at hs2 with h
    · have hlt : |(n : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> nlinarith [hk.1, hk.2, hi.1, (hIoc ⟨_, h⟩).2, Real.pi_pos]
      obtain rfl : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
      simp only [Int.cast_zero, zero_mul, add_zero] at hn
      rw [hn] at hs1 hs2
      have h1 := Fin.lt_def.1 (e.lt_iff_lt.1 hs1)
      have h2 := Fin.lt_def.1 (e.lt_iff_lt.1 hs2)
      simp only at h2
      omega
    · have hlast : e k ≤ e (q.symm i) := e.monotone (Fin.le_def.2 (by have := k.2; omega))
      have hzero := e.monotone (show (⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩ : Fin Z.card) ≤ k from
        Fin.mk_le_mk.2 (Nat.zero_le _))
      have h0 : (0 : ℝ) < n := by
        by_contra h0
        nlinarith [not_lt.1 h0, Real.pi_pos]
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (Int.cast_pos.1 h0 : 0 < n)
      nlinarith [Real.pi_pos]
  refine ⟨a, b, ⟨fun i _ => heZ _, fun i _ j _ h => ?_, fun u hu => ?_⟩, fun i => ?_, hab,
    fun i s hs hZ => ?_, fun i k hik => ?_, fun u hu => ?_⟩
  · obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
    have hi := hIoc (q.symm i)
    have hj := hIoc (q.symm j)
    have hlt : |(n : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [hi.1, hi.2, hj.1, hj.2, Real.pi_pos]
    obtain rfl : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    exact q.symm.injective (e.injective (by simpa [a] using hn))
  · obtain ⟨k, hk⟩ := hmem hu
    exact ⟨q k, mem_univ _, by simp [a, hk, Circle.exp_arg]⟩
  · have hnext : q.symm (i + 1) = q.symm i + 1 := by
      rw [Equiv.symm_apply_eq, ← hq, Equiv.apply_symm_apply]
    simp only [a, b, hnext]
    split_ifs with h
    · refine congrArg Circle.exp (congrArg e (Fin.ext ?_))
      simp [Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt h]
    · rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
      refine congrArg Circle.exp (congrArg e (Fin.ext ?_))
      have := (q.symm i).2
      simp [Fin.val_add, Fin.coe_ofNat_eq_mod, show (q.symm i : ℕ) + 1 = Z.card by omega]
  · obtain ⟨k, hk⟩ := hmem hZ
    exact hnone i s hs k (by rw [hk, Circle.exp_arg])
  · show Disjoint (Circle.exp '' Ioo (a i) (b i)) (Circle.exp '' Ioo (a k) (b k))
    rw [disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hts⟩
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 hts
    -- the start of one arc would lie inside the other
    rcases lt_trichotomy (a i + n * (2 * π)) (a k) with h | h | h
    · refine hnone i (a k - n * (2 * π)) ⟨by linarith, by linarith [ht.1, hs.2]⟩ (q.symm k) ?_
      rw [Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one]
    · have hi := hIoc (q.symm i)
      have hk := hIoc (q.symm k)
      have hlt : |(n : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> nlinarith [hi.1, hi.2, hk.1, hk.2, Real.pi_pos]
      obtain rfl : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
      exact hik (q.symm.injective (e.injective (by simpa [a] using h)))
    · refine hnone k (a i + n * (2 * π)) ⟨h, by linarith [ht.2, hs.1]⟩ (q.symm i) ?_
      rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  · -- the last point at or before a given angle starts its arc
    have hm : 0 < Z.card := Nat.pos_of_ne_zero (NeZero.ne _)
    let s₀ : ℝ := Complex.arg u
    obtain ⟨n, hn⟩ : ∃ n : ℤ, ∃ k, e k < s₀ + n * (2 * π) ∧
        s₀ + n * (2 * π) < e ⟨0, hm⟩ + 2 * π ∧
        ∀ l, e l < s₀ + n * (2 * π) → l ≤ k := by
      have hI : s₀ ∈ Ioc (-π) π := ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
      have h0 := hIoc ⟨0, hm⟩
      by_cases h : e ⟨0, hm⟩ < s₀
      · have hne : ((Finset.univ : Finset (Fin Z.card)).filter fun l => e l < s₀).Nonempty :=
          ⟨⟨0, hm⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
        refine ⟨0, Finset.max' _ hne, ?_⟩
        simp only [Int.cast_zero, zero_mul, add_zero]
        exact ⟨(Finset.mem_filter.1 (Finset.max'_mem _ hne)).2, by linarith [hI.2, h0.1],
          fun l hl => Finset.le_max' _ l (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩)⟩
      · refine ⟨1, ⟨Z.card - 1, by omega⟩, ?_, ?_,
          fun l _ => Fin.le_def.2 (Nat.le_sub_one_of_lt l.2)⟩
        · simp only [Int.cast_one, one_mul]
          linarith [hI.1, (hIoc ⟨Z.card - 1, by omega⟩).2]
        · simp only [Int.cast_one, one_mul]
          refine add_lt_add_of_lt_of_le (lt_of_le_of_ne (not_lt.1 h) fun h' => hu ?_) le_rfl
          have := heZ ⟨0, hm⟩
          rwa [← h', Circle.exp_arg] at this
    obtain ⟨k, hk1, hk2, hk3⟩ := hn
    have hu' : Circle.exp (s₀ + n * (2 * π)) = u := by
      rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, Circle.exp_arg]
    refine ⟨q k, s₀ + n * (2 * π), ⟨by simpa [a] using hk1, ?_⟩, hu'⟩
    simp only [b, Equiv.symm_apply_apply]
    split_ifs with h
    · refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) fun he => hu (hu' ▸ he ▸ heZ _)
      exact (Fin.le_def.1 (hk3 _ hlt)).not_gt (Nat.lt_succ_self _)
    · exact hk2

namespace SurgerySphere.GoodLevel

variable {K : Knot} {S : SurgerySphere K} (L : S.GoodLevel)

/-- Over a point of the knot off a good level the closed meridian disc misses the level. -/
theorem tube_notMem {z : Circle} (hz : z ∉ L.points) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    S.tube (z, w) ∉ range fun y => L.collar (y, 0) :=
  fun h => hz ((L.tube_mem_iff z w hw).1 ((L.side_eq_zero_iff _).2 h))

/-- A point of the knot off a good level is none of its points. -/
theorem notMem_points {z : Circle} (hz : S.tube (z, 0) ∉ range fun y => L.collar (y, 0)) :
    z ∉ L.points :=
  fun h => hz ((L.side_eq_zero_iff _).1 ((L.tube_mem_iff z 0 (by simp)).2 h))

end SurgerySphere.GoodLevel

end Canon.PropertyR
