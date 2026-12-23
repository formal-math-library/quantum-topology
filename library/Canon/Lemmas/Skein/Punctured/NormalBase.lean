/-
Curves in normal position without corner arcs.
-/
import Canon.Lemmas.Analysis.AxisCrossings
import Canon.Lemmas.Skein.Punctured.Chords
import Canon.Lemmas.Skein.Punctured.Line
import Canon.Lemmas.Skein.Punctured.Product
import Canon.Lemmas.Skein.Punctured.StraightMove
import Canon.Lemmas.Skein.Punctured.Transverse
import Canon.Lemmas.Skein.Punctured.WallMove
import Mathlib.Algebra.AddConstMap.Basic

/-!
# Curves in normal position without corner arcs

A lifted simple closed curve of the once-punctured torus in normal position which has no arc
round a corner of a unit square meets the walls of one direction only.  It then stays in a strip
between two walls of the other direction and crosses the walls it meets always in the same
sense.  The chords of its arcs are disjoint, so the shift from each wall point to the next keeps
the order of the wall points across the strip; hence there is only one wall point in a period.
Such a curve advances by `(±1, 0)` or `(0, ±1)` and is moved by a straight move, which fixes the
wall points, to a straight line; its class is a multiple of the class of the curve of this slope.

## Main definitions

* `Skein.Punctured.IsWallCurve`: the properties of the two coordinate functions of a curve in
  normal position, stated symmetrically in the two coordinates.

## Main results

* `Skein.Punctured.IsWallCurve.eq_one`: if all wall points lie on the walls of one coordinate,
  there is one wall point in a period.
* `Skein.Punctured.IsWallCurve.line`: the curve then crosses the walls like a straight line.
* `Skein.Punctured.IsNormal.forall_isVert_or_forall_isHoriz`: without corner arcs all wall
  points lie on walls of the same direction.
* `Skein.Punctured.IsNormal.eq_one_of_no_corner`: a curve in normal position without corner
  arcs has one wall point in a period.
* `Skein.Punctured.IsNormal.pClass_of_no_corner`: the class of a curve in normal position
  without corner arcs.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Set Filter Topology

/-- A map with `f (s + 1) = f s + v` for all `s` satisfies `f (s + k) = f s + k • v` for every
integer `k`. -/
theorem apply_add_intCast_eq_add_smul {E : Type*} [AddCommGroup E] [Module ℝ E] {f : ℝ → E}
    {v : E} (h : ∀ s, f (s + 1) = f s + v) (k : ℤ) (s : ℝ) : f (s + k) = f s + (k : ℝ) • v := by
  rw [Int.cast_smul_eq_zsmul]
  exact AddConstMapClass.map_add_int' (⟨f, h⟩ : AddConstMap ℝ E 1 v) s k

/-- A property of real numbers which is invariant under the integer translations and holds at
the points `k / N` with `0 ≤ k < N` holds at the points `k / N` for all integers `k`. -/
theorem forall_intCast_div_of_forall_natCast_div {N : ℕ} (hN : 0 < N) {P : ℝ → Prop}
    (hP : ∀ (s : ℝ) (q : ℤ), P s → P (s + q)) (h : ∀ k : ℕ, k < N → P ((k : ℝ) / N)) (k : ℤ) :
    P ((k : ℝ) / N) := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have h1 := Int.emod_nonneg k hN'.ne'
  have h2 := Int.emod_lt_of_pos k hN'
  have h4 := hP _ (k / N) (h (k % N).toNat (by omega))
  have e : (((k % (N : ℤ)).toNat : ℕ) : ℝ) / N + ((k / (N : ℤ) : ℤ) : ℝ) = (k : ℝ) / N := by
    have e1 : (((k % (N : ℤ)).toNat : ℕ) : ℝ) = ((k % (N : ℤ) : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]
    have e2 : ((k % (N : ℤ) : ℤ) : ℝ) + (N : ℝ) * ((k / (N : ℤ) : ℤ) : ℝ) = (k : ℝ) := by
      exact_mod_cast Int.emod_add_mul_ediv k N
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    rw [e1, ← e2]
    field_simp
  rwa [e] at h4

/-- A continuous function which runs from an integer value to another integer value and takes
no integer value in between stays between two consecutive integers, its two end values. -/
theorem between_of_forall_ne_intCast {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) {m m' : ℤ} (ha : f a = m) (hb : f b = m') (hmm : m ≠ m')
    (hne : ∀ s ∈ Ioo a b, ∀ n : ℤ, f s ≠ n) :
    (m' = m + 1 ∧ ∀ s ∈ Ioo a b, (m : ℝ) < f s ∧ f s < m + 1) ∨
      (m' = m - 1 ∧ ∀ s ∈ Ioo a b, (m : ℝ) - 1 < f s ∧ f s < m) := by
  have key : ∀ (g : ℝ → ℝ) (p p' : ℤ), ContinuousOn g (Icc a b) → g a = p → g b = p' → p < p' →
      (∀ s ∈ Ioo a b, ∀ n : ℤ, g s ≠ n) →
      p' = p + 1 ∧ ∀ s ∈ Ioo a b, (p : ℝ) < g s ∧ g s < p + 1 := by
    intro g p p' hg hga hgb hpp hgne
    have hp' : p' = p + 1 := by
      by_contra hcon
      have h1 : p + 1 < p' := by omega
      obtain ⟨u, hu, hgu⟩ := intermediate_value_Ioo hab.le hg
        (show ((p + 1 : ℤ) : ℝ) ∈ Ioo (g a) (g b) by
          rw [hga, hgb]
          exact ⟨by exact_mod_cast lt_add_one p, by exact_mod_cast h1⟩)
      exact hgne u hu _ hgu
    refine ⟨hp', fun s hs => ⟨?_, ?_⟩⟩
    · by_contra hcon
      have h1 : g s < p := lt_of_le_of_ne (not_lt.1 hcon) (hgne s hs p)
      obtain ⟨u, hu, hgu⟩ := intermediate_value_Ioo hs.2.le
        (hg.mono (Icc_subset_Icc_left hs.1.le))
        (show (p : ℝ) ∈ Ioo (g s) (g b) by
          rw [hgb, hp']
          exact ⟨h1, by exact_mod_cast lt_add_one p⟩)
      exact hgne u ⟨hs.1.trans hu.1, hu.2⟩ _ hgu
    · by_contra hcon
      have h1 : ((p + 1 : ℤ) : ℝ) < g s :=
        lt_of_le_of_ne (by push_cast; exact not_lt.1 hcon) (Ne.symm (hgne s hs (p + 1)))
      obtain ⟨u, hu, hgu⟩ := intermediate_value_Ioo hs.1.le
        (hg.mono (Icc_subset_Icc_right hs.2.le))
        (show ((p + 1 : ℤ) : ℝ) ∈ Ioo (g a) (g s) by
          rw [hga]
          exact ⟨by exact_mod_cast lt_add_one p, h1⟩)
      exact hgne u ⟨hu.1, hu.2.trans hs.2⟩ _ hgu
  rcases lt_or_gt_of_ne hmm with h | h
  · exact Or.inl (key f m m' hf ha hb h hne)
  · obtain ⟨h1, h2⟩ := key (fun s => -f s) (-m) (-m') hf.neg (by simp [ha]) (by simp [hb])
      (by omega) (fun s hs n hn => hne s hs (-n) (by
        have : f s = -(n : ℝ) := by linarith
        simpa using this))
    refine Or.inr ⟨by omega, fun s hs => ?_⟩
    have h3 := h2 s hs
    push_cast at h3
    exact ⟨by linarith [h3.2], by linarith [h3.1]⟩

/-- The coordinate functions `x`, `y` of a curve in normal position with `N` wall points which
advances by `(a, b)`: the properties of such a curve which do not distinguish the two
coordinates. The last one says that the chords of two different arcs, drawn in the unit square,
have no common point at equal parameters. -/
structure IsWallCurve (N : ℕ) (x y : ℝ → ℝ) (a b : ℤ) : Prop where
  pos : 0 < N
  differentiable_fst : Differentiable ℝ x
  differentiable_snd : Differentiable ℝ y
  add_one_fst : ∀ s, x (s + 1) = x s + a
  add_one_snd : ∀ s, y (s + 1) = y s + b
  off : ∀ s, ¬ ((∃ m : ℤ, x s = m) ∧ ∃ n : ℤ, y s = n)
  wall : ∀ s, ((∃ m : ℤ, x s = m) ∨ ∃ m : ℤ, y s = m) ↔ ∃ k : ℤ, s = k / N
  noReturn : ∀ s t : ℝ, s < t →
    (∀ u ∈ Ioo s t, ¬ ((∃ m : ℤ, x u = m) ∨ ∃ m : ℤ, y u = m)) →
    (∀ m : ℤ, x s = m → x t ≠ m) ∧ ∀ m : ℤ, y s = m → y t ≠ m
  transverse_fst : ∀ s, (∃ m : ℤ, x s = m) → deriv x s ≠ 0
  transverse_snd : ∀ s, (∃ m : ℤ, y s = m) → deriv y s ≠ 0
  chords : ∀ k l : ℤ, ¬ (N : ℤ) ∣ k - l → ∀ t ∈ Icc (0 : ℝ) 1,
    ¬ ((1 - t) * (x (k / N) - ⌊x ((k + 1 / 2) / N)⌋) +
          t * (x ((k + 1) / N) - ⌊x ((k + 1 / 2) / N)⌋) =
        (1 - t) * (x (l / N) - ⌊x ((l + 1 / 2) / N)⌋) +
          t * (x ((l + 1) / N) - ⌊x ((l + 1 / 2) / N)⌋) ∧
      (1 - t) * (y (k / N) - ⌊y ((k + 1 / 2) / N)⌋) +
          t * (y ((k + 1) / N) - ⌊y ((k + 1 / 2) / N)⌋) =
        (1 - t) * (y (l / N) - ⌊y ((l + 1 / 2) / N)⌋) +
          t * (y ((l + 1) / N) - ⌊y ((l + 1 / 2) / N)⌋))

namespace IsWallCurve

variable {N : ℕ} {x y : ℝ → ℝ} {a b : ℤ}

/-- The two coordinates of a curve in normal position may be exchanged. -/
theorem symm (h : IsWallCurve N x y a b) : IsWallCurve N y x b a where
  pos := h.pos
  differentiable_fst := h.differentiable_snd
  differentiable_snd := h.differentiable_fst
  add_one_fst := h.add_one_snd
  add_one_snd := h.add_one_fst
  off := fun s hs => h.off s hs.symm
  wall := fun s => or_comm.trans (h.wall s)
  noReturn := fun s t hst hno => (h.noReturn s t hst fun u hu hw => hno u hu hw.symm).symm
  transverse_fst := h.transverse_snd
  transverse_snd := h.transverse_fst
  chords := fun k l hkl t ht hxy => h.chords k l hkl t ht hxy.symm

/-- If the first wall points of a period lie on the walls of the first coordinate, all wall
points do. -/
theorem exists_intCast_eq (h : IsWallCurve N x y a b)
    (hV : ∀ k : ℕ, k < N → ∃ m : ℤ, x (k / N) = m) (k : ℤ) : ∃ m : ℤ, x (k / N) = m :=
  forall_intCast_div_of_forall_natCast_div h.pos (P := fun s => ∃ m : ℤ, x s = m)
    (fun s q ⟨m, hm⟩ => ⟨m + q * a, by
      rw [apply_add_intCast_eq_add_smul h.add_one_fst q s, hm, smul_eq_mul]
      push_cast
      ring⟩) hV k

/-- If all wall points lie on the walls of the first coordinate, the curve never meets a wall of
the second coordinate. -/
theorem snd_ne_intCast (h : IsWallCurve N x y a b)
    (hV : ∀ k : ℕ, k < N → ∃ m : ℤ, x (k / N) = m) (s : ℝ) (n : ℤ) : y s ≠ n := by
  intro hn
  obtain ⟨k, rfl⟩ := (h.wall s).1 (Or.inr ⟨n, hn⟩)
  exact h.off _ ⟨h.exists_intCast_eq hV k, n, hn⟩

/-- If all wall points lie on the walls of the first coordinate, the curve stays in a strip
between two walls of the second coordinate. -/
theorem floor_snd (h : IsWallCurve N x y a b) (hV : ∀ k : ℕ, k < N → ∃ m : ℤ, x (k / N) = m)
    (s : ℝ) : ⌊y s⌋ = ⌊y 0⌋ := by
  have hc := h.differentiable_snd.continuous
  rcases le_total s 0 with hs | hs
  · exact AxisCrossings.floor_eq_of_forall_ne_intCast hs hc.continuousOn
      fun u _ n => h.snd_ne_intCast hV u n
  · exact (AxisCrossings.floor_eq_of_forall_ne_intCast hs hc.continuousOn
      fun u _ n => h.snd_ne_intCast hV u n).symm

/-- If all wall points lie on the walls of the first coordinate, the curve does not advance in
the second coordinate. -/
theorem snd_eq_zero (h : IsWallCurve N x y a b) (hV : ∀ k : ℕ, k < N → ∃ m : ℤ, x (k / N) = m) :
    b = 0 := by
  have h1 := h.floor_snd hV 1
  have h2 := h.add_one_snd 0
  rw [zero_add] at h2
  rw [h2, Int.floor_add_intCast] at h1
  omega

/-- If all wall points lie on the walls of the first coordinate, every arc runs from a wall to
one of the two neighbouring walls, between these two walls. -/
theorem arc (h : IsWallCurve N x y a b) (hV : ∀ k : ℕ, k < N → ∃ m : ℤ, x (k / N) = m)
    (k : ℤ) :
    (x ((k + 1) / N) = x (k / N) + 1 ∧
        ∀ s ∈ Ioo ((k : ℝ) / N) ((k + 1) / N), x (k / N) < x s ∧ x s < x (k / N) + 1) ∨
      (x ((k + 1) / N) = x (k / N) - 1 ∧
        ∀ s ∈ Ioo ((k : ℝ) / N) ((k + 1) / N), x (k / N) - 1 < x s ∧ x s < x (k / N)) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 h.pos
  obtain ⟨m, hm⟩ := h.exists_intCast_eq hV k
  obtain ⟨m', hm'⟩ := h.exists_intCast_eq hV (k + 1)
  push_cast at hm'
  have hab : (k : ℝ) / N < ((k : ℝ) + 1) / N := div_lt_div_of_pos_right (lt_add_one _) hN0
  have hno : ∀ u ∈ Ioo ((k : ℝ) / N) (((k : ℝ) + 1) / N),
      ¬ ((∃ m : ℤ, x u = m) ∨ ∃ m : ℤ, y u = m) := by
    intro u hu hw
    obtain ⟨l, rfl⟩ := (h.wall u).1 hw
    have h1 : (k : ℝ) < l := (div_lt_div_iff_of_pos_right hN0).1 hu.1
    have h2 : (l : ℝ) < (k : ℝ) + 1 := (div_lt_div_iff_of_pos_right hN0).1 hu.2
    have h3 : k < l := by exact_mod_cast h1
    have h4 : l < k + 1 := by exact_mod_cast h2
    omega
  have hmm : m ≠ m' := fun hmm => (h.noReturn _ _ hab hno).1 m hm (hmm ▸ hm')
  rw [hm, hm']
  rcases between_of_forall_ne_intCast hab h.differentiable_fst.continuous.continuousOn hm hm'
    hmm (fun s hs n hn => hno s hs (Or.inl ⟨n, hn⟩)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by rw [h1]; push_cast; ring, h2⟩
  · exact Or.inr ⟨by rw [h1]; push_cast; ring, h2⟩

/-- **One wall point.** If all wall points lie on the walls of the first coordinate, there is
only one wall point in a period: otherwise the chords of the arcs before and after a wall point
at which the second coordinate is greatest would meet. -/
theorem eq_one (h : IsWallCurve N x y a b) (hV : ∀ k : ℕ, k < N → ∃ m : ℤ, x (k / N) = m) :
    N = 1 := by
  by_contra hN1
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 h.pos
  have hyper : ∀ (s : ℝ) (q : ℤ), y (s + q) = y s := fun s q => by
    rw [apply_add_intCast_eq_add_smul h.add_one_snd q s, h.snd_eq_zero hV]
    simp
  obtain ⟨M, -, hM⟩ := Finset.exists_max_image (Finset.range N) (fun k : ℕ => y ((k : ℝ) / N))
    ⟨0, Finset.mem_range.2 h.pos⟩
  have hmax : ∀ k : ℤ, y ((k : ℝ) / N) ≤ y ((M : ℝ) / N) :=
    forall_intCast_div_of_forall_natCast_div h.pos (P := fun s => y s ≤ y ((M : ℝ) / N))
      (fun s q hs => by rw [hyper]; exact hs) (fun k hk => hM k (Finset.mem_range.2 hk))
  obtain ⟨K, hK⟩ : ∃ K : ℤ, (K : ℝ) + 1 = M := ⟨(M : ℤ) - 1, by push_cast; ring⟩
  have hy0 : y ((K : ℝ) / N) ≤ y (((K : ℝ) + 1) / N) := by
    rw [hK]
    exact hmax K
  have hy2 : y (((K : ℝ) + 1 + 1) / N) ≤ y (((K : ℝ) + 1) / N) := by
    have h1 := hmax (K + 1 + 1)
    push_cast at h1
    rw [hK] at h1 ⊢
    exact h1
  have arc1 := h.arc hV K
  have arc2 := h.arc hV (K + 1)
  obtain ⟨m, hm⟩ := h.exists_intCast_eq hV (K + 1)
  have hch := h.chords K (K + 1) (fun hdvd => hN1 (by
    have h1 : K - (K + 1) = -1 := by ring
    rw [h1, dvd_neg] at hdvd
    exact Nat.dvd_one.1 (by exact_mod_cast hdvd)))
  push_cast at arc2 hm hch
  have h01 : (K : ℝ) / N < ((K : ℝ) + 1) / N := div_lt_div_of_pos_right (lt_add_one _) hN0
  have h12 : ((K : ℝ) + 1) / N < ((K : ℝ) + 1 + 1) / N :=
    div_lt_div_of_pos_right (lt_add_one _) hN0
  have hmid1 : ((K : ℝ) + 1 / 2) / N ∈ Ioo ((K : ℝ) / N) (((K : ℝ) + 1) / N) :=
    ⟨div_lt_div_of_pos_right (by linarith) hN0, div_lt_div_of_pos_right (by linarith) hN0⟩
  have hmid2 : ((K : ℝ) + 1 + 1 / 2) / N ∈ Ioo (((K : ℝ) + 1) / N) (((K : ℝ) + 1 + 1) / N) :=
    ⟨div_lt_div_of_pos_right (by linarith) hN0, div_lt_div_of_pos_right (by linarith) hN0⟩
  rw [h.floor_snd hV (((K : ℝ) + 1 / 2) / N), h.floor_snd hV (((K : ℝ) + 1 + 1 / 2) / N)] at hch
  obtain ⟨t, ht, hpq⟩ : ∃ t ∈ Icc (0 : ℝ) 1,
      t * (y (((K : ℝ) + 1) / N) - y ((K : ℝ) / N) +
        (y (((K : ℝ) + 1) / N) - y (((K : ℝ) + 1 + 1) / N))) =
        y (((K : ℝ) + 1) / N) - y ((K : ℝ) / N) := by
    have hp := sub_nonneg.2 hy0
    have hq := sub_nonneg.2 hy2
    rcases eq_or_lt_of_le (add_nonneg hp hq) with h0 | hpos
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith⟩
    · exact ⟨_, ⟨div_nonneg hp hpos.le, div_le_one_of_le₀ (by linarith) hpos.le⟩,
        div_mul_cancel₀ _ hpos.ne'⟩
  rcases arc1 with ⟨e1, in1⟩ | ⟨e1, in1⟩ <;> rcases arc2 with ⟨e2, in2⟩ | ⟨e2, in2⟩
  · have hx0 : x ((K : ℝ) / N) = m - 1 := by linarith
    have hx2 : x (((K : ℝ) + 1 + 1) / N) = m + 1 := by linarith
    have hf1 : ⌊x (((K : ℝ) + 1 / 2) / N)⌋ = m - 1 := Int.floor_eq_iff.2
      ⟨by push_cast; linarith [(in1 _ hmid1).1], by push_cast; linarith [(in1 _ hmid1).2]⟩
    have hf2 : ⌊x (((K : ℝ) + 1 + 1 / 2) / N)⌋ = m := Int.floor_eq_iff.2
      ⟨by linarith [(in2 _ hmid2).1], by linarith [(in2 _ hmid2).2]⟩
    refine hch t ht ⟨?_, by linear_combination hpq⟩
    rw [hf1, hf2, hx0, hm, hx2]
    push_cast
    ring
  · have hloc : IsLocalMax x (((K : ℝ) + 1) / N) :=
      Filter.eventually_of_mem (Ioo_mem_nhds h01 h12) fun s hs => by
        rcases lt_trichotomy s (((K : ℝ) + 1) / N) with hlt | heq | hgt
        · linarith [(in1 s ⟨hs.1, hlt⟩).2]
        · rw [heq]
        · exact (in2 s ⟨hgt, hs.2⟩).2.le
    exact h.transverse_fst _ ⟨m, hm⟩ hloc.deriv_eq_zero
  · have hloc : IsLocalMin x (((K : ℝ) + 1) / N) :=
      Filter.eventually_of_mem (Ioo_mem_nhds h01 h12) fun s hs => by
        rcases lt_trichotomy s (((K : ℝ) + 1) / N) with hlt | heq | hgt
        · linarith [(in1 s ⟨hs.1, hlt⟩).1]
        · rw [heq]
        · exact (in2 s ⟨hgt, hs.2⟩).1.le
    exact h.transverse_fst _ ⟨m, hm⟩ hloc.deriv_eq_zero
  · have hx0 : x ((K : ℝ) / N) = m + 1 := by linarith
    have hx2 : x (((K : ℝ) + 1 + 1) / N) = m - 1 := by linarith
    have hf1 : ⌊x (((K : ℝ) + 1 / 2) / N)⌋ = m := Int.floor_eq_iff.2
      ⟨by linarith [(in1 _ hmid1).1], by linarith [(in1 _ hmid1).2]⟩
    have hf2 : ⌊x (((K : ℝ) + 1 + 1 / 2) / N)⌋ = m - 1 := Int.floor_eq_iff.2
      ⟨by push_cast; linarith [(in2 _ hmid2).1], by push_cast; linarith [(in2 _ hmid2).2]⟩
    refine hch t ht ⟨?_, by linear_combination hpq⟩
    rw [hf1, hf2, hx0, hm, hx2]
    push_cast
    ring

/-- **The straight model.** A curve with one wall point in a period, on a wall of the first
coordinate, advances by `(± 1, 0)`; it lies in the same unit squares and on the same walls as
the straight line from its wall point in this direction, and crosses the wall in the direction
of the line. -/
theorem line (h : IsWallCurve 1 x y a b)
    (hV : ∀ k : ℕ, k < 1 → ∃ m : ℤ, x (k / ((1 : ℕ) : ℝ)) = m) :
    a * a = 1 ∧ (∀ s, ⌊x s⌋ = ⌊x 0 + s * a⌋) ∧ (∀ s, ⌊y s⌋ = ⌊y 0 + s * b⌋) ∧
      0 < a * deriv x 0 ∧ (∀ s, (∃ m : ℤ, x 0 + s * a = m) → ∃ k : ℤ, s = k) ∧
      ∀ s, ∀ n : ℤ, y 0 + s * b ≠ n := by
  have hb0 := h.snd_eq_zero hV
  obtain ⟨m0, hm0⟩ : ∃ m : ℤ, x 0 = m := by simpa using h.exists_intCast_eq hV 0
  have hxk : ∀ k : ℤ, x k = m0 + k * a := fun k => by
    have h1 := apply_add_intCast_eq_add_smul h.add_one_fst k 0
    rwa [zero_add, hm0, smul_eq_mul] at h1
  have hcase : ∀ k : ℤ,
      ((a : ℝ) = 1 ∧ ∀ s ∈ Ioo (k : ℝ) (k + 1), x k < x s ∧ x s < x k + 1) ∨
        ((a : ℝ) = -1 ∧ ∀ s ∈ Ioo (k : ℝ) (k + 1), x k - 1 < x s ∧ x s < x k) := fun k => by
    have h1 := h.arc hV k
    simp only [Nat.cast_one, div_one] at h1
    exact h1.imp (fun ⟨h2, h3⟩ => ⟨by linarith [h.add_one_fst k], h3⟩)
      (fun ⟨h2, h3⟩ => ⟨by linarith [h.add_one_fst k], h3⟩)
  have hcase0 : ((a : ℝ) = 1 ∧ ∀ s ∈ Ioo (0 : ℝ) 1, x 0 < x s ∧ x s < x 0 + 1) ∨
      ((a : ℝ) = -1 ∧ ∀ s ∈ Ioo (0 : ℝ) 1, x 0 - 1 < x s ∧ x s < x 0) := by
    simpa using hcase 0
  refine ⟨?_, fun s => ?_, fun s => ?_, ?_, ?_, fun s n => ?_⟩
  · rcases hcase0 with ⟨h1, -⟩ | ⟨h1, -⟩
    · have h2 : a = 1 := by exact_mod_cast h1
      rw [h2, mul_one]
    · have h2 : a = -1 := by exact_mod_cast h1
      rw [h2]
      norm_num
  · rcases eq_or_lt_of_le (Int.floor_le s) with hs | hs
    · have h1 := hxk ⌊s⌋
      rw [hs] at h1
      rw [h1, hm0]
    · have hin : s ∈ Ioo (⌊s⌋ : ℝ) (⌊s⌋ + 1) := ⟨hs, Int.lt_floor_add_one s⟩
      rcases hcase ⌊s⌋ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h3 := h2 s hin
        rw [hxk ⌊s⌋, h1] at h3
        have e1 : ⌊x s⌋ = m0 + ⌊s⌋ := Int.floor_eq_iff.2
          ⟨by push_cast; linarith [h3.1], by push_cast; linarith [h3.2]⟩
        have e2 : ⌊(m0 : ℝ) + s * 1⌋ = m0 + ⌊s⌋ := Int.floor_eq_iff.2
          ⟨by push_cast; linarith [hin.1], by push_cast; linarith [hin.2]⟩
        rw [hm0, h1, e1, e2]
      · have h3 := h2 s hin
        rw [hxk ⌊s⌋, h1] at h3
        have e1 : ⌊x s⌋ = m0 - ⌊s⌋ - 1 := Int.floor_eq_iff.2
          ⟨by push_cast; linarith [h3.1], by push_cast; linarith [h3.2]⟩
        have e2 : ⌊(m0 : ℝ) + s * -1⌋ = m0 - ⌊s⌋ - 1 := Int.floor_eq_iff.2
          ⟨by push_cast; linarith [hin.2], by push_cast; linarith [hin.1]⟩
        rw [hm0, h1, e1, e2]
  · rw [hb0]
    simpa using h.floor_snd hV s
  · have hd : HasDerivAt (fun s => (a : ℝ) * x s) (a * deriv x 0) 0 :=
      (h.differentiable_fst 0).hasDerivAt.const_mul (a : ℝ)
    have ht : Tendsto (slope (fun s => (a : ℝ) * x s) 0) (𝓝[>] 0) (𝓝 (a * deriv x 0)) :=
      (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
        (nhdsWithin_mono 0 fun s (hs : 0 < s) => hs.ne')
    have hge : 0 ≤ a * deriv x 0 :=
      ge_of_tendsto ht (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun s hs => by
        rw [slope_def_field, sub_zero]
        refine div_nonneg ?_ hs.1.le
        rcases hcase0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1]
          linarith [(h2 s hs).1]
        · rw [h1]
          linarith [(h2 s hs).2])
    have hne : (a : ℝ) * deriv x 0 ≠ 0 := mul_ne_zero
      (by rcases hcase0 with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> norm_num)
      (h.transverse_fst 0 ⟨m0, hm0⟩)
    exact lt_of_le_of_ne hge (Ne.symm hne)
  · rintro s ⟨m, hm⟩
    rw [hm0] at hm
    rcases hcase0 with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact ⟨m - m0, by rw [h1] at hm; push_cast; linarith⟩
    · exact ⟨m0 - m, by rw [h1] at hm; push_cast; linarith⟩
  · rw [hb0]
    simpa using h.snd_ne_intCast hV 0 n

end IsWallCurve

/-- The derivative of the first coordinate of a differentiable plane curve. -/
theorem deriv_fst_of_differentiableAt {c : ℝ → ℝ × ℝ} {s : ℝ} (h : DifferentiableAt ℝ c s) :
    deriv (fun s => (c s).1) s = (deriv c s).1 := by
  have h1 : HasDerivAt (Prod.fst ∘ c) ((ContinuousLinearMap.fst ℝ ℝ ℝ) (deriv c s)) s :=
    hasFDerivAt_fst.comp_hasDerivAt s h.hasDerivAt
  exact h1.deriv

/-- The derivative of the second coordinate of a differentiable plane curve. -/
theorem deriv_snd_of_differentiableAt {c : ℝ → ℝ × ℝ} {s : ℝ} (h : DifferentiableAt ℝ c s) :
    deriv (fun s => (c s).2) s = (deriv c s).2 := by
  have h1 : HasDerivAt (Prod.snd ∘ c) ((ContinuousLinearMap.snd ℝ ℝ ℝ) (deriv c s)) s :=
    hasFDerivAt_snd.comp_hasDerivAt s h.hasDerivAt
  exact h1.deriv

/-- The coordinate functions of a curve in normal position. -/
theorem IsNormal.isWallCurve {N : ℕ} {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (h : IsNormal N c w) :
    IsWallCurve N (fun s => (c s).1) (fun s => (c s).2) w.1 w.2 := by
  obtain ⟨hN, ⟨hsm, hper, -, hoff, -⟩, htr, hwall, hret⟩ := id h
  have hdiff : Differentiable ℝ c := hsm.differentiable (by simp)
  refine ⟨hN, hdiff.fst, hdiff.snd, fun s => congrArg Prod.fst (hper s),
    fun s => congrArg Prod.snd (hper s), fun s hs => hoff s (mem_lattice_iff_exists_int.2 hs),
    hwall, fun s t hst hno => ⟨fun m h1 h2 => hret ⟨s, t, hst, hno, Or.inl ⟨m, h1, h2⟩⟩,
      fun m h1 h2 => hret ⟨s, t, hst, hno, Or.inr ⟨m, h1, h2⟩⟩⟩,
    fun s hs => by rw [deriv_fst_of_differentiableAt (hdiff s)]; exact (htr s).1 hs,
    fun s hs => by rw [deriv_snd_of_differentiableAt (hdiff s)]; exact (htr s).2 hs, ?_⟩
  rintro k l hkl t ht ⟨hX, hY⟩
  have h1 : (1 - t) • (c ((k : ℝ) / N) - cellOf (c (((k : ℝ) + 1 / 2) / N))) +
      t • (c (((k : ℝ) + 1) / N) - cellOf (c (((k : ℝ) + 1 / 2) / N))) ∈
      segment ℝ (c ((k : ℝ) / N) - cellOf (c (((k : ℝ) + 1 / 2) / N)))
        (c (((k : ℝ) + 1) / N) - cellOf (c (((k : ℝ) + 1 / 2) / N))) :=
    ⟨1 - t, t, sub_nonneg.2 ht.2, ht.1, sub_add_cancel 1 t, rfl⟩
  exact Set.disjoint_left.1 (h.disjoint_chords hkl) h1
    ⟨1 - t, t, sub_nonneg.2 ht.2, ht.1, sub_add_cancel 1 t,
      Prod.ext (by simpa [cellOf] using hX.symm) (by simpa [cellOf] using hY.symm)⟩

/-- The wall points of a curve in normal position without corner arcs lie all on vertical walls
or all on horizontal walls: an arc from a vertical to a horizontal wall is a corner arc. -/
theorem IsNormal.forall_isVert_or_forall_isHoriz {N : ℕ} {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ}
    (h : IsNormal N c w) (ha : arcCount N (IsAlpha c) = 0) (hb : arcCount N (IsBeta c) = 0) :
    (∀ k : ℕ, k < N → IsVert c (k / N)) ∨ ∀ k : ℕ, k < N → IsHoriz c (k / N) := by
  classical
  have hwall : ∀ k : ℕ, IsVert c ((k : ℝ) / N) ∨ IsHoriz c ((k : ℝ) / N) := fun k =>
    (h.2.2.2.1 _).2 ⟨k, by simp⟩
  have hnot : ∀ s, ¬ (IsVert c s ∧ IsHoriz c s) := fun s hs =>
    h.2.1.2.2.2.1 s (mem_lattice_iff_exists_int.2 hs)
  have hA : ∀ k : ℕ, k < N → ¬ IsAlpha c ((k : ℝ) / N) (((k : ℝ) + 1) / N) := by
    intro k hk
    unfold arcCount at ha
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at ha
    exact ha (Finset.mem_range.2 hk)
  have hB : ∀ k : ℕ, k < N → ¬ IsBeta c ((k : ℝ) / N) (((k : ℝ) + 1) / N) := by
    intro k hk
    unfold arcCount at hb
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hb
    exact hb (Finset.mem_range.2 hk)
  have hstep : ∀ k : ℕ, k < N →
      (IsVert c ((k : ℝ) / N) → IsVert c (((k : ℝ) + 1) / N)) ∧
        (IsHoriz c ((k : ℝ) / N) → IsHoriz c (((k : ℝ) + 1) / N)) := by
    intro k hk
    have hw1 : IsVert c (((k : ℝ) + 1) / N) ∨ IsHoriz c (((k : ℝ) + 1) / N) := by
      have h1 := hwall (k + 1)
      push_cast at h1
      exact h1
    constructor
    · intro hV
      rcases hw1 with h1 | hH
      · exact h1
      · exfalso
        have hx : (c (((k : ℝ) + 1) / N)).1 ≠ (c ((k : ℝ) / N)).1 := fun he =>
          hnot _ ⟨by obtain ⟨m, hm⟩ := hV; exact ⟨m, he.trans hm⟩, hH⟩
        have hy : (c ((k : ℝ) / N)).2 ≠ (c (((k : ℝ) + 1) / N)).2 := fun he =>
          hnot _ ⟨hV, by obtain ⟨m, hm⟩ := hH; exact ⟨m, he.trans hm⟩⟩
        rcases lt_or_gt_of_ne (mul_ne_zero (sub_ne_zero.2 hx) (sub_ne_zero.2 hy)) with
          hneg | hpos
        · exact hB k hk (Or.inl ⟨hV, hH, hneg⟩)
        · exact hA k hk (Or.inl ⟨hV, hH, hpos⟩)
    · intro hH
      rcases hw1 with hV | h1
      · exfalso
        have hx : (c ((k : ℝ) / N)).1 ≠ (c (((k : ℝ) + 1) / N)).1 := fun he =>
          hnot _ ⟨by obtain ⟨m, hm⟩ := hV; exact ⟨m, he.trans hm⟩, hH⟩
        have hy : (c (((k : ℝ) + 1) / N)).2 ≠ (c ((k : ℝ) / N)).2 := fun he =>
          hnot _ ⟨hV, by obtain ⟨m, hm⟩ := hH; exact ⟨m, he.trans hm⟩⟩
        rcases lt_or_gt_of_ne (mul_ne_zero (sub_ne_zero.2 hx) (sub_ne_zero.2 hy)) with
          hneg | hpos
        · exact hB k hk (Or.inr ⟨hH, hV, hneg⟩)
        · exact hA k hk (Or.inr ⟨hH, hV, hpos⟩)
      · exact h1
  rcases hwall 0 with h0 | h0
  · refine Or.inl fun k hk => ?_
    have hall : ∀ k : ℕ, k ≤ N → IsVert c ((k : ℝ) / N) := by
      intro k
      induction k with
      | zero => exact fun _ => h0
      | succ k ih =>
        intro hk
        have h1 := (hstep k (by omega)).1 (ih (by omega))
        push_cast
        exact h1
    exact hall k hk.le
  · refine Or.inr fun k hk => ?_
    have hall : ∀ k : ℕ, k ≤ N → IsHoriz c ((k : ℝ) / N) := by
      intro k
      induction k with
      | zero => exact fun _ => h0
      | succ k ih =>
        intro hk
        have h1 := (hstep k (by omega)).2 (ih (by omega))
        push_cast
        exact h1
    exact hall k hk.le

/-- A curve in normal position without corner arcs has exactly one wall point in a period: its
arcs join opposite sides of the unit square, their chords are disjoint, so the next wall point
is a monotone function of the wall point, and the curve closes up after one arc. -/
theorem IsNormal.eq_one_of_no_corner {N : ℕ} {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (h : IsNormal N c w)
    (ha : arcCount N (IsAlpha c) = 0) (hb : arcCount N (IsBeta c) = 0) : N = 1 := by
  rcases h.forall_isVert_or_forall_isHoriz ha hb with hV | hH
  · exact h.isWallCurve.eq_one hV
  · exact h.isWallCurve.symm.eq_one hH

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- **The straight move to a line.** A curve in normal position with one wall point in a
period, which lies in the same unit squares and on the same walls as the straight line from its
wall point in the direction of its period and crosses the wall in the direction of the line,
has a multiple of the class of the curve of this slope as its class. -/
theorem IsNormal.pClass_of_line {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (h : IsNormal 1 c w)
    (hw : IsCoprime w.1 w.2) (hoff : ∀ s : ℝ, c 0 + s • ((w.1 : ℝ), (w.2 : ℝ)) ∉ lattice)
    (hwall : ∀ s : ℝ, IsWall (fun s : ℝ => c 0 + s • ((w.1 : ℝ), (w.2 : ℝ))) s → ∃ k : ℤ, s = k)
    (hfl : ∀ s : ℝ, ⌊(c s).1⌋ = ⌊(c 0).1 + s * w.1⌋ ∧ ⌊(c s).2⌋ = ⌊(c 0).2 + s * w.2⌋)
    {ν : ℝ × ℝ →L[ℝ] ℝ} (hν : 0 < ν (deriv c 0)) (hν' : 0 < ν ((w.1 : ℝ), (w.2 : ℝ))) :
    ∃ r : R, pClass o' R A ![c] = r • slopeClass o' R A w := by
  have hc' : IsPLoop (fun s : ℝ => c 0 + s • ((w.1 : ℝ), (w.2 : ℝ))) w := isPLoop_line hw hoff
  have hWc : ∀ s, IsWall c s ↔ ∃ k : ℤ, s = k := fun s => by simpa using h.2.2.2.1 s
  have hd : deriv (fun s : ℝ => c 0 + s • ((w.1 : ℝ), (w.2 : ℝ))) 0 = ((w.1 : ℝ), (w.2 : ℝ)) := by
    have h1 := (((hasDerivAt_id (0 : ℝ)).smul_const ((w.1 : ℝ), (w.2 : ℝ))).const_add
      (c 0)).deriv
    rwa [one_smul] at h1
  have hW : ∀ s, IsWall c s → c 0 + s • ((w.1 : ℝ), (w.2 : ℝ)) = c s := by
    intro s hs
    obtain ⟨k, rfl⟩ := (hWc s).1 hs
    have h1 := apply_add_intCast_eq_add_smul h.2.1.2.1 k 0
    rw [zero_add] at h1
    exact h1.symm
  have hmove : LMove c fun s : ℝ => c 0 + s • ((w.1 : ℝ), (w.2 : ℝ)) :=
    lMove_of_wall_points h.2.1 hc' hW (fun s hs hs' => hs ((hWc s).2 (hwall s hs')))
      (fun s => ⟨(hfl s).1.symm, (hfl s).2.symm⟩) ((hWc 0).2 ⟨0, by simp⟩) hν
      (by rw [hd]; exact hν')
  obtain ⟨r, hr⟩ := exists_smul_pClass_of_lMove o' R A (isPMulti_single h.2.1)
    (isPMulti_single hc') (fun i => by simpa using hmove)
  exact ⟨r, by rw [hr, pClass_line o' R A hw hoff]⟩

/-- **Curves parallel to a wall.**  A curve in normal position without corner arcs crosses the
walls of one direction only, once in a period; it advances by `(±1, 0)` or `(0, ±1)` and its
class is a multiple of the class of the curve of this slope. -/
theorem IsNormal.pClass_of_no_corner {N : ℕ} {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (h : IsNormal N c w)
    (ha : arcCount N (IsAlpha c) = 0) (hb : arcCount N (IsBeta c) = 0) :
    IsCoprime w.1 w.2 ∧ ∃ r : R, pClass o' R A ![c] = r • slopeClass o' R A w := by
  have hN : N = 1 := h.eq_one_of_no_corner ha hb
  subst hN
  have hwc := h.isWallCurve
  have hdiff : DifferentiableAt ℝ c 0 := (h.2.1.1.differentiable (by simp)) 0
  rcases h.forall_isVert_or_forall_isHoriz ha hb with hV | hH
  · obtain ⟨hu, hfx, hfy, hder, hwx, hwy⟩ := hwc.line hV
    have hw : IsCoprime w.1 w.2 := ⟨w.1, 0, by rw [zero_mul, add_zero]; exact hu⟩
    have hu' : (w.1 : ℝ) * w.1 = 1 := by exact_mod_cast hu
    refine ⟨hw, h.pClass_of_line o' R A hw (fun s hs => ?_) (fun s hs => ?_)
      (fun s => ⟨hfx s, hfy s⟩) (ν := (w.1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) ?_ ?_⟩
    · obtain ⟨-, n, hn⟩ := mem_lattice_iff_exists_int.1 hs
      exact hwy s n hn
    · rcases hs with ⟨m, hm⟩ | ⟨n, hn⟩
      · exact hwx s ⟨m, hm⟩
      · exact absurd hn (hwy s n)
    · rw [deriv_fst_of_differentiableAt hdiff] at hder
      exact hder
    · show 0 < (w.1 : ℝ) * (w.1 : ℝ)
      rw [hu']
      exact one_pos
  · obtain ⟨hu, hfy, hfx, hder, hwy, hwx⟩ := hwc.symm.line hH
    have hw : IsCoprime w.1 w.2 := ⟨0, w.2, by rw [zero_mul, zero_add]; exact hu⟩
    have hu' : (w.2 : ℝ) * w.2 = 1 := by exact_mod_cast hu
    refine ⟨hw, h.pClass_of_line o' R A hw (fun s hs => ?_) (fun s hs => ?_)
      (fun s => ⟨hfx s, hfy s⟩) (ν := (w.2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) ?_ ?_⟩
    · obtain ⟨⟨m, hm⟩, -⟩ := mem_lattice_iff_exists_int.1 hs
      exact hwx s m hm
    · rcases hs with ⟨m, hm⟩ | ⟨n, hn⟩
      · exact absurd hm (hwx s m)
      · exact hwy s ⟨n, hn⟩
    · rw [deriv_snd_of_differentiableAt hdiff] at hder
      exact hder
    · show 0 < (w.2 : ℝ) * (w.2 : ℝ)
      rw [hu']
      exact one_pos

end Skein.Punctured
