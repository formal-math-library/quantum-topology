/-
The times at which a circle crosses the dividing circle.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.CircleCuts
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.CutStrip

/-!
# The crossings with the dividing circle

Between consecutive crossings with the dividing circle a circle of the level has pieces in the two
parts in turn, so there is an even number of crossings and every point of a gap on a side of a
strip is the end of a passage through that strip.

## Main definitions

* `Manifold3.SeifertIsotopy.LevelFrame.IsCutTimes`

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsCutTimes.exists_parts`
* `Manifold3.SeifertIsotopy.LevelFrame.IsCutTimes.exists_passage_at`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelFrame

variable {M : Type*} [TopologicalSpace M] [T2Space M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β} {γ : C(ℝ, L)} {n : ℕ} {ν : ℕ → ℝ}

/-- The crossings of a circle with the dividing circle, `n` in a period. -/
structure IsCutTimes (F : LevelFrame L A A' D D' α β) (γ : C(ℝ, L)) (n : ℕ) (ν : ℕ → ℝ) :
    Prop where
  pos : 0 < n
  strictMono : StrictMono ν
  add_period : ∀ p, ν (p + n) = ν p + 1
  mem : ∀ p, (γ (ν p) : M) ∈ D'
  notMem : ∀ p, ∀ t ∈ Ioo (ν p) (ν (p + 1)), (γ t : M) ∉ D'

namespace IsCutTimes

variable (hν : F.IsCutTimes γ n ν)
include hν

omit [T2Space M] in
theorem add_mul_period (p q : ℕ) : ν (p + q * n) = ν p + q := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul, ← add_assoc, hν.add_period, ih]; push_cast; ring

omit [T2Space M] in
theorem succ_le (p : ℕ) : ν (p + 1) ≤ ν p + 1 :=
  hν.add_period p ▸ hν.strictMono.monotone (Nat.add_le_add_left hν.pos p)

variable (hT : F.IsTautCircle γ)
include hT

omit [T2Space M] in
/-- Every crossing is one of the times, moved by a period. -/
theorem exists_eq {τ : ℝ} (hτ : (γ τ : M) ∈ D') : ∃ (p : ℕ) (j : ℤ), τ + j = ν (p + 1) := by
  set j := ⌊τ - ν n⌋
  have h1 : ν n ≤ τ - j := by linarith [Int.floor_le (τ - ν n)]
  have h2 : τ - j < ν (n + n) := by
    rw [hν.add_period n]
    linarith [Int.lt_floor_add_one (τ - ν n)]
  classical
  obtain ⟨p, hp, hp'⟩ : ∃ p, ν p ≤ τ - j ∧ τ - j < ν (p + 1) := by
    have hex : ∃ q, τ - j < ν (n + q) := ⟨n, h2⟩
    obtain ⟨q, hq⟩ : ∃ q, Nat.find hex = q + 1 :=
      ⟨Nat.find hex - 1, by
        have : Nat.find hex ≠ 0 := fun g => by
          have := Nat.find_spec hex
          rw [g, add_zero] at this
          linarith
        omega⟩
    refine ⟨n + q, not_lt.1 (Nat.find_min hex (by omega)), ?_⟩
    have := Nat.find_spec hex
    rwa [hq, ← add_assoc] at this
  have hmem : (γ (τ - j) : M) ∈ D' := by
    rw [← hT.isCrossingCircle.apply_add_int (τ - j) j, sub_add_cancel]
    exact hτ
  rcases hp.eq_or_lt with g | g
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (n := p + n) (by have := hν.pos; omega)
    refine ⟨m, -j + 1, ?_⟩
    rw [← Nat.succ_eq_add_one, ← hm, hν.add_period, g]
    push_cast
    ring
  · exact absurd hmem (hν.notMem p _ ⟨g, hp'⟩)

omit [T2Space M] hT in
/-- The stretches between the crossings are pieces. -/
theorem exists_piece (p : ℕ) :
    ∃ i, i ≠ 0 ∧ F.IsPiece (fun t => (γ t : M)) i (ν p) (ν (p + 1)) := by
  have hlt := hν.strictMono p.lt_succ_self
  have hc : Continuous fun t => (γ t : M) := continuous_subtype_val.comp γ.continuous
  have hA : ∀ t, (γ t : M) ∈ A' := fun t => (F.level_subset (γ t).2).2
  obtain ⟨i, hi, hsub⟩ := F.exists_part_of_isPreconnected
    (isPreconnected_Ioo.image (fun t => (γ t : M)) hc.continuousOn)
    (by rintro _ ⟨t, -, rfl⟩; exact hA t)
    (disjoint_left.2 (by rintro _ ⟨t, ht, rfl⟩; exact hν.notMem p t ht))
  refine ⟨i, hi, hlt, hc.continuousOn, fun t ht => ⟨?_, (γ t).2⟩, hν.mem p, hν.mem _,
    hν.notMem p⟩
  rcases ht.1.eq_or_lt with g | g
  · exact F.mem_part_of_mem hi (hA t) (g ▸ hν.mem p)
  rcases ht.2.eq_or_lt with g' | g'
  · exact F.mem_part_of_mem hi (hA t) (g' ▸ hν.mem _)
  exact hsub (mem_image_of_mem _ ⟨g, g'⟩)

omit [T2Space M] hT in
/-- A piece is in one part only. -/
theorem part_unique {p : ℕ} {i j : Fin 3} (hi : i ≠ 0) (hj : j ≠ 0)
    (h : F.IsPiece (fun t => (γ t : M)) i (ν p) (ν (p + 1)))
    (h' : F.IsPiece (fun t => (γ t : M)) j (ν p) (ν (p + 1))) : i = j := by
  obtain ⟨x, hx⟩ := nonempty_Ioo.2 h.lt
  exact F.eq_of_mem_part hi hj (h.mapsTo (Ioo_subset_Icc_self hx)).1
    (h'.mapsTo (Ioo_subset_Icc_self hx)).1 (hν.notMem p x hx)

omit [T2Space M] in
/-- **The parts in turn.** -/
theorem exists_parts : ∃ τ : ℕ → Fin 3, (∀ p, τ p ≠ 0 ∧
      F.IsPiece (fun t => (γ t : M)) (τ p) (ν p) (ν (p + 1))) ∧
      (∀ p, τ p ≠ τ (p + 1)) ∧ Periodic τ n ∧ Even n := by
  choose τ hτ using hν.exists_piece
  have halt : ∀ p, τ p ≠ τ (p + 1) := fun p => by
    have hγ := hT.isCrossingCircle
    have hinj : InjOn γ (Icc (ν (p + 1) - 1 / 4) (ν (p + 1) + 1 / 4)) := fun x hx y hy e =>
      hγ.eq_of_abs_lt e (abs_lt.2 ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩)
    have hE : (Subtype.val ⁻¹' (Subtype.val '' range γ) : Set L) = range γ :=
      preimage_image_eq _ Subtype.val_injective
    refine F.part_ne_of_crossing γ.continuous (by norm_num : (0 : ℝ) < 1 / 4) hinj
      (E := Subtype.val '' range γ) (fun s => mem_image_of_mem _ (mem_range_self s)) (hν.mem _)
      (by rw [hE]; exact hT.cross_dividing _ (hν.mem _)) (hτ p).1 (hτ (p + 1)).1 ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT (hτ p).2.lt] with t ht
      exact ((hτ p).2.mapsTo (Ioo_subset_Icc_self ht)).1
    · filter_upwards [Ioo_mem_nhdsGT (hτ (p + 1)).2.lt] with t ht
      exact ((hτ (p + 1)).2.mapsTo (Ioo_subset_Icc_self ht)).1
  have hper : Periodic τ n := fun p => by
    obtain ⟨hp0, hp⟩ := hτ (p + n)
    refine hν.part_unique hp0 (hτ p).1 ⟨hν.strictMono p.lt_succ_self,
      (continuous_subtype_val.comp γ.continuous).continuousOn, fun t ht => ?_, hν.mem p, hν.mem _,
      hν.notMem p⟩ (hτ p).2
    have := hp.mapsTo (show t + 1 ∈ Icc _ _ by
      rw [hν.add_period, show p + n + 1 = p + 1 + n by ring, hν.add_period]
      constructor <;> linarith [ht.1, ht.2])
    simp only [hT.isCrossingCircle.periodic t] at this
    exact this
  refine ⟨τ, hτ, halt, hper, ?_⟩
  have key : ∀ p, (τ p = τ 0) ↔ Even p := by
    intro p
    induction p with
    | zero => simp
    | succ p ih =>
      rw [Nat.even_add_one, ← ih]
      have h1 := halt p
      have := (hτ p).1
      have := (hτ (p + 1)).1
      have := (hτ 0).1
      revert h1 this
      omega
  exact (key n).1 (by simpa using hper 0)

omit [T2Space M] in
/-- Every piece of a part between crossings is one of these, moved by a period. -/
theorem exists_eq_piece {i : Fin 3} {a b : ℝ} (h : F.IsPiece (fun t => (γ t : M)) i a b) :
    ∃ (p : ℕ) (j : ℤ), a + j = ν p ∧ b + j = ν (p + 1) := by
  obtain ⟨p, j, hp⟩ := hν.exists_eq hT h.start_mem
  refine ⟨p + 1, j, hp, ?_⟩
  have hmem : ∀ x : ℝ, (γ (x + j) : M) ∈ D' ↔ (γ x : M) ∈ D' := fun x => by
    rw [hT.isCrossingCircle.apply_add_int]
  rcases lt_trichotomy (b + j) (ν (p + 1 + 1)) with g | g | g
  · exact absurd ((hmem b).2 h.end_mem)
      (hν.notMem (p + 1) _ ⟨by linarith [h.lt], g⟩)
  · exact g
  · exfalso
    refine h.notMem (ν (p + 1 + 1) - j) ⟨?_, by linarith⟩ ?_
    · linarith [hν.strictMono (p + 1).lt_succ_self]
    · rw [← hmem, sub_add_cancel]
      exact hν.mem _

/-- **A passage from each point of a gap.** -/
theorem exists_passage_at {k : ℤ} {z : ℂ} (hz : z ∈ stripSides k) (hns : z ∉ spots) {τ : ℝ}
    (hτ : F.chart z = γ τ) : ∃ u w c, F.IsPassage γ k u w c ∧ (c u = z ∨ c w = z) := by
  have hγ := hT.isCrossingCircle
  obtain ⟨r, hr⟩ := exists_edgeX_of_mem hz
  have hτD : (γ τ : M) ∈ D' := by
    rw [← hτ, F.chart_mem_dividing _ hns]
    exact ⟨_, hr.trans (edgeX_eq k r)⟩
  have hk0 : stripPart k ≠ 0 := by unfold stripPart; split_ifs <;> decide
  obtain ⟨p, j, hp⟩ := hν.exists_eq hT hτD
  obtain ⟨T, hT', halt, -, -⟩ := hν.exists_parts hT
  obtain ⟨a, b, hab, hend⟩ : ∃ a b, F.IsPiece (fun t => (γ t : M)) (stripPart k) a b ∧
      b ≤ a + 1 ∧ (τ + j = a ∨ τ + j = b) := by
    by_cases h : T (p + 1) = stripPart k
    · exact ⟨ν (p + 1), _, h ▸ (hT' (p + 1)).2, hν.succ_le _, .inl hp⟩
    · refine ⟨ν p, _, ?_, hν.succ_le p, .inr hp⟩
      have h1 := halt p
      have := (hT' p).1
      have := (hT' (p + 1)).1
      rw [show stripPart k = T p by revert h1 h hk0 this; omega]
      exact (hT' p).2
  obtain ⟨hlen, hend⟩ := hend
  obtain ⟨q, hq⟩ := hT.meets
  have hfin : {x | x ∈ Ioo a b ∧ (γ x : M) ∈ D}.Finite := hγ.finite_times hlen
  -- the passage at that end of the piece
  obtain ⟨u, w, c, k', hc, hk', he, hes⟩ : ∃ u w c k', F.IsPassage γ k' u w c ∧
      stripPart k' = stripPart k ∧ (τ + j = u ∨ τ + j = w) ∧ c (τ + j) ∉ spots := by
    rcases hend with g | g
    · obtain ⟨w, ⟨haw, hwb⟩, hw, hoff⟩ : ∃ w, w ∈ Ioc a b ∧ (w = b ∨ (γ w : M) ∈ D) ∧
          ∀ x ∈ Ioo a w, (γ x : M) ∉ D := by
        rcases eq_empty_or_nonempty {x | x ∈ Ioo a b ∧ (γ x : M) ∈ D} with he | hne
        · exact ⟨b, right_mem_Ioc.2 hab.lt, .inl rfl, fun x hx hD =>
            eq_empty_iff_forall_notMem.1 he x ⟨hx, hD⟩⟩
        · obtain ⟨x, ⟨hx, hxD⟩, hmin⟩ := exists_min_image _ id hfin hne
          exact ⟨x, ⟨hx.1, hx.2.le⟩, .inr hxD, fun y hy hyD =>
            (hmin y ⟨⟨hy.1, hy.2.trans hx.2⟩, hyD⟩).not_gt hy.2⟩
      obtain ⟨k', c, hc, hk', hcu, -⟩ := hab.exists_passage_between hγ hq hk0 le_rfl haw hwb hoff
        (.inl rfl) hw
      exact ⟨a, w, c, k', hc, hk', .inl g,
        g.symm ▸ hcu.not.2 fun hD => hT.triple a hD hab.start_mem⟩
    · obtain ⟨u, ⟨hau, hub⟩, hu, hoff⟩ : ∃ u, u ∈ Ico a b ∧ (u = a ∨ (γ u : M) ∈ D) ∧
          ∀ x ∈ Ioo u b, (γ x : M) ∉ D := by
        rcases eq_empty_or_nonempty {x | x ∈ Ioo a b ∧ (γ x : M) ∈ D} with he | hne
        · exact ⟨a, left_mem_Ico.2 hab.lt, .inl rfl, fun x hx hD =>
            eq_empty_iff_forall_notMem.1 he x ⟨hx, hD⟩⟩
        · obtain ⟨x, ⟨hx, hxD⟩, hmax⟩ := exists_max_image _ id hfin hne
          exact ⟨x, ⟨hx.1.le, hx.2⟩, .inr hxD, fun y hy hyD =>
            (hmax y ⟨⟨hx.1.trans hy.1, hy.2⟩, hyD⟩).not_gt hy.1⟩
      obtain ⟨k', c, hc, hk', -, hcw⟩ := hab.exists_passage_between hγ hq hk0 hau hub le_rfl hoff
        hu (.inl rfl)
      exact ⟨u, b, c, k', hc, hk', .inr g,
        g.symm ▸ hcw.not.2 fun hD => hT.triple b hD hab.end_mem⟩
  obtain ⟨m, rfl⟩ := exists_eq_add_two_mul hk'
  have hcz : F.chart z = F.chart (c (τ + j)) := by
    rw [← hc.eq_chart_end he hes, hτ, hγ.apply_add_int]
  obtain ⟨m', l, hml⟩ := (F.chart_eq_iff _ hns _ hes).1 hcz
  have hmm : m' = m := by
    obtain ⟨r', hr'⟩ : ∃ r', (c (τ + j)).re = edgeX (k + 2 * m) r' := exists_edgeX_of_mem (by
      rcases he with g | g <;> rw [g]
      exacts [hc.left_mem, hc.right_mem])
    have hre := congrArg Complex.re hml
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, hr', hr, edgeX_eq] at hre
    have key : k + 2 * m + (if r' then 1 else 0 : ℤ) = k + (if r then 1 else 0 : ℤ) + 2 * m' := by
      have : ((k + 2 * m + (if r' then 1 else 0 : ℤ) : ℤ) : ℝ) =
          ((k + (if r then 1 else 0 : ℤ) + 2 * m' : ℤ) : ℝ) := by
        push_cast at hre ⊢
        linarith
      exact_mod_cast this
    cases r <;> cases r' <;> simp at key <;> omega
  subst hmm
  have h' := hc.add_lattice (-m') (-l)
  rw [show k + 2 * m' + 2 * -m' = k by ring] at h'
  refine ⟨u, w, _, h', ?_⟩
  rcases he with g | g
  · left; rw [← g, hml]; push_cast; ring
  · right; rw [← g, hml]; push_cast; ring

end IsCutTimes

end Manifold3.SeifertIsotopy.LevelFrame

end
