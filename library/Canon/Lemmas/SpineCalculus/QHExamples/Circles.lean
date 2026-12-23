/-
Families of tubed circles for tests of tame links.
-/
import Canon.Lemmas.Knot.StandardTube
import Canon.Lemmas.Knot.TubeNeighbourhood
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Instances.Rat

/-!
# Tubed circles

The round circle of the horizontal plane and its translates have tubes in Euclidean 3-space. One
translate touches it in a point, the vertical translates by multiples of `3` miss each other. The
core circle of one slice of `(S¹ × D²) × ℚ` has an injective solid torus around it and no tube.

## Main results

* `SpineCalculus.Circles.isTube_circleAt`: the translated standard tube.
* `SpineCalculus.Circles.touching`: two circles with one common point, cut apart by it.
* `SpineCalculus.Circles.not_isTube_slice`: the core of a slice has no tube.
-/

noncomputable section

open Set Topology Metric

namespace SpineCalculus.Circles

/-- Euclidean 3-space. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The core circle of the solid torus. -/
abbrev core : Set (Circle × closedBall (0 : ℂ) 1) := {p | (p.2 : ℂ) = 0}

/-- The round circle of the horizontal plane, translated by `c`. -/
def circleAt (c : Space3) : Set Space3 := (fun x => c + Knot.standardTube x) '' core

theorem isTube_circleAt (c : Space3) :
    Knot.IsTube (circleAt c) fun x => c + Knot.standardTube x :=
  Knot.IsTube.of_isEmbedding ((continuous_const.add Knot.continuous_standardTube).isClosedEmbedding
    fun _ _ h => Knot.injective_standardTube (add_left_cancel h)).isEmbedding rfl

theorem mem_circleAt {c p : Space3} :
    p ∈ circleAt c ↔ (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 = 1 ∧ p 2 = c 2 := by
  constructor
  · rintro ⟨⟨z, w⟩, hw, rfl⟩
    have hw' : (w : ℂ) = 0 := hw
    simpa [Knot.standardTube, hw'] using Knot.circle_re_sq_add_im_sq z
  · rintro ⟨h1, h2⟩
    refine ⟨(⟨⟨p 0 - c 0, p 1 - c 1⟩, mem_sphere_zero_iff_norm.2 ?_⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩), rfl, ?_⟩
    · rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]
      linarith
    · ext i
      fin_cases i <;> simp [Knot.standardTube, h2]

/-- The vertical translate by `3 m`. -/
def level (m : ℕ) : Set Space3 := circleAt !₂[0, 0, 3 * (m : ℝ)]

theorem mem_level {m : ℕ} {p : Space3} :
    p ∈ level m ↔ p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = 3 * (m : ℝ) := by
  simp [level, mem_circleAt]

theorem disjoint_level {m k : ℕ} (h : m ≠ k) : Disjoint (level m) (level k) :=
  disjoint_left.2 fun p hm hk => h (by
    have := (mem_level.1 hm).2.symm.trans (mem_level.1 hk).2
    exact_mod_cast (mul_left_cancel₀ (by norm_num : (3 : ℝ) ≠ 0) this))

/-- Two levels together are not connected. -/
theorem not_isPreconnected_levels : ¬ IsPreconnected (level 0 ∪ level 1) := by
  intro h
  have hc : Continuous fun p : Space3 => p 2 := PiLp.continuous_apply 2 _ 2
  have mem : ∀ m : ℕ, (!₂[1, 0, 3 * (m : ℝ)] : Space3) ∈ level m := fun m =>
    mem_level.2 (by simp)
  obtain ⟨p, hp, h1, h2⟩ := h {p : Space3 | p 2 < 1} {p : Space3 | 1 < p 2}
    (isOpen_lt hc continuous_const) (isOpen_lt continuous_const hc)
    (fun p hp => by
      rcases hp with hp | hp
      · exact Or.inl (by simp [(mem_level.1 hp).2])
      · exact Or.inr (by simp [(mem_level.1 hp).2]))
    ⟨_, Or.inl (mem 0), by simp⟩ ⟨_, Or.inr (mem 1), by simp⟩
  simp only [mem_ofPred_eq] at h1 h2
  linarith

/-- The levels together are unbounded. -/
theorem not_isBounded_levels : ¬ Bornology.IsBounded (⋃ m, level m) := by
  intro h
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 h
  obtain ⟨m, hm⟩ := exists_nat_gt C
  have := hC !₂[1, 0, 3 * (m : ℝ)] (mem_iUnion.2 ⟨m, mem_level.2 (by simp)⟩)
  have h2 := PiLp.norm_apply_le (!₂[1, 0, 3 * (m : ℝ)] : Space3) 2
  simp at h2
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- The circle and its translate by `(2, 0, 0)`. -/
def touching : Set Space3 := circleAt 0 ∪ circleAt !₂[2, 0, 0]

/-- The point where they touch. -/
def touchPoint : Space3 := !₂[1, 0, 0]

/-- A continuous image of the circle is connected. -/
theorem isPreconnected_circleAt (c : Space3) : IsPreconnected (circleAt c) := by
  have e : circleAt c = range fun z : Circle =>
      c + Knot.standardTube (z, ⟨0, mem_closedBall_self zero_le_one⟩) := by
    ext p
    constructor
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      exact ⟨z, by rw [show w = ⟨0, mem_closedBall_self zero_le_one⟩ from Subtype.ext hw]⟩
    · rintro ⟨z, rfl⟩
      exact ⟨_, rfl, rfl⟩
  rw [e]
  exact isPreconnected_range
    (continuous_const.add
      (Knot.continuous_standardTube.comp (continuous_id.prodMk continuous_const)))

theorem isPreconnected_touching : IsPreconnected touching :=
  (isPreconnected_circleAt _).union touchPoint (mem_circleAt.2 (by simp [touchPoint]))
    (mem_circleAt.2 (by simp [touchPoint]; norm_num)) (isPreconnected_circleAt _)

theorem not_isPreconnected_touching_diff : ¬ IsPreconnected (touching \ {touchPoint}) := by
  intro h
  have hc : Continuous fun p : Space3 => p 0 := PiLp.continuous_apply 2 _ 0
  obtain ⟨p, hp, h1, h2⟩ := h {p : Space3 | p 0 < 1} {p : Space3 | 1 < p 0}
    (isOpen_lt hc continuous_const) (isOpen_lt continuous_const hc)
    (fun p hp => by
      obtain ⟨hp, hne⟩ := hp
      rcases lt_trichotomy (p 0) 1 with h | h | h
      · exact Or.inl h
      · refine absurd ?_ hne
        rw [mem_singleton_iff]
        ext i
        rcases hp with hp | hp <;> obtain ⟨e1, e2⟩ := mem_circleAt.1 hp <;>
          fin_cases i <;> simp [touchPoint, h] at e1 e2 ⊢ <;> nlinarith
      · exact Or.inr h)
    ⟨!₂[-1, 0, 0], ⟨Or.inl (mem_circleAt.2 (by simp)), fun e => by
      have := congrArg (fun v : Space3 => v 0) e
      simp [touchPoint] at this
      norm_num at this⟩, by simp⟩
    ⟨!₂[3, 0, 0], ⟨Or.inr (mem_circleAt.2 (by simp; norm_num)), fun e => by
      have := congrArg (fun v : Space3 => v 0) e
      simp [touchPoint] at this⟩, by simp⟩
  simp only [mem_ofPred_eq] at h1 h2
  linarith

/-- The circle without one of its points is connected. -/
theorem isPreconnected_compl_circle (z : Circle) : IsPreconnected ({z}ᶜ : Set Circle) := by
  obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = z := ⟨_, Circle.exp_arg z⟩
  have e : ({Circle.exp a}ᶜ : Set Circle) = Circle.exp '' Ioo a (a + 2 * Real.pi) := by
    ext y
    constructor
    · intro hy
      obtain ⟨b, rfl⟩ : ∃ b, Circle.exp b = y := ⟨_, Circle.exp_arg y⟩
      have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
      refine ⟨toIcoMod hpi a b, ⟨lt_of_le_of_ne (left_le_toIcoMod hpi a b) fun h => hy ?_,
        toIcoMod_lt_right hpi a b⟩, ?_⟩
      · rw [mem_singleton_iff, h]
        exact Circle.exp_eq_exp.2 ⟨toIcoDiv hpi a b, by
          rw [toIcoMod, zsmul_eq_mul]; ring⟩
      · exact Circle.exp_eq_exp.2 ⟨-toIcoDiv hpi a b, by
          rw [toIcoMod, zsmul_eq_mul]; push_cast; ring⟩
    · rintro ⟨b, ⟨h1, h2⟩, rfl⟩ h
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
      have hk0 : (0 : ℝ) < k ∧ (k : ℝ) < 1 := by
        constructor <;> nlinarith [Real.pi_pos]
      norm_cast at hk0
      omega
  rw [e]
  exact isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn

/-- A tubed circle without one of its points is connected. -/
theorem isPreconnected_diff_of_isTube {M : Type*} [TopologicalSpace M] {K : Set M}
    {ν : Circle × closedBall (0 : ℂ) 1 → M} (h : Knot.IsTube K ν) {p : M} (hp : p ∈ K) :
    IsPreconnected (K \ {p}) := by
  let o : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨⟨z, w⟩, hw, rfl⟩ := h.2.1.symm ▸ hp
  have hw' : w = o := Subtype.ext hw
  subst hw'
  have e : K \ {ν (z, o)} = (fun y => ν (y, o)) '' {z}ᶜ := by
    ext q
    constructor
    · rintro ⟨hq, hne⟩
      obtain ⟨⟨y, v⟩, hv, rfl⟩ := h.2.1.symm ▸ hq
      obtain rfl : v = o := Subtype.ext hv
      exact ⟨y, fun hy => hne (by rw [mem_singleton_iff] at hy ⊢; rw [hy]), rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨h.2.1 ▸ ⟨_, rfl, rfl⟩, fun he => hy (congrArg Prod.fst (h.1.injective he))⟩
  rw [e]
  exact (isPreconnected_compl_circle z).image _
    (h.1.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn

theorem nonempty_of_isTube {M : Type*} [TopologicalSpace M] {K : Set M}
    {ν : Circle × closedBall (0 : ℂ) 1 → M} (h : Knot.IsTube K ν) : K.Nonempty :=
  ⟨_, h.2.1 ▸ mem_image_of_mem ν
    (rfl : ((1, ⟨0, mem_closedBall_self zero_le_one⟩) : Circle × closedBall (0 : ℂ) 1) ∈ core)⟩

theorem isCompact_of_isTube {M : Type*} [TopologicalSpace M] {K : Set M}
    {ν : Circle × closedBall (0 : ℂ) 1 → M} (h : Knot.IsTube K ν) : IsCompact K :=
  h.2.1 ▸ (isClosed_eq (continuous_subtype_val.comp continuous_snd)
    continuous_const).isCompact.image h.1.continuous

theorem isPreconnected_of_isTube {M : Type*} [TopologicalSpace M] {K : Set M}
    {ν : Circle × closedBall (0 : ℂ) 1 → M} (h : Knot.IsTube K ν) : IsPreconnected K := by
  have e : core = range fun z : Circle =>
      ((z, ⟨0, mem_closedBall_self zero_le_one⟩) : Circle × closedBall (0 : ℂ) 1) := by
    ext ⟨z, w⟩
    exact ⟨fun hw => ⟨z, Prod.ext rfl (Subtype.ext (Eq.symm hw))⟩, fun ⟨y, hy⟩ => by rw [← hy]; rfl⟩
  exact h.2.1 ▸ (e ▸ isPreconnected_range (continuous_id.prodMk continuous_const)).image _
    h.1.continuous.continuousOn

/-- A connected union of finitely many disjoint closed non-empty sets has one of them. -/
theorem eq_of_isPreconnected_iUnion {M ι : Type*} [TopologicalSpace M] [Finite ι] {K : ι → Set M}
    (hK : ∀ i, IsClosed (K i)) (hne : ∀ i, (K i).Nonempty)
    (hd : Pairwise fun i j => Disjoint (K i) (K j)) (hU : IsPreconnected (⋃ i, K i)) (i j : ι) :
    i = j := by
  by_contra hij
  obtain ⟨p, hp⟩ := hne i
  obtain ⟨q, hq⟩ := hne j
  obtain ⟨r, -, h1, h2⟩ := (isPreconnected_closed_iff.1 hU) (K i) (⋃ k : {k // k ≠ i}, K k) (hK i)
    (isClosed_iUnion_of_finite fun k => hK _) (fun r hr => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hr
      rcases eq_or_ne k i with rfl | hki
      · exact Or.inl hk
      · exact Or.inr (mem_iUnion.2 ⟨⟨k, hki⟩, hk⟩))
    ⟨p, mem_iUnion.2 ⟨i, hp⟩, hp⟩
    ⟨q, mem_iUnion.2 ⟨j, hq⟩, mem_iUnion.2 ⟨⟨j, Ne.symm hij⟩, hq⟩⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 h2
  exact disjoint_left.1 (hd k.2.symm) h1 hk

/-- A space whose slices are solid tori. -/
abbrev Slices : Type := (Circle × closedBall (0 : ℂ) 1) × ℚ

/-- The core of the slice over `0`. -/
def sliceCore : Set Slices := (fun x => (x, (0 : ℚ))) '' core

/-- Every subset of it has no tube: a connected range stays in one slice. -/
theorem not_isTube_slice {K : Set Slices} (hK : K ⊆ sliceCore)
    (ν : Circle × closedBall (0 : ℂ) 1 → Slices) : ¬ Knot.IsTube K ν := by
  intro h
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall 0 1).isPreconnected
  have hs : ∀ y, (ν y).2 = 0 := fun y => by
    let o : Circle × closedBall (0 : ℂ) 1 := (1, ⟨0, mem_closedBall_self zero_le_one⟩)
    obtain ⟨x, -, hx⟩ := hK (h.2.1 ▸ mem_image_of_mem ν (rfl : o ∈ core))
    have hsub := (isPreconnected_range (continuous_snd.comp h.1.continuous)).subsingleton
    refine ((hsub ⟨y, rfl⟩ ⟨o, rfl⟩ : (ν y).2 = (ν o).2)).trans ?_
    rw [← hx]
  obtain ⟨O, hO, hKO, hOr⟩ := mem_nhdsSet_iff_exists.1 h.2.2
  have hmem : ν (1, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ O :=
    hKO (h.2.1 ▸ mem_image_of_mem ν rfl)
  set p := ν (1, ⟨0, mem_closedBall_self zero_le_one⟩)
  have ht : Filter.Tendsto (fun k : ℕ => ((p.1, ((k : ℚ) + 1)⁻¹) : Slices)) Filter.atTop (𝓝 p) := by
    have hp : p = (p.1, 0) := Prod.ext rfl (hs _)
    rw [hp]
    refine tendsto_const_nhds.prodMk_nhds ?_
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℚ)
  obtain ⟨k, hk⟩ := (ht.eventually_mem (hO.mem_nhds hmem)).exists
  obtain ⟨y, hy⟩ := hOr hk
  have := (hs y).symm.trans (congrArg Prod.snd hy)
  have : (0 : ℚ) < ((k : ℚ) + 1)⁻¹ := by positivity
  linarith

end SpineCalculus.Circles
