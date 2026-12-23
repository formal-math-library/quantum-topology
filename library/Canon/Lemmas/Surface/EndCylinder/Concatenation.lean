/-
Concatenation of maps defined on consecutive slabs of a product with the real line.
-/
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Concatenation along the real line

Let `c 0 < c 1 < …` be an unbounded sequence of real numbers and `κ n : ℝ × X → F` a sequence of
maps, where `κ n` is meant to be used on the slab `c n ≤ s ≤ c (n + 1)`.  Their *concatenation*
`Topology.slabConcat c κ` is the map which on the slab `c n ≤ s < c (n + 1)` is `κ n`, and below
`c 0` is `κ 0`.  If consecutive maps agree on a neighbourhood of the level between their slabs,
then the concatenation agrees with one of the `κ n` near every point, so it inherits every
property of the `κ n` which only depends on germs: continuity, smoothness, being a local
diffeomorphism.  If moreover each `κ n` is injective on its slab and the images of different
slabs only meet along the levels between consecutive slabs, the concatenation is injective on the
half space `c 0 ≤ s`.

This is the form in which an end of an open surface, exhausted by annuli each of which is a
cylinder, is seen to be a half-open cylinder.

## Main definitions

* `Topology.slabIndex c s`: the index `n` of the slab `c n ≤ s < c (n + 1)` containing `s`.
* `Topology.slabConcat c κ`: the concatenation of the maps `κ n`.

## Main results

* `Topology.slabConcat_eventuallyEq`: near every point the concatenation is one of the `κ n`.
* `Topology.slabConcat_of_mem`: on the closed slab `c n ≤ s ≤ c (n + 1)` the concatenation is
  `κ n`.
* `Topology.injOn_slabConcat`: injectivity on the half space `c 0 ≤ s`.
* `Topology.image_slabConcat`: the image of the half space is the union of the images of the
  slabs.
-/

open Set Filter Topology

namespace Topology

variable {X F : Type*}

open Classical in
/-- The index of the slab containing `s`: the least `n` with `s < c (n + 1)`, and `0` if there
is none.  For a strictly increasing unbounded sequence `c` and `c 0 ≤ s` it is the `n` with
`c n ≤ s < c (n + 1)`. -/
noncomputable def slabIndex (c : ℕ → ℝ) (s : ℝ) : ℕ :=
  if h : ∃ n, s < c (n + 1) then Nat.find h else 0

/-- The concatenation of a sequence of maps `κ n : ℝ × X → F` along the levels `c n`: at a point
`(s, x)` it is `κ n (s, x)` for the index `n` of the slab containing `s`. -/
noncomputable def slabConcat (c : ℕ → ℝ) (κ : ℕ → ℝ × X → F) (p : ℝ × X) : F :=
  κ (slabIndex c p.1) p

variable {c : ℕ → ℝ} {κ : ℕ → ℝ × X → F}

/-- A real number lies below the upper level of its slab. -/
theorem lt_of_slabIndex (hu : ∀ s : ℝ, ∃ n, s < c (n + 1)) (s : ℝ) :
    s < c (slabIndex c s + 1) := by
  classical
  unfold slabIndex
  rw [dif_pos (hu s)]
  exact Nat.find_spec (hu s)

/-- The slab `c n ≤ s < c (n + 1)` has index `n`. -/
theorem slabIndex_eq (hc : StrictMono c) {s : ℝ} {n : ℕ} (h1 : c n ≤ s) (h2 : s < c (n + 1)) :
    slabIndex c s = n := by
  classical
  unfold slabIndex
  rw [dif_pos ⟨n, h2⟩]
  refine (Nat.find_eq_iff _).2 ⟨h2, fun m hm hlt => ?_⟩
  have : c (m + 1) ≤ c n := hc.monotone (Nat.succ_le_of_lt hm)
  linarith

/-- Below the level `c 1` the index is `0`. -/
theorem slabIndex_eq_zero {s : ℝ} (h : s < c 1) : slabIndex c s = 0 := by
  classical
  unfold slabIndex
  rw [dif_pos ⟨0, h⟩]
  exact (Nat.find_eq_zero _).2 h

/-- A real number above the level `c 0` lies above the lower level of its slab. -/
theorem le_of_slabIndex (hu : ∀ s : ℝ, ∃ n, s < c (n + 1)) {s : ℝ} (h0 : c 0 ≤ s) :
    c (slabIndex c s) ≤ s := by
  classical
  rcases Nat.eq_zero_or_pos (slabIndex c s) with h | h
  · rw [h]
    exact h0
  · obtain ⟨k, hk⟩ : ∃ k, slabIndex c s = k + 1 := ⟨slabIndex c s - 1, by omega⟩
    rw [hk]
    by_contra hlt
    have hfind : slabIndex c s = Nat.find (hu s) := by
      unfold slabIndex
      rw [dif_pos (hu s)]
    have hmin := Nat.find_min (hu s) (m := k) (by omega)
    exact hmin (not_le.1 hlt)

/-- Below the level `c 1` the concatenation is `κ 0`. -/
theorem slabConcat_of_lt {p : ℝ × X} (h : p.1 < c 1) : slabConcat c κ p = κ 0 p := by
  unfold slabConcat
  rw [slabIndex_eq_zero h]

/-- On the half-open slab `c n ≤ s < c (n + 1)` the concatenation is `κ n`. -/
theorem slabConcat_of_mem_Ico (hc : StrictMono c) {p : ℝ × X} {n : ℕ} (h1 : c n ≤ p.1)
    (h2 : p.1 < c (n + 1)) : slabConcat c κ p = κ n p := by
  unfold slabConcat
  rw [slabIndex_eq hc h1 h2]

section Seam

variable {ε : ℕ → ℝ}

/-- **On the closed slab `c n ≤ s ≤ c (n + 1)` the concatenation is `κ n`**, provided
consecutive maps agree near the level between their slabs. -/
theorem slabConcat_of_mem (hc : StrictMono c) (hε : ∀ n, 0 < ε n)
    (hseam : ∀ n, ∀ p : ℝ × X, |p.1 - c (n + 1)| < ε (n + 1) → κ n p = κ (n + 1) p)
    {p : ℝ × X} {n : ℕ} (h1 : c n ≤ p.1) (h2 : p.1 ≤ c (n + 1)) :
    slabConcat c κ p = κ n p := by
  rcases h2.lt_or_eq with h2 | h2
  · exact slabConcat_of_mem_Ico hc h1 h2
  · rw [slabConcat_of_mem_Ico hc (n := n + 1) h2.ge (h2 ▸ hc (Nat.lt_succ_self (n + 1)))]
    exact (hseam n p (by rw [h2, sub_self, abs_zero]; exact hε (n + 1))).symm

/-- **Near every point the concatenation is one of the maps.**  If consecutive maps agree near
the level between their slabs, the concatenation agrees near each point `p₀` with the map `κ n`
of the slab of `p₀`. -/
theorem slabConcat_eventuallyEq [TopologicalSpace X] (hc : StrictMono c)
    (hu : ∀ s : ℝ, ∃ n, s < c (n + 1)) (hε : ∀ n, 0 < ε n)
    (hseam : ∀ n, ∀ p : ℝ × X, |p.1 - c (n + 1)| < ε (n + 1) → κ n p = κ (n + 1) p)
    (p₀ : ℝ × X) : slabConcat c κ =ᶠ[𝓝 p₀] κ (slabIndex c p₀.1) := by
  have hlt := lt_of_slabIndex hu p₀.1
  rcases Nat.eq_zero_or_pos (slabIndex c p₀.1) with h | h
  · -- the first slab and everything below it
    rw [h] at hlt ⊢
    have hopen : IsOpen {p : ℝ × X | p.1 < c 1} := isOpen_lt continuous_fst continuous_const
    filter_upwards [hopen.mem_nhds hlt] with p hp
    exact slabConcat_of_lt hp
  · obtain ⟨k, hk⟩ : ∃ k, slabIndex c p₀.1 = k + 1 := ⟨slabIndex c p₀.1 - 1, by omega⟩
    rw [hk] at hlt ⊢
    have hle : c (k + 1) ≤ p₀.1 := by
      by_contra hcon
      have h0 : slabIndex c p₀.1 ≤ k := by
        classical
        unfold slabIndex
        rw [dif_pos (hu p₀.1)]
        exact Nat.find_min' (hu p₀.1) (not_le.1 hcon)
      omega
    rcases hle.lt_or_eq with hlt' | heq
    · -- a point strictly inside a slab
      have hopen : IsOpen {p : ℝ × X | c (k + 1) < p.1 ∧ p.1 < c (k + 1 + 1)} :=
        (isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_fst continuous_const)
      filter_upwards [hopen.mem_nhds ⟨hlt', hlt⟩] with p hp
      exact slabConcat_of_mem_Ico hc hp.1.le hp.2
    · -- a point on the level between two slabs
      have hopen : IsOpen {p : ℝ × X | |p.1 - c (k + 1)| < ε (k + 1) ∧ c k < p.1 ∧
          p.1 < c (k + 1 + 1)} :=
        (isOpen_lt ((continuous_fst.sub continuous_const).abs) continuous_const).inter
          ((isOpen_lt continuous_const continuous_fst).inter
            (isOpen_lt continuous_fst continuous_const))
      have hmem : p₀ ∈ {p : ℝ × X | |p.1 - c (k + 1)| < ε (k + 1) ∧ c k < p.1 ∧
          p.1 < c (k + 1 + 1)} := by
        refine ⟨?_, ?_, hlt⟩
        · rw [← heq, sub_self, abs_zero]
          exact hε (k + 1)
        · rw [← heq]
          exact hc (Nat.lt_succ_self k)
      filter_upwards [hopen.mem_nhds hmem] with p hp
      rcases lt_or_ge p.1 (c (k + 1)) with hp1 | hp1
      · rw [slabConcat_of_mem_Ico hc hp.2.1.le hp1]
        exact hseam k p hp.1
      · exact slabConcat_of_mem_Ico hc hp1 hp.2.2

/-- **The concatenation is injective above the level `c 0`**, if each map is injective on its
closed slab and the images of two different slabs only meet along the level between them, when
they are consecutive. -/
theorem injOn_slabConcat (hc : StrictMono c) (hu : ∀ s : ℝ, ∃ n, s < c (n + 1))
    (hε : ∀ n, 0 < ε n)
    (hseam : ∀ n, ∀ p : ℝ × X, |p.1 - c (n + 1)| < ε (n + 1) → κ n p = κ (n + 1) p)
    (hinj : ∀ n, InjOn (κ n) {p : ℝ × X | c n ≤ p.1 ∧ p.1 ≤ c (n + 1)})
    (hsep : ∀ m n, m < n → ∀ p q : ℝ × X, c m ≤ p.1 → p.1 ≤ c (m + 1) → c n ≤ q.1 →
      q.1 ≤ c (n + 1) → κ m p = κ n q → n = m + 1 ∧ q.1 = c n) :
    InjOn (slabConcat c κ) {p : ℝ × X | c 0 ≤ p.1} := by
  have key : ∀ p q : ℝ × X, c 0 ≤ p.1 → c 0 ≤ q.1 → slabIndex c p.1 ≤ slabIndex c q.1 →
      slabConcat c κ p = slabConcat c κ q → p = q := by
    intro p q hp hq hle hpq
    have hp1 := le_of_slabIndex hu hp
    have hp2 := lt_of_slabIndex hu p.1
    have hq1 := le_of_slabIndex hu hq
    have hq2 := lt_of_slabIndex hu q.1
    unfold slabConcat at hpq
    rcases hle.lt_or_eq with hlt | heq
    · obtain ⟨hn, hqc⟩ := hsep _ _ hlt p q hp1 hp2.le hq1 hq2.le hpq
      rw [hn] at hpq hqc
      have hq' : κ (slabIndex c p.1) q = κ (slabIndex c p.1 + 1) q :=
        hseam _ q (by rw [hqc, sub_self, abs_zero]; exact hε _)
      exact hinj _ ⟨hp1, hp2.le⟩ ⟨hqc ▸ (hc (Nat.lt_succ_self _)).le, hqc.le⟩ (hpq.trans hq'.symm)
    · rw [← heq] at hpq hq1 hq2
      exact hinj _ ⟨hp1, hp2.le⟩ ⟨hq1, hq2.le⟩ hpq
  intro p hp q hq hpq
  rcases le_total (slabIndex c p.1) (slabIndex c q.1) with h | h
  · exact key p q hp hq h hpq
  · exact (key q p hq hp h hpq.symm).symm

/-- **The image of the half space above the level `c 0`** under the concatenation is the union
of the images of the closed slabs. -/
theorem image_slabConcat (hc : StrictMono c) (hu : ∀ s : ℝ, ∃ n, s < c (n + 1))
    (hε : ∀ n, 0 < ε n)
    (hseam : ∀ n, ∀ p : ℝ × X, |p.1 - c (n + 1)| < ε (n + 1) → κ n p = κ (n + 1) p) :
    slabConcat c κ '' {p : ℝ × X | c 0 ≤ p.1} =
      ⋃ n, κ n '' {p : ℝ × X | c n ≤ p.1 ∧ p.1 ≤ c (n + 1)} := by
  refine Subset.antisymm ?_ (iUnion_subset fun n => ?_)
  · rintro _ ⟨p, hp, rfl⟩
    exact mem_iUnion.2 ⟨slabIndex c p.1, p,
      ⟨le_of_slabIndex hu hp, (lt_of_slabIndex hu p.1).le⟩, rfl⟩
  · rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩
    exact ⟨p, (hc.monotone (Nat.zero_le n)).trans h1, slabConcat_of_mem hc hε hseam h1 h2⟩

end Seam

end Topology
