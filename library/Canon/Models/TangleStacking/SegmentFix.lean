import Canon.Models.TangleStacking.StraightZone

open Set

noncomputable section

namespace TangleStacking

/-- `x` lies on the end segment `[k - ¼, k + ¼]` over slot `k`. -/
def InSeg (k : ℕ) (x : ℝ) : Prop := (k : ℝ) - 1 / 4 ≤ x ∧ x ≤ k + 1 / 4

/-- `x` lies on one of the end segments over the slots `0, …, n - 1`. -/
def InRow (n : ℕ) (x : ℝ) : Prop := ∃ k : Fin n, InSeg k x

/-- Two end segments that meet are the same. -/
theorem eq_of_inSeg {k l : ℕ} {x : ℝ} (hk : InSeg k x) (hl : InSeg l x) : k = l := by
  have h1 : (k : ℝ) < l + 1 := by linarith [hk.1, hl.2]
  have h2 : (l : ℝ) < k + 1 := by linarith [hl.1, hk.2]
  have h1' : k < l + 1 := by exact_mod_cast h1
  have h2' : l < k + 1 := by exact_mod_cast h2
  omega

/-- The gap point `l + ½` lies on no end segment. -/
theorem not_inSeg_half (k l : ℕ) : ¬ InSeg k ((l : ℝ) + 1 / 2) := by
  rintro ⟨h1, h2⟩
  rcases Nat.lt_or_ge l k with h | h
  · have : (l : ℝ) + 1 ≤ k := by exact_mod_cast h
    linarith
  · have : (k : ℝ) ≤ l := by exact_mod_cast h
    linarith

/-- The endpoints and the centre of a segment lie on it. -/
theorem inSeg_left (k : ℕ) : InSeg k ((k : ℝ) - 1 / 4) := ⟨le_rfl, by linarith⟩

/-- The right endpoint of a segment lies on it. -/
theorem inSeg_right (k : ℕ) : InSeg k ((k : ℝ) + 1 / 4) := ⟨by linarith, le_rfl⟩

/-- The centre of a segment lies on it. -/
theorem inSeg_centre (k : ℕ) : InSeg k (k : ℝ) := ⟨by linarith, by linarith⟩

section Row

variable {n : ℕ} {g : ℝ → ℝ} (hg : StrictMono g) (hc : Continuous g)
  (hU : ∀ x, InRow n x → InRow n (g x)) (hU' : ∀ y, InRow n y → ∃ x, InRow n x ∧ g x = y)
include hg hc hU

/-- Each segment goes into the segment of the image of its left endpoint. -/
theorem inSeg_of_inSeg (k : Fin n) {l : ℕ} (hl : InSeg l (g ((k : ℝ) - 1 / 4))) {x : ℝ}
    (hx : InSeg k x) : InSeg l (g x) := by
  obtain ⟨l', hl'⟩ := hU x ⟨k, hx⟩
  rcases Nat.lt_trichotomy l l' with h | h | h
  · exfalso
    have hll : (l : ℝ) + 1 ≤ l' := by exact_mod_cast h
    have hle : g ((k : ℝ) - 1 / 4) ≤ (l : ℝ) + 1 / 2 := by linarith [hl.2]
    have hge : (l : ℝ) + 1 / 2 ≤ g x := by linarith [hl'.1]
    obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc hx.1 hc.continuousOn ⟨hle, hge⟩
    have hzk : InSeg k z := ⟨hz.1, hz.2.trans hx.2⟩
    obtain ⟨m, hm⟩ := hU z ⟨k, hzk⟩
    rw [hgz] at hm
    exact not_inSeg_half m l hm
  · subst h
    exact hl'
  · exfalso
    have hll : (l' : ℝ) + 1 ≤ l := by exact_mod_cast h
    have h1 : g x < g ((k : ℝ) - 1 / 4) := by linarith [hl'.2, hl.1]
    exact absurd (hg.monotone hx.1) (not_le.2 h1)

/-- The segment that the image of the left endpoint of segment `k` lies on. -/
def segIdx (k : Fin n) : Fin n := (hU _ ⟨k, inSeg_left k⟩).choose

omit hg hc in
/-- The image of the left endpoint of segment `k` lies on segment `segIdx k`. -/
theorem inSeg_segIdx (k : Fin n) : InSeg (segIdx hU k) (g ((k : ℝ) - 1 / 4)) :=
  (hU _ ⟨k, inSeg_left k⟩).choose_spec

/-- Segment `k` goes into segment `segIdx k`. -/
theorem inSeg_segIdx_of (k : Fin n) {x : ℝ} (hx : InSeg k x) :
    InSeg (segIdx hU k) (g x) :=
  inSeg_of_inSeg hg hc hU k (inSeg_segIdx hU k) hx

omit hc in
/-- The segments keep their order. -/
theorem segIdx_monotone : Monotone (segIdx hU) := by
  intro k k' hkk
  by_contra hlt
  push Not at hlt
  have h1 := inSeg_segIdx hU k
  have h2 := inSeg_segIdx hU k'
  have hlt' : ((segIdx hU k' : ℕ) : ℝ) + 1 ≤ (segIdx hU k : ℕ) := by
    exact_mod_cast hlt
  have hkk' : ((k : ℕ) : ℝ) ≤ (k' : ℕ) := by exact_mod_cast hkk
  have := hg.monotone (show ((k : ℕ) : ℝ) - 1 / 4 ≤ (k' : ℕ) - 1 / 4 by linarith)
  linarith [h1.1, h2.2]

include hU'

/-- Every segment is met. -/
theorem segIdx_surjective : Function.Surjective (segIdx hU) := by
  intro l
  obtain ⟨x, ⟨k, hk⟩, hx⟩ := hU' ((l : ℕ) : ℝ) ⟨l, inSeg_centre (l : ℕ)⟩
  refine ⟨k, Fin.ext ?_⟩
  have := inSeg_segIdx_of hg hc hU k hk
  rw [hx] at this
  exact eq_of_inSeg this (inSeg_centre (l : ℕ))

/-- Each segment goes into itself. -/
theorem segIdx_eq_id : segIdx hU = id := by
  have hinj := Finite.injective_iff_surjective.2 (segIdx_surjective hg hc hU hU')
  exact ((segIdx_monotone hg hU).strictMono_of_injective hinj).eq_id

/-- Each segment goes into itself. -/
theorem inSeg_self (k : Fin n) {x : ℝ} (hx : InSeg k x) : InSeg k (g x) := by
  have := inSeg_segIdx_of hg hc hU k hx
  rwa [segIdx_eq_id hg hc hU hU'] at this

/-- The left endpoint of each segment is fixed. -/
theorem fix_left (k : Fin n) : g ((k : ℝ) - 1 / 4) = (k : ℝ) - 1 / 4 := by
  obtain ⟨x, ⟨k', hk'⟩, hx⟩ := hU' ((k : ℝ) - 1 / 4) ⟨k, inSeg_left k⟩
  have h1 := inSeg_self hg hc hU hU' k' hk'
  rw [hx] at h1
  have hkk : (k' : ℕ) = k := eq_of_inSeg h1 (inSeg_left k)
  rw [hkk] at hk'
  have h2 := hg.monotone hk'.1
  rw [hx] at h2
  have h3 := (inSeg_self hg hc hU hU' k (inSeg_left k)).1
  linarith

/-- The right endpoint of each segment is fixed. -/
theorem fix_right (k : Fin n) : g ((k : ℝ) + 1 / 4) = (k : ℝ) + 1 / 4 := by
  obtain ⟨x, ⟨k', hk'⟩, hx⟩ := hU' ((k : ℝ) + 1 / 4) ⟨k, inSeg_right k⟩
  have h1 := inSeg_self hg hc hU hU' k' hk'
  rw [hx] at h1
  have hkk : (k' : ℕ) = k := eq_of_inSeg h1 (inSeg_right k)
  rw [hkk] at hk'
  have h2 := hg.monotone hk'.2
  rw [hx] at h2
  have h3 := (inSeg_self hg hc hU hU' k (inSeg_right k)).2
  linarith

end Row

end TangleStacking
