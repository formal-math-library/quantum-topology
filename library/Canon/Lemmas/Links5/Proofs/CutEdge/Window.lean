/-
The window in which an edge is cut, in the coordinates of the band.
-/
import Canon.Lemmas.Clasper.TurnOver
import Canon.Lemmas.Links5.Proofs.CutEdge.Bend
import Canon.Lemmas.Links5.Proofs.CutEdge.Hole
import Canon.Published5.EdgeCut

/-!
# The window of a cut

The window of `Published5.IsEdgeCut` lies in the middle of the band of the edge.  The bent short
edge with its leaf meets it in the stub and the leaf of the cut.

## Main results

* `Links5.CutEdge.image_bentPoint_leaf`, `Links5.CutEdge.mem_bentPoint_band`
* `Links5.CutEdge.union_bentPoint_diff`
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Links5.CutEdge

open Canon.UnknotTube (V contDiff_coord)
open Clasper Clasper.ModelBridge Published5

/-- The window in the coordinates `(u, v, h)` of the band. -/
def windowFlat (p : ℝ × ℂ) : V := !₂[13 / 5 + p.2.re / 20, p.2.im, p.1]

/-- The half turn of the band that exchanges its ends and keeps its upper side up, and the
identity. -/
def windowTurn (b : Bool) (q : V) : V := if b then planeFlip false q else q

/-- The bent short edge with its leaf, over the coordinates `(u, v)` of the leaf. -/
def bentPoint (σ : ℝ) (r : V) : V :=
  !₂[bendRun (26 / 5 - r 0), σ * r 1, bendTilt (bendRun (26 / 5 - r 0)) * (σ * r 1 / 4)]

/-- The band of an edge. -/
def flatBand : Set V := {q | planeChart q ∈ stdBand}

theorem mem_flatBand {q : V} : q ∈ flatBand ↔ q 2 = 0 ∧ 2 ≤ q 0 ∧ q 0 ≤ 16 / 5 ∧ |q 1| ≤ 21 / 10 :=
  Iff.rfl

theorem windowFlat_cutTurn (b : Bool) (p : ℝ × ℂ) :
    windowFlat (cutTurn b p) = windowTurn b (windowFlat p) := by
  cases b
  · rfl
  · ext i
    fin_cases i <;> simp [windowFlat, cutTurn, windowTurn, planeFlip, twistSign]
    ring

theorem mem_windowFlat {q : V} :
    q ∈ windowFlat '' cutWindow ↔ |q 2| < 1 ∧ |q 0 - 13 / 5| < 1 / 4 ∧ |q 1| < 3 := by
  constructor
  · rintro ⟨p, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨h1, ?_, h3⟩
    rw [abs_lt] at h2 ⊢
    simp [windowFlat]
    constructor <;> linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(q 2, ⟨20 * (q 0 - 13 / 5), q 1⟩), ⟨h1, ?_, h3⟩, ?_⟩
    · rw [abs_lt] at h2 ⊢
      simp only
      constructor <;> linarith
    · ext i
      fin_cases i <;> simp [windowFlat]

theorem windowTurn_mem {b : Bool} {q : V} :
    windowTurn b q ∈ windowFlat '' cutWindow ↔ q ∈ windowFlat '' cutWindow := by
  cases b
  · rfl
  · rw [mem_windowFlat, mem_windowFlat]
    simp only [windowTurn, if_true, planeFlip, twistSign]
    simp
    rw [show 26 / 5 - q 0 - 13 / 5 = -(q 0 - 13 / 5) by ring, abs_neg]
    exact fun _ _ => Iff.rfl

theorem windowTurn_windowTurn (b : Bool) (q : V) : windowTurn b (windowTurn b q) = q := by
  cases b
  · rfl
  · exact planeFlip_planeFlip false q

/-- The window meets the band of the old edge in the uncut band. -/
theorem window_inter_flatBand :
    windowFlat '' cutWindow ∩ flatBand = windowFlat '' uncutBand := by
  ext q
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, h1, -, -, h2⟩
    exact ⟨p, ⟨hp, h1, h2⟩, rfl⟩
  · rintro ⟨p, ⟨hp, h1, h2⟩, rfl⟩
    have h3 := abs_lt.1 hp.2.1
    refine ⟨mem_image_of_mem _ hp, mem_flatBand.2 ⟨h1, ?_, ?_, h2⟩⟩ <;> simp [windowFlat] <;>
      linarith

/-- The bent short edge. -/
theorem mem_bentPoint_band {σ : ℝ} (hσ : σ * σ = 1) {q : V} :
    q ∈ bentPoint σ '' flatBand ↔
      2 ≤ q 0 ∧ q 0 ≤ 49 / 20 ∧ |q 1| ≤ 21 / 10 ∧ q 2 = bendTilt (q 0) * (q 1 / 4) := by
  have ha : |σ| = 1 := by
    rcases mul_self_eq_one_iff.1 hσ with h | h <;> simp [h]
  have h2 : bendRun 2 = 2 := bendRun_eq_self (by norm_num)
  have h3 : bendRun (16 / 5) = 49 / 20 := by
    rw [bendRun_eq_line (by norm_num)]
    norm_num
  constructor
  · rintro ⟨r, ⟨-, h0, h0', h1⟩, rfl⟩
    have a1 : 2 ≤ r 0 := h0
    have a2 : r 0 ≤ 16 / 5 := h0'
    have b1 := strictMono_bendRun.monotone (by linarith : 2 ≤ 26 / 5 - r 0)
    have b2 := strictMono_bendRun.monotone (by linarith : 26 / 5 - r 0 ≤ 16 / 5)
    rw [h2] at b1
    rw [h3] at b2
    refine ⟨b1, b2, ?_, rfl⟩
    show |σ * r 1| ≤ _
    rw [abs_mul, ha, one_mul]
    exact h1
  · rintro ⟨a1, a2, a3, a4⟩
    have hc : Continuous bendRun := by
      unfold bendRun
      exact (contDiff_mix contDiff_id
        (contDiff_const.add (contDiff_id.div_const (20 : ℝ)))).continuous
    obtain ⟨u, hu, hq⟩ := intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 16 / 5) hc.continuousOn
      (show q 0 ∈ Icc _ _ from ⟨by rwa [h2], by rwa [h3]⟩)
    refine ⟨!₂[26 / 5 - u, σ * q 1, 0], mem_flatBand.2 ⟨by simp, ?_, ?_, ?_⟩, ?_⟩
    · simp
      linarith [hu.2]
    · simp
      linarith [hu.1]
    · simpa [abs_mul, ha] using a3
    · have e : σ * (σ * q 1) = q 1 := by rw [← mul_assoc, hσ, one_mul]
      ext i
      fin_cases i <;> simp [bentPoint, hq, e, a4]

/-- The window meets the bent short edge in the stub of the cut. -/
theorem window_inter_bentPoint {σ : ℝ} (hσ : σ * σ = 1) :
    windowFlat '' cutWindow ∩ bentPoint σ '' flatBand = windowFlat '' cutStub false := by
  ext q
  rw [mem_inter_iff, mem_bentPoint_band hσ]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, -, h2, h3, h4⟩
    refine ⟨p, ⟨p, ⟨?_, ?_, ?_, h3⟩, rfl⟩, rfl⟩
    · simp [windowFlat, bendTilt] at h4
      rw [h4]
      ring_nf
    · exact (abs_lt.1 hp.2.1).1
    · simp [windowFlat] at h2
      linarith
  · rintro ⟨_, ⟨p, ⟨h1, h2, h3, h4⟩, rfl⟩, rfl⟩
    have h0 := Real.smoothTransition.nonneg (p.2.re + 4)
    have h0' := Real.smoothTransition.le_one (p.2.re + 4)
    obtain ⟨a1, a2⟩ := abs_le.1 h4
    refine ⟨⟨p, ⟨?_, ?_, ?_⟩, rfl⟩, ?_, ?_, h4, ?_⟩
    · rw [h1, abs_lt]
      constructor <;> nlinarith
    · rw [abs_lt]
      constructor <;> linarith
    · linarith
    · simp [windowFlat, cutTurn]
      linarith
    · simp [windowFlat, cutTurn]
      linarith
    · simp [windowFlat, cutTurn, bendTilt]
      rw [h1]
      ring_nf

/-- Outside the window the two bent short edges make up the band of the old edge. -/
theorem union_bentPoint_diff {σ σ' : ℝ} (hσ : σ * σ = 1) (hσ' : σ' * σ' = 1) :
    (bentPoint σ '' flatBand ∪ windowTurn true '' (bentPoint σ' '' flatBand)) \
      windowFlat '' cutWindow = flatBand \ windowFlat '' cutWindow := by
  have key : ∀ {σ : ℝ} (_ : σ * σ = 1) {q : V}, q ∉ windowFlat '' cutWindow →
      (q ∈ bentPoint σ '' flatBand ↔ q ∈ flatBand ∧ q 0 ≤ 13 / 5) := by
    intro σ hσ q hq
    rw [mem_bentPoint_band hσ, mem_flatBand]
    have hq' : |q 2| < 1 → |q 1| < 3 → 1 / 4 ≤ |q 0 - 13 / 5| := fun h1 h2 =>
      not_lt.1 fun h => hq (mem_windowFlat.2 ⟨h1, h, h2⟩)
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have h0 := Real.smoothTransition.nonneg (20 * (q 0 - 13 / 5) + 4)
      have h0' := Real.smoothTransition.le_one (20 * (q 0 - 13 / 5) + 4)
      obtain ⟨a1, a2⟩ := abs_le.1 h3
      have h5 := hq' (by rw [h4, bendTilt, abs_lt]; constructor <;> nlinarith) (by linarith)
      rw [abs_of_nonpos (by linarith)] at h5
      rw [bendTilt_eq_zero (by linarith), zero_mul] at h4
      exact ⟨⟨h4, h1, by linarith, h3⟩, by linarith⟩
    · rintro ⟨⟨h1, h2, -, h4⟩, h5⟩
      have h6 := hq' (by simp [h1]) (by linarith)
      rw [abs_of_nonpos (by linarith)] at h6
      exact ⟨h2, by linarith, h4, by rw [bendTilt_eq_zero (by linarith), h1, zero_mul]⟩
  have hturn : ∀ q : V, q ∈ windowTurn true '' (bentPoint σ' '' flatBand) ↔
      windowTurn true q ∈ bentPoint σ' '' flatBand := fun q =>
    ⟨by rintro ⟨r, hr, rfl⟩; rwa [windowTurn_windowTurn],
      fun h => ⟨_, h, windowTurn_windowTurn _ _⟩⟩
  have h0 : ∀ q : V, windowTurn true q 0 = 26 / 5 - q 0 := fun q => rfl
  have hband : ∀ q : V, windowTurn true q ∈ flatBand ↔ q ∈ flatBand := by
    intro q
    rw [mem_flatBand, mem_flatBand, h0]
    simp only [windowTurn, if_true, planeFlip, twistSign]
    simp
    intro _
    constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨by linarith, by linarith, c⟩
  ext q
  by_cases hq : q ∈ windowFlat '' cutWindow
  · simp only [Set.mem_sdiff, hq, not_true_eq_false, and_false]
  · simp only [Set.mem_sdiff, mem_union, hq, not_false_eq_true, and_true, hturn]
    rw [key hσ hq, key hσ' (fun h => hq (windowTurn_mem.1 h)), hband, h0, ← and_or_left]
    refine and_iff_left_of_imp fun _ => ?_
    rcases le_total (q 0) (13 / 5) with h | h
    exacts [.inl h, .inr (by linarith)]

/-- The bent leaf is the leaf of the cut. -/
theorem image_bentPoint_leaf {σ : ℝ} (hσ : σ * σ = 1) :
    bentPoint σ '' flatLeaf (19 / 10) = windowFlat '' cutLeaf false := by
  have hconj : ∀ x y : ℝ, ((0 : ℝ), (⟨x, y⟩ : ℂ)) ∈ stdDisc →
      ((0 : ℝ), (⟨x, -y⟩ : ℂ)) ∈ stdDisc := by
    intro x y h
    have h2 := turnOver_mem_stdDisc h
    rwa [turnOver, neg_zero] at h2
  have hdisc : ∀ x y : ℝ, ((0 : ℝ), (⟨x, y⟩ : ℂ)) ∈ stdDisc →
      ((0 : ℝ), (⟨x, σ * y⟩ : ℂ)) ∈ stdDisc := by
    intro x y h
    rcases mul_self_eq_one_iff.1 hσ with h1 | h1
    · rwa [h1, one_mul]
    · rw [h1, neg_one_mul]
      exact hconj x y h
  have hnorm : ∀ x y : ℝ, ‖(⟨x, σ * y⟩ : ℂ)‖ = ‖(⟨x, y⟩ : ℂ)‖ := fun x y => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_mk, Complex.normSq_mk]
    linear_combination y * y * hσ
  have hpt : ∀ x y : ℝ, x ≤ 2 → bentPoint σ !₂[x, y, 0] =
      windowFlat (σ * y / 4, ⟨-1 - x, σ * y⟩) := fun x y hx => by
    have e : bendRun (26 / 5 - x) = 13 / 5 + (-1 - x) / 20 := by
      rw [bendRun_eq_line (by linarith)]
      ring
    ext i
    fin_cases i <;> simp [bentPoint, windowFlat, e]
    rw [bendTilt_eq_one (by linarith), one_mul]
  ext q
  constructor
  · rintro ⟨r, ⟨hr, hr'⟩, rfl⟩
    have hr0 : r 2 = 0 := hr.1
    have e : r = !₂[r 0, r 1, 0] := by
      ext i
      fin_cases i <;> simp [hr0]
    have h2 : r 0 ≤ 2 := by simpa [slotDir] using hr.2.2 0
    rw [e, hpt _ _ h2]
    refine mem_image_of_mem _ ⟨_, ⟨rfl, ?_, ?_⟩, rfl⟩
    · convert hdisc (r 0) (-r 1) (hconj _ _ (hr0 ▸ hr)) using 2
      refine Complex.ext ?_ ?_ <;> simp
    · have h5 : (⟨-1 - r 0, σ * r 1⟩ : ℂ) + 1 = -⟨r 0, σ * -r 1⟩ :=
        Complex.ext (by simp; ring) (by simp)
      have h6 : ‖(⟨r 0, -r 1⟩ : ℂ)‖ = ‖(⟨r 0, r 1⟩ : ℂ)‖ := Complex.norm_conj ⟨r 0, r 1⟩
      show 19 / 10 ≤ ‖(⟨-1 - r 0, σ * r 1⟩ : ℂ) + 1‖
      rw [h5, norm_neg, hnorm, h6]
      exact hr'
  · rintro ⟨_, ⟨p, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩
    have h4 : -(p.2 + 1) = ⟨-1 - p.2.re, -p.2.im⟩ := by
      refine Complex.ext ?_ ?_ <;> simp
      ring
    rw [h4] at h2
    have h5 : -1 - p.2.re ≤ 2 := by simpa [slotDir] using h2.2.2 0
    refine ⟨!₂[-1 - p.2.re, σ * p.2.im, 0], ⟨?_, ?_⟩, ?_⟩
    · have h6 := hconj _ _ (hdisc _ _ h2)
      simpa using h6
    · have h7 : ‖(⟨-1 - p.2.re, σ * p.2.im⟩ : ℂ)‖ = ‖p.2 + 1‖ := by
        rw [hnorm, ← norm_neg (p.2 + 1), h4]
        exact (Complex.norm_conj ⟨-1 - p.2.re, p.2.im⟩).symm
      simpa [h7] using h3
    · rw [hpt _ _ h5, ← mul_assoc, hσ, one_mul]
      refine congrArg windowFlat (Prod.ext h1.symm (Complex.ext ?_ rfl))
      show -1 - (-1 - p.2.re) = p.2.re
      ring

end Links5.CutEdge
