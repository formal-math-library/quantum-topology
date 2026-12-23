/-
The kink, a framed knot in `ℝ³` with one crossing, the skein triple it forms with its two
smoothings, and its class in the skein module of `ℝ³`.
-/
import Canon.Lemmas.Skein.Kink.Band
import Canon.Lemmas.Skein.Kink.Zero
import Canon.Lemmas.Skein.Kink.Infty

/-!
# The kink, its skein triple and its class

The kink is the image under the exponential polar covering of the band about the graph of the
zigzag: a framed knot in `ℝ³` whose core winds twice around the third axis and crosses itself
once.  This file shows that, in the chart given by the covering, the kink and the two framed links
`kinkZero` and `kinkInfty` agree outside the chart cube and are inside it the standard crossing,
its `0`-smoothing and its `∞`-smoothing: they form a skein triple.

The `0`-smoothing is a pair of unlinked trivial framed knots and the `∞`-smoothing a single
trivial framed knot.  The skein relation and the trivial component relation therefore give the
class of the kink in the Kauffman bracket skein module of `ℝ³`:

`[kink] = A (A² + A⁻²)² [∅] - A⁻¹ (A² + A⁻²) [∅] = A³ (A² + A⁻²) [∅] = -A³ [O]`,

where `O` is a trivial framed knot.  This is the framing relation `L⁽¹⁾ = -A³ L` for the trivial
framed knot: the kink is the trivial knot with one more twist of the framing.

## Main definitions and results

* `Skein.Kink.coverInfty`: the `∞`-smoothing in the source of the covering.
* `Skein.Kink.farSet`: the common part of the three pictures away from the crossing.
* `Skein.Kink.kink`: the kink, a framed knot in `ℝ³`.
* `Skein.Kink.isOrientedBall_cover`: the covering is an oriented coordinate ball.
* `Skein.Kink.isSkeinTriple_kink`: the kink and its two smoothings form a skein triple.
* `Skein.Kink.mk_kink`: `[kink] = A³ (A² + A⁻²) [∅]`.
* `Skein.Kink.mk_kink_eq_neg_smul`: `[kink] = -A³ [O]` for every trivial framed knot `O` in `ℝ³`.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace Skein.Kink

/-! ### The three pictures in the source of the covering -/

/-- The `∞`-smoothing of the crossing in the source of the exponential polar covering: the
translates of the ring by the lattice, the part of the plane `z = 0` where
`|zig (x + y)| - smoothAbs (x - y)` has absolute value at most `1/2`. -/
def coverInfty : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = 0 ∧ |(|zig (p 0 + p 1)|) - smoothAbs (p 0 - p 1)| ≤ 1 / 2}

/-- The common part of the three pictures away from the crossing: the strips of half-width `1/2`
about the graph of the zigzag and the graph of the opposite zigzag, in the plane `z = 0`. -/
def farSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = 0 ∧ |(|p 0 - p 1|) - (|zig (p 0 + p 1)|)| ≤ 1 / 2}

/-- The zigzag is nonnegative on `[0, 192]`. -/
theorem zig_nonneg {v : ℝ} (h : |v - 96| ≤ 96) : 0 ≤ zig v := by
  have hv := abs_le.1 h
  have h0 : zig 0 = 0 := zig_of_abs_le (by simp)
  rcases le_total v 96 with h96 | h96
  · have hm := monotoneOn_zig (a := 0) (b := v) ⟨by norm_num, by norm_num⟩
      ⟨by linarith, h96⟩ (by linarith)
    rw [h0] at hm
    exact hm
  · have hm := monotoneOn_zig (a := v - 192) (b := 0) ⟨by linarith, by linarith⟩
      ⟨by norm_num, by norm_num⟩ (by linarith)
    rw [h0] at hm
    have e := zig_add_int (v - 192) 1
    have e' : v - 192 + 192 * ((1 : ℤ) : ℝ) = v := by push_cast; ring
    rw [e'] at e
    rw [e]
    norm_num
    exact hm

/-- The absolute value of the zigzag is invariant under the shifts by `192 k`. -/
theorem abs_zig_add_int (v : ℝ) (k : ℤ) : |zig (v + 192 * k)| = |zig v| := by
  rw [zig_add_int, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

/-- The coordinates of the translate of a point by an element of the lattice. -/
theorem add_lattice_apply {p γ : EuclideanSpace ℝ (Fin 3)} {k : ℤ} (h0 : γ 0 = 96 * k)
    (h1 : γ 1 = 96 * k) (h2 : γ 2 = 0) :
    (p + γ) 0 - (p + γ) 1 = p 0 - p 1 ∧ (p + γ) 0 + (p + γ) 1 = p 0 + p 1 + 192 * k ∧
      (p + γ) 2 = p 2 := by
  simp only [PiLp.add_apply, h0, h1, h2]
  refine ⟨by ring, by ring, by ring⟩

/-- The `0`-smoothing in the source of the covering is invariant under the lattice. -/
theorem saturation_coverZero : saturation lattice coverZero = coverZero := by
  ext p
  constructor
  · rintro ⟨γ, hγ, h2, h⟩
    obtain ⟨k, h0, h1, h2'⟩ := (mem_lattice_iff γ).1 hγ
    obtain ⟨eU, eV, ez⟩ := add_lattice_apply (p := p) h0 h1 h2'
    rw [ez] at h2
    rw [eU, eV] at h
    have e := ridge_add_int (p 0 + p 1) k
    unfold ridge at e
    rw [e] at h
    exact ⟨h2, h⟩
  · exact fun h => subset_saturation _ _ h

/-- The translates of the ring by the lattice make up the `∞`-smoothing in the source of the
covering. -/
theorem saturation_ringSet : saturation lattice ringSet = coverInfty := by
  ext p
  constructor
  · rintro ⟨γ, hγ, h2, h, hV⟩
    obtain ⟨k, h0, h1, h2'⟩ := (mem_lattice_iff γ).1 hγ
    obtain ⟨eU, eV, ez⟩ := add_lattice_apply (p := p) h0 h1 h2'
    rw [ez] at h2
    rw [eU, eV] at h
    rw [eV] at hV
    have hnn := zig_nonneg hV
    refine ⟨h2, ?_⟩
    rw [← abs_zig_add_int (p 0 + p 1) k, abs_of_nonneg hnn, abs_sub_comm]
    exact h
  · rintro ⟨h2, h⟩
    set k : ℤ := -⌊(p 0 + p 1) / 192⌋ with hk
    have hfl := Int.floor_le ((p 0 + p 1) / 192)
    have hfl' := Int.lt_floor_add_one ((p 0 + p 1) / 192)
    rw [div_lt_iff₀ (by norm_num)] at hfl'
    rw [le_div_iff₀ (by norm_num)] at hfl
    have hV : |p 0 + p 1 + 192 * (k : ℝ) - 96| ≤ 96 := by
      rw [hk, abs_le]
      push_cast
      constructor <;> linarith
    have hγ : (!₂[96 * (k : ℝ), 96 * (k : ℝ), 0] : EuclideanSpace ℝ (Fin 3)) ∈ lattice :=
      (mem_lattice_iff _).2 ⟨k, by simp, by simp, by simp⟩
    obtain ⟨eU, eV, ez⟩ := add_lattice_apply (p := p)
      (γ := (!₂[96 * (k : ℝ), 96 * (k : ℝ), 0] : EuclideanSpace ℝ (Fin 3))) (k := k)
      (by simp) (by simp) (by simp)
    refine ⟨_, hγ, by rw [ez]; exact h2, ?_, by rw [eV]; exact hV⟩
    rw [eU, eV]
    have hnn := zig_nonneg hV
    rw [← abs_zig_add_int (p 0 + p 1) k, abs_of_nonneg hnn, abs_sub_comm] at h
    exact h

/-! ### The three pictures in the chart cube -/

/-- In the standard cube the crossing in the source of the covering is the standard crossing. -/
theorem coverCrossing_inter_standardBall :
    coverCrossing ∩ standardBall = crossingTangle ∩ standardBall := by
  ext p
  simp only [mem_inter_iff, and_congr_left_iff]
  intro hp
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  have hV : |p 0 + p 1| ≤ 64 := by
    rw [abs_le]
    constructor <;> linarith
  have e1 : p 0 - p 1 - (p 0 + p 1) = -(2 * p 1) := by ring
  have e2 : 2 * p 0 / 2 = p 0 := by ring
  have e3 : p 0 - p 1 + (p 0 + p 1) = 2 * p 0 := by ring
  have e4 : -(2 * p 1) / 2 = -p 1 := by ring
  have a1 : |-(2 * p 1)| ≤ 1 / 2 ↔ |p 1| ≤ 1 / 4 := by
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    constructor <;> intro h <;> linarith
  have a2 : |2 * p 0| ≤ 1 / 2 ↔ |p 0| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    constructor <;> intro h <;> linarith
  simp only [coverCrossing, strand, crossingTangle, mem_union, mem_ofPred_eq, zig_of_abs_le hV,
    sgn_of_abs_le hV, e1, e2, e3, e4, a1, a2, hill_neg, one_mul]

/-- In the standard cube the `0`-smoothing in the source of the covering is the standard
`0`-smoothing. -/
theorem coverZero_inter_standardBall :
    coverZero ∩ standardBall = zeroSmoothing ∩ standardBall := by
  ext p
  simp only [mem_inter_iff, and_congr_left_iff]
  intro hp
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  have hV : |p 0 + p 1| ≤ 64 := by
    rw [abs_le]
    constructor <;> linarith
  simp only [coverZero, zeroSmoothing, mem_ofPred_eq, zig_of_abs_le hV, abs_sub_comm (p 0) (p 1)]

/-- In the standard cube the `∞`-smoothing in the source of the covering is the standard
`∞`-smoothing. -/
theorem coverInfty_inter_standardBall :
    coverInfty ∩ standardBall = inftySmoothing ∩ standardBall := by
  ext p
  simp only [mem_inter_iff, and_congr_left_iff]
  intro hp
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  have hV : |p 0 + p 1| ≤ 64 := by
    rw [abs_le]
    constructor <;> linarith
  have e : smoothAbs (p 1 - p 0) = smoothAbs (p 0 - p 1) := by
    rw [← smoothAbs_neg]
    congr 1
    ring
  simp only [coverInfty, inftySmoothing, mem_ofPred_eq, zig_of_abs_le hV, e]

/-! ### The three pictures away from the crossing -/

/-- Outside the translates of the standard cube, a point at height at most `3` is far from the
points where the graph of the zigzag crosses the axis. -/
theorem lt_abs_add_abs_zig {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∉ saturation lattice standardBall) (hz : |p 2| ≤ 3) :
    6 < |p 0 - p 1| + |zig (p 0 + p 1)| := by
  obtain ⟨k, -, hk⟩ := exists_int_zig (p 0 + p 1)
  rcases hk with hk | hk
  · rw [abs_zig_of_abs_sub_le hk]
    by_contra hcon
    push Not at hcon
    apply hp
    have hγ : (!₂[96 * ((-k : ℤ) : ℝ), 96 * ((-k : ℤ) : ℝ), 0] : EuclideanSpace ℝ (Fin 3)) ∈
        lattice := (mem_lattice_iff _).2 ⟨-k, by simp, by simp, by simp⟩
    refine ⟨_, hγ, ?_⟩
    have hU := abs_le.1 (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hcon)
    have hV := abs_le.1 (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hcon)
    have hsum1 : |p 0 - p 1 + (p 0 + p 1 - 192 * k)| ≤ 6 := (abs_add_le _ _).trans hcon
    have hsum2 : |p 0 + p 1 - 192 * k - (p 0 - p 1)| ≤ 6 := by
      refine (abs_sub _ _).trans ?_
      linarith
    have hs1 := abs_le.1 hsum1
    have hs2 := abs_le.1 hsum2
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply]
      simp only [Matrix.cons_val_zero]
      push_cast
      rw [abs_le]
      constructor <;> linarith
    · simp only [Fin.mk_one, PiLp.add_apply]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      push_cast
      rw [abs_le]
      constructor <;> linarith
    · simp only [Fin.reduceFinMk, PiLp.add_apply]
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, add_zero]
      exact hz
  · linarith [abs_nonneg (p 0 - p 1)]

/-- Outside the translates of the standard cube the crossing in the source of the covering is
made of the two flat strips about the graphs of the zigzag and of the opposite zigzag. -/
theorem mem_coverCrossing_iff_of_notMem {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∉ saturation lattice standardBall) : p ∈ coverCrossing ↔ p ∈ farSet := by
  have hs := abs_le.1 (abs_sgn_le_one (p 0 + p 1))
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hh0 := hill_nonneg ((p 0 - p 1 + zig (p 0 + p 1)) / 2)
      have hh1 := hill_le_one ((p 0 - p 1 + zig (p 0 + p 1)) / 2)
      have hz : |p 2| ≤ 3 := by
        rw [h2, abs_le]
        constructor <;> nlinarith
      have hK := lt_abs_add_abs_zig hp hz
      have hrev := abs_abs_sub_abs_le_abs_sub (p 0 - p 1) (zig (p 0 + p 1))
      have hrev' := abs_le.1 (hrev.trans h1)
      have hhill : hill ((p 0 - p 1 + zig (p 0 + p 1)) / 2) = 0 := by
        apply hill_of_one_le
        have e : (p 0 - p 1 + zig (p 0 + p 1)) / 2 =
            zig (p 0 + p 1) + (p 0 - p 1 - zig (p 0 + p 1)) / 2 := by ring
        rw [e]
        have h3 := abs_sub_abs_le_abs_add (zig (p 0 + p 1)) ((p 0 - p 1 - zig (p 0 + p 1)) / 2)
        have h4 : |(p 0 - p 1 - zig (p 0 + p 1)) / 2| ≤ 1 / 4 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        linarith
      refine ⟨by rw [h2, hhill, mul_zero], hrev.trans h1⟩
    · have hh0 := hill_nonneg ((p 0 - p 1 - zig (p 0 + p 1)) / 2)
      have hh1 := hill_le_one ((p 0 - p 1 - zig (p 0 + p 1)) / 2)
      have hz : |p 2| ≤ 3 := by
        rw [h2, abs_le]
        constructor <;> nlinarith
      have hK := lt_abs_add_abs_zig hp hz
      have hrev := abs_abs_sub_abs_le_abs_sub (p 0 - p 1) (-zig (p 0 + p 1))
      rw [abs_neg, sub_neg_eq_add] at hrev
      have hrev' := abs_le.1 (hrev.trans h1)
      have hhill : hill ((p 0 - p 1 - zig (p 0 + p 1)) / 2) = 0 := by
        apply hill_of_one_le
        have e : (p 0 - p 1 - zig (p 0 + p 1)) / 2 =
            -zig (p 0 + p 1) + (p 0 - p 1 + zig (p 0 + p 1)) / 2 := by ring
        rw [e]
        have h3 := abs_sub_abs_le_abs_add (-zig (p 0 + p 1)) ((p 0 - p 1 + zig (p 0 + p 1)) / 2)
        rw [abs_neg] at h3
        have h4 : |(p 0 - p 1 + zig (p 0 + p 1)) / 2| ≤ 1 / 4 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        linarith
      refine ⟨by rw [h2, hhill, mul_zero, neg_zero], hrev.trans h1⟩
  · rintro ⟨h2, h⟩
    have hK := lt_abs_add_abs_zig hp (by rw [h2]; simp)
    have h' := abs_le.1 h
    have hζ : 11 / 4 < |zig (p 0 + p 1)| := by linarith
    have hU : 11 / 4 < |p 0 - p 1| := by linarith
    rcases le_total 0 (p 0 - p 1) with hu | hu <;> rcases le_total 0 (zig (p 0 + p 1)) with hv | hv
    · left
      rw [abs_of_nonneg hu] at h hU
      rw [abs_of_nonneg hv] at h hζ
      refine ⟨h, ?_⟩
      rw [h2, hill_of_one_le (by rw [abs_of_nonneg (by linarith)]; linarith), mul_zero]
    · right
      rw [abs_of_nonneg hu] at h hU
      rw [abs_of_nonpos hv] at h hζ
      refine ⟨by rw [sub_neg_eq_add] at h; exact h, ?_⟩
      rw [h2, hill_of_one_le (by rw [abs_of_nonneg (by linarith)]; linarith), mul_zero, neg_zero]
    · right
      rw [abs_of_nonpos hu] at h hU
      rw [abs_of_nonneg hv] at h hζ
      refine ⟨by rw [← abs_neg]; convert h using 2; ring, ?_⟩
      rw [h2, hill_of_one_le (by rw [abs_of_nonpos (by linarith)]; linarith), mul_zero, neg_zero]
    · left
      rw [abs_of_nonpos hu] at h hU
      rw [abs_of_nonpos hv] at h hζ
      refine ⟨by rw [← abs_neg]; convert h using 2; ring, ?_⟩
      rw [h2, hill_of_one_le (by rw [abs_of_nonpos (by linarith)]; linarith), mul_zero]

/-- Outside the translates of the standard cube the `0`-smoothing in the source of the covering
is made of the same two flat strips. -/
theorem mem_coverZero_iff_of_notMem {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∉ saturation lattice standardBall) : p ∈ coverZero ↔ p ∈ farSet := by
  constructor
  · rintro ⟨h2, h⟩
    have hK := lt_abs_add_abs_zig hp (by rw [h2]; simp)
    have h' := abs_le.1 h
    have hζ : 3 / 2 ≤ |zig (p 0 + p 1)| := by
      by_contra hcon
      push Not at hcon
      have := smoothAbs_le (zig (p 0 + p 1))
      linarith
    rw [smoothAbs_eq_abs_of_le hζ] at h
    exact ⟨h2, h⟩
  · rintro ⟨h2, h⟩
    have hK := lt_abs_add_abs_zig hp (by rw [h2]; simp)
    have h' := abs_le.1 h
    have hζ : 3 / 2 ≤ |zig (p 0 + p 1)| := by linarith
    refine ⟨h2, ?_⟩
    rw [smoothAbs_eq_abs_of_le hζ]
    exact h

/-- Outside the translates of the standard cube the `∞`-smoothing in the source of the covering
is made of the same two flat strips. -/
theorem mem_coverInfty_iff_of_notMem {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∉ saturation lattice standardBall) : p ∈ coverInfty ↔ p ∈ farSet := by
  constructor
  · rintro ⟨h2, h⟩
    have hK := lt_abs_add_abs_zig hp (by rw [h2]; simp)
    have h' := abs_le.1 h
    have hU : 3 / 2 ≤ |p 0 - p 1| := by
      by_contra hcon
      push Not at hcon
      have := smoothAbs_le (p 0 - p 1)
      linarith
    rw [smoothAbs_eq_abs_of_le hU, abs_sub_comm] at h
    exact ⟨h2, h⟩
  · rintro ⟨h2, h⟩
    have hK := lt_abs_add_abs_zig hp (by rw [h2]; simp)
    have h' := abs_le.1 h
    have hU : 3 / 2 ≤ |p 0 - p 1| := by linarith
    refine ⟨h2, ?_⟩
    rw [smoothAbs_eq_abs_of_le hU, abs_sub_comm]
    exact h

/-! ### The skein triple -/

/-- The kink: the framed knot in `ℝ³` which is the image under the exponential polar covering of
the band about the graph of the zigzag.  Its core winds twice around the third axis and crosses
itself once, at the point `(1, 0, 0)`, where the outer turn passes over the inner turn. -/
def kink : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  isLatticeCover_cover.link isBandFamilyMod_kinkBand

/-- The carrier of the kink is the image under the covering of the band about the graph of the
zigzag. -/
theorem coe_kink : (kink : Set (EuclideanSpace ℝ (Fin 3))) = cover '' strand := by
  show cover '' bandSet (fun _ : Fin 1 => kinkBand) = _
  rw [bandSet_kinkBand]

/-- The exponential polar covering is an oriented coordinate ball of `ℝ³`. -/
theorem isOrientedBall_cover : IsOrientedBall (Manifold.Orientation.euclidean 3) cover := by
  have h := isLatticeCover_cover.isOrientedBall preserves_cover 0 (l := 1) one_pos
    (lattice_coord_lt (by norm_num))
  have e : (fun p : EuclideanSpace ℝ (Fin 3) => cover (0 + (1 : ℝ) • p)) = cover := by
    funext p
    rw [one_smul, zero_add]
  rwa [e] at h

/-- The kink, its `0`-smoothing and its `∞`-smoothing form a skein triple of `ℝ³`, the crossing
being seen in the chart given by the exponential polar covering. -/
theorem isSkeinTriple_kink :
    IsSkeinTriple (Manifold.Orientation.euclidean 3) kink kinkZero kinkInfty := by
  have hL := isLatticeCover_cover
  refine ⟨cover, isOrientedBall_cover,
    ⟨1, fun _ p => cover (kinkBand p), hL.isBandFamily isBandFamilyMod_kinkBand,
      (bandSet_comp cover _).symm, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨0, 0, 1 / 384, 1, by norm_num, by norm_num,
      fun t ht s hs => congrArg cover (kinkBand_over ht hs)⟩
  · refine ⟨0, 1 / 2, 1 / 384, -1, by norm_num, by norm_num, fun t ht s hs => ?_⟩
    show cover (kinkBand (1 / 2 + 1 / 384 * t, -1 * s)) = cover (underStrip (t, s))
    rw [kinkBand_under ht hs, cover_eq_iff, add_sub_cancel_left]
    exact AddSubgroup.mem_zmultiples period
  · rw [coe_kink, hL.image_inter_image, saturation_strand, coverCrossing_inter_standardBall]
  · rw [coe_kinkZero, hL.image_inter_image, saturation_coverZero, coverZero_inter_standardBall]
  · rw [coe_kinkInfty, hL.image_inter_image, saturation_ringSet, coverInfty_inter_standardBall]
  · rw [coe_kink, coe_kinkZero]
    apply hL.image_diff_image_eq
    rw [saturation_strand, saturation_coverZero]
    ext p
    simp only [mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(mem_coverZero_iff_of_notMem h2).2 ((mem_coverCrossing_iff_of_notMem h2).1 h1), h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(mem_coverCrossing_iff_of_notMem h2).2 ((mem_coverZero_iff_of_notMem h2).1 h1), h2⟩
  · rw [coe_kink, coe_kinkInfty]
    apply hL.image_diff_image_eq
    rw [saturation_strand, saturation_ringSet]
    ext p
    simp only [mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(mem_coverInfty_iff_of_notMem h2).2 ((mem_coverCrossing_iff_of_notMem h2).1 h1), h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(mem_coverCrossing_iff_of_notMem h2).2 ((mem_coverInfty_iff_of_notMem h2).1 h1), h2⟩

/-! ### The class of the kink -/

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The class of the kink in the skein module of `ℝ³` is `A³ (A² + A⁻²) [∅]`. -/
theorem mk_kink :
    SkeinModule.mk (Manifold.Orientation.euclidean 3) R A kink =
      ((A : R) ^ 3 * ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) •
        SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅ := by
  have h : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  rw [SkeinModule.mk_skeinTriple _ R A isSkeinTriple_kink, mk_kinkZero, mk_kinkInfty, smul_neg,
    ← sub_eq_add_neg, smul_smul, smul_smul, smul_smul, ← sub_smul]
  congr 1
  linear_combination
    (((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) * ((A⁻¹ : Rˣ) : R)) * h

/-- **The framing relation for the kink.**  The class of the kink in the skein module of `ℝ³` is
`-A³` times the class of a trivial framed knot: the kink is the trivial framed knot with one more
twist of the framing. -/
theorem mk_kink_eq_neg_smul
    {O : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hO : IsTrivialUnion (Manifold.Orientation.euclidean 3) ∅ O) :
    SkeinModule.mk (Manifold.Orientation.euclidean 3) R A kink =
      -((A : R) ^ 3 • SkeinModule.mk (Manifold.Orientation.euclidean 3) R A O) := by
  rw [mk_kink, SkeinModule.mk_trivialUnion _ R A hO, smul_neg, neg_neg, smul_smul]

end Skein.Kink
