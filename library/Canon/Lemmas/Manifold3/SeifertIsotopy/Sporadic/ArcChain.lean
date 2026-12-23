/-
The chain of the lifted arcs of a side and straight lines in the cover.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Parallel.Cover
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.LocallyFinite

/-!
# The chain of lifted arcs

Where each lifted arc of a side ends the next one begins up to the turn, so translated arcs follow
one another in a curve on the real line. The cover is a product of a line and a disc, with
straight lines between any two points, and these commute with the translations.

## Main definitions

* `Manifold3.SeifertIsotopy.chainArc`, `Manifold3.SeifertIsotopy.coverLerp`
-/

open Set Function Topology Metric Port
open scoped unitInterval Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The point at the part `r` of the straight line from `x` to `y`. -/
def coverLerp (r : I) (x y : Cover) : Cover :=
  ((1 - (r : ℝ)) * x.1 + (r : ℝ) * y.1, ⟨(1 - (r : ℝ)) • (x.2 : ℂ) + (r : ℝ) • (y.2 : ℂ),
    (convex_closedBall (0 : ℂ) 1) x.2.2 y.2.2 (by linarith [r.2.2]) r.2.1 (by ring)⟩)

theorem continuous_coverLerp : Continuous fun p : I × Cover × Cover => coverLerp p.1 p.2.1 p.2.2 :=
  by
    unfold coverLerp
    fun_prop

theorem coverLerp_zero (x y : Cover) : coverLerp 0 x y = x := by simp [coverLerp]

theorem coverLerp_one (x y : Cover) : coverLerp 1 x y = y := by simp [coverLerp]

theorem coverLerp_self (r : I) (x : Cover) : coverLerp r x x = x := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · show (1 - (r : ℝ)) * x.1 + (r : ℝ) * x.1 = x.1
    ring
  · show (1 - (r : ℝ)) • (x.2 : ℂ) + (r : ℝ) • (x.2 : ℂ) = x.2
    rw [← add_smul, sub_add_cancel, one_smul]

theorem coverLerp_shift (r : I) (i : ℤ) (x y : Cover) :
    coverLerp r (shift i x) (shift i y) = shift i (coverLerp r x y) := by
  simp only [coverLerp, shift_apply, Prod.mk.injEq, and_true]
  ring

theorem coverLerp_mem_ball {z x y : Cover} {ε : ℝ} (r : I) (hx : x ∈ ball z ε)
    (hy : y ∈ ball z ε) : coverLerp r x y ∈ ball z ε := by
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Subtype.dist_eq] at hx hy ⊢
  exact ⟨(convex_ball z.1 ε) hx.1 hy.1 (by linarith [r.2.2]) r.2.1 (by ring),
    (convex_ball (z.2 : ℂ) ε) hx.2 hy.2 (by linarith [r.2.2]) r.2.1 (by ring)⟩

/-- The chain from the arc `l` of the translated arcs of a side with shift `sh` and turn `t`. -/
def chainArc (b : ℤ → C(I, Cover)) (sh t l : ℤ) (u : ℝ) : Cover :=
  shift (⌊u⌋ * t) (b (l + ⌊u⌋ * sh)
    ⟨Int.fract u, Int.fract_nonneg u, (Int.fract_lt_one u).le⟩)

variable {b : ℤ → C(I, Cover)} {sh t : ℤ} (glue : ∀ l, b l 1 = shift t (b (l + sh) 0))
include glue

/-- Over each period the chain is a translated arc. -/
theorem chainArc_eq (l i : ℤ) (s : I) :
    chainArc b sh t l (i + s) = shift (i * t) (b (l + i * sh) s) := by
  rcases eq_or_ne s 1 with rfl | hs
  · rw [glue, shift_shift]
    have hf : (⟨Int.fract ((i : ℝ) + ((1 : I) : ℝ)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ : I) = 0 :=
      Subtype.ext (by simp)
    have hfl : ⌊(i : ℝ) + ((1 : I) : ℝ)⌋ = i + 1 := by simp
    rw [chainArc, hf, hfl]
    ring_nf
  · have h1 : (s : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 hs
    have hfl : ⌊(i : ℝ) + s⌋ = i := by
      rw [Int.floor_eq_iff]
      constructor <;> linarith [s.2.1]
    have hf : (⟨Int.fract ((i : ℝ) + s), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ : I) = s :=
      Subtype.ext (by simp [Int.fract, hfl])
    rw [chainArc, hf, hfl]

theorem continuous_chainArc (l : ℤ) : Continuous (chainArc b sh t l) := by
  refine LocallyFinite.continuous (f := fun i : ℤ => Icc (i : ℝ) (i + 1)) ?_
    (eq_univ_of_forall fun u => mem_iUnion.2 ⟨⌊u⌋, Int.floor_le u, (Int.lt_floor_add_one u).le⟩)
    (fun i => isClosed_Icc) fun i => ?_
  · intro x
    refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
      (finite_Icc (⌊x⌋ - 2) (⌊x⌋ + 2)).subset fun i hi => ?_⟩
    obtain ⟨y, ⟨h1, h2⟩, h3, h4⟩ := hi
    have h5 := Int.floor_le x
    have h6 := Int.lt_floor_add_one x
    constructor
    · have : ((⌊x⌋ - 2 : ℤ) : ℝ) < ((i + 1 : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_lt.1 this
      omega
    · have : (i : ℝ) < ((⌊x⌋ + 3 : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_lt.1 this
      omega
  · refine ContinuousOn.congr (f := fun u => shift (i * t)
      (b (l + i * sh) (projIcc 0 1 zero_le_one (u - i)))) (by fun_prop) fun u hu => ?_
    have he := chainArc_eq glue l i ⟨u - i, by linarith [hu.1], by linarith [hu.2]⟩
    simp only at he
    rw [show (i : ℝ) + (u - i) = u by ring] at he
    show chainArc b sh t l u = shift (i * t) (b (l + i * sh) (projIcc 0 1 zero_le_one (u - i)))
    rw [he, projIcc_of_mem zero_le_one (show u - i ∈ Icc (0 : ℝ) 1 from
      ⟨by linarith [hu.1], by linarith [hu.2]⟩)]

end Manifold3.SeifertIsotopy

end
