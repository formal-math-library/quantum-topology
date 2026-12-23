/-
Convex neighbourhoods of disjoint arcs on the rim of the disc.
-/
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Blocks
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.TietzeExtension

/-!
# Disjoint arcs on the rim

An arc of the rim shorter than a full turn is cut off from the rest of the circle by a straight
line, so finitely many disjoint arcs have disjoint open convex neighbourhoods in the plane.  An
arc is a retract of the disc.

## Main results

* `SkeinStructure.Guts.exists_convex_nhds_rimArc`: the neighbourhoods.
* `SkeinStructure.Guts.exists_retraction_rimArc`: the parameter of an arc on the whole disc.
-/

open Set Topology Metric Real
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

/-- An arc shorter than a full turn passes each of its points once. -/
theorem injective_rimArc {a b : ℝ} (hne : a ≠ b) (hlt : |b - a| < 2 * π) :
    Function.Injective (rimArc a b) := fun s t hst => by
  have he : Circle.exp (a + s * (b - a)) = Circle.exp (a + t * (b - a)) :=
    Circle.coe_injective (congrArg (fun p : closedBall (0 : ℂ) 1 => (p : ℂ)) hst)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
  have h1 : ((s : ℝ) - t) * (b - a) = m * (2 * π) := by linarith
  have hst1 : |(s : ℝ) - t| ≤ 1 := abs_sub_le_iff.2
    ⟨by linarith [s.2.2, t.2.1], by linarith [t.2.2, s.2.1]⟩
  have h2 : |(m : ℝ)| * (2 * π) < 1 * (2 * π) := by
    calc |(m : ℝ)| * (2 * π) = |((s : ℝ) - t)| * |b - a| := by
          rw [← abs_mul, h1, abs_mul, abs_of_pos two_pi_pos]
      _ ≤ 1 * |b - a| := mul_le_mul_of_nonneg_right hst1 (abs_nonneg _)
      _ < 1 * (2 * π) := by linarith
  have h3 : |m| < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h2 two_pi_pos.le
  rw [Int.abs_lt_one_iff] at h3
  rw [h3, Int.cast_zero, zero_mul] at h1
  rcases mul_eq_zero.1 h1 with h | h
  · exact Subtype.ext (by linarith)
  · exact absurd (by linarith : a = b) hne

/-- The linear function that is largest at the middle of an arc. -/
def arcHeight (a b : ℝ) (z : ℂ) : ℝ :=
  (z * Circle.exp (-((a + b) / 2))).re

/-- The height is continuous. -/
theorem continuous_arcHeight (a b : ℝ) : Continuous (arcHeight a b) := by
  unfold arcHeight
  fun_prop

/-- The half planes of the height are convex. -/
theorem convex_arcHeight (a b m : ℝ) :
    Convex ℝ {z | m < arcHeight a b z} ∧ Convex ℝ {z | arcHeight a b z < m} := by
  have h : IsLinearMap ℝ (arcHeight a b) :=
    ⟨fun x y => by simp [arcHeight, add_mul],
      fun c x => by simp [arcHeight, Complex.real_smul, mul_assoc]⟩
  exact ⟨convex_halfSpace_gt h m, convex_halfSpace_lt h m⟩

/-- On the circle the height of a point is the cosine of its angle from the middle. -/
theorem arcHeight_exp (a b θ : ℝ) :
    arcHeight a b (Circle.exp θ : ℂ) = Real.cos (θ - (a + b) / 2) := by
  rw [arcHeight, ← Circle.coe_mul, ← Circle.exp_add, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    sub_eq_add_neg]

/-- The arc lies at least as high as its ends. -/
theorem le_arcHeight_rimArc {a b : ℝ} (hlt : |b - a| < 2 * π) (t : I) :
    Real.cos (|b - a| / 2) ≤ arcHeight a b (rimArc a b t : ℂ) := by
  show _ ≤ arcHeight a b (Circle.exp (a + t * (b - a)) : ℂ)
  rw [arcHeight_exp, ← Real.cos_abs (a + t * (b - a) - (a + b) / 2)]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
  rw [show a + (t : ℝ) * (b - a) - (a + b) / 2 = ((t : ℝ) - 1 / 2) * (b - a) by ring, abs_mul]
  have : |(t : ℝ) - 1 / 2| ≤ 1 / 2 := abs_sub_le_iff.2 ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
  nlinarith [abs_nonneg (b - a)]

/-- A point of the circle as high as the ends of an arc is on the arc. -/
theorem exists_rimArc_eq {a b : ℝ} (hne : a ≠ b) {z : ℂ} (hz : ‖z‖ = 1)
    (h : Real.cos (|b - a| / 2) ≤ arcHeight a b z) : ∃ t, (rimArc a b t : ℂ) = z := by
  obtain ⟨w, rfl⟩ : ∃ w : Circle, (w : ℂ) = z := ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩
  set u : Circle := w * Circle.exp (-((a + b) / 2))
  set φ := Complex.arg (u : ℂ)
  have hu : Circle.exp φ = u := Circle.exp_arg u
  have hzφ : (w : ℂ) = Circle.exp (φ + (a + b) / 2) := by
    rw [Circle.exp_add, hu]
    simp only [u, mul_assoc, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, mul_one]
  rw [hzφ, arcHeight_exp, add_sub_cancel_right, ← Real.cos_abs φ] at h
  have hle : |φ| ≤ |b - a| / 2 := by
    by_contra hlt
    exact absurd h (not_le.2 (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
      (Complex.abs_arg_le_pi _) (not_le.1 hlt)))
  have hd : b - a ≠ 0 := sub_ne_zero.2 hne.symm
  have hq : |φ / (b - a)| ≤ 1 / 2 := by
    rw [abs_div, div_le_iff₀ (abs_pos.2 hd)]
    linarith
  refine ⟨⟨1 / 2 + φ / (b - a), by linarith [(abs_le.1 hq).1], by linarith [(abs_le.1 hq).2]⟩, ?_⟩
  rw [hzφ]
  show (Circle.exp (a + (1 / 2 + φ / (b - a)) * (b - a)) : ℂ) = _
  congr 2
  rw [add_mul, div_mul_cancel₀ _ hd]
  ring

/-- Arcs that are disjoint where their labels agree have open convex neighbourhoods in the plane
that are disjoint there too. -/
theorem exists_convex_nhds_rimArc {ι β : Type*} [Finite ι] (own : ι → β) (a b : ι → ℝ)
    (hne : ∀ i, a i ≠ b i) (hlt : ∀ i, |b i - a i| < 2 * π)
    (hd : Pairwise fun i j => own i = own j →
      Disjoint (range (rimArc (a i) (b i))) (range (rimArc (a j) (b j)))) :
    ∃ N : ι → Set ℂ, (∀ i, IsOpen (N i) ∧ Convex ℝ (N i) ∧ ∀ t, (rimArc (a i) (b i) t : ℂ) ∈ N i) ∧
      Pairwise fun i j => own i = own j → Disjoint (N i) (N j) := by
  classical
  -- a level between the ends of the first arc and the top of the second
  have h : ∀ i j, ∃ m : ℝ, i ≠ j → own i = own j → m < Real.cos (|b i - a i| / 2) ∧
      ∀ t, arcHeight (a i) (b i) (rimArc (a j) (b j) t : ℂ) < m := fun i j => by
    by_cases hij : i ≠ j ∧ own i = own j
    swap
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hij⟩
    obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
      ((continuous_arcHeight (a i) (b i)).comp (continuous_subtype_val.comp
        (continuous_rimArc (a j) (b j)))).continuousOn
    have hlt0 : arcHeight (a i) (b i) (rimArc (a j) (b j) t₀ : ℂ) <
        Real.cos (|b i - a i| / 2) := not_le.1 fun hle => by
      obtain ⟨s, hs⟩ := exists_rimArc_eq (hne i) (Circle.norm_coe _) hle
      exact disjoint_left.1 (hd hij.1 hij.2) ⟨s, Subtype.ext hs⟩ ⟨t₀, rfl⟩
    obtain ⟨m, hm1, hm2⟩ := exists_between hlt0
    exact ⟨m, fun _ _ => ⟨hm2, fun t => lt_of_le_of_lt (ht₀ (mem_univ t)) hm1⟩⟩
  choose m hm using h
  refine ⟨fun i => ⋂ j ∈ {j | i ≠ j ∧ own i = own j},
    ({z | m i j < arcHeight (a i) (b i) z} ∩ {z | arcHeight (a j) (b j) z < m j i}),
    fun i => ⟨?_, ?_, fun t => ?_⟩, fun i j hij ho => disjoint_left.2 fun z hz hz' => ?_⟩
  · exact (toFinite _).isOpen_biInter fun j _ =>
      (isOpen_lt continuous_const (continuous_arcHeight _ _)).inter
        (isOpen_lt (continuous_arcHeight _ _) continuous_const)
  · exact convex_iInter₂ fun j _ => (convex_arcHeight _ _ _).1.inter (convex_arcHeight _ _ _).2
  · exact mem_iInter₂.2 fun j hj =>
      ⟨(hm i j hj.1 hj.2).1.trans_le (le_arcHeight_rimArc (hlt i) t),
        (hm j i hj.1.symm hj.2.symm).2 t⟩
  · exact lt_asymm (show m i j < _ from (mem_iInter₂.1 hz j ⟨hij, ho⟩).1)
      (show _ < m i j from (mem_iInter₂.1 hz' i ⟨hij.symm, ho.symm⟩).2)

/-- The parameter of an arc extends over the disc. -/
theorem exists_retraction_rimArc {a b : ℝ} (hne : a ≠ b) (hlt : |b - a| < 2 * π) :
    ∃ ρ : C(closedBall (0 : ℂ) 1, I), ∀ t, ρ (rimArc a b t) = t := by
  obtain ⟨ρ, hρ⟩ := (⟨Subtype.val, continuous_subtype_val⟩ : C(I, ℝ)).exists_extension
    ((continuous_rimArc a b).isClosedEmbedding (injective_rimArc hne hlt))
  refine ⟨⟨fun z => projIcc 0 1 zero_le_one (ρ z), continuous_projIcc.comp ρ.continuous⟩,
    fun t => ?_⟩
  have h : ρ (rimArc a b t) = (t : ℝ) := congrFun (congrArg DFunLike.coe hρ) t
  show projIcc 0 1 zero_le_one (ρ (rimArc a b t)) = t
  rw [h, projIcc_val]

end SkeinStructure.Guts
