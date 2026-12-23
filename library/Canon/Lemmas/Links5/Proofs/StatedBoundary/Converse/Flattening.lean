/-
A change of heights which makes an inclined plane horizontal near the edge of a column.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Skein.TwoPunctures
import Canon.Lemmas.Skein.Wall.TranslationPush
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Slot
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Flattening a column at the edge

In a column over a half disc at the boundary, with the coordinates `x`, `y` and the height `z` in
`(-1, 1)`, the models of the boundary relations lie in the plane `z = -y`.  A change of heights
makes this plane horizontal near the edge and lifts it a little next to the edge, as much as the
standard pictures of the relations for tangles of bands want.

## Main definitions

* `Links5.flatDrop`: the amount by which the plane goes down.
* `Links5.IsFlattening`: the changes of heights.

## Main result

* `Links5.exists_isFlattening`: the change of heights.
-/

open Set Filter Function Skein
open Canon.Skein (IsPositiveHalfPlaneChart thickeningModel)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5

/-! ### The amount -/

/-- The amount by which the point `(x, y)` of the inclined plane goes down. -/
def flatDrop (w x y : ℝ) : ℝ :=
  Real.smoothTransition (3 - 4 * x) * (5 / 16 - y) -
    4 * w * Real.smoothTransition (1 - 6 * x) * (1 / 2 - 2 * y)

/-- The amount as a part of `5 / 8`, cut off far from the middle of the column. -/
def dropWeight (w x y : ℝ) : ℝ :=
  Real.smoothTransition (6 - 64 * y ^ 2) * (8 / 5 * flatDrop w x y)

theorem contDiff_dropWeight (w : ℝ) : ContDiff ℝ ∞ fun p : ℝ × ℝ => dropWeight w p.1 p.2 := by
  unfold dropWeight flatDrop
  fun_prop

variable {w x y : ℝ}

theorem dropWeight_of_abs_le (hy : |y| ≤ 1 / 4) : dropWeight w x y = 8 / 5 * flatDrop w x y := by
  have : y ^ 2 ≤ (1 / 4) ^ 2 := sq_le_sq' (abs_le.1 hy).1 (abs_le.1 hy).2
  rw [dropWeight, Real.smoothTransition.one_of_one_le (by linarith), one_mul]

/-- Where the weight does not vanish the point is near the middle of the column. -/
theorem le_of_dropWeight_ne_zero (h : dropWeight w x y ≠ 0) : x ≤ 3 / 4 ∧ |y| ≤ 5 / 16 := by
  constructor
  · by_contra hx
    push Not at hx
    refine h ?_
    rw [dropWeight, flatDrop, Real.smoothTransition.zero_of_nonpos (show 3 - 4 * x ≤ 0 by linarith),
      Real.smoothTransition.zero_of_nonpos (show 1 - 6 * x ≤ 0 by linarith)]
    ring
  · by_contra hy
    push Not at hy
    refine h ?_
    have : (5 / 16) ^ 2 < y ^ 2 := by
      rw [← sq_abs y]
      exact pow_lt_pow_left₀ hy (by norm_num) two_ne_zero
    rw [dropWeight, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

theorem dropWeight_mem (hw : 0 ≤ w) (hw' : w ≤ 1 / 32) : dropWeight w x y ∈ Icc (0 : ℝ) 1 := by
  by_cases h : dropWeight w x y = 0
  · rw [h]
    exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨-, hy⟩ := le_of_dropWeight_ne_zero h
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  have h0 := Real.smoothTransition.nonneg (6 - 64 * y ^ 2)
  have h1 := Real.smoothTransition.le_one (6 - 64 * y ^ 2)
  have key : flatDrop w x y ∈ Icc (0 : ℝ) (5 / 8) := by
    have t0 := Real.smoothTransition.nonneg (3 - 4 * x)
    have t1 := Real.smoothTransition.le_one (3 - 4 * x)
    rcases le_or_gt (1 / 6) x with hx | hx
    · rw [flatDrop, Real.smoothTransition.zero_of_nonpos (show 1 - 6 * x ≤ 0 by linarith)]
      constructor <;> nlinarith
    · have s0 := Real.smoothTransition.nonneg (1 - 6 * x)
      have s1 := Real.smoothTransition.le_one (1 - 6 * x)
      rw [flatDrop, Real.smoothTransition.one_of_one_le (show 1 ≤ 3 - 4 * x by linarith)]
      set k := 4 * w * Real.smoothTransition (1 - 6 * x)
      have k0 : 0 ≤ k := by positivity
      have k1 : k ≤ 1 / 8 := by nlinarith
      constructor <;> nlinarith
  rw [dropWeight]
  constructor <;> nlinarith [key.1, key.2]

/-! ### Functions on a chart at the boundary -/

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {o : Canon.ManifoldOrientation (𝓡∂ 2) F}
  {ψ : EuclideanHalfSpace 2 → F}

/-- A smooth function of the coordinates of a chart at the boundary, which vanishes far away, is a
smooth function on the surface. -/
theorem exists_contMDiff_eq_coords (hψ : IsPositiveHalfPlaneChart o ψ) {M : ℝ → ℝ → ℝ}
    (hM : ContDiff ℝ ∞ fun p : ℝ × ℝ => M p.1 p.2)
    (h0 : ∀ x y, M x y ≠ 0 → x ≤ 3 ∧ |y| ≤ 3) :
    ∃ m : F → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ m ∧ (∀ p, m (ψ p) = M (p.1 0) (p.1 1)) ∧
      ∀ z ∉ range ψ, m z = 0 := by
  classical
  let m : F → ℝ := fun z => if z ∈ range ψ then M ((invFun ψ z).1 0) ((invFun ψ z).1 1) else 0
  have hm : ∀ p, m (ψ p) = M (p.1 0) (p.1 1) := fun p => by
    have : Nonempty (EuclideanHalfSpace 2) := ⟨p⟩
    simp only [m, mem_range_self, if_true, leftInverse_invFun hψ.1.injective p]
  refine ⟨m, contMDiff_of_tsupport fun z hz => ?_, hm, fun z hz => if_neg hz⟩
  have hsub : tsupport m ⊆ ψ '' standardHalfDisc := by
    refine closure_minimal (fun z hz => ?_)
      (TwoPunctures.isCompact_standardHalfDisc.image hψ.1.continuous).isClosed
    by_cases hr : z ∈ range ψ
    · obtain ⟨p, rfl⟩ := hr
      rw [mem_support, hm] at hz
      obtain ⟨h1, h2⟩ := h0 _ _ hz
      refine ⟨p, fun k => ?_, rfl⟩
      fin_cases k
      exacts [(abs_of_nonneg p.2).trans_le h1, h2]
    · exact absurd (if_neg hr) hz
  obtain ⟨p, -, rfl⟩ := hsub hz
  have : Nonempty (EuclideanHalfSpace 2) := ⟨p⟩
  have hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun w : EuclideanHalfSpace 2 => w.1) := (𝓡∂ 2).contMDiff
  have hc : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => M (v 0) (v 1) :=
    hM.comp (f := fun v : EuclideanSpace ℝ (Fin 2) => (v 0, v 1)) (by fun_prop)
  refine ((hc.contMDiff.comp hv).contMDiffAt.comp (ψ p)
    (hψ.contMDiffAt_invFun p)).congr_of_eventuallyEq ?_
  filter_upwards [hψ.1.isOpen_range.mem_nhds (mem_range_self p)] with z hz
  exact if_pos hz

/-- The functions `f u` are a family of changes of heights, the identity at the time `0`, outside
the chart `ψ` and near the top and the bottom of the column, which takes the points next to the
inclined plane down by the part `u` of `flatDrop w`. -/
structure IsFlattening (ψ : EuclideanHalfSpace 2 → F) (c r w : ℝ) (f : ℝ → F × ℝ → ℝ) : Prop where
  smooth : ContMDiff (𝓘(ℝ).prod thickeningModel) 𝓘(ℝ) ∞ fun q : ℝ × F × ℝ => f q.1 q.2
  zero : ∀ q, f 0 q = q.2
  deriv_pos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z t, 0 < deriv (fun s => f u (z, s)) t
  off : ∀ u q, q.1 ∉ range ψ → f u q = q.2
  far : ∀ u z h, 31 / 32 ≤ |h| → f u (z, c + r * h) = c + r * h
  near : ∀ u p h, |p.1 1| ≤ 1 / 4 → |h| ≤ 5 / 16 →
    f u (ψ p, c + r * h) = c + r * (h - u * flatDrop w (p.1 0) (p.1 1))

/-- **Flattening.** -/
theorem exists_isFlattening (hψ : IsPositiveHalfPlaneChart o ψ) (c : ℝ) {r : ℝ} (hr : 0 < r)
    (hw : 0 ≤ w) (hw' : w ≤ 1 / 32) : ∃ f : ℝ → F × ℝ → ℝ, IsFlattening ψ c r w f := by
  obtain ⟨m, hm, hmψ, hm0⟩ := exists_contMDiff_eq_coords hψ (contDiff_dropWeight w) fun x y h => by
    obtain ⟨h1, h2⟩ := le_of_dropWeight_ne_zero h
    exact ⟨h1.trans (by norm_num), h2.trans (by norm_num)⟩
  have hmI : ∀ z, m z ∈ Icc (0 : ℝ) 1 := fun z => by
    by_cases hz : z ∈ range ψ
    · obtain ⟨p, rfl⟩ := hz
      rw [hmψ]
      exact dropWeight_mem hw hw'
    · rw [hm0 z hz]
      exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨g, hg, hg', hgout, hgin⟩ := KRel.exists_translationPush (a₀ := -(31 / 32))
    (a₁ := -(5 / 16)) (b₀ := 5 / 16) (b₁ := 31 / 32) (D := -(5 / 8)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hcr : ∀ h, (c + r * h - c) / r = h := fun h => by
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hr.ne']
  refine ⟨fun u q => q.2 + u * m q.1 * (c + r * g ((q.2 - c) / r) - q.2), ?_, fun q => by simp,
    fun u hu z t => ?_, fun u q hq => by simp [hm0 _ hq], fun u z h hh => ?_, fun u p h hy hh => ?_⟩
  · have h2 : ContMDiff (𝓘(ℝ).prod thickeningModel) 𝓘(ℝ) ∞ fun q : ℝ × F × ℝ => q.2.2 :=
      contMDiff_snd.comp contMDiff_snd
    have h3 : ContMDiff (𝓘(ℝ).prod thickeningModel) 𝓘(ℝ) ∞ fun q : ℝ × F × ℝ => m q.2.1 :=
      hm.comp (contMDiff_fst.comp contMDiff_snd)
    have hG : ContDiff ℝ ∞ fun t : ℝ => c + r * g ((t - c) / r) - t := by fun_prop
    exact h2.add ((contMDiff_fst.mul h3).mul (hG.contMDiff.comp h2))
  · have hd : HasDerivAt (fun s => s + u * m z * (c + r * g ((s - c) / r) - s))
        (1 + u * m z * (r * (deriv g ((t - c) / r) * (1 / r)) - 1)) t := by
      have h1 := ((hg.differentiable (by simp) ((t - c) / r)).hasDerivAt).comp t
        (((hasDerivAt_id t).sub_const c).div_const r)
      exact (hasDerivAt_id t).add
        ((((h1.const_mul r).const_add c).sub (hasDerivAt_id t)).const_mul _)
    rw [hd.deriv, show r * (deriv g ((t - c) / r) * (1 / r)) = deriv g ((t - c) / r) by field_simp]
    have h0 := hg' ((t - c) / r)
    have k0 : 0 ≤ u * m z := mul_nonneg hu.1 (hmI z).1
    have k1 : u * m z ≤ 1 := mul_le_one₀ hu.2 (hmI z).1 (hmI z).2
    rcases k0.eq_or_lt with e | k0
    · rw [← e]
      norm_num
    · nlinarith [mul_pos k0 h0]
  · show c + r * h + u * m z * (c + r * g ((c + r * h - c) / r) - (c + r * h)) = c + r * h
    rw [hcr, hgout h (by rcases le_abs'.1 hh with h | h; exacts [.inl h, .inr h]), sub_self,
      mul_zero, add_zero]
  · show c + r * h + u * m (ψ p) * (c + r * g ((c + r * h - c) / r) - (c + r * h)) = _
    rw [hcr, hgin h (abs_le.1 hh), hmψ, dropWeight_of_abs_le hy]
    ring

end Links5
