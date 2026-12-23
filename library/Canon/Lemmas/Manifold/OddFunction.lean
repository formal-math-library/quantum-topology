/-
Odd functions for a free involution whose zeros are regular.
-/
import Canon.Lemmas.Manifold.RegularValue
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-!
# Odd functions with regular zeros

Let `τ` be a smooth involution without fixed points of a manifold, and call a real function `φ`
*odd* when `φ ∘ τ = -φ`.  A smooth odd function can be changed, away from a closed set near which
it does not vanish, into a smooth odd function all of whose zeros in a given compact set are
regular points: the differential does not vanish there.  The change is a combination of
finitely many odd bump functions `g - g ∘ τ`, so it has compact support, and it is as small as
one wishes.

The coefficients are chosen one at a time.  Each bump is equal to `1` on an open set, where
adding a multiple of it shifts the function by a constant: by Sard's theorem the shift can be
chosen so that the zeros there become regular (`Manifold.exists_mem_Ioo_forall_mfderiv_ne_zero`).
On a compact set where the zeros are already regular they stay regular when the multiple is
small (`Manifold.exists_pos_forall_abs_lt_regular_of_isCompact`).

## Main results

* `Manifold.exists_pos_forall_abs_lt_regular_of_isCompact`: regularity of the zeros on a compact
  set is stable under small multiples of a second function.
* `Manifold.exists_forall_regular_of_plateaus`: the choice of the coefficients for a finite
  family of functions with plateaus.
* `Manifold.exists_contMDiff_antiInvariant_regular`: an odd function with regular zeros.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-! ### Stability of regular zeros -/

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The differential of a smooth real function at an interior point vanishes as soon as the
function read in the chart at the point has vanishing derivative. -/
theorem mfderiv_eq_zero_of_fderiv_comp_extChartAt_symm {f : F → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {x : F} (hx : I.IsInteriorPoint x)
    (h : fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) = 0) :
    mfderiv I 𝓘(ℝ, ℝ) f x = 0 := by
  have hmd : MDifferentiableAt I 𝓘(ℝ, ℝ) f x := hf.mdifferentiableAt (by simp)
  rw [hmd.mfderiv]
  have hrange : range I ∈ 𝓝 (extChartAt I x x) := by
    have h1 := I.isInteriorPoint_iff.1 hx
    exact mem_interior_iff_mem_nhds.1 (interior_mono (extChartAt_target_subset_range x) h1)
  rw [fderivWithin_of_mem_nhds hrange]
  have hw : writtenInExtChartAt I 𝓘(ℝ, ℝ) x f = f ∘ (extChartAt I x).symm := by
    ext z
    simp only [writtenInExtChartAt, extChartAt, mfld_simps]
    rfl
  rw [hw]
  exact h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The sum of a smooth real function and a multiple of another one is smooth. -/
theorem contMDiff_add_const_mul {φ ψ : F → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (t : ℝ) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ fun y => φ y + t * ψ y :=
  hφ.add (contMDiff_const.mul hψ)

omit [FiniteDimensional ℝ E] in
/-- **Regular zeros are stable near a point.**  Let `φ` and `ψ` be smooth real functions on a
manifold all of whose points are interior points, and let `x` be a point which is not a zero of
`φ` at which the differential of `φ` vanishes.  Then for all `t` small enough, no point near `x`
is a zero of `φ + t ψ` at which the differential of `φ + t ψ` vanishes. -/
theorem exists_pos_nhds_forall_abs_lt_regular (hF : ∀ x : F, I.IsInteriorPoint x)
    {φ ψ : F → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (x : F)
    (h : φ x = 0 → mfderiv I 𝓘(ℝ, ℝ) φ x ≠ 0) :
    ∃ η > 0, ∃ U ∈ 𝓝 x, ∀ t : ℝ, |t| < η → ∀ y ∈ U, φ y + t * ψ y = 0 →
      mfderiv I 𝓘(ℝ, ℝ) (fun y => φ y + t * ψ y) y ≠ 0 := by
  by_cases h0 : φ x = 0
  · -- the differential of `φ` does not vanish at `x`: read everything in the chart at `x`
    have hd := h h0
    have hint : extChartAt I x x ∈ interior (extChartAt I x).target :=
      I.isInteriorPoint_iff.1 (hF x)
    have hFon : ContDiffOn ℝ ∞ (φ ∘ (extChartAt I x).symm) (interior (extChartAt I x).target) :=
      (contMDiffOn_iff_contDiffOn.1
        (hφ.comp_contMDiffOn (contMDiffOn_extChartAt_symm x))).mono interior_subset
    have hGon : ContDiffOn ℝ ∞ (ψ ∘ (extChartAt I x).symm) (interior (extChartAt I x).target) :=
      (contMDiffOn_iff_contDiffOn.1
        (hψ.comp_contMDiffOn (contMDiffOn_extChartAt_symm x))).mono interior_subset
    have hFc : ContinuousAt (fderiv ℝ (φ ∘ (extChartAt I x).symm)) (extChartAt I x x) :=
      ((hFon.continuousOn_fderiv_of_isOpen isOpen_interior (by simp)).continuousAt
        (isOpen_interior.mem_nhds hint))
    have hGc : ContinuousAt (fderiv ℝ (ψ ∘ (extChartAt I x).symm)) (extChartAt I x x) :=
      ((hGon.continuousOn_fderiv_of_isOpen isOpen_interior (by simp)).continuousAt
        (isOpen_interior.mem_nhds hint))
    have hne : fderiv ℝ (φ ∘ (extChartAt I x).symm) (extChartAt I x x) ≠ 0 := fun h0' =>
      hd (mfderiv_eq_zero_of_fderiv_comp_extChartAt_symm hφ (hF x) h0')
    set c : ℝ := ‖fderiv ℝ (φ ∘ (extChartAt I x).symm) (extChartAt I x x)‖ / 2 with hc
    set B : ℝ := ‖fderiv ℝ (ψ ∘ (extChartAt I x).symm) (extChartAt I x x)‖ + 1 with hB
    have hcpos : 0 < c := by
      rw [hc]
      exact half_pos (norm_pos_iff.2 hne)
    have hBpos : 0 < B := by
      rw [hB]
      positivity
    have hV1 : ∀ᶠ z in 𝓝 (extChartAt I x x),
        c < ‖fderiv ℝ (φ ∘ (extChartAt I x).symm) z‖ :=
      hFc.norm.eventually (lt_mem_nhds (by rw [hc]; exact half_lt_self (norm_pos_iff.2 hne)))
    have hV2 : ∀ᶠ z in 𝓝 (extChartAt I x x),
        ‖fderiv ℝ (ψ ∘ (extChartAt I x).symm) z‖ < B :=
      hGc.norm.eventually (gt_mem_nhds (by rw [hB]; exact lt_add_one _))
    have hV3 : ∀ᶠ z in 𝓝 (extChartAt I x x), z ∈ interior (extChartAt I x).target :=
      isOpen_interior.mem_nhds hint
    have hU : ∀ᶠ y in 𝓝 x, y ∈ (chartAt H x).source ∧
        c < ‖fderiv ℝ (φ ∘ (extChartAt I x).symm) (extChartAt I x y)‖ ∧
        ‖fderiv ℝ (ψ ∘ (extChartAt I x).symm) (extChartAt I x y)‖ < B ∧
        extChartAt I x y ∈ interior (extChartAt I x).target := by
      have hcont := continuousAt_extChartAt (I := I) x
      filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x),
        hcont.eventually hV1, hcont.eventually hV2, hcont.eventually hV3] with y h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    refine ⟨c / B, div_pos hcpos hBpos, _, hU, fun t ht y hy _ hdy => ?_⟩
    obtain ⟨hys, hy1, hy2, hy3⟩ := hy
    have hzero := (fderiv_comp_extChartAt_symm_eq_zero (contMDiff_add_const_mul hφ hψ t) x hys
      (hF y) hdy).2
    have hFd : DifferentiableAt ℝ (φ ∘ (extChartAt I x).symm) (extChartAt I x y) :=
      (hFon.contDiffAt (isOpen_interior.mem_nhds hy3)).differentiableAt (by simp)
    have hGd : DifferentiableAt ℝ (ψ ∘ (extChartAt I x).symm) (extChartAt I x y) :=
      (hGon.contDiffAt (isOpen_interior.mem_nhds hy3)).differentiableAt (by simp)
    have hsum : fderiv ℝ ((fun y => φ y + t * ψ y) ∘ (extChartAt I x).symm) (extChartAt I x y) =
        fderiv ℝ (φ ∘ (extChartAt I x).symm) (extChartAt I x y) +
          t • fderiv ℝ (ψ ∘ (extChartAt I x).symm) (extChartAt I x y) := by
      have e : ((fun y => φ y + t * ψ y) ∘ (extChartAt I x).symm) =
          fun z => (φ ∘ (extChartAt I x).symm) z + t * (ψ ∘ (extChartAt I x).symm) z := rfl
      rw [e, fderiv_fun_add hFd (hGd.const_mul t), fderiv_const_mul hGd]
    rw [hsum] at hzero
    have hnorm : ‖fderiv ℝ (φ ∘ (extChartAt I x).symm) (extChartAt I x y)‖ =
        |t| * ‖fderiv ℝ (ψ ∘ (extChartAt I x).symm) (extChartAt I x y)‖ := by
      rw [eq_neg_of_add_eq_zero_left hzero, norm_neg, norm_smul, Real.norm_eq_abs]
    have hlt : |t| * ‖fderiv ℝ (ψ ∘ (extChartAt I x).symm) (extChartAt I x y)‖ < c := by
      have h1 : |t| * ‖fderiv ℝ (ψ ∘ (extChartAt I x).symm) (extChartAt I x y)‖ ≤ |t| * B :=
        mul_le_mul_of_nonneg_left hy2.le (abs_nonneg t)
      have h2 : |t| * B < c := (lt_div_iff₀ hBpos).1 ht
      exact h1.trans_lt h2
    rw [hnorm] at hy1
    exact lt_irrefl _ (hy1.trans hlt)
  · -- `φ` does not vanish at `x`
    have hφc : ContinuousAt φ x := hφ.continuous.continuousAt
    have hψc : ContinuousAt ψ x := hψ.continuous.continuousAt
    have hpos : 0 < |φ x| := abs_pos.2 h0
    have hBpos : 0 < |ψ x| + 1 := by positivity
    have hU : ∀ᶠ y in 𝓝 x, |φ x| / 2 < |φ y| ∧ |ψ y| < |ψ x| + 1 := by
      filter_upwards [hφc.abs.eventually (lt_mem_nhds (half_lt_self hpos)),
        hψc.abs.eventually (gt_mem_nhds (lt_add_one _))] with y h1 h2
      exact ⟨h1, h2⟩
    refine ⟨|φ x| / 2 / (|ψ x| + 1), div_pos (half_pos hpos) hBpos, _, hU,
      fun t ht y hy hy0 _ => ?_⟩
    obtain ⟨hy1, hy2⟩ := hy
    have h1 : |φ y| = |t| * |ψ y| := by
      rw [eq_neg_of_add_eq_zero_left hy0, abs_neg, abs_mul]
    have h2 : |t| * |ψ y| ≤ |t| * (|ψ x| + 1) := mul_le_mul_of_nonneg_left hy2.le (abs_nonneg t)
    have h3 : |t| * (|ψ x| + 1) < |φ x| / 2 := (lt_div_iff₀ hBpos).1 ht
    rw [h1] at hy1
    exact lt_irrefl _ (hy1.trans (h2.trans_lt h3))

omit [FiniteDimensional ℝ E] in
/-- **Regular zeros are stable on a compact set.**  Let `φ` and `ψ` be smooth real functions on
a manifold all of whose points are interior points, and let `Q` be a compact set on which the
zeros of `φ` are regular: the differential of `φ` does not vanish there.  Then for all `t` small
enough the zeros of `φ + t ψ` on `Q` are regular. -/
theorem exists_pos_forall_abs_lt_regular_of_isCompact (hF : ∀ x : F, I.IsInteriorPoint x)
    {φ ψ : F → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) {Q : Set F}
    (hQ : IsCompact Q) (h : ∀ x ∈ Q, φ x = 0 → mfderiv I 𝓘(ℝ, ℝ) φ x ≠ 0) :
    ∃ η > 0, ∀ t : ℝ, |t| < η → ∀ y ∈ Q, φ y + t * ψ y = 0 →
      mfderiv I 𝓘(ℝ, ℝ) (fun y => φ y + t * ψ y) y ≠ 0 := by
  refine hQ.induction_on (p := fun S => ∃ η > 0, ∀ t : ℝ, |t| < η → ∀ y ∈ S,
    φ y + t * ψ y = 0 → mfderiv I 𝓘(ℝ, ℝ) (fun y => φ y + t * ψ y) y ≠ 0) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, fun t _ y hy => absurd hy (notMem_empty y)⟩
  · rintro S T hST ⟨η, hη, hT⟩
    exact ⟨η, hη, fun t ht y hy => hT t ht y (hST hy)⟩
  · rintro S T ⟨η₁, hη₁, hS⟩ ⟨η₂, hη₂, hT⟩
    refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun t ht y hy => ?_⟩
    rcases hy with hy | hy
    · exact hS t (ht.trans_le (min_le_left _ _)) y hy
    · exact hT t (ht.trans_le (min_le_right _ _)) y hy
  · intro x hx
    obtain ⟨η, hη, U, hU, hUη⟩ := exists_pos_nhds_forall_abs_lt_regular hF hφ hψ x (h x hx)
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, η, hη, hUη⟩

omit [FiniteDimensional ℝ E] in
/-- **A shift on a plateau.**  Let `ψ` be equal to `1` on an open set `U`, and let `-t` be a
regular value of the smooth function `φ`.  Then the zeros of `φ + t ψ` in `U` which are interior
points of the manifold are regular. -/
theorem mfderiv_add_mul_ne_zero_of_plateau {φ ψ : F → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    {U : Set F} (hU : IsOpen U) (hψU : ∀ y ∈ U, ψ y = 1) {t : ℝ}
    (ht : ∀ x, φ x = -t → mfderiv I 𝓘(ℝ, ℝ) φ x ≠ 0) {y : F} (hy : y ∈ U)
    (hyi : I.IsInteriorPoint y) (h0 : φ y + t * ψ y = 0) :
    mfderiv I 𝓘(ℝ, ℝ) (fun y => φ y + t * ψ y) y ≠ 0 := by
  have heq : (fun y => φ y + t * ψ y) =ᶠ[𝓝 y] fun y => φ y + t := by
    filter_upwards [hU.mem_nhds hy] with z hz
    rw [hψU z hz, mul_one]
  rw [heq.mfderiv_eq]
  intro hd
  have hsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun y => φ y + t := hφ.add contMDiff_const
  have h1 := (fderiv_comp_extChartAt_symm_eq_zero hsm y (mem_chart_source H y) hyi hd).2
  have e : ((fun y => φ y + t) ∘ (extChartAt I y).symm) =
      fun z => (φ ∘ (extChartAt I y).symm) z + t := rfl
  rw [e, fderiv_add_const] at h1
  refine ht y ?_ (mfderiv_eq_zero_of_fderiv_comp_extChartAt_symm hφ hyi h1)
  rw [hψU y hy, mul_one] at h0
  linarith

/-! ### The choice of the coefficients -/

/-- **Coefficients for a finite family of functions with plateaus.**  Let `φ₀` be a smooth real
function on a σ-compact manifold all of whose points are interior points, and let `ψ i` be
finitely many smooth functions, each equal to `1` on an open set `U i` containing a compact set
`T i`.  For every `δ > 0` there are coefficients `c i` of absolute value less than `δ` such that
all zeros of `φ₀ + ∑ i, c i ψ i` in the sets `T i` are regular. -/
theorem exists_forall_regular_of_plateaus [SigmaCompactSpace F]
    (hF : ∀ x : F, I.IsInteriorPoint x) {ι : Type*} [DecidableEq ι] (s : Finset ι) {φ₀ : F → ℝ}
    (hφ₀ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ₀) {ψ : ι → F → ℝ} (hψ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ψ i))
    {T U : ι → Set F} (hU : ∀ i, IsOpen (U i)) (hTU : ∀ i, T i ⊆ U i)
    (hψU : ∀ i, ∀ y ∈ U i, ψ i y = 1) (hT : ∀ i, IsCompact (T i)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ι → ℝ, (∀ i, |c i| < δ) ∧ ∀ i ∈ s, ∀ y ∈ T i,
      φ₀ y + ∑ j ∈ s, c j * ψ j y = 0 →
        mfderiv I 𝓘(ℝ, ℝ) (fun y => φ₀ y + ∑ j ∈ s, c j * ψ j y) y ≠ 0 := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, fun _ => by rw [abs_zero]; exact hδ, fun i hi => absurd hi (by simp)⟩
  | insert a s ha ih =>
    obtain ⟨c, hc, hreg⟩ := ih
    -- the function obtained so far
    have hsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun y => φ₀ y + ∑ j ∈ s, c j * ψ j y :=
      hφ₀.add (ContMDiff.sum fun j _ => contMDiff_const.mul (hψ j))
    have hQ : IsCompact (⋃ i ∈ s, T i) := s.isCompact_biUnion fun i _ => hT i
    obtain ⟨η, hη, hstab⟩ := exists_pos_forall_abs_lt_regular_of_isCompact hF hsm (hψ a) hQ
      (fun x hx => by
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
        exact hreg i hi x hxi)
    obtain ⟨v, hv, hvreg⟩ := exists_mem_Ioo_forall_mfderiv_ne_zero hF hsm
      (a := -(min δ η)) (b := 0) (by rw [neg_lt_zero]; exact lt_min hδ hη)
    have hvabs : |-v| < min δ η := by
      rw [abs_neg, abs_lt]
      exact ⟨hv.1, hv.2.trans (lt_min hδ hη)⟩
    -- the new function
    have hfun : (fun y => φ₀ y + ∑ j ∈ insert a s, Function.update c a (-v) j * ψ j y) =
        fun y => (φ₀ y + ∑ j ∈ s, c j * ψ j y) + -v * ψ a y := by
      funext y
      rw [Finset.sum_insert ha, Function.update_self]
      have hsum : ∑ j ∈ s, Function.update c a (-v) j * ψ j y = ∑ j ∈ s, c j * ψ j y :=
        Finset.sum_congr rfl fun j hj => by
          have hja : j ≠ a := fun h => ha (h ▸ hj)
          rw [Function.update_of_ne hja]
      rw [hsum]
      ring
    refine ⟨Function.update c a (-v), fun i => ?_, fun i hi y hy h0 => ?_⟩
    · by_cases hia : i = a
      · rw [hia, Function.update_self]
        exact hvabs.trans_le (min_le_left _ _)
      · rw [Function.update_of_ne hia]
        exact hc i
    · rw [hfun]
      have h0' : (φ₀ y + ∑ j ∈ s, c j * ψ j y) + -v * ψ a y = 0 := by
        have := congrFun hfun y
        rw [← this]
        exact h0
      rcases Finset.mem_insert.1 hi with rfl | his
      · exact mfderiv_add_mul_ne_zero_of_plateau hsm (hU i) (hψU i)
          (fun x hx => hvreg x (by rw [hx, neg_neg])) (hTU i hy) (hF y) h0'
      · exact hstab (-v) (hvabs.trans_le (min_le_right _ _)) y
          (mem_iUnion₂.2 ⟨i, his, hy⟩) h0'

/-! ### Bump functions off their image under a map -/

/-- **A bump function whose support is moved off itself.**  Let `τ` be a continuous map of a
Hausdorff σ-compact manifold with `τ x ≠ x`, and let `W` be an open set containing `x`.  There
are a smooth function `g` with values in `[0, 1]`, a compact set `D ⊆ W` outside which `g`
vanishes and which `τ` maps off itself, an open set `U` on which `g = 1`, and a closed
neighbourhood `T ⊆ U` of `x`. -/
theorem exists_bump_disjoint_image [T2Space F] [SigmaCompactSpace F] {τ : F → F}
    (hτ : Continuous τ) {x : F} (hx : τ x ≠ x) {W : Set F} (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ (g : F → ℝ) (D U T : Set F), ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧ (∀ y, g y ∈ Icc (0 : ℝ) 1) ∧
      IsCompact D ∧ D ⊆ W ∧ (∀ y, y ∉ D → g y = 0) ∧ (∀ y ∈ D, τ y ∉ D) ∧ IsOpen U ∧
      (∀ y ∈ U, g y = 1) ∧ T ∈ 𝓝 x ∧ IsClosed T ∧ T ⊆ U := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace F := ChartedSpace.locallyCompactSpace H F
  obtain ⟨A, B, hA, hB, hxA, hxB, hAB⟩ := t2_separation hx.symm
  -- a neighbourhood of `x` in `W` which `τ` maps off itself
  have hN : A ∩ τ ⁻¹' B ∩ W ∈ 𝓝 x :=
    ((hA.inter (hB.preimage hτ)).inter hW).mem_nhds ⟨⟨hxA, hxB⟩, hxW⟩
  obtain ⟨D, hD, hDN, hDc⟩ := local_compact_nhds hN
  obtain ⟨f, hf1, hf0, hf01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞))
    (s := {x}) (t := D) isClosed_singleton
    (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 hD))
  rw [nhdsSet_singleton] at hf1
  obtain ⟨U, hUsub, hUo, hxU⟩ := mem_nhds_iff.1 hf1
  obtain ⟨T, hT, hTc, hTU⟩ := exists_mem_nhds_isClosed_subset (hUo.mem_nhds hxU)
  refine ⟨f, D, U, T, f.contMDiff, hf01, hDc, fun y hy => (hDN hy).2, hf0, fun y hy hτy => ?_,
    hUo, fun y hy => hUsub hy, hT, hTc, hTU⟩
  exact disjoint_left.1 hAB (hDN hτy).1.1 (hDN hy).1.2

/-! ### Odd functions with regular zeros -/

/-- **An odd function with regular zeros.**  Let `τ` be a smooth involution without fixed points
of a Hausdorff σ-compact manifold all of whose points are interior points, and let `φ₀` be a
smooth real function with `φ₀ ∘ τ = -φ₀`, which does not vanish on an open set `O` containing a
closed set `C`.  For every compact set `K` and every `ε > 0` there is a smooth function `φ` with
`φ ∘ τ = -φ` which is equal to `φ₀` near `C`, differs from `φ₀` by at most `ε` and on a compact
set only, and all of whose zeros in `K` are regular: its differential does not vanish there. -/
theorem exists_contMDiff_antiInvariant_regular [T2Space F] [SigmaCompactSpace F]
    (hF : ∀ x : F, I.IsInteriorPoint x) {τ : F → F} (hτ : ContMDiff I I ∞ τ)
    (hinv : ∀ x, τ (τ x) = x) (hfree : ∀ x, τ x ≠ x) {φ₀ : F → ℝ}
    (hφ₀ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ₀) (hanti : ∀ x, φ₀ (τ x) = -φ₀ x) {C O K : Set F}
    (hC : IsClosed C) (hO : IsOpen O) (hCO : C ⊆ O) (hne : ∀ x ∈ O, φ₀ x ≠ 0)
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : F → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ φ ∧ (∀ x, φ (τ x) = -φ x) ∧
      (∀ᶠ x in 𝓝ˢ C, φ x = φ₀ x) ∧ HasCompactSupport (fun x => φ x - φ₀ x) ∧
      (∀ x, |φ x - φ₀ x| ≤ ε) ∧ ∀ x ∈ K, φ x = 0 → mfderiv I 𝓘(ℝ, ℝ) φ x ≠ 0 := by
  classical
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace F := ChartedSpace.locallyCompactSpace H F
  have hτc : Continuous τ := hτ.continuous
  -- the closed set and the open set made invariant
  have hC' : IsClosed (C ∪ τ ⁻¹' C) := hC.union (hC.preimage hτc)
  have hO' : IsOpen (O ∪ τ ⁻¹' O) := hO.union (hO.preimage hτc)
  have hCO' : C ∪ τ ⁻¹' C ⊆ O ∪ τ ⁻¹' O := union_subset_union hCO (preimage_mono hCO)
  have hne' : ∀ x ∈ O ∪ τ ⁻¹' O, φ₀ x ≠ 0 := by
    rintro x (hx | hx)
    · exact hne x hx
    · intro h0
      exact hne (τ x) hx (by rw [hanti, h0, neg_zero])
  -- an invariant open neighbourhood `V₁` of the closed set, and a larger one `V₂`
  obtain ⟨V, hVo, hCV, hVO⟩ := normal_exists_closure_subset hC' hO' hCO'
  have hV₁o : IsOpen (V ∩ τ ⁻¹' V) := hVo.inter (hVo.preimage hτc)
  have hCV₁ : C ⊆ V ∩ τ ⁻¹' V := fun x hx =>
    ⟨hCV (Or.inl hx), hCV (Or.inr (by rw [mem_preimage, hinv]; exact hx))⟩
  have hV₁O : closure (V ∩ τ ⁻¹' V) ⊆ O ∪ τ ⁻¹' O :=
    (closure_mono inter_subset_left).trans hVO
  have hV₁inv : ∀ y ∈ closure (V ∩ τ ⁻¹' V), τ y ∈ closure (V ∩ τ ⁻¹' V) := by
    intro y hy
    have h1 : τ y ∈ closure (τ '' (V ∩ τ ⁻¹' V)) :=
      image_closure_subset_closure_image hτc (mem_image_of_mem τ hy)
    refine closure_mono ?_ h1
    rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
    exact ⟨hz2, by rw [mem_preimage, hinv]; exact hz1⟩
  obtain ⟨V₂, hV₂o, hV₁V₂, hV₂O⟩ := normal_exists_closure_subset isClosed_closure hO' hV₁O
  -- a lower bound of `|φ₀|` on the part of `K` in the closure of `V₂`
  obtain ⟨m, hm, hmle⟩ : ∃ m > 0, ∀ y ∈ K ∩ closure V₂, m ≤ |φ₀ y| := by
    have hcomp : IsCompact (K ∩ closure V₂) := hK.inter_right isClosed_closure
    rcases (K ∩ closure V₂).eq_empty_or_nonempty with hemp | hnon
    · exact ⟨1, one_pos, fun y hy => absurd hy (by rw [hemp]; exact notMem_empty y)⟩
    · obtain ⟨y₀, hy₀, hmin⟩ := hcomp.exists_isMinOn hnon
        (continuous_abs.comp hφ₀.continuous).continuousOn
      exact ⟨|φ₀ y₀|, abs_pos.2 (hne' y₀ (hV₂O hy₀.2)), fun y hy => hmin hy⟩
  -- the bump functions at the points of the rest of `K`
  have hK₄ : IsCompact (K \ V₂) := hK.diff hV₂o
  have hlocal : ∀ i : ↥(K \ V₂), ∃ (g : F → ℝ) (D U T : Set F),
      ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧ (∀ y, g y ∈ Icc (0 : ℝ) 1) ∧ IsCompact D ∧
      D ⊆ (closure (V ∩ τ ⁻¹' V))ᶜ ∧ (∀ y, y ∉ D → g y = 0) ∧ (∀ y ∈ D, τ y ∉ D) ∧ IsOpen U ∧
      (∀ y ∈ U, g y = 1) ∧ T ∈ 𝓝 (i : F) ∧ IsClosed T ∧ T ⊆ U := fun i =>
    exists_bump_disjoint_image hτc (hfree i) isClosed_closure.isOpen_compl
      (fun h => i.2.2 (hV₁V₂ h))
  choose g D U T hg hg01 hDc hDW hg0 hDτ hUo hgU hTn hTc hTU using hlocal
  -- the odd bump functions
  set ψ : ↥(K \ V₂) → F → ℝ := fun i y => g i y - g i (τ y) with hψdef
  have hψsm : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ψ i) := fun i => (hg i).sub ((hg i).comp hτ)
  have hψU : ∀ i, ∀ y ∈ U i, ψ i y = 1 := by
    intro i y hy
    have hyD : y ∈ D i := by
      by_contra hyD
      have h1 := hgU i y hy
      rw [hg0 i y hyD] at h1
      exact zero_ne_one h1
    rw [hψdef]
    simp only
    rw [hgU i y hy, hg0 i (τ y) (hDτ i y hyD), sub_zero]
  have hψanti : ∀ i y, ψ i (τ y) = -ψ i y := by
    intro i y
    rw [hψdef]
    simp only
    rw [hinv, neg_sub]
  have hψzero : ∀ i y, y ∉ D i → τ y ∉ D i → ψ i y = 0 := by
    intro i y h1 h2
    rw [hψdef]
    simp only
    rw [hg0 i y h1, hg0 i (τ y) h2, sub_zero]
  have hψle : ∀ i y, |ψ i y| ≤ 1 := by
    intro i y
    rw [hψdef]
    simp only
    by_cases hyD : y ∈ D i
    · rw [hg0 i (τ y) (hDτ i y hyD), sub_zero, abs_le]
      exact ⟨by linarith [(hg01 i y).1], (hg01 i y).2⟩
    · rw [hg0 i y hyD, zero_sub, abs_neg, abs_le]
      exact ⟨by linarith [(hg01 i (τ y)).1], (hg01 i (τ y)).2⟩
  have hψV₁ : ∀ i, ∀ y ∈ closure (V ∩ τ ⁻¹' V), ψ i y = 0 := fun i y hy =>
    hψzero i y (fun h => hDW i h hy) fun h => hDW i h (hV₁inv y hy)
  -- finitely many of the closed neighbourhoods cover
  obtain ⟨t, ht⟩ := hK₄.elim_nhds_subcover' (fun x hx => T ⟨x, hx⟩) fun x hx => hTn ⟨x, hx⟩
  -- the coefficients
  set δ : ℝ := min ε m / (t.card + 1) with hδdef
  have hcard : (0 : ℝ) < t.card + 1 := by positivity
  have hδ : 0 < δ := div_pos (lt_min hε hm) hcard
  obtain ⟨c, hc, hreg⟩ := exists_forall_regular_of_plateaus hF t hφ₀ hψsm
    (T := fun i => (K \ V₂) ∩ T i) hUo (fun i => inter_subset_right.trans (hTU i)) hψU
    (fun i => hK₄.inter_right (hTc i)) hδ
  -- the bound on the change
  have hbound : ∀ y, |∑ j ∈ t, c j * ψ j y| < min ε m := by
    intro y
    have h1 : |∑ j ∈ t, c j * ψ j y| ≤ ∑ j ∈ t, δ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      calc |c j| * |ψ j y| ≤ δ * 1 :=
            mul_le_mul (hc j).le (hψle j y) (abs_nonneg _) hδ.le
        _ = δ := mul_one δ
    have h2 : ∑ j ∈ t, δ = t.card * δ := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : (t.card : ℝ) * δ < min ε m := by
      have h4 : ((t.card : ℝ) + 1) * δ = min ε m := by
        rw [hδdef]
        field_simp
      nlinarith
    exact (h1.trans_eq h2).trans_lt h3
  refine ⟨fun y => φ₀ y + ∑ j ∈ t, c j * ψ j y,
    hφ₀.add (ContMDiff.sum fun j _ => contMDiff_const.mul (hψsm j)), fun x => ?_, ?_, ?_,
    fun x => ?_, fun x hx h0 => ?_⟩
  · -- odd
    show φ₀ (τ x) + ∑ j ∈ t, c j * ψ j (τ x) = -(φ₀ x + ∑ j ∈ t, c j * ψ j x)
    rw [hanti, neg_add, ← Finset.sum_neg_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    rw [hψanti, mul_neg]
  · -- equal to `φ₀` near `C`
    refine Filter.eventually_of_mem (hV₁o.mem_nhdsSet.2 hCV₁) fun y hy => ?_
    show φ₀ y + ∑ j ∈ t, c j * ψ j y = φ₀ y
    rw [Finset.sum_eq_zero fun j _ => by rw [hψV₁ j y (subset_closure hy), mul_zero], add_zero]
  · -- the change has compact support
    refine HasCompactSupport.intro (K := ⋃ i ∈ t, (D i ∪ τ '' D i))
      (t.isCompact_biUnion fun i _ => (hDc i).union ((hDc i).image hτc)) fun y hy => ?_
    show φ₀ y + ∑ j ∈ t, c j * ψ j y - φ₀ y = 0
    rw [add_sub_cancel_left]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [hψzero j y (fun h => hy (mem_iUnion₂.2 ⟨j, hj, Or.inl h⟩))
      (fun h => hy (mem_iUnion₂.2 ⟨j, hj, Or.inr ⟨τ y, h, hinv y⟩⟩)), mul_zero]
  · -- the change is small
    show |φ₀ x + ∑ j ∈ t, c j * ψ j x - φ₀ x| ≤ ε
    rw [add_sub_cancel_left]
    exact (hbound x).le.trans (min_le_left _ _)
  · -- the zeros in `K` are regular
    have h0' : φ₀ x + ∑ j ∈ t, c j * ψ j x = 0 := h0
    by_cases hxV : x ∈ V₂
    · exfalso
      have h1 := hmle x ⟨hx, subset_closure hxV⟩
      have h2 := (hbound x).trans_le (min_le_right _ _)
      have h3 : ∑ j ∈ t, c j * ψ j x = -φ₀ x := by linarith
      rw [h3, abs_neg] at h2
      exact lt_irrefl _ (h1.trans_lt h2)
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht ⟨hx, hxV⟩)
      exact hreg i hi x ⟨⟨hx, hxV⟩, hxi⟩ h0'

end Manifold
