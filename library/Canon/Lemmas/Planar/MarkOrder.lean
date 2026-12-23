import Canon.Skein.Planar.Algebra
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Order.IntermediateValue

/-!
# The cyclic order of the marked points of a disc

The index of a marked point of a disc of a planar tangle is its rank in the clockwise order from
the star.  It does not depend on the point of the star, and orientation-preserving
diffeomorphisms that respect disc, marks and star keep it.

## Main statements

* `PlanarAlgebra.StarTensor.markOrder`: the ranks are kept.
* `PlanarAlgebra.StarTensor.isMark_unique`: an index has one marked point.
* `PlanarAlgebra.StarTensor.markPt_transport`: marks go to marks of the same index.
-/

noncomputable section

open Set Metric

namespace PlanarAlgebra.StarTensor

open PlanarAlgebra

/-- The identity of `ℂ` is an oriented diffeomorphism. -/
lemma isOrientedDiffeo_refl : IsOrientedDiffeo (Homeomorph.refl ℂ) := by
  refine ⟨contDiff_id, contDiff_id, fun z => ?_⟩
  have h : fderiv ℝ (⇑(Homeomorph.refl ℂ)) z = ContinuousLinearMap.id ℝ ℂ := fderiv_id
  rw [h, ContinuousLinearMap.coe_id, LinearMap.det_id]
  exact zero_lt_one

/-- The clockwise angle, in the chart of `Dᵢ`, from `w` to `q`. -/
def theta (T : PlanarTangle) (i : Fin (T.diagram.n + 1)) (w q : ℂ) : ℝ :=
  toIcoMod Real.two_pi_pos 0
    (Complex.arg ((T.diagram.chart i).symm w / (T.diagram.chart i).symm q))

open Classical in
/-- The number of marks of `∂Dᵢ` clockwise before `p`, starting from `w`. -/
def rank (T : PlanarTangle) (i : Fin (T.diagram.n + 1)) (w p : ℂ) : ℕ :=
  ((T.diagram.marks i).filter fun q => theta T i w q < theta T i w p).card

/-- A marked point has index `a` when its rank from some point of the star is `a`. -/
lemma isMark_iff {T : PlanarTangle} {i : Fin (T.diagram.n + 1)} {a : ℕ} {p : ℂ} :
    T.IsMark i a p ↔ p ∈ T.diagram.marks i ∧ ∃ w ∈ T.star i, rank T i w p = a :=
  Iff.rfl

/-- The cyclic order of marks: an oriented diffeomorphism carrying the disc, marks and
starred interval of `Dᵢ` onto those of `D_j` preserves the ranks of the marks, read from any
points of the starred intervals. -/
def MarkOrder : Prop :=
  ∀ (T S : PlanarTangle) (i : Fin (T.diagram.n + 1)) (j : Fin (S.diagram.n + 1)) (φ : ℂ ≃ₜ ℂ),
    IsOrientedDiffeo φ → φ '' T.diagram.disc i = S.diagram.disc j →
    φ '' ↑(T.diagram.marks i) = ↑(S.diagram.marks j) → φ '' T.star i = S.star j →
    ∀ w ∈ T.star i, ∀ w' ∈ S.star j, ∀ p ∈ T.diagram.marks i,
      rank T i w p = rank S j w' (φ p)

section Rank

variable {T : PlanarTangle} {i : Fin (T.diagram.n + 1)}

/-- A point of a star lies on the circle of its disc and is no marked point. -/
lemma star_sub {w : ℂ} (hw : w ∈ T.star i) :
    w ∈ T.diagram.chart i '' sphere 0 1 \ ↑(T.diagram.marks i) := by
  by_cases h : T.diagram.colour i = 0
  · rw [T.star_zero i h] at hw; exact hw.elim
  obtain ⟨⟨z, -, hz⟩, -⟩ := T.star_spec i h
  rw [hz] at hw
  exact connectedComponentIn_subset _ _ hw

/-- In the chart of its disc a marked point has norm `1`. -/
lemma norm_symm_mark {q : ℂ} (hq : q ∈ T.diagram.marks i) :
    ‖(T.diagram.chart i).symm q‖ = 1 := by
  obtain ⟨u, hu, rfl⟩ := T.diagram.marks_sub i hq
  simpa using hu

/-- Distinct marked points are seen under distinct clockwise angles from the star. -/
lemma theta_injOn {w : ℂ} (hw : w ∈ T.star i) :
    InjOn (theta T i w) ↑(T.diagram.marks i) := by
  intro q hq q' hq' h
  obtain ⟨⟨u, hu, hwu⟩, -⟩ := star_sub hw
  have hu1 : ‖(T.diagram.chart i).symm w‖ = 1 := by rw [← hwu]; simpa using hu
  have hn : ‖(T.diagram.chart i).symm q‖ = 1 := norm_symm_mark hq
  have hn' : ‖(T.diagram.chart i).symm q'‖ = 1 := norm_symm_mark hq'
  obtain ⟨m, hm⟩ := (toIcoMod_eq_toIcoMod _).1 h
  set x := Complex.arg ((T.diagram.chart i).symm w / (T.diagram.chart i).symm q)
  set y := Complex.arg ((T.diagram.chart i).symm w / (T.diagram.chart i).symm q')
  have hx1 := Complex.neg_pi_lt_arg ((T.diagram.chart i).symm w / (T.diagram.chart i).symm q)
  have hx2 := Complex.arg_le_pi ((T.diagram.chart i).symm w / (T.diagram.chart i).symm q)
  have hy1 := Complex.neg_pi_lt_arg ((T.diagram.chart i).symm w / (T.diagram.chart i).symm q')
  have hy2 := Complex.arg_le_pi ((T.diagram.chart i).symm w / (T.diagram.chart i).symm q')
  have hm0 : m = 0 := by
    rw [zsmul_eq_mul] at hm
    have hpi := Real.pi_pos
    have h1 : (m : ℝ) < 1 := by nlinarith
    have h2 : (-1 : ℝ) < m := by nlinarith
    have h1' : m < 1 := by exact_mod_cast h1
    have h2' : -1 < m := by exact_mod_cast h2
    omega
  rw [hm0, zero_smul, sub_eq_zero] at hm
  have hq0 : (T.diagram.chart i).symm q ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  have hq0' : (T.diagram.chart i).symm q' ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hn'; exact zero_ne_one hn'
  have he := Complex.ext_norm_arg (x := (T.diagram.chart i).symm w / (T.diagram.chart i).symm q)
    (y := (T.diagram.chart i).symm w / (T.diagram.chart i).symm q')
    (by rw [norm_div, norm_div, hn, hn']) hm.symm
  have hw0 : (T.diagram.chart i).symm w ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hu1; exact zero_ne_one hu1
  rw [div_eq_div_iff hq0 hq0'] at he
  exact ((T.diagram.chart i).symm.injective (mul_left_cancel₀ hw0 he)).symm

open Classical in
/-- Ranks along an injective function are a bijection onto `range (card M)`. -/
lemma rank_bij_aux {M : Finset ℂ} {f : ℂ → ℝ} (hf : InjOn f ↑M) :
    (∀ p ∈ M, (M.filter fun q => f q < f p).card < M.card) ∧
    InjOn (fun p => (M.filter fun q => f q < f p).card) ↑M ∧
    ∀ a < M.card, ∃ p ∈ M, (M.filter fun q => f q < f p).card = a := by
  have hlt : ∀ p ∈ M, (M.filter fun q => f q < f p).card < M.card := fun p hp =>
    Finset.card_lt_card (Finset.filter_ssubset.2 ⟨p, hp, lt_irrefl _⟩)
  have hmono : ∀ p ∈ M, ∀ p' ∈ M, f p < f p' →
      (M.filter fun q => f q < f p).card < (M.filter fun q => f q < f p').card := by
    intro p hp p' hp' h
    refine Finset.card_lt_card ⟨fun q hq => ?_, fun hs => ?_⟩
    · simp only [Finset.mem_filter] at hq ⊢; exact ⟨hq.1, hq.2.trans h⟩
    · have := hs (Finset.mem_filter.2 ⟨hp, h⟩)
      simp at this
  have hinj : InjOn (fun p => (M.filter fun q => f q < f p).card) ↑M := by
    intro p hp p' hp' h
    by_contra hne
    rcases lt_trichotomy (f p) (f p') with h' | h' | h'
    · exact absurd h (hmono p hp p' hp' h').ne
    · exact hne (hf hp hp' h')
    · exact absurd h (hmono p' hp' p hp h').ne'
  refine ⟨hlt, hinj, fun a ha => ?_⟩
  have hsub : M.image (fun p => (M.filter fun q => f q < f p).card) ⊆ Finset.range M.card :=
    fun b hb => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hb
      exact Finset.mem_range.2 (hlt p hp)
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_range, Finset.card_image_of_injOn hinj])
  have : a ∈ M.image (fun p => (M.filter fun q => f q < f p).card) := by
    rw [heq]; exact Finset.mem_range.2 ha
  simpa using this

/-- The rank of a marked point is below the number of marks. -/
lemma rank_lt {w p : ℂ} (hw : w ∈ T.star i) (hp : p ∈ T.diagram.marks i) :
    rank T i w p < 2 * T.diagram.colour i := by
  rw [← T.diagram.card_marks i]; exact (rank_bij_aux (theta_injOn hw)).1 p hp

/-- Distinct marked points have distinct ranks. -/
lemma rank_injOn {w : ℂ} (hw : w ∈ T.star i) : InjOn (rank T i w) ↑(T.diagram.marks i) :=
  (rank_bij_aux (theta_injOn hw)).2.1

/-- Every index below the number of marks is a rank. -/
lemma rank_surj {w : ℂ} (hw : w ∈ T.star i) {a : ℕ} (ha : a < 2 * T.diagram.colour i) :
    ∃ p ∈ T.diagram.marks i, rank T i w p = a := by
  rw [← T.diagram.card_marks i] at ha; exact (rank_bij_aux (theta_injOn hw)).2.2 a ha

/-- A disc of nonzero colour has a nonempty star. -/
lemma star_nonempty (h : T.diagram.colour i ≠ 0) : (T.star i).Nonempty := by
  obtain ⟨⟨z, hz, hs⟩, -⟩ := T.star_spec i h
  exact ⟨z, hs ▸ mem_connectedComponentIn hz⟩

/-- A disc with a marked point has nonzero colour. -/
lemma colour_ne_zero_of_mem {p : ℂ} (hp : p ∈ T.diagram.marks i) : T.diagram.colour i ≠ 0 := by
  intro h
  have := T.diagram.card_marks i
  rw [h, mul_zero, Finset.card_eq_zero] at this
  rw [this] at hp; simp at hp

end Rank

section CyclicOrder

open Filter Topology Complex Real

/-- A step in the proof that diffeomorphisms keep the cyclic order of marks (`det_complex`). -/
lemma det_complex (L : ℂ →ₗ[ℝ] ℂ) :
    LinearMap.det L = (L 1).re * (L I).im - (L I).re * (L 1).im := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI]

/-- A step in the proof that diffeomorphisms keep the cyclic order of marks (`sq_re_add_sq_im`). -/
lemma sq_re_add_sq_im {u : ℂ} (hu : ‖u‖ = 1) : u.re ^ 2 + u.im ^ 2 = 1 := by
  have := Complex.sq_norm u
  rw [hu, Complex.normSq_apply] at this; nlinarith

/-- A step in the proof that diffeomorphisms keep the cyclic order of marks (`inv_eq_conj`). -/
lemma inv_eq_conj {v : ℂ} (hv : ‖v‖ = 1) : v⁻¹ = (starRingEnd ℂ) v := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hv]; simp

/-- A step in the proof that diffeomorphisms keep the cyclic order of marks (`det_frame`). -/
lemma det_frame (L : ℂ →ₗ[ℝ] ℂ) {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (L u / v).re * (L (I * u) / v).im - (L (I * u) / v).re * (L u / v).im =
      LinearMap.det L := by
  have h1 : u = u.re • (1 : ℂ) + u.im • I := by
    apply Complex.ext <;> simp
  have h2 : I * u = (-u.im) • (1 : ℂ) + u.re • I := by
    apply Complex.ext <;> simp
  have hu2 := sq_re_add_sq_im hu
  have hv2 := sq_re_add_sq_im hv
  rw [h2, h1, det_complex, div_eq_mul_inv, div_eq_mul_inv, inv_eq_conj hv]
  simp only [map_add, map_smul, mul_re, mul_im, add_re, add_im, smul_re, smul_im, conj_re,
    conj_im, smul_eq_mul, one_re, one_im, I_re, I_im]
  linear_combination ((L 1).re * (L I).im - (L I).re * (L 1).im) * (u.re ^ 2 + u.im ^ 2) * hv2
    + ((L 1).re * (L I).im - (L I).re * (L 1).im) * hu2

/-- A step in the proof that diffeomorphisms keep the cyclic order of marks (`toIcoMod_arg_eq`). -/
lemma toIcoMod_arg_eq {z : ℂ} (hz : z.re < 0 ∨ z.im ≠ 0) :
    toIcoMod Real.two_pi_pos 0 (arg z) = arg (-z) + π := by
  rcases lt_trichotomy z.im 0 with h | h | h
  · rw [arg_neg_eq_arg_add_pi_of_im_neg h]
    have h1 := neg_pi_lt_arg z
    have h2 : arg z < 0 := arg_neg_iff.2 h
    rw [← toIcoMod_add_right, show arg z + π + π = arg z + 2 * π by ring, toIcoMod_eq_self]
    constructor <;> linarith
  · have hr : z.re < 0 := hz.resolve_right (not_not.2 h)
    rw [arg_eq_pi_iff.2 ⟨hr, h⟩, arg_eq_zero_iff.2 ⟨by simp; linarith, by simp [h]⟩, zero_add,
      toIcoMod_eq_self]
    constructor <;> linarith [Real.pi_pos]
  · rw [arg_neg_eq_arg_sub_pi_of_im_pos h, sub_add_cancel, toIcoMod_eq_self]
    have h1 := arg_le_pi z
    have h2 : 0 ≤ arg z := arg_nonneg_iff.2 h.le
    constructor <;> linarith [Real.pi_pos]

/-- A step in the proof that diffeomorphisms keep the cyclic order of marks (`norm_mul_exp_toIcoMod`). -/
lemma norm_mul_exp_toIcoMod (z : ℂ) :
    ↑‖z‖ * exp (↑(toIcoMod Real.two_pi_pos 0 (arg z)) * I) = z := by
  conv_rhs => rw [← norm_mul_exp_arg_mul_I z]
  rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
  push_cast
  rw [sub_mul, Complex.exp_sub,
    show (↑(toIcoDiv Real.two_pi_pos 0 (arg z)) * (2 * ↑π) * I : ℂ) =
      ↑(toIcoDiv Real.two_pi_pos 0 (arg z)) * (2 * ↑π * I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, div_one]

/-- A step in the proof that diffeomorphisms keep the cyclic order of marks (`exp_toIcoMod_arg`). -/
lemma exp_toIcoMod_arg {z : ℂ} (hz : ‖z‖ = 1) :
    exp (↑(toIcoMod Real.two_pi_pos 0 (arg z)) * I) = z := by
  simpa [hz] using norm_mul_exp_toIcoMod z

/-- A step in the proof that diffeomorphisms keep the cyclic order of marks (`eq_of_toIcoMod_arg`). -/
lemma eq_of_toIcoMod_arg {x y : ℂ} (h : toIcoMod Real.two_pi_pos 0 (arg x) =
    toIcoMod Real.two_pi_pos 0 (arg y)) (hn : ‖x‖ = ‖y‖) : x = y := by
  rw [← norm_mul_exp_toIcoMod x, ← norm_mul_exp_toIcoMod y, h, hn]

/-- A step in the proof that diffeomorphisms keep the cyclic order of marks (`eq_zero_of_exp_mul_I`). -/
lemma eq_zero_of_exp_mul_I {t : ℝ} (h : exp (↑t * I) = 1) (h1 : -(2 * π) < t)
    (h2 : t < 2 * π) : t = 0 := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  have hn' : t = n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa using this
  have hpi := Real.pi_pos
  have : (n : ℝ) < 1 := by nlinarith
  have : (-1 : ℝ) < n := by nlinarith
  have : n = 0 := by
    have : n < 1 := by exact_mod_cast ‹(n : ℝ) < 1›
    have : -1 < n := by exact_mod_cast ‹(-1 : ℝ) < n›
    omega
  simp [hn', this]

/-- A step in the proof that diffeomorphisms keep the cyclic order of marks (`re_neg_or_im_ne`). -/
lemma re_neg_or_im_ne {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) : z.re < 0 ∨ z.im ≠ 0 := by
  by_contra h
  simp only [not_or, not_lt, not_not] at h
  have h2 := sq_re_add_sq_im hz
  rw [h.2] at h2
  have : z.re = 1 := by nlinarith
  exact h1 (Complex.ext (by simp [this]) (by simp [h.2]))

section Circle

/-- A step in the proof that diffeomorphisms keep the cyclic order of marks (`hasDerivAt_rot`). -/
lemma hasDerivAt_rot (u k : ℂ) :
    HasDerivAt (fun t : ℝ => u * exp (↑t * k)) (u * k) 0 := by
  refine (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const k).cexp.const_mul u).congr_deriv ?_
  simp

variable {ψ : ℂ ≃ₜ ℂ} {u : ℂ} (hb : ψ '' closedBall 0 1 = closedBall 0 1)
include hb

/-- A step in the proof that diffeomorphisms keep the cyclic order of marks (`norm_map_of_norm_eq_one`). -/
lemma norm_map_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : ‖ψ z‖ = 1 := by
  have h := ψ.image_frontier (closedBall 0 1)
  rw [hb, frontier_closedBall (0 : ℂ) one_ne_zero] at h
  have : ψ z ∈ sphere (0 : ℂ) 1 := h ▸ mem_image_of_mem ψ (by simpa using hz)
  simpa using this

/-- A step in the proof that diffeomorphisms keep the cyclic order of marks (`norm_map_le_one`). -/
lemma norm_map_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖ψ z‖ ≤ 1 := by
  have : ψ z ∈ closedBall (0 : ℂ) 1 := hb ▸ mem_image_of_mem ψ (by simpa using hz)
  simpa using this

/-- A step in the proof that diffeomorphisms keep the cyclic order of marks (`re_tangent`). -/
lemma re_tangent (hψ : DifferentiableAt ℝ ψ u) (hu : ‖u‖ = 1) :
    (fderiv ℝ ψ u (I * u) / ψ u).re = 0 := by
  have h1 := (hψ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_rot u I) (by simp)).norm_sq
  have h2 : (fun t : ℝ => ‖(ψ ∘ fun t : ℝ => u * exp (↑t * I)) t‖ ^ 2) = fun _ => 1 := by
    funext t
    rw [Function.comp_apply, norm_map_of_norm_eq_one hb (by simp [hu, norm_exp_ofReal_mul_I])]
    norm_num
  rw [h2] at h1
  have h3 := h1.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  simp only [Function.comp_apply, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
    Complex.inner] at h3
  rw [div_eq_mul_inv, inv_eq_conj (norm_map_of_norm_eq_one hb hu), mul_comm I u]
  linarith

/-- A step in the proof that diffeomorphisms keep the cyclic order of marks (`re_radial`). -/
lemma re_radial (hψ : DifferentiableAt ℝ ψ u) (hu : ‖u‖ = 1) :
    0 ≤ (fderiv ℝ ψ u u / ψ u).re := by
  have hr : HasDerivAt (fun s : ℝ => u * (1 - (s : ℂ))) (-u) 0 := by
    refine (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_sub 1).const_mul u).congr_deriv ?_
    simp
  have h1 := (hψ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hr (by simp)).norm_sq
  rw [hasDerivAt_iff_tendsto_slope] at h1
  have h2 := h1.mono_left (nhdsWithin_mono _ (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun s hs => ne_of_gt hs))
  have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), slope (fun s : ℝ =>
      ‖(ψ ∘ fun s : ℝ => u * (1 - (s : ℂ))) s‖ ^ 2) 0 s ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
    rw [slope_def_field, sub_zero]
    apply div_nonpos_of_nonpos_of_nonneg _ hs.1.le
    simp only [Function.comp_apply, Complex.ofReal_zero, sub_zero, mul_one]
    rw [norm_map_of_norm_eq_one hb hu]
    have : ‖u * (1 - (s : ℂ))‖ ≤ 1 := by
      rw [norm_mul, hu, one_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith [hs.2])]
      linarith [hs.1]
    nlinarith [norm_map_le_one hb this, norm_nonneg (ψ (u * (1 - (s : ℂ))))]
  have h4 := le_of_tendsto h2 h3
  simp only [Function.comp_apply, Complex.ofReal_zero, sub_zero, mul_one, Complex.inner,
    map_neg] at h4
  rw [div_eq_mul_inv, inv_eq_conj (norm_map_of_norm_eq_one hb hu)]
  simp only [neg_mul, neg_re] at h4
  linarith

/-- A step in the proof that diffeomorphisms keep the cyclic order of marks (`im_tangent_pos`). -/
lemma im_tangent_pos (hψ : DifferentiableAt ℝ ψ u)
    (hdet : 0 < LinearMap.det (fderiv ℝ ψ u : ℂ →ₗ[ℝ] ℂ)) (hu : ‖u‖ = 1) :
    0 < (fderiv ℝ ψ u (I * u) / ψ u).im := by
  have h := det_frame (fderiv ℝ ψ u : ℂ →ₗ[ℝ] ℂ) hu (norm_map_of_norm_eq_one hb hu)
  simp only [ContinuousLinearMap.coe_coe] at h
  rw [re_tangent hb hψ hu, zero_mul, sub_zero] at h
  exact pos_of_mul_pos_right (h ▸ hdet) (re_radial hb hψ hu)

omit hb in
/-- A step in the proof that diffeomorphisms keep the cyclic order of marks (`map_ne_zero_of`). -/
lemma map_ne_zero_of (hu : ‖ψ u‖ = 1) : ψ u ≠ 0 := by
  intro h; rw [h, norm_zero] at hu; exact zero_ne_one hu

/-- The quotient `ψ u / ψ (u e^{-it})`. -/
def quot (ψ : ℂ ≃ₜ ℂ) (u : ℂ) (t : ℝ) : ℂ := ψ u / ψ (u * exp (↑t * -I))

/-- A step in the proof that diffeomorphisms keep the cyclic order of marks (`eventually_im_quot_pos`). -/
lemma eventually_im_quot_pos (hψ : DifferentiableAt ℝ ψ u)
    (hdet : 0 < LinearMap.det (fderiv ℝ ψ u : ℂ →ₗ[ℝ] ℂ)) (hu : ‖u‖ = 1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (quot ψ u t).im := by
  have hv := map_ne_zero_of (norm_map_of_norm_eq_one hb hu)
  have h1 := hψ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_rot u (-I)) (by simp)
  have h2 := (hasDerivAt_const (0 : ℝ) (ψ u)).div h1 (by simpa using hv)
  have h3 : HasDerivAt (quot ψ u) (fderiv ℝ ψ u (I * u) / ψ u) 0 := by
    refine h2.congr_deriv ?_
    simp only [Function.comp_apply, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    rw [show u * -I = -(I * u) by ring, map_neg]
    field_simp
    ring
  rw [hasDerivAt_iff_tendsto_slope] at h3
  have h4 := ((Complex.continuous_im.tendsto _).comp h3).mono_left
    (nhdsWithin_mono _ (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun s hs => ne_of_gt hs))
  filter_upwards [h4.eventually (lt_mem_nhds (im_tangent_pos hb hψ hdet hu)),
    self_mem_nhdsWithin] with t ht ht0
  have hq0 : quot ψ u 0 = 1 := by simp [quot, hv]
  simp only [Function.comp_apply, slope, vsub_eq_sub, hq0, sub_zero, Complex.real_smul,
    Complex.im_ofReal_mul, sub_im, one_im] at ht
  exact pos_of_mul_pos_right ht (inv_nonneg.2 (le_of_lt ht0))

omit hb in
/-- A step in the proof that diffeomorphisms keep the cyclic order of marks (`norm_rot`). -/
lemma norm_rot (hu : ‖u‖ = 1) (t : ℝ) : ‖u * exp (↑t * -I)‖ = 1 := by
  rw [norm_mul, hu, one_mul, show (↑t * -I : ℂ) = ↑(-t) * I by push_cast; ring,
    norm_exp_ofReal_mul_I]

/-- A step in the proof that diffeomorphisms keep the cyclic order of marks (`norm_quot`). -/
lemma norm_quot (hu : ‖u‖ = 1) (t : ℝ) : ‖quot ψ u t‖ = 1 := by
  rw [quot, norm_div, norm_map_of_norm_eq_one hb hu,
    norm_map_of_norm_eq_one hb (norm_rot hu t), div_one]

/-- A step in the proof that diffeomorphisms keep the cyclic order of marks (`continuous_quot`). -/
lemma continuous_quot (hu : ‖u‖ = 1) : Continuous (quot ψ u) :=
  continuous_const.div (ψ.continuous.comp (continuous_const.mul
    ((continuous_ofReal.mul continuous_const).cexp)))
    fun t => map_ne_zero_of (norm_map_of_norm_eq_one hb (norm_rot hu t))

/-- A step in the proof that diffeomorphisms keep the cyclic order of marks (`quot_inj`). -/
lemma quot_inj (hu : ‖u‖ = 1) {s t : ℝ} (h : quot ψ u s = quot ψ u t) :
    exp (↑(t - s) * I) = 1 := by
  have hv := map_ne_zero_of (norm_map_of_norm_eq_one hb hu)
  rw [quot, quot, div_eq_div_iff (map_ne_zero_of (norm_map_of_norm_eq_one hb (norm_rot hu s)))
    (map_ne_zero_of (norm_map_of_norm_eq_one hb (norm_rot hu t)))] at h
  have h2 := ψ.injective (mul_left_cancel₀ hv h)
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have h3 := mul_left_cancel₀ hu0 h2
  rw [show (↑(t - s) * I : ℂ) = ↑s * -I - ↑t * -I by push_cast; ring, Complex.exp_sub, h3,
    div_self (Complex.exp_ne_zero _)]

/-- A step in the proof that diffeomorphisms keep the cyclic order of marks (`quot_ne_one`). -/
lemma quot_ne_one (hu : ‖u‖ = 1) {t : ℝ} (ht : t ∈ Ioo 0 (2 * π)) : quot ψ u t ≠ 1 := by
  intro h
  have h0 : quot ψ u 0 = 1 := by simp [quot, map_ne_zero_of (norm_map_of_norm_eq_one hb hu)]
  have := eq_zero_of_exp_mul_I (quot_inj hb hu (h.trans h0.symm))
    (by linarith [ht.2, Real.pi_pos]) (by linarith [ht.1, Real.pi_pos])
  linarith [ht.1]

/-- The clockwise angle from `ψ u` to `ψ (u e^{-it})`. -/
def cw (ψ : ℂ ≃ₜ ℂ) (u : ℂ) (t : ℝ) : ℝ := toIcoMod Real.two_pi_pos 0 (arg (quot ψ u t))

/-- A step in the proof that diffeomorphisms keep the cyclic order of marks (`cw_continuousOn`). -/
lemma cw_continuousOn (hu : ‖u‖ = 1) : ContinuousOn (cw ψ u) (Ioo 0 (2 * π)) := by
  intro t ht
  have hs : -quot ψ u t ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    rcases re_neg_or_im_ne (norm_quot hb hu t) (quot_ne_one hb hu ht) with h | h
    · left; simp; linarith
    · right; simpa using h
  have hc : ContinuousAt (fun t => arg (-quot ψ u t) + π) t :=
    ((continuousAt_arg hs).comp (f := fun s => -quot ψ u s)
      (continuous_quot hb hu).neg.continuousAt).add
      continuousAt_const
  refine hc.continuousWithinAt.congr (fun s hs' => ?_) ?_
  · exact toIcoMod_arg_eq (re_neg_or_im_ne (norm_quot hb hu s) (quot_ne_one hb hu hs'))
  · exact toIcoMod_arg_eq (re_neg_or_im_ne (norm_quot hb hu t) (quot_ne_one hb hu ht))

/-- A step in the proof that diffeomorphisms keep the cyclic order of marks (`cw_injOn`). -/
lemma cw_injOn (hu : ‖u‖ = 1) : InjOn (cw ψ u) (Ioo 0 (2 * π)) := by
  intro s hs t ht h
  have h1 := quot_inj hb hu (eq_of_toIcoMod_arg h (by rw [norm_quot hb hu, norm_quot hb hu]))
  have := eq_zero_of_exp_mul_I h1 (by linarith [hs.2, ht.1]) (by linarith [hs.1, ht.2])
  linarith

/-- A step in the proof that diffeomorphisms keep the cyclic order of marks (`cw_strictMonoOn`). -/
lemma cw_strictMonoOn (hψ : DifferentiableAt ℝ ψ u)
    (hdet : 0 < LinearMap.det (fderiv ℝ ψ u : ℂ →ₗ[ℝ] ℂ)) (hu : ‖u‖ = 1) :
    StrictMonoOn (cw ψ u) (Ioo 0 (2 * π)) := by
  refine ((cw_continuousOn hb hu).strictMonoOn_of_injOn_Ioo (by positivity)
    (cw_injOn hb hu)).resolve_right fun hanti => ?_
  have hcw : ∀ t, 0 < (quot ψ u t).im → cw ψ u t = arg (quot ψ u t) := fun t ht => by
    rw [cw, toIcoMod_eq_self]
    exact ⟨arg_nonneg_iff.2 ht.le, by linarith [arg_le_pi (quot ψ u t), Real.pi_pos]⟩
  obtain ⟨t₀, ht₀, ht₀0, ht₀2⟩ := ((eventually_im_quot_pos hb hψ hdet hu).and
    (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * π))).exists
  have hpos : 0 < cw ψ u t₀ := by
    rw [hcw t₀ ht₀]
    refine lt_of_le_of_ne (arg_nonneg_iff.2 ht₀.le) (Ne.symm ?_)
    rw [Ne, arg_eq_zero_iff]; exact fun h => ht₀.ne' h.2
  have h0 : quot ψ u 0 = 1 := by simp [quot, map_ne_zero_of (norm_map_of_norm_eq_one hb hu)]
  have hlim : Tendsto (fun t => arg (quot ψ u t)) (𝓝 0) (𝓝 0) := by
    have := (continuousAt_arg (by simp [h0] : quot ψ u 0 ∈ slitPlane)).tendsto.comp
      ((continuous_quot hb hu).tendsto 0)
    simpa [Function.comp_def, h0] using this
  obtain ⟨s, hs, hs1, hs2⟩ := ((eventually_im_quot_pos hb hψ hdet hu).and
    (Filter.Eventually.and (Ioo_mem_nhdsGT ht₀0) ((hlim.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds hpos)))).exists
  have := hanti ⟨hs1.1, hs1.2.trans ht₀2⟩ ⟨ht₀0, ht₀2⟩ hs1.2
  rw [hcw s hs] at this
  linarith

end Circle

/-- A diffeomorphism is differentiable. -/
lemma diffeo_differentiableAt {f : ℂ ≃ₜ ℂ} (hf : IsOrientedDiffeo f) (z : ℂ) :
    DifferentiableAt ℝ f z :=
  (hf.1.differentiable (by simp)).differentiableAt

/-- The inverse of a diffeomorphism is differentiable. -/
lemma diffeo_differentiableAt_symm {f : ℂ ≃ₜ ℂ} (hf : IsOrientedDiffeo f) (z : ℂ) :
    DifferentiableAt ℝ f.symm z :=
  (hf.2.1.differentiable (by simp)).differentiableAt

/-- The inverse of an orientation-preserving diffeomorphism preserves orientation. -/
lemma diffeo_det_symm_pos {f : ℂ ≃ₜ ℂ} (hf : IsOrientedDiffeo f) (z : ℂ) :
    0 < LinearMap.det (fderiv ℝ f.symm z : ℂ →ₗ[ℝ] ℂ) := by
  have h1 : fderiv ℝ (f ∘ f.symm) z = ContinuousLinearMap.id ℝ ℂ := by
    rw [show (f ∘ f.symm : ℂ → ℂ) = id from funext f.apply_symm_apply]; exact fderiv_id
  rw [fderiv_comp z (diffeo_differentiableAt hf _) (diffeo_differentiableAt_symm hf z)] at h1
  have h2 := congrArg (fun L : ℂ →L[ℝ] ℂ => LinearMap.det (L : ℂ →ₗ[ℝ] ℂ)) h1
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, ContinuousLinearMap.coe_id,
    LinearMap.det_id] at h2
  exact pos_of_mul_pos_right (h2 ▸ zero_lt_one) (hf.2.2 _).le

/-- The chart transition `(chart j)⁻¹ ∘ φ ∘ chart i`. -/
def chartTrans (T S : PlanarTangle) (i : Fin (T.diagram.n + 1)) (j : Fin (S.diagram.n + 1))
    (φ : ℂ ≃ₜ ℂ) : ℂ ≃ₜ ℂ :=
  (T.diagram.chart i).trans (φ.trans (S.diagram.chart j).symm)

section Trans

variable {T S : PlanarTangle} {i : Fin (T.diagram.n + 1)} {j : Fin (S.diagram.n + 1)}
  {φ : ℂ ≃ₜ ℂ}

/-- A step in the proof that diffeomorphisms keep the cyclic order of marks (`chartTrans_apply`). -/
lemma chartTrans_apply (z : ℂ) :
    chartTrans T S i j φ z = (S.diagram.chart j).symm (φ (T.diagram.chart i z)) := rfl

/-- A step in the proof that diffeomorphisms keep the cyclic order of marks (`chartTrans_differentiableAt`). -/
lemma chartTrans_differentiableAt (hφ : IsOrientedDiffeo φ) (z : ℂ) :
    DifferentiableAt ℝ (chartTrans T S i j φ) z :=
  (diffeo_differentiableAt_symm (S.diagram.chart_diffeo j) _).comp z
    ((diffeo_differentiableAt hφ _).comp z
      (diffeo_differentiableAt (T.diagram.chart_diffeo i) z))

/-- A step in the proof that diffeomorphisms keep the cyclic order of marks (`chartTrans_det_pos`). -/
lemma chartTrans_det_pos (hφ : IsOrientedDiffeo φ) (z : ℂ) :
    0 < LinearMap.det (fderiv ℝ (chartTrans T S i j φ) z : ℂ →ₗ[ℝ] ℂ) := by
  have e : (chartTrans T S i j φ : ℂ → ℂ) =
      (S.diagram.chart j).symm ∘ (φ ∘ T.diagram.chart i) := rfl
  have hT := diffeo_differentiableAt (T.diagram.chart_diffeo i) z
  rw [e, fderiv_comp z (diffeo_differentiableAt_symm (S.diagram.chart_diffeo j) _)
    ((diffeo_differentiableAt hφ _).comp z hT), fderiv_comp z (diffeo_differentiableAt hφ _) hT,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp]
  exact mul_pos (diffeo_det_symm_pos (S.diagram.chart_diffeo j) _)
    (mul_pos (hφ.2.2 _) ((T.diagram.chart_diffeo i).2.2 _))

/-- A step in the proof that diffeomorphisms keep the cyclic order of marks (`chartTrans_image`). -/
lemma chartTrans_image (hd : φ '' T.diagram.disc i = S.diagram.disc j) :
    chartTrans T S i j φ '' closedBall 0 1 = closedBall 0 1 := by
  have e : (chartTrans T S i j φ : ℂ → ℂ) =
      (S.diagram.chart j).symm ∘ (φ ∘ T.diagram.chart i) := rfl
  rw [e, image_comp, image_comp, ← PlanarDiagram.disc, hd, PlanarDiagram.disc, image_image]
  simp

end Trans

/-- A step in the proof that diffeomorphisms keep the cyclic order of marks (`rot_of_norm`). -/
lemma rot_of_norm {u q : ℂ} (hu : ‖u‖ = 1) (hq : ‖q‖ = 1) (hne : q ≠ u) :
    toIcoMod two_pi_pos 0 (arg (u / q)) ∈ Ioo 0 (2 * π) ∧
      q = u * exp (↑(toIcoMod two_pi_pos 0 (arg (u / q))) * -I) := by
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have he := exp_toIcoMod_arg (z := u / q) (by rw [norm_div, hu, hq, div_one])
  have hm := toIcoMod_mem_Ico two_pi_pos 0 (arg (u / q))
  rw [zero_add] at hm
  refine ⟨⟨lt_of_le_of_ne hm.1 fun h => hne ?_, hm.2⟩, ?_⟩
  · rw [← h, Complex.ofReal_zero, zero_mul, Complex.exp_zero, eq_comm, div_eq_one_iff_eq hq0]
      at he
    exact he.symm
  · rw [show ∀ x : ℂ, x * -I = -(x * I) from fun x => by ring, Complex.exp_neg, he]
    field_simp

section Order

variable {T S : PlanarTangle} {i : Fin (T.diagram.n + 1)} {j : Fin (S.diagram.n + 1)}
  {φ : ℂ ≃ₜ ℂ}

/-- The clockwise angle in the image is a strictly increasing function of the old one. -/
lemma theta_transport {w q : ℂ} (hw : w ∈ T.diagram.chart i '' sphere 0 1)
    (hq : q ∈ T.diagram.chart i '' sphere 0 1) (hne : q ≠ w) :
    theta T i w q ∈ Ioo 0 (2 * π) ∧ theta S j (φ w) (φ q) =
      cw (chartTrans T S i j φ) ((T.diagram.chart i).symm w) (theta T i w q) := by
  obtain ⟨u, hu, rfl⟩ := hw
  obtain ⟨q', hq', rfl⟩ := hq
  have hne' : q' ≠ u := fun h => hne (h ▸ rfl)
  simp only [Homeomorph.symm_apply_apply, theta] at *
  obtain ⟨h1, h2⟩ := rot_of_norm (by simpa using hu) (by simpa using hq') hne'
  refine ⟨h1, ?_⟩
  rw [cw, quot, ← h2, chartTrans_apply, chartTrans_apply]

/-- An orientation-preserving diffeomorphism carrying a disc and its marks onto a disc and its
marks keeps the rank of every mark seen from a boundary point that is not a mark. -/
lemma rank_transport (hφ : IsOrientedDiffeo φ) (hd : φ '' T.diagram.disc i = S.diagram.disc j)
    (hm : φ '' ↑(T.diagram.marks i) = ↑(S.diagram.marks j)) {w p : ℂ}
    (hw : w ∈ T.diagram.chart i '' sphere 0 1 \ ↑(T.diagram.marks i))
    (hp : p ∈ T.diagram.marks i) : rank T i w p = rank S j (φ w) (φ p) := by
  have hb := chartTrans_image hd
  obtain ⟨u, hu, hwu⟩ := hw.1
  have hu' : ‖(T.diagram.chart i).symm w‖ = 1 := by rw [← hwu]; simpa using hu
  have hmono := cw_strictMonoOn hb (chartTrans_differentiableAt hφ _)
    (chartTrans_det_pos hφ _) hu'
  have key : ∀ q ∈ T.diagram.marks i, (theta S j (φ w) (φ q) < theta S j (φ w) (φ p) ↔
      theta T i w q < theta T i w p) := by
    intro q hq
    have hqw : ∀ {q}, q ∈ T.diagram.marks i → q ≠ w := fun hq h => hw.2 (h ▸ hq)
    obtain ⟨hq1, hq2⟩ := theta_transport hw.1 (T.diagram.marks_sub i hq) (hqw hq)
    obtain ⟨hp1, hp2⟩ := theta_transport hw.1 (T.diagram.marks_sub i hp) (hqw hp)
    rw [hq2, hp2]
    exact hmono.lt_iff_lt hq1 hp1
  classical
  unfold rank
  refine Finset.card_bij (fun q _ => φ q) (fun q hq => ?_) (fun q _ q' _ h => φ.injective h)
    (fun q hq => ?_)
  · rw [Finset.mem_filter] at hq ⊢
    refine ⟨?_, (key q hq.1).2 hq.2⟩
    have : φ q ∈ (↑(S.diagram.marks j) : Set ℂ) := hm ▸ mem_image_of_mem φ hq.1
    exact this
  · rw [Finset.mem_filter] at hq
    have : q ∈ φ '' ↑(T.diagram.marks i) := hm ▸ hq.1
    obtain ⟨a, ha, rfl⟩ := this
    exact ⟨a, Finset.mem_filter.2 ⟨ha, (key a ha).1 hq.2⟩, rfl⟩

/-- The clockwise angle to a marked point varies continuously off that point. -/
lemma continuousOn_theta {q : ℂ} (hq : q ∈ T.diagram.chart i '' sphere 0 1) :
    ContinuousOn (fun w => theta T i w q) (T.diagram.chart i '' sphere 0 1 \ {q}) := by
  obtain ⟨q', hq', rfl⟩ := hq
  have hq0 : q' ≠ 0 := by rintro rfl; simp at hq'
  have hz : ∀ w ∈ T.diagram.chart i '' sphere 0 1 \ {T.diagram.chart i q'},
      ((T.diagram.chart i).symm w / q').re < 0 ∨ ((T.diagram.chart i).symm w / q').im ≠ 0 := by
    rintro w ⟨⟨u, hu, rfl⟩, hne⟩
    simp only [Homeomorph.symm_apply_apply]
    refine re_neg_or_im_ne (by simp at hu hq'; rw [norm_div, hu, hq', div_one]) ?_
    rw [Ne, div_eq_one_iff_eq hq0]
    rintro rfl; exact hne rfl
  intro w hw
  have hs : -((T.diagram.chart i).symm w / q') ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    rcases hz w hw with h | h
    · left; simp; linarith
    · right; simpa using h
  have hc : ContinuousAt (fun w => arg (-((T.diagram.chart i).symm w / q')) + π) w :=
    ((continuousAt_arg hs).comp (f := fun w => -((T.diagram.chart i).symm w / q'))
      (((T.diagram.chart i).symm.continuous.div_const q').neg.continuousAt)).add
      continuousAt_const
  refine hc.continuousWithinAt.congr (fun s hs' => ?_) ?_ <;>
    simp only [theta, Homeomorph.symm_apply_apply]
  · exact toIcoMod_arg_eq (hz s hs')
  · exact toIcoMod_arg_eq (hz w hw)

/-- A continuous function without zeros on a connected set keeps its sign. -/
lemma neg_of_preconnected {s : Set ℂ} {F : ℂ → ℝ} (hs : IsPreconnected s) (hF : ContinuousOn F s)
    (h0 : ∀ x ∈ s, F x ≠ 0) {x y : ℂ} (hx : x ∈ s) (hy : y ∈ s) (h : F x < 0) : F y < 0 := by
  by_contra h'
  obtain ⟨z, hz, hz0⟩ := (hs.image F hF).Icc_subset (mem_image_of_mem F hx)
    (mem_image_of_mem F hy) ⟨h.le, not_lt.1 h'⟩
  exact h0 z hz hz0

/-- The rank does not depend on the point of the star. -/
lemma rank_indep {w w' p : ℂ} (hw : w ∈ T.star i) (hw' : w' ∈ T.star i)
    (hp : p ∈ T.diagram.marks i) : rank T i w p = rank T i w' p := by
  have hc : T.diagram.colour i ≠ 0 := colour_ne_zero_of_mem hp
  obtain ⟨⟨z, -, hz⟩, -⟩ := T.star_spec i hc
  have hs : IsPreconnected (T.star i) := hz ▸ isPreconnected_connectedComponentIn
  have key : ∀ {w w'}, w ∈ T.star i → w' ∈ T.star i → ∀ q ∈ T.diagram.marks i,
      theta T i w q < theta T i w p → theta T i w' q < theta T i w' p := by
    intro w w' hw hw' q hq h
    have hsub : ∀ {r}, r ∈ T.diagram.marks i →
        T.star i ⊆ T.diagram.chart i '' sphere 0 1 \ {r} := fun hr x hx =>
      ⟨(star_sub hx).1, fun h => (star_sub hx).2 (h ▸ hr)⟩
    have hF : ContinuousOn (fun x => theta T i x q - theta T i x p) (T.star i) :=
      ((continuousOn_theta (T.diagram.marks_sub i hq)).mono (hsub hq)).sub
        ((continuousOn_theta (T.diagram.marks_sub i hp)).mono (hsub hp))
    have h0 : ∀ x ∈ T.star i, theta T i x q - theta T i x p ≠ 0 := by
      intro x hx he
      have hqp := theta_injOn hx hq hp (sub_eq_zero.1 he)
      rw [hqp] at h; exact lt_irrefl _ h
    exact sub_neg.1 (neg_of_preconnected hs hF h0 hw hw' (sub_neg.2 h))
  classical
  unfold rank
  congr 1
  exact Finset.filter_congr fun q hq => ⟨key hw hw' q hq, key hw' hw q hq⟩

/-- Oriented diffeomorphisms preserve the cyclic order of marks. -/
theorem markOrder : MarkOrder := by
  intro T S i j φ hφ hd hm hs w hw w' hw' p hp
  rw [rank_transport hφ hd hm (star_sub hw) hp]
  have : φ p ∈ (↑(S.diagram.marks j) : Set ℂ) := hm ▸ mem_image_of_mem φ hp
  exact rank_indep (hs ▸ mem_image_of_mem φ hw) hw' this

end Order

end CyclicOrder

open Classical in
/-- The `a`-th mark of `∂Dᵢ` (a chosen point `p` with `IsMark T i a p`; `0` if none). -/
def markPt (T : PlanarTangle) (i : Fin (T.diagram.n + 1)) (a : ℕ) : ℂ :=
  if h : ∃ p, T.IsMark i a p then h.choose else 0

section MarkPt

variable {T : PlanarTangle} {i : Fin (T.diagram.n + 1)}

/-- The index of a marked point is its rank from any point of the star. -/
lemma isMark_iff_rank {w : ℂ} (hw : w ∈ T.star i) {a : ℕ} {p : ℂ} :
    T.IsMark i a p ↔ p ∈ T.diagram.marks i ∧ rank T i w p = a := by
  refine ⟨fun h0 => ?_, fun ⟨hp, h⟩ => ⟨hp, w, hw, h⟩⟩
  obtain ⟨hp, w', hw', h'⟩ := isMark_iff.1 h0
  refine ⟨hp, ?_⟩
  rw [← h', markOrder T T i i (Homeomorph.refl ℂ) isOrientedDiffeo_refl (by simp) (by simp)
    (by simp) w' hw' w hw p hp]
  rfl

/-- An index is that of one marked point only. -/
lemma isMark_unique {a : ℕ} {p p' : ℂ} (h : T.IsMark i a p) (h' : T.IsMark i a p') : p = p' := by
  obtain ⟨hp, w, hw, hr⟩ := isMark_iff.1 h
  obtain ⟨hp', hr'⟩ := (isMark_iff_rank hw).1 h'
  exact rank_injOn hw hp hp' (hr.trans hr'.symm)

/-- The chosen marked point of an index has that index. -/
lemma isMark_markPt {a : ℕ} (ha : a < 2 * T.diagram.colour i) : T.IsMark i a (markPt T i a) := by
  have hc : T.diagram.colour i ≠ 0 := by omega
  obtain ⟨w, hw⟩ := star_nonempty hc
  obtain ⟨p, hp, hr⟩ := rank_surj hw ha
  have h : ∃ p, T.IsMark i a p := ⟨p, hp, w, hw, hr⟩
  rw [markPt, dif_pos h]
  exact h.choose_spec

/-- The marked point of an index is the chosen one. -/
lemma markPt_eq {a : ℕ} {p : ℂ} (h : T.IsMark i a p) : markPt T i a = p := by
  have he : ∃ p, T.IsMark i a p := ⟨p, h⟩
  rw [markPt, dif_pos he]
  exact isMark_unique he.choose_spec h

/-- The chosen marked point of an index is a marked point. -/
lemma markPt_mem {a : ℕ} (ha : a < 2 * T.diagram.colour i) :
    markPt T i a ∈ T.diagram.marks i :=
  (isMark_markPt ha).1

/-- Every marked point is the chosen one of some index. -/
lemma exists_markPt {p : ℂ} (hp : p ∈ T.diagram.marks i) :
    ∃ a < 2 * T.diagram.colour i, markPt T i a = p := by
  obtain ⟨w, hw⟩ := star_nonempty (colour_ne_zero_of_mem hp)
  exact ⟨rank T i w p, rank_lt hw hp, markPt_eq ⟨hp, w, hw, rfl⟩⟩

/-- Different indices have different marked points. -/
lemma markPt_injOn {a b : ℕ} (ha : a < 2 * T.diagram.colour i) (hb : b < 2 * T.diagram.colour i)
    (h : markPt T i a = markPt T i b) : a = b := by
  obtain ⟨hp, w, hw, hr⟩ := isMark_iff.1 (isMark_markPt ha)
  obtain ⟨-, hr'⟩ := (isMark_iff_rank hw).1 (isMark_markPt hb)
  rw [← hr, ← hr', h]

/-- Marks are carried to marks of the same index. -/
lemma markPt_transport {S : PlanarTangle} {j : Fin (S.diagram.n + 1)} {φ : ℂ ≃ₜ ℂ}
    (hφ : IsOrientedDiffeo φ) (hd : φ '' T.diagram.disc i = S.diagram.disc j)
    (hm : φ '' ↑(T.diagram.marks i) = ↑(S.diagram.marks j)) (hs : φ '' T.star i = S.star j)
    {a : ℕ} (ha : a < 2 * T.diagram.colour i) : φ (markPt T i a) = markPt S j a := by
  obtain ⟨hp, w, hw, hr⟩ := isMark_iff.1 (isMark_markPt ha)
  have hp' : φ (markPt T i a) ∈ S.diagram.marks j := by
    have : φ (markPt T i a) ∈ φ '' ↑(T.diagram.marks i) := mem_image_of_mem _ hp
    rw [hm] at this; exact this
  have hw' : φ w ∈ S.star j := hs ▸ mem_image_of_mem _ hw
  refine (markPt_eq (isMark_iff.2 ⟨hp', φ w, hw', ?_⟩)).symm
  rw [← markOrder T S i j φ hφ hd hm hs w hw (φ w) hw' _ hp, hr]

end MarkPt

/-- Discs with corresponding marked points have equal colours. -/
lemma colour_eq_of_marks {T S : PlanarTangle} {i : Fin (T.diagram.n + 1)}
    {j : Fin (S.diagram.n + 1)} {φ : ℂ ≃ₜ ℂ}
    (hm : φ '' ↑(T.diagram.marks i) = ↑(S.diagram.marks j)) :
    T.diagram.colour i = S.diagram.colour j := by
  have h1 := T.diagram.card_marks i
  have h2 := S.diagram.card_marks j
  have : (T.diagram.marks i).card = (S.diagram.marks j).card := by
    rw [← Finset.card_image_of_injective _ φ.injective]
    congr 1
    apply Finset.coe_injective
    rw [Finset.coe_image, hm]
  omega

/-- Two curves of a system with a common point are equal. -/
lemma curve_eq_of_mem (C : CurveSystem) {s s' : Fin C.m ⊕ Fin C.l} {z : ℂ}
    (h : z ∈ C.curve s '' Icc 0 1) (h' : z ∈ C.curve s' '' Icc 0 1) : s = s' := by
  by_contra hne
  exact Set.disjoint_left.1 (C.disjoint hne) h h'

/-- The ends of an arc are points of the arc. -/
lemma endpoint_mem_arc (C : CurveSystem) (s : Fin C.m) (b : Bool) :
    C.endpoint (s, b) ∈ C.curve (.inl s) '' Icc 0 1 :=
  ⟨bif b then 1 else 0, by cases b <;> simp, rfl⟩

end PlanarAlgebra.StarTensor
