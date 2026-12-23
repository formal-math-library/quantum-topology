/-
Holomorphic functions of the disk with boundary values on lines.
-/
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Boundary values on lines

The image of a holomorphic function of the unit disk is bounded and open, so that a ray that avoids
the boundary values avoids all values.  Hence a function whose boundary values lie on finitely many
real lines through the origin is constant, and a function with boundary values on finitely many
lines is constant when there is a second one with boundary values on the conjugate lines.

## Main results

* `Published5.add_smul_ne_of_boundary`: the values avoid the ray.
* `Published5.eqOn_zero_of_mem_lines`: lines through the origin; with a zero on the boundary the
  function is zero.
* `Published5.eqOn_const_of_mem_conj_lines`: lines and the conjugate lines.
-/

open Metric Set
open scoped ComplexConjugate

namespace Published5

/-- Finitely many proper real affine subspaces of the plane do not contain an open set. -/
theorem exists_notMem_lines {ι : Type*} [Finite ι] {L : ι → Submodule ℝ ℂ} (hL : ∀ i, L i ≠ ⊤)
    (a : ι → ℂ) {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) : ∃ w ∈ U, ∀ i, w - a i ∉ L i := by
  have h1 : Dense (⋂ i, (Homeomorph.subRight (a i)) ⁻¹' ((L i : Set ℂ))ᶜ) := by
    refine dense_iInter_of_isOpen (fun i => (L i).closed_of_finiteDimensional.isOpen_compl.preimage
      (Homeomorph.subRight (a i)).continuous) fun i => ?_
    refine Dense.preimage ?_ (Homeomorph.subRight (a i)).isOpenMap
    rw [← interior_eq_empty_iff_dense_compl]
    by_contra h
    exact hL i ((L i).eq_top_of_nonempty_interior' (nonempty_iff_ne_empty.2 h))
  obtain ⟨w, hw, hw'⟩ := h1.inter_open_nonempty U hU hne
  exact ⟨w, hw, fun i => mem_iInter.1 hw' i⟩

variable {f : ℂ → ℂ} (hc : ContinuousOn f (closedBall 0 1)) (hd : DifferentiableOn ℂ f (ball 0 1))

include hc hd

/-- A holomorphic function of the disk is constant or open. -/
theorem eqOn_const_or_isOpen_image :
    (∃ c, EqOn f (fun _ => c) (closedBall 0 1)) ∨ IsOpen (f '' ball 0 1) := by
  rcases (hd.analyticOnNhd isOpen_ball).is_constant_or_isOpen
    (convex_ball (0 : ℂ) 1).isPreconnected with ⟨c, hconst⟩ | hopen
  · refine Or.inl ⟨c, ?_⟩
    rw [← closure_ball (0 : ℂ) one_ne_zero] at hc ⊢
    exact EqOn.of_subset_closure (fun z hz => hconst z hz) hc continuousOn_const subset_closure
      subset_rfl
  · exact Or.inr (hopen _ subset_rfl isOpen_ball)

/-- A ray that avoids the boundary values of a holomorphic function of the disk avoids all
values. -/
theorem add_smul_ne_of_boundary {a w : ℂ} (hw : w ≠ 0)
    (hf : ∀ z : ℂ, ‖z‖ = 1 → ∀ t : ℝ, 0 ≤ t → f z ≠ a + t • w) {z : ℂ} (hz : z ∈ closedBall 0 1)
    {t : ℝ} (ht : 0 ≤ t) : f z ≠ a + t • w := by
  rcases eqOn_const_or_isOpen_image hc hd with ⟨c, h⟩ | hU
  · rw [h hz, ← h (mem_closedBall_zero_iff.2 norm_one.le)]
    exact hf 1 norm_one t ht
  intro hzt
  have hK : IsCompact (f '' closedBall 0 1) := (isCompact_closedBall 0 1).image_of_continuousOn hc
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  have hT : IsCompact {t : ℝ | 0 ≤ t ∧ a + t • w ∈ f '' closedBall 0 1} := by
    refine (isCompact_Icc (a := 0) (b := (C + ‖a‖) / ‖w‖)).of_isClosed_subset
      ((isClosed_Ici (a := (0 : ℝ))).inter (hK.isClosed.preimage (by fun_prop))) fun t ht => ?_
    refine ⟨ht.1, (le_div_iff₀ (norm_pos_iff.2 hw)).2 ?_⟩
    have h1 := (norm_sub_le (a + t • w) a).trans (add_le_add_left (hC _ ht.2) _)
    rwa [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at h1
  obtain ⟨s, ⟨hs0, y, hy, hys⟩, hmax⟩ := hT.exists_isGreatest ⟨t, ht, z, hz, hzt⟩
  have hyb : y ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2
    (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hy) fun h => hf y h s hs0 hys)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 ((hU.preimage
    (by fun_prop : Continuous fun s : ℝ => a + s • w)).mem_nhds ⟨y, hyb, hys⟩)
  have h1 : a + (s + ε / 2) • w ∈ f '' ball 0 1 := hsub (by
    rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith)
  have := hmax ⟨by linarith, image_mono ball_subset_closedBall h1⟩
  linarith

/-- A holomorphic function of the disk with boundary values on finitely many lines through the
origin and a zero on the boundary is zero. -/
theorem eqOn_zero_of_mem_lines {ι : Type*} [Finite ι] {L : ι → Submodule ℝ ℂ}
    (hL : ∀ i, L i ≠ ⊤) (hf : ∀ z : ℂ, ‖z‖ = 1 → ∃ i, f z ∈ L i) {z₀ : ℂ} (h0 : ‖z₀‖ = 1)
    (hz : f z₀ = 0) : EqOn f (fun _ => 0) (closedBall 0 1) := by
  rcases eqOn_const_or_isOpen_image hc hd with ⟨c, h⟩ | hU
  · exact fun z hz' => (h hz').trans ((h (mem_closedBall_zero_iff.2 h0.le)).symm.trans hz)
  · exfalso
    obtain ⟨_, ⟨z, hzb, rfl⟩, hw⟩ := exists_notMem_lines hL 0 hU
      ⟨f 0, 0, mem_ball_self one_pos, rfl⟩
    simp only [Pi.zero_apply, sub_zero] at hw
    obtain ⟨i₀, -⟩ := hf z₀ h0
    refine add_smul_ne_of_boundary hc hd (a := f z) (w := f z)
      (fun h => hw i₀ (h ▸ (L i₀).zero_mem)) (fun y hy t ht h => ?_) (ball_subset_closedBall hzb)
      le_rfl (by simp)
    obtain ⟨i, hi⟩ := hf y hy
    rw [h, show f z + t • f z = (1 + t) • f z by rw [add_smul, one_smul]] at hi
    exact hw i (((L i).smul_mem_iff (by positivity)).1 hi)

/-- Let two holomorphic functions of the disk have, at each point of the boundary, their values on
one of finitely many lines and on the conjugate line.  Then the first one is constant: about a
point off the lines the boundary values would wind in opposite directions. -/
theorem eqOn_const_of_mem_conj_lines {g : ℂ → ℂ} (hgc : ContinuousOn g (closedBall 0 1))
    (hgd : DifferentiableOn ℂ g (ball 0 1)) {ι : Type*} [Finite ι] {b a : ι → ℂ}
    (hb : ∀ i, b i ≠ 0) (h : ∀ z : ℂ, ‖z‖ = 1 → ∃ i, (conj (b i) * (f z - a i)).im = 0 ∧
      (b i * (g z - conj (a i))).im = 0) : ∃ c, EqOn f (fun _ => c) (closedBall 0 1) := by
  refine (eqOn_const_or_isOpen_image hc hd).resolve_right fun hU => ?_
  obtain ⟨_, ⟨z, hz, rfl⟩, hp⟩ := exists_notMem_lines
    (L := fun i => (Complex.imLm ∘ₗ LinearMap.mulLeft ℝ (conj (b i))).ker) (fun i hi => by
      have h1 := LinearMap.mem_ker.1 (hi ▸ Submodule.mem_top : Complex.I * b i ∈ _)
      refine hb i (Complex.normSq_eq_zero.1 ?_)
      simpa [Complex.normSq_apply] using h1) a hU ⟨f 0, 0, mem_ball_self one_pos, rfl⟩
  refine add_smul_ne_of_boundary (f := fun y => (f y - f z) * (g y - conj (f z))) (a := 0) (w := -1)
    ((hc.sub continuousOn_const).mul (hgc.sub continuousOn_const))
    ((hd.sub_const _).mul (hgd.sub_const _)) (by simp) (fun y hy t ht e => ?_)
    (ball_subset_closedBall hz) le_rfl (by simp)
  obtain ⟨i, h1, h2⟩ := h y hy
  have h3 : (conj (b i) * (f z - a i)).im ≠ 0 := hp i
  set A := conj (b i) * (f y - a i)
  set B := b i * (g y - conj (a i))
  set c := conj (b i) * (f z - a i) with hc'
  have key : (A - c) * (B - conj c) = -(t * Complex.normSq (b i) : ℝ) := by
    have e' : (f y - f z) * (g y - conj (f z)) = -t := by simpa using e
    rw [Complex.ofReal_mul, ← Complex.mul_conj, hc', map_mul, Complex.conj_conj, map_sub]
    linear_combination (b i * conj (b i)) * e'
  have k1 := congrArg Complex.re key
  have k2 := congrArg Complex.im key
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im, h1, h2, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im] at k1 k2
  have k3 : A.re = B.re := by
    have : c.im * (A.re - B.re) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left h3]
  have k4 : 0 ≤ t * Complex.normSq (b i) := mul_nonneg ht (Complex.normSq_nonneg _)
  have k5 : 0 < c.im ^ 2 := by positivity
  rw [k3] at k1
  nlinarith [sq_nonneg (B.re - c.re)]

end Published5
