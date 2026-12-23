/-
Tests for open books, their isotopy and their positive stabilisation.
-/
import Canon.Manifold3.OpenBook
import Canon.Lemmas.Manifold3.HopfBandLinking
import Canon.Lemmas.Manifold3.HopfPlumbing
import Canon.Lemmas.Manifold3.SolidTorusOpenBook
import Canon.Lemmas.Manifold3.SphericalPages
import Canon.Lemmas.Topology.BandCover
import Canon.Models.EulerCharUnion
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic

/-!
# Tests for open books and positive stabilisation

* The great circle with disc pages and the positive Hopf link with annular pages are open books of
  the three-sphere; every supporting open book of a contact structure is one.  Next to the binding
  the angle takes every value.
* Isotopy is an equivalence relation; a rotation carries a disc book to the disc book of the
  linked great circle, and the disc book is not isotopic to the Hopf book.
* On the open solid torus two open books with the same binding need not be isotopic.
* The Hopf book is a positive stabilisation of the disc book.  The standard band lies on the
  positive Hopf annulus.  The page of a positive stabilisation is never simply connected, so no
  book with disc pages is one.  The book of the negative Hopf link is none either.
* A positive stabilisation lowers the Euler characteristic of the page by one; that of the Hopf
  book is zero.
-/

namespace Manifold3.OpenBookSanity

open scoped Manifold ContDiff Topology unitInterval
open Set Metric SphereBook HopfPlumbing AlgebraicTopology
open OpenBook.IsPositiveStabilisation (hopfBand coreDisc)

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The disc book, moved by an isometry. -/
noncomputable def disc (g : E4 ≃ₗᵢ[ℝ] E4)
    (hg : 0 < LinearMap.det (g.toLinearEquiv : E4 →ₗ[ℝ] E4)) :
    OpenBook (Manifold.sphereOrientation 3) :=
  ⟨1, one_pos, Knot.SphereTube.greatCircle.mapDiffeo (move g), direction (discFun g),
    isOpenBook_disc g hg⟩

/-- The Hopf book. -/
noncomputable def hopf : OpenBook (Manifold.sphereOrientation 3) :=
  ⟨2, two_pos, Knot.HopfBook.link 1, direction hopfFun, isOpenBook_hopf⟩

/-- The disc book whose page of angle zero is the hemisphere. -/
noncomputable def baseBook : OpenBook (Manifold.sphereOrientation 3) :=
  disc (tilt 1 (one_pow 2)) (det_tilt_pos _)

/-- The band in the coordinates `a` and `b`. -/
theorem coords_chart_hopfBand {φ τ : ℝ} (h : 1 + Real.sin τ * Real.cos φ ≠ 0) :
    cA (chart (hopfBand (φ, τ))) = Complex.I * (Real.cos τ : ℂ) * Complex.exp (φ * Complex.I) ∧
      cB (chart (hopfBand (φ, τ))) =
        Complex.I * (Real.sin τ : ℂ) * Complex.exp (φ * Complex.I) := by
  have hφ := Real.sin_sq_add_cos_sq φ
  have hτ := Real.sin_sq_add_cos_sq τ
  set k := Real.sin τ * Real.cos φ with hk
  have hn : ‖hopfBand (φ, τ)‖ ^ 2 = (1 - k) / (1 + k) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [hopfBand, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    simp [← hk]
    field_simp
    rw [hk]
    linear_combination (Real.cos τ ^ 2 + Real.sin τ ^ 2) * hφ + hτ
  have hd : ‖hopfBand (φ, τ)‖ ^ 2 + 1 = 2 / (1 + k) := by
    rw [hn]; field_simp; ring
  show cA (tilt _ _ (Knot.stereoInv (hopfBand (φ, τ)) : E4)) = _ ∧
    cB (tilt _ _ (Knot.stereoInv (hopfBand (φ, τ)) : E4)) = _
  rw [tilt_apply, cA_fromAB, cB_fromAB, Knot.stereoInv_apply]
  simp only [hd]
  constructor <;> apply Complex.ext <;>
    simp only [hn] <;>
    simp [hopfBand, ← hk, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im] <;>
    field_simp <;> ring

/-- A point of the band lies on the annulus and has `a` a positive multiple of `i exp (iφ)`. -/
theorem chart_hopfBand_spec {φ τ : ℝ} (h : τ ∈ width) :
    (cB (chart (hopfBand (φ, τ))) * starRingEnd ℂ (cA (chart (hopfBand (φ, τ))))).im = 0 ∧
      Complex.normSq (cB (chart (hopfBand (φ, τ)))) ≤
        Complex.normSq (cA (chart (hopfBand (φ, τ)))) ∧
      (cA (chart (hopfBand (φ, τ)))).re = -(Real.cos τ * Real.sin φ) ∧
      (cA (chart (hopfBand (φ, τ)))).im = Real.cos τ * Real.cos φ := by
  obtain ⟨h1, h2⟩ := width_facts h
  obtain ⟨ha, hb⟩ := coords_chart_hopfBand (φ := φ) (den_ne_zero h)
  rw [ha, hb]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  · simp only [Complex.normSq_mul, Complex.normSq_I, one_mul, Complex.normSq_ofReal]
    refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
    nlinarith [sq_abs (Real.sin τ), abs_nonneg (Real.sin τ)]
  · simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.cos_ofReal_re]
  · simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.cos_ofReal_re]

/-- A point of the annulus with `a` a positive multiple of `i exp (iφ)` is that point of the
band. -/
theorem exists_tau {x : S3} (hi : (cB x * starRingEnd ℂ (cA x)).im = 0)
    (hn : Complex.normSq (cB x) ≤ Complex.normSq (cA x)) {φ : ℝ}
    (hφ : cA x = Complex.I * (‖cA x‖ : ℂ) * Complex.exp (φ * Complex.I)) :
    ∃ τ ∈ width, chart (hopfBand (φ, τ)) = x := by
  have hsum := norm_sq_coords (x : E4)
  rw [mem_sphere_zero_iff_norm.1 x.2, one_pow] at hsum
  set a := cA (x : E4)
  set b := cB (x : E4)
  have hane : a ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hn hsum
    linarith [Complex.normSq_nonneg b]
  have hpos : 0 < ‖a‖ := norm_pos_iff.2 hane
  let u : ℂ := Complex.I * Complex.exp (φ * Complex.I)
  have hu : Complex.normSq u = 1 := by
    simp [u, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
  have hau : a = (‖a‖ : ℂ) * u := hφ.trans (by simp only [u]; ring)
  set β := (b * starRingEnd ℂ u).re
  have hbu : b = (β : ℂ) * u := by
    have him : (b * starRingEnd ℂ u).im = 0 := by
      have : (b * starRingEnd ℂ a).im = ‖a‖ * (b * starRingEnd ℂ u).im := by
        conv_lhs => rw [hau]
        simp
        ring
      rw [hi] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hpos.ne'
    have hb' : (β : ℂ) = b * starRingEnd ℂ u := Complex.ext (by simp [β]) (by simp [him])
    rw [hb', mul_assoc, mul_comm _ u, Complex.mul_conj, hu]
    simp
  have hβ : Complex.normSq b = β ^ 2 := by
    rw [hbu, Complex.normSq_mul, hu, Complex.normSq_ofReal]; ring
  rw [hβ, ← Complex.sq_norm] at hn
  rw [hβ, ← Complex.sq_norm] at hsum
  have hb1 : β ≤ 1 ∧ -1 ≤ β := ⟨by nlinarith, by nlinarith⟩
  have hmem : Real.arcsin β ∈ width := by
    have hpi := Real.pi_pos
    have hbd : β ≤ Real.sin (Real.pi / 4) ∧ -Real.sin (Real.pi / 4) ≤ β := by
      rw [Real.sin_pi_div_four]
      have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      constructor <;> nlinarith [Real.sqrt_nonneg 2]
    constructor
    · rw [Real.le_arcsin_iff_sin_le' ⟨by linarith, by linarith⟩, Real.sin_neg]
      exact hbd.2
    · rw [Real.arcsin_le_iff_le_sin' ⟨by linarith, by linarith⟩]
      exact hbd.1
  refine ⟨_, hmem, ?_⟩
  obtain ⟨ha', hb'⟩ := coords_chart_hopfBand (φ := φ) (den_ne_zero hmem)
  have hcos : Real.cos (Real.arcsin β) = ‖a‖ := by
    rw [Real.cos_arcsin, ← Real.sqrt_sq hpos.le]
    congr 1
    linarith
  apply Subtype.ext
  apply ext_coords
  · rw [ha', hcos]; exact hφ.symm
  · rw [hb', Real.sin_arcsin hb1.2 hb1.1]
    show _ = b
    rw [hbu]; simp only [u]; ring

/-- The image of the band. -/
theorem chart_image_band :
    chart '' (hopfBand '' (Icc (-(Real.pi / 4)) (5 * Real.pi / 4) ×ˢ width)) = bandSet := by
  ext x
  constructor
  · rintro ⟨-, ⟨⟨φ, τ⟩, ⟨hφ, hτ⟩, rfl⟩, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := chart_hopfBand_spec (φ := φ) hτ
    refine ⟨h1, h2, ?_⟩
    obtain ⟨-, hc⟩ := width_facts hτ
    rw [h3, h4, abs_mul, abs_of_pos hc, ← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    by_contra hlt
    rw [not_le] at hlt
    have hsin : Real.sin φ < 0 := by linarith [abs_nonneg (Real.cos φ)]
    have hpi := Real.pi_pos
    rcases lt_or_ge φ 0 with h0 | h0
    · have : -Real.sin φ ≤ Real.sin (Real.pi / 4) := by
        rw [← Real.sin_neg]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith)
          (by linarith [hφ.1])
      have hcos : Real.cos (Real.pi / 4) ≤ Real.cos φ := by
        rw [← Real.cos_neg φ]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith [hφ.1])
      rw [Real.sin_pi_div_four] at this
      rw [Real.cos_pi_div_four] at hcos
      linarith [le_abs_self (Real.cos φ)]
    · have hφpi : Real.pi < φ := by
        by_contra hle
        linarith [Real.sin_nonneg_of_nonneg_of_le_pi h0 (not_lt.1 hle)]
      have : -Real.sin φ ≤ Real.sin (Real.pi / 4) := by
        rw [show -Real.sin φ = Real.sin (φ - Real.pi) by rw [Real.sin_sub_pi]]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith)
          (by linarith [hφ.2])
      have hcos : Real.cos (Real.pi / 4) ≤ -Real.cos φ := by
        rw [← Real.cos_sub_pi]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith [hφ.2])
      rw [Real.sin_pi_div_four] at this
      rw [Real.cos_pi_div_four] at hcos
      linarith [neg_le_abs (Real.cos φ)]
  · rintro ⟨hi, hn, ha⟩
    obtain ⟨θ, hθ, hθdef⟩ := exists_angle (cA (x : E4)) (Real.pi / 2)
    obtain ⟨τ, hτ, hx⟩ := exists_tau hi hn hθ
    refine ⟨_, ⟨(θ + Real.pi / 2, τ), ⟨?_, hτ⟩, rfl⟩, hx⟩
    have hb : θ ≤ Real.pi ∧ -Real.pi < θ := hθdef ▸ ⟨Complex.arg_le_pi _, Complex.neg_pi_lt_arg _⟩
    obtain ⟨-, -, h3, h4⟩ := chart_hopfBand_spec (φ := θ + Real.pi / 2) hτ
    rw [hx, Real.sin_add_pi_div_two] at h3
    rw [hx, Real.cos_add_pi_div_two] at h4
    obtain ⟨-, hc⟩ := width_facts hτ
    have hcos : -(Real.sqrt 2 / 2) ≤ Real.cos θ := by
      by_contra hlt
      rw [not_le] at hlt
      have : -Real.cos θ ≤ |Real.sin θ| := by
        refine le_of_mul_le_mul_left ?_ hc
        rw [mul_neg, ← h3, ← abs_of_pos hc, ← abs_mul]
        simpa [h4] using ha
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_abs (Real.sin θ),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have habs : |θ| ≤ 3 * Real.pi / 4 := by
      by_contra hlt
      rw [not_le] at hlt
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
        (abs_le.2 ⟨hb.2.le, hb.1⟩) hlt
      rw [Real.cos_abs, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_four] at this
      linarith
    constructor <;> linarith [(abs_le.1 habs).1, (abs_le.1 habs).2]

/-- The image of the rest of the band is the sector. -/
theorem chart_image_rest :
    chart '' (hopfBand '' (Icc (5 * Real.pi / 4) (7 * Real.pi / 4) ×ˢ width)) = sector := by
  ext x
  constructor
  · rintro ⟨-, ⟨⟨φ, τ⟩, ⟨hφ, hτ⟩, rfl⟩, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := chart_hopfBand_spec (φ := φ) hτ
    refine ⟨h1, h2, ?_⟩
    obtain ⟨-, hc⟩ := width_facts hτ
    rw [h3, h4, abs_mul, abs_of_pos hc, ← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    obtain ⟨s, rfl⟩ : ∃ s, φ = s + 3 * Real.pi / 2 := ⟨φ - 3 * Real.pi / 2, by ring⟩
    have hs : |s| ≤ Real.pi / 4 := abs_le.2 ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
    rw [show s + 3 * Real.pi / 2 = (s - Real.pi / 2) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_sub_pi_div_two,
      Real.sin_sub_pi_div_two, neg_neg]
    exact (width_facts (abs_le.1 hs)).1
  · rintro ⟨hi, hn, ha⟩
    obtain ⟨θ, hθ, hθdef⟩ := exists_angle (cA (x : E4)) (3 * Real.pi / 2)
    obtain ⟨τ, hτ, hx⟩ := exists_tau hi hn hθ
    refine ⟨_, ⟨(θ + 3 * Real.pi / 2, τ), ⟨?_, hτ⟩, rfl⟩, hx⟩
    have hb : θ ≤ Real.pi ∧ -Real.pi < θ := hθdef ▸ ⟨Complex.arg_le_pi _, Complex.neg_pi_lt_arg _⟩
    obtain ⟨-, -, h3, h4⟩ := chart_hopfBand_spec (φ := θ + 3 * Real.pi / 2) hτ
    obtain ⟨-, hc⟩ := width_facts hτ
    rw [show θ + 3 * Real.pi / 2 = (θ - Real.pi / 2) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_sub_pi_div_two] at h4
    rw [show θ + 3 * Real.pi / 2 = (θ - Real.pi / 2) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_sub_pi_div_two, mul_neg, neg_neg] at h3
    rw [show θ + 3 * Real.pi / 2 = (θ - Real.pi / 2) + 2 * Real.pi by ring] at hx
    have hsc : |Real.sin θ| ≤ Real.cos θ := by
      refine le_of_mul_le_mul_left ?_ hc
      rw [← abs_of_pos hc, ← abs_mul, abs_of_pos hc, ← h3, ← h4]
      rw [hx]
      exact ha
    have habs : |θ| ≤ Real.pi / 4 := by
      by_contra hlt
      rw [not_le] at hlt
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
        (abs_le.2 ⟨hb.2.le, hb.1⟩) hlt
      rw [Real.cos_abs, Real.cos_pi_div_four] at this
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_abs (Real.sin θ), abs_nonneg (Real.sin θ),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    constructor <;> linarith [(abs_le.1 habs).1, (abs_le.1 habs).2]

/-- Law: the identity keeps the sides of the pages of every book. -/
theorem keepsSides_id (B : OpenBook (Manifold.sphereOrientation 3)) :
    OpenBook.IsPositiveStabilisation.KeepsSides B B id :=
  fun _ _ _ => Filter.Eventually.of_forall fun _ => Iff.rfl

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- An open book has a binding. -/
theorem carrier_nonempty (B : OpenBook o) : B.binding.carrier.Nonempty :=
  ⟨B.binding ⟨0, B.numBinding_pos⟩ 0, mem_iUnion.2 ⟨_, mem_range_self 0⟩⟩

/-- A supporting open book of a contact structure is an open book with the same data. -/
theorem exists_openBook_of_supporting {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} (h : IsSupportingOpenBook o α L π) :
    ∃ B : OpenBook o, B.binding.carrier = L.carrier ∧ B.proj = π :=
  ⟨⟨n, h.1, L, π, h.2.1⟩, rfl, rfl⟩

/-- Isotopy is reflexive. -/
theorem isIsotopic_refl (B : OpenBook o) : B.IsIsotopic B :=
  ⟨fun _ => Diffeomorph.refl (𝓡 3) M ∞,
    ⟨contMDiff_snd, rfl, ∅, isCompact_empty, fun _ _ _ => rfl⟩, by simp, fun _ _ => rfl⟩

/-- Isotopy is symmetric. -/
theorem isIsotopic_symm {B B' : OpenBook o} (h : B.IsIsotopic B') : B'.IsIsotopic B := by
  obtain ⟨ψ, ⟨hs, h0, K, hK, hfix⟩, hc, hp⟩ := h
  refine ⟨fun t => (ψ 1).symm.trans (ψ (1 - t)), ⟨?_, ?_, K, hK, fun t x hx => ?_⟩, ?_, ?_⟩
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        fun p : ℝ × M => ((1 : ℝ) - p.1, (ψ 1).symm p.2) :=
      ((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk
        ((ψ 1).symm.contMDiff.comp contMDiff_snd)
    exact hs.comp h1
  · ext x
    simp
  · show ψ (1 - t) ((ψ 1).symm x) = x
    have h1 : (ψ 1).symm x = x := by
      conv_lhs => rw [← hfix 1 x hx]
      exact Diffeomorph.symm_apply_apply _ _
    rw [h1, hfix _ x hx]
  · show (fun x => ψ (1 - 1) ((ψ 1).symm x)) '' B'.binding.carrier = _
    rw [← hc, image_image]
    simp [h0]
  · intro x hx
    show B.proj (ψ (1 - 1) ((ψ 1).symm x)) = B'.proj x
    have hx' : (ψ 1).symm x ∉ B.binding.carrier := fun hm =>
      hx (hc ▸ ⟨_, hm, Diffeomorph.apply_symm_apply _ _⟩)
    simp [h0, ← hp _ hx']

/-- Isotopy is transitive. -/
theorem isIsotopic_trans {B B' B'' : OpenBook o} (h : B.IsIsotopic B') (h' : B'.IsIsotopic B'') :
    B.IsIsotopic B'' := by
  obtain ⟨ψ, ⟨hs, h0, K, hK, hfix⟩, hc, hp⟩ := h
  obtain ⟨χ, ⟨hs', h0', K', hK', hfix'⟩, hc', hp'⟩ := h'
  refine ⟨fun t => (ψ t).trans (χ t), ⟨?_, ?_, K ∪ K', hK.union hK', fun t x hx => ?_⟩, ?_, ?_⟩
  · exact hs'.comp (contMDiff_fst.prodMk hs)
  · ext x
    simp [h0, h0']
  · show χ t (ψ t x) = x
    rw [hfix t x fun hm => hx (Or.inl hm), hfix' t x fun hm => hx (Or.inr hm)]
  · show (fun x => χ 1 (ψ 1 x)) '' B.binding.carrier = _
    rw [← hc', ← hc, image_image]
  · intro x hx
    have hx' : ψ 1 x ∉ B'.binding.carrier := fun hm => by
      rw [← hc] at hm
      obtain ⟨y, hy, hyx⟩ := hm
      exact hx ((ψ 1).injective hyx ▸ hy)
    exact (hp' _ hx').trans (hp x hx)

/-- Law: all pages come together at the binding: next to each of its points the angle takes every
value. -/
theorem frequently_proj_eq (B : OpenBook o) {x : M} (hx : x ∈ B.binding.carrier) (z : Circle) :
    ∃ᶠ y in 𝓝 x, y ∉ B.binding.carrier ∧ B.proj y = z := by
  obtain ⟨-, -, T, -, hT⟩ := B.isOpenBook
  obtain ⟨i, t, rfl⟩ : ∃ i t, B.binding i t = x := by simpa [Knot.Link.carrier] using hx
  have hc : Continuous fun s : ℝ => T i (t, (s : ℂ) * z) :=
    (T.contMDiff i).continuous.comp (by fun_prop)
  have h0 : Filter.Tendsto (fun s : ℝ => T i (t, (s : ℂ) * z)) (𝓝[>] 0) (𝓝 (B.binding i t)) := by
    have := hc.tendsto 0
    simp only [Complex.ofReal_zero, zero_mul, T.core] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine h0.frequently (Filter.Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have hne : (s : ℂ) * z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hs.ne') (Circle.coe_ne_zero z)
  refine ⟨fun hm => ?_, ?_⟩
  · obtain ⟨j, r, hr⟩ : ∃ j r, B.binding j r = T i (t, (s : ℂ) * z) := by
      simpa [Knot.Link.carrier] using hm
    rw [← T.core] at hr
    exact hne (T.injective hr).2.1.symm
  · rw [hT i t _ hne, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hs.le, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hs.ne')]

/-- The binding is closed. -/
theorem isClosed_carrier (B : OpenBook o) : IsClosed B.binding.carrier := by
  have : T2Space M := B.binding.t2Space
  refine isClosed_iUnion_of_finite fun i => IsCompact.isClosed ?_
  rw [← (B.binding.periodic i).image_Icc Real.two_pi_pos 0]
  exact isCompact_Icc.image (B.binding.contMDiff i).continuous

/-- A page is closed. -/
theorem isClosed_page (B : OpenBook o) : IsClosed B.page := by
  refine closure_subset_iff_isClosed.1 fun x hx => or_iff_not_imp_left.2 fun hc => ?_
  by_contra hne
  have hev : ∀ᶠ y in 𝓝 x, y ∉ B.page := by
    filter_upwards [(isClosed_carrier B).isOpen_compl.mem_nhds hc,
      (B.isOpenBook.1 x hc).1.continuousAt.preimage_mem_nhds
        (isOpen_compl_singleton.mem_nhds hne)] with y hy hy'
    rintro (hm | hm)
    exacts [hy hm, hy' hm]
  obtain ⟨y, hy, hy'⟩ := (mem_closure_iff_frequently.1 hx).and_eventually hev |>.exists
  exact hy' hy

/-- The angle on the band in the plane of the core, from `-3π/4` to `3π/4`. -/
noncomputable def bandAngle (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Complex.arg ⟨q 2, -q 0⟩

/-- The angle on the band is the first parameter, measured from the top. -/
theorem bandAngle_hopfBand {φ τ : ℝ}
    (hφ : φ ∈ Icc (-(Real.pi / 4)) (5 * Real.pi / 4)) (hτ : τ ∈ width) :
    bandAngle (hopfBand (φ, τ)) = φ - Real.pi / 2 ∧
      (⟨hopfBand (φ, τ) 2, -hopfBand (φ, τ) 0⟩ : ℂ) ∈ Complex.slitPlane := by
  have hpi := Real.pi_pos
  obtain ⟨h1, h2⟩ := width_facts hτ
  have hd : 0 < 1 + Real.sin τ * Real.cos φ := by
    have := Real.sin_sq_add_cos_sq τ
    have : |Real.sin τ * Real.cos φ| < 1 := by
      rw [abs_mul]
      refine lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one φ)) ?_
      nlinarith [sq_abs (Real.sin τ), abs_nonneg (Real.sin τ)]
    linarith [neg_lt_of_abs_lt this]
  set c := (1 + Real.sin τ * Real.cos φ)⁻¹ * Real.cos τ
  have hc : 0 < c := mul_pos (inv_pos.2 hd) h2
  have hz : (⟨hopfBand (φ, τ) 2, -hopfBand (φ, τ) 0⟩ : ℂ) =
      (c : ℂ) * Complex.exp ((φ - Real.pi / 2 : ℝ) * Complex.I) := by
    apply Complex.ext <;>
      simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two] <;>
      simp [OpenBook.IsPositiveStabilisation.hopfBand, c] <;> ring
  have harg : bandAngle (hopfBand (φ, τ)) = φ - Real.pi / 2 := by
    rw [bandAngle, hz, Complex.arg_real_mul _ hc, Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I]
    constructor <;> linarith [hφ.1, hφ.2]
  refine ⟨harg, Complex.mem_slitPlane_iff_arg.2 ⟨?_, ?_⟩⟩
  · change bandAngle _ ≠ _
    rw [harg]
    linarith [hφ.2]
  · rw [hz]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') (Complex.exp_ne_zero _)

/-- Law: the page of a positive stabilisation carries a map to the circle without a logarithm,
so it is not simply connected. -/
theorem exists_map_without_lift {B B' : OpenBook o} (h : B.IsPositiveStabilisation B') :
    ∃ f : C(↥B'.page, Circle), ¬ ∃ l : C(↥B'.page, ℝ), ∀ x, Circle.exp (l x) = f x := by
  classical
  obtain ⟨ψ, Φ, -, -, hΦ, hΦs, -, -, hpage, hinter, hrest, -⟩ := h
  have : T2Space M := B.binding.t2Space
  have hpi := Real.pi_pos
  set R := ψ 1 '' B.page
  set P := Icc (-(Real.pi / 4)) (5 * Real.pi / 4) ×ˢ width
  set S := Φ '' (hopfBand '' P)
  have hcont : ContinuousOn hopfBand P := by
    have hD : ∀ p ∈ P, 1 + Real.sin p.2 * Real.cos p.1 ≠ 0 := fun p hp => den_ne_zero hp.2
    exact ((by fun_prop : Continuous fun p : ℝ × ℝ =>
        1 + Real.sin p.2 * Real.cos p.1).continuousOn.inv₀ hD).smul
      (by fun_prop : Continuous fun p : ℝ × ℝ => (!₂[Real.cos p.2 * Real.cos p.1,
        Real.sin p.2 * Real.sin p.1, Real.cos p.2 * Real.sin p.1] :
          EuclideanSpace ℝ (Fin 3))).continuousOn
  have hS : IsClosed S :=
    (((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hcont).image
      hΦs.continuous).isClosed
  have hR : IsClosed R := (ψ 1).isClosedMap _ (isClosed_page B)
  let e := hΦ.toOpenPartialHomeomorph Φ
  let g : M → Circle := fun x => Circle.exp (4 / 3 * (bandAngle (e.symm x) + 3 * Real.pi / 4))
  have heΦ : ∀ q, e.symm (Φ q) = q := fun q => e.left_inv (mem_univ q)
  let F : M → Circle := fun x => if x ∈ S then g x else 1
  have hgS : ContinuousOn g S := by
    rintro x ⟨-, ⟨⟨φ, τ⟩, ⟨hφ, hτ⟩, rfl⟩, rfl⟩
    have h1 : ContinuousAt e.symm (Φ (hopfBand (φ, τ))) :=
      e.continuousAt_symm (by simp [e])
    have h2 : ContinuousAt bandAngle (e.symm (Φ (hopfBand (φ, τ)))) := by
      rw [heΦ]
      have hm : Continuous fun q : EuclideanSpace ℝ (Fin 3) =>
          ((q 2 : ℝ) : ℂ) + ((-q 0 : ℝ) : ℂ) * Complex.I := by fun_prop
      have he : bandAngle = Complex.arg ∘ fun q : EuclideanSpace ℝ (Fin 3) =>
          ((q 2 : ℝ) : ℂ) + ((-q 0 : ℝ) : ℂ) * Complex.I := by
        funext q
        simp only [bandAngle, Function.comp_apply]
        congr 1
        apply Complex.ext <;> simp
      rw [he]
      refine ContinuousAt.comp ?_ hm.continuousAt
      refine Complex.continuousAt_arg ?_
      convert (bandAngle_hopfBand hφ hτ).2 using 1
      apply Complex.ext <;> simp
    exact (Circle.exp.continuous.continuousAt.comp
      (((h2.comp h1).add continuousAt_const).const_mul (4 / 3))).continuousWithinAt
  have hgR : ∀ x ∈ R, x ∈ S → g x = 1 := by
    intro x hxR hxS
    obtain ⟨-, ⟨⟨φ, τ⟩, ⟨hφ, hτ⟩, rfl⟩, rfl⟩ : x ∈ Φ '' (hopfBand ''
        ({-(Real.pi / 4), 5 * Real.pi / 4} ×ˢ width)) := hinter ▸ ⟨hxR, hxS⟩
    simp only [g, heΦ]
    rcases hφ with hφ' | hφ' <;> subst hφ'
    · rw [(bandAngle_hopfBand ⟨le_rfl, by linarith⟩ hτ).1]
      rw [show (4 : ℝ) / 3 * (-(Real.pi / 4) - Real.pi / 2 + 3 * Real.pi / 4) = 0 by ring,
        Circle.exp_zero]
    · rw [(bandAngle_hopfBand ⟨by linarith, le_rfl⟩ hτ).1]
      rw [show (4 : ℝ) / 3 * (5 * Real.pi / 4 - Real.pi / 2 + 3 * Real.pi / 4) = 2 * Real.pi by
        ring, Circle.exp_two_pi]
  have hFR : ∀ x ∈ R, F x = 1 := fun x hx => by
    by_cases hxS : x ∈ S
    · simp only [F, if_pos hxS, hgR x hx hxS]
    · simp only [F, if_neg hxS]
  have hF : ContinuousOn F B'.page := by
    rw [hpage]
    exact (continuousOn_const.congr fun x hx => hFR x hx).union_of_isClosed
      (hgS.congr fun x hx => if_pos hx) hR hS
  refine ⟨⟨fun x => F x, hF.domRestrict⟩, ?_⟩
  rintro ⟨l, hl⟩
  have hloop : ∀ φ ∈ Icc (-(Real.pi / 4)) (7 * Real.pi / 4), Φ (hopfBand (φ, 0)) ∈ B'.page := by
    intro φ hφ
    rw [hpage]
    by_cases h' : φ ≤ 5 * Real.pi / 4
    · exact Or.inr ⟨_, ⟨(φ, 0), ⟨⟨hφ.1, h'⟩, by constructor <;> linarith⟩, rfl⟩, rfl⟩
    · exact Or.inl (hrest ⟨_, ⟨(φ, 0), ⟨⟨by linarith, hφ.2⟩, by constructor <;> linarith⟩,
        rfl⟩, rfl⟩)
  let J := Icc (-(Real.pi / 4)) (7 * Real.pi / 4)
  have : PreconnectedSpace J := Subtype.preconnectedSpace isPreconnected_Icc
  let c : C(J, ↥B'.page) := ⟨fun φ => ⟨Φ (hopfBand (φ, 0)), hloop φ φ.2⟩, by
    refine Continuous.subtype_mk (hΦs.continuous.comp ?_) _
    have : Continuous fun φ : ℝ => hopfBand (φ, 0) := by
      unfold OpenBook.IsPositiveStabilisation.hopfBand
      simp only [Real.sin_zero, zero_mul, add_zero, inv_one, one_smul]
      fun_prop
    exact this.comp continuous_subtype_val⟩
  let u : J → ℝ := fun φ => min (4 / 3 * ((φ : ℝ) + Real.pi / 4)) (2 * Real.pi)
  have hu : ∀ φ : J, Circle.exp (u φ) = F (Φ (hopfBand ((φ : ℝ), 0))) := by
    intro φ
    by_cases h' : (φ : ℝ) ≤ 5 * Real.pi / 4
    · have hm : ((φ : ℝ), (0 : ℝ)) ∈ P := ⟨⟨φ.2.1, h'⟩, by constructor <;> linarith⟩
      simp only [F, if_pos (show Φ (hopfBand ((φ : ℝ), 0)) ∈ S from ⟨_, ⟨_, hm, rfl⟩, rfl⟩),
        g, heΦ, (bandAngle_hopfBand hm.1 hm.2).1, u]
      rw [min_eq_left (by linarith)]
      ring_nf
    · rw [hFR _ (hrest ⟨_, ⟨((φ : ℝ), 0), ⟨⟨by linarith, φ.2.2⟩,
        by constructor <;> linarith⟩, rfl⟩, rfl⟩)]
      simp only [u, min_eq_right (show 2 * Real.pi ≤ 4 / 3 * ((φ : ℝ) + Real.pi / 4) by linarith),
        Circle.exp_two_pi]
  let φ₀ : J := ⟨-(Real.pi / 4), by constructor <;> linarith⟩
  let φ₁ : J := ⟨7 * Real.pi / 4, by constructor <;> linarith⟩
  have hdiff : Circle.exp (l (c φ₀) - u φ₀) = 1 := by
    rw [Circle.exp_sub, hl, hu]
    exact div_eq_one.2 rfl
  have hlift := Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun φ => l (c φ))
    (g₂ := fun φ => u φ + (l (c φ₀) - u φ₀)) (l.continuous.comp c.continuous)
    (((continuous_const.mul (continuous_subtype_val.add continuous_const)).min
      continuous_const).add continuous_const)
    (funext fun φ => by
      simp only [Function.comp_apply, Circle.exp_add, hdiff, mul_one, hl, hu]
      rfl) φ₀ (by simp)
  have h01 : c φ₀ = c φ₁ := by
    refine Subtype.ext ?_
    show Φ (hopfBand (-(Real.pi / 4), 0)) = Φ (hopfBand (7 * Real.pi / 4, 0))
    rw [show 7 * Real.pi / 4 = -(Real.pi / 4) + 2 * Real.pi by ring]
    simp [OpenBook.IsPositiveStabilisation.hopfBand, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have h2 := congrFun hlift φ₁
  simp only [← h01, u, φ₀, φ₁] at h2
  rw [min_eq_right (by linarith : 2 * Real.pi ≤ 4 / 3 * (7 * Real.pi / 4 + Real.pi / 4)),
    min_eq_left (by linarith)] at h2
  linarith

end General

/-- An open book needs a binding: the spherical pages of punctured space are none. -/
theorem not_openBook_sphericalPages :
    ¬ ∃ B : OpenBook ((Manifold.Orientation.euclidean 3).restrictOpens
        SphericalPages.puncturedSpace),
      B.binding.carrier = ∅ ∧ B.proj = SphericalPages.sphericalPages :=
  fun ⟨B, h, _⟩ => (carrier_nonempty B).ne_empty h

/-- Example: there are open books of the three-sphere. -/
theorem nonempty_openBook : Nonempty (OpenBook (Manifold.sphereOrientation 3)) := ⟨hopf⟩

/-- Every open book of punctured space has a binding, although the spherical pages fibre it. -/
theorem carrier_nonempty_puncturedSpace
    (B : OpenBook ((Manifold.Orientation.euclidean 3).restrictOpens
      SphericalPages.puncturedSpace)) : B.binding.carrier.Nonempty :=
  carrier_nonempty B

/-- Value: the disc of the core contains its centre and lies in the unit ball. -/
theorem coreDisc_values :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ coreDisc ∧ ∀ q ∈ coreDisc, ‖q‖ ≤ 1 := by
  refine ⟨by simp [OpenBook.IsPositiveStabilisation.coreDisc], fun q hq => ?_⟩
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_le_one]
  simpa [hq.1] using hq.2

/-- The page of angle zero of a book given by a function. -/
theorem page_eq {B : OpenBook (Manifold.sphereOrientation 3)} {P : E4 → ℂ}
    (hB : B.proj = direction P) (hC : ∀ x : S3, x ∈ B.binding.carrier ↔ P x = 0) :
    B.page = {x : S3 | (P (x : E4)).im = 0 ∧ 0 ≤ (P (x : E4)).re} := by
  ext x
  simp only [OpenBook.page, mem_union, mem_ofPred_eq, hC, hB, direction]
  constructor
  · rintro (h | h)
    · simp [h]
    · have hre := congrArg Complex.re h
      have him := congrArg Complex.im h
      simp at hre him
      rcases him with h' | h'
      · simp [h'] at hre
      · exact ⟨h', by nlinarith [norm_nonneg (P (x : E4)), inv_nonneg.2 (norm_nonneg (P (x : E4)))]⟩
  · rintro ⟨hi, hr⟩
    refine or_iff_not_imp_left.2 fun hne => ?_
    have hP : P (x : E4) = ((P (x : E4)).re : ℂ) := Complex.ext (by simp) (by simp [hi])
    have hpos : 0 < (P (x : E4)).re :=
      lt_of_le_of_ne hr fun h0 => hne (Complex.ext h0.symm hi)
    rw [hP]
    simp [abs_of_pos hpos, hpos.ne']

/-- The binding of the Hopf book is the zero set of `z₁ z₂`. -/
theorem mem_carrier_hopf (x : S3) : x ∈ hopf.binding.carrier ↔ hopfFun x = 0 :=
  Set.ext_iff.1 (Knot.HopfBook.carrier_link 1) x

/-- The binding of a moved disc book is the zero set of its function. -/
theorem mem_carrier_disc (g : E4 ≃ₗᵢ[ℝ] E4)
    (hg : 0 < LinearMap.det (g.toLinearEquiv : E4 →ₗ[ℝ] E4)) (x : S3) :
    x ∈ (disc g hg).binding.carrier ↔ discFun g x = 0 := by
  show x ∈ (Knot.SphereTube.greatCircle.mapDiffeo (move g)).carrier ↔ _
  rw [Knot.Link.carrier_mapDiffeo]
  show x ∈ _ ↔ Knot.OpenBook.z₂ (((move g).symm x : S3) : E4) = 0
  rw [← mem_greatCircle_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [Diffeomorph.symm_apply_apply]
  · exact fun hx => ⟨_, hx, Diffeomorph.apply_symm_apply _ _⟩

/-- The page of the base book is the hemisphere. -/
theorem baseBook_page : baseBook.page = hemisphere := by
  rw [page_eq (B := baseBook) (P := discFun (tilt 1 (one_pow 2))) rfl (mem_carrier_disc _ _)]
  simp only [discFun_tilt, hemisphere]

/-- The page of the Hopf book is the annulus. -/
theorem hopf_page : hopf.page = sector ∪ bandSet := by
  rw [page_eq (B := hopf) (P := hopfFun) rfl mem_carrier_hopf]
  ext x
  simp only [mem_ofPred_eq, mem_union, sector, bandSet, hopfFun_im, hopfFun_re]
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_total |(cA (x : E4)).im| (cA (x : E4)).re with h | h
    · exact Or.inl ⟨h1, by linarith, h⟩
    · exact Or.inr ⟨h1, by linarith, h⟩
  · rintro (⟨h1, h2, -⟩ | ⟨h1, h2, -⟩) <;> exact ⟨h1, by linarith⟩

/-- Value: a positive stereographic chart puts the standard band on the positive Hopf annulus,
where `z₁ z₂` is a non-negative real. -/
theorem hopfBand_mem_hopf_page {φ τ : ℝ} (hτ : τ ∈ width) :
    (hopfFun (chart (hopfBand (φ, τ)))).im = 0 ∧ 0 ≤ (hopfFun (chart (hopfBand (φ, τ)))).re := by
  obtain ⟨h1, h2, -, -⟩ := chart_hopfBand_spec (φ := φ) hτ
  rw [hopfFun_im, hopfFun_re]
  exact ⟨h1, by linarith⟩

/-- Value: the core of the band is the unit circle of the plane `y = 0`. -/
theorem hopfBand_core (φ : ℝ) :
    hopfBand (φ, 0) = !₂[Real.cos φ, 0, Real.sin φ] ∧ hopfBand (φ, 0) ∈ coreDisc := by
  have h : hopfBand (φ, 0) = !₂[Real.cos φ, 0, Real.sin φ] := by
    simp [OpenBook.IsPositiveStabilisation.hopfBand]
  refine ⟨h, ?_⟩
  rw [h]
  exact ⟨rfl, by simp [Real.cos_sq_add_sin_sq]⟩

/-- The sides to which the two angles grow agree along the hemisphere. -/
theorem sides_agree :
    OpenBook.IsPositiveStabilisation.KeepsSides baseBook hopf (moving 1) := by
  intro x hx h1
  have hpage : x ∈ hemisphere := baseBook_page ▸ (Or.inr h1 : x ∈ baseBook.page)
  have hre : 0 < (cA (x : E4)).re := lt_of_le_of_ne hpage.2 fun h0 => hx <| by
    rw [show baseBook = disc (tilt 1 (one_pow 2)) (det_tilt_pos _) from rfl, mem_carrier_disc,
      discFun_tilt]
    exact Complex.ext h0.symm hpage.1
  let q : S3 → E4 := fun y => push 1 y
  have hq : Continuous q := continuous_subtype_val.comp (continuous_push.uncurry_left 1)
  have hn : ∀ y : S3, 0 < ‖pushVec 1 y‖⁻¹ := fun y =>
    inv_pos.2 (norm_pos_iff.2 (pushVec_ne_zero 1 (ne_zero_of_mem_unit_sphere y)))
  have hb : bound (q x) < (cA (q x)).re := by
    show bound (‖pushVec 1 (x : E4)‖⁻¹ • pushVec 1 (x : E4)) <
      (cA (‖pushVec 1 (x : E4)‖⁻¹ • pushVec 1 (x : E4))).re
    rw [bound_smul (hn x).le, (coords_smul _ _).1, Complex.smul_re, smul_eq_mul, bound_pushVec,
      show cA (pushVec 1 (x : E4)) = cA (x : E4) + (1 * bound (x : E4) : ℝ) from cA_fromAB _ _]
    refine mul_lt_mul_of_pos_left ?_ (hn x)
    simp
    linarith
  have hb1 : |(cA (q x)).im| < (cA (q x)).re := lt_of_le_of_lt (le_max_left _ _) hb
  have hb2 : Complex.normSq (cB (q x)) < Complex.normSq (cA (q x)) := by
    have hpos := (abs_nonneg _).trans_lt hb1
    have := (max_lt_iff.1 hb).2
    rw [Real.sqrt_lt' hpos, max_lt_iff] at this
    have him : (cB (q x)).im = 0 := by
      simp [q, push, (coords_smul _ _).2, pushVec, hpage.1]
    rw [Complex.normSq_apply, Complex.normSq_apply, him]
    nlinarith
  have hcA : Continuous fun y => cA (q y) := (continuous_coords.comp hq).fst
  have hcB : Continuous fun y => cB (q y) := (continuous_coords.comp hq).snd
  filter_upwards [(isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp hcA))
      (Complex.continuous_re.comp hcA)).mem_nhds hb1,
    (isOpen_lt (Complex.continuous_normSq.comp hcB)
      (Complex.continuous_normSq.comp hcA)).mem_nhds hb2] with y hy1 hy2
  obtain ⟨hre', hex⟩ := sector_facts (x := push 1 y) hy2.le (le_of_lt hy1)
  have hsign : ∀ (P : E4 → ℂ) (z : S3), 0 < (direction P z).im ↔ 0 < (P z).im := fun P z => by
    simp only [direction, Complex.smul_im, smul_eq_mul]
    by_cases hz : P (z : E4) = 0
    · simp [hz]
    · exact mul_pos_iff_of_pos_left (inv_pos.2 (norm_pos_iff.2 hz))
  show 0 < (direction (discFun (tilt 1 (one_pow 2))) y).im ↔
    0 < (direction hopfFun (twist 1 (push 1 y))).im
  rw [hsign, hsign, discFun_tilt, hopfFun_im]
  have key : (cB (twist 1 (push 1 y) : E4) * starRingEnd ℂ (cA (twist 1 (push 1 y) : E4))).im =
      ‖cA (q y)‖ * (‖pushVec 1 y‖⁻¹ * (cB (y : E4)).im) := by
    have hB : (cB (q y)).im = ‖pushVec 1 y‖⁻¹ * (cB (y : E4)).im := by
      simp [q, push, (coords_smul _ _).2, pushVec]
    simp only [twist, cA_fromAB, cB_fromAB, one_mul]
    have hu : (Circle.exp (angle (cA (q y))) : ℂ) *
        starRingEnd ℂ (Circle.exp (angle (cA (q y))) : ℂ) = 1 := by
      rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
    have hs : starRingEnd ℂ (cA (q y)) =
        starRingEnd ℂ (Circle.exp (angle (cA (q y))) : ℂ) * (‖cA (q y)‖ : ℂ) := by
      conv_lhs => rw [← hex]
      rw [map_mul, Complex.conj_ofReal]
    have hk : (Circle.exp (angle (cA (q y))) : ℂ) * cB (q y) * starRingEnd ℂ (cA (q y)) =
        (‖cA (q y)‖ : ℂ) * cB (q y) := by
      rw [hs]
      linear_combination cB (q y) * (‖cA (q y)‖ : ℂ) * hu
    rw [← hB]
    simpa [q, -Circle.coe_exp] using congrArg Complex.im hk
  rw [key, mul_pos_iff_of_pos_left (norm_pos_iff.2 fun h0 => by
    have : (cA (q y)).re = 0 := by rw [h0]; rfl
    linarith [show (1 : ℝ) / 2 ≤ (cA (q y)).re from hre']), mul_pos_iff_of_pos_left (hn y)]

/-- The chart reads the ends of the band as the common boundary arcs of the two parts. -/
theorem sector_inter_bandSet :
    sector ∩ bandSet =
      chart '' (hopfBand '' ({-(Real.pi / 4), 5 * Real.pi / 4} ×ˢ width)) := by
  ext x
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, -, -, h4⟩
    have hre := le_antisymm h4 h3
    obtain ⟨h5, -⟩ := sector_facts h2 h3
    set a := cA (x : E4) with ha
    have hφ : ∃ φ ∈ ({-(Real.pi / 4), 5 * Real.pi / 4} : Set ℝ),
        a = Complex.I * (‖a‖ : ℂ) * Complex.exp (φ * Complex.I) := by
      have hs2 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hn : ‖a‖ = Real.sqrt 2 * a.re := by
        rw [Complex.norm_def, Complex.normSq_apply, ← abs_mul_abs_self a.im, ← hre,
          show a.re * a.re + a.re * a.re = 2 * a.re ^ 2 by ring, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by linarith)]
      rcases le_total 0 a.im with hpos | hneg
      · rw [abs_of_nonneg hpos] at hre
        refine ⟨_, Or.inl rfl, ?_⟩
        apply Complex.ext <;>
          simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hn,
            Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
        · linear_combination (-a.re / 2) * hs2
        · linear_combination (-a.re / 2) * hs2 - hre
      · rw [abs_of_nonpos hneg] at hre
        have e : 5 * Real.pi / 4 = Real.pi / 4 + Real.pi := by ring
        refine ⟨_, Or.inr rfl, ?_⟩
        apply Complex.ext <;>
          simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hn, e,
            Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_four, Real.sin_pi_div_four]
        · linear_combination (-a.re / 2) * hs2
        · linear_combination (a.re / 2) * hs2 + hre
    obtain ⟨φ, hφm, hφ⟩ := hφ
    obtain ⟨τ, hτ, hx⟩ := exists_tau h1 h2 hφ
    exact ⟨_, ⟨(φ, τ), ⟨hφm, hτ⟩, rfl⟩, hx⟩
  · rintro ⟨-, ⟨⟨φ, τ⟩, ⟨hφ, hτ⟩, rfl⟩, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := chart_hopfBand_spec (φ := φ) hτ
    obtain ⟨-, hc⟩ := width_facts hτ
    have he : (cA (chart (hopfBand (φ, τ)) : E4)).re =
        |(cA (chart (hopfBand (φ, τ)) : E4)).im| := by
      rw [h3, h4, abs_mul, abs_of_pos hc, ← mul_neg]
      congr 1
      have e : 5 * Real.pi / 4 = Real.pi / 4 + Real.pi := by ring
      rcases hφ with rfl | rfl <;>
        simp [e, Real.cos_add_pi, Real.sin_add_pi, abs_of_pos]
    exact ⟨⟨h1, h2, he.ge⟩, h1, h2, he.le⟩

/-- The sector meets the disc of the core in the arc of the core. -/
theorem preimage_sector_inter_coreDisc :
    chart ⁻¹' sector ∩ coreDisc =
      hopfBand '' (Icc (5 * Real.pi / 4) (7 * Real.pi / 4) ×ˢ ({0} : Set ℝ)) := by
  have hw : (0 : ℝ) ∈ width := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  ext q
  constructor
  · rintro ⟨hq, hd⟩
    have hq' : chart q ∈ chart '' (hopfBand '' (Icc (5 * Real.pi / 4) (7 * Real.pi / 4) ×ˢ width)) :=
      chart_image_rest.symm ▸ hq
    obtain ⟨q', ⟨⟨φ, τ⟩, ⟨hφ, hτ⟩, rfl⟩, he⟩ := hq'
    obtain rfl := isOpenEmbedding_chart.injective he
    refine ⟨(φ, τ), ⟨hφ, ?_⟩, rfl⟩
    have hy := hd.1
    simp [OpenBook.IsPositiveStabilisation.hopfBand, den_ne_zero hτ] at hy
    have hs : Real.sin φ ≠ 0 := by
      have : Real.sin (φ - Real.pi) > 0 :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1, Real.pi_pos])
          (by linarith [hφ.2, Real.pi_pos])
      rw [Real.sin_sub_pi] at this
      linarith
    rcases hy with hy | hy
    · refine (Real.sin_eq_zero_iff_of_lt_of_lt ?_ ?_).1 hy <;>
        linarith [hτ.1, hτ.2, Real.pi_pos]
    · exact absurd hy hs
  · rintro ⟨⟨φ, τ⟩, ⟨hφ, hτ⟩, rfl⟩
    obtain rfl : τ = 0 := hτ
    exact ⟨chart_image_rest ▸ ⟨_, ⟨(φ, 0), ⟨hφ, hw⟩, rfl⟩, rfl⟩, (hopfBand_core φ).2⟩

/-- Example: the Hopf book is a positive stabilisation of a book with disc pages. -/
theorem isPositiveStabilisation_hopf : baseBook.IsPositiveStabilisation hopf := by
  refine ⟨moving, chart, continuous_moving, moving_zero, isOpenEmbedding_chart, contMDiff_chart,
    preserves_chart, sides_agree, ?_⟩
  dsimp only
  rw [baseBook_page, moving_image_hemisphere, chart_image_band, hopf_page]
  exact ⟨rfl, sector_inter_bandSet, chart_image_rest.le, preimage_sector_inter_coreDisc⟩

/-- The hemisphere of the moved disc book over a point of the unit disc. -/
noncomputable def discPoint (g : E4 ≃ₗᵢ[ℝ] E4) (w : closedBall (0 : ℂ) 1) : S3 :=
  ⟨g (Knot.OpenBook.pt w (Real.sqrt (1 - ‖(w : ℂ)‖ ^ 2) : ℝ)), by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, ← mem_sphere_zero_iff_norm]
    refine Knot.OpenBook.pt_mem_sphere ?_
    have h : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by nlinarith [norm_nonneg (w : ℂ)])]
    ring⟩

/-- The page of a disc book is a hemisphere. -/
theorem mem_page_disc (g : E4 ≃ₗᵢ[ℝ] E4)
    (hg : 0 < LinearMap.det (g.toLinearEquiv : E4 →ₗ[ℝ] E4)) (x : S3) :
    x ∈ (disc g hg).page ↔ (discFun g x).im = 0 ∧ 0 ≤ (discFun g x).re :=
  Set.ext_iff.1 (page_eq (B := disc g hg) rfl (mem_carrier_disc g hg)) x

/-- The page of a disc book is the unit disc. -/
noncomputable def discPage (g : E4 ≃ₗᵢ[ℝ] E4)
    (hg : 0 < LinearMap.det (g.toLinearEquiv : E4 →ₗ[ℝ] E4)) :
    closedBall (0 : ℂ) 1 ≃ₜ (disc g hg).page where
  toFun w := ⟨discPoint g w, (mem_page_disc g hg _).2 <| by
    simp [discFun, discPoint, Real.sqrt_nonneg]⟩
  invFun x := ⟨Knot.OpenBook.z₁ (g.symm (x : S3)),
    mem_closedBall_zero_iff.2 (Knot.OpenBook.norm_z₁_le ((move g).symm (x : S3)))⟩
  left_inv w := by
    ext
    simp [discPoint]
  right_inv := by
    rintro ⟨x, hx⟩
    apply Subtype.ext
    apply Subtype.ext
    show g (Knot.OpenBook.pt _ _) = (x : E4)
    conv_rhs => rw [← g.apply_symm_apply (x : E4), ← Knot.OpenBook.pt_z₁_z₂ (g.symm (x : E4))]
    congr 2
    have hs := Knot.OpenBook.sq_add_sq_of_mem_sphere ((move g).symm x)
    obtain ⟨him, hre⟩ := (mem_page_disc g hg x).1 hx
    show _ = discFun g (x : E4)
    have hd : discFun g (x : E4) = ((discFun g (x : E4)).re : ℂ) :=
      Complex.ext (by simp) (by simp [him])
    rw [hd]
    congr 1
    show Real.sqrt (1 - ‖Knot.OpenBook.z₁ (g.symm (x : E4))‖ ^ 2) = _
    rw [show (1 : ℝ) - ‖Knot.OpenBook.z₁ (g.symm (x : E4))‖ ^ 2 = (discFun g (x : E4)).re ^ 2 by
      have h2 : ‖discFun g (x : E4)‖ ^ 2 = (discFun g (x : E4)).re ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, him]; ring
      rw [← h2]
      exact sub_eq_iff_eq_add'.2 hs.symm, Real.sqrt_sq hre]
  continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk (g.continuous.comp
    (Knot.OpenBook.continuous_pt.comp (continuous_subtype_val.prodMk (Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp (continuous_const.sub
        (continuous_subtype_val.norm.pow 2))))))) _) _
  continuous_invFun := Continuous.subtype_mk (Knot.OpenBook.continuous_z₁.comp
    (g.symm.continuous.comp (continuous_subtype_val.comp continuous_subtype_val))) _

/-- Non-example: a book with disc pages is a positive stabilisation of no book. -/
theorem not_isPositiveStabilisation_disc (g : E4 ≃ₗᵢ[ℝ] E4)
    (hg : 0 < LinearMap.det (g.toLinearEquiv : E4 →ₗ[ℝ] E4))
    (B : OpenBook (Manifold.sphereOrientation 3)) :
    ¬ B.IsPositiveStabilisation (disc g hg) := by
  intro h
  obtain ⟨f, hf⟩ := exists_map_without_lift h
  let e := discPage g hg
  have hD : Convex ℝ (closedBall (0 : ℂ) 1) := convex_closedBall 0 1
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    hD.contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) := hD.locallyPathConnectedSpace
  let w₀ : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (f.comp e) w₀ (Complex.arg (f (e w₀) : ℂ)) (Circle.exp_arg _)
  refine hf ⟨F.comp e.symm, fun x => (congrFun hF (e.symm x)).trans ?_⟩
  exact congrArg f (e.apply_symm_apply x)

section Euler

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The band is embedded. -/
theorem injOn_hopfBand :
    InjOn hopfBand (Icc (-(Real.pi / 4)) (5 * Real.pi / 4) ×ˢ width) := by
  rintro ⟨φ, τ⟩ ⟨hφ, hτ⟩ ⟨φ', τ'⟩ ⟨hφ', hτ'⟩ h
  have hpi := Real.pi_pos
  have h1 : φ = φ' := by
    have := congrArg bandAngle h
    rw [(bandAngle_hopfBand hφ hτ).1, (bandAngle_hopfBand hφ' hτ').1] at this
    linarith
  subst h1
  have h2 := congrArg (fun x => cB (chart x)) h
  simp only [(coords_chart_hopfBand (den_ne_zero hτ)).2,
    (coords_chart_hopfBand (den_ne_zero hτ')).2] at h2
  have h3 : Real.sin τ = Real.sin τ' := by
    exact_mod_cast mul_left_cancel₀ Complex.I_ne_zero
      (mul_right_cancel₀ (Complex.exp_ne_zero _) h2)
  rw [Real.injOn_sin ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    ⟨by linarith [hτ'.1], by linarith [hτ'.2]⟩ h3]

/-- Law: the Euler characteristic of the page of a positive stabilisation is one less than that of
the page. -/
theorem eulerChar_page {B B' : OpenBook o} (h : B.IsPositiveStabilisation B') {n : ℕ}
    (hB : EulerCharModels.HasFiniteHomology B.page n) :
    eulerChar B'.page = eulerChar B.page - 1 := by
  obtain ⟨ψ, Φ, -, -, hΦ, hΦs, -, -, hpage, hinter, -, -⟩ := h
  have : T2Space M := B.binding.t2Space
  have hpi := Real.pi_pos
  set R := ψ 1 '' B.page
  have hR : IsClosed R := (ψ 1).isClosedMap _ (isClosed_page B)
  let a : I → ℝ := fun s => -(Real.pi / 4) + 3 * Real.pi / 2 * s
  have ha : ∀ s, a s ∈ Icc (-(Real.pi / 4)) (5 * Real.pi / 4) := fun s => by
    have := s.2.1
    have := s.2.2
    constructor <;> simp only [a] <;> nlinarith
  have hai : ∀ s t, a s = a t → s = t := fun s t h =>
    Subtype.ext (mul_left_cancel₀ (by positivity) (add_left_cancel h))
  let j : I × width → ↥B'.page := fun p => ⟨Φ (hopfBand (a p.1, p.2)), by
    rw [hpage]
    exact Or.inr ⟨_, ⟨_, ⟨ha p.1, p.2.2⟩, rfl⟩, rfl⟩⟩
  have : CompactSpace width := isCompact_iff_compactSpace.1 isCompact_Icc
  have : ContractibleSpace width :=
    (convex_Icc _ _).contractibleSpace ⟨0, by constructor <;> linarith⟩
  have hj : Topology.IsClosedEmbedding j := by
    refine Continuous.isClosedEmbedding ?_ fun p q h => ?_
    · refine Continuous.subtype_mk (hΦs.continuous.comp ?_) _
      exact (Continuous.inv₀ (by fun_prop) fun p : I × width => den_ne_zero p.2.2).smul
        (by fun_prop)
    · have := injOn_hopfBand ⟨ha p.1, p.2.2⟩ ⟨ha q.1, q.2.2⟩
        (hΦ.injective (congrArg Subtype.val h))
      exact Prod.ext (hai _ _ (congrArg Prod.fst this)) (Subtype.ext (congrArg Prod.snd this))
  have hm : ∀ p, j p ∈ (Subtype.val ⁻¹' R : Set ↥B'.page) ↔ p.1 = 0 ∨ p.1 = 1 := by
    intro p
    have hp : j p ∈ (Subtype.val ⁻¹' R : Set ↥B'.page) ↔ Φ (hopfBand (a p.1, p.2)) ∈
        Φ '' (hopfBand '' ({-(Real.pi / 4), 5 * Real.pi / 4} ×ˢ width)) := by
      rw [← hinter]
      exact (and_iff_left ⟨_, ⟨_, ⟨ha p.1, p.2.2⟩, rfl⟩, rfl⟩).symm
    have h0 : a 0 = -(Real.pi / 4) := by simp [a]
    have h1 : a 1 = 5 * Real.pi / 4 := by simp only [a, Icc.coe_one]; ring
    rw [hp, hΦ.injective.mem_set_image, ← h0, ← h1, injOn_hopfBand.mem_image_iff
      (prod_mono (by rintro _ (rfl | rfl) <;> exact ha _) le_rfl) ⟨ha p.1, p.2.2⟩]
    exact ⟨fun h => h.1.imp (hai _ _) (hai _ _),
      fun h => ⟨h.imp (congrArg a) (congrArg a), p.2.2⟩⟩
  have hU : (Subtype.val ⁻¹' R : Set ↥B'.page) ∪ range j = univ := by
    refine eq_univ_of_forall fun x => ?_
    rcases hpage.le x.2 with h | ⟨-, ⟨⟨φ, τ⟩, ⟨hφ, hτ⟩, rfl⟩, h⟩
    · exact Or.inl h
    · refine Or.inr ⟨(⟨(φ + Real.pi / 4) / (3 * Real.pi / 2), ?_, ?_⟩, ⟨τ, hτ⟩), Subtype.ext ?_⟩
      · exact div_nonneg (by linarith [hφ.1]) (by positivity)
      · exact (div_le_one (by positivity)).2 (by linarith [hφ.2])
      · refine Eq.trans ?_ h
        have : -(Real.pi / 4) + 3 * Real.pi / 2 * ((φ + Real.pi / 4) / (3 * Real.pi / 2)) = φ := by
          field_simp
          ring
        exact congrArg (fun t => Φ (hopfBand (t, τ))) this
  obtain ⟨A, C, hA, hC, hAC, ⟨eA⟩, hCc, ⟨eI⟩⟩ :=
    BandCover.exists_cover (hR.preimage continuous_subtype_val) hj hU hm
  have eR : (Subtype.val ⁻¹' R : Set ↥B'.page) ≃ₜ B.page :=
    (EulerCharModels.preimageValHomeo (hpage ▸ subset_union_left)).trans
      ((ψ 1).isEmbedding.homeomorphImage B.page).symm
  have fA := hB.of_homotopyEquiv (eA.trans eR.toHomotopyEquiv).symm
  have fI := (EulerCharModels.hasFiniteHomology_of_fintype Bool).of_homotopyEquiv eI.symm
  have fC := EulerCharModels.hasFiniteHomology_of_contractible C
  have key := EulerCharModels.eulerChar_union hA hC hAC (n := n + 1) (fA.mono n.le_succ)
    (fC.mono (Nat.le_add_left 1 n)) (fI.mono (Nat.le_add_left 1 n))
  rw [EulerCharModels.eulerChar_congr_of_homotopyEquiv (eA.trans eR.toHomotopyEquiv),
    EulerCharModels.eulerChar_congr_of_homotopyEquiv eI,
    EulerCharModels.eulerChar_of_contractible C, EulerCharModels.eulerChar_eq_card Bool] at key
  simp at key
  linarith

end Euler

/-- Value: the page of the Hopf book has Euler characteristic zero. -/
theorem eulerChar_hopf_page : eulerChar hopf.page = 0 := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace baseBook.page := (discPage _ _).symm.contractibleSpace
  rw [eulerChar_page isPositiveStabilisation_hopf
    (EulerCharModels.hasFiniteHomology_of_contractible _),
    EulerCharModels.eulerChar_of_contractible, sub_self]

/-- The negative Hopf book: the open book of the three-sphere with the negative Hopf link as
binding. -/
noncomputable def negHopf : OpenBook (Manifold.sphereOrientation 3) :=
  ⟨2, two_pos, Knot.HopfBook.link (-1), direction negHopfFun, isOpenBook_negHopf⟩

/-- The binding of the negative Hopf book is the zero set of `conj z₁ * z₂`. -/
theorem mem_carrier_negHopf (x : S3) : x ∈ negHopf.binding.carrier ↔ negHopfFun x = 0 := by
  refine (Set.ext_iff.1 (Knot.HopfBook.carrier_link (-1)) x).trans ?_
  simp [Knot.HopfBook.core, negHopfFun]

/-- Non-example: the negative Hopf book is a positive stabilisation of no book, for its page
contains no positive Hopf band. -/
theorem not_isPositiveStabilisation_negHopf (B : OpenBook (Manifold.sphereOrientation 3)) :
    ¬ B.IsPositiveStabilisation negHopf := by
  rintro ⟨ψ, Φ, -, -, hΦ, hΦs, hΦo, -, hpage, -, hrest, -⟩
  refine HopfBand.not_forall_band_mem_negHopf hΦ.injective hΦs hΦo fun φ hφ τ hτ => ?_
  have hband : HopfBand.band 1 (φ, τ) = hopfBand (φ, τ) := by
    simp [HopfBand.band, OpenBook.IsPositiveStabilisation.hopfBand]
  rw [page_eq (B := negHopf) (P := negHopfFun) rfl mem_carrier_negHopf] at hpage
  rw [hband]
  have hmem : Φ (hopfBand (φ, τ)) ∈
      {x : S3 | (negHopfFun (x : E4)).im = 0 ∧ 0 ≤ (negHopfFun (x : E4)).re} := by
    rw [hpage]
    rcases le_total φ (5 * Real.pi / 4) with h | h
    · exact Or.inr ⟨_, ⟨(φ, τ), ⟨⟨hφ.1, h⟩, hτ⟩, rfl⟩, rfl⟩
    · exact Or.inl (hrest ⟨_, ⟨(φ, τ), ⟨⟨h, hφ.2⟩, hτ⟩, rfl⟩, rfl⟩)
  exact hmem

/-- The rotation of the planes of `y₀, y₂` and of `y₁, y₃` by the same angle. -/
noncomputable def mixLinear (t : ℝ) : E4 →ₗ[ℝ] E4 where
  toFun x := !₂[Real.cos t * x 0 - Real.sin t * x 2, Real.cos t * x 1 - Real.sin t * x 3,
    Real.sin t * x 0 + Real.cos t * x 2, Real.sin t * x 1 + Real.cos t * x 3]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

/-- The rotation as an isometry. -/
noncomputable def mix (t : ℝ) : E4 ≃ₗᵢ[ℝ] E4 :=
  LinearIsometry.toLinearIsometryEquiv ⟨mixLinear t, fun x => by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [mixLinear, Fin.sum_univ_four]
    linear_combination (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * Real.sin_sq_add_cos_sq t⟩ rfl

/-- The rotations have positive determinant. -/
theorem det_mix_pos (t : ℝ) : 0 < LinearMap.det ((mix t).toLinearEquiv : E4 →ₗ[ℝ] E4) := by
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis ((mix t).toLinearEquiv : E4 →ₗ[ℝ] E4) =
      !![Real.cos t, 0, -Real.sin t, 0; 0, Real.cos t, 0, -Real.sin t;
        Real.sin t, 0, Real.cos t, 0; 0, Real.sin t, 0, Real.cos t] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, mix, mixLinear]
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, h]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- The rotation of four-space by a multiple of a right angle is smooth in time and point. -/
theorem contDiff_mixLinear :
    ContDiff ℝ ∞ fun q : ℝ × E4 => mixLinear (q.1 * (Real.pi / 2)) q.2 := by
  have hi : ∀ i : Fin 4, ContDiff ℝ ∞ fun q : ℝ × E4 => q.2 i :=
    fun i => (contDiff_euclidean.1 contDiff_id i).comp contDiff_snd
  have ht : ContDiff ℝ ∞ fun q : ℝ × E4 => q.1 * (Real.pi / 2) := contDiff_fst.mul contDiff_const
  have hc := Real.contDiff_cos.comp ht
  have hs := Real.contDiff_sin.comp ht
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (hc.mul (hi 0)).sub (hs.mul (hi 2))
  · exact (hc.mul (hi 1)).sub (hs.mul (hi 3))
  · exact (hs.mul (hi 0)).add (hc.mul (hi 2))
  · exact (hs.mul (hi 1)).add (hc.mul (hi 3))

/-- The rotations of the sphere form a smooth family. -/
theorem contMDiff_move_mix :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun p : ℝ × S3 => move (mix (p.1 * (Real.pi / 2))) p.2 := by
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, E4) ∞
      fun p : ℝ × S3 => mixLinear (p.1 * (Real.pi / 2)) (p.2 : E4) :=
    ContMDiff.comp (I' := 𝓘(ℝ, ℝ × E4))
      (g := fun q : ℝ × E4 => mixLinear (q.1 * (Real.pi / 2)) q.2)
      (f := fun p : ℝ × S3 => (p.1, (p.2 : E4))) contDiff_mixLinear.contMDiff
      (contMDiff_fst.prodMk_space (contMDiff_coe_sphere.comp contMDiff_snd))
  exact hc.codRestrict_sphere fun p => mem_sphere_zero_iff_norm.2
    (((mix _).norm_map (p.2 : E4)).trans (mem_sphere_zero_iff_norm.1 p.2.2))

/-- The rotation by zero fixes every point of the sphere. -/
theorem move_mix_zero (x : S3) : move (mix 0) x = x := by
  refine Subtype.ext ?_
  show mixLinear 0 (x : E4) = (x : E4)
  ext i
  fin_cases i <;> simp [mixLinear]

/-- The binding of a moved disc book is the moved great circle. -/
theorem carrier_disc (g : E4 ≃ₗᵢ[ℝ] E4)
    (hg : 0 < LinearMap.det (g.toLinearEquiv : E4 →ₗ[ℝ] E4)) :
    (disc g hg).binding.carrier = move g '' Knot.SphereTube.greatCircle.carrier :=
  Knot.Link.carrier_mapDiffeo _ _

/-- Example: rotating one great circle onto the linked one makes the two disc books isotopic. -/
theorem isIsotopic_disc_rotated :
    (disc (mix 0) (det_mix_pos 0)).IsIsotopic (disc (mix (Real.pi / 2)) (det_mix_pos _)) := by
  refine ⟨fun t => move (mix (t * (Real.pi / 2))), ⟨contMDiff_move_mix, ?_, univ, isCompact_univ,
    fun t x hx => absurd (mem_univ x) hx⟩, ?_, ?_⟩
  · ext x : 1
    show move (mix (0 * (Real.pi / 2))) x = x
    rw [zero_mul, move_mix_zero]
  · rw [carrier_disc, carrier_disc, image_image]
    refine image_congr fun y _ => ?_
    show move (mix (1 * (Real.pi / 2))) (move (mix 0) y) = move (mix (Real.pi / 2)) y
    rw [one_mul, move_mix_zero]
  · intro x _
    show direction (discFun (mix (Real.pi / 2))) (move (mix (1 * (Real.pi / 2))) x) =
      direction (discFun (mix 0)) x
    have h0 : (mix 0).symm (x : E4) = (x : E4) := by
      rw [LinearIsometryEquiv.symm_apply_eq]
      exact (congrArg Subtype.val (move_mix_zero x)).symm
    have h1 : (mix (Real.pi / 2)).symm ((move (mix (Real.pi / 2)) x : S3) : E4) = (x : E4) :=
      (mix (Real.pi / 2)).symm_apply_apply (x : E4)
    rw [one_mul]
    simp only [direction, discFun, h0, h1]

/-- An isotopy may move the binding: isotopic open books need not have the same binding. -/
theorem exists_isIsotopic_carrier_ne :
    ∃ B B' : OpenBook (Manifold.sphereOrientation 3),
      B.IsIsotopic B' ∧ B.binding.carrier ≠ B'.binding.carrier := by
  refine ⟨_, _, isIsotopic_disc_rotated, fun h => ?_⟩
  let e : S3 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have h0 : e ∈ (disc (mix 0) (det_mix_pos 0)).binding.carrier := by
    rw [mem_carrier_disc, discFun, show (mix 0).symm (e : E4) = e from
      (LinearIsometryEquiv.symm_apply_eq _).2 (congrArg Subtype.val (move_mix_zero e)).symm]
    apply Complex.ext <;> simp [e, Knot.OpenBook.z₂]
  rw [h, mem_carrier_disc, discFun, show (mix (Real.pi / 2)).symm (e : E4) =
      -EuclideanSpace.single 2 1 from (LinearIsometryEquiv.symm_apply_eq _).2 (by
    show (e : E4) = mixLinear (Real.pi / 2) (-EuclideanSpace.single 2 1)
    ext i
    fin_cases i <;> simp [e, mixLinear])] at h0
  simpa [Knot.OpenBook.z₂] using congrArg Complex.re h0

/-- Non-example: two open books of the open solid torus have the core as binding, and their pages
run out of every compact set turning differently, so the books are not isotopic. -/
theorem exists_same_binding_not_isIsotopic :
    ∃ B B' : OpenBook ((Manifold.sphereOrientation 3).restrictOpens SolidTorusBook.torus),
      B.binding.carrier = B'.binding.carrier ∧ ¬ B.IsIsotopic B' := by
  refine ⟨⟨1, one_pos, SolidTorusBook.core, SolidTorusBook.angle 0,
      SolidTorusBook.isOpenBook_angle 0⟩,
    ⟨1, one_pos, SolidTorusBook.core, SolidTorusBook.angle 1, SolidTorusBook.isOpenBook_angle 1⟩,
    rfl, ?_⟩
  rintro ⟨ψ, ⟨-, -, K, hK, hfix⟩, -, hp⟩
  let γ : ℝ → S3 := fun s => ⟨!₂[0, Real.sin s, Real.cos s, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
    simp [Real.sin_sq_add_cos_sq]⟩
  have hγ : Continuous γ := Continuous.subtype_mk (by fun_prop) _
  have h0 : γ 0 ∈ (Subtype.val '' K)ᶜ := by
    rintro ⟨x, -, hx⟩
    refine x.2 ?_
    rw [hx]
    apply Complex.ext <;> simp [γ, Knot.OpenBook.z₁]
  obtain ⟨s, hs, hpos⟩ := ((((hγ.tendsto 0).eventually
    (((hK.image continuous_subtype_val).isClosed.isOpen_compl).mem_nhds h0)).filter_mono
      nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT (half_pos Real.pi_pos))).exists
  have hsin : 0 < Real.sin s :=
    Real.sin_pos_of_pos_of_lt_pi hpos.1 (by linarith [hpos.2, Real.pi_pos])
  have hcos : 0 < Real.cos s :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hpos.1, Real.pi_pos], hpos.2⟩
  have h1 : Knot.OpenBook.z₁ (γ s : E4) = (Real.sin s : ℂ) * Complex.I := by
    simp [γ, Knot.OpenBook.z₁]
  have h2 : Knot.OpenBook.z₂ (γ s : E4) = (Real.cos s : ℂ) := by
    simp [γ, Knot.OpenBook.z₂]
  let x : SolidTorusBook.torus := ⟨γ s, by
    show Knot.OpenBook.z₁ (γ s : E4) ≠ 0
    rw [h1]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hsin.ne') Complex.I_ne_zero⟩
  have hc : x ∉ SolidTorusBook.core.carrier := fun h =>
    hcos.ne' (Complex.ofReal_eq_zero.1 (h2.symm.trans ((SolidTorusBook.mem_carrier_core x).1 h)))
  have h := hp x hc
  rw [hfix 1 x fun hx => hs ⟨x, hx, rfl⟩] at h
  have hre := congrArg Complex.re h
  simp only [SolidTorusBook.angle, direction, SolidTorusBook.twisted, x, h1, h2] at hre
  simp [← Complex.ofReal_cos, hcos.ne'] at hre

/-- Non-example: the disc book is not isotopic to the Hopf book, whose binding is disconnected. -/
theorem not_isIsotopic_hopf (g : E4 ≃ₗᵢ[ℝ] E4)
    (hg : 0 < LinearMap.det (g.toLinearEquiv : E4 →ₗ[ℝ] E4)) :
    ¬ (disc g hg).IsIsotopic hopf := by
  rintro ⟨ψ, -, hc, -⟩
  have hconn : IsPreconnected (disc g hg).binding.carrier := by
    show IsPreconnected (Knot.SphereTube.greatCircle.mapDiffeo (move g)).carrier
    have h : ∀ L : Knot.Link (𝓡 3) S3 1, L.carrier = range (L 0) := fun L => by
      ext x
      simp [Knot.Link.carrier, Fin.exists_fin_one]
    rw [h]
    exact isPreconnected_range ((Knot.Link.contMDiff _ _).continuous)
  have h2 : IsPreconnected hopf.binding.carrier :=
    hc ▸ hconn.image _ (ψ 1).continuous.continuousOn
  let U : Set S3 := {x | Knot.OpenBook.z₁ (x : E4) ≠ 0}
  let V : Set S3 := {x | Knot.OpenBook.z₂ (x : E4) ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun
    (Knot.OpenBook.continuous_z₁.comp continuous_subtype_val) continuous_const
  have hV : IsOpen V := isOpen_ne_fun
    (Knot.OpenBook.continuous_z₂.comp continuous_subtype_val) continuous_const
  have hcov : hopf.binding.carrier ⊆ U ∪ V := fun x _ => by
    by_contra hh
    simp only [mem_union, U, V, mem_ofPred_eq, not_or, not_not] at hh
    have := Knot.OpenBook.sq_add_sq_of_mem_sphere x
    rw [hh.1, hh.2] at this
    simp at this
  have hmem : ∀ i, Knot.HopfBook.link 1 i 0 ∈ hopf.binding.carrier := fun i =>
    mem_iUnion.2 ⟨i, mem_range_self 0⟩
  obtain ⟨x, hx, hxU, hxV⟩ := h2 U V hU hV hcov
    ⟨_, hmem 0, fun h => by
      have := congrArg Complex.re h
      simp [Knot.HopfBook.link_apply, Knot.HopfBook.curve] at this⟩
    ⟨_, hmem 1, fun h => by
      have := congrArg Complex.re h
      simp [Knot.HopfBook.link_apply, Knot.HopfBook.curve] at this⟩
  exact mul_ne_zero hxU hxV ((mem_carrier_hopf x).1 hx)

end Manifold3.OpenBookSanity
