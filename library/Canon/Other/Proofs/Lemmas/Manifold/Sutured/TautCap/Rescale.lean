import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Children
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.TautCap.Profile

/-!
# A taut slab from taut cuts of a closed manifold

A closed manifold with a positive height is a piece without edge, and a map to the circle is a
sheet of it. The sheet map can be slid along the circle, fixing one and minus one, so that near the
sheet its squared distance from one is an increasing function of the product of the height and
the old squared distance. So the slabs of the new map are the cuts, and they are taut when these
are.

## Main definitions

* `Canon.Sutured.slide`, `Canon.Sutured.slideWeight`

## Main results

* `Canon.Sutured.exists_isTautSlab_of_isTaut`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- The circle moved by the map fixing one and minus one that stretches the tangent of half the
angle by `l`. -/
def slide (l : ℝ) (z : ℂ) : ℂ :=
  ⟨((1 + z.re) - l ^ 2 * (1 - z.re)) / ((1 + z.re) + l ^ 2 * (1 - z.re)),
    2 * l * z.im / ((1 + z.re) + l ^ 2 * (1 - z.re))⟩

/-- One half of one plus the real part on the right, one far left, positive between. -/
def slideWeight (x : ℝ) : ℝ :=
  Real.smoothTransition (2 * x + 1) * ((1 + x) / 2) + (1 - Real.smoothTransition (2 * x + 1))

theorem slideWeight_of_nonneg {x : ℝ} (hx : 0 ≤ x) : slideWeight x = (1 + x) / 2 := by
  rw [slideWeight, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem quarter_le_slideWeight (x : ℝ) : 1 / 4 ≤ slideWeight x := by
  rw [slideWeight]
  rcases le_or_gt x (-1 / 2) with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  · nlinarith [Real.smoothTransition.nonneg (2 * x + 1), Real.smoothTransition.le_one (2 * x + 1)]

theorem contDiff_slideWeight : ContDiff ℝ ∞ slideWeight := by
  have h : ContDiff ℝ ∞ fun x : ℝ => Real.smoothTransition (2 * x + 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  exact (h.mul ((contDiff_const.add contDiff_id).div_const _)).add (contDiff_const.sub h)

variable {l : ℝ} {z : ℂ}

theorem slide_den_pos (hl : 0 < l) (hz : ‖z‖ = 1) :
    0 < (1 + z.re) + l ^ 2 * (1 - z.re) := by
  have h := abs_le.1 (hz ▸ Complex.abs_re_le_norm z)
  rcases h.1.eq_or_lt with h1 | h1
  · rw [← h1]; norm_num; positivity
  · nlinarith [mul_nonneg (sq_nonneg l) (sub_nonneg.2 h.2)]

theorem slide_re : (slide l z).re =
    ((1 + z.re) - l ^ 2 * (1 - z.re)) / ((1 + z.re) + l ^ 2 * (1 - z.re)) := rfl

theorem slide_im : (slide l z).im = 2 * l * z.im / ((1 + z.re) + l ^ 2 * (1 - z.re)) := rfl

theorem norm_slide (hl : 0 < l) (hz : ‖z‖ = 1) : ‖slide l z‖ = 1 := by
  have hd := slide_den_pos hl hz
  have h := Complex.normSq_apply z
  rw [Complex.normSq_eq_norm_sq, hz, one_pow] at h
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, slide_re, slide_im, one_pow,
    div_mul_div_comm, div_mul_div_comm, ← add_div, div_eq_one_iff_eq (by positivity)]
  linear_combination -4 * l ^ 2 * h

theorem slide_eq_one_iff (hl : 0 < l) (hz : ‖z‖ = 1) : slide l z = 1 ↔ z = 1 := by
  refine ⟨fun h => ?_, fun h => Complex.ext (by simp [h, slide_re]) (by simp [h, slide_im])⟩
  have hd := slide_den_pos hl hz
  have h1 := congrArg Complex.re h
  rw [slide_re, Complex.one_re, div_eq_one_iff_eq hd.ne'] at h1
  have hre : z.re = 1 := by nlinarith [pow_pos hl 2]
  refine Complex.ext hre ?_
  have hn := Complex.normSq_apply z
  rw [Complex.normSq_eq_norm_sq, hz, hre] at hn
  exact mul_self_eq_zero.1 (by linarith)

theorem slide_im_neg_iff (hl : 0 < l) (hz : ‖z‖ = 1) : (slide l z).im < 0 ↔ z.im < 0 := by
  rw [slide_im, div_lt_iff₀ (slide_den_pos hl hz), zero_mul]
  exact ⟨fun h => neg_of_mul_neg_right h (by positivity),
    fun h => mul_neg_of_pos_of_neg (by positivity) h⟩

theorem normSq_slide_sub_one (hl : 0 < l) (hz : ‖z‖ = 1) :
    Complex.normSq (slide l z - 1) = 4 * l ^ 2 * Complex.normSq (z - 1) /
      (4 - Complex.normSq (z - 1) + l ^ 2 * Complex.normSq (z - 1)) := by
  have hd := slide_den_pos hl hz
  rw [normSq_sub_one (norm_slide hl hz), normSq_sub_one hz, slide_re,
    eq_div_iff (by linarith)]
  field_simp
  ring

/-- With the weight the level sets of the slid squared distance are those of the product. -/
theorem le_normSq_slide_iff (hz : ‖z‖ = 1) {H δ : ℝ} (hH : 1 / 4 ≤ H) (hδ : 0 < δ)
    (hδ' : δ < 1 / 9) :
    (δ ≤ Complex.normSq (slide (Real.sqrt (H * slideWeight z.re)) z - 1) ↔
        δ / (1 - δ / 4) ≤ Complex.normSq (z - 1) * H) ∧
      (δ = Complex.normSq (slide (Real.sqrt (H * slideWeight z.re)) z - 1) ↔
        δ / (1 - δ / 4) = Complex.normSq (z - 1) * H) := by
  have hμ := quarter_le_slideWeight z.re
  have hpos : 0 < H * slideWeight z.re := mul_pos (by linarith) (by linarith)
  rw [normSq_slide_sub_one (Real.sqrt_pos.2 hpos) hz, Real.sq_sqrt hpos.le]
  set G := Complex.normSq (z - 1)
  have hGz : G = 2 - 2 * z.re := normSq_sub_one hz
  have hre := abs_le.1 (hz ▸ Complex.abs_re_le_norm z)
  have hden : 0 < 1 - δ / 4 := by linarith
  rcases le_or_gt 0 z.re with h0 | h0
  · have hG0 : 0 ≤ G := Complex.normSq_nonneg _
    have hden' : 0 < 4 + G * H := by positivity
    have hfac : 0 < 1 - G / 4 := by linarith
    rw [slideWeight_of_nonneg h0, show (1 + z.re) / 2 = 1 - G / 4 by linarith,
      show 4 * (H * (1 - G / 4)) * G / (4 - G + H * (1 - G / 4) * G) =
        4 * (G * H) / (4 + G * H) by
          rw [div_eq_div_iff (by nlinarith [mul_pos hfac hden']) hden'.ne']; ring]
    rw [le_div_iff₀ hden', div_le_iff₀ hden, eq_div_iff hden'.ne', div_eq_iff hden.ne']
    constructor <;> constructor <;> intro h <;> linarith
  · have hμH : 1 / 16 ≤ H * slideWeight z.re := by nlinarith
    have hG : 2 < G := by linarith
    have h1 : δ < 4 * (H * slideWeight z.re) * G / (4 - G + H * slideWeight z.re * G) := by
      rw [lt_div_iff₀ (by nlinarith)]
      nlinarith [mul_le_mul_of_nonneg_left hδ'.le
        (show (0 : ℝ) ≤ H * slideWeight z.re * G by positivity)]
    have hGH : 1 / 2 ≤ G * H := by nlinarith
    have h2 : δ / (1 - δ / 4) < G * H := by
      rw [div_lt_iff₀ hden]
      nlinarith
    exact ⟨iff_of_true h1.le h2.le, iff_of_false h1.ne h2.ne⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- If the cuts of small width of a piece without edge along a sheet are taut, the sheet is the
level one of a map to the circle whose slab is taut. -/
theorem exists_isTautSlab_of_isTaut (o : ManifoldOrientation (𝓡 3) M) {W : Piece M} {φ : M → ℂ}
    (hh : ∀ x, 1 / 4 ≤ W.height x) (hs : ∀ x, W.sign x = 0) (hφ : W.IsSheet φ)
    (ht : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Q, W.IsChildOfWidth φ ε Q ∧
      Q.side = {x | 0 ≤ W.cutHeight φ ε x} ∧ Q.IsTaut) :
    ∃ φ' : M → ℂ, IsCircleSheet φ' ∧ {x | φ' x = 1} = {x | φ x = 1} ∧ IsTautSlab φ' := by
  have hW : ∀ x, 0 ≤ W.height x := fun x => (by norm_num : (0 : ℝ) ≤ 1 / 4).trans (hh x)
  have hn : ∀ x, ‖φ x‖ = 1 := fun x => hφ.norm_eq_one x (hW x)
  set lam : M → ℝ := fun x => Real.sqrt (W.height x * slideWeight (φ x).re)
  have hprod : ∀ x, 0 < W.height x * slideWeight (φ x).re := fun x =>
    mul_pos (by linarith [hh x]) (by linarith [quarter_le_slideWeight (φ x).re])
  have hlam : ∀ x, 0 < lam x := fun x => Real.sqrt_pos.2 (hprod x)
  have hre : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => (φ x).re :=
    Complex.reCLM.contDiff.contMDiff.comp hφ.contMDiff
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => (φ x).im :=
    Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff
  have hlamd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ lam := fun x =>
    (Real.contDiffAt_sqrt (hprod x).ne').contMDiffAt.comp x
      ((W.isCompactSide.contMDiff x).mul ((contDiff_slideWeight.contMDiff.comp hre) x))
  set φ' : M → ℂ := fun x => slide (lam x) (φ x)
  have hsl : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ' := by
    have hl2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => lam x ^ 2 := hlamd.pow 2
    have hden : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
        fun x => (1 + (φ x).re) + lam x ^ 2 * (1 - (φ x).re) :=
      (contMDiff_const.add hre).add (hl2.mul (contMDiff_const.sub hre))
    have hne : ∀ x, (1 + (φ x).re) + lam x ^ 2 * (1 - (φ x).re) ≠ 0 := fun x =>
      (slide_den_pos (hlam x) (hn x)).ne'
    have hre' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
        fun x => (1 + (φ x).re) - lam x ^ 2 * (1 - (φ x).re) :=
      (contMDiff_const.add hre).sub (hl2.mul (contMDiff_const.sub hre))
    have him' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => 2 * lam x * (φ x).im :=
      (contMDiff_const.mul hlamd).mul him
    exact (Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp
      ((hre'.div₀ hden hne).prodMk_space (him'.div₀ hden hne))).congr fun x =>
        Complex.ext (by simp [φ', slide_re]) (by simp [φ', slide_im])
  have hn' : ∀ x, ‖φ' x‖ = 1 := fun x => norm_slide (hlam x) (hn x)
  have hone : ∀ x, φ' x = 1 ↔ φ x = 1 := fun x => slide_eq_one_iff (hlam x) (hn x)
  have hsheet : IsCircleSheet φ' := by
    refine ⟨hsl, hn', fun x hx h0 => ?_⟩
    have h1 : φ x = 1 := (hone x).1 hx
    set d : M → ℝ := fun y => 2 * lam y / ((1 + (φ y).re) + lam y ^ 2 * (1 - (φ y).re))
    have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) d x :=
      (((contMDiff_const.mul hlamd).div₀ ((contMDiff_const.add hre).add
        ((hlamd.pow 2).mul (contMDiff_const.sub hre))) fun y =>
          (slide_den_pos (hlam y) (hn y)).ne') x).mdifferentiableAt (by simp)
    have hdx : d x = lam x := by simp [d, h1]; ring
    have heq : (fun y => (φ' y).im) = fun y => d y * (φ y).im := funext fun y => by
      simp only [φ', slide_im, d]
      ring
    have hreg := hφ.regular x (hW x) h1
    have hm := hd.hasMFDerivAt.mul ((him x).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [heq] at h0
    refine hreg (ContinuousLinearMap.ext fun v => ?_)
    have h7 := DFunLike.congr_fun (hm.mfderiv.symm.trans h0) v
    rw [hdx, show (φ x).im = 0 by rw [h1]; rfl] at h7
    change lam x * mvfderiv (𝓡 3) (fun y => (φ y).im) x v +
      0 * mvfderiv (𝓡 3) d x v = (0 : ℝ) at h7
    rw [zero_mul, add_zero] at h7
    exact (mul_eq_zero.1 h7).resolve_left (hlam x).ne' 
  refine ⟨φ', hsheet, Set.ext hone, ?_⟩
  -- widths
  obtain ⟨η, -, hη⟩ := hφ.exists_isAdmissibleWidth (η := 1) one_pos
  have ht' : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (δ < 1 / 9 ∧ δ / (1 - δ / 4) ≤ η) ∧
      ∃ Q, W.IsChildOfWidth φ (δ / (1 - δ / 4)) Q ∧
        Q.side = {x | 0 ≤ W.cutHeight φ (δ / (1 - δ / 4)) x} ∧ Q.IsTaut := by
    have h2 : Tendsto (fun δ : ℝ => δ / (1 - δ / 4)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : ContinuousAt (fun δ : ℝ => δ / (1 - δ / 4)) 0 :=
          continuousAt_id.div (continuousAt_const.sub (continuousAt_id.div_const _)) (by norm_num)
        simpa using this.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hδ
        exact div_pos hδ.1 (by linarith [hδ.2])
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 9 by norm_num),
      h2.eventually (Ioc_mem_nhdsGT hη.1), h2.eventually ht] with δ h1 h2' h3
    exact ⟨⟨h1.2, h2'.2⟩, h3⟩
  obtain ⟨ε₀, hε₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 ht'
  refine ⟨ε₀, hε₀, fun δ hδ => ?_⟩
  obtain ⟨⟨hδ9, -⟩, Q, hQ, hside, hQt⟩ := hsub hδ
  set ε := δ / (1 - δ / 4)
  have hlev := fun x => le_normSq_slide_iff (hn x) (hh x) hδ.1 hδ9
  have hle : ∀ x, δ ≤ Complex.normSq (φ' x - 1) ↔ 0 ≤ W.cutHeight φ ε x := fun x =>
    (hlev x).1.trans sub_nonneg.symm
  have hzero : ∀ x, Complex.normSq (φ' x - 1) = δ ↔ W.cutHeight φ ε x = 0 := fun x =>
    eq_comm.trans ((hlev x).2.trans (eq_comm.trans sub_eq_zero.symm))
  have hedge : ∀ x, x ∈ Q.edge ↔ W.cutHeight φ ε x = 0 := fun x => by
    rw [hQ.edge_eq, hside]
    exact ⟨fun h => h.2, fun h => ⟨h.ge, h⟩⟩
  have hsideD : Q.side = {x | δ ≤ Complex.normSq (φ' x - 1)} := by
    rw [hside]
    exact Set.ext fun x => (hle x).symm
  have hG' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => Complex.normSq (φ' x - 1) :=
    Piece.contMDiff_cutGauge hsl
  have hposD : {x | δ < Complex.normSq (φ' x - 1)} = {x | 0 < Q.height x} := Set.ext fun x => by
    constructor
    · intro (h : δ < Complex.normSq (φ' x - 1))
      have hs : x ∈ Q.side := hsideD ▸ h.le
      exact (show 0 ≤ Q.height x from hs).lt_of_ne' fun h0 =>
        h.ne' ((hzero x).2 ((hedge x).1 h0))
    · intro (h : 0 < Q.height x)
      exact (hsideD.le (show x ∈ Q.side from h.le) : δ ≤ Complex.normSq (φ' x - 1)).lt_of_ne
        fun h0 => h.ne' ((hedge x).2 ((hzero x).1 h0.symm))
  refine ⟨⟨hG'.sub contMDiff_const, fun x hx => ?_, ?_⟩, hposD ▸ hQt.spheresBoundBalls,
    fun g hg hgreg hgsign hgS => ?_⟩
  · have hcut : W.cutHeight φ ε x = 0 := (hzero x).1 (sub_eq_zero.1 hx)
    have hx0 : 0 < (φ x).re := by
      by_contra! hc
      have hG : 2 ≤ Complex.normSq (φ x - 1) := by
        rw [normSq_sub_one (hn x)]
        linarith
      have hε : ε < 1 / 2 := by
        show δ / (1 - δ / 4) < 1 / 2
        rw [div_lt_iff₀ (by linarith)]
        linarith
      have : Complex.normSq (φ x - 1) * W.height x = ε := sub_eq_zero.1 hcut
      nlinarith [hh x]
    have hev : (fun y => Complex.normSq (φ' y - 1) - δ) =ᶠ[𝓝 x]
        (fun u => u / (1 + u / 4) - δ) ∘ fun y => Complex.normSq (φ y - 1) * W.height y := by
      filter_upwards [(isOpen_lt continuous_const hre.continuous).mem_nhds hx0] with y hy
      have hG0 := Complex.normSq_nonneg (φ y - 1)
      have hpos : 0 < 4 + Complex.normSq (φ y - 1) * W.height y := by
        nlinarith [hh y]
      have hfac : 0 < 1 - Complex.normSq (φ y - 1) / 4 := by
        rw [normSq_sub_one (hn y)]
        linarith
      simp only [φ', lam, comp_apply, normSq_slide_sub_one (hlam y) (hn y)]
      rw [Real.sq_sqrt (hprod y).le, slideWeight_of_nonneg hy.le,
        show (1 + (φ y).re) / 2 = 1 - Complex.normSq (φ y - 1) / 4 by
          rw [normSq_sub_one (hn y)]; ring, sub_left_inj,
        div_eq_div_iff (by nlinarith [mul_pos hfac hpos]) (by linarith)]
      ring
    rw [hev.mfderiv_eq]
    set u₀ := Complex.normSq (φ x - 1) * W.height x
    have hu₀ : u₀ = ε := sub_eq_zero.1 hcut
    have hden : (1 + u₀ / 4) ≠ 0 := by
      rw [hu₀]
      have : 0 < ε := hQ.1.1
      positivity
    have hF : HasDerivAt (fun u : ℝ => u / (1 + u / 4) - δ) (1 / (1 + u₀ / 4) ^ 2) u₀ :=
      (((hasDerivAt_id u₀).div (((hasDerivAt_id u₀).div_const 4).const_add 1) hden).sub_const
        δ).congr_deriv (by simp; field_simp; ring)
    have hW' := (Piece.contMDiff_cutGauge hφ.contMDiff).mul W.isCompactSide.contMDiff
    intro h0
    have hcomp := hF.hasFDerivAt.hasMFDerivAt.comp x
      ((hW' x).mdifferentiableAt (by simp)).hasMFDerivAt
    have hreg := (hQ.1.2 ε ⟨hQ.1.1, le_rfl⟩).1.regular x hcut
    refine hreg (ContinuousLinearMap.ext fun v => ?_)
    have h3 := ((hW' x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt
    have h4 := ((hasFDerivAt_id u₀).sub_const ε).hasMFDerivAt.comp x h3
    rw [show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (W.cutHeight φ ε) x = _ from h4.mfderiv]
    have h5 := DFunLike.congr_fun (hcomp.mfderiv.symm.trans h0) v
    change mvfderiv (𝓡 3) (fun y => Complex.normSq (φ y - 1) * W.height y) x v *
      (1 / (1 + u₀ / 4) ^ 2) = (0 : ℝ) at h5
    exact (mul_eq_zero.1 h5).resolve_right (by positivity)
  · exact Q.isCompact_side.of_isClosed_subset
      (isClosed_le continuous_const (hG'.continuous.sub continuous_const))
      fun x (hx : 0 ≤ Complex.normSq (φ' x - 1) - δ) =>
        hsideD.ge (show δ ≤ _ by linarith)
  · have hQs : ∀ x ∈ Q.edge, (0 < Q.sign x ↔ (φ' x).im < 0) ∧
        (Q.sign x = 0 ↔ (φ x).im = 0) := fun x hx => by
      have hcs : W.cutSign φ x = -(W.height x * (φ x).im) := by simp [Piece.cutSign, hs]
      obtain ⟨h1, h2⟩ := hQ.2.2.2.1 x hx
      have hpos : 0 < W.height x := by linarith [hh x]
      rw [h1, h2, hcs, slide_im_neg_iff (hlam x) (hn x), neg_pos, neg_eq_zero,
        mul_eq_zero_iff_left hpos.ne']
      exact ⟨⟨fun h => neg_of_mul_neg_right h hpos.le, mul_neg_of_pos_of_neg hpos⟩, Iff.rfl⟩
    have him0 : ∀ x ∈ Q.edge, (φ x).im ≠ 0 := fun x hx h => by
      have hG : Complex.normSq (φ x - 1) * W.height x = ε := sub_eq_zero.1 ((hedge x).1 hx)
      have hz := im_sq_eq (hn x)
      have hpos : 0 < ε := hQ.1.1
      have hε : ε < 1 / 2 := by
        show δ / (1 - δ / 4) < 1 / 2
        rw [div_lt_iff₀ (by linarith)]
        linarith
      rw [h, zero_pow two_ne_zero] at hz
      rcases mul_eq_zero.1 hz.symm with h0 | h0
      · rw [h0, zero_mul] at hG
        exact hpos.ne hG
      · nlinarith [hh x]
    have hgd : ∀ x, x ∈ Q.edge → g x ≠ 0 ∧ (0 < g x ↔ (φ' x).im < 0) := fun x hx =>
      hgsign x ((hzero x).2 ((hedge x).1 hx))
    have hcomp : Q.IsCompetitor g :=
      { contMDiff := hg
        regular := fun x hx h0 => hgreg x (hsideD.le hx) h0
        transverse := fun x hx h0 => absurd h0 (hgd x hx).1
        zero_iff := fun x hx => iff_of_false (hgd x hx).1 fun h0 =>
          him0 x hx ((hQs x hx).2.1 h0)
        pos_iff := fun x hx => (hgd x hx).2.trans (hQs x hx).1.symm
        not_sphere := fun x hx => by
          rw [hsideD] at hx ⊢
          exact hgS x hx }
    obtain ⟨r, -, s, hr, -, hsh, hp, -⟩ := hQ.1.exists_hasEulerChar_cut hφ o
    have hempty : IsEmpty W.rPlus := ⟨fun ⟨x, hx, _⟩ => by linarith [hh x, (hx : W.height x = 0)]⟩
    have hr0 : r = 0 := hr.unique hasEulerChar_of_isEmpty
    have hplus : Q.rPlus = {z | W.cutHeight φ ε z = 0 ∧ 0 ≤ W.cutSign φ z} := by
      rw [hQ.rPlus_eq]
      exact Set.ext fun x => and_congr_left' (hedge x)
    have hshe : W.sheet φ = {x | φ' x = 1} :=
      Set.ext fun x => ⟨fun h => (hone x).2 h.2, fun h => ⟨hW x, (hone x).1 h⟩⟩
    have := hQt.chi_le g hcomp
    rw [hsideD, hplus, hp.eulerCharacteristic_eq, hr0, zero_add, ← hsh.eulerCharacteristic_eq,
      hshe] at this
    exact this

end Canon.Sutured

end
