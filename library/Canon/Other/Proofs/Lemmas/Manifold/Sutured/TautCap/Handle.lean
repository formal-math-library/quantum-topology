import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SliceSurgery.BoxTube
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.TautCap.Band
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.TautCap.Model
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleReparam
import Canon.Other.Proofs.Manifold.LensSpace.Orientation

/-!
# The chart about the handle of the first piece

The meridian discs of the new solid torus, each scaled by the radius of the edge at its angle and
set at an increasing angle in the height, make a chart about the suture in which the first piece is
outside the unit cylinder and the cut of the capped manifold is given by a profile: over the width
divided by the squared distance from one, the inverse of the height profile gives the radius.

## Main definitions

* `Canon.Sutured.radialCap`, `Canon.Sutured.handleChart`, `Canon.Sutured.capDepth`

## Main results

* `Canon.Sutured.IsCappedExterior.mem_image_piece_iff`
* `Canon.Sutured.IsCappedExterior.exists_isHandleChart`
-/

noncomputable section

open Set Metric Function Topology Filter Real
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Sutured

/-- The plane pushed radially into the disc of radius `√2`, fixing the unit circle. -/
def radialCap (p : ℂ) : ℂ := (sqrt 2 / sqrt (1 + ‖p‖ ^ 2)) • p

theorem norm_radialCap_sq (p : ℂ) : ‖radialCap p‖ ^ 2 = 2 * ‖p‖ ^ 2 / (1 + ‖p‖ ^ 2) := by
  rw [radialCap, norm_smul, mul_pow, norm_eq_abs, sq_abs, div_pow, sq_sqrt zero_le_two,
    sq_sqrt (by positivity)]
  ring

theorem norm_radialCap_sq_lt (p : ℂ) : ‖radialCap p‖ ^ 2 < 2 := by
  rw [norm_radialCap_sq, div_lt_iff₀ (by positivity)]
  linarith

theorem one_le_norm_radialCap_sq {p : ℂ} : 1 ≤ ‖radialCap p‖ ^ 2 ↔ 1 ≤ ‖p‖ := by
  rw [norm_radialCap_sq, le_div_iff₀ (by positivity)]
  constructor <;> intro <;> nlinarith [norm_nonneg p]

theorem radialCap_of_norm_eq_one {p : ℂ} (hp : ‖p‖ = 1) : radialCap p = p := by
  rw [radialCap, hp, show (1 : ℝ) + 1 ^ 2 = 2 by norm_num, div_self (by positivity), one_smul]

theorem contDiff_radialCap : ContDiff ℝ ∞ radialCap :=
  (contDiff_const.div ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun p => by positivity)
    fun p => by positivity).smul contDiff_id

theorem inv_sqrt_smul_radialCap (p : ℂ) :
    (sqrt (2 - ‖radialCap p‖ ^ 2))⁻¹ • radialCap p = p := by
  have h : 2 - ‖radialCap p‖ ^ 2 = 2 / (1 + ‖p‖ ^ 2) := by
    rw [norm_radialCap_sq]
    field_simp
    ring
  rw [h, sqrt_div' _ (by positivity), radialCap, smul_smul, inv_mul_cancel₀ (by positivity),
    one_smul]

theorem radialCap_inv_sqrt_smul {q : ℂ} (hq : ‖q‖ ^ 2 < 2) :
    radialCap ((sqrt (2 - ‖q‖ ^ 2))⁻¹ • q) = q := by
  have h0 : 0 < 2 - ‖q‖ ^ 2 := by linarith
  have h : 1 + ‖(sqrt (2 - ‖q‖ ^ 2))⁻¹ • q‖ ^ 2 = 2 / (2 - ‖q‖ ^ 2) := by
    rw [norm_smul, mul_pow, norm_eq_abs, sq_abs, inv_pow, sq_sqrt h0.le]
    field_simp
    ring
  rw [radialCap, h, sqrt_div zero_le_two, smul_smul,
    div_div_cancel₀ (by positivity), mul_inv_cancel₀ (sqrt_pos.2 h0).ne', one_smul]

/-! ### The profile -/

/-- The squared radius, in the radius of the edge, of the cut at the angle where the width over
the squared distance from one is `y`. -/
def capDepth (y : ℝ) : ℝ := (capInverse y + 1) / (1 + y)

theorem capDepth_le_one {y : ℝ} (hy : 0 < y) : capDepth y ≤ 1 :=
  (div_le_one (by positivity)).2 (by linarith [capInverse_le hy])

theorem capDepth_eq_one_iff {y : ℝ} (hy : 0 < y) : capDepth y = 1 ↔ 1 / 2 ≤ y := by
  rw [capDepth, div_eq_one_iff_eq (by positivity)]
  exact ⟨fun h => not_lt.1 fun h' => by linarith [capInverse_lt hy h'],
    fun h => by linarith [capInverse_of_half_le h]⟩

theorem capDepth_neg {y : ℝ} (hy : 0 < y) (h : y < 1 / 4) : capDepth y < 0 :=
  have hlt := strictMonoOn_capInverse hy (show (0 : ℝ) < 1 / 4 by norm_num) h
  div_neg_of_neg_of_pos (by linarith [capInverse_quarter_le]) (by positivity)

theorem exists_hasDerivAt_capDepth {y : ℝ} (hy : 0 < y) (h : y < 1 / 2) :
    ∃ d > 0, HasDerivAt capDepth d y := by
  have hd := ((((contDiffAt_capInverse hy.ne').differentiableAt (by simp)).hasDerivAt.add_const
    1).div ((hasDerivAt_id' y).const_add 1) (by positivity))
  refine ⟨_, div_pos ?_ (by positivity), hd⟩
  nlinarith [one_le_deriv_capInverse hy, capInverse_lt hy h]

theorem capDepth_le_norm_radialCap_sq_iff {y : ℝ} (hy : 0 < y) (p : ℂ) :
    (capDepth y ≤ ‖radialCap p‖ ^ 2 ↔
        0 ≤ ‖p‖ ^ 2 - 1 + (1 - capDepth y / (2 - capDepth y))) ∧
      (capDepth y = ‖radialCap p‖ ^ 2 ↔
        ‖p‖ ^ 2 - 1 + (1 - capDepth y / (2 - capDepth y)) = 0) := by
  have h2 : 0 < 2 - capDepth y := by linarith [capDepth_le_one hy]
  have e : ‖p‖ ^ 2 - 1 + (1 - capDepth y / (2 - capDepth y)) =
      (‖p‖ ^ 2 * (2 - capDepth y) - capDepth y) / (2 - capDepth y) := by
    field_simp
    ring
  rw [e, le_div_iff₀ h2, div_eq_zero_iff, or_iff_left h2.ne', norm_radialCap_sq,
    le_div_iff₀ (by positivity), eq_div_iff (by positivity)]
  constructor <;> constructor <;> intro <;> linarith

/-- An increasing function with given values at zero and at the ends, whose values at one and at
minus one are on either side of a given middle. -/
theorem exists_angleMap {A b c : ℝ} (hAb : A < b) (hbc : b < c) (hcπ : c < π) :
    ∃ Θ : ℝ → ℝ, ContDiff ℝ ∞ Θ ∧ (∀ t, 0 < deriv Θ t) ∧ Surjective Θ ∧ Θ 0 = c ∧
      Θ (-2) = A ∧ Θ 2 = 2 * π - A ∧ b < Θ (-1) ∧ π < Θ 1 ∧ Θ 1 < 2 * π - b := by
  set m := (c - b) / 3
  set k : ℝ → ℝ := fun t => expNegInvGlue t / expNegInvGlue 1
  have hg1 : 0 < expNegInvGlue 1 := expNegInvGlue.pos_of_pos one_pos
  set R : ℝ → ℝ := fun t =>
    (π - c) * smoothTransition t + (π - A - 2 * m) * k (t - 1) - (c - A - 2 * m) * k (-t - 1)
  have hm : 0 < m := by
    have : 0 < c - b := sub_pos.2 hbc
    positivity
  have hk : Monotone k := fun s t h => div_le_div_of_nonneg_right (expNegInvGlue.monotone h) hg1.le
  have hS : Monotone smoothTransition := by
    intro s t h
    unfold smoothTransition
    rw [div_le_div_iff₀ (smoothTransition.pos_denom s) (smoothTransition.pos_denom t)]
    nlinarith [mul_le_mul (expNegInvGlue.monotone h)
      (expNegInvGlue.monotone (show 1 - t ≤ 1 - s by linarith)) (expNegInvGlue.nonneg _)
      (expNegInvGlue.nonneg _)]
  have hR : Monotone R := fun s t h => by
    have := mul_le_mul_of_nonneg_left (hS h) (show 0 ≤ π - c by linarith)
    have := mul_le_mul_of_nonneg_left (hk (show s - 1 ≤ t - 1 by linarith))
      (show 0 ≤ π - A - 2 * m by simp only [m]; linarith)
    have := mul_le_mul_of_nonneg_left (hk (show -t - 1 ≤ -s - 1 by linarith))
      (show 0 ≤ c - A - 2 * m by simp only [m]; linarith)
    simp only [R]
    linarith
  have hk0 : ∀ t ≤ 0, k t = 0 := fun t ht => by simp [k, expNegInvGlue.zero_of_nonpos ht]
  have hk1 : k 1 = 1 := div_self hg1.ne'
  have hRd : ContDiff ℝ ∞ R :=
    ((contDiff_const.mul smoothTransition.contDiff).add (contDiff_const.mul
      ((expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).div_const _))).sub
      (contDiff_const.mul
        ((expNegInvGlue.contDiff.comp (contDiff_id.neg.sub contDiff_const)).div_const _))
  have hR0 : R 0 = 0 := by simp [R, hk0]
  set Θ : ℝ → ℝ := fun t => c + m * t + R t
  have hΘd : ContDiff ℝ ∞ Θ := (contDiff_const.add (contDiff_const.mul contDiff_id)).add hRd
  refine ⟨Θ, hΘd, fun t => ?_, hΘd.continuous.surjective ?_ ?_, by simp [Θ, hR0], ?_, ?_, ?_, ?_,
    ?_⟩
  · have := ((((hasDerivAt_id' t).const_mul m).const_add c).add
      ((hRd.differentiable (by simp) t).hasDerivAt)).deriv
    rw [show Θ = (fun t => c + m * t) + R from rfl, this, mul_one]
    exact add_pos_of_pos_of_nonneg hm hR.deriv_nonneg
  · refine tendsto_atTop_mono' atTop ?_
      (tendsto_atTop_add_const_left _ c (tendsto_id.const_mul_atTop hm))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have := hR0 ▸ hR ht
    simp only [Θ, id_eq]
    linarith
  · refine tendsto_atBot_mono' atBot ?_
      (tendsto_atBot_add_const_left _ c (tendsto_id.const_mul_atBot hm))
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    have := hR0 ▸ hR ht
    simp only [Θ, id_eq]
    linarith
  · simp only [Θ, R, smoothTransition.zero_of_nonpos (show (-2 : ℝ) ≤ 0 by norm_num),
      hk0 (-2 - 1) (by norm_num), show (-(-2) - 1 : ℝ) = 1 by norm_num, hk1]
    ring
  · simp only [Θ, R, smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 by norm_num),
      hk0 (-2 - 1) (by norm_num), show (2 - 1 : ℝ) = 1 by norm_num, hk1]
    ring
  · simp only [Θ, R, smoothTransition.zero_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num),
      hk0 (-1 - 1) (by norm_num), hk0 (-(-1) - 1) (by norm_num), m]
    linarith
  · simp only [Θ, R, smoothTransition.one_of_one_le le_rfl, hk0 (-1 - 1) (by norm_num),
      hk0 (1 - 1) (by norm_num)]
    linarith
  · simp only [Θ, R, smoothTransition.one_of_one_le le_rfl, hk0 (-1 - 1) (by norm_num),
      hk0 (1 - 1) (by norm_num), m]
    linarith

/-! ### The chart -/

variable {M : Type} [TopologicalSpace M]

/-- The meridian disc at an angle, scaled by the radius of the edge there. -/
def handleChart (σ : Circle × ℂ → M) (ε : ℝ) (p : ℂ × ℝ) : M :=
  σ (Circle.exp p.2, edgeRadius ε p.2 • radialCap p.1)

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {σ : Circle × ℂ → M}

omit [IsManifold (𝓡 3) ∞ M] in
theorem isLocalDiffeomorphAt_handleChart
    (hσ : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ σ) {ε : ℝ} (hε : 0 < ε) {p : ℂ × ℝ}
    (hp : p.2 ∈ Ioo 0 (2 * π)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (handleChart σ ε) p := by
  set F : ℂ × ℝ → ℝ × ℂ := fun q => (q.2, edgeRadius ε q.2 • radialCap q.1)
  set G : ℝ × ℂ → ℂ × ℝ := fun q =>
    ((sqrt (2 - ‖(edgeRadius ε q.1)⁻¹ • q.2‖ ^ 2))⁻¹ • (edgeRadius ε q.1)⁻¹ • q.2, q.1)
  have hnear : ∀ᶠ q in 𝓝 p, q.2 ∈ Ioo 0 (2 * π) :=
    continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds hp)
  have hF : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ F q := hnear.mono fun q hq =>
    contDiffAt_snd.prodMk (((contDiffAt_edgeRadius hε hq).comp q contDiffAt_snd).smul
      (contDiff_radialCap.contDiffAt.comp q contDiffAt_fst))
  have hinv : ∀ q : ℂ × ℝ, q.2 ∈ Ioo 0 (2 * π) →
      (edgeRadius ε (F q).1)⁻¹ • (F q).2 = radialCap q.1 := fun q hq => by
    simp only [F]
    rw [smul_smul, inv_mul_cancel₀ (zero_lt_one.trans (one_lt_edgeRadius hε hq)).ne', one_smul]
  have hG : ∀ᶠ z in 𝓝 (F p), ContDiffAt ℝ ∞ G z := by
    have h1 : ∀ᶠ z : ℝ × ℂ in 𝓝 (F p), z.1 ∈ Ioo 0 (2 * π) :=
      continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds hp)
    have hc : ∀ z : ℝ × ℂ, z.1 ∈ Ioo 0 (2 * π) →
        ContDiffAt ℝ ∞ (fun z : ℝ × ℂ => (edgeRadius ε z.1)⁻¹ • z.2) z := fun z hz =>
      (((contDiffAt_edgeRadius hε hz).comp z contDiffAt_fst).inv
        (zero_lt_one.trans (one_lt_edgeRadius hε hz)).ne').smul contDiffAt_snd
    have h2 : ∀ᶠ z : ℝ × ℂ in 𝓝 (F p), ‖(edgeRadius ε z.1)⁻¹ • z.2‖ ^ 2 < 2 :=
      ((hc _ hp).continuousAt.norm.pow 2).eventually (eventually_lt_nhds (by
        show ‖_‖ ^ 2 < 2
        rw [hinv p hp]
        exact norm_radialCap_sq_lt p.1))
    filter_upwards [h1, h2] with z hz hz2
    exact ((((contDiffAt_const.sub ((hc z hz).norm_sq ℝ)).sqrt (sub_pos.2 hz2).ne').inv
      (sqrt_pos.2 (sub_pos.2 hz2)).ne').smul (hc z hz)).prodMk contDiffAt_fst
  have hGF : G ∘ F =ᶠ[𝓝 p] id := hnear.mono fun q hq => by
    refine Prod.ext ?_ rfl
    show (sqrt (2 - ‖(edgeRadius ε (F q).1)⁻¹ • (F q).2‖ ^ 2))⁻¹ •
      (edgeRadius ε (F q).1)⁻¹ • (F q).2 = q.1
    rw [hinv q hq, inv_sqrt_smul_radialCap]
  have h1 := isLocalDiffeomorphAt_of_leftInverse
    (by simp [Complex.finrank_real_complex]) hF hG hGF
  have hcov : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ SolidTorus.cover (F p) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact IsLocalDiffeomorphAt.prodMap (TQFT.isLocalDiffeomorph_circleExp _)
      ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph _)
  exact (h1.comp (K := (𝓡 1).prod 𝓘(ℝ, ℂ)) (P := Circle × ℂ) hcov).comp
    (K := 𝓡 3) (P := M) (hσ _)

namespace IsCappedExterior

variable {K : Knot} {F : SeifertSurface K.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E P : Piece SphereThree} {φ : SphereThree → ℂ} {o : ManifoldOrientation (𝓡 3) M}
  {ψ : SphereThree → M} {Φ : M → ℂ} {H : M → ℝ}
  (hC : IsCappedExterior F τ E φ o σ ψ Φ H) {ε : ℝ} (hε : 0 < ε)
  (hP : P.height = E.cutHeight φ ε)
include hC hε hP

/-- The first piece is where squared distance times height is at least the width. -/
theorem mem_image_piece_iff (y : M) :
    y ∈ ψ '' P.side ↔ ε ≤ Complex.normSq (Φ y - 1) * H y := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h : 0 ≤ E.cutHeight φ ε x := (congrFun hP x).symm ▸ (show 0 ≤ P.height x from hx)
    have hE : x ∈ E.side := le_of_lt (show 0 < E.height x from (E.cutHeight_nonneg_subset hε h).1)
    rw [hC.map_image x hE, hC.height_image x hE]
    exact sub_nonneg.1 h
  · intro hy
    have hH : 0 < H y :=
      pos_of_mul_pos_right (hε.trans_le hy) (Complex.normSq_nonneg _)
    rcases hC.mem_or y with ⟨x, hx, rfl⟩ | ⟨⟨u, v⟩, hv, rfl⟩
    · rw [hC.map_image x hx, hC.height_image x hx] at hy
      exact ⟨x, show 0 ≤ P.height x by rw [hP]; exact sub_nonneg.2 hy, rfl⟩
    · rw [hC.height_newTube u v (by linarith [show ‖v‖ < 1 from hv])] at hH
      nlinarith [norm_nonneg v, show ‖v‖ < 1 from hv]

omit hP in
theorem map_bandPoint (z : Circle) {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * π)) :
    ψ (bandPoint τ ε (z, θ)) = σ (Circle.exp θ, (edgeRadius ε θ : ℂ) * z) := by
  have hr := zero_lt_one.trans (one_lt_edgeRadius hε hθ)
  refine (hC.gluing.gluing () z _ (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne')
    (Circle.coe_ne_zero _))).trans (congrArg σ (Prod.ext ?_ ?_))
  · show Circle.exp ((edgeRadius ε θ : ℂ) * Circle.exp θ).arg = Circle.exp θ
    rw [Complex.arg_real_mul _ hr]
    exact Circle.exp_arg _
  · show (‖(edgeRadius ε θ : ℂ) * Circle.exp θ‖ : ℂ) * z = _
    rw [norm_edgeRadius_mul_exp hε hθ]

omit hP in
theorem map_handleChart {p : ℂ × ℝ} (hθ : p.2 ∈ Ioo 0 (2 * π))
    (h : ε < 2 - 2 * cos p.2) :
    Φ (handleChart σ ε p) = Circle.exp p.2 ∧
      H (handleChart σ ε p) =
        (1 + ε / (2 - 2 * cos p.2)) * ‖radialCap p.1‖ ^ 2 - 1 := by
  have hy1 : ε / (2 - 2 * cos p.2) < 1 := (div_lt_one (two_sub_cos_pos hθ)).2 h
  have hy0 : 0 < ε / (2 - 2 * cos p.2) := div_pos hε (two_sub_cos_pos hθ)
  have hsq : ‖edgeRadius ε p.2 • radialCap p.1‖ ^ 2 =
      (1 + ε / (2 - 2 * cos p.2)) * ‖radialCap p.1‖ ^ 2 := by
    rw [norm_smul, mul_pow, norm_eq_abs, sq_abs, edgeRadius_sq hε hθ]
  have hlt : ‖edgeRadius ε p.2 • radialCap p.1‖ < 2 := by
    nlinarith [norm_radialCap_sq_lt p.1, norm_nonneg (edgeRadius ε p.2 • radialCap p.1)]
  refine ⟨hC.map_newTube _ _ hlt, ?_⟩
  rw [handleChart, hC.height_newTube _ _ hlt, hsq]

/-- A chart about the suture in which the first piece is outside the unit cylinder and the cut of
the capped manifold is given by a profile. It covers what the cut adds to the first piece. -/
theorem exists_isHandleChart (hε' : ε < 1 / 300)
    (hsg : ∀ x ∈ P.edge, (0 < P.sign x ↔ 0 < E.cutSign φ x) ∧
      (P.sign x = 0 ↔ E.cutSign φ x = 0))
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 π) (h4 : 4 * ε < 2 - 2 * cos θ₀)
    (hs₀ : 2 * (2 - 2 * cos θ₀) - ε / (2 - 2 * cos θ₀) * sin θ₀ = 0) {Q : Piece M}
    (hQs : Q.side = {y | ε ≤ Complex.normSq (Φ y - 1) * capProfile (H y)})
    (hQe : Q.edge = {y | Complex.normSq (Φ y - 1) * capProfile (H y) = ε})
    (hQsg : ∀ y ∈ Q.edge, (0 < Q.sign y ↔ (Φ y).im < 0) ∧ (Q.sign y < 0 ↔ 0 < (Φ y).im)) :
    ∃ (e : ℂ × ℝ → M) (T : ℝ → ℝ),
      (∀ x, connectedComponentIn P.filled x = (range fun z => bandPoint τ ε (z, θ₀)) →
        IsHandleChart ψ (fun s => σ (Circle.exp (2 * π * s), 0)) P Q x e T) ∧
      ∀ y, ε ≤ Complex.normSq (Φ y - 1) * capProfile (H y) →
        Complex.normSq (Φ y - 1) * H y < ε → y ∈ e '' handleBox := by
  have hθ2 : θ₀ ∈ Ioo 0 (2 * π) := ⟨hθ₀.1, by linarith [hθ₀.2, pi_pos]⟩
  set A := edgeAngle ε (3 / 4)
  set a := edgeAngle ε (1 / 2)
  set b := edgeAngle ε (1 / 4)
  have hA0 : 0 < A := edgeAngle_pos hε (by norm_num)
  have hAa : A < a := edgeAngle_strictAnti hε (by norm_num) (by linarith) (by norm_num)
  have hab : a < b := edgeAngle_strictAnti hε (by norm_num) (by linarith) (by norm_num)
  have hbθ : b < θ₀ := ((lt_mul_iff_mem_edgeAngle hε (by norm_num) (by linarith)
    ⟨hθ₀.1.le, hθ2.2.le⟩).1 (by linarith)).1
  obtain ⟨Θ, hΘd, hΘ', hsurj, hΘ0, hΘn2, hΘ2, hΘn1, hΘ1, hΘ1'⟩ :=
    exists_angleMap (hAa.trans hab) hbθ hθ₀.2
  have hmono : StrictMono Θ := strictMono_of_deriv_pos hΘ'
  let Θe : ℝ ≃ₜ ℝ := (hmono.orderIsoOfSurjective Θ hsurj).toHomeomorph
  have hrange : ∀ t ∈ Ioo (-2 : ℝ) 2, Θ t ∈ Ioo A (2 * π - A) := fun t ht =>
    ⟨hΘn2 ▸ hmono ht.1, hΘ2 ▸ hmono ht.2⟩
  have hI : ∀ t ∈ Ioo (-2 : ℝ) 2, Θ t ∈ Ioo 0 (2 * π) ∧ ε < 2 - 2 * cos (Θ t) := fun t ht => by
    obtain ⟨l, u⟩ := hrange t ht
    have := (lt_mul_iff_mem_edgeAngle hε (by norm_num) (by linarith)
      ⟨by linarith, by linarith⟩).2 (show Θ t ∈ Ioo A (2 * π - A) from ⟨l, u⟩)
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  set Y : ℝ → ℝ := fun θ => ε / (2 - 2 * cos θ)
  have hY : ∀ θ ∈ Ioo 0 (2 * π), 0 < Y θ := fun θ hθ => div_pos hε (two_sub_cos_pos hθ)
  have hYlt : ∀ {x θ : ℝ}, 1 / 4 ≤ x → θ ∈ Ioo 0 (2 * π) →
      (Y θ < x ↔ θ ∈ Ioo (edgeAngle ε x) (2 * π - edgeAngle ε x)) := fun hx hθ => by
    simp only [Y]
    rw [div_lt_iff₀ (two_sub_cos_pos hθ), mul_comm]
    exact lt_mul_iff_mem_edgeAngle hε (by linarith) (by linarith) ⟨hθ.1.le, hθ.2.le⟩
  set T : ℝ → ℝ := fun t => 1 - capDepth (Y (Θ t)) / (2 - capDepth (Y (Θ t)))
  have hd2 : ∀ t ∈ Ioo (-2 : ℝ) 2, 0 < 2 - capDepth (Y (Θ t)) := fun t ht => by
    linarith [capDepth_le_one (hY _ (hI t ht).1)]
  have hprof : IsHandleProfile T := by
    refine ⟨fun t ht => ContDiffAt.contDiffWithinAt ?_, fun t ht => ?_, fun t ht => ?_,
      fun t ht h1 hpos => ?_, ?_⟩
    · have hY0 := hY _ (hI t ht).1
      have hYd : ContDiffAt ℝ ∞ (fun t => Y (Θ t)) t := contDiffAt_const.div
        (contDiffAt_const.sub (contDiffAt_const.mul
          (contDiff_cos.contDiffAt.comp t hΘd.contDiffAt))) (two_sub_cos_pos (hI t ht).1).ne'
      have hq : ContDiffAt ℝ ∞ (fun t => (capInverse (Y (Θ t)) + 1) / (1 + Y (Θ t))) t :=
        (((contDiffAt_capInverse hY0.ne').comp t hYd).add contDiffAt_const).div
          (contDiffAt_const.add hYd) (show (1 : ℝ) + Y (Θ t) ≠ 0 by positivity)
      exact contDiffAt_const.sub (hq.div (contDiffAt_const.sub hq) (hd2 t ht).ne')
    · have ht2 : t ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hlt := (hYlt le_rfl (hI t ht2).1).2
        ⟨hΘn1.trans_le (hmono.monotone ht.1), (hmono.monotone ht.2).trans_lt hΘ1'⟩
      have := div_neg_of_neg_of_pos (capDepth_neg (hY _ (hI t ht2).1) hlt) (hd2 t ht2)
      simp only [T]
      linarith
    · rw [sub_nonneg, div_le_one (hd2 t ht)]
      linarith [capDepth_le_one (hY _ (hI t ht).1)]
    · obtain ⟨hθ, -⟩ := hI t ht
      have hlt : Y (Θ t) < 1 / 2 := not_le.1 fun h => by
        simp only [T, (capDepth_eq_one_iff (hY _ hθ)).2 h] at hpos
        norm_num at hpos
      obtain ⟨d, hd, hdd⟩ := exists_hasDerivAt_capDepth (hY _ hθ) hlt
      have hYd : HasDerivAt Y (-(ε * (2 * sin (Θ t))) / (2 - 2 * cos (Θ t)) ^ 2) (Θ t) :=
        ((hasDerivAt_const _ ε).div (((hasDerivAt_cos _).const_mul 2).const_sub 2)
          (two_sub_cos_pos hθ).ne').congr_deriv (by ring)
      have hq := hdd.comp t (hYd.comp t (hΘd.differentiable (by simp) t).hasDerivAt)
      have hT : HasDerivAt T _ t := (hq.div (hq.const_sub 2) (hd2 t ht).ne').const_sub 1
      rw [hT.deriv]
      simp only [comp_apply]
      rw [show ∀ q k : ℝ, -((k * (2 - q) - q * -k) / (2 - q) ^ 2) = -(2 * k / (2 - q) ^ 2) from
        fun q k => by ring]
      have hC' : 0 < ε * 2 / (2 - 2 * cos (Θ t)) ^ 2 *
          (2 * d * deriv Θ t / (2 - capDepth (Y (Θ t))) ^ 2) := by
        have := hΘ' t
        have := two_sub_cos_pos hθ
        have := hd2 t ht
        positivity
      have key : t * sin (Θ t) < 0 := by
        rcases le_or_gt 0 t with ht0 | ht0
        · rw [abs_of_nonneg ht0] at h1
          have hgt : π < Θ t := hΘ1.trans_le (hmono.monotone h1)
          have hs := sin_pos_of_pos_of_lt_pi (x := Θ t - π) (by linarith) (by linarith [hθ.2])
          rw [sin_sub_pi] at hs
          nlinarith
        · rw [abs_of_neg ht0] at h1
          have hle : Θ t ≤ Θ (-1) := hmono.monotone (by linarith)
          have hlt : Θ (-1) < π := (hmono (show (-1 : ℝ) < 0 by norm_num)).trans_le
            (hΘ0.le.trans hθ₀.2.le)
          exact mul_neg_of_neg_of_pos ht0
            (sin_pos_of_pos_of_lt_pi hθ.1 (hle.trans_lt hlt))
      refine lt_of_eq_of_lt ?_ (mul_neg_of_pos_of_neg hC' key)
      simp only [div_eq_mul_inv]
      ring
    · obtain ⟨l, hl, hle⟩ := intermediate_value_Ioo (show (-2 : ℝ) ≤ -1 by norm_num)
        hΘd.continuous.continuousOn (show a ∈ Ioo (Θ (-2)) (Θ (-1)) from
          ⟨hΘn2.symm ▸ hAa, hab.trans hΘn1⟩)
      have hu' : 2 * π - a ∈ Ioo (Θ 1) (Θ 2) := ⟨by linarith, by linarith⟩
      obtain ⟨u, hu, hue⟩ := intermediate_value_Ioo (show (1 : ℝ) ≤ 2 by norm_num)
        hΘd.continuous.continuousOn hu'
      refine ⟨l, hl, u, hu, fun t ht => ?_⟩
      have hY0 := hY _ (hI t ht).1
      have h2 := hd2 t ht
      rw [show T t = 0 ↔ capDepth (Y (Θ t)) = 1 by
          simp only [T, sub_eq_zero, eq_div_iff h2.ne']
          constructor <;> intro <;> linarith,
        capDepth_eq_one_iff hY0, ← not_lt, hYlt (by norm_num) (hI t ht).1, ← hmono.le_iff_le,
        ← hmono.le_iff_le (a := u), hle, hue, mem_Ioo, not_and_or, not_lt, not_lt]
  set e : ℂ × ℝ → M := fun p => handleChart σ ε (p.1, Θ p.2)
  have hσ := hC.gluing.newTube_isLocalDiffeomorph ()
  have hi : Injective σ := (hC.gluing.newTube_isOpenEmbedding ()).injective
  have hl : IsLocalDiffeomorphOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e handleBox := fun ⟨p, hp⟩ => by
    have hΛ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞
        (fun q : ℂ × ℝ => (q.1, Θ q.2)) p := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      refine IsLocalDiffeomorphAt.prodMap
        ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph _)
        (isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
          hΘd.contMDiff.contMDiffOn (mem_univ _) ?_)
      rw [mfderiv_eq_fderiv, ← toSpanSingleton_deriv]
      refine ⟨fun (v w : ℝ) h => ?_, fun (w : ℝ) => ⟨(w / deriv Θ p.2 : ℝ), ?_⟩⟩
      · change v • deriv Θ p.2 = w • deriv Θ p.2 at h
        exact smul_left_injective ℝ (hΘ' p.2).ne' h
      · show (w / deriv Θ p.2 : ℝ) • deriv Θ p.2 = w
        exact div_mul_cancel₀ w (hΘ' p.2).ne'
    exact hΛ.comp (K := 𝓡 3) (P := M)
      (isLocalDiffeomorphAt_handleChart hσ hε (hI p.2 hp.2).1)
  have hinj : InjOn e handleBox := fun p hp q hq h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hi h)
    have ha := (hI p.2 hp.2).1
    have hb := (hI q.2 hq.2).1
    have ht : p.2 = q.2 := hmono.injective (Circle.exp_injOn_Ico (a := 0) (b := 2 * π) (by simp)
      ⟨ha.1.le, ha.2⟩ ⟨hb.1.le, hb.2⟩ h1)
    simp only [ht] at h2
    have h3 : radialCap p.1 = radialCap q.1 :=
      (smul_right_injective ℂ (zero_lt_one.trans (one_lt_edgeRadius hε hb)).ne') h2
    exact Prod.ext (by rw [← inv_sqrt_smul_radialCap p.1, h3, inv_sqrt_smul_radialCap]) ht
  have hopen : IsOpen handleBox := isOpen_ball.prod isOpen_Ioo
  have hzero : ∀ t, e (0, t) = σ (Circle.exp (Θ t), 0) := fun t => by
    simp [e, handleChart, radialCap]
  have hmodel : ∀ p ∈ handleBox, (e p ∈ Q.side ↔ 0 ≤ handleHeight T p) ∧
      (handleHeight T p = 0 → e p ∈ Q.edge) := fun p hp => by
    obtain ⟨hθ, hεG⟩ := hI p.2 hp.2
    obtain ⟨hA', hH⟩ := hC.map_handleChart hε (p := (p.1, Θ p.2)) hθ hεG
    have hY0 := hY _ hθ
    obtain ⟨hle, heq⟩ := capDepth_le_norm_radialCap_sq_iff hY0 p.1
    refine ⟨?_, fun h0 => ?_⟩
    · rw [hQs, mem_ofPred_eq, hA', hH, normSq_exp_sub_one, mul_comm,
        ← div_le_iff₀ (two_sub_cos_pos hθ), ← capInverse_le_iff hY0, le_sub_iff_add_le,
        mul_comm (1 + _) _, ← div_le_iff₀ (show (0 : ℝ) < 1 + Y (Θ p.2) by positivity)]
      exact hle
    · have h1 := heq.2 h0
      rw [capDepth, div_eq_iff (show (1 : ℝ) + Y (Θ p.2) ≠ 0 by positivity)] at h1
      have h3 : capInverse (Y (Θ p.2)) = (1 + Y (Θ p.2)) * ‖radialCap p.1‖ ^ 2 - 1 := by linarith
      rw [hQe, mem_ofPred_eq, hA', hH, normSq_exp_sub_one, ← (capInverse_eq_iff hY0).1 h3]
      exact mul_div_cancel₀ _ (two_sub_cos_pos hθ).ne'
  refine ⟨e, T, fun x hx => {
    contMDiffOn := hl.contMDiffOn
    isOpenEmbedding := IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuousOn_iff_continuous_domRestrict.1 hl.contMDiffOn.continuousOn) hinj.injective
      (isOpenMap_iff_nhds_le.2 fun p => le_of_eq (by
        rw [show handleBox.domRestrict e = e ∘ Subtype.val from rfl, ← Filter.map_map,
          hopen.isOpenEmbedding_subtypeVal.map_nhds_eq, hl.isLocalHomeomorphOn.map_nhds_eq p.2]
        rfl))
    bijective := fun p hp => by
      rw [← (hl ⟨p, hp⟩).mfderivToContinuousLinearEquiv_coe (by simp)]
      exact (ContinuousLinearEquiv.bijective _)
    circle := ?_
    mem_side := fun p hp => ?_
    sign_edge := fun p hp y hy he => ?_
    axis := fun t _ => ⟨Θ t / (2 * π), by
      simp only [hzero, mul_div_cancel₀ (Θ t) two_pi_pos.ne']⟩
    core := fun s hs => ?_
    isHandleProfile := hprof
    mem_filling := fun p hp => (hmodel p hp).1
    sign_cap := fun p hp hz h0 => ?_ }, fun y hy hlt => ?_⟩
  · rw [hx, ← range_comp]
    ext y
    constructor
    · rintro ⟨⟨p, t⟩, ⟨hp, rfl⟩, rfl⟩
      obtain ⟨z, rfl⟩ : ∃ z : Circle, (z : ℂ) = p :=
        ⟨⟨p, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 hp)⟩, rfl⟩
      refine ⟨z, ?_⟩
      simp only [comp_apply, e]
      rw [hC.map_bandPoint hε _ hθ2, handleChart, hΘ0,
        radialCap_of_norm_eq_one (Circle.norm_coe z), Complex.real_smul]
    · rintro ⟨z, rfl⟩
      refine ⟨((z : ℂ), 0), ⟨mem_sphere_zero_iff_norm.2 (Circle.norm_coe z), rfl⟩, ?_⟩
      simp only [comp_apply, e]
      rw [hC.map_bandPoint hε _ hθ2, handleChart, hΘ0,
        radialCap_of_norm_eq_one (Circle.norm_coe z), Complex.real_smul]
  · obtain ⟨hθ, hεG⟩ := hI p.2 hp.2
    obtain ⟨hA', hH⟩ := hC.map_handleChart hε (p := (p.1, Θ p.2)) hθ hεG
    have hG := two_sub_cos_pos hθ
    rw [hC.mem_image_piece_iff hε hP, hA', hH, normSq_exp_sub_one, ← one_le_norm_radialCap_sq,
      show ∀ q : ℝ, (2 - 2 * cos (Θ p.2)) * ((1 + ε / (2 - 2 * cos (Θ p.2))) * q - 1) =
          (2 - 2 * cos (Θ p.2) + ε) * q - (2 - 2 * cos (Θ p.2)) from fun q => by
        rw [mul_sub, ← mul_assoc, mul_add, mul_div_cancel₀ _ hG.ne', mul_one]]
    constructor <;> intro <;> nlinarith
  · obtain ⟨hθ, hεG⟩ := hI p.2 hp.2
    obtain ⟨hA', hH⟩ := hC.map_handleChart hε (p := (p.1, Θ p.2)) hθ hεG
    have he' : Piece.cutGauge φ y * E.height y = ε :=
      sub_eq_zero.1 ((congrFun hP y).symm.trans (show P.height y = 0 from hy))
    have hpos : 0 < E.height y := pos_of_mul_pos_right (he' ▸ hε) (Complex.normSq_nonneg _)
    rw [Piece.cutGauge, ← hC.map_image y hpos.le, he, hA', normSq_exp_sub_one] at he'
    rw [(hsg y hy).1, (hsg y hy).2, hC.exterior.cutSign_eq, ← hC.map_image y hpos.le, he, hA',
      normSq_exp_sub_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    have h := pos_iff_angle_lt hε hε' hθ hθ2 (hY _ hθ2) he'
      (mul_div_cancel₀ _ (two_sub_cos_pos hθ2).ne') hs₀
    rw [h.1, h.2, ← hΘ0]
    exact ⟨hmono.lt_iff_lt, hmono.injective.eq_iff⟩
  · obtain ⟨p, hp, hpe⟩ := hs
    have h1 : Circle.exp (Θ p.2) = Circle.exp (2 * π * s) := congrArg Prod.fst (hi hpe)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    set f : ℝ → ℝ := fun r => Θe.symm (2 * π * r + m * (2 * π))
    have hf : ∀ r, Θ (f r) = 2 * π * r + m * (2 * π) := fun r => Θe.apply_symm_apply _
    have hfs : f s = p.2 := hmono.injective ((hf s).trans hm.symm)
    refine ⟨f ⁻¹' Ioo (-1) 1, (Θe.symm.continuous.comp (by fun_prop)).continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (show f s ∈ Ioo (-1 : ℝ) 1 from hfs ▸ hp.2)), f,
      fun r _ r' _ hr => hmono.lt_iff_lt.1 (by rw [hf, hf]; nlinarith [two_pi_pos]),
      fun r hr => ⟨hr, ?_⟩⟩
    rw [hzero, hf]
    exact congrArg σ (Prod.ext (Circle.exp_eq_exp.2 ⟨-m, by push_cast; ring⟩) rfl)
  · obtain ⟨hθ, hεG⟩ := hI p.2 hp.2
    obtain ⟨hA', -⟩ := hC.map_handleChart hε (p := (p.1, Θ p.2)) hθ hεG
    have hedge := (hmodel p hp).2 h0
    obtain ⟨hp', hn'⟩ := hQsg _ hedge
    rw [hA', Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at hp' hn'
    have hout : ¬ p.2 ∈ Icc (-1 : ℝ) 1 := fun h => by
      have := hprof.one_lt _ h
      simp only [handleHeight] at h0
      nlinarith [norm_nonneg p.1]
    rw [mem_Icc, not_and_or, not_le, not_le] at hout
    rcases hout with h | h
    · have hlt : Θ p.2 < π := (hmono (show p.2 < 0 by linarith)).trans_le (hΘ0.le.trans hθ₀.2.le)
      have hs := sin_pos_of_pos_of_lt_pi hθ.1 hlt
      exact ⟨iff_of_false (fun h' => hs.not_gt (hp'.1 h')) (by linarith), (hn'.2 hs).ne⟩
    · have hgt : π < Θ p.2 := hΘ1.trans (hmono h)
      have hs := sin_pos_of_pos_of_lt_pi (x := Θ p.2 - π) (by linarith) (by linarith [hθ.2])
      rw [sin_sub_pi] at hs
      exact ⟨iff_of_true (hp'.2 (by linarith)) (by linarith), (hp'.2 (by linarith)).ne'⟩
  · have hH2 : H y < 1 / 2 := not_le.1 fun h => by
      rw [capProfile_of_half_le h] at hy
      linarith
    obtain ⟨⟨u, v⟩, hv, rfl⟩ := hC.exists_newTube_of_height_lt (hH2.trans (by norm_num))
    rw [hC.map_newTube u v hv, hC.height_newTube u v hv] at hy hlt
    rw [hC.height_newTube u v hv] at hH2
    obtain ⟨θ, hθ, hθe⟩ := exists_angle (Circle.norm_coe u) fun h => by
      rw [h, sub_self, map_zero, zero_mul] at hy
      exact hε.not_ge hy
    obtain rfl : Circle.exp θ = u := Subtype.ext hθe
    rw [normSq_exp_sub_one] at hy hlt
    have hG := two_sub_cos_pos hθ
    have hhalf : capProfile (‖v‖ ^ 2 - 1) < 1 / 2 := by
      by_contra! h
      linarith [capInverse_capProfile (‖v‖ ^ 2 - 1), capInverse_of_half_le h]
    have hYθ : Y θ < 1 / 2 := by
      refine ((div_le_iff₀ hG).2 ?_).trans_lt hhalf
      rwa [mul_comm]
    obtain ⟨l, r⟩ := (hYlt (by norm_num) hθ).1 hYθ
    obtain ⟨t, rfl⟩ := hsurj θ
    have hΘt : Θ t < 2 * π - A := r.trans (by linarith)
    have ht : t ∈ Ioo (-2 : ℝ) 2 := ⟨hmono.lt_iff_lt.1 (hΘn2.le.trans_lt (hAa.trans l)),
      hmono.lt_iff_lt.1 (hΘt.trans_le hΘ2.ge)⟩
    have hr := one_lt_edgeRadius hε hθ
    set q := (edgeRadius ε (Θ t))⁻¹ • v
    have hq : ‖q‖ ^ 2 < 1 := by
      rw [norm_smul, mul_pow, norm_eq_abs, sq_abs, inv_pow, inv_mul_lt_iff₀ (by positivity),
        mul_one, edgeRadius_sq hε hθ, ← sub_lt_iff_lt_add', lt_div_iff₀ hG]
      linarith
    have hrc := radialCap_inv_sqrt_smul (q := q) (by linarith)
    refine ⟨((sqrt (2 - ‖q‖ ^ 2))⁻¹ • q, t), ⟨mem_ball_zero_iff.2 ?_, ht⟩, ?_⟩
    · by_contra! h
      have h2 := norm_radialCap_sq ((sqrt (2 - ‖q‖ ^ 2))⁻¹ • q)
      rw [hrc] at h2
      rw [h2, div_lt_one (by positivity)] at hq
      nlinarith
    · simp only [e, handleChart, hrc, q, smul_inv_smul₀ (zero_lt_one.trans hr).ne']

end IsCappedExterior

end Canon.Sutured

end
