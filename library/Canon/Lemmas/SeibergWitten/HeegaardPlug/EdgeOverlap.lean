/-
The surface of a holomorphic disc near the edges of the pages.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.LinearFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageLifts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripEdge
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideRegion

/-!
# The edges of the pages

Near the edges of the strip the surface of a holomorphic disc is in the pages, and it also belongs
to the sheets that go on behind the edges. In a frame that is the one of the collars near the edges,
the motions of the tuples are the normal fields of the sheets, and the linearised equations agree.

## Main results

* `SeibergWitten.HeegaardPlug.DiscSetting.IsMotionMap.value_collar`: **fields near an edge**.
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.Orientation FloerAnalysis.TR
open HeegaardFloer Manifold MeasureTheory Metric SeibergWitten.DiscSurface
open SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open scoped ComplexConjugate ContDiff ENNReal Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Functions with given derivatives at one point. -/
private theorem exists_jet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) (v : E) :
    ∃ a a' : ℂ → E, IsPlaneTest U a ∧ IsPlaneTest U a' ∧ (a z = v ∧ fderiv ℝ a z = 0) ∧
      a' z = 0 ∧ fderiv ℝ a' z 1 = 0 ∧ fderiv ℝ a' z I = v := by
  obtain ⟨r, hr, h1⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz)
  let χ : ContDiffBump z := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have h2 : tsupport χ ⊆ U := by rwa [χ.tsupport_eq]
  have h3 : (χ : ℂ → ℝ) =ᶠ[𝓝 z] fun _ => 1 := χ.eventuallyEq_one
  have key {f : ℂ → E} (hf : ContDiff ℝ ∞ f) : IsPlaneTest U (fun x => χ x • f x) ∧
      (fun x => χ x • f x) =ᶠ[𝓝 z] f := by
    refine ⟨⟨χ.contDiff.smul hf, χ.hasCompactSupport.smul_right,
      (tsupport_smul_subset_left _ _).trans h2⟩, ?_⟩
    filter_upwards [h3] with x hx
    rw [hx, one_smul]
  have h4 : ContDiff ℝ ∞ fun x : ℂ => (x - z).im • v :=
    (imCLM.contDiff.comp (contDiff_id.sub contDiff_const)).smul contDiff_const
  have h5 : HasFDerivAt (fun x : ℂ => (x - z).im • v) (imCLM.smulRight v) z :=
    (imCLM.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const z)).smul_const v
  obtain ⟨h6, h7⟩ := key (contDiff_const (c := v))
  obtain ⟨h8, h9⟩ := key h4
  refine ⟨_, _, h6, h8, ⟨h7.eq_of_nhds, by simp [h7.fderiv_eq]⟩, by simp, ?_, ?_⟩
  · rw [h9.fderiv_eq, h5.fderiv]
    simp
  · rw [h9.fderiv_eq, h5.fderiv]
    simp

/-- The scale of the closed pages on the wide strip. -/
theorem scale_mem_Icc {ε μ : ℝ} (hε : ε ≤ 1 / 4) (hμ : μ ∈ Icc 0 (1 / 4)) :
    (1 - 2 * ε + 2 * μ) / (1 - 2 * ε) ∈ Icc (1 / 2 : ℝ) 2 := by
  rw [mem_Icc, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
  constructor <;> linarith [hμ.1, hμ.2]

/-- The place of the closed pages from the one of the disc. -/
theorem add_mul_discPlace {ε μ : ℝ} (h : 1 - 2 * ε ≠ 0) (h' : 1 - 2 * ε + 2 * μ ≠ 0) (z : ℂ) :
    ((-μ / (1 - 2 * ε) : ℝ) : ℂ) + ((1 - 2 * ε + 2 * μ) / (1 - 2 * ε) : ℝ) * discPlace ε μ z =
      z := by
  have h1 := ofReal_ne_zero.2 h
  have h2 := ofReal_ne_zero.2 h'
  rw [discPlace, ofReal_div, ofReal_div, div_mul_div_cancel₀' h2]
  field_simp
  push_cast
  ring

/-- The place of the disc from the one of the closed pages. -/
theorem discPlace_add_mul {ε μ : ℝ} (h : 1 - 2 * ε ≠ 0) (h' : 1 - 2 * ε + 2 * μ ≠ 0) (ζ : ℂ) :
    discPlace ε μ ((-μ / (1 - 2 * ε) : ℝ) + ((1 - 2 * ε + 2 * μ) / (1 - 2 * ε) : ℝ) * ζ) = ζ :=
  mul_left_cancel₀ (ofReal_ne_zero.2 (div_ne_zero h' h))
    (add_left_cancel (add_mul_discPlace h h' _))

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ t : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {X : Fin g ⊕ Fin g → ℂ → ℂ}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The distance from an edge in both coordinates. -/
theorem re_edgeCoord_discPlace (j : Fin g ⊕ Fin g) {μ : ℝ} (h : 1 - 2 * ε + 2 * μ ≠ 0) (z : ℂ) :
    (edgeCoord (zeroSign j) (discPlace ε μ z)).re =
      ((1 - 2 * ε) * (edgeCoord (zeroSign j) z).re + μ) / (1 - 2 * ε + 2 * μ) := by
  simp only [edgeCoord, re_discPlace]
  rcases zeroSign_eq j with h' | h' <;> rw [h'] <;> field_simp <;> ring

/-- The edges of the strip in the coordinates of the disc and of the pages. -/
private theorem edgeCoord_narrow (σ : ℝ) {μ : ℝ} (hε : 1 - 2 * ε + 2 * μ ≠ 0) (z : ℂ) :
    let y := edgeTime (1 - 2 * ε) (edgeCoord σ z)
    edgeCoord σ (discPlace ε μ z) = (μ - y.2 + y.1 * I) / (1 - 2 * ε + 2 * μ : ℝ) := by
  apply Complex.ext
  · simp only [discPlace, edgeTime, edgeCoord, div_ofReal_re, add_re, sub_re, re_ofReal_mul,
      ofReal_re, I_re]
    field_simp
    ring
  · simp only [discPlace, edgeTime, edgeCoord, div_ofReal_im, add_im, sub_im, im_ofReal_mul,
      ofReal_im, I_im]
    ring

omit [T2Space M] [CompactSpace M] in
/-- **The normal vectors at the edge of a page** are the velocities of the points in the frame of
the collar. -/
theorem DiscSetting.IsEdgeSheet.derivMap_eq
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t} {A : EdgeAxis w d} {j : Fin g ⊕ Fin g}
    {C x₀ x₁ : ℝ} {F₁ : ℂ → ℝ × M} {E k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n n' : ℂ → ℂ} {S₀ : ℂ → ℂ →L[ℝ] ℂ}
    {B : Set ℝ} {m c' : ℂ → ℝ} (hE : D.IsEdgeSheet A j C x₀ x₁ F₁ E k' n n' S₀ B m c')
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X) (hμ : D.μ ≤ ℓ / 4) {z : ℂ}
    (hz : (edgeCoord (zeroSign j) z).re ∈ Ioo 0 (ℓ / 4)) (b : ℂ) :
    let ζ := discPlace ε D.μ z
    let x := X j (edgeCoord (zeroSign j) ζ)
    let f (x : ℂ) : ℝ × M := F.pageMap (narrowPoint ε D.μ (ζ, P j x))
    F₁ z = f x ∧ derivMap D.field.frame D.σ (F₁ z) (E z b) =
      fderiv ℝ (fun x => D.σ (f x).1 (f x).2) x (collarFrame (ν j) x b) := by
  intro ζ x f
  have hμ0 := D.pos
  have hε := hP.mem_Ioc
  have hℓ := hP.edge_mem_Ioc
  have hc₂ : 0 < 1 - 2 * ε + 2 * D.μ := by linarith [hε.2]
  have hc₁ : 0 < 1 - 2 * ε := by linarith [hε.2]
  have hD : 0 < D.field.delay j := D.field.delay_pos hμ0 (by linarith [hP.two_lt]) j
  obtain ⟨y, hy⟩ : ∃ y, y = edgeTime (1 - 2 * ε) (edgeCoord (zeroSign j) z) := ⟨_, rfl⟩
  have hy2 : y.2 = -((1 - 2 * ε) * (edgeCoord (zeroSign j) z).re) := by rw [hy, edgeTime]; ring
  have hy1 : y.1 = (1 - 2 * ε) * z.im := by rw [hy, edgeTime]; rfl
  have hyℓ : y.2 ∈ Ioo (-ℓ / 4) 0 := by
    rw [hy2]
    constructor
    · have := mul_le_of_le_one_left hz.1.le (by linarith [hε.1] : 1 - 2 * ε ≤ 1)
      linarith [hz.2]
    · exact neg_lt_zero.2 (mul_pos hc₁ hz.1)
  have hx : D.curve j y = x := by
    rw [← Prod.mk.eta (p := y), D.isDiscSection.curve_eq j _ _ ⟨by linarith [hyℓ.1], hyℓ.2.le⟩]
    exact congrArg (X j) ((hy ▸ edgeCoord_narrow (zeroSign j) hc₂.ne' z).symm)
  obtain ⟨h1, -, -, h2⟩ := hE.line z ⟨(div_neg_of_neg_of_pos (neg_neg_of_pos hD) hc₁).trans hz.1,
    hz.2⟩
  have hδ : 0 < δ := hℓ.1.trans_le hP.edge_le
  have hx' : |x.im| < δ := by
    refine (hP.norm_le j _ ?_).1.trans_lt (half_lt_self hδ)
    rw [edgeCoord_narrow (zeroSign j) hc₂.ne' z, ← hy, div_ofReal_re]
    simp only [add_re, sub_re, re_ofReal_mul, ofReal_re, I_re, mul_zero, add_zero]
    refine ⟨div_pos (by linarith [hyℓ.2]) hc₂, (div_lt_iff₀ hc₂).2 ?_⟩
    nlinarith [hyℓ.1, hε.2, hℓ.1]
  have hy0 : y.2 ∈ Ioo (-δ) (D.μ / 16) := ⟨by linarith [hyℓ.1, hP.edge_le], by linarith [hyℓ.2]⟩
  -- the page and the lines
  have hf (x : ℂ) (hx : |x.im| < δ) : f x = (y.1, D.field.line j (x, y.2)) := by
    rw [← D.field.discMap_eq j hx y.1 hy0]
    refine congrArg F.pageMap (Prod.ext ?_ rfl)
    have h3 : ((1 - 2 * ε + 2 * D.μ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hc₂.ne'
    simp only [narrowPoint, ζ, discPlace]
    rw [mul_div_cancel₀ _ h3]
    apply Complex.ext
    · simp only [add_re, re_ofReal_mul, ofReal_re, hy2, edgeCoord]
      rcases zeroSign_eq j with h | h <;> rw [h] <;> ring
    · simp [hy1]
  have hlx : (x, y.2) ∈ lineDomain δ D.μ (-δ) (D.field.delay j) := by
    refine ⟨⟨hy0.1, hyℓ.2.trans hD⟩, ?_⟩
    rw [max_eq_right hyℓ.2.le]
    simpa using hx'
  have hl : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (D.field.line j) (x, y.2) :=
    ((D.field.isLineStrip j).contMDiffAt _ hlx).mdifferentiableAt (by simp)
  have h3 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) f x
      ((0 : ℂ →L[ℝ] ℝ).prod ((mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (D.field.line j) (x, y.2) :
        ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp (.inl ℝ ℂ ℝ))) := by
    refine ((hasMFDerivAt_const (c := y.1) x).prodMk (hl.hasMFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const y.2 x)).hasMFDerivAt))
        |>.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (f := fun x : ℂ => |x.im|) (by fun_prop) continuous_const).mem_nhds
      hx'] with x hx using hf x hx
  -- the frame of the collar
  have h5 : D.field.turn j (x, y.2) = ν j (x, 0) := by
    have h6 (t : ℝ) (ht : t ≤ 1 / 8) := (hP.isSqueeze j).mfderiv_apply x t hx' ht
    have h7 : D.field.turn j (x, y.2) = ν j (x, y.2 / D.μ) := if_pos (hyℓ.2.trans hμ0)
    exact h7.trans ((hP.collar j x hx').2.1 ((h6 _ ((div_neg_of_neg_of_pos hyℓ.2 hμ0).le.trans
      (by norm_num))).trans (h6 0 (by norm_num)).symm))
  have h2' := h2 b
  rw [← hy, hx] at h1 h2'
  have h6 := h1.trans (hf x hx').symm
  refine ⟨h6, ?_⟩
  rw [h6]
  refine derivMap_eq_fderiv D.isDiscSection.isCurveSetting.isNormalSection.contMDiff
    h3.mdifferentiableAt ?_
  rw [h3.mfderiv, ← h6, h2']
  refine Prod.ext rfl (congrArg (fun v : ℂ => (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (D.field.line j) (x, y.2) :
    ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (v, 0)) ?_)
  have h7 (x : ℂ) : graphShear (zeroSign j) 1 0 x = 0 := by simp [graphShear]
  simp only [guideFrame, guideField, guidePart, guideTurn, hx, if_pos hyℓ.2.le, map_zero, h7, h5]
  simp [graphFrame_apply, turnFrame_apply, collarFrame, mul_add]

variable [CompactSpace S] {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : S} {x y : SymmetricProductSpace S g}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {n : ℕ} {R : RegularDisc p a b s x y u n}
  {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}

omit [CompactSpace S] in
/-- Frames that are standard near the edges are complex linear and bounded. -/
theorem IsWideFrame.isDiscFrame (h : IsWideFrame R P ν X ℓ G) : IsDiscFrame R.chart R.curve G where
  contDiffOn := h.contDiffOn
  bijective _ := h.bijective
  fibreDeriv_smul _ := h.smul_I
  exists_norm_le := h.exists_norm_le.imp fun _ h q hq => (h q hq).1

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace S] in
/-- **Motions near an edge** in the frame of the collars. -/
theorem DiscSetting.IsMotionMap.apply_collar
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) X)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) X t}
    {x₁ r ℓ' : ℝ} {E : Set ℂ} (hE : D.IsOverPages x₁ r E) {π : ℝ × M → ℂ}
    {N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]} (hm : D.IsMotionMap R.chart R.curve E π N N')
    (hG : IsWideFrame R P ν X ℓ' G) (hℓ' : ℓ' < ℓ) {i : Fin g} {j : Fin g ⊕ Fin g}
    (hj : j = .inl i ∨ j = .inr i) {ζ : ℂ} (hζ : ζ ∈ E)
    (hζ' : (edgeCoord (zeroSign j) ζ).re ∈ Ioc 0 ℓ') (v : Fin g → ℂ) :
    let x := X j (edgeCoord (zeroSign j) ζ)
    let f (x : ℂ) : ℝ × M := F.pageMap (narrowPoint ε D.μ (ζ, P j x))
    π (f x) = ζ ∧ N (f x) (G (ζ.re, ζ.im) v) =
      fderiv ℝ (fun x => D.σ (f x).1 (f x).2) x (collarFrame (ν j) x (v i)) := by
  intro x f
  have hσ : (zeroSign j : ℝ) ^ 2 = 1 := by cases j <;> simp [zeroSign]
  have hq : (1 / 2 + zeroSign j * (1 / 2 - (edgeCoord (zeroSign j) ζ).re),
      (edgeCoord (zeroSign j) ζ).im) = (ζ.re, ζ.im) := by
    exact Prod.ext (congrArg re (edgeCoord_edgeCoord hσ ζ)) rfl
  have h1 : P j x ∈ points (stripForm u (ζ.re, ζ.im)) := by
    have h1 := (hP.mem_points_iff j (edgeCoord (zeroSign j) ζ) ⟨hζ'.1, hζ'.2.trans_lt hℓ'⟩
      (P j x)).2 ⟨j, rfl, rfl⟩
    exact hq ▸ h1
  have hF (x : S × ℝ) (hx : x ∈ F.page.source) (hx' : x.2 ∈ Ioo (1 + ε) (2 - ε)) :=
    (hP.isProductAt x hx hx').1
  obtain ⟨φ, hφ, c', r', hc, hq', hs⟩ := exists_onePoint_chart (hE.nodup ζ hζ) h1
  obtain ⟨s', k1, k2, k3, k4⟩ := exists_points_eq_cons_coordinate hq' hs.symm
  have k5 : c' + coordinate φ c' r' (stripForm u (ζ.re, ζ.im)) = φ (P j x) := by
    rw [coordinate_eq k1 k2 k3 k4, add_sub_cancel]
  obtain ⟨h2, h3, -⟩ := hm.eq_pageMotion ζ hζ φ hφ c' r' hc hq'
  simp only [hs] at h2 h3
  have h4 := hG.edge hj hζ' φ hφ c' r' hc (by rwa [hq]) k2 k3 v
  rw [hq] at h4
  have h5 := (mdifferentiableAt_page F hP.mem_Ioc hF (hE.mem_Ioo ζ hζ) hφ (φ.map_source k2)
    (by rw [φ.left_inv k2]; exact (hE.mem_region ζ hζ _ h1).1)).2
  have hPx := (hP.collar j x ((hP.norm_le j _ ⟨hζ'.1, hζ'.2.trans_lt hℓ'⟩).1.trans_lt
    (half_lt_self (hP.edge_mem_Ioc.1.trans_le hP.edge_le)))).1
  have h6 : DifferentiableAt ℝ (fun z => φ (P j z)) x := by
    have h6 := contMDiffAt_of_mem_maximalAtlas hφ k2
    have h7 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 φ (P j x) :=
      ⟨h6.1, (h6.2.restrict_scalars ℝ).of_le le_top⟩
    exact (h7.comp x (hPx.of_le (by simp))).contDiffAt.differentiableAt one_ne_zero
  have h7 := (mdifferentiableAt_iff_differentiableAt.1
    ((D.isDiscSection.isCurveSetting.isNormalSection.contMDiff.mdifferentiableAt (by simp)).comp _
      h5)).hasFDerivAt.comp x h6.hasFDerivAt
  refine ⟨h2, (DFunLike.congr_fun h3 _).trans ?_⟩
  rw [pageMotion, ContinuousLinearMap.comp_apply, h4, k5]
  refine (DFunLike.congr_fun (h7.congr_of_eventuallyEq ?_).fderiv _).symm
  filter_upwards [hPx.continuousAt.eventually_mem (φ.open_source.mem_nhds k2)] with z hz
  simp only [f, Function.comp_apply, φ.left_inv hz]

/-- **Fields near an edge.** In the coordinate of the closed pages on the wide strip, the fields of
functions and the linearised equation over a page are those of the sheet at its edge. -/
theorem DiscSetting.IsMotionMap.value_collar (hD : IsPlugDiagram a b c T)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) X)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) X t}
    {x₁ r ℓ' : ℝ} {E : Set ℂ} (hE : D.IsOverPages x₁ r E) {π : ℝ × M → ℂ}
    {N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]} (hm : D.IsMotionMap R.chart R.curve E π N N')
    (hG : IsWideFrame R P ν X ℓ' G) (hℓ' : 0 < ℓ') (hℓ : ℓ' ≤ ℓ / 4) (hμ : D.μ ≤ ℓ' / 4) {i : Fin g}
    {j : Fin g ⊕ Fin g} (hj : j = .inl i ∨ j = .inr i) {A : EdgeAxis w d} {C y₀ y₁ : ℝ}
    {F₁ : ℂ → ℝ × M} {E' k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n₁ n' : ℂ → ℂ} {S₀ : ℂ → ℂ →L[ℝ] ℂ} {B : Set ℝ}
    {m c' : ℂ → ℝ} (hS : D.IsEdgeSheet A j C y₀ y₁ F₁ E' k' n₁ n' S₀ B m c') {z : ℂ}
    (hz : (edgeCoord (zeroSign j) z).re ∈ Ioo 0 (ℓ' / 2)) :
    let k : ℝ := (1 - 2 * ε + 2 * D.μ) / (1 - 2 * ε)
    let ζ := discPlace ε D.μ z
    let e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g => ℂ).toContinuousLinearMap
    ζ ∈ E → ∀ v : EuclideanSpace ℂ (Fin g), π (F₁ z) = ζ ∧
      N (F₁ z) (G (ζ.re, ζ.im) (e v)) = derivMap D.field.frame D.σ (F₁ z) (E' z (v i)) ∧
      N' (F₁ z) (G (ζ.re, ζ.im) ((k * I : ℂ) • e v)) = k' z (v i) ∧
      widePotential (Transverse.chartRep R.chart (complexStructurePath _) (CR.rep R.curve)) G
        (-D.μ / (1 - 2 * ε)) k z v i = -S₀ z (v i) := by
  intro k ζ e hζE v
  have hμ0 := D.pos
  have hε := hP.mem_Ioc
  have hℓ0 := hP.edge_mem_Ioc
  have hc₁ : 1 / 2 ≤ 1 - 2 * ε := by linarith [hε.2]
  have hk : k ∈ Icc (1 / 2) 2 := scale_mem_Icc hε.2 ⟨hμ0.le, by linarith [hℓ0.2]⟩
  have hqc : Continuous (discPlace ε D.μ) := by
    unfold discPlace
    fun_prop
  have hq (x : ℂ) := add_mul_discPlace (ε := ε) (μ := D.μ) (by linarith) (by linarith) x
  have hq' (x : ℂ) := re_edgeCoord_discPlace j (ε := ε) (μ := D.μ) (by linarith) x
  -- the fields near the edge
  have h1 (x : ℂ) (hx : discPlace ε D.μ x ∈ E)
      (hx' : (edgeCoord (zeroSign j) x).re ∈ Ioo 0 (ℓ' / 2)) (v : EuclideanSpace ℂ (Fin g)) :
      π (F₁ x) = discPlace ε D.μ x ∧
        N (F₁ x) (G ((discPlace ε D.μ x).re, (discPlace ε D.μ x).im) (e v)) =
          derivMap D.field.frame D.σ (F₁ x) (E' x (v i)) := by
    obtain ⟨h2, h3⟩ := hS.derivMap_eq hP (by linarith) (z := x) ⟨hx'.1, by linarith [hx'.2]⟩ (v i)
    obtain ⟨h4, h5⟩ := hm.apply_collar hP hE hG (by linarith [hℓ0.1]) hj hx ⟨by
      rw [hq']
      have := hx'.1
      positivity, by
      rw [hq', div_le_iff₀ (by linarith)]
      nlinarith [hx'.2, hx'.1]⟩ (e v)
    rw [h3, ← h2] at *
    exact ⟨h4, h5⟩
  have hy : y₁ - 8 * D.μ < 0 := by
    have h2 := hS.isBarrier 0 le_rfl (by
      simpa using (inv_pos.2 (hμ0.trans_le D.le)).le.trans D.inv_le_integral)
    have h3 := div_pos (D.field.delay_pos hμ0 (by linarith [hP.two_lt]) j)
      (by linarith : (0 : ℝ) < 1 - 2 * ε)
    have h4 := hS.lt_axis
    rw [neg_div] at h4
    linarith [h2.le]
  have hzp (x : ℂ) (hx : (edgeCoord (zeroSign j) x).re ∈ Ioo 0 (ℓ' / 2)) :
      x ∈ edgePart j (y₁ - 8 * D.μ) (ℓ / 4) := ⟨hy.trans hx.1, by linarith [hx.2]⟩
  obtain ⟨h2, h3⟩ := h1 z hζE hz v
  -- the linearised equation at test functions
  have hU : IsOpen (discPlace ε D.μ ⁻¹' E) := hE.isOpen.preimage hqc
  have h4 (a : ℂ → EuclideanSpace ℂ (Fin g)) (ha : IsPlaneTest (discPlace ε D.μ ⁻¹' E) a) :
      N' (F₁ z) (G (ζ.re, ζ.im) ((k * I : ℂ) • e (planeOperator
        (fun _ => (-I) • ContinuousLinearMap.id ℝ _) (fun _ => ContinuousLinearMap.id ℝ _)
        (widePotential (Transverse.chartRep R.chart (complexStructurePath _) (CR.rep R.curve)) G
          (-D.μ / (1 - 2 * ε)) k) a z))) =
      k' z (planeOperator (fun _ => .mul ℝ ℂ (-I)) (fun z => .mul ℝ ℂ (n' z)) (fun z => -S₀ z)
        (fun z => a z i) z) := by
    obtain ⟨η, w, k1, k2, k3, k4, k5⟩ := hm.exists_frameField hD R.isWhitneyDisk
      R.isDiscChart R.isHolomorphicDisk R.isSectionOf hP hE hG.isDiscFrame (m := -D.μ / (1 - 2 * ε))
        hk ⟨ha.contDiff, ha.hasCompactSupport, fun x hx => ⟨_, ha.tsupport_subset hx, hq x⟩⟩
    obtain ⟨-, k7, k8⟩ := k4 _ _ (hS.mem_region z (hzp z hz)).2.1
    rw [Prod.mk.eta, h2] at k7
    rw [← hS.isCurveChart.curveOperator_eq η k1 (k5 univ fun _ _ _ => mem_univ _) k3
      (fun z => a z i) z (hzp z hz) ?_ ?_, ← k8, k7, hq]
    · exact ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).contDiff.comp_contDiffAt z
        ha.contDiff.contDiffAt
    · have hd : ∀ᶠ x in 𝓝 z, (edgeCoord (zeroSign j) x).re ∈ Ioo 0 (ℓ' / 2) :=
        (continuous_re.continuousAt.comp (hasFDerivAt_edgeCoord _ z).continuousAt).eventually_mem
          (isOpen_Ioo.mem_nhds hz)
      filter_upwards [hU.mem_nhds hζE, hd] with x hx hx'
      obtain ⟨l1, l2⟩ := h1 x hx hx' (a x)
      refine ((k4 _ _ (hS.mem_region x (hzp x hx')).2.1).1).trans ?_
      rw [Prod.mk.eta, l1, hq, l2]
      rfl
  have hzI : z.re ∈ Icc 0 1 := by
    have h5 := hz.2
    have h6 := hz.1
    rcases zeroSign_eq j with h | h <;> rw [h] at h5 h6 <;> simp only [edgeCoord] at h5 h6 <;>
      constructor <;> linarith [hℓ0.2]
  obtain ⟨-, -, -, hn, hk'⟩ := hS.factors z (hzp z hz)
  obtain ⟨hn, hn'⟩ := hn hzI
  have hi (a : ℂ → EuclideanSpace ℂ (Fin g)) (ha : IsPlaneTest (discPlace ε D.μ ⁻¹' E) a) :
      fderiv ℝ (fun z => a z i) z =
        ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).comp (fderiv ℝ a z) :=
    (((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).hasFDerivAt.comp z
      (ha.contDiff.differentiable (by simp) z).hasFDerivAt).fderiv
  have h5 (v : EuclideanSpace ℂ (Fin g)) :
      N' (F₁ z) (G (ζ.re, ζ.im) ((k * I : ℂ) • e v)) = k' z (v i) := by
    obtain ⟨-, a, -, ha, -, k1, k2, k3⟩ := exists_jet hU (z := z) hζE v
    simpa [planeOperator, hi a ha, k1, k2, k3, hn'] using h4 a ha
  refine ⟨h2, h3, h5 v, sub_eq_zero.1 ?_⟩
  -- the potentials agree, as the values of the linearised equation see them
  obtain ⟨a, -, ha, -, ⟨k1, k2⟩, -⟩ := exists_jet hU (z := z) hζE v
  have h6 := h4 a ha
  simp only [planeOperator, hi a ha, k1, k2, map_zero, zero_add, ContinuousLinearMap.comp_zero,
    zero_apply, h5] at h6
  generalize widePotential (Transverse.chartRep R.chart (complexStructurePath _) (CR.rep R.curve)) G
    (-D.μ / (1 - 2 * ε)) k z v i = q at h6 ⊢
  obtain ⟨h', hh'⟩ := surjective_tangentVector (he := D.field.isFrame) (p := F₁ z)
    (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₁ z (1 : ℂ))
  have h7 := hk' (q - -S₀ z (v i)) h' hh'.symm
  have hv : imQ (D.v (F₁ z).1 (F₁ z).2) ≠ 0 := fun h => by
    have h8 := imQ_mul_self_of_dotProduct_self
      (D.isDiscSection.isCurveSetting.dotProduct_self (F₁ z).1 (F₁ z).2)
    simp [h] at h8
  rw [map_sub, h6, neg_apply, sub_self, mul_zero, hn, one_mul, eq_comm, neg_eq_zero, mul_eq_zero,
    or_iff_right hv] at h7
  have h8 := (hS.norm_le z (hzp z hz) (q - -S₀ z (v i))).1
  rw [h7, norm_zero, mul_zero] at h8
  exact norm_le_zero_iff.1 h8

end SeibergWitten.HeegaardPlug
