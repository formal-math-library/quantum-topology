/-
The wide curves of constant discs consist of lines at rest.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckWall
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PagesAtRest
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingCurve
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillCurves

/-!
# Discs at rest

The ends of the wide curves of all discs are wide curves of constant discs. We show that these
consist of lines at rest, so that they can be compared with the curves of static fields. In the
necks of the handles the lines are those of `neckCurve`.

## Main results

* `SeibergWitten.HeegaardPlug.DiscSetting.IsWideCurve.isStillCurve`: **the wide curve of a constant
  disc consists of lines at rest**.
* `SeibergWitten.HeegaardPlug.AlignedField.IsRestingCurve.isStillCurve`: so do the ends of the wide
  curves of discs.
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.Orientation FloerAnalysis.TR
open HeegaardFloer Manifold Metric SeibergWitten.DiscSurface SeibergWitten.VortexSurface Set
open SymmetricProductSpace Topology
open scoped ContDiff ENNReal Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The wall of lines at rest does not depend on the time. -/
private theorem edgeMass_still (c d μ D : ℝ) (ν : ℂ × ℝ → ℂ) (y f : ℝ → ℝ) {z z' : ℂ}
    (h : z.re = z'.re) : edgeMass c d μ D ν (fun q => y q.2) (fun q => (0, f q.2.2)) z =
      edgeMass c d μ D ν (fun q => y q.2) (fun q => (0, f q.2.2)) z' := by
  have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := fun z : ℂ => f (-c * z.re)) (x := z) (z' - z)
  simp only [add_re, sub_re, h, sub_self, add_zero, add_sub_cancel] at h1
  simp only [edgeMass, guideField, edgeTime, h, h1]

/-- The places of the disc over the closed pages are in the strip. -/
private theorem discPlace_mem_strip {ε μ z : ℝ} (hε : ε ≤ 1 / 4) (hμ : 0 < μ)
    (hz : z ∈ Icc (0 : ℝ) 1) : ((discPlace ε μ z).re, (discPlace ε μ z).im) ∈ strip := by
  refine ⟨?_, mem_univ _⟩
  rw [re_discPlace, ofReal_re, mem_Icc, div_le_one (by linarith)]
  exact ⟨div_nonneg (by nlinarith [hz.1]) (by linarith), by nlinarith [hz.2]⟩

/-- The closed pages in the coordinate of the wide strip. -/
private theorem narrowPoint_discPlace {S : Type*} {ε μ : ℝ} (h : 1 - 2 * ε + 2 * μ ≠ 0) (z : ℂ)
    (s : S) : narrowPoint ε μ (discPlace ε μ z, s) = (ε + (1 - 2 * ε : ℝ) * z, s) := by
  simp only [narrowPoint, discPlace]
  rw [mul_div_cancel₀ _ (ofReal_ne_zero.2 h)]
  push_cast
  ring_nf

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [Nonempty S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ t : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {x' : Fin g ⊕ Fin g → ℝ}

section Sheet

variable {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q (fun j _ => x' j) t} {A : EdgeAxis w d}
  {j : Fin g ⊕ Fin g} {C x₀ x₁ : ℝ} {F₁ : ℂ → ℝ × M} {E k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n n' : ℂ → ℂ}
  {S₀ : ℂ → ℂ →L[ℝ] ℂ} {B : Set ℝ} {m c' : ℂ → ℝ}

/-- **The sheet on lines that do not move**, with its walls and its normal vectors. -/
private theorem DiscSetting.IsEdgeSheet.line_still
    (hE : D.IsEdgeSheet A j C x₀ x₁ F₁ E k' n n' S₀ B m c')
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q (fun j _ => x' j))
    (hξ : D.curve j = (D.field.guide j fun _ => x' j).curve) {z : ℂ}
    (hz : (edgeCoord (zeroSign j) z).re ∈ Ioo (D.field.axisPlace 0 j) (ℓ / 4)) {z' : ℂ}
    (hz' : z'.re = (edgeCoord (zeroSign j) z).re) :
    let c₁ : ℝ := 1 - 2 * ε
    let Λ (t : ℝ) : ℝ := neckCurve d (x' j) ((D.field.delay j - t) / D.μ)
    let f (t : ℝ) : ℝ := neckDensity d (x' j) ((D.field.delay j - t) / D.μ)
    let t := -c₁ * (edgeCoord (zeroSign j) z).re
    ((Λ t : ℂ), t) ∈ lineDomain δ D.μ (-δ) (D.field.delay j) ∧
      F₁ z = (c₁ * z.im, D.field.line j (Λ t, t)) ∧
      m z = edgeMass c₁ d D.μ (D.field.delay j) (D.field.turn j) (fun q => Λ q.2)
        (fun q => (0, f q.2.2)) z' ∧
      c' z = -zeroSign j * edgeShear c₁ (D.field.turn j) (fun q => Λ q.2) z' ∧
      ∀ b : ℂ, derivMap D.field.frame D.σ (F₁ z) (E z b) =
        fderiv ℝ (fun y : ℂ => D.σ (c₁ * z.im) (D.field.line j (y, t))) (Λ t)
          (turnFrame (D.field.turn j (Λ t, t)) (b.re / f t + b.im * I)) := by
  intro c₁ Λ f t
  have hc : 0 < c₁ := by linarith [hP.mem_Ioc.2]
  have hδ : 0 < δ := hP.edge_mem_Ioc.1.trans_le hP.edge_le
  have hz0 : 0 < D.field.delay j + c₁ * (edgeCoord (zeroSign j) z).re := by
    have h1 := hz.1
    rw [AlignedField.axisPlace, Pi.zero_apply, mul_zero, zero_sub, div_lt_iff₀ hc] at h1
    linarith
  have hξ' (p : ℝ × ℝ) : D.curve j p = (D.field.guide j fun _ => x' j).curve (0, p.2) := by
    rw [hξ]
    simp [AlignedField.guide, edgeGuide, edgeCurve]
  obtain ⟨k1, k2, k3, k4⟩ := D.isDiscSection.isGuided.still_eq D.pos hP.two_lt hξ'
    (div_pos hz0 D.pos)
  have hz1 : (edgeCoord (zeroSign j) z).re ∈ Ioo (-D.field.delay j / (1 - 2 * ε)) (ℓ / 4) := by
    simpa only [AlignedField.axisPlace, Pi.zero_apply, mul_zero, zero_sub] using hz
  obtain ⟨h1, h2, h3, h4⟩ := hE.line z hz1
  have hm : ((Λ t : ℂ), t) ∈ lineDomain δ D.μ (-δ) (D.field.delay j) := by
    refine ⟨⟨?_, by simp only [t]; linarith⟩, ?_⟩
    · have h5 : c₁ * (edgeCoord (zeroSign j) z).re < δ := by
        rcases le_or_gt (edgeCoord (zeroSign j) z).re 0 with h | h
        · nlinarith
        · have := mul_le_of_le_one_left h.le (by linarith [hP.mem_Ioc.1] : c₁ ≤ 1)
          linarith [hz.2, hP.edge_le, hP.edge_mem_Ioc.1]
      simp only [t]
      linarith
    · rw [ofReal_im, abs_zero]
      positivity
  have h5 : F₁ z = (c₁ * z.im, D.field.line j (Λ t, t)) := by
    rw [h1, k1]
    rfl
  have h6 := edgeMass_still c₁ d D.μ (D.field.delay j) (D.field.turn j) Λ f hz'.symm
  have h7 : edgeShear c₁ (D.field.turn j) (fun q => Λ q.2) (edgeCoord (zeroSign j) z) =
      edgeShear c₁ (D.field.turn j) (fun q => Λ q.2) z' := by
    simp only [edgeShear, edgeTime, hz']
  refine ⟨hm, h5, h2.trans (k2.trans h6), h3.trans (by rw [k3, ← h7]), fun b => ?_⟩
  have hl : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (D.field.line j) (Λ t, t) :=
    ((D.field.isLineStrip j).contMDiffAt _ hm).mdifferentiableAt (by simp)
  have h6 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun y : ℂ => (c₁ * z.im, D.field.line j (y, t))) (Λ t : ℂ)
      ((0 : ℂ →L[ℝ] ℝ).prod ((mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (D.field.line j) (Λ t, t) :
        ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp (.inl ℝ ℂ ℝ))) :=
    (hasMFDerivAt_const (c := c₁ * z.im) (Λ t : ℂ)).prodMk (hl.hasMFDerivAt.comp (Λ t : ℂ)
      ((hasFDerivAt_id (𝕜 := ℝ) (Λ t : ℂ)).prodMk
        (hasFDerivAt_const t (Λ t : ℂ))).hasMFDerivAt)
  have h7 := h4 b
  rw [k4 b, k1] at h7
  rw [h5] at h7 ⊢
  refine derivMap_eq_fderiv D.isDiscSection.isCurveSetting.isNormalSection.contMDiff
    h6.mdifferentiableAt ?_
  rw [h6.mfderiv]
  exact h7.symm

/-- **The sheet on the axis of the handle**, with its walls and its normal vectors. -/
private theorem DiscSetting.IsEdgeSheet.axis_still
    (hE : D.IsEdgeSheet A j C x₀ x₁ F₁ E k' n n' S₀ B m c')
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q (fun j _ => x' j)) {z : ℂ}
    (hz : (edgeCoord (zeroSign j) z).re ∈ Ioc (x₁ - 8 * D.μ) (D.field.axisPlace 0 j)) :
    let τ := D.field.neckTime j z
    let p := spacePoint (A.point τ, 0)
    A.point τ ∈ Ioc a₀ (H.radius 0) ∧ F₁ z = ((1 - 2 * ε) * z.im, D.field.handle j p) ∧
      m z = (1 - 2 * ε) / D.μ * A.mass D.handle τ ∧
      c' z = -zeroSign j * ((1 - 2 * ε) / D.μ * A.shear D.handle τ) ∧
      ∀ b : ℂ, let b' := A.frame D.handle τ ((D.μ⁻¹ : ℝ) * b)
        derivMap D.field.frame D.σ (F₁ z) (E z b) =
          fderiv ℝ (fun q => D.σ ((1 - 2 * ε) * z.im) (D.field.handle j q)) p
            (spacePoint (b'.re * I, b'.im)) := by
  intro τ p
  have hμ := D.pos
  have hc : 0 < 1 - 2 * ε := by linarith [hP.mem_Ioc.2]
  have hz1 : (edgeCoord (zeroSign j) z).re ∈ Ioc (x₁ - 8 * D.μ)
      (-D.field.delay j / (1 - 2 * ε)) := by
    simpa only [AlignedField.axisPlace, Pi.zero_apply, mul_zero, zero_sub] using hz
  obtain ⟨h1, h2, h3, -, h4⟩ := hE.axis z hz1
  have hτ0 : τ ≤ 0 := by
    have h5 := hz1.2
    rw [le_div_iff₀ hc] at h5
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hμ.le
  have hr0 : A.point τ ≤ H.radius 0 := by
    rw [← hE.point_zero]
    exact hE.strictMono.monotone hτ0
  have hr1 : a₀ < A.point τ := by
    obtain ⟨-, h5⟩ := hE.point_barrier
    set τ₁ : ℝ := (D.field.delay j + (1 - 2 * ε) * x₁) / D.μ
    have h6 : τ₁ - 8 < τ := by
      have h7 : τ * D.μ = D.field.delay j + (1 - 2 * ε) * (edgeCoord (zeroSign j) z).re :=
        div_mul_cancel₀ _ hμ.ne'
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hμ, add_mul, h7]
      nlinarith [hz1.1, hP.mem_Ioc.1]
    have h7 := (hE.ray τ₁ (by linarith [hP.lt, hP.add_le_tubeLength, hP.nine_le])).2.2.2 (τ₁ - 8)
      (by linarith)
    linarith [hE.strictMono h6, hP.add_le, hP.nine_le]
  have hB : H.radius 0 < D.size := by
    linarith [H.strictMono_radius (by linarith [hP.two_lt] : 0 < d + 1), D.radius_le]
  refine ⟨⟨hr1, hr0⟩, h1, h2, h3, fun b => ?_⟩
  have hp : p ∈ (D.field.handle j).source := D.field.axis_mem_source j (by
    rw [abs_of_pos (by linarith [hP.one_le])]
    exact hr0.trans_lt hB)
  have h6 : HasMFDerivAt (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun q => ((1 - 2 * ε) * z.im, D.field.handle j q)) p
      ((0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).prod (mfderiv (𝓡 3) (𝓡 3) (D.field.handle j) p)) :=
    (hasMFDerivAt_const (c := (1 - 2 * ε) * z.im) p).prodMk
      (((D.field.isScaled j).isSmoothChart.contMDiffOn.contMDiffAt
        ((D.field.handle j).open_source.mem_nhds hp)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h7 := (h4 b).2
  rw [h1] at h7 ⊢
  refine derivMap_eq_fderiv D.isDiscSection.isCurveSetting.isNormalSection.contMDiff
    h6.mdifferentiableAt ?_
  rw [h6.mfderiv]
  exact h7.symm

end Sheet

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {s₀ : S} {x : SymmetricProductSpace S g}
  {X : Fin g ⊕ Fin g → ℂ → ℂ}

omit [MeasurableSpace M] [BorelSpace M] in
/-- **The pages of a constant disc**, with the normal vectors of motions of the tuple. -/
private theorem DiscSetting.IsMotionMap.page_still (hT : IsPlugDiagram a b c T)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁
      (fun ζ => stripForm (.const (closedBall (0 : ℂ) 1) x) (ζ.re, ζ.im)) X t}
    (hσ : ∀ r, D.σ r = D.σ 0) (hε : ε ∈ Ioc 0 (1 / 4))
    {R : RegularDisc p a b s₀ x x (.const _ x) 0} {r : ℝ} {E : Set ℂ} {π : ℝ × M → ℂ}
    {N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]} (hE : D.IsOverPages (8 * D.μ) r E)
    (hm : D.IsMotionMap R.chart R.curve E π N N') {z : ℝ} (hz : discPlace ε D.μ z ∈ E)
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {y : ℂ} {r' : ℝ}
    (hy : closedBall y r' ⊆ φ.target) (hx : x ∈ onePoint φ y r' g) :
    let ζ := discPlace ε D.μ z
    let f (y : ℂ) : M := (F.pageMap (ε + (1 - 2 * ε) * z, φ.symm y)).2
    let y₀ := y + coordinate φ y r' x
    D.σ 0 (f y₀) = 0 ∧ π (0, f y₀) = ζ ∧ ∀ v, N (0, f y₀) v =
      fderiv ℝ (fun y => D.σ 0 (f y)) y₀ (mfderiv 𝓘(ℝ, Fin g → ℂ) 𝓘(ℝ, ℂ) (coordinate φ y r') x
        (GLUB.fibreDeriv R.chart ((ζ.re, ζ.im), CR.rep R.curve (ζ.re, ζ.im)) v)) := by
  intro ζ f y₀
  have hc : 1 - 2 * ε + 2 * D.μ ≠ 0 := by linarith [hε.2, D.pos]
  -- the points over the place
  have h1 (s : S) : F.pageMap (narrowPoint ε D.μ (ζ, s)) =
      (-F.height s, (F.pageMap (ε + (1 - 2 * ε) * z, s)).2) := by
    rw [narrowPoint_discPlace hc]
    refine Prod.ext ?_ ?_ <;> simp [PlugField.pageMap, discMap]
  obtain ⟨t, h2, -⟩ := exists_points_eq_cons_coordinate hx rfl
  have hs : φ.symm y₀ ∈ points x := h2 ▸ Multiset.mem_cons_self _ _
  have h3 : F.height (φ.symm y₀) = 0 := F.height_eq_zero _ fun h =>
    (hT.nodup_points (mem_inter_of_isOver R.isOver_chartRep).1).2 _ hs
      (image_mono (closedBall_subset_closedBall one_le_two) h)
  obtain ⟨k1, k2, -⟩ := hm.eq_pageMotion ζ hz φ hφ y r' hy (by rwa [stripForm_const])
  simp only [stripForm_const] at k1 k2
  have h4 : F.pageMap (narrowPoint ε D.μ (ζ, φ.symm y₀)) = (0, f y₀) := by
    rw [h1, h3, neg_zero]
  have hs' : φ.symm y₀ ∈ points (stripForm (.const (closedBall (0 : ℂ) 1) x) (ζ.re, ζ.im)) := by
    rwa [stripForm_const]
  obtain ⟨h5, h6, -⟩ := hE.mem_region ζ hz _ hs'
  have h7 := (hE.isPageSection ζ (hE.mem_Ioo ζ hz) _ hs' h5 (D.region_subset h6)).1
  rw [h4] at k1 k2 h7
  refine ⟨h7, k1, fun v => ?_⟩
  rw [k2, pageMotion_const F R hφ hy hx _ _ _ (hE.mem_strip hε ζ hz)]
  simp only [h1, hσ, f, y₀]

/-- **The edges of the pages of a constant disc**, with the normal vectors of the sheets. -/
private theorem DiscSetting.IsEdgeSheet.page_still
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁
      (fun ζ => stripForm (.const (closedBall (0 : ℂ) 1) x) (ζ.re, ζ.im)) (fun j _ => x' j))
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁
      (fun ζ => stripForm (.const (closedBall (0 : ℂ) 1) x) (ζ.re, ζ.im)) (fun j _ => x' j) t}
    {R : RegularDisc p a b s₀ x x (.const _ x) 0} {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    {ℓ' : ℝ} (hG : IsWideFrame R P ν (fun j _ => x' j) ℓ' G) (hμ : 2 * D.μ ≤ ℓ') {i : Fin g}
    {j : Fin g ⊕ Fin g} (hj : j = .inl i ∨ j = .inr i) {A : EdgeAxis w d} {C x₀ x₁ : ℝ}
    {F₁ : ℂ → ℝ × M} {E k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n n' : ℂ → ℂ} {S₀ : ℂ → ℂ →L[ℝ] ℂ} {B : Set ℝ}
    {m c' : ℂ → ℝ} (hE : D.IsEdgeSheet A j C x₀ x₁ F₁ E k' n n' S₀ B m c')
    (hξ : D.curve j = (D.field.guide j fun _ => x' j).curve) {z : ℝ}
    (hz : (edgeCoord (zeroSign j) z).re = 0) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {y : ℂ} {r' : ℝ}
    (hy : closedBall y r' ⊆ φ.target) (hx : x ∈ onePoint φ y r' g)
    (hs : φ.symm (y + coordinate φ y r' x) = P j (x' j)) (v : Fin g → ℂ) :
    let ζ := discPlace ε D.μ z
    let f (y : ℂ) : M := (F.pageMap (ε + (1 - 2 * ε) * z, φ.symm y)).2
    let y₀ := y + coordinate φ y r' x
    F₁ z = (0, f y₀) ∧ derivMap D.field.frame D.σ (F₁ z) (E z (v i)) =
      fderiv ℝ (fun y => D.σ 0 (f y)) y₀ (mfderiv 𝓘(ℝ, Fin g → ℂ) 𝓘(ℝ, ℂ) (coordinate φ y r') x
        (GLUB.fibreDeriv R.chart ((ζ.re, ζ.im), CR.rep R.curve (ζ.re, ζ.im))
          (G (ζ.re, ζ.im) v))) := by
  intro ζ f y₀
  have hμ0 := D.pos
  have hδ : 0 < δ := hP.edge_mem_Ioc.1.trans_le hP.edge_le
  have hc : 0 < 1 - 2 * ε := by linarith [hP.mem_Ioc.2]
  have hD := D.field.lt_delay j
  have hD0 : 0 < D.field.delay j := D.field.delay_pos hμ0 (by linarith [hP.two_lt]) j
  -- the line at the edge
  obtain ⟨-, h1, -, -, h2⟩ := hE.line_still hP hξ (z := z) (z' := edgeCoord (zeroSign j) z) (by
    rw [hz, AlignedField.axisPlace, Pi.zero_apply, mul_zero, zero_sub]
    exact ⟨div_neg_of_neg_of_pos (neg_neg_of_pos hD0) hc, by linarith [hP.edge_mem_Ioc.1]⟩) rfl
  have h3 : d - 1 < (D.field.delay j - 0) / D.μ := by
    rw [lt_div_iff₀ hμ0]
    linarith
  have h4 := (neckCurve_eventuallyEq hP.two_lt (.inr h3) (x' j)).self_of_nhds
  rw [if_neg (by linarith [hP.two_lt])] at h4
  have h5 := (neckDensity_eventuallyEq hP.two_lt (.inr h3) (x' j)).self_of_nhds
  have h6 : D.field.turn j ((x' j : ℂ), 0) = ν j (x' j, 0) := by
    rw [AlignedField.turn, stripTurn, if_pos hμ0, zero_div]
  have h7 (y : ℂ) (hy : |y.im| < δ) : D.field.line j (y, 0) =
      F.page (P j y, 3 / 2 - zeroSign j * (1 / 2 - ε + 0)) :=
    D.field.line_eq_page j y 0 hy ⟨by linarith, by positivity⟩
  have h8 (y : ℂ) : f y = F.page (φ.symm y, 3 / 2 - zeroSign j * (1 / 2 - ε + 0)) := by
    have h9 : 2 - (ε + (1 - 2 * ε) * z : ℂ).re = 3 / 2 - zeroSign j * (1 / 2 - ε + 0) := by
      have h10 : (ε + (1 - 2 * ε) * z : ℂ).re = ε + (1 - 2 * ε) * z := by
        rw [← ofReal_one, ← ofReal_ofNat, ← ofReal_mul, ← ofReal_sub, ← ofReal_mul, ← ofReal_add,
          ofReal_re]
      rw [h10]
      simp only [edgeCoord, ofReal_re] at hz
      rcases zeroSign_eq j with h | h <;> rw [h] at hz ⊢
      · linear_combination (1 - 2 * ε) * hz
      · linear_combination -(1 - 2 * ε) * hz
    simp only [f, PlugField.pageMap, discMap, h9]
  simp only [hz, mul_zero, h4, h5, h6, ofReal_one, div_one, re_add_im, ofReal_im] at h1 h2
  obtain ⟨t', k1, k2, k3, k4⟩ := exists_points_eq_cons_coordinate hx hs.symm
  have k5 : y + coordinate φ y r' x = φ (P j (x' j)) := by
    rw [coordinate_eq k1 k2 k3 k4, add_sub_cancel]
  have hx0 : |(x' j : ℂ).im| < δ := by rwa [ofReal_im, abs_zero]
  have h9 : f y₀ = D.field.line j (x' j, 0) := by rw [h8, hs, h7 _ hx0]
  refine ⟨by rw [h1, h9], ?_⟩
  -- the frame of the collar
  have hζ : (edgeCoord (zeroSign j) ζ).re ∈ Ioc 0 ℓ' := by
    have h10 : 1 / 2 ≤ 1 - 2 * ε + 2 * D.μ := by linarith [hP.mem_Ioc.2]
    rw [re_edgeCoord_discPlace j (by linarith), hz, mul_zero, zero_add]
    exact ⟨by positivity, (div_le_iff₀ (by linarith)).2 (by nlinarith)⟩
  have hσ : (zeroSign j : ℝ) ^ 2 = 1 := by rcases zeroSign_eq j with h | h <;> simp [h]
  have hq : (1 / 2 + zeroSign j * (1 / 2 - (edgeCoord (zeroSign j) ζ).re),
      (edgeCoord (zeroSign j) ζ).im) = (ζ.re, ζ.im) :=
    Prod.ext (congrArg re (edgeCoord_edgeCoord hσ ζ)) rfl
  have h10 := hG.edge hj hζ φ hφ y r' hy (by rwa [stripForm_const]) k2 k3 v
  rw [hq] at h10
  have h11 : (ζ.re, ζ.im) ∈ strip := discPlace_mem_strip hP.mem_Ioc.2 hμ0 (by
    simp only [edgeCoord, ofReal_re] at hz
    rcases zeroSign_eq j with h | h <;> rw [h] at hz <;> constructor <;> linarith)
  have h12 := pointVelocity_eq_mfderiv R.isDiscChart hφ hy hx
    (q := ((ζ.re, ζ.im), CR.rep R.curve (ζ.re, ζ.im)))
    (R.isDiscChart.subset_source ⟨h11, R.isSectionOf.mem_ball _⟩)
    ((R.isSectionOf.2 _ h11).symm.trans (stripForm_const x _)) (G (ζ.re, ζ.im) v)
  -- the page in the chart
  have h13 : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ F.page
      (φ.symm (φ (P j (x' j))), 3 / 2 - zeroSign j * (1 / 2 - ε + 0)) := by
    rw [φ.left_inv k2]
    exact F.isSmoothChart_page.contMDiffOn.contMDiffAt (F.page.open_source.mem_nhds
      (D.field.page_mem j _ 0 hx0 ⟨by linarith, by positivity⟩))
  have h14 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm (φ (P j (x' j))) :=
    (contMDiffOn_symm_of_mem_maximalAtlas (mem_maximalAtlas_real hφ)).contMDiffAt
      (φ.open_target.mem_nhds (φ.map_source k2))
  have h15 : DifferentiableAt ℝ (fun y => D.σ 0 (f y)) (φ (P j (x' j))) := by
    have h16 := (D.isDiscSection.isCurveSetting.isNormalSection.contMDiff (0, _)).comp
      (φ (P j (x' j))) (f := fun y => ((0 : ℝ), F.page (φ.symm y, 3 / 2 -
        zeroSign j * (1 / 2 - ε + 0)))) (contMDiffAt_const.prodMk
          (h13.comp (φ (P j (x' j))) (h14.prodMk contMDiffAt_const)))
    simp only [h8]
    exact h16.contDiffAt.differentiableAt (by simp)
  have hPx := (hP.collar j (x' j) hx0).1
  have h16 : DifferentiableAt ℝ (fun z => φ (P j z)) (x' j) :=
    (((contMDiffOn_of_mem_maximalAtlas (mem_maximalAtlas_real hφ)).contMDiffAt
      (φ.open_source.mem_nhds k2)).comp (x' j : ℂ) hPx).contDiffAt.differentiableAt (by simp)
  have h17 : (fun y => D.σ 0 (D.field.line j (y, 0))) =ᶠ[𝓝 (x' j : ℂ)]
      (fun y => D.σ 0 (f y)) ∘ fun z => φ (P j z) := by
    filter_upwards [(isOpen_lt (f := fun x : ℂ => |x.im|) (by fun_prop) continuous_const).mem_nhds
      hx0, hPx.continuousAt.eventually_mem (φ.open_source.mem_nhds k2)] with y hy hy'
    rw [Function.comp_apply, h8, φ.left_inv hy', h7 y hy]
  rw [h2, ← h12, h10, ((h15.hasFDerivAt.comp (x' j : ℂ)
    h16.hasFDerivAt).congr_of_eventuallyEq h17).fderiv, show y₀ = φ (P j (x' j)) from k5,
    ContinuousLinearMap.comp_apply, turnFrame_apply, collarFrame, real_smul, ofReal_inv]

/-- **The wide curve of a constant disc** consists of lines at rest. -/
theorem DiscSetting.IsWideCurve.isStillCurve (hT : IsPlugDiagram a b c T) {s : FineScale w d}
    (hP : IsDiscPlan F s.handle P ν ε δ K κ ℓ l (s.start + s.room / 2 + 3 / 2) s.strip s.right
      (fun ζ => stripForm (.const (closedBall (0 : ℂ) 1) x) (ζ.re, ζ.im)) (fun j _ => x' j))
    {D : DiscSetting F s.handle P ν ε δ K κ ℓ (s.start + s.room / 2 + 3 / 2) s.strip s.right
      (fun ζ => stripForm (.const (closedBall (0 : ℂ) 1) x) (ζ.re, ζ.im)) (fun j _ => x' j) t}
    (hD : D.IsAtRest) {G : ExactField o} (hmov : D.moving = fun _ => G)
    (hξ : ∀ j, D.curve j = (D.field.guide j fun _ => x' j).curve)
    {R : RegularDisc p a b s₀ x x (.const _ x) 0} {G' : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    {ℓ₁ ℓ₂ K₁ : ℝ} (hG : IsWideFrame R P ν (fun j _ => x' j) ℓ₁ G') (hμ : 2 * D.μ ≤ ℓ₁)
    (hℓ₂ : ℓ₂ ∈ Ioc 0 (ℓ / 4)) {W : ℝ → (Fin g → ℂ) → TangentSpace 𝓘(ℝ, Fin g → ℂ) x}
    (hW : ∀ q ∈ strip, ∀ v, GLUB.fibreDeriv R.chart (q, CR.rep R.curve q) (G' q v) = W q.1 v)
    {Q : WideCurve M g} (hZ : Q.Z = ∅)
    (h : D.IsWideCurve R G' (s.axis o ι a b c T L) K₁ ℓ₂ (D.field.rayPlace s s.right)
      (D.field.rayPlace s s.strip) Q) :
    D.field.IsStillCurve s G x W (fun j t => neckCurve d (x' j) ((D.field.delay j - t) / D.μ))
      (fun j t => neckDensity d (x' j) ((D.field.delay j - t) / D.μ)) Q := by
  have hμ0 := D.pos
  have hε := hP.mem_Ioc
  have hδ : 0 < δ := hP.edge_mem_Ioc.1.trans_le hP.edge_le
  have hc : 0 < 1 - 2 * ε := by linarith [hε.2]
  have hc' : 1 - 2 * ε + 2 * D.μ ≠ 0 := by linarith
  obtain ⟨hv, hσ, -, -, -, -⟩ := h.setting_eq
  obtain ⟨r, E, π, N, N', F₁, E', k, n₁, n₂, S₀, B, m, c', hE', hr, hE, hm, hS, hleft, hright, -,
    hj⟩ := h.exists_isAtlas
  set x₁ := D.field.rayPlace s s.strip
  -- the points of the tuple
  have hpts (j : Fin g ⊕ Fin g) (s : S) :
      s ∈ points x ↔ ∃ i, zeroSign i = zeroSign j ∧ P i (x' i) = s := by
    have h1 := hP.mem_points_iff j (ℓ / 2 : ℝ) (by
      rw [ofReal_re]
      constructor <;> linarith [hP.edge_mem_Ioc.1]) s
    rwa [stripForm_const] at h1
  have haxis (j : Fin g ⊕ Fin g) : x₁ j < D.field.axisPlace 0 j ∧ D.field.axisPlace 0 j < 0 := by
    have h1 := D.field.delay_pos hμ0 (by linarith [hP.two_lt]) j
    obtain ⟨h2, h3⟩ := (hS j).point_barrier
    have h4 := (hS j).strictMono.lt_iff_lt.1 (h3.trans_lt (hP.lt.trans_eq h2.symm))
    rw [div_lt_div_iff_of_pos_right hμ0, add_lt_add_iff_left, mul_lt_mul_iff_right₀ hc] at h4
    rw [AlignedField.axisPlace, Pi.zero_apply, mul_zero, zero_sub]
    exact ⟨h4.trans (hS j).lt_axis, div_neg_of_neg_of_pos (neg_neg_of_pos h1) hc⟩
  -- the sheets and the walls
  have hsheet (j : Fin g ⊕ Fin g) (z : ℂ)
      (hz : (edgeCoord (zeroSign j) z).re ∈ Ioo (x₁ j - 4 * D.μ) ℓ₂) :
      Q.π (F₁ j z) = z ∧ ∀ b, Q.L (F₁ j z) b =
        derivMap D.field.frame D.σ (F₁ j z) (E' j z (b (j.elim id id))) := by
    rcases j with i | i
    · obtain ⟨h1, h2⟩ := hj.sheet i true z (mem_sheetPart_edgePlaces.2 hz)
      exact ⟨h1, fun b => (h2 b).1⟩
    · obtain ⟨h1, h2⟩ := hj.sheet i false z (mem_sheetPart_edgePlaces.2 hz)
      exact ⟨h1, fun b => (h2 b).1⟩
  have hwall (j : Fin g ⊕ Fin g) (z : ℂ)
      (hz : (edgeCoord (zeroSign j) z).re ∈ Ioo (x₁ j - 4 * D.μ) 0) :
      Q.m (j.elim id id) (z.re, z.im) = -zeroSign j * m j z ∧
        Q.c (j.elim id id) (z.re, z.im) = c' j z := by
    rcases j with i | i
    · have h1 := hright i z (by
        have h1 : (edgeCoord (zeroSign (.inl i : Fin g ⊕ Fin g)) z).re = 1 - z.re :=
          re_edgeCoord_edgeHandle i true z
        rw [h1] at hz
        constructor <;> linarith [hz.1, hz.2])
      simpa [zeroSign] using h1
    · have h1 := hleft i z (by
        have h1 : (edgeCoord (zeroSign (.inr i : Fin g ⊕ Fin g)) z).re = z.re :=
          re_edgeCoord_edgeHandle i false z
        rwa [h1] at hz)
      simpa [zeroSign] using h1
  -- the points of the curve
  have hcases {q : ℝ × M} (hL : Q.L q ≠ 0 ∨ Q.L' q ≠ 0) :
      (π q ∈ E ∧ ∃ s ∈ points x, F.pageMap (narrowPoint ε D.μ (π q, s)) = q) ∨
        ∃ j z, (edgeCoord (zeroSign j) z).re ∈ Ioc (x₁ j - 4 * D.μ) 0 ∧ F₁ j z = q := by
    obtain h1 | ⟨i, s, z, hz, hz', h1⟩ | ⟨-, -, h1, h2⟩ := hj.cases q
    · obtain ⟨h2, s, hs, h3⟩ | ⟨-, h2, h3⟩ := hm.exists_eq q
      · rw [stripForm_const] at hs
        exact .inl ⟨h2, s, hs, h3⟩
      · obtain ⟨-, h4, h5⟩ := hj.page q h1
        simp [h4, h5, h2, h3] at hL
    · refine .inr ⟨edgeHandle i s, z, ?_, h1⟩
      have h2 := mem_sheetPart_edgePlaces.1 hz
      refine ⟨h2.1, le_of_not_gt fun h3 => hz' ?_⟩
      replace h2 := h2.2
      rw [re_edgeCoord_edgeHandle] at h2 h3
      cases s <;> simp only [if_true, Bool.false_eq_true, if_false] at h2 h3 <;> constructor <;>
        linarith [hℓ₂.2, hP.edge_mem_Ioc.2]
    · simp [h1, h2] at hL
  refine
    { contDiffOn := fun j => ((contDiff_neckCurve d (x' j)).comp
        ((contDiff_const.sub contDiff_id).div_const D.μ)).contDiffOn
      mem_points := fun j => (hpts j _).2 ⟨j, rfl, ?_⟩
      eventually_eq_zero := fun j => ?_
      pos := fun j t => neckDensity_pos _ _ _
      page := ?_
      line := ?_
      axis := ?_
      field_eq := ?_
      cases := ?_ }
  · have h1 : d - 1 < (D.field.delay j - 0) / D.μ := by
      rw [lt_div_iff₀ hμ0]
      linarith [D.field.lt_delay j]
    rw [(neckCurve_eventuallyEq hP.two_lt (.inr h1) (x' j)).self_of_nhds,
      if_neg (by linarith [hP.two_lt])]
  · have h1 : ∀ᶠ t in 𝓝 (D.field.delay j), (D.field.delay j - t) / D.μ < 1 :=
      ((continuous_const.sub continuous_id).div_const D.μ).continuousAt.eventually_lt
        continuousAt_const (by simp)
    filter_upwards [nhdsWithin_le_nhds h1] with t ht
    rw [(neckCurve_eventuallyEq hP.two_lt (.inl ht) (x' j)).self_of_nhds, if_pos ht]
  · intro z hz φ hφ y r' hy hx f y₀
    rw [hσ]
    by_cases hz' : z ∈ Ioo (0 : ℝ) 1
    -- the pages
    · have hζ : discPlace ε D.μ z ∈ E := hE' z hz' (by simp [hZ])
      obtain ⟨h1, h2, h3⟩ := hm.page_still hT hD.section_eq hε hE hζ hφ hy hx
      obtain ⟨h4, h5, -⟩ := hj.page (0, f y₀) (by
        rw [h2, add_mul_discPlace hc.ne' hc', ofReal_re]
        exact hz')
      refine ⟨h1, by rw [h4, h2, add_mul_discPlace hc.ne' hc'], fun b => ?_⟩
      rw [h5, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h2, h3,
        hW _ (discPlace_mem_strip hε.2 hμ0 hz)]
      rfl
    -- the edges
    · obtain ⟨t', h1, -⟩ := exists_points_eq_cons_coordinate hx rfl
      have hs : φ.symm y₀ ∈ points x := h1 ▸ Multiset.mem_cons_self _ _
      obtain ⟨j₀, h2⟩ : ∃ j₀ : Fin g ⊕ Fin g, (edgeCoord (zeroSign j₀) z).re = 0 := by
        obtain ⟨q', rfl⟩ := mk_surjective x
        obtain ⟨i, -⟩ := mem_points_mk.1 hs
        rcases hz.1.eq_or_lt with h2 | h2
        · exact ⟨.inr i, by simp [edgeCoord, zeroSign, ← h2]⟩
        · have h3 : z = 1 := by_contra fun h3 => hz' ⟨h2, hz.2.lt_of_ne h3⟩
          exact ⟨.inl i, by simp [edgeCoord, zeroSign, h3]; norm_num⟩
      obtain ⟨j, h3, h4⟩ := (hpts j₀ _).1 hs
      rw [← h3] at h2
      obtain ⟨h5, h6⟩ := hsheet j z (by
        rw [h2]
        exact ⟨by linarith [haxis j], hℓ₂.1⟩)
      have h7 := (hS j).page_still hP hG hμ (i := j.elim id id) (by cases j <;> simp) (hξ j) h2 hφ
        hy hx h4.symm
      have h8 := ((hS j).mem_region z ⟨by linarith [haxis j], by linarith [hP.edge_mem_Ioc.1]⟩).2.1
      have h9 : F₁ j z = (0, f y₀) := (h7 0).1
      rw [h9] at h5 h6 h8
      refine ⟨h8, h5, fun b => (h6 b).trans ?_⟩
      rw [← h9]
      exact (h7 b).2.trans (by rw [hW _ (discPlace_mem_strip hε.2 hμ0 hz)])
  · intro j z hz i c₁ p t f
    have h1 (t' : ℝ) : (edgeCoord (zeroSign j) (z + t' * I)).re = p.re := by
      simp [edgeCoord, p]
    have h2 (t' : ℝ) := (hS j).line_still hP (hξ j) (z := z + t' * I) (z' := p) (by
      rw [h1]
      exact ⟨hz.1, by linarith [hz.2, hP.edge_mem_Ioc.1]⟩) (h1 t').symm
    have h3 (t' : ℝ) := hwall j (z + t' * I) (by
      rw [h1]
      exact ⟨by linarith [hz.1, haxis j], hz.2⟩)
    obtain ⟨h4, h5⟩ := hsheet j z ⟨by linarith [hz.1, haxis j], by linarith [hz.2, hℓ₂.1]⟩
    have h6 := ((hS j).mem_region z ⟨by linarith [hz.1, haxis j], by
      linarith [hz.2, hP.edge_mem_Ioc.1]⟩).2.1
    obtain ⟨-, h7, -, -, h8⟩ := h2 0
    simp only [ofReal_zero, zero_mul, add_zero, ofReal_im, mul_zero] at h7 h8
    rw [h7] at h4 h5 h6
    rw [hσ]
    refine ⟨h6, h4, fun t' => ?_, fun b => (h5 b).trans ?_⟩
    · obtain ⟨-, -, h9, h10, -⟩ := h2 t'
      obtain ⟨h11, h12⟩ := h3 t'
      simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero, add_im, ofReal_im,
        im_ofReal_mul, I_im, mul_one, zero_add] at h11 h12
      exact ⟨h11.trans (by rw [h9]), h12.trans h10⟩
    · rw [← h7]
      exact h8 _
  · intro j z hz i Γ τ p
    have h1 (t' : ℝ) : (edgeCoord (zeroSign j) (z + t' * I)).re =
        (edgeCoord (zeroSign j) z).re := by
      simp [edgeCoord]
    have h2 (t' : ℝ) := (hS j).axis_still hP (z := z + t' * I) (by
      rw [h1]
      exact ⟨by linarith [hz.1], hz.2⟩)
    have h3 (t' : ℝ) := hwall j (z + t' * I) (by
      rw [h1]
      exact ⟨hz.1, by linarith [hz.2, haxis j]⟩)
    obtain ⟨h4, h5⟩ := hsheet j z ⟨hz.1, by linarith [hz.2, haxis j, hℓ₂.1]⟩
    have h6 := ((hS j).mem_region z ⟨by linarith [hz.1], by
      linarith [hz.2, haxis j, hP.edge_mem_Ioc.1]⟩).2.1
    obtain ⟨-, h7, -, -, h8⟩ := h2 0
    simp only [ofReal_zero, zero_mul, add_zero, ofReal_im, mul_zero] at h7 h8
    rw [h7] at h4 h5 h6
    rw [hσ]
    refine ⟨h6, h4, fun t' => ?_, fun b => (h5 b).trans ?_⟩
    · obtain ⟨-, -, h9, h10, -⟩ := h2 t'
      obtain ⟨h11, h12⟩ := h3 t'
      simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero, add_im, ofReal_im,
        im_ofReal_mul, I_im, mul_one, zero_add] at h11 h12
      have h13 : D.field.neckTime j (z + t' * I) = τ := by simp only [AlignedField.neckTime, h1, τ]
      rw [h13] at h9 h10
      exact ⟨h11.trans (by rw [h9]), h12.trans h10⟩
    · rw [← h7]
      exact h8 _
  · intro y h0 hL
    have hB : s.handle.radius 0 < D.size := by
      linarith [s.handle.strictMono_radius (by linarith [hP.two_lt] : 0 < d + 1), D.radius_le]
    have hr0 : s.start + s.room / 2 + 3 / 2 ≤ s.handle.radius 0 := by
      linarith [hP.add_le, hP.nine_le, hP.lt, hP.add_le_tubeLength, s.handle.tubeLength_le_core,
        s.handle.le_radius 0 le_rfl]
    have h1 : (0, y) ∈ D.surface ∧
        ∀ i, y ∉ D.field.handle i '' closedBall 0 (s.start + s.room / 2 + 3 / 2) := by
      obtain ⟨h1, s', hs, h2⟩ | ⟨j, z, hz, h1⟩ := hcases hL
      · have h3 := D.isDiscSection.page_props (hr0.trans_lt hB) (D.isRaised.radius_eq ▸ D.radius_le)
          (by linarith [hP.two_lt]) hε hμ0 (fun x hx hx' => ⟨D.page_notMem x hx hx',
            (hP.isProductAt x hx hx').2⟩) (hE.mem_Ioo _ h1) (s := s') (by rwa [stripForm_const])
              (hE.mem_region _ h1 s' (by rwa [stripForm_const])).1
        rw [h2] at h3
        exact ⟨h3.1, h3.2.1⟩
      · have hz' : z ∈ edgePart j (x₁ j - 8 * D.μ) (ℓ / 4) :=
          ⟨by linarith [hz.1], by linarith [hz.2, hP.edge_mem_Ioc.1]⟩
        obtain ⟨h2, h3, -⟩ := (hS j).mem_region z hz'
        refine ⟨h1 ▸ (D.isDiscSection.eq_zero_iff _ (D.region_subset h2) fun h4 => ?_).1 h3,
          fun i => ?_⟩
        · have h5 := (hS j).norm_winding z hz'
          rw [h4, norm_zero] at h5
          exact zero_ne_one h5
        · rcases lt_or_ge (D.field.axisPlace 0 j) (edgeCoord (zeroSign j) z).re with h4 | h4
          · obtain ⟨h5, h6, -⟩ := (hS j).line_still hP (hξ j) (z := z) ⟨h4, hz'.2⟩ rfl
            rw [h1] at h6
            rw [show y = _ from congrArg Prod.snd h6]
            exact D.field.line_notMem_ball (D.isRaised.radius_eq ▸ hB)
              (D.isRaised.radius_eq ▸ hr0) h5
          · obtain ⟨h5, h6, -⟩ := (hS j).axis_still hP ⟨hz'.1, h4⟩
            rw [h1] at h6
            rw [show y = _ from congrArg Prod.snd h6]
            exact D.field.axis_notMem_ball (by linarith [hP.one_le]) ⟨h5.1, h5.2.trans_lt hB⟩ i j
    obtain ⟨k, hk, h2⟩ := (D.isDiscSection.eventually_field_eq (0, y) h1.1 h1.2).self_of_nhds
    exact ⟨k, hk, by rw [hv]; simpa only [hmov] using h2⟩
  · intro y h0 hL
    have hpage (z : ℂ) (p : S) : (F.pageMap (ε + (1 - 2 * ε) * z.re, p)).2 =
        (F.pageMap (ε + (1 - 2 * ε : ℝ) * z, p)).2 := by
      simp [PlugField.pageMap, discMap]
    obtain ⟨h1, s', hs, h2⟩ | ⟨j, z, hz, h1⟩ := hcases hL
    · obtain ⟨z, hz⟩ : ∃ z, discPlace ε D.μ z = π (0, y) := ⟨_, discPlace_add_mul hc.ne' hc' _⟩
      have h3 := hE.mem_Ioo _ h1
      rw [← hz] at h2 h3
      rw [re_discPlace, mul_div_cancel₀ _ hc'] at h3
      refine .inl ⟨z.re, ⟨by nlinarith [h3.1], by nlinarith [h3.2]⟩, s', hs, ?_⟩
      rw [hpage, ← narrowPoint_discPlace hc', h2]
    · rcases hz.2.eq_or_lt with h0 | h0
      · refine .inl ⟨z.re, ?_, P j (x' j), (hpts j _).2 ⟨j, rfl, rfl⟩, ?_⟩
        · simp only [edgeCoord] at h0
          rcases zeroSign_eq j with h | h <;> rw [h] at h0 <;> constructor <;> linarith
        · have h3 := (hS j).page z ⟨h0.ge, by linarith [hP.edge_mem_Ioc.1]⟩
          rw [hpage, ← h3, h1]
      · refine .inr ⟨j, z.re, ?_⟩
        rcases lt_or_ge (D.field.axisPlace 0 j) (edgeCoord (zeroSign j) z).re with h4 | h4
        · obtain ⟨-, h6, -⟩ := (hS j).line_still hP (hξ j) (z := z)
            ⟨h4, by linarith [hP.edge_mem_Ioc.1]⟩ rfl
          rw [h1] at h6
          exact .inl ⟨⟨h4, h0⟩, (congrArg Prod.snd h6).symm⟩
        · obtain ⟨-, h6, -⟩ := (hS j).axis_still hP (z := z) ⟨by linarith [hz.1], h4⟩
          rw [h1] at h6
          exact .inr ⟨⟨hz.1, h4⟩, (congrArg Prod.snd h6).symm⟩

/-- **The wide curves at rest** consist of lines at rest. -/
theorem AlignedField.IsRestingCurve.isStillCurve (hT : IsPlugDiagram a b c T) {A : Set M}
    {H : Handle w d} {μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d}
    {u : (y : M) → TangentSpace (𝓡 3) y} {G : ExactField o}
    {W : ℝ → (Fin g → ℂ) → TangentSpace 𝓘(ℝ, Fin g → ℂ) x} {X : WideCurve M g}
    (h : N.IsRestingCurve s u G x x' W X) (hμ : 10 * μ ≤ ε * δ) :
    N.IsStillCurve s G x W (fun j t => neckCurve d (x' j) ((N.delay j - t) / μ))
      (fun j t => neckDensity d (x' j) ((N.delay j - t) / μ)) X := by
  obtain ⟨hZ, K, κ, ℓ, t, K₁, D, p, _, R, G', hP, -, hℓ, ⟨rfl, rfl, rfl, rfl, hN⟩, hD, -, hmov, hξ,
    hG, hW, h⟩ := h
  obtain rfl := eq_of_heq hN
  have hμ0 := D.pos
  exact h.isStillCurve hT hP hD hmov hξ hG (by linarith) ⟨by linarith, by
    linarith [hP.edge_mem_Ioc.1]⟩ hW hZ

end SeibergWitten.HeegaardPlug
