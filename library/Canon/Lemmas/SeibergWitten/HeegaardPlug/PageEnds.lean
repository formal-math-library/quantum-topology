/-
The pages of a holomorphic disc at its ends.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.DiscEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageLifts
import Canon.Lemmas.SeibergWitten.VortexSurface.UniformZeros

/-!
# The pages of a disc at its ends

A holomorphic disc tends to a constant disc at each of its ends. The points of its surface in the
pages of a plug tend to those of the constant disc, and the normal fields in a frame that has a
limit tend to normal fields of the constant disc.

## Main result

* `SeibergWitten.HeegaardPlug.DiscSetting.IsMotionMap.tendsto_pages`: **the pages at the ends.**
-/

open Complex EmbeddedContact Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Metric
open SeibergWitten.LargeField SeibergWitten.VortexPosition SeibergWitten.VortexSurface Set Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff ENNReal Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Sections

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {σ : ℝ → Y → ℍ[ℝ]}
  (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
include he hσ

/-- The derivative of a section at late times. -/
private theorem tendsto_derivMap {x : Y → ℍ[ℝ]} {ς : ℤˣ}
    (h : HasEnd e x fun t => σ (((ς : ℤ) : ℝ) * t)) (hx : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x)
    {ι : Type*} {l : Filter ι} {p : ι → ℝ × Y} {p₀ : ℝ × Y}
    (hp : Tendsto (fun i => ((ς : ℤ) : ℝ) * (p i).1) l atTop)
    (hp' : Tendsto (fun i => (p i).2) l (𝓝 p₀.2)) :
    Tendsto (fun i => derivMap e σ (p i)) l (𝓝 (derivMap e (fun _ => x) p₀)) := by
  set c : ℝ := ((ς : ℤ) : ℝ)
  have hc : c * c = 1 := by
    rcases Int.units_eq_one_or ς with rfl | rfl <;> simp [c]
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ (c * p.1) p.2 :=
    hσ.comp ((contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd)
  have h2 (f : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) (k : Fin 4) : pathDeriv e f t y (unit k) =
      ∑ j, ⟪normalVector e f t y (unit j), unit k⟫ • unit j := by
    simp only [fun j => inner_normalVector (e := e) (σ := f) (t, y) (unit j) (unit k)]
    rw [sum_inner_unit_smul, derivMap_apply]
  have h3 (k : Fin 4) : Tendsto (fun i => pathDeriv e (fun t => σ (c * t)) (c * (p i).1) (p i).2
      (unit k)) l (𝓝 (pathDeriv e (fun _ => x) 0 p₀.2 (unit k))) := by
    simp_rw [h2]
    exact tendsto_finsetSum _ fun j _ => ((h.tendsto_normalVector (he := he) h1 hx hp hp'
      tendsto_const_nhds).inner tendsto_const_nhds).smul_const _
  have h4 (k : Fin 4) : Tendsto (fun i => pathDeriv e σ (p i).1 (p i).2 (unit k)) l
      (𝓝 (pathDeriv e (fun _ => x) p₀.1 p₀.2 (unit k))) := by
    refine Fin.cases ?_ (fun k => ?_) k
    · have h4 := (h3 0).const_smul c
      simp only [pathDeriv_unit_zero, deriv_const, smul_zero] at h4 ⊢
      refine h4.congr fun i => ?_
      rw [deriv_comp_mul_left c (fun t => σ t (p i).2), smul_smul, hc, one_smul, ← mul_assoc, hc,
        one_mul]
    · have h4 := h3 k.succ
      simp only [pathDeriv_unit_succ, ← mul_assoc, hc, one_mul] at h4 ⊢
      exact h4
  exact tendsto_finsetSum _ fun k _ => ((ContinuousLinearMap.smulRightL ℝ ℍ[ℝ] ℍ[ℝ]
    (innerSL ℝ (unit k))).continuous.tendsto _).comp (h4 k)

/-- The derivative of a section in one of two coordinates. -/
private theorem fderiv_section_eq {G : ℂ × ℂ → ℝ × Y} {a : ℂ × ℂ}
    (hG : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G a) :
    fderiv ℝ (fun v => σ (G (a.1, v)).1 (G (a.1, v)).2) a.2 =
      (derivMap e σ (G a)).comp ((boxQuaternion he G a).comp (.inr ℝ ℂ ℂ)) := by
  have h1 : DifferentiableAt ℝ (fun y => σ (G y).1 (G y).2) (a.1, a.2) :=
    mdifferentiableAt_iff_differentiableAt.1 ((hσ.mdifferentiableAt (by simp)).comp _ hG)
  refine ContinuousLinearMap.ext fun b => ?_
  refine (DFunLike.congr_fun (h1.hasFDerivAt.comp a.2
    (hasFDerivAt_prodMk_right a.1 a.2)).fderiv b).trans ?_
  exact (derivMap_eq_fderiv hσ hG ((boxDeriv_eq_mfderiv hG _).symm.trans
    (tangentVector_boxQuaternion (he := he) G _ _).symm)).symm

/-- The derivative of a section in coordinates, at late times. -/
private theorem tendsto_fderiv_section {x : Y → ℍ[ℝ]} {ς : ℤˣ}
    (h : HasEnd e x fun t => σ (((ς : ℤ) : ℝ) * t)) (hx : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x)
    {l : Filter ℂ} {G : ℂ × ℂ → ℝ × Y} {v : ℂ → ℂ} {s w : ℂ}
    (h1 : Tendsto (fun ζ => ((ς : ℤ) : ℝ) * (G (ζ, v ζ)).1) l atTop)
    (h2 : Tendsto (fun ζ => (G (ζ, v ζ)).2) l (𝓝 (G (s, w)).2))
    (h3 : Tendsto (fun ζ => boxQuaternion he G (ζ, v ζ)) l (𝓝 (boxQuaternion he G (s, w))))
    (h4 : ∀ᶠ ζ in l, MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (ζ, v ζ))
    (h5 : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (s, w)) :
    Tendsto (fun ζ => fderiv ℝ (fun y => σ (G (ζ, y)).1 (G (ζ, y)).2) (v ζ)) l
      (𝓝 (fderiv ℝ (fun y => x (G (s, y)).2) w)) := by
  rw [show fderiv ℝ (fun y => x (G (s, y)).2) w = _ from fderiv_section_eq he
    (σ := fun _ => x) (hx.comp contMDiff_snd) h5]
  exact Tendsto.congr' (h4.mono fun ζ h => (fderiv_section_eq he hσ h).symm)
    (Gauge.tendsto_clm_comp (tendsto_derivMap he hσ h hx h1 h2)
      (Gauge.tendsto_clm_comp h3 tendsto_const_nhds))

omit hσ in
/-- The tangent vector of a graph in two coordinates. -/
private theorem mfderiv_graph {G : ℂ × ℂ → ℝ × Y} {v : ℂ → ℂ} {ζ : ℂ}
    (hG : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (ζ, v ζ))
    (hv : DifferentiableAt ℝ v ζ) :
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun ζ => G (ζ, v ζ)) ζ (1 : ℂ) =
      tangentVector e (G (ζ, v ζ)) (boxQuaternion he G (ζ, v ζ) (1, fderiv ℝ v ζ 1)) := by
  have h1 := hG.hasMFDerivAt.comp ζ (f := fun ζ => (ζ, v ζ))
    ((hasFDerivAt_id (𝕜 := ℝ) ζ).prodMk hv.hasFDerivAt).hasMFDerivAt
  exact (DFunLike.congr_fun h1.mfderiv (1 : ℂ)).trans ((boxDeriv_eq_mfderiv hG _).symm.trans
    (tangentVector_boxQuaternion (he := he) G _ _).symm)

end Sections

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- The pages at late times, with their derivatives. -/
private theorem PlugField.tendsto_boxQuaternion (F : PlugField o ι a b c thin T L) {ε μ : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hμ : 0 < μ)
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {s₀ : ℝ}
    (hs₀ : ε - μ + (1 - 2 * ε + 2 * μ) * s₀ ∈ Ioo ε (1 - ε)) {w : ℂ} (hw : w ∈ φ.target)
    (h0 : φ.symm w ≠ c.symm 0) :
    let G (x : ℂ × ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (x.1, φ.symm x.2))
    Function.Injective (boxQuaternion he G (s₀, w)) ∧
      ∀ {l : Filter ℂ} {v : ℂ → ℂ} {ς : ℤˣ}, Tendsto re l (𝓝 s₀) →
        Tendsto (fun ζ => ((ς : ℤ) : ℝ) * ζ.im) l atTop → Tendsto v l (𝓝 w) →
        Tendsto (fun ζ => ((ς : ℤ) : ℝ) * (G (ζ, v ζ)).1) l atTop ∧
        Tendsto (fun ζ => (G (ζ, v ζ)).2) l (𝓝 (G (s₀, w)).2) ∧
        Tendsto (fun ζ => boxQuaternion he G (ζ, v ζ)) l (𝓝 (boxQuaternion he G (s₀, w))) := by
  intro G
  set k : ℝ := 1 - 2 * ε + 2 * μ with hk
  have hk0 : 0 < k := by linarith [hε.2]
  let f (x : ℂ × ℂ) : ℝ × M := F.pageMap (x.1, φ.symm x.2)
  let U : Set (S × ℝ) := {q ∈ F.page.source | q.2 ∈ Ioo (1 + ε) (2 - ε)}
  let V : Set (ℂ × ℂ) := {x | x.2 ∈ φ.target ∧ (φ.symm x.2, 2 - x.1.re) ∈ U}
  have hf : IsBox (leftMul F.isFrame F.field) V f fun _ => I • ContinuousLinearMap.id ℝ _ :=
    F.toExactField.isBox_discMap F.isSmoothChart_page (fun q hq => hq.1)
      (fun q hq => (hF q hq.1 hq.2).1) (fun q hq => (hF q hq.1 hq.2).2) hφ
  have hV : IsOpen V := by
    have h1 : ContinuousOn (fun x : ℂ × ℂ => (φ.symm x.2, 2 - x.1.re)) (Prod.snd ⁻¹' φ.target) :=
      (φ.continuousOn_symm.comp continuousOn_snd fun _ hx => hx).prodMk (by fun_prop)
    exact h1.isOpen_inter_preimage (φ.open_target.preimage continuous_snd)
      (F.page.open_source.inter (isOpen_Ioo.preimage continuous_snd))
  -- the coordinates of the narrow strip
  let A : ℂ × ℂ →L[ℝ] ℂ × ℂ := ((k : ℂ) • ContinuousLinearMap.fst ℝ ℂ ℂ).prod (.snd ℝ ℂ ℂ)
  let q (ζ v : ℂ) : ℂ × ℂ := ((ε - μ + k * ζ.re : ℝ), v)
  have hq₀ : q s₀ w ∈ V := by
    refine ⟨hw, mem_page_source_of_mem_Ioo h0 ?_, ?_⟩ <;>
    · simp only [q, ofReal_re]
      constructor <;> linarith [hs₀.1, hs₀.2, hε.1]
  have hG (ζ v : ℂ) : G (ζ, v) = raise (k * ζ.im) (f (q ζ v)) := by
    simp [G, f, q, raise, PlugField.pageMap, discMap, narrowPoint, hk]
    ring
  have hB (ζ v : ℂ) (h : q ζ v ∈ V) :
      boxQuaternion he G (ζ, v) = (boxQuaternion he f (q ζ v)).comp A := by
    let ψ (x : ℂ × ℂ) : ℂ × ℂ := ((ε - μ : ℝ) + k * (x.1 - ζ.im * I), x.2)
    have h1 : ψ (ζ, v) = q ζ v := by
      refine Prod.ext ?_ rfl
      have h2 : ζ - ζ.im * I = ζ.re := by
        nth_rw 1 [← re_add_im ζ]
        ring
      simp [ψ, q, h2]
    have h2 : HasFDerivAt ψ A (ζ, v) :=
      (((hasFDerivAt_fst.sub_const _).const_mul (k : ℂ)).const_add _).prodMk hasFDerivAt_snd
    have h3 : G = fun x => raise (k * ζ.im) (f (ψ x)) := by
      funext x
      simp [G, f, ψ, raise, PlugField.pageMap, discMap, narrowPoint, hk]
      ring
    have h4 := boxQuaternion_raise_comp (he := he) (Φ := f) (ψ := ψ) (p := (ζ, v)) (k * ζ.im)
      (by rw [h1]; exact (hf.contMDiffOn.contMDiffAt (hV.mem_nhds h)).of_le (by simp))
      h2.differentiableAt
    rw [h2.fderiv, h1] at h4
    exact (congrArg (fun G => boxQuaternion he G (ζ, v)) h3).trans h4
  refine ⟨?_, fun {l v ς} hre him hv => ?_⟩
  · rw [hB s₀ w hq₀]
    refine (boxQuaternion_injective (hf.injective_boxDeriv _ hq₀)).comp fun x y hxy => ?_
    exact Prod.ext (mul_left_cancel₀ (ofReal_ne_zero.2 hk0.ne') (congrArg Prod.fst hxy))
      (congrArg Prod.snd hxy :)
  · have h1 : Tendsto (fun ζ => q ζ (v ζ)) l (𝓝 (q s₀ w)) := Tendsto.prodMk_nhds
      ((continuous_ofReal.tendsto _).comp (tendsto_const_nhds.add (hre.const_mul k))) hv
    have h2 : Tendsto (fun ζ => f (q ζ (v ζ))) l (𝓝 (f (q s₀ w))) :=
      (hf.contMDiffOn.contMDiffAt (hV.mem_nhds hq₀)).continuousAt.tendsto.comp h1
    refine ⟨?_, ?_, ?_⟩
    · refine ((h2.fst_nhds.const_mul ((ς : ℤ) : ℝ)).add_atTop
        (him.const_mul_atTop hk0)).congr fun ζ => ?_
      simp only [hG, raise]
      ring
    · simp only [hG]
      exact h2.snd_nhds
    · rw [hB s₀ w hq₀]
      refine Tendsto.congr' ((h1.eventually (hV.mem_nhds hq₀)).mono fun ζ hζ => (hB _ _ hζ).symm) ?_
      exact Gauge.tendsto_clm_comp (((continuousOn_boxQuaternion hV hf.contMDiffOn).continuousAt
        (hV.mem_nhds hq₀)).tendsto.comp h1) tendsto_const_nhds

variable [Nonempty S] {p : ℝ≥0∞} [Fact (1 ≤ p)] {x y : SymmetricProductSpace S g}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {n : ℕ}
  {F : PlugField o ι a b c thin T L} {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ t : ℝ} {f : Fin g ⊕ Fin g → ℂ → ℂ}

/-- **The pages of a disc come to rest at its ends.** The points of the disc near a point of the
limit `z` and the normal fields there, in a frame `G` with the limit `Λ₀`, tend to those of the
constant disc. -/
theorem DiscSetting.IsMotionMap.tendsto_pages {s : S} (R : RegularDisc p a b s x y u n)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t}
    {x₁ r : ℝ} {E : Set ℂ} (hE : D.IsOverPages x₁ r E) {π : ℝ × M → ℂ}
    {N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]} (hm : D.IsMotionMap R.chart R.curve E π N N')
    {ς : ℤˣ} {z : SymmetricProductSpace S g} (hz : ς = 1 ∧ z = y ∨ ς = -1 ∧ z = x)
    {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} {Λ₀ : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    (hG : ConvergesAtEnd (fun q => ((Transverse.chartRep R.chart (complexStructurePath _)
      (CR.rep R.curve)).frameInChart z q).comp (G q)) Λ₀ ς) {σ₀ : M → ℍ[ℝ]}
    (hσ₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ σ₀)
    (hσ : HasEnd D.field.frame σ₀ fun t => D.σ (((ς : ℤ) : ℝ) * t))
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {c' : ℂ} {r' : ℝ}
    (hc : closedBall c' r' ⊆ φ.target) (hzφ : z ∈ onePoint φ c' r' g) {s₀ : ℝ}
    (hΛ₀ : ContinuousAt Λ₀ s₀)
    (hs₀ : ∀ᶠ ζ in comap re (𝓝 s₀) ⊓ comap (fun ζ => ((ς : ℤ) : ℝ) * ζ.im) atTop, ζ ∈ E) :
    let l := comap re (𝓝 s₀) ⊓ comap (fun ζ => ((ς : ℤ) : ℝ) * ζ.im) atTop
    let w : ℂ := c' + coordinate φ c' r' z
    let Q (ζ v : ℂ) : ℝ × M := F.pageMap (narrowPoint ε D.μ (ζ, φ.symm v))
    let p (ζ : ℂ) : ℝ × M := Q ζ (c' + coordinate φ c' r' (stripForm u (ζ.re, ζ.im)))
    let Λ : (Fin g → ℂ) →L[ℝ] ℍ[ℝ] := (fderiv ℝ (fun v => σ₀ (Q s₀ v).2) w).comp
      ((fderiv ℝ (fun v => coordinate φ c' r' ((extChartAt 𝓘(ℝ, Fin g → ℂ) z).symm v))
        (extChartAt 𝓘(ℝ, Fin g → ℂ) z z)).comp (Λ₀ s₀))
    Tendsto (fun ζ => (p ζ).2) l (𝓝 (Q s₀ w).2) ∧
      Tendsto (fun ζ => (N (p ζ)).comp (G (ζ.re, ζ.im))) l (𝓝 Λ) ∧ ∃ h : ℍ[ℝ], h ≠ 0 ∧
        mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun ζ => Q ζ w) s₀ (1 : ℂ) =
          tangentVector D.field.frame (Q s₀ w) h ∧
        Tendsto (fun ζ => (N' (p ζ)).comp (G (ζ.re, ζ.im))) l
          (𝓝 ((ContinuousLinearMap.mul ℝ ℍ[ℝ] h⁻¹).comp Λ)) := by
  intro l w Q p Λ
  have hε := hP.mem_Ioc
  have hF (x : S × ℝ) (hx : x ∈ F.page.source) (hx' : x.2 ∈ Ioo (1 + ε) (2 - ε)) :=
    (hP.isProductAt x hx hx').1
  have hσs := D.isDiscSection.isCurveSetting.isNormalSection.contMDiff
  have hre : Tendsto re l (𝓝 s₀) := tendsto_comap.mono_left inf_le_left
  have him : Tendsto (fun ζ => ((ς : ℤ) : ℝ) * ζ.im) l atTop := tendsto_comap.mono_left inf_le_right
  have hl : Tendsto (fun T : ℝ => (⟨s₀, ((ς : ℤ) : ℝ) * T⟩ : ℂ)) atTop l := by
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 tendsto_const_nhds,
      tendsto_comap_iff.2 (tendsto_id.congr fun T => ?_)⟩
    rcases Int.units_eq_one_or ς with rfl | rfl <;> simp
  have := hl.neBot
  have hs₁ : ε - D.μ + (1 - 2 * ε + 2 * D.μ) * s₀ ∈ Ioo ε (1 - ε) := by
    obtain ⟨T, hT⟩ := (hl.eventually hs₀).exists
    exact hE.mem_Ioo _ hT
  have hst : ∀ᶠ ζ in l, ζ ∈ verticalStrip 0 1 := hs₀.mono fun ζ hζ => hE.mem_strip hε ζ hζ
  -- the tuples at the end
  have hu := R.tendsto_stripForm hz hst him
  obtain ⟨hv', hv, hv₀⟩ := R.tendsto_fderiv_coordinate hz hst him hφ hc hzφ
  have hB := R.tendsto_pointVelocity hz hst him hφ hc hzφ hG hΛ₀ hre
  have hq : ∀ᶠ ζ in l, stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r' g :=
    hu.eventually ((isOpen_onePoint hc).mem_nhds hzφ)
  have hw0 : φ.symm w ≠ c.symm 0 := by
    obtain ⟨z', -, h1, h2⟩ := hP.exists_limit ((ς : ℤ) : ℝ) (by
      rcases Int.units_eq_one_or ς with rfl | rfl <;> simp)
    have h3 : Tendsto (fun ζ : ℂ => stripForm u (ζ.re, ζ.im)) l (𝓝 z') := fun U hU => by
      obtain ⟨R₀, hR₀⟩ := h2 U hU
      refine mem_map.2 ?_
      filter_upwards [hst, him.eventually_gt_atTop R₀] with ζ h8 h9 using hR₀ ζ h8 h9
    obtain rfl := tendsto_nhds_unique h3 hu
    obtain ⟨t', h4, -⟩ := exists_points_eq_cons_coordinate hzφ rfl
    exact fun h => h1 (h ▸ h4 ▸ Multiset.mem_cons_self _ _)
  -- the pages
  have hwφ := (add_coordinate_mem hzφ).1
  let G₁ (x : ℂ × ℂ) : ℝ × M := F.pageMap (narrowPoint ε D.μ (x.1, φ.symm x.2))
  obtain ⟨hinj, hlim⟩ := F.tendsto_boxQuaternion hε D.pos hP.isProductAt D.field.isFrame hφ hs₁ hwφ
    hw0
  obtain ⟨k1, k2, k3⟩ := hlim hre him hv
  have hd₀ := (mdifferentiableAt_page F hε hF (ζ := s₀) hs₁ hφ hwφ hw0).1
  have hd : ∀ᶠ ζ in l, MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G₁
      (ζ, c' + coordinate φ c' r' (stripForm u (ζ.re, ζ.im))) := by
    filter_upwards [hs₀, hq] with ζ h1 h2
    obtain ⟨t', h3, -⟩ := exists_points_eq_cons_coordinate h2 rfl
    exact (mdifferentiableAt_page F hε hF (hE.mem_Ioo ζ h1) hφ (add_coordinate_mem h2).1
      (hE.mem_region ζ h1 _ (h3 ▸ Multiset.mem_cons_self _ _)).1).1
  have hN : Tendsto (fun ζ => (N (p ζ)).comp (G (ζ.re, ζ.im))) l (𝓝 Λ) := by
    have h1 := tendsto_fderiv_section D.field.isFrame hσs hσ hσ₀ k1 k2 k3 hd hd₀
    refine Tendsto.congr' ?_ (Gauge.tendsto_clm_comp h1 hB)
    filter_upwards [hs₀, hq] with ζ h2 h3
    rw [(hm.eq_pageMotion ζ h2 φ hφ c' r' hc h3).2.1]
    rfl
  have hh := (isBoundedBilinearMap_apply.continuous.tendsto (_, _)).comp
    (k3.prodMk_nhds ((tendsto_const_nhds (x := (1 : ℂ))).prodMk_nhds hv₀))
  have hh₀ : boxQuaternion D.field.isFrame G₁ (s₀, w) (1, 0) ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 fun h => one_ne_zero (congrArg Prod.fst h)
  refine ⟨k2, hN, _, hh₀, ?_, ?_⟩
  · refine (mfderiv_graph D.field.isFrame (v := fun _ => w) hd₀ (differentiableAt_const w)).trans ?_
    rw [fderiv_fun_const]
    rfl
  · refine Tendsto.congr' ?_ (Gauge.tendsto_clm_comp
      (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).continuous.tendsto _).comp (hh.inv₀ hh₀)) hN)
    filter_upwards [hs₀, hq, hd, hv'] with ζ h2 h3 h4 h5
    obtain ⟨-, h6, h, h7, h8, h9⟩ := hm.eq_pageMotion ζ h2 φ hφ c' r' hc h3
    have h10 := injective_tangentVector D.field.isFrame
      (h8.symm.trans (mfderiv_graph D.field.isFrame h4 h5))
    refine ContinuousLinearMap.ext fun X => ?_
    have h11 := h9 (G (ζ.re, ζ.im) X)
    rw [← h6] at h11
    exact (congrArg₂ (fun a b => a⁻¹ * b) h10.symm h11.symm).trans (inv_mul_cancel_left₀ h7 _)

end SeibergWitten.HeegaardPlug
