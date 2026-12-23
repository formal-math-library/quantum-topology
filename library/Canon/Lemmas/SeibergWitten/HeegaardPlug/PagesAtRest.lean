/-
The motions over a constant disc do not see the time.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeExists
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscOverPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideRegion

/-!
# The pages of a constant disc

The surface of a constant disc is a product with the line. In a frame along the disc that does not
change with the time, the motions of its tuple are normal fields that do not change, either.

## Main results

* `SeibergWitten.HeegaardPlug.pointVelocity_eq_mfderiv`: the motion of one point of a tuple.
* `SeibergWitten.HeegaardPlug.DiscSetting.IsMotionMap.eq_of_static`: **the pages of a constant disc
  are at rest**.
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.Orientation FloerAnalysis.TR
open HeegaardFloer Manifold Metric SeibergWitten.DiscSurface SeibergWitten.VortexSurface Set
open SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff ENNReal Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **The velocity of a point** of the tuple `z` is a linear function of the velocity of the tuple.
The point is the only one in a disc of the chart `φ`. -/
theorem pointVelocity_eq_mfderiv {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {Tα Tβ : Set (SymmetricProductSpace S d)}
    {x y z : SymmetricProductSpace S d} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ}
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {c : ℂ} {r : ℝ}
    (hc : closedBall c r ⊆ φ.target) (hz : z ∈ onePoint φ c r d) {q : (ℝ × ℝ) × (Fin d → ℂ)}
    (hq : q ∈ V) (hqz : Φ q = z) (v : Fin d → ℂ) : pointVelocity Φ φ c r q v =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) (coordinate φ c r) z (GLUB.fibreDeriv Φ q v) := by
  subst hqz
  have h3 : HasMFDerivAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ q
      (GLUB.flatDeriv (E := Fin d → ℂ) Φ q) :=
    ((h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hq)).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have h4 : HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) (fun v => (q.1, v)) q.2
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ)) :=
    (hasFDerivAt_prodMk_right q.1 q.2).hasMFDerivAt
  let K : (Fin d → ℂ) →L[ℝ] ℂ := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) (coordinate φ c r) (Φ q)
  have h5 : HasFDerivAt (fun v => coordinate φ c r (Φ (q.1, v)))
      (K.comp (GLUB.fibreDeriv Φ q)) q.2 :=
    hasMFDerivAt_iff_hasFDerivAt.1 ((mdifferentiableAt_coordinate hφ hc hz).hasMFDerivAt.comp q.2
      (f := fun v => Φ (q.1, v)) (HasMFDerivAt.comp q.2 (g := Φ) (f := fun v => (q.1, v)) h3 h4))
  rw [pointVelocity, h5.fderiv]
  rfl

/-- If the translation by `w` is a motion of the time for a map, its derivatives have the same
components at both places. -/
private theorem eq_of_shift {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {f : ℂ → ℝ × Y} {w : ℂ} {t : ℝ}
    (hf : ∀ z, f (z + w) = ((f z).1 + t, (f z).2)) {z : ℂ} {h h' : ℍ[ℝ]} (h0 : h ≠ 0) (h0' : h' ≠ 0)
    (hh : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) f z (1 : ℂ) = tangentVector e (f z) h)
    (hh' : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) f (z + w) (1 : ℂ) =
      tangentVector e (f (z + w)) h') : h' = h := by
  have h1 {z : ℂ} {h : ℍ[ℝ]} (h0 : h ≠ 0)
      (hh : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) f z (1 : ℂ) = tangentVector e (f z) h) :
      ∃ D : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3),
        HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) f z D ∧ D 1 = tangentVector e (f z) h := by
    refine ⟨_, MDifferentiableAt.hasMFDerivAt ?_, hh⟩
    by_contra h1
    refine h0 (injective_tangentVector he (p := f z) (hh.symm.trans ?_))
    rw [mfderiv_zero_of_not_mdifferentiableAt h1]
    simp [tangentVector]
    rfl
  obtain ⟨D, hD, hD1⟩ := h1 h0 hh
  obtain ⟨D', hD', hD1'⟩ := h1 h0' hh'
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => z + w) z (.id ℝ ℂ) :=
    ((hasFDerivAt_id (𝕜 := ℝ) z).add_const w).hasMFDerivAt
  have h3 : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun p : ℝ × Y => (p.1 + t, p.2)) (f z)
      ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).prod (.snd ℝ _ _)) :=
    (((hasFDerivAt_id (𝕜 := ℝ) (f z).1).add_const t).hasMFDerivAt.comp (f z)
      (hasMFDerivAt_fst (f z))).prodMk (hasMFDerivAt_snd (f z))
  have h4 : f ∘ (fun z => z + w) = (fun p : ℝ × Y => (p.1 + t, p.2)) ∘ f := funext hf
  have h5 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (f ∘ fun z => z + w) z (D'.comp (.id ℝ ℂ)) :=
    hD'.comp z h2
  rw [h4] at h5
  have h6 := hasMFDerivAt_unique h5 (h3.comp z hD)
  have h7 : D' 1 = D 1 := DFunLike.congr_fun h6 (1 : ℂ)
  refine injective_tangentVector he (p := f (z + w)) (hD1'.symm.trans (h7.trans (hD1.trans ?_)))
  rw [hf]
  rfl

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ a₀ a₁ b₁ t : ℝ} {X : Fin g ⊕ Fin g → ℂ → ℂ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : S} {x : SymmetricProductSpace S g}

/-- The motions over a constant disc, at a point of its tuple. -/
theorem pageMotion_const (F : PlugField o ι a b c thin T L)
    (R : RegularDisc p a b s x x (.const _ x) 0) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {c' : ℂ} {r : ℝ} (hc : closedBall c' r ⊆ φ.target)
    (hx : x ∈ onePoint φ c' r g) (ε μ : ℝ) (σ : ℝ → M → ℍ[ℝ]) {z : ℂ} (hz : z ∈ verticalStrip 0 1)
    (v : Fin g → ℂ) : pageMotion F ε μ σ R.chart (.const _ x) R.curve φ c' r z v =
      fderiv ℝ (fun y => σ (F.pageMap (narrowPoint ε μ (z, φ.symm y))).1
        (F.pageMap (narrowPoint ε μ (z, φ.symm y))).2) (c' + coordinate φ c' r x)
          (mfderiv 𝓘(ℝ, Fin g → ℂ) 𝓘(ℝ, ℂ) (coordinate φ c' r) x
            (GLUB.fibreDeriv R.chart ((z.re, z.im), CR.rep R.curve (z.re, z.im)) v)) := by
  have h1 : (z.re, z.im) ∈ strip := ⟨Ioo_subset_Icc_self hz, mem_univ _⟩
  have h2 := pointVelocity_eq_mfderiv R.isDiscChart hφ hc hx
    (q := ((z.re, z.im), CR.rep R.curve (z.re, z.im)))
    (R.isDiscChart.subset_source ⟨h1, R.isSectionOf.mem_ball _⟩)
    ((R.isSectionOf.2 _ h1).symm.trans (stripForm_const x _)) v
  rw [pageMotion, ContinuousLinearMap.comp_apply, h2, stripForm_const]

/-- **The pages of a constant disc are at rest**: in a frame `G` that does not change with the time,
the motions over the disc do not see the time. -/
theorem DiscSetting.IsMotionMap.eq_of_static (hT : IsPlugDiagram a b c T)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁
      (fun ζ => stripForm (.const (closedBall (0 : ℂ) 1) x) (ζ.re, ζ.im)) X t}
    (hσ : ∀ r, D.σ r = D.σ 0) (hε : ε ∈ Ioc 0 (1 / 4))
    {R : RegularDisc p a b s x x (.const _ x) 0} {r : ℝ} {E : Set ℂ} {π : ℝ × M → ℂ}
    {N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]} (hE : D.IsOverPages (8 * D.μ) r E)
    (hm : D.IsMotionMap R.chart R.curve E π N N')
    (hE' : ∀ z : ℂ, z.re ∈ Ioo 0 1 → discPlace ε D.μ z ∈ E)
    {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    {W : ℝ → (Fin g → ℂ) → TangentSpace 𝓘(ℝ, Fin g → ℂ) x}
    (hG : ∀ q ∈ strip, ∀ v, GLUB.fibreDeriv R.chart (q, CR.rep R.curve q) (G q v) = W q.1 v) :
    let k₀ : ℝ := (1 - 2 * ε + 2 * D.μ) / (1 - 2 * ε)
    let π₀ (p : ℝ × M) : ℂ := (-D.μ / (1 - 2 * ε) : ℝ) + k₀ * π p
    ∀ (r : ℝ) (y : M), (π₀ (r, y)).re ∈ Ioo 0 1 → ∀ r' : ℝ,
      π₀ (r', y) = ⟨(π₀ (r, y)).re, r' / (1 - 2 * ε)⟩ ∧
        (N (r', y)).comp (G ((π (r', y)).re, (π (r', y)).im)) =
          (N (r, y)).comp (G ((π (r, y)).re, (π (r, y)).im)) ∧
        ∀ v, N' (r', y) (G ((π (r', y)).re, (π (r', y)).im) (I • v)) =
          N' (r, y) (G ((π (r, y)).re, (π (r, y)).im) (I • v)) := by
  intro k₀ π₀ r₁ y hy r₂
  have hμ := D.pos
  have hc₀ : 0 < 1 - 2 * ε := by linarith [hε.2]
  have hc₁ : 0 < 1 - 2 * ε + 2 * D.μ := by linarith
  have hc₀' : ((1 - 2 * ε : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hc₀.ne'
  have hc₁' : ((1 - 2 * ε + 2 * D.μ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hc₁.ne'
  -- the place at the other time
  let ζ := π (r₁, y)
  let w : ℂ := ((r₂ - r₁) / (1 - 2 * ε + 2 * D.μ) : ℝ) * I
  have h1 (a : ℝ) : discPlace ε D.μ (π₀ (r₁, y) + (a / (1 - 2 * ε) : ℝ) * I) =
      ζ + (a / (1 - 2 * ε + 2 * D.μ) : ℝ) * I := by
    simp only [discPlace, π₀, k₀, ζ]
    push_cast at hc₀' hc₁' ⊢
    field_simp
    ring
  have hζ : ζ ∈ E := by
    have h2 := h1 0
    simp only [zero_div, ofReal_zero, zero_mul, add_zero] at h2
    exact h2 ▸ hE' _ hy
  have hζw : ζ + w ∈ E := h1 (r₂ - r₁) ▸ hE' _ (by
    rwa [add_re, re_ofReal_mul, I_re, mul_zero, add_zero])
  obtain ⟨-, s, hs, hp⟩ | ⟨h, -⟩ := hm.exists_eq (r₁, y)
  swap
  · exact absurd hζ h
  rw [stripForm_const] at hs
  have hw : w.re = 0 ∧ (1 - 2 * ε + 2 * D.μ) * w.im = r₂ - r₁ := by
    simp only [w, re_ofReal_mul, im_ofReal_mul, I_re, I_im, mul_zero, mul_one, true_and]
    exact mul_div_cancel₀ _ hc₁.ne'
  have hwre : (ζ + w).re = ζ.re := by rw [add_re, hw.1, add_zero]
  have h2 (z : ℂ) (s : S) : F.pageMap (narrowPoint ε D.μ (z + w, s)) =
      ((F.pageMap (narrowPoint ε D.μ (z, s))).1 + (r₂ - r₁),
        (F.pageMap (narrowPoint ε D.μ (z, s))).2) := by
    refine Prod.ext ?_ ?_
    · simp only [PlugField.pageMap, discMap, narrowPoint, add_im, im_ofReal_mul]
      linear_combination hw.2
    · simp only [PlugField.pageMap, discMap, narrowPoint, add_re, re_ofReal_mul, hw.1, add_zero]
  have h4 : F.pageMap (narrowPoint ε D.μ (ζ + w, s)) = (r₂, y) := by
    rw [h2, hp, add_sub_cancel]
  -- the motion of the point
  set φ := chartAt ℂ s
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := IsManifold.chart_mem_maximalAtlas s
  have hsφ : s ∈ φ.source := mem_chart_source ℂ s
  have hn : (points x).Nodup := by simpa only [stripForm_const] using hE.nodup ζ hζ
  obtain ⟨ρ, hρ, hρ', hx⟩ := exists_mem_onePoint hn hs hsφ
  have h5 : coordinate φ (φ s) ρ x = 0 := by
    rw [coordinate_eq_of_mem hx hs hsφ (by simpa), sub_self]
  have h6 {z : ℂ} (hz : z ∈ E) := hm.eq_pageMotion z hz φ hφ _ _ hρ' (by rwa [stripForm_const])
  simp only [stripForm_const, h5, add_zero, φ.left_inv hsφ] at h6
  obtain ⟨-, k2, h, h0, hh, k3⟩ := h6 hζ
  obtain ⟨k1', k2', h', h0', hh', k3'⟩ := h6 hζw
  have h7 (v : Fin g → ℂ) :
      pageMotion F ε D.μ D.σ R.chart (.const _ x) R.curve φ (φ s) ρ (ζ + w)
        (G ((ζ + w).re, (ζ + w).im) v) =
      pageMotion F ε D.μ D.σ R.chart (.const _ x) R.curve φ (φ s) ρ ζ (G (ζ.re, ζ.im) v) := by
    have h8 := hE.mem_strip hε _ hζ
    have h9 := hE.mem_strip hε _ hζw
    rw [pageMotion_const F R hφ hρ' hx _ _ _ h8, pageMotion_const F R hφ hρ' hx _ _ _ h9,
      hG (ζ.re, ζ.im) ⟨Ioo_subset_Icc_self h8, mem_univ _⟩,
      hG ((ζ + w).re, (ζ + w).im) ⟨Ioo_subset_Icc_self h9, mem_univ _⟩]
    simp only [h2, hσ, hwre]
  have h8 : h' = h := eq_of_shift D.field.isFrame (t := r₂ - r₁) (fun z => by
    simp only [stripForm_const]
    exact h2 z _) h0 h0' hh hh'
  have h9 : F.height s = 0 := F.height_eq_zero s fun h =>
    (hT.nodup_points (mem_inter_of_isOver R.isOver_chartRep).1).2 s hs
      (image_mono (closedBall_subset_closedBall one_le_two) h)
  rw [hp] at k2 k3
  rw [h4] at k1' k2' k3'
  refine ⟨?_, ?_, fun v => ?_⟩
  · have h10 : (1 - 2 * ε + 2 * D.μ) * ζ.im = r₁ := by
      have := congrArg Prod.fst hp
      simpa only [PlugField.pageMap, discMap, narrowPoint, add_im, im_ofReal_mul, h9, ofReal_im,
        zero_add, sub_zero] using this
    simp only [π₀, k₀, k1']
    refine Complex.ext ?_ ?_
    · simp only [add_re, ofReal_re, re_ofReal_mul, hwre, ζ]
    · simp only [add_im, ofReal_im, im_ofReal_mul, zero_add]
      rw [div_mul_eq_mul_div, div_left_inj' hc₀.ne', mul_add, h10, hw.2]
      ring
  · ext1 v
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, k1', k2', k2]
    exact h7 v
  · have h10 := (k3' _).trans ((h7 (I • v)).trans (k3 _).symm)
    rw [h8] at h10
    rw [k1']
    exact mul_left_cancel₀ h0 h10

end SeibergWitten.HeegaardPlug
