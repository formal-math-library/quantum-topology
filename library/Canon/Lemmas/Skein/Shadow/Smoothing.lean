/-
The smoothed diagram: a smoothing of a diagram in standard position is a diagram with fewer
crossings.
-/
import Canon.Lemmas.Skein.Shadow.Chart
import Canon.Lemmas.Skein.Shadow.FibreMap
import Canon.Lemmas.Skein.Shadow.Lift
import Canon.Lemmas.Skein.Kauffman.SmoothingBands
import Canon.Lemmas.Skein.GridRegular
import Canon.Lemmas.Skein.Pictures

/-!
# The smoothed diagram

Let `b` be a diagram upstairs, a family of bands of `ℝ³` modulo the lattice `ℤ² × 0` which is
nowhere vertical along its cores and whose cores project regularly
(`Skein.Shadow.IsDiagram`), in standard position at a crossing for a skew affine chart
(`Skein.Shadow.IsStandardAt`).  Replacing the crossing, in the chart cube, by one of its two
standard smoothings gives again a diagram, with fewer crossings.

The surgery is done downstairs, in the normed space `(ℂ × ℂ) × ℝ` which contains the thickened
torus (`Skein.Shadow.torusExp`), by the theorem on the bands of a smoothing in a chart
(`Skein.KauffmanSphere.exists_bands_of_smoothing_chart`); the new bands are lifted back to `ℝ³`
(`Skein.Shadow.exists_isBandFamilyMod_of_torusExp`).  Near every point of its core a new band
is, up to a vector of the lattice, an old band or the image in the chart of a band of the
smoothing, run through at another speed; so the new bands are nowhere vertical along their
cores.  A point of a new core lies outside the cube, where it is a point of an old core, or at
the height of the centre of the chart; and no point of an old core outside the cube lies over
the shadow of the cube.  So two points of the new cores at different heights over the same
point of the torus are two such points of the old cores: the new shadow is regular, and its
double points are double points of the old shadow other than the crossing of the chart.

## Main results

* `Skein.Shadow.IsStandardAt.mul_mul_neg`: the two strands of the crossing of a diagram in
  standard position, if they lie on one band, have the same side of the band up.
* `Skein.Shadow.IsStandardAt.exists_isBandFamilyMod_smoothing`: the bands of a smoothing,
  upstairs.
* `Skein.Shadow.IsStandardAt.exists_isDiagram_smoothing`: the smoothed diagram.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace Shadow

open KauffmanSphere (E3 zeroArcs inftyArcs axis smoothingStrip)

/-- The determinant of the plane is bilinear: scalars come out. -/
theorem det_smul_smul (x y : ℝ) (a c : ℝ × ℝ) : det (x • a) (y • c) = x * y * det a c := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Two maps into `ℝ³` which are continuous at a point and differ by elements of the lattice
near it differ by a constant element of the lattice near it. -/
theorem exists_eventually_eq_add_of_sub_mem_gridLattice {X : Type*} [TopologicalSpace X]
    {f h : X → E3} {p : X} (hf : ContinuousAt f p) (hh : ContinuousAt h p)
    (he : ∀ᶠ q in 𝓝 p, f q - h q ∈ gridLattice) :
    ∃ g ∈ gridLattice, ∀ᶠ q in 𝓝 p, f q = h q + g := by
  have hd : ContinuousAt (fun q => f q - h q) p := hf.sub hh
  have hnear : ∀ᶠ q in 𝓝 p, dist (f q - h q) (f p - h p) < 1 :=
    hd.tendsto.eventually (Metric.ball_mem_nhds _ one_pos)
  refine ⟨f p - h p, he.self_of_nhds, ?_⟩
  filter_upwards [hnear, he] with q hq hmem
  by_contra hne
  have hne' : f q - h q - (f p - h p) ≠ 0 := by
    intro h0
    apply hne
    rw [← sub_eq_zero.1 h0]
    abel
  have h1 := one_le_norm_of_mem_gridLattice (gridLattice.sub_mem hmem he.self_of_nhds) hne'
  rw [dist_eq_norm] at hq
  linarith

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative at a point of the line `t = 0` of a map of the plane run through at another
speed lengthwise and scaled across. -/
theorem fderiv_reparam_apply {F : ℝ × ℝ → V} {θ : ℝ → ℝ} {θ' e s : ℝ}
    (hF : DifferentiableAt ℝ F (θ s, 0)) (hθ : HasDerivAt θ θ' s) (x y : ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => F (θ q.1, e * q.2)) (s, 0) (x, y) =
      (x * θ') • fderiv ℝ F (θ s, 0) (1, 0) + (y * e) • fderiv ℝ F (θ s, 0) (0, 1) := by
  have hA : HasFDerivAt (fun q : ℝ × ℝ => ((θ q.1, e * q.2) : ℝ × ℝ))
      ((θ' • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (e • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, 0) := by
    have h0 : HasDerivAt θ θ' ((s, (0 : ℝ)) : ℝ × ℝ).1 := hθ
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => θ q.1) (θ' • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, 0) :=
      h0.comp_hasFDerivAt ((s, 0) : ℝ × ℝ) hasFDerivAt_fst
    exact h1.prodMk (hasFDerivAt_snd.const_mul e)
  have hF' : HasFDerivAt F (fderiv ℝ F (θ s, 0)) (θ (s, (0 : ℝ)).1, e * (s, (0 : ℝ)).2) := by
    simp only [mul_zero]
    exact hF.hasFDerivAt
  have hc : HasFDerivAt (fun q : ℝ × ℝ => F (θ q.1, e * q.2))
      ((fderiv ℝ F (θ s, 0)).comp ((θ' • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (e • ContinuousLinearMap.snd ℝ ℝ ℝ))) (s, 0) := hF'.comp ((s, 0) : ℝ × ℝ) hA
  rw [hc.fderiv]
  have e1 : ((x * θ', y * e) : ℝ × ℝ) =
      (x * θ') • ((1 : ℝ), (0 : ℝ)) + (y * e) • ((0 : ℝ), (1 : ℝ)) := by simp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  rw [mul_comm θ' x, mul_comm e y, e1, map_add, map_smul, map_smul]

/-- The two partial derivatives at a point of the line `t = 0` of a map of the plane which is,
near the point and up to a constant, another map run through at another speed lengthwise and
scaled across. -/
theorem fderiv_apply_of_eventually_eq_reparam {β F : ℝ × ℝ → V} {θ : ℝ → ℝ} {θ' e s : ℝ}
    {g : V} (hF : DifferentiableAt ℝ F (θ s, 0)) (hθ : HasDerivAt θ θ' s)
    (h : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), β q = F (θ q.1, e * q.2) + g) :
    fderiv ℝ β (s, 0) (1, 0) = θ' • fderiv ℝ F (θ s, 0) (1, 0) ∧
      fderiv ℝ β (s, 0) (0, 1) = e • fderiv ℝ F (θ s, 0) (0, 1) := by
  have h1 : fderiv ℝ β (s, 0) = fderiv ℝ (fun q : ℝ × ℝ => F (θ q.1, e * q.2)) (s, 0) := by
    rw [Filter.EventuallyEq.fderiv_eq h, fderiv_add_const]
  rw [h1, fderiv_reparam_apply hF hθ, fderiv_reparam_apply hF hθ]
  simp

/-- The velocity of the core of a map of the plane is its first partial derivative. -/
theorem deriv_core_eq {β : ℝ × ℝ → V} (hβ : Differentiable ℝ β) (s : ℝ) :
    deriv (fun r : ℝ => β (r, 0)) s = fderiv ℝ β (s, 0) (1, 0) := by
  have hline : HasDerivAt (fun r : ℝ => ((r, 0) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s 0)
  exact ((hβ (s, 0)).hasFDerivAt.comp_hasDerivAt s hline).deriv

omit [NormedSpace ℝ V] in
/-- The saturation of a set under a subgroup is invariant under the subgroup. -/
theorem mem_saturation_of_sub_mem {Γ : AddSubgroup V} {S : Set V} {x y : V} (h : x - y ∈ Γ)
    (hy : y ∈ saturation Γ S) : x ∈ saturation Γ S := by
  obtain ⟨γ, hγ, hyS⟩ := hy
  refine ⟨γ - (x - y), Γ.sub_mem hγ h, ?_⟩
  rwa [show x + (γ - (x - y)) = y + γ by abel]

/-- A map of the plane into `ℝ³` whose shadow is affine near a point: the shadows of its two
partial derivatives at the point are the two coefficients. -/
theorem shadow_fderiv_of_eventually_eq {F : ℝ × ℝ → E3} {p : ℝ × ℝ} {k a c : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F p)
    (h : ∀ᶠ q in 𝓝 p, shadow (F q) = k + q.1 • a + q.2 • c) :
    shadow (fderiv ℝ F p (1, 0)) = a ∧ shadow (fderiv ℝ F p (0, 1)) = c := by
  have h1 : HasFDerivAt (fun q => shadow (F q)) (shadow.comp (fderiv ℝ F p)) p :=
    shadow.hasFDerivAt.comp p hF.hasFDerivAt
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => k + q.1 • a + q.2 • c)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight c) p :=
    ((hasFDerivAt_fst.smul_const a).const_add k).add (hasFDerivAt_snd.smul_const c)
  have h3 := h1.unique (h2.congr_of_eventuallyEq h)
  constructor
  · have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L (1, 0)) h3
    simpa using this
  · have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L (0, 1)) h3
    simpa using this

/-- An injective continuous linear map of the plane to `ℝ³` with horizontal image: the shadows
of the images of the two basis vectors have nonzero determinant. -/
theorem det_shadow_ne_zero_of_injective {L : ℝ × ℝ →L[ℝ] E3} (hL : Function.Injective L)
    (h1 : L (1, 0) 2 = 0) (h2 : L (0, 1) 2 = 0) :
    det (shadow (L (1, 0))) (shadow (L (0, 1))) ≠ 0 := by
  intro h
  rw [shadow_apply, shadow_apply, det] at h
  have key : ∀ x y : ℝ, x * L (1, 0) 0 + y * L (0, 1) 0 = 0 →
      x * L (1, 0) 1 + y * L (0, 1) 1 = 0 → x = 0 ∧ y = 0 := by
    intro x y e0 e1
    have h0 : L (x, y) = 0 := by
      have hxy : ((x, y) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by simp
      rw [hxy, map_add, map_smul, map_smul]
      ext k
      fin_cases k
      · simpa using e0
      · simpa using e1
      · simp [h1, h2]
    have h3 := hL (h0.trans (map_zero L).symm)
    exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩
  obtain ⟨-, ha1⟩ := key (L (0, 1) 1) (-(L (1, 0) 1)) (by linear_combination h) (by ring)
  obtain ⟨-, ha0⟩ := key (L (0, 1) 0) (-(L (1, 0) 0)) (by ring) (by linear_combination -h)
  have h0 : L (1, 0) = 0 := by
    ext k
    fin_cases k
    · simpa using neg_eq_zero.1 ha0
    · simpa using neg_eq_zero.1 ha1
    · simpa using h1
  have h3 := hL (h0.trans (map_zero L).symm)
  exact one_ne_zero (congrArg Prod.fst h3)

/-- The skew affine chart multiplies the determinant of the shadows of two vectors by the
determinant of its two horizontal axes. -/
theorem det_shadow_fderiv_skewChart (q₀ : E3) (u v : ℝ × ℝ) (η : ℝ) (x a c : E3) :
    det (shadow (fderiv ℝ (skewChart q₀ u v η) x a))
        (shadow (fderiv ℝ (skewChart q₀ u v η) x c)) = det (shadow a) (shadow c) * det u v := by
  simp only [shadow_apply, det, fderiv_skewChart_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The derivative of a band of a smoothing is horizontal. -/
theorem fderiv_smoothingStrip_apply_two (v v' : ℝ × ℝ) (p w : ℝ × ℝ) :
    fderiv ℝ (smoothingStrip v v') p w 2 = 0 := by
  have hd : DifferentiableAt ℝ (smoothingStrip v v') p :=
    (KauffmanSphere.contDiff_smoothingStrip v v').differentiable (by simp) p
  have h1 : HasFDerivAt (fun q => smoothingStrip v v' q 2)
      ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).comp (fderiv ℝ (smoothingStrip v v') p))
      p := (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.comp p hd.hasFDerivAt
  have h2 : HasFDerivAt (fun q => smoothingStrip v v' q 2) (0 : ℝ × ℝ →L[ℝ] ℝ) p := by
    simp only [KauffmanSphere.smoothingStrip_apply_two]
    exact hasFDerivAt_const 0 p
  have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L w) (h1.unique h2)
  simpa using this

/-- Along a band of a diagram the determinant of the shadows of the two partial derivatives
keeps its sign. -/
theorem IsDiagram.det_mul_det_pos {n : ℕ} {b : Fin n → ℝ × ℝ → E3} (hb : IsDiagram b)
    (i : Fin n) (s s' : ℝ) :
    0 < det (shadow (fderiv ℝ (b i) (s, 0) (1, 0))) (shadow (fderiv ℝ (b i) (s, 0) (0, 1))) *
      det (shadow (fderiv ℝ (b i) (s', 0) (1, 0))) (shadow (fderiv ℝ (b i) (s', 0) (0, 1))) := by
  set D : ℝ → ℝ := fun r =>
    det (shadow (fderiv ℝ (b i) (r, 0) (1, 0))) (shadow (fderiv ℝ (b i) (r, 0) (0, 1))) with hD
  have hline : Continuous fun r : ℝ => fderiv ℝ (b i) (r, 0) :=
    ((hb.isBandFamilyMod.1 i).continuous_fderiv (by simp)).comp
      (continuous_id.prodMk continuous_const)
  have h1 : Continuous fun r : ℝ => shadow (fderiv ℝ (b i) (r, 0) (1, 0)) :=
    shadow.continuous.comp (hline.clm_apply continuous_const)
  have h2 : Continuous fun r : ℝ => shadow (fderiv ℝ (b i) (r, 0) (0, 1)) :=
    shadow.continuous.comp (hline.clm_apply continuous_const)
  have hDc : Continuous D :=
    ((continuous_fst.comp h1).mul (continuous_snd.comp h2)).sub
      ((continuous_snd.comp h1).mul (continuous_fst.comp h2))
  have hne : ∀ r, D r ≠ 0 := hb.flat i
  show 0 < D s * D s'
  by_contra hcon
  rcases lt_or_gt_of_ne (hne s) with h | h
  · have h' : 0 < D s' := by
      rcases lt_or_gt_of_ne (hne s') with h' | h'
      · exact absurd (mul_pos_of_neg_of_neg h h') hcon
      · exact h'
    obtain ⟨r, hr⟩ := intermediate_value_univ s s' hDc ⟨h.le, h'.le⟩
    exact hne r hr
  · have h' : D s' < 0 := by
      rcases lt_or_gt_of_ne (hne s') with h' | h'
      · exact h'
      · exact absurd (mul_pos h h') hcon
    obtain ⟨r, hr⟩ := intermediate_value_univ s' s hDc ⟨h'.le, h.le⟩
    exact hne r hr

/-- A lengthwise piece of a smooth map of the plane into `ℝ³` which is, modulo the lattice, a
strip with affine shadow: the determinant of the shadows of the two partial derivatives of the
map at the centre of the piece, times the speed and the sign of the piece, is the determinant
of the two coefficients of the shadow of the strip. -/
theorem mul_det_eq_of_strip {β : ℝ × ℝ → E3} (hβ : ContDiff ℝ ∞ β) {ψ : ℝ × ℝ → E3}
    (hψ : ContinuousAt ψ (0, 0)) {k a c : ℝ × ℝ}
    (hsh : ∀ q, shadow (ψ q) = k + q.1 • a + q.2 • c) {t₁ c₁ e₁ : ℝ}
    (h : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      β (t₁ + c₁ * x, e₁ * s) - ψ (x, s) ∈ gridLattice) :
    c₁ * e₁ * det (shadow (fderiv ℝ β (t₁, 0) (1, 0))) (shadow (fderiv ℝ β (t₁, 0) (0, 1))) =
      det a c := by
  set F : ℝ × ℝ → E3 := fun q => β (t₁ + c₁ * q.1, e₁ * q.2) with hFdef
  have hFc : ContDiff ℝ ∞ F :=
    hβ.comp ((contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
      (contDiff_const.mul contDiff_snd))
  have hmem : ∀ᶠ q in 𝓝 ((0, 0) : ℝ × ℝ), F q - ψ q ∈ gridLattice := by
    have hnhds : Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝 ((0, 0) : ℝ × ℝ) :=
      prod_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
        (Icc_mem_nhds (by norm_num) (by norm_num))
    filter_upwards [hnhds] with q hq
    exact h q.1 hq.1 q.2 hq.2
  obtain ⟨g, -, hev⟩ :=
    exists_eventually_eq_add_of_sub_mem_gridLattice hFc.continuous.continuousAt hψ hmem
  have hsh' : ∀ᶠ q in 𝓝 ((0, 0) : ℝ × ℝ), shadow (F q) = (k + shadow g) + q.1 • a + q.2 • c := by
    filter_upwards [hev] with q hq
    rw [hq, map_add, hsh]
    abel
  obtain ⟨e1, e2⟩ := shadow_fderiv_of_eventually_eq
    (hFc.differentiable (by simp)).differentiableAt hsh'
  have hθ : HasDerivAt (fun x : ℝ => t₁ + c₁ * x) c₁ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c₁).const_add t₁
  have hβd : DifferentiableAt ℝ β (t₁ + c₁ * 0, 0) :=
    (hβ.differentiable (by simp)).differentiableAt
  have r1 := fderiv_reparam_apply (θ := fun x : ℝ => t₁ + c₁ * x) (e := e₁) hβd hθ 1 0
  have r2 := fderiv_reparam_apply (θ := fun x : ℝ => t₁ + c₁ * x) (e := e₁) hβd hθ 0 1
  simp only [one_mul, zero_mul, zero_smul, add_zero, zero_add, mul_zero] at r1 r2
  rw [← e1, ← e2, hFdef, r1, r2, map_smul, map_smul, det_smul_smul]

/-- **The same side is up.**  If the two bands of the standard crossing of a diagram in standard
position are lengthwise pieces of one band, then the speeds and the signs of the two pieces have
opposite products: the determinant of the shadows of the two partial derivatives keeps its sign
along the band, and the two strips of the standard crossing are oppositely oriented in the
plane. -/
theorem IsStandardAt.mul_mul_neg {n : ℕ} {b : Fin n → ℝ × ℝ → E3} (hb : IsDiagram b) {q₀ : E3}
    {u v : ℝ × ℝ} {η : ℝ} (hs : IsStandardAt b q₀ u v η) (i : Fin n) {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ}
    (h₁ : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (t₁ + c₁ * x, e₁ * s) - skewChart q₀ u v η (overStrip (x, s)) ∈ gridLattice)
    (h₂ : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (t₂ + c₂ * y, e₂ * s) - skewChart q₀ u v η (underStrip (y, s)) ∈ gridLattice) :
    c₁ * e₁ * (c₂ * e₂) < 0 := by
  have hχ := (contDiff_skewChart q₀ u v η).continuous
  have k1 := mul_det_eq_of_strip (hb.isBandFamilyMod.1 i)
    (ψ := fun q => skewChart q₀ u v η (overStrip q))
    (hχ.comp continuous_overStrip).continuousAt (k := shadow q₀) (a := u) (c := (1 / 4 : ℝ) • v)
    (fun q => by
      ext <;> simp [shadow_apply, skewChart_apply] <;> ring) h₁
  have k2 := mul_det_eq_of_strip (hb.isBandFamilyMod.1 i)
    (ψ := fun q => skewChart q₀ u v η (underStrip q))
    (hχ.comp continuous_underStrip).continuousAt (k := shadow q₀) (a := v) (c := (1 / 4 : ℝ) • u)
    (fun q => by
      ext <;> simp [shadow_apply, skewChart_apply] <;> ring) h₂
  have hpos := hb.det_mul_det_pos i t₁ t₂
  have hd := hs.det_pos
  have e1 : det u ((1 / 4 : ℝ) • v) = det u v / 4 := by
    simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have e2 : det v ((1 / 4 : ℝ) • u) = -(det u v / 4) := by
    simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [e1] at k1
  rw [e2] at k2
  by_contra hcon
  have h3 := mul_nonneg (not_lt.1 hcon) hpos.le
  have h4 : c₁ * e₁ * (c₂ * e₂) *
      (det (shadow (fderiv ℝ (b i) (t₁, 0) (1, 0))) (shadow (fderiv ℝ (b i) (t₁, 0) (0, 1))) *
        det (shadow (fderiv ℝ (b i) (t₂, 0) (1, 0))) (shadow (fderiv ℝ (b i) (t₂, 0) (0, 1)))) =
      -(det u v / 4 * (det u v / 4)) := by
    linear_combination (c₂ * e₂ *
      det (shadow (fderiv ℝ (b i) (t₂, 0) (1, 0))) (shadow (fderiv ℝ (b i) (t₂, 0) (0, 1)))) * k1 +
      (det u v / 4) * k2
  nlinarith

/-- The differential of the skew affine chart is injective when its horizontal axes are
independent and its vertical scale is not zero. -/
theorem injective_fderiv_skewChart (q₀ : E3) {u v : ℝ × ℝ} {η : ℝ} (h : det u v ≠ 0)
    (hη : η ≠ 0) (x : E3) : Function.Injective (fderiv ℝ (skewChart q₀ u v η) x) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have h0 := congrArg (fun p : E3 => p 0) hw
  have h1 := congrArg (fun p : E3 => p 1) hw
  have h2 := congrArg (fun p : E3 => p 2) hw
  simp only [fderiv_skewChart_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, PiLp.zero_apply] at h0 h1 h2
  have e0 : w 0 * det u v = 0 := by
    rw [det]
    linear_combination v.2 * h0 - v.1 * h1
  have e1 : w 1 * det u v = 0 := by
    rw [det]
    linear_combination u.1 * h1 - u.2 * h0
  ext k
  fin_cases k
  · exact (mul_eq_zero.1 e0).resolve_right h
  · exact (mul_eq_zero.1 e1).resolve_right h
  · exact (mul_eq_zero.1 h2).resolve_left hη

/-- **The bands of a smoothing, upstairs.**  A smoothing of a diagram in standard position at a
crossing is swept out, modulo the lattice, by a family of bands modulo the lattice: inside the
chart cube it is the standard smoothing and outside it is the old family.  A point of a new core
lies outside the cube or, modulo the lattice, on the horizontal plane of the chart in the cube.
Near every point of its core a new band is, up to a vector of the lattice and a change of the
lengthwise parameter, an old band or, at a point of the cube, the image in the chart of a band
of the smoothing. -/
theorem IsStandardAt.exists_isBandFamilyMod_smoothing {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    (hb : IsDiagram b) {q₀ : E3} {u v : ℝ × ℝ} {η : ℝ} (hs : IsStandardAt b q₀ u v η)
    {T : Set E3} (hT : T = zeroSmoothing ∨ T = inftySmoothing) :
    ∃ (n' : ℕ) (b' : Fin n' → ℝ × ℝ → E3), IsBandFamilyMod gridLattice b' ∧
      saturation gridLattice (bandSet b') ∩ skewChart q₀ u v η '' standardBall =
        skewChart q₀ u v η '' (T ∩ standardBall) ∧
      saturation gridLattice (bandSet b) \
          saturation gridLattice (skewChart q₀ u v η '' standardBall) =
        saturation gridLattice (bandSet b') \
          saturation gridLattice (skewChart q₀ u v η '' standardBall) ∧
      (∀ i s, b' i (s, 0) ∉ saturation gridLattice (skewChart q₀ u v η '' standardBall) ∨
        ∃ p ∈ standardBall, p 2 = 0 ∧ b' i (s, 0) - skewChart q₀ u v η p ∈ gridLattice) ∧
      ∀ i s, (∃ (i₀ : Fin n) (a w e : ℝ) (g : E3), w ≠ 0 ∧ |e| = 1 ∧ g ∈ gridLattice ∧
          ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), b' i q = b i₀ (a + w * q.1, e * q.2) + g) ∨
        ∃ (d d' : Fin 4) (θ : ℝ → ℝ) (e : ℝ) (g : E3), (d' = d + 1 ∨ d' = d + 3) ∧ |e| = 1 ∧
          DifferentiableAt ℝ θ s ∧ deriv θ s ≠ 0 ∧
          b' i (s, 0) ∈ saturation gridLattice (skewChart q₀ u v η '' standardBall) ∧
          g ∈ gridLattice ∧
          ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), b' i q =
            skewChart q₀ u v η (smoothingStrip (axis d) (axis d') (θ q.1, e * q.2)) + g := by
  set χ := skewChart q₀ u v η with hχdef
  have hπ := isLatticeCover_torusExp
  have hfib : ∀ x y : E3, torusExp x = torusExp y ↔ x - y ∈ gridLattice := hπ.2.2.2
  have hχc : ContDiff ℝ ∞ χ := contDiff_skewChart q₀ u v η
  -- the bands and the chart downstairs
  have hB : IsBandFamily 𝓘(ℝ, (ℂ × ℂ) × ℝ) fun i p => torusExp (b i p) :=
    hπ.isBandFamily hb.isBandFamilyMod
  have hφ : ContDiff ℝ ∞ fun p => torusExp (χ p) := contDiff_torusExp.comp hχc
  have hinj : InjOn (fun p => torusExp (χ p)) standardBall := fun p hp q hq h =>
    hs.injOn p hp q hq ((hfib _ _).1 h)
  have hder : ∀ p ∈ standardBall, Function.Injective (fderiv ℝ (fun p => torusExp (χ p)) p) := by
    intro p _
    have h1 : HasFDerivAt (fun p => torusExp (χ p))
        ((fderiv ℝ torusExp (χ p)).comp (fderiv ℝ χ p)) p :=
      (contDiff_torusExp.differentiable (by simp) _).hasFDerivAt.comp p
        (hχc.differentiable (by simp) p).hasFDerivAt
    rw [h1.fderiv, ContinuousLinearMap.coe_comp]
    exact (injective_fderiv_torusExp _).comp
      (injective_fderiv_skewChart q₀ hs.det_pos.ne' hs.pos.ne' p)
  have hover : IsCrossStrip (fun i p => torusExp (b i p)) (fun p => torusExp (χ p))
      overStrip := by
    obtain ⟨i, t₀, c, e, hc, he, h⟩ := hs.cross_over
    exact ⟨i, t₀, c, e, hc, he, fun t ht s hs' => (hfib _ _).2 (h t ht s hs')⟩
  have hunder : IsCrossStrip (fun i p => torusExp (b i p)) (fun p => torusExp (χ p))
      underStrip := by
    obtain ⟨i, t₀, c, e, hc, he, h⟩ := hs.cross_under
    exact ⟨i, t₀, c, e, hc, he, fun t ht s hs' => (hfib _ _).2 (h t ht s hs')⟩
  have himg : ∀ S : Set E3, (fun p => torusExp (χ p)) '' S = torusExp '' (χ '' S) :=
    fun S => (image_image torusExp χ S).symm
  have hinter : bandSet (fun i p => torusExp (b i p)) ∩ (fun p => torusExp (χ p)) '' standardBall =
      (fun p => torusExp (χ p)) '' (crossingTangle ∩ standardBall) := by
    rw [himg, himg, bandSet_comp, hπ.image_inter_image, hs.inter]
  have hside : ∀ (i : Fin n) (t₁ c₁ e₁ t₂ c₂ e₂ : ℝ), c₁ ≠ 0 → c₂ ≠ 0 → |e₁| = 1 → |e₂| = 1 →
      (∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        torusExp (b i (t₁ + c₁ * x, e₁ * s)) = torusExp (χ (overStrip (x, s)))) →
      (∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        torusExp (b i (t₂ + c₂ * y, e₂ * s)) = torusExp (χ (underStrip (y, s)))) →
      c₁ * e₁ * (c₂ * e₂) < 0 := fun i t₁ c₁ e₁ t₂ c₂ e₂ _ _ _ _ h₁ h₂ =>
    hs.mul_mul_neg hb i (fun x hx s hs' => (hfib _ _).1 (h₁ x hx s hs'))
      (fun y hy s hs' => (hfib _ _).1 (h₂ y hy s hs'))
  obtain ⟨C, hTC⟩ : ∃ C, (T = zeroSmoothing ∧ C = zeroArcs) ∨
      (T = inftySmoothing ∧ C = inftyArcs) := by
    rcases hT with h | h
    · exact ⟨zeroArcs, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨inftyArcs, Or.inr ⟨h, rfl⟩⟩
  have hC2 : ∀ p ∈ C, p 2 = 0 := by
    rcases hTC with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact fun p hp => hp.1
  obtain ⟨n', B', hB', hset, hcore, hloc⟩ :=
    KauffmanSphere.exists_bands_of_smoothing_chart hB hφ hinj hder hover hunder hinter hside hTC
  -- the lift
  have hsub : bandSet B' ⊆ range torusExp := by
    rw [hset]
    rintro x (⟨⟨i, s, t, -, rfl⟩, -⟩ | ⟨p, -, rfl⟩)
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨b', hb', hlift⟩ := exists_isBandFamilyMod_of_torusExp hB' hsub
  have hbs : torusExp '' bandSet b' = bandSet B' := by
    rw [← bandSet_comp]
    ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, t, ht, (hlift i s t ht).symm⟩
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, t, ht, hlift i s t ht⟩
  have hsat : ∀ (S : Set E3) (x : E3),
      x ∈ saturation gridLattice S ↔ torusExp x ∈ torusExp '' S :=
    fun S x => (hπ.mem_image_iff S x).symm
  have hsatball : ∀ x : E3, x ∈ saturation gridLattice (χ '' standardBall) ↔
      torusExp x ∈ (fun p => torusExp (χ p)) '' standardBall := fun x => by rw [hsat, himg]
  refine ⟨n', b', hb', ?_, ?_, ?_, ?_⟩
  · -- inside the cube
    ext x
    constructor
    · rintro ⟨hx, p, hp, rfl⟩
      rw [hsat, hbs, hset] at hx
      rcases hx with ⟨-, hx⟩ | ⟨p', ⟨hp'T, hp'⟩, hpp'⟩
      · exact absurd ⟨p, hp, rfl⟩ hx
      · have hpp : p' = p := hinj hp' hp hpp'
        subst hpp
        exact ⟨p', ⟨hp'T, hp'⟩, rfl⟩
    · rintro ⟨p, ⟨hpT, hp⟩, rfl⟩
      refine ⟨?_, p, hp, rfl⟩
      rw [hsat, hbs, hset]
      exact Or.inr ⟨p, ⟨hpT, hp⟩, rfl⟩
  · -- outside the cube
    ext x
    simp only [mem_sdiff]
    rw [hsat (bandSet b), hsat (bandSet b'), hsatball, hbs, hset, ← bandSet_comp]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Or.inl ⟨h1, h2⟩, h2⟩
    · rintro ⟨h1 | ⟨p, hp, hpx⟩, h2⟩
      · exact ⟨h1.1, h2⟩
      · exact absurd ⟨p, hp.2, hpx⟩ h2
  · -- the points of the new cores
    intro i s
    have hc := (hcore (B' i (s, 0))).1 ⟨i, s, rfl⟩
    rw [← hlift i s 0 (by simp)] at hc
    rcases hc with ⟨-, hout⟩ | ⟨p, ⟨hpC, hp⟩, hpx⟩
    · left
      rwa [hsatball]
    · right
      exact ⟨p, hp, hC2 p hpC, (hfib _ _).1 hpx.symm⟩
  · -- the local forms
    intro i s
    have hstrip : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), torusExp (b' i q) = B' i q := by
      have hnhds : (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
        prod_mem_nhds Filter.univ_mem (Icc_mem_nhds (by norm_num) (by norm_num))
      filter_upwards [hnhds] with q hq
      exact hlift i q.1 q.2 (abs_le.2 hq.2)
    have hb'c : ContinuousAt (b' i) (s, 0) := (hb'.1 i).continuous.continuousAt
    rcases hloc i s with ⟨i₀, a, w, e, hw, he, hev⟩ | ⟨d, d', θ, e, hdd, he, hθ, hθ', hball, hev⟩
    · left
      have hcont : ContinuousAt (fun q : ℝ × ℝ => b i₀ (a + w * q.1, e * q.2)) (s, 0) :=
        ((hb.isBandFamilyMod.1 i₀).continuous.comp (by fun_prop)).continuousAt
      obtain ⟨g, hg, hg'⟩ := exists_eventually_eq_add_of_sub_mem_gridLattice hb'c hcont (by
        filter_upwards [hstrip, hev] with q h1 h2
        exact (hfib _ _).1 (h1.trans h2))
      exact ⟨i₀, a, w, e, g, hw, he, hg, hg'⟩
    · right
      have h1 : ContinuousAt (fun q : ℝ × ℝ => ((θ q.1, e * q.2) : ℝ × ℝ)) (s, 0) :=
        ((show ContinuousAt θ ((s, (0 : ℝ)) : ℝ × ℝ).1 from hθ.continuousAt).comp
          continuousAt_fst).prodMk (continuousAt_const.mul continuousAt_snd)
      have h2 : Continuous fun p : ℝ × ℝ => χ (smoothingStrip (axis d) (axis d') p) :=
        hχc.continuous.comp (KauffmanSphere.contDiff_smoothingStrip _ _).continuous
      have hcont : ContinuousAt
          (fun q : ℝ × ℝ => χ (smoothingStrip (axis d) (axis d') (θ q.1, e * q.2))) (s, 0) :=
        h2.continuousAt.comp h1
      obtain ⟨g, hg, hg'⟩ := exists_eventually_eq_add_of_sub_mem_gridLattice hb'c hcont (by
        filter_upwards [hstrip, hev] with q h1 h2
        exact (hfib _ _).1 (h1.trans h2))
      have hin : b' i (s, 0) ∈ saturation gridLattice (χ '' standardBall) := by
        have h0 := hev.self_of_nhds
        simp only [mul_zero] at h0
        rw [hsatball, hlift i s 0 (by simp), h0]
        exact ⟨_, KauffmanSphere.crossBox_subset_standardBall hball, rfl⟩
      exact ⟨d, d', θ, e, g, hdd, he, hθ.differentiableAt (by simp), hθ', hin, hg, hg'⟩

/-- (SM) **The smoothed diagram.**  A smoothing of a diagram in standard position at a crossing
is a diagram with fewer crossings: inside the chart cube it is the standard smoothing, outside
it is the old diagram. -/
theorem IsStandardAt.exists_isDiagram_smoothing {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    (hb : IsDiagram b) {q₀ : E3} {u v : ℝ × ℝ} {η : ℝ} (hs : IsStandardAt b q₀ u v η)
    {T : Set E3} (hT : T = zeroSmoothing ∨ T = inftySmoothing) :
    ∃ (n' : ℕ) (b' : Fin n' → ℝ × ℝ → E3), IsDiagram b' ∧
      saturation gridLattice (bandSet b') ∩ skewChart q₀ u v η '' standardBall =
        skewChart q₀ u v η '' (T ∩ standardBall) ∧
      saturation gridLattice (bandSet b) \
          saturation gridLattice (skewChart q₀ u v η '' standardBall) =
        saturation gridLattice (bandSet b') \
          saturation gridLattice (skewChart q₀ u v η '' standardBall) ∧
      (crossingSet fun i s => b' i (s, 0)).ncard < (crossingSet fun i s => b i (s, 0)).ncard := by
  obtain ⟨n', b', hb', hin, hout, hkind, hloc⟩ := hs.exists_isBandFamilyMod_smoothing hb hT
  set χ := skewChart q₀ u v η with hχdef
  have hbd : ∀ i, Differentiable ℝ (b i) := fun i =>
    (hb.isBandFamilyMod.1 i).differentiable (by simp)
  have hb'd : ∀ i, Differentiable ℝ (b' i) := fun i => (hb'.1 i).differentiable (by simp)
  have hχd : Differentiable ℝ χ := (contDiff_skewChart q₀ u v η).differentiable (by simp)
  have hsame : ∀ {x y : E3}, x - y ∈ gridLattice → SameShadow x y ∧ x 2 = y 2 :=
    fun h => sub_mem_gridLattice_iff.1 h
  -- near a point of its core a new band is an old band, or the point lies in the cube
  have hpt : ∀ i s,
      (∃ (i₀ : Fin n) (s₀ w e : ℝ), w ≠ 0 ∧ e ≠ 0 ∧
        b' i (s, 0) - b i₀ (s₀, 0) ∈ gridLattice ∧
        fderiv ℝ (b' i) (s, 0) (1, 0) = w • fderiv ℝ (b i₀) (s₀, 0) (1, 0) ∧
        fderiv ℝ (b' i) (s, 0) (0, 1) = e • fderiv ℝ (b i₀) (s₀, 0) (0, 1)) ∨
      (b' i (s, 0) ∈ saturation gridLattice (χ '' standardBall) ∧
        det (shadow (fderiv ℝ (b' i) (s, 0) (1, 0)))
          (shadow (fderiv ℝ (b' i) (s, 0) (0, 1))) ≠ 0) := by
    intro i s
    rcases hloc i s with ⟨i₀, a, w, e, g, hw, he, hg, hev⟩ |
      ⟨d, d', θ, e, g, hdd, he, hθ, hθ', hball, hg, hev⟩
    · left
      have he0 : e ≠ 0 := fun h => by
        rw [h, abs_zero] at he
        exact zero_ne_one he
      have hθw : HasDerivAt (fun x : ℝ => a + w * x) w s := by
        simpa using ((hasDerivAt_id s).const_mul w).const_add a
      obtain ⟨e1, e2⟩ := fderiv_apply_of_eventually_eq_reparam (F := b i₀)
        (θ := fun x : ℝ => a + w * x) (hbd i₀ _) hθw hev
      have h0 := hev.self_of_nhds
      simp only [mul_zero] at h0
      refine ⟨i₀, a + w * s, w, e, hw, he0, ?_, e1, e2⟩
      rw [h0, add_sub_cancel_left]
      exact hg
    · right
      have he0 : e ≠ 0 := fun h => by
        rw [h, abs_zero] at he
        exact zero_ne_one he
      refine ⟨hball, ?_⟩
      · have hσd : Differentiable ℝ (smoothingStrip (axis d) (axis d')) :=
          (KauffmanSphere.contDiff_smoothingStrip _ _).differentiable (by simp)
        obtain ⟨e1, e2⟩ := fderiv_apply_of_eventually_eq_reparam
          (F := fun p => χ (smoothingStrip (axis d) (axis d') p)) (θ := θ)
          ((hχd.comp hσd) _) hθ.hasDerivAt hev
        have hcomp : ∀ w : ℝ × ℝ,
            fderiv ℝ (fun p => χ (smoothingStrip (axis d) (axis d') p)) (θ s, 0) w =
              fderiv ℝ χ (smoothingStrip (axis d) (axis d') (θ s, 0))
                (fderiv ℝ (smoothingStrip (axis d) (axis d')) (θ s, 0) w) := by
          intro w
          have hc : HasFDerivAt (fun p => χ (smoothingStrip (axis d) (axis d') p))
              ((fderiv ℝ χ (smoothingStrip (axis d) (axis d') (θ s, 0))).comp
                (fderiv ℝ (smoothingStrip (axis d) (axis d')) (θ s, 0))) (θ s, 0) :=
            (hχd _).hasFDerivAt.comp (θ s, 0) (hσd _).hasFDerivAt
          rw [hc.fderiv]
          rfl
        rw [e1, e2, map_smul, map_smul, det_smul_smul, hcomp, hcomp, hχdef,
          det_shadow_fderiv_skewChart]
        have hdet := det_shadow_ne_zero_of_injective
          (KauffmanSphere.injective_fderiv_smoothingStrip hdd (T := θ s) (t := 0) (by simp))
          (fderiv_smoothingStrip_apply_two _ _ _ _) (fderiv_smoothingStrip_apply_two _ _ _ _)
        exact mul_ne_zero (mul_ne_zero hθ' he0) (mul_ne_zero hdet hs.det_pos.ne')
  -- the new bands are nowhere vertical along their cores
  have hflat : ∀ i s, det (shadow (fderiv ℝ (b' i) (s, 0) (1, 0)))
      (shadow (fderiv ℝ (b' i) (s, 0) (0, 1))) ≠ 0 := by
    intro i s
    rcases hpt i s with ⟨i₀, s₀, w, e, hw, he, -, e1, e2⟩ | ⟨-, h⟩
    · rw [e1, e2, map_smul, map_smul, det_smul_smul]
      exact mul_ne_zero (mul_ne_zero hw he) (hb.flat i₀ s₀)
    · exact h
  -- a point of a new core outside the cube is a point of an old core, with parallel velocity
  have hold : ∀ i s, b' i (s, 0) ∉ saturation gridLattice (χ '' standardBall) →
      ∃ (i₀ : Fin n) (s₀ w : ℝ), w ≠ 0 ∧ b' i (s, 0) - b i₀ (s₀, 0) ∈ gridLattice ∧
        fderiv ℝ (b' i) (s, 0) (1, 0) = w • fderiv ℝ (b i₀) (s₀, 0) (1, 0) := by
    intro i s hout
    rcases hpt i s with ⟨i₀, s₀, w, e, hw, -, hg, e1, -⟩ | ⟨h, -⟩
    · exact ⟨i₀, s₀, w, hw, hg, e1⟩
    · exact absurd h hout
  -- such a point does not lie over the shadow of the cube
  have hcol : ∀ i s, b' i (s, 0) ∉ saturation gridLattice (χ '' standardBall) →
      ∀ p ∈ standardBall, ¬SameShadow (b' i (s, 0)) (χ p) := by
    intro i s hout p hp hsh
    obtain ⟨i₀, s₀, w, -, hg, -⟩ := hold i s hout
    exact hout (mem_saturation_of_sub_mem hg
      (hs.column i₀ s₀ ⟨p, hp, (hsame hg).1.symm.trans hsh⟩))
  -- two points of the new cores over the same point at different heights lie outside the cube
  have hpair : ∀ i j s s', SameShadow (b' i (s, 0)) (b' j (s', 0)) →
      b' i (s, 0) 2 ≠ b' j (s', 0) 2 →
      b' i (s, 0) ∉ saturation gridLattice (χ '' standardBall) := by
    intro i j s s' hsh hne
    rcases hkind i s with h | ⟨p, hp, hp2, hpg⟩
    · exact h
    · exfalso
      have hχ2 : ∀ p : E3, p 2 = 0 → χ p 2 = q₀ 2 := fun p hp2 => by
        rw [hχdef, skewChart_apply, hp2]
        simp
      rcases hkind j s' with h | ⟨p', hp', hp'2, hp'g⟩
      · exact hcol j s' h p hp (hsh.symm.trans (hsame hpg).1)
      · apply hne
        rw [(hsame hpg).2, (hsame hp'g).2, hχ2 p hp2, hχ2 p' hp'2]
  -- the derivatives of the cores
  have hγ : ∀ i s, deriv (fun r : ℝ => b i (r, 0)) s = fderiv ℝ (b i) (s, 0) (1, 0) :=
    fun i s => deriv_core_eq (hbd i) s
  have hγ' : ∀ i s, deriv (fun r : ℝ => b' i (r, 0)) s = fderiv ℝ (b' i) (s, 0) (1, 0) :=
    fun i s => deriv_core_eq (hb'd i) s
  -- the crossing of the chart
  set x₀ : ℝ × ℝ := (Int.fract (q₀ 0), Int.fract (q₀ 1)) with hx₀def
  have hχ0 : ∀ p : E3, p 0 = 0 → p 1 = 0 → χ p 0 = q₀ 0 ∧ χ p 1 = q₀ 1 := fun p h0 h1 => by
    rw [hχdef, skewChart_apply, skewChart_apply, h0, h1]
    simp
  have hx₀ : x₀ ∈ crossingSet fun i s => b i (s, 0) := by
    obtain ⟨i, t₀, c, e, -, -, hov⟩ := hs.cross_over
    obtain ⟨j, t₀', c', e', -, -, hun⟩ := hs.cross_under
    have h1 := hov 0 (by norm_num) 0 (by norm_num)
    have h2 := hun 0 (by norm_num) 0 (by norm_num)
    simp only [mul_zero, add_zero] at h1 h2
    obtain ⟨⟨⟨a, ha⟩, ⟨c₁, hc₁⟩⟩, hz⟩ := hsame h1
    obtain ⟨⟨⟨a', ha'⟩, ⟨c₁', hc₁'⟩⟩, hz'⟩ := hsame h2
    obtain ⟨ho0, ho1⟩ := hχ0 (overStrip (0, 0)) (by simp) (by simp)
    obtain ⟨hu0, hu1⟩ := hχ0 (underStrip (0, 0)) (by simp) (by simp)
    have ho2 : χ (overStrip (0, 0)) 2 = q₀ 2 + η := by
      rw [hχdef, skewChart_apply]
      simp [hill_zero]
    have hu2 : χ (underStrip (0, 0)) 2 = q₀ 2 - η := by
      rw [hχdef, skewChart_apply]
      simp [hill_zero]
      ring
    rw [ho0] at ha
    rw [ho1] at hc₁
    rw [hu0] at ha'
    rw [hu1] at hc₁'
    refine ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
      i, j, t₀, t₀', ⟨a + ⌊q₀ 0⌋, ?_⟩, ⟨c₁ + ⌊q₀ 1⌋, ?_⟩, ⟨⟨a - a', ?_⟩, ⟨c₁ - c₁', ?_⟩⟩, ?_⟩
    · show b i (t₀, 0) 0 - Int.fract (q₀ 0) = _
      push_cast
      linarith [Int.self_sub_floor (q₀ 0)]
    · show b i (t₀, 0) 1 - Int.fract (q₀ 1) = _
      push_cast
      linarith [Int.self_sub_floor (q₀ 1)]
    · show b i (t₀, 0) 0 - b j (t₀', 0) 0 = _
      push_cast
      linarith
    · show b i (t₀, 0) 1 - b j (t₀', 0) 1 = _
      push_cast
      linarith
    · show b i (t₀, 0) 2 ≠ b j (t₀', 0) 2
      rw [hz, hz', ho2, hu2]
      linarith [hs.pos]
  have hsub : (crossingSet fun i s => b' i (s, 0)) ⊆
      (crossingSet fun i s => b i (s, 0)) \ {x₀} := by
    rintro x ⟨hx1, hx2, i, j, s, s', ⟨a, ha⟩, ⟨c, hc⟩, hsh, hne⟩
    have hi := hpair i j s s' hsh hne
    have hj := hpair j i s' s hsh.symm (Ne.symm hne)
    obtain ⟨i₀, s₀, w, -, hg, -⟩ := hold i s hi
    obtain ⟨j₀, s₀', w', -, hg', -⟩ := hold j s' hj
    obtain ⟨⟨⟨m, hm⟩, ⟨m', hm'⟩⟩, hz⟩ := hsame hg
    refine ⟨⟨hx1, hx2, i₀, j₀, s₀, s₀', ⟨a - m, ?_⟩, ⟨c - m', ?_⟩,
      ((hsame hg).1.symm.trans hsh).trans (hsame hg').1, ?_⟩, ?_⟩
    · show b i₀ (s₀, 0) 0 - x.1 = _
      push_cast
      linarith
    · show b i₀ (s₀, 0) 1 - x.2 = _
      push_cast
      linarith
    · show b i₀ (s₀, 0) 2 ≠ b j₀ (s₀', 0) 2
      rw [← hz, ← (hsame hg').2]
      exact hne
    · rintro rfl
      obtain ⟨h0, h1⟩ := hχ0 0 rfl rfl
      refine hcol i s hi 0 (fun k => by simp) ⟨⟨a - ⌊q₀ 0⌋, ?_⟩, ⟨c - ⌊q₀ 1⌋, ?_⟩⟩
      · rw [h0]
        push_cast
        linarith [Int.self_sub_floor (q₀ 0)]
      · rw [h1]
        push_cast
        linarith [Int.self_sub_floor (q₀ 1)]
  have hfin := hb.regular.finite
  refine ⟨n', b', ⟨hb', hflat, ⟨fun i s => ?_, fun i j s s' hsh hne => ?_,
    fun i j k s s' s'' hsh hsh' hne hne' => ?_, hfin.subset fun x hx => (hsub hx).1⟩⟩, hin, hout,
    Set.ncard_lt_ncard ⟨fun x hx => (hsub hx).1, fun h => (hsub (h hx₀)).2 rfl⟩ hfin⟩
  · -- the shadows of the new cores are immersed
    show shadow (deriv (fun r : ℝ => b' i (r, 0)) s) ≠ 0
    rw [hγ']
    intro h0
    apply hflat i s
    rw [h0]
    simp [det]
  · -- the double points are transverse
    show det (shadow (deriv (fun r : ℝ => b' i (r, 0)) s))
      (shadow (deriv (fun r : ℝ => b' j (r, 0)) s')) ≠ 0
    have hi := hpair i j s s' hsh hne
    have hj := hpair j i s' s hsh.symm (Ne.symm hne)
    obtain ⟨i₀, s₀, w, hw, hg, e1⟩ := hold i s hi
    obtain ⟨j₀, s₀', w', hw', hg', e1'⟩ := hold j s' hj
    have hold := hb.regular.transverse i₀ j₀ s₀ s₀'
      (((hsame hg).1.symm.trans hsh).trans (hsame hg').1) (by
        show b i₀ (s₀, 0) 2 ≠ b j₀ (s₀', 0) 2
        rw [← (hsame hg).2, ← (hsame hg').2]
        exact hne)
    rw [hγ', hγ', e1, e1', map_smul, map_smul, det_smul_smul, ← hγ, ← hγ]
    exact mul_ne_zero (mul_ne_zero hw hw') hold
  · -- no triple points
    show b' j (s', 0) 2 = b' k (s'', 0) 2
    have hi := hpair i j s s' hsh hne
    have hj := hpair j i s' s hsh.symm (Ne.symm hne)
    have hk := hpair k i s'' s hsh'.symm (Ne.symm hne')
    obtain ⟨i₀, s₀, -, -, hg, -⟩ := hold i s hi
    obtain ⟨j₀, s₀', -, -, hg', -⟩ := hold j s' hj
    obtain ⟨k₀, s₀'', -, -, hg'', -⟩ := hold k s'' hk
    have h3 := hb.regular.no_triple i₀ j₀ k₀ s₀ s₀' s₀''
      (((hsame hg).1.symm.trans hsh).trans (hsame hg').1)
      (((hsame hg).1.symm.trans hsh').trans (hsame hg'').1) (by
        show b i₀ (s₀, 0) 2 ≠ b j₀ (s₀', 0) 2
        rw [← (hsame hg).2, ← (hsame hg').2]
        exact hne) (by
        show b i₀ (s₀, 0) 2 ≠ b k₀ (s₀'', 0) 2
        rw [← (hsame hg).2, ← (hsame hg'').2]
        exact hne')
    rw [(hsame hg').2, (hsame hg'').2]
    exact h3

end Shadow

end Skein
