/-
Conormal spinors along the surface of a holomorphic disc at its edges.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeConormal
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeForms
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeParts

/-!
# Conormal spinors at the edges

Near an edge of a holomorphic disc a form on the motions of its tuples is a conormal spinor along
the surface of the disc. Behind the edge this spinor goes on, and there the value of the adjoint of
the linearised equation is small in mean square.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.IsEdgeSpinor`: conormal spinors for a form at an edge.

## Main result

* `SeibergWitten.HeegaardPlug.exists_isEdgeSpinor`: forms at an edge are conormal spinors.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer
open Manifold MeasureTheory Metric FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface
open SeibergWitten.LargeField SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open HeegaardFloer.CurveFamily (IsCurveFamily)
open scoped ComplexConjugate ContDiff ENNReal Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [Nonempty S]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} {x y : SymmetricProductSpace S g}
  {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {ξ : StripSections g p}

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace S] in
/-- The values of a conormal spinor at an edge, in the pages. -/
private theorem edge_form (F : PlugField o ι a b c thin T L) {ε μ : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x) {w d B : ℝ} {A : Set M} {H' : Handle w d}
    {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {δ ℓ : ℝ} (hℓ1 : ℓ ≤ 1)
    {N : AlignedField F A H' P ν ε δ μ B} (hμ : 0 < μ) {j : Fin g ⊕ Fin g}
    (hA : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    (hP : IsCollar (range (Sum.elim a b j)) w δ (P j))
    (hPc : ∀ z : ℂ, |z.im| < δ → P j z ≠ c.symm 0) {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ → |(f z).im| < δ) (hfc : ContinuousOn f {z | z.re ∈ Ioo 0 ℓ})
    (hfq : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
      P j (f z) ∈ points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - z.re), z.im)))
    {k : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] ℝ} {θ : ℝ → ℝ} (hθ : ∀ t ≥ ℓ / 4, θ t = 0) {m : ℂ → ℂ}
    (hmk : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ → let q := (1 / 2 + zeroSign j * (1 / 2 - z.re), z.im)
      ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c : ℂ) (r : ℝ),
        closedBall c r ⊆ φ.target → stripForm u q ∈ onePoint φ c r g →
        P j (f z) = φ.symm (c + coordinate φ c r (stripForm u q)) → ∀ b : ℂ,
        θ z.re * k q (pointMotion Ψ u φ c r q (fderiv ℝ (φ ∘ P j) (f z) b)) = ⟪m z, b⟫)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ N.frame univ) {σ : ℝ → M → ℍ[ℝ]}
    {y₀ : ℝ} (hy₀ : y₀ < 0) {F₁ : ℂ → ℝ × M} (hF₁s : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F₁
      {z | z.re ∈ Ioo y₀ (ℓ / 2)}) {W' : ℝ → M → ℍ[ℝ]} :
    let c₁ := 1 - 2 * ε + 2 * μ
    let G₁ (z y : ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ
      (⟨1 / 2 + zeroSign j * (1 / 2 - z.re), z.im⟩, P j y))
    μ / c₁ < ℓ / 4 →
    (∀ z : ℂ, z.re ∈ Ioo y₀ (ℓ / 2) → (z.re ≤ 0 → (F₁ z).2 ∈ (N.handle j).target ∪
      N.line j '' {x ∈ lineDomain δ μ (-δ) (N.delay j) | 0 ≤ x.2}) ∧
      (0 < z.re → let z' : ℂ := z + μ / c₁
        F₁ z = G₁ z' (f z') ∧ (√(2 * μ) ≤ z.re → ∀ (b : ℂ) (h w : ℍ[ℝ]),
          mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₁ z (1 : ℂ) = tangentVector N.frame (F₁ z) h →
          mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (G₁ z') (f z') b = tangentVector N.frame (F₁ z) w →
            -zeroSign j * ⟪h * W' (F₁ z).1 (F₁ z).2, derivMap N.frame σ (F₁ z) w⟫ =
              ⟪m z', b⟫))) →
    (∀ t y, σ t y = 0 → (t, y) ∉ F₁ '' {z | z.re ∈ Ioo y₀ (ℓ / 2)} → W' t y = 0) →
    ∀ ζ : ℂ, let r := 1 / 2 - zeroSign j * (ζ.re - 1 / 2)
      μ / c₁ + √(2 * μ) ≤ r → ε - μ + c₁ * ζ.re ∈ Ioo ε (1 - ε) →
      ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c' : ℂ) (r' : ℝ), closedBall c' r' ⊆ φ.target →
      stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r' g →
      let s (ζ : ℂ) : ℂ := c' + coordinate φ c' r' (stripForm u (ζ.re, ζ.im))
      let G (y : ℂ × ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (y.1, φ.symm y.2))
      let p (ζ : ℂ) : ℝ × M := G (ζ, s ζ)
      φ.symm (s ζ) ≠ c.symm 0 → σ (p ζ).1 (p ζ).2 = 0 →
        (φ.symm (s ζ) ≠ P j (f ⟨r, ζ.im⟩) → W' (p ζ).1 (p ζ).2 = 0) ∧
        (φ.symm (s ζ) = P j (f ⟨r, ζ.im⟩) → ∀ (b : ℂ) (h w : ℍ[ℝ]),
          mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) p ζ (1 : ℂ) = tangentVector N.frame (p ζ) h →
          mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (ζ, s ζ) ((0 : ℂ), b) =
            tangentVector N.frame (p ζ) w →
              ⟪h * W' (p ζ).1 (p ζ).2, derivMap N.frame σ (p ζ) w⟫ =
                θ r * k (ζ.re, ζ.im) (pointMotion Ψ u φ c' r' (ζ.re, ζ.im) b)) := by
  intro c₁ G₁ hμℓ hF₁ hη0 ζ r hr hζ φ hφ c' r' hc hq s G p h0 hp0
  have hs2 : 0 < √(2 * μ) := Real.sqrt_pos.2 (by positivity)
  have hc₁ : 0 < c₁ := by linarith [hε.2]
  have hμ₁ : 0 < μ / c₁ := by positivity
  obtain ⟨z, hz, hz1, hz2, hzp, hsj⟩ | ⟨hU, hsj⟩ := exists_or_of_collarPoint hε hμ hA
    (f := fun _ => f) hPc hf hℓ1 hy₀ hζ h0 hμℓ ((lt_add_of_pos_right _ hs2).trans_le hr)
      fun z hz => (hF₁ z hz).imp_right fun h hz0 => (h hz0).1
  · refine ⟨fun h => absurd hsj h, fun _ b h w hh hw => ?_⟩
    replace hz1 : z.re = r - μ / c₁ := hz1
    replace hzp : F₁ z = p ζ := hzp
    have hz0 : √(2 * μ) ≤ z.re := hz1 ▸ le_sub_iff_add_le'.2 hr
    have h5 : r ∈ Ioo 0 ℓ := ⟨by linarith [hz.2], by linarith [hz.2]⟩
    have hsign : zeroSign j * zeroSign j = 1 := by cases j <;> norm_num [zeroSign]
    have hζr (ζ : ℂ) : (1 / 2 + zeroSign j * (1 / 2 - (1 / 2 - zeroSign j * (ζ.re - 1 / 2))) : ℝ) =
        ζ.re := by
      linear_combination (ζ.re - 1 / 2) * hsign
    have hcol := hf ⟨r, ζ.im⟩ h5
    obtain ⟨t', h1, h2, h3, h4⟩ := exists_points_eq_cons_coordinate hq hsj.symm
    -- the coordinates near the edge
    set L : ℂ →L[ℝ] ℂ := (-zeroSign j • reCLM).smulRight 1 + imCLM.smulRight I with hL
    let A (ζ : ℂ) : ℂ := L ζ + ((1 / 2 + zeroSign j / 2 - μ / c₁ : ℝ) : ℂ)
    have hA' (ζ : ℂ) : (A ζ + μ / c₁ : ℂ) = ⟨1 / 2 - zeroSign j * (ζ.re - 1 / 2), ζ.im⟩ := by
      rw [← ofReal_div]
      refine Complex.ext ?_ ?_
      · simp only [A, L, add_re, ofReal_re]
        simp
        ring
      · simp [A, L]
    have hAζ : A ζ = z := add_right_cancel ((hA' ζ).trans hz2.symm)
    have hAc : Continuous A := L.continuous.add continuous_const
    have hUo : IsOpen {z : ℂ | z.re ∈ Ioo 0 (ℓ / 2)} := isOpen_Ioo.preimage continuous_re
    have hpA : p =ᶠ[𝓝 ζ] F₁ ∘ A := by
      have h6 : ContinuousAt (fun ζ => P j (f (A ζ + μ / c₁))) ζ := by
        refine ContinuousAt.comp (f := fun ζ => f (A ζ + μ / c₁)) ?_ (ContinuousAt.comp ?_
          (by fun_prop))
        · rw [hA']
          exact (hP.contMDiffOn.contMDiffAt ((isOpen_lt (by fun_prop) continuous_const).mem_nhds
            hcol)).continuousAt
        · rw [hA']
          exact hfc.continuousAt ((isOpen_Ioo.preimage continuous_re).mem_nhds h5)
      have h7 : P j (f (A ζ + μ / c₁)) = φ.symm (s ζ) := by rw [hA', hsj]
      have h8 : ContinuousAt (fun ζ => ‖φ (P j (f (A ζ + μ / c₁))) - c'‖) ζ :=
        ((ContinuousAt.comp_of_eq (φ.continuousAt h2) h6 (h7.trans hsj)).sub_const _).norm
      filter_upwards [(eventually_page F hε hF hμ hζ hφ hc hq isOpen_univ h0 (mem_univ _)).2,
        h6.eventually_mem (φ.open_source.mem_nhds (by simpa only [h7, hsj] using h2)),
        h8.eventually_lt_const (by simpa only [h7, hsj] using h3),
        hAc.continuousAt.eventually (hUo.mem_nhds (x := A ζ) (by
          rw [hAζ]
          exact ⟨hs2.trans_le hz0, hz.2⟩))] with ζ' k1 k2 k3 k4
      have k5 := ((hF₁ (A ζ') ⟨hy₀.trans k4.1, k4.2⟩).2 k4.1).1
      have k6 : 1 / 2 - zeroSign j * (ζ'.re - 1 / 2) ∈ Ioo 0 ℓ := by
        have h9 : (A ζ').re + μ / c₁ = 1 / 2 - zeroSign j * (ζ'.re - 1 / 2) := by
          have := congrArg Complex.re (hA' ζ')
          rwa [← ofReal_div, add_re, ofReal_re] at this
        exact ⟨by linarith [k4.1], by linarith [k4.2]⟩
      have k7 := hfq ⟨_, ζ'.im⟩ k6
      rw [hA'] at k2 k3
      simp only [hζr] at k7
      rw [Function.comp_apply, k5, hA']
      simp only [G₁, hζr, p, G, s, coordinate_eq_of_mem k1.2.1 k7 k2 k3, add_sub_cancel,
        φ.left_inv k2]
    -- the tangent vectors
    obtain ⟨h₁, hh₁⟩ := surjective_tangentVector (he := he) (p := F₁ z)
      (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₁ z (1 : ℂ))
    have h6 : h = -zeroSign j • h₁ := by
      have h7 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₁ (A ζ) := by
        rw [hAζ]
        exact (hF₁s.contMDiffAt ((isOpen_Ioo.preimage continuous_re).mem_nhds
          hz)).mdifferentiableAt (by simp)
      have h8 : HasFDerivAt A L ζ := L.hasFDerivAt.add_const _
      have h9 : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) p ζ = _ :=
        ((h7.hasMFDerivAt.comp ζ h8.hasMFDerivAt).congr_of_eventuallyEq hpA).mfderiv
      refine injective_tangentVector (he := he) (p := p ζ) (hh.symm.trans ?_)
      have h10 : L 1 = (-zeroSign j : ℝ) • (1 : ℂ) := by simp [L]
      have h11 := tangentVector_smul_add_smul (e := N.frame) (p ζ) (-zeroSign j) 0 h₁ 0
      rw [smul_zero, add_zero, zero_smul, add_zero] at h11
      have h12 : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₁ (A ζ) (L 1) =
          (-zeroSign j : ℝ) • mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₁ (A ζ) (1 : ℂ) := by
        rw [h10]
        exact map_smul _ _ _
      rw [hAζ, ← hh₁, hzp] at h12
      rw [h9, hAζ]
      exact h12.trans h11.symm
    have h7 : s ζ = φ (P j (f ⟨r, ζ.im⟩)) := by
      simp only [s]
      rw [coordinate_eq h1 h2 h3 h4, add_sub_cancel]
    obtain ⟨b', hb'⟩ : ∃ b', fderiv ℝ (φ ∘ P j) (f ⟨r, ζ.im⟩) b' = b := by
      obtain ⟨B, hB⟩ := (hP.contDiffAt_comp hφ hcol h2).2
      exact ⟨B.symm b, by rw [← hB]; exact B.apply_symm_apply b⟩
    have h8 := ((hF₁ z hz).2 (hs2.trans_le hz0)).2 hz0 b' h₁ w hh₁.symm
    rw [hz2] at h8
    have h9 := hmk ⟨r, ζ.im⟩ h5
    simp only [r, hζr] at h9
    have h10 := h9 φ hφ c' r' hc hq hsj.symm b'
    rw [hb'] at h10
    rw [h6, smul_mul_assoc, real_inner_smul_left, h10]
    rw [hzp] at h8
    refine h8 ?_
    rw [← hw]
    have h11 : G₁ ⟨r, ζ.im⟩ =ᶠ[𝓝 (f ⟨r, ζ.im⟩)] G ∘ fun y => (ζ, (φ ∘ P j) y) := by
      have h12 := (hP.contMDiffOn.contMDiffAt ((isOpen_lt (by fun_prop)
        continuous_const).mem_nhds hcol)).continuousAt
      filter_upwards [h12.eventually_mem (φ.open_source.mem_nhds h2)] with y hy
      simp only [G₁, G, r, hζr, Function.comp_apply, φ.left_inv hy]
    have h12 : HasFDerivAt (fun y => (ζ, (φ ∘ P j) y))
        ((0 : ℂ →L[ℝ] ℂ).prod (fderiv ℝ (φ ∘ P j) (f ⟨r, ζ.im⟩))) (f ⟨r, ζ.im⟩) :=
      (hasFDerivAt_const _ _).prodMk
        ((hP.contDiffAt_comp hφ hcol h2).1.differentiableAt (by simp)).hasFDerivAt
    have h13 : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G
        (ζ, (φ ∘ P j) (f ⟨r, ζ.im⟩)) :=
      (mdifferentiableAt_page F hε hF hζ hφ (φ.map_source h2) (by rwa [φ.left_inv h2, ← hsj])).1
    have h14 := ((HasMFDerivAt.comp (f ⟨r, ζ.im⟩) (f := fun y => (ζ, (φ ∘ P j) y))
      h13.hasMFDerivAt h12.hasMFDerivAt).congr_of_eventuallyEq h11).mfderiv
    rw [h7, ← hb']
    exact DFunLike.congr_fun h14 b'
  · have h1 := hη0 _ _ hp0 hU
    refine ⟨fun _ => h1, fun hs b h w _ _ => ?_⟩
    rw [h1, hθ r (hsj hs), zero_mul, mul_zero, inner_zero_left]

/-- Near the edge `j` of a disc the conormal spinor `W'` along its surface is the form `θ k` on the
motions of the tuples, and `s` is the value of the adjoint of the linearised equation at `W'`. Up to
the distance `√(2 μ)` from the edge, `s` is small in mean square. -/
structure AlignedField.IsEdgeSpinor {F : PlugField o ι a b c thin T L} {A : Set M} {w₀ d₀ : ℝ}
    {H : Handle w₀ d₀} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
    (N : AlignedField F A H P ν ε δ μ B) (τ : (y : M) → TangentSpace (𝓡 3) y)
    (v : ℝ → M → Fin 3 → ℝ) (Ω Z : Set (ℝ × M)) (σ P' B' : ℝ → M → ℍ[ℝ]) (d : ℝ)
    (foot : ℝ × M → ℝ × M) (Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)) (ℓ C : ℝ)
    (f : Fin g ⊕ Fin g → ℂ → ℂ) (k : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] ℝ) (θ : ℝ → ℝ) (j : Fin g ⊕ Fin g)
    (W' s : ℝ → M → ℍ[ℝ]) : Prop where
  isTestField : IsTestField univ W'
  isConormal : IsConormal N.isFrame τ v σ W'
  isTestField_value : IsTestField univ s
  imQ_mul (t : ℝ) (y : M) : imQ (v t y) * s t y = s t y * imQ (direction N.isFrame τ y)
  eq_zero (t : ℝ) (y : M) (h0 : σ t y = 0) (hy : (t, y) ∉ Z) : W' t y = 0 ∧ s t y = 0
  curveIntegral_le : curveIntegral N.frame σ foot (fun t y => ‖W' t y‖ ^ 2) ≤ C
  isDualValue (Z' : Set (ℝ × M)) (hZ : IsClosed Z') (hZΩ : Z' ⊆ Ω) :
    IsDualValue N.isFrame τ v σ P' B' d foot (curveRegion σ d foot Z') W' s 0
  value (ζ : ℂ) (hr : μ / (1 - 2 * ε + 2 * μ) + √(2 * μ) ≤ 1 / 2 - zeroSign j * (ζ.re - 1 / 2))
    (hζ : ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε)) (φ : OpenPartialHomeomorph S ℂ)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (c' : ℂ) (r : ℝ) (hc : closedBall c' r ⊆ φ.target)
    (hq : stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g) :
    let s (ζ : ℂ) : ℂ := c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im))
    let G (y : ℂ × ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (y.1, φ.symm y.2))
    let p (ζ : ℂ) : ℝ × M := G (ζ, s ζ)
    let t := 1 / 2 - zeroSign j * (ζ.re - 1 / 2)
    φ.symm (s ζ) ≠ c.symm 0 → p ζ ∈ interior Ω →
      (φ.symm (s ζ) ≠ P j (f j ⟨t, ζ.im⟩) → W' (p ζ).1 (p ζ).2 = 0) ∧
      (φ.symm (s ζ) = P j (f j ⟨t, ζ.im⟩) → ∀ (b : ℂ) (h w : ℍ[ℝ]),
        mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) p ζ (1 : ℂ) = tangentVector N.frame (p ζ) h →
        mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (ζ, s ζ) ((0 : ℂ), b) =
          tangentVector N.frame (p ζ) w →
            ⟪h * W' (p ζ).1 (p ζ).2, derivMap N.frame σ (p ζ) w⟫ =
              θ t * k (ζ.re, ζ.im) (pointMotion Ψ u φ c' r (ζ.re, ζ.im) b))
  isEdgePart : N.IsEdgePart Ω σ ℓ C f (tsupport k) j s

omit [CompactSpace S] in
/-- **Forms at an edge** of a disc are conormal spinors along its surface, with a small value of the
adjoint of the linearised equation behind the edge. -/
theorem exists_isEdgeSpinor (F : PlugField o ι a b c thin T L) {ε : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin g → ℂ) u) (hξ : IsSectionOf Φ ρ ξ u)
    {w d K κ ℓ δ a₀ a₁ b₁ : ℝ} (hw : 0 < w) (hd : 2 < d) (hK : 1 ≤ K) (hκ : 0 < κ) (hℓ : 0 < ℓ)
    (hℓ1 : ℓ ≤ 1) (hℓδ : ℓ ≤ δ) (H : Handle w d) (ha₀ : 1 ≤ a₀) (ha₁ : a₀ + 9 ≤ a₁) (hab : a₁ < b₁)
    (hb₁ : b₁ + 1 ≤ H.tubeLength) (hH : ∀ t ≥ a₀, H.speed t = 1)
    (hH1 : ∀ t ∈ Icc a₀ b₁, H.rate t = 1) {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {C : ℕ → ℝ} {f : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} (j : Fin g ⊕ Fin g)
    (hP : IsCollar (range (Sum.elim a b j)) w δ (P j)) (hν : IsSqueeze w δ (P j) (ν j))
    (hPc : ∀ z : ℂ, |z.im| < δ → P j z ∉ c.symm '' closedBall 0 1)
    (hf : IsEdge (zeroSign j) κ ℓ C (ν j) (f j))
    (hfK : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ → |(f j (z.im, z.re)).im| ≤ δ / 2 ∧
      ‖fderiv ℝ (fun z : ℂ => f j (z.im, z.re)) z‖ ≤ K * Real.exp (-κ * |z.im|))
    (hfq : ∀ s : ℝ, ∀ r ∈ Ico 0 ℓ,
      P j (f j (s, r)) ∈ points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - r), s))) :
    ∃ ℓ' ∈ Ioc 0 ℓ, (∀ z : ℂ, z.re ∈ Ioo 0 ℓ' →
      (points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - z.re), z.im))).Nodup) ∧
      ∀ {k : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] ℝ} {θ : ℝ → ℝ}, ContDiff ℝ ∞ k → HasCompactSupport k →
      (∀ t : ℝ, ∀ v ∈ realVectors g, k (0, t) v = 0 ∧ k (1, t) v = 0) → ContDiff ℝ ∞ θ →
      (∀ t ≥ ℓ' / 4, θ t = 0) → ∃ C α₀ μ₀ : ℝ, 0 < μ₀ ∧ ∀ {A : Set M} {H' : Handle w d} {μ B η₀ : ℝ}
        {N : AlignedField F A H' P ν ε δ μ B} {G : ℝ → ExactField o}
        {ξ' : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V' : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}
        {v : ℝ → M → Fin 3 → ℝ} {τ : (y : M) → TangentSpace (𝓡 3) y} {Ω Z' : Set (ℝ × M)}
        {σ P' B' : ℝ → M → ℍ[ℝ]} {d' : ℝ} {foot : ℝ × M → ℝ × M} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]},
        0 < μ → μ ≤ μ₀ → 0 < η₀ → H.IsRaised H' a₁ b₁ → α₀ ≤ ∫ t in a₁..b₁, H'.rate t →
        H.radius (d + 1) + 1 ≤ B → a₀ < B →
        (∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A) →
        N.IsDiscSection K κ ℓ η₀ a₀ (fun ζ => stripForm u (ζ.re, ζ.im))
          (fun j z => f j (z.im, z.re)) G ξ' V' τ v Ω σ P' B' d' foot R' → Z' ⊆ interior Ω →
        (∀ p ∈ N.surface (fun ζ => stripForm u (ζ.re, ζ.im)) ξ',
          (∀ i, p.2 ∉ N.handle i '' closedBall 0 a₀) → 1 ≤ ‖F.winding p.2‖ → p ∈ Z') →
        ∃ W' s : ℝ → M → ℍ[ℝ], N.IsEdgeSpinor τ v Ω Z' σ P' B' d' foot Ψ u ℓ C
          (fun j z => f j (z.im, z.re)) k θ j W' s := by
  have hδ : 0 < δ := hℓ.trans_le hℓδ
  have hfδ (z : ℂ) (hz : z.re ∈ Ioo 0 ℓ) : |(f j (z.im, z.re)).im| < δ :=
    (hfK z hz).1.trans_lt (half_lt_self hδ)
  obtain ⟨ℓ', hℓ', hm⟩ := exists_edgeForm ha hb hu h hsm hξ hℓ hP hf fun s r hr => ⟨by
    obtain rfl | h0 := hr.1.eq_or_lt
    · rwa [hf.im_eq_zero, abs_zero]
    · exact hfδ ⟨r, s⟩ ⟨h0, hr.2⟩, hfq s r hr⟩
  refine ⟨ℓ', hℓ', ?_, fun {k θ} hk hkc hkr hθ hθ0 => ?_⟩
  · obtain ⟨K₀, m, -, -, h1⟩ := hm (η := fun _ => 0) contDiff_const HasCompactSupport.zero
      fun t v _ => ⟨rfl, rfl⟩
    exact fun z hz => (h1 z hz).2.1
  obtain ⟨K₀, m, hm1, hm2, hm3⟩ := hm hk hkc hkr
  obtain ⟨K₁, hK₁, hK₁'⟩ := exists_norm_cutoff_le (ℓ := ℓ) (L := reCLM) hℓ'.1 hθ hθ0 hm1 hm2
  have hθm (z : ℂ) (hz : z.re ∈ Ioo 0 ℓ) (h1 : θ z.re ≠ 0) : z.re ≤ ℓ / 4 ∧ z.re ∈ Ioo 0 ℓ' := by
    have h2 : z.re < ℓ' / 4 := by
      by_contra h
      exact h1 (hθ0 _ (not_lt.1 h))
    exact ⟨by linarith [hℓ'.2], hz.1, by linarith [hℓ'.1]⟩
  have hkm (z : ℂ) (hz : z.re ∈ Ioo 0 ℓ) :
      let q : ℝ × ℝ := (1 / 2 + zeroSign j * (1 / 2 - z.re), z.im)
      (k q = 0 → θ z.re • m z = 0) ∧ ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c : ℂ) (r : ℝ),
        closedBall c r ⊆ φ.target → stripForm u q ∈ onePoint φ c r g →
        P j (f j (z.im, z.re)) = φ.symm (c + coordinate φ c r (stripForm u q)) → ∀ b : ℂ,
        θ z.re * k q (pointMotion Ψ u φ c r q (fderiv ℝ (φ ∘ P j) (f j (z.im, z.re)) b)) =
          ⟪θ z.re • m z, b⟫ := by
    intro q
    by_cases h1 : θ z.re = 0
    · simp [h1]
    obtain ⟨h2, -, h3⟩ := hm3 z (hθm z hz h1).2
    exact ⟨fun h => by rw [h2 h, smul_zero], fun φ hφ c r hc hq hs b => by
      rw [real_inner_smul_left, h3 φ hφ c r hc hq hs b]⟩
  have hfc : ContDiffOn ℝ ∞ (fun z : ℂ => f j (z.im, z.re)) {z | z.re ∈ Ioo 0 ℓ} :=
    hf.contDiffOn.comp (imCLM.contDiff.prodMk reCLM.contDiff).contDiffOn
      fun z hz => ⟨mem_univ _, by linarith [hz.1], hz.2⟩
  obtain ⟨C, α₀, μ₀, hμ₀, h64⟩ := exists_edgeConormal hw hd hK hκ hℓ hℓ1 hℓδ H ha₀ ha₁ hab hb₁ hH
    hH1 (a := a) (b := b) (o := o) (ι := ι) (c := c) (T := T) (L := L) (P := P) (ν := ν) (j := j)
    (fun z hz => ⟨hP.contMDiffOn.contMDiffAt
      ((isOpen_lt (by fun_prop) continuous_const).mem_nhds hz), hP.injective_mfderiv z hz⟩) hν
    (q := fun ζ => stripForm u (ζ.re, ζ.im)) (X := fun j z => f j (z.im, z.re)) hfc hfK
    (fun z hz => hfq z.im z.re (Ioo_subset_Ico_self hz)) (hkc.isCompact.image continuous_snd) hK₁
    (fun z hz => ⟨(hK₁' z hz).1, (hK₁' z hz).2.1, (hK₁' z hz).2.2, fun h1 =>
      ⟨(hθm z hz (left_ne_zero_of_smul h1)).1, (1 / 2 + zeroSign j * (1 / 2 - z.re), z.im),
        subset_tsupport _ fun h2 => h1 ((hkm z hz).1 h2), rfl⟩⟩)
  refine ⟨|C| + |C| ^ 3, α₀, min μ₀ (min ε (min (1 / 16) (ℓ / 16))), by
    have := hε.1
    positivity, ?_⟩
  intro A H' μ B η₀ N G ξ' V' v τ Ω Z' σ P' B' d' foot R' hμ hμ₁ hη₀ hraise hα hB haB hA hN hZ'Ω hZ'
  set c₁ := 1 - 2 * ε + 2 * μ with hc₁'
  obtain ⟨hμ₂, hμε, hμ1, hμℓ⟩ : μ ≤ μ₀ ∧ μ ≤ ε ∧ μ ≤ 1 / 16 ∧ μ ≤ ℓ / 16 := by
    simpa only [le_min_iff] using hμ₁
  have hS := hN.isCurveSetting
  have hc₁ : 1 / 2 ≤ c₁ := by linarith [hε.2]
  have hμc : μ / c₁ ≤ 2 * μ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  obtain ⟨y₀, F₁, W', s, Q, hy₀, hinj, hsm₁, hQ, hQU, hQm, k1, k2, k3, k4, k5, -, k7, k8, k9,
    hpt⟩ := h64 (G := G) hμ hμ₂ hμε hε.2 hη₀ hraise hα hB
      (fun x hx hx' => ⟨hA x hx hx', (hF x hx hx').1⟩) hN
      fun p hp hp' hw => hZ'Ω (hZ' p hp hp' hw)
  set U := {z : ℂ | z.re ∈ Ioo y₀ (ℓ / 2)} with hU
  have hUo : IsOpen U := isOpen_Ioo.preimage continuous_re
  have hFZ (z : ℂ) (hz : z ∈ U) : F₁ z ∈ Z' := by
    obtain ⟨l1, l2, l3, -⟩ := hpt z hz
    exact hZ' _ l1 l2 l3.ge
  refine ⟨W', s, k1, k2, k3, k4, fun t y h0 hy => k5 t y h0 fun ⟨z, hz, h⟩ => hy (h ▸
    hFZ z (hQU hz).1), k7.trans ?_, k8, ?_, ?_⟩
  · exact (le_abs_self C).trans (le_add_of_nonneg_right (by positivity))
  · -- the values
    intro ζ hr hζ φ hφ c' r' hc hq s p r t h0 hp
    refine edge_form F hε (fun x hx hx' => (hF x hx hx').1) hℓ1 (N := N) hμ hA hP
      (fun z hz h => hPc z hz ⟨0, by simp, h.symm⟩) hfδ hfc.continuousOn
      (fun z hz => hfq z.im z.re (Ioo_subset_Ico_self hz)) (fun t ht => hθ0 t (by linarith [hℓ'.2]))
      (fun z hz => (hkm z hz).2) N.isFrame hy₀ hsm₁ ?_ ?_ ?_ ζ hr hζ φ hφ c' r' hc hq h0 ?_
    · linarith
    · intro z hz
      obtain ⟨-, -, -, -, l1, l2⟩ := hpt z hz
      exact ⟨l1, l2⟩
    · exact fun t y h0 hy => (k5 t y h0 fun ⟨z, hz, h⟩ => hy ⟨z, (hQU hz).1, h⟩).1
    · obtain ⟨t, l1, -⟩ := exists_points_eq_cons_coordinate hq rfl
      exact (hN.page_props haB (by rwa [hraise.radius_eq]) (by linarith) hε hμ
        (fun x hx hx' => ⟨hA x hx hx', (hF x hx hx').2⟩) hζ
          (l1 ▸ Multiset.mem_cons_self _ _) h0).2.2.2.1 hp
  · -- the part near the edge
    refine N.isEdgePart k3.1.continuous hinj hsm₁ hQ (fun z hz => (hQU hz).1)
      (fun z hz => ?_) (fun z hz hzμ => ?_) (fun t y h0 hy => (k5 t y h0 hy).2) (C := C) k9 ?_
    · obtain ⟨l1, -, l2, l3, l4, l5⟩ := hpt z hz
      exact ⟨hZ'Ω (hFZ z hz), (hN.eq_zero_iff _ (hZ'Ω (hFZ z hz)) (norm_ne_zero_iff.1
        (l2.trans_ne one_ne_zero))).2 l1, l3, l4, fun h0 => (l5 h0).1⟩
    · set z' : ℂ := z + μ / (1 - 2 * ε + 2 * μ : ℝ) with hz'
      have hz₁ : z'.re = z.re + μ / c₁ := by
        rw [hz', ← ofReal_div, add_re, ofReal_re]
      have hz₂ : z'.re ∈ Ioo 0 ℓ := by
        have h1 : 0 < μ / c₁ := by positivity
        rw [hz₁]
        exact ⟨by linarith [Real.sqrt_nonneg (2 * μ)], by linarith [(hQU hz).1.2]⟩
      let q (x : ℂ) : ℝ × ℝ := (1 / 2 + zeroSign j * (1 / 2 - x.re), x.im)
      have hq : Continuous q := by fun_prop
      exact mem_closure_iff_frequently.2 (hq.continuousAt.tendsto.frequently
        (((mem_closure_iff_frequently.1 (hQm z hz hzμ)).and_eventually
          ((isOpen_Ioo.preimage continuous_re).mem_nhds hz₂)).mono fun x hx h0 =>
            hx.1 ((hkm x hx.2).1 h0)))
    · calc C ^ 2 * C ≤ |C| ^ 3 := by
            rw [← pow_succ, ← abs_pow]
            exact le_abs_self _
        _ ≤ _ := le_add_of_nonneg_left (abs_nonneg C)

end SeibergWitten.HeegaardPlug
