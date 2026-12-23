/-
Motions of the points of a holomorphic disc at its edges.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeNormalField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeParts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeVelocity

/-!
# Motions at the edges

Near an edge of a holomorphic disc a motion of its tuples moves the points along the collars of the
curves. Behind the edge this motion goes on as a normal field of the surface of the disc, and there
the error of the linearised equation is small in mean square.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.IsEdgeMotion`: normal fields for a motion at an edge.

## Main result

* `SeibergWitten.HeegaardPlug.exists_isEdgeMotion`: motions at an edge are normal fields.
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
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} {x y : SymmetricProductSpace S g}
  {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {ξ : StripSections g p}

/-- The mean square of a function that is bounded on the right of a line. -/
private theorem setIntegral_norm_sq_le {U : Set ℂ} {g : ℂ → ℂ} (hg : IsPlaneTest U g) {F : ℂ → ℝ}
    {s C C' : ℝ} {B : Set ℂ} (hB : IsCompact B) (hU : MeasurableSet U)
    (hF : IntegrableOn F {z ∈ U | z.re < s}) (hgF : ∀ z, ‖g z‖ ^ 2 ≤ F z)
    (hle : ∫ z in {z ∈ U | z.re < s}, F z ≤ C')
    (hgB : ∀ z ∈ U, g z ≠ 0 → s ≤ z.re → z ∈ B ∧ ‖g z‖ ≤ C) :
    ∫ z in U, ‖g z‖ ^ 2 ≤ C' + C ^ 2 * volume.real B := by
  have h0 : HasCompactSupport fun z => ‖g z‖ ^ 2 :=
    hg.hasCompactSupport.comp_left (g := fun x : ℂ => ‖x‖ ^ 2) (by simp)
  have h1 : IntegrableOn (fun z => ‖g z‖ ^ 2) U := (Continuous.integrable_of_hasCompactSupport
    (hg.contDiff.continuous.norm.pow 2) h0).integrableOn
  have hm : MeasurableSet {z : ℂ | z.re < s} := (isOpen_Iio.preimage continuous_re).measurableSet
  rw [← integral_inter_add_sdiff hm h1]
  refine add_le_add ((setIntegral_mono (h1.mono_set inter_subset_left) hF hgF).trans hle) ?_
  have h2 : ∫ z in U \ {z | z.re < s}, ‖g z‖ ^ 2 = ∫ z in (U \ {z | z.re < s}) ∩ B, ‖g z‖ ^ 2 :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hU.diff hm) inter_subset_left fun z hz => by
      by_contra h
      exact hz.2 ⟨hz.1, (hgB z hz.1.1 (fun h0 => h (by simp [h0])) (not_lt.1 hz.1.2)).1⟩
  rw [h2]
  have h3 : volume ((U \ {z | z.re < s}) ∩ B) < ⊤ :=
    (measure_mono inter_subset_right).trans_lt hB.measure_lt_top
  refine (Real.le_norm_self _).trans ((norm_setIntegral_le_of_norm_le_const h3 (C := C ^ 2)
    fun z hz => ?_).trans (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right
      hB.measure_lt_top.ne) (sq_nonneg C)))
  rw [norm_pow, norm_norm]
  by_cases h0 : g z = 0
  · simp [h0, sq_nonneg]
  · exact pow_le_pow_left₀ (norm_nonneg _) (hgB z hz.1.1 h0 (not_lt.1 hz.1.2)).2 2

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannSurface S]
  [Nonempty S] in
/-- A motion of a point of the disc, in coordinates of its own. -/
private theorem derivMap_eq_pageMotion (F : PlugField o ι a b c thin T L) {ε μ : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x) {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {σ : ℝ → M → ℍ[ℝ]}
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => σ p.1 p.2) {ζ : ℂ}
    (hζ : ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε)) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {c' : ℂ} {r : ℝ}
    (hq : stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g) {P₀ : ℂ → S} {y₀ m : ℂ}
    (hP : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P₀ y₀)
    (hP0 : P₀ y₀ = φ.symm (c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im))))
    (h0 : P₀ y₀ ≠ c.symm 0) {X : Fin g → ℂ} {t : ℝ}
    (hX : t • pointVelocity Φ φ c' r ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) X =
      fderiv ℝ (φ ∘ P₀) y₀ m) {w : ℍ[ℝ]} :
    let f (y : ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ (ζ, P₀ y))
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) f y₀ m = tangentVector e (f y₀) w →
      derivMap e σ (f y₀) w = t • pageMotion F ε μ σ Φ u ξ φ c' r ζ X := by
  intro f hw
  obtain ⟨t', h1, h2, h3, h4⟩ := exists_points_eq_cons_coordinate hq hP0
  have h5 : c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im)) = φ (P₀ y₀) := by
    rw [coordinate_eq h1 h2 h3 h4, add_sub_cancel]
  have h6 : ContDiffAt ℝ ∞ (φ ∘ P₀) y₀ :=
    ((contMDiffAt_of_mem_maximalAtlas (mem_maximalAtlas_real hφ) h2).comp y₀ hP).contDiffAt
  have h7 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ f y₀ :=
    (F.contMDiffAt_pageMap_narrowPoint hε (x := (ζ, P₀ y₀)) ⟨hζ, h0⟩ hF).comp y₀
      (f := fun y => (ζ, P₀ y)) (contMDiffAt_const.prodMk hP)
  rw [derivMap_eq_fderiv hσ (h7.mdifferentiableAt (by simp)) hw]
  set l : ℂ → ℍ[ℝ] := fun y => σ (F.pageMap (narrowPoint ε μ (ζ, φ.symm y))).1
    (F.pageMap (narrowPoint ε μ (ζ, φ.symm y))).2 with hl
  have h8 : DifferentiableAt ℝ l (φ (P₀ y₀)) :=
    mdifferentiableAt_iff_differentiableAt.1 ((hσ.mdifferentiableAt (by simp)).comp _
      (mdifferentiableAt_page F hε hF hζ hφ (φ.map_source h2) (by rwa [φ.left_inv h2])).2)
  have h9 : (fun y => σ (f y).1 (f y).2) =ᶠ[𝓝 y₀] l ∘ (φ ∘ P₀) := by
    filter_upwards [hP.continuousAt.eventually (φ.open_source.mem_nhds h2)] with y hy
    simp only [hl, Function.comp_apply, φ.left_inv hy, f]
  rw [h9.fderiv_eq, fderiv_comp y₀ h8 (h6.differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, ← hX, map_smul, pageMotion, ContinuousLinearMap.comp_apply, h5]
  rfl

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannSurface S]
  [Nonempty S] in
/-- The values of a field at an edge, in the pages. -/
private theorem edge_value (F : PlugField o ι a b c thin T L) {ε μ : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x) {w d B : ℝ} {A : Set M} {H' : Handle w d}
    {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {δ ℓ : ℝ} (hℓ1 : ℓ ≤ 1)
    {N : AlignedField F A H' P ν ε δ μ B} (hμ : 0 < μ) {j : Fin g ⊕ Fin g}
    (hA : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    (hP : ∀ z : ℂ, |z.im| < δ → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (P j) z)
    (hPc : ∀ z : ℂ, |z.im| < δ → P j z ≠ c.symm 0) {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ → |(f z).im| < δ) {X : ℝ × ℝ → Fin g → ℂ} {θ : ℝ → ℝ}
    (hθ : ∀ t ≥ ℓ / 4, θ t = 0) {m : ℂ → ℂ}
    (hmX : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ → let q := (1 / 2 + zeroSign j * (1 / 2 - z.re), z.im)
      ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c : ℂ) (r : ℝ),
        closedBall c r ⊆ φ.target → stripForm u q ∈ onePoint φ c r g →
        P j (f z) = φ.symm (c + coordinate φ c r (stripForm u q)) →
        θ z.re • pointVelocity Φ φ c r (q, CR.rep ξ q) (X q) = fderiv ℝ (φ ∘ P j) (f z) (m z))
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ N.frame univ) {σ : ℝ → M → ℍ[ℝ]}
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => σ p.1 p.2)
    {y₀ : ℝ} (hy₀ : y₀ < 0) {F₁ : ℂ → ℝ × M} {η : ℝ → M → ℍ[ℝ]} :
    let c₁ := 1 - 2 * ε + 2 * μ
    let G₁ (z y : ℂ) : ℝ × M := F.pageMap (narrowPoint ε μ
      (⟨1 / 2 + zeroSign j * (1 / 2 - z.re), z.im⟩, P j y))
    μ / c₁ < ℓ / 4 →
    (∀ z : ℂ, z.re ∈ Ioo y₀ (ℓ / 2) → (z.re ≤ 0 → (F₁ z).2 ∈ (N.handle j).target ∪
      N.line j '' {x ∈ lineDomain δ μ (-δ) (N.delay j) | 0 ≤ x.2}) ∧
      (0 < z.re → let z' : ℂ := z + μ / c₁
        F₁ z = G₁ z' (f z') ∧ (√(2 * μ) ≤ z.re → ∀ h : ℍ[ℝ],
          mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (G₁ z') (f z') (m z') =
            tangentVector N.frame (F₁ z) h →
              η (F₁ z).1 (F₁ z).2 = derivMap N.frame σ (F₁ z) h))) →
    (∀ t y, σ t y = 0 → (t, y) ∉ F₁ '' {z | z.re ∈ Ioo y₀ (ℓ / 2)} → η t y = 0) →
    ∀ ζ : ℂ, let r := 1 / 2 - zeroSign j * (ζ.re - 1 / 2)
      μ / c₁ + √(2 * μ) ≤ r → ε - μ + c₁ * ζ.re ∈ Ioo ε (1 - ε) →
      ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c' : ℂ) (r' : ℝ), closedBall c' r' ⊆ φ.target →
      stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r' g →
      let s := φ.symm (c' + coordinate φ c' r' (stripForm u (ζ.re, ζ.im)))
      let p := F.pageMap (narrowPoint ε μ (ζ, s))
      s ≠ c.symm 0 → σ p.1 p.2 = 0 → (s ≠ P j (f ⟨r, ζ.im⟩) → η p.1 p.2 = 0) ∧
        (s = P j (f ⟨r, ζ.im⟩) → η p.1 p.2 =
          θ r • pageMotion F ε μ σ Φ u ξ φ c' r' ζ (X (ζ.re, ζ.im))) := by
  intro c₁ G₁ hμℓ hF₁ hη0 ζ r hr hζ φ hφ c' r' hc hq s p h0 hp0
  have hs2 : 0 < √(2 * μ) := Real.sqrt_pos.2 (by positivity)
  have hc₁ : 0 < c₁ := by linarith [hε.2]
  have hμ₁ : 0 < μ / c₁ := by positivity
  obtain ⟨z, hz, hz1, hz2, hzp, hsj⟩ | ⟨hU, hsj⟩ := exists_or_of_collarPoint hε hμ hA
    (f := fun _ => f) hPc hf hℓ1 hy₀ hζ h0 hμℓ ((lt_add_of_pos_right _ hs2).trans_le hr)
      fun z hz => (hF₁ z hz).imp_right fun h hz0 => (h hz0).1
  · refine ⟨fun h => absurd hsj h, fun _ => ?_⟩
    replace hz1 : z.re = r - μ / c₁ := hz1
    replace hzp : F₁ z = p := hzp
    have hz0 : √(2 * μ) ≤ z.re := hz1 ▸ le_sub_iff_add_le'.2 hr
    obtain ⟨h3, h4⟩ := (hF₁ z hz).2 (hs2.trans_le hz0)
    have h5 : r ∈ Ioo 0 ℓ := ⟨by linarith [hz.2], by linarith [hz.2]⟩
    have hζr : (1 / 2 + zeroSign j * (1 / 2 - r) : ℝ) = ζ.re := by
      have hsign : zeroSign j * zeroSign j = 1 := by cases j <;> norm_num [zeroSign]
      simp only [r]
      linear_combination (ζ.re - 1 / 2) * hsign
    have hG : G₁ ⟨r, ζ.im⟩ = fun y => F.pageMap (narrowPoint ε μ (ζ, P j y)) := by
      simp only [G₁, hζr]
    rw [hz2, hG] at h3 h4
    obtain ⟨w, hw⟩ := surjective_tangentVector (he := he) (p := F₁ z)
      (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun y => F.pageMap (narrowPoint ε μ (ζ, P j y)))
        (f ⟨r, ζ.im⟩) (m ⟨r, ζ.im⟩))
    have h10 := hmX ⟨r, ζ.im⟩ h5
    dsimp only at h10
    rw [hζr] at h10
    rw [← hzp, h4 hz0 w hw.symm, h3]
    rw [h3] at hw
    exact derivMap_eq_pageMotion F hε hF hσ hζ hφ hq (hP _ (hf ⟨r, ζ.im⟩ h5)) hsj.symm
      (hPc _ (hf ⟨r, ζ.im⟩ h5)) (h10 φ hφ c' r' hc hq hsj.symm) hw.symm
  · have h1 := hη0 _ _ hp0 hU
    exact ⟨fun _ => h1, fun hs => by rw [h1, hθ r (hsj hs), zero_smul]⟩

/-- Near the edge `j` of a disc the normal field `η` of its surface is the motion `θ X` of the
tuples, and `w` is the linearised equation at `η`. Up to the distance `√(2 μ)` from the edge, `w`
is small in mean square. -/
structure AlignedField.IsEdgeMotion {F : PlugField o ι a b c thin T L} {A : Set M} {w₀ d₀ : ℝ}
    {H : Handle w₀ d₀} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
    (N : AlignedField F A H P ν ε δ μ B) (τ : (y : M) → TangentSpace (𝓡 3) y)
    (v : ℝ → M → Fin 3 → ℝ) (Ω Z : Set (ℝ × M)) (σ P' B' : ℝ → M → ℍ[ℝ]) (d : ℝ)
    (foot : ℝ × M → ℝ × M) (Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)) (ξ : StripSections g p) (ℓ C : ℝ)
    (f : Fin g ⊕ Fin g → ℂ → ℂ) (X : ℝ × ℝ → Fin g → ℂ) (θ : ℝ → ℝ) (j : Fin g ⊕ Fin g)
    (η w : ℝ → M → ℍ[ℝ]) : Prop where
  isTestField : IsTestField univ η
  isTestField_equation : IsTestField univ w
  imQ_mul (t : ℝ) (y : M) : imQ (v t y) * η t y = η t y * imQ (direction N.isFrame τ y)
  eq_curveOperator (t : ℝ) (y : M) (h0 : σ t y = 0) :
    w t y = curveOperator N.isFrame τ P' B' σ (normalField N.isFrame τ v σ d foot η) t y
  isTestField_spread : IsTestField (curveRegion σ d foot Z) (spread σ d foot η)
  curveIntegral_le : curveIntegral N.frame σ foot (fun t y => ‖η t y‖ ^ 2) ≤ C ^ 2
  value (ζ : ℂ) (hr : μ / (1 - 2 * ε + 2 * μ) + √(2 * μ) ≤ 1 / 2 - zeroSign j * (ζ.re - 1 / 2))
    (hζ : ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε)) (φ : OpenPartialHomeomorph S ℂ)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (c' : ℂ) (r : ℝ) (hc : closedBall c' r ⊆ φ.target)
    (hq : stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g) :
    let s := φ.symm (c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im)))
    let p := F.pageMap (narrowPoint ε μ (ζ, s))
    let t := 1 / 2 - zeroSign j * (ζ.re - 1 / 2)
    s ≠ c.symm 0 → p ∈ interior Ω → (s ≠ P j (f j ⟨t, ζ.im⟩) → η p.1 p.2 = 0) ∧
      (s = P j (f j ⟨t, ζ.im⟩) →
        η p.1 p.2 = θ t • pageMotion F ε μ σ Φ u ξ φ c' r ζ (X (ζ.re, ζ.im)))
  isEdgePart : N.IsEdgePart Ω σ ℓ C f (tsupport X) j w

omit [RiemannSurface S] [Nonempty S] in
/-- **Fields at an edge** for a motion of the tuples. -/
private theorem exists_edgeMotion (F : PlugField o ι a b c thin T L) {ε : ℝ}
    (hε : ε ∈ Ioc 0 (1 / 4)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    {w d K κ ℓ δ a₀ a₁ b₁ : ℝ} (hw : 0 < w) (hd : 2 < d) (hK : 1 ≤ K) (hκ : 0 < κ) (hℓ : 0 < ℓ)
    (hℓ1 : ℓ ≤ 1) (hℓδ : ℓ ≤ δ) (H : Handle w d) (ha₀ : 1 ≤ a₀) (ha₁ : a₀ + 9 ≤ a₁) (hab : a₁ < b₁)
    (hb₁ : b₁ + 1 ≤ H.tubeLength) (hH : ∀ t ≥ a₀, H.speed t = 1)
    (hH1 : ∀ t ∈ Icc a₀ b₁, H.rate t = 1) {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {f : Fin g ⊕ Fin g → ℂ → ℂ} (j : Fin g ⊕ Fin g)
    (hP : ∀ z : ℂ, |z.im| < δ → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (P j) z ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z)) (hν : IsSqueeze w δ (P j) (ν j))
    (hPc : ∀ z : ℂ, |z.im| < δ → P j z ∉ c.symm '' closedBall 0 1)
    (hf : ContDiffOn ℝ ∞ (f j) {z | z.re ∈ Ioo 0 ℓ})
    (hfK : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
      |(f j z).im| ≤ δ / 2 ∧ ‖fderiv ℝ (f j) z‖ ≤ K * Real.exp (-κ * |z.im|))
    (hfq : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
      P j (f j z) ∈ points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - z.re), z.im)))
    -- the motion
    {X : ℝ × ℝ → Fin g → ℂ} {θ : ℝ → ℝ} (hθ : ∀ t ≥ ℓ / 4, θ t = 0) {m : ℂ → ℂ} {K₁ : ℝ}
    {T' : Set ℝ} (hT : IsCompact T') (hm : ContDiffOn ℝ ∞ m {z | z.re ∈ Ioo 0 ℓ})
    (hmK : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ → ‖m z‖ ≤ K₁ ∧ ‖fderiv ℝ m z‖ ≤ K₁ ∧ |(m z).im| ≤ K₁ * z.re ∧
      (m z ≠ 0 → z.re ≤ ℓ / 4 ∧ z.im ∈ T'))
    (hmX : ∀ z : ℂ, z.re ∈ Ioo 0 ℓ → let q := (1 / 2 + zeroSign j * (1 / 2 - z.re), z.im)
      (X q = 0 → m z = 0) ∧ ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c : ℂ) (r : ℝ),
        closedBall c r ⊆ φ.target → stripForm u q ∈ onePoint φ c r g →
        P j (f j z) = φ.symm (c + coordinate φ c r (stripForm u q)) →
        θ z.re • pointVelocity Φ φ c r (q, CR.rep ξ q) (X q) = fderiv ℝ (φ ∘ P j) (f j z) (m z)) :
    ∃ C α₀ μ₀ : ℝ, 0 < μ₀ ∧ ∀ {A : Set M} {H' : Handle w d} {μ B η₀ : ℝ}
      {N : AlignedField F A H' P ν ε δ μ B} {G : ℝ → ExactField o}
      {ξ' : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V' : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}
      {v : ℝ → M → Fin 3 → ℝ} {τ : (y : M) → TangentSpace (𝓡 3) y} {Ω Z' : Set (ℝ × M)}
      {σ P' B' : ℝ → M → ℍ[ℝ]} {d' : ℝ} {foot : ℝ × M → ℝ × M} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]},
      0 < μ → μ ≤ μ₀ → 0 < η₀ → H.IsRaised H' a₁ b₁ → α₀ ≤ ∫ t in a₁..b₁, H'.rate t →
      H.radius (d + 1) + 1 ≤ B → a₀ < B →
      (∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A) →
      N.IsDiscSection K κ ℓ η₀ a₀ (fun ζ => stripForm u (ζ.re, ζ.im)) f G ξ' V' τ v Ω σ P' B' d'
        foot R' → Z' ⊆ interior Ω → (∀ p ∈ N.surface (fun ζ => stripForm u (ζ.re, ζ.im)) ξ',
        (∀ i, p.2 ∉ N.handle i '' closedBall 0 a₀) → 1 ≤ ‖F.winding p.2‖ → p ∈ Z') →
      ∃ η w : ℝ → M → ℍ[ℝ],
        N.IsEdgeMotion τ v Ω Z' σ P' B' d' foot Φ u ξ ℓ C f X θ j η w := by
  obtain ⟨C, α₀, μ₀, hμ₀, h39⟩ := exists_edgeField hw hd hK hκ hℓ hℓ1 hℓδ H ha₀ ha₁ hab hb₁ hH hH1
    (a := a) (b := b) (o := o) (ι := ι) (c := c) (T := T) (L := L)
    (P := P) (ν := ν) (j := j) hP hν (q := fun ζ => stripForm u (ζ.re, ζ.im)) (X := f) hf hfK
    hfq hT hm hmK
  set V := volume.real (Icc 0 1 ×ℂ T') with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  refine ⟨1 + |C| * (|C| + C ^ 2 * V) + |C| ^ 5, α₀, min μ₀ (min ε (min (1 / 16) (ℓ / 16))), by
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
  obtain ⟨y₀, F₁, k, k', A₁, A₁', Q, g₁, hy₀, hch, hinj, hsm, hg, hint, hle, hpt⟩ :=
    h39 (G := G) hμ hμ₂ hμε hε.2 hη₀ hraise hα hB
      (fun x hx hx' => ⟨hA x hx hx', (hF x hx hx').1⟩) hN
      fun p hp hp' hw => hZ'Ω (hZ' p hp hp' hw)
  set U := {z : ℂ | z.re ∈ Ioo y₀ (ℓ / 2)} with hU
  have hUo : IsOpen U := isOpen_Ioo.preimage continuous_re
  obtain ⟨η, w, h1, h2, h3, h4, h5, h6, h7⟩ := hch.exists_field g₁ hg
  have hFZ (z : ℂ) (hz : z ∈ U) : F₁ z ∈ Z' := by
    obtain ⟨k1, k2, k3, -⟩ := hpt z hz
    exact hZ' _ k1 k2 k3.ge
  refine ⟨η, w, h1, h2, h3, h4, h7 _ fun p _ hp _ => ?_, ?_, ?_, ?_⟩
  · obtain ⟨z, hz, hzp⟩ := hp
    exact hzp ▸ hFZ z (hg.tsupport_subset hz)
  · -- the norm
    have k1 := setIntegral_norm_sq_le hg (isCompact_Icc.reProdIm hT) hUo.measurableSet hint
      (fun z => le_add_of_nonneg_right (sq_nonneg _)) (hle.trans ((mul_le_mul_of_nonneg_right
        (le_abs_self C) (Real.sqrt_nonneg _)).trans (mul_le_of_le_one_right (abs_nonneg _)
          (Real.sqrt_le_one.2 (by linarith))))) (C := C) fun z hz h0 hzμ => by
        have hz0 : 0 < z.re := (Real.sqrt_pos.2 (by positivity)).trans_le hzμ
        obtain ⟨-, -, -, k2, -, -, -, k3⟩ := hpt z hz
        have k4 : z.re < ℓ / 2 := hz.2
        exact ⟨⟨⟨hz0.le, show z.re ≤ 1 by linarith⟩, k2 h0⟩, ((k3 hz0).2 hzμ).1⟩
    refine (hch.curveIntegral_le η h1.1.continuous _ hg.hasCompactSupport hg.tsupport_subset
      (fun t y h0 hy => ?_) g₁ (.inl fun z hz => (h5 z hz).1)).1.trans ?_
    · by_contra h
      exact hy (h6 t y h0 h).1
    · have k2 : 0 ≤ |C| * (|C| + C ^ 2 * V) := by positivity
      have k3 : 0 ≤ |C| ^ 5 := by positivity
      have k4 : C * ∫ z in U, ‖g₁ z‖ ^ 2 ≤ |C| * (|C| + C ^ 2 * V) :=
        (mul_le_mul_of_nonneg_right (le_abs_self C) (integral_nonneg fun z => sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left k1 (abs_nonneg C))
      nlinarith
  · -- the values
    intro ζ hr hζ φ hφ c' r' hc hq s p r h0 hp
    refine edge_value F hε (fun x hx hx' => (hF x hx hx').1) hℓ1 (N := N) hμ hA
      (fun z hz => (hP z hz).1) (fun z hz h => hPc z hz ⟨0, by simp, h.symm⟩) (fun z hz => ?_) hθ
      (fun z hz => (hmX z hz).2) N.isFrame hS.isNormalSection.contMDiff hy₀ (F₁ := F₁) ?_ ?_ ?_ ζ hr
      hζ φ hφ c' r' hc hq h0 ?_
    · exact (hfK z hz).1.trans_lt (half_lt_self (hℓ.trans_le hℓδ))
    · linarith
    · intro z hz
      obtain ⟨-, -, -, -, -, -, k1, k2⟩ := hpt z hz
      refine ⟨k1, fun hz0 => ⟨(k2 hz0).1, fun hzμ h hh => ?_⟩⟩
      rw [(h5 z hz).1]
      exact ((k2 hz0).2 hzμ).2.2 h hh
    · exact fun t y h0 hy => (h6 t y h0 fun h => hy (image_mono hg.tsupport_subset h)).1
    · obtain ⟨t, k1, -⟩ := exists_points_eq_cons_coordinate hq rfl
      exact (hN.page_props haB (by rwa [hraise.radius_eq]) (by linarith) hε hμ
        (fun x hx hx' => ⟨hA x hx hx', (hF x hx hx').2⟩) hζ
          (k1 ▸ Multiset.mem_cons_self _ _) h0).2.2.2.1 hp
  · -- the part near the edge
    have k0 : 0 ≤ |C| * (|C| + C ^ 2 * V) := by positivity
    refine N.isEdgePart h2.1.continuous hinj hsm hg.hasCompactSupport hg.tsupport_subset
      (fun z hz => ?_) (fun z hz hzμ => ?_)
      (fun t y h0 hy => by_contra fun h => hy (by_contra fun h' => h (h6 t y h0 h').2))
      (C := C) (C' := |C| ^ 3) ?_ (by
        linarith [show C ^ 2 * |C| ^ 3 = |C| ^ 5 by rw [← sq_abs C]; ring])
    · obtain ⟨k1, -, k2, -, k3, -, k4, k5⟩ := hpt z hz
      exact ⟨hZ'Ω (hFZ z hz), (hN.eq_zero_iff _ (hZ'Ω (hFZ z hz)) (norm_ne_zero_iff.1
        (k2.trans_ne one_ne_zero))).2 k1, k3, k4, fun h0 => (k5 h0).1⟩
    · have hzU := hg.tsupport_subset hz
      let q (x : ℂ) : ℝ × ℝ :=
        (1 / 2 + zeroSign j * (1 / 2 - (x + μ / c₁ : ℂ).re), (x + μ / c₁ : ℂ).im)
      have hq : Continuous q := by fun_prop
      refine mem_closure_iff_frequently.2 (hq.continuousAt.tendsto.frequently
        (p := fun x => X x ≠ 0) (((mem_closure_iff_frequently.1 hz).and_eventually
          (inter_mem (hUo.mem_nhds hzU) ((isOpen_Ioi.preimage continuous_re).mem_nhds
            hzμ))).mono fun x hx h0 => hx.1 ?_))
      have hx0 : 0 < x.re := (Real.sqrt_nonneg _).trans_lt hx.2.2
      refine (((hpt x hx.2.1).2.2.2.2.2.2.2 hx0).2 (le_of_lt hx.2.2)).2.1 ((hmX _ ⟨?_, ?_⟩).1 h0)
      · rw [← ofReal_div, add_re, ofReal_re]
        positivity
      · rw [← ofReal_div, add_re, ofReal_re]
        linarith [show x.re < ℓ / 2 from hx.2.1.2]
    · have hUμ : MeasurableSet {z ∈ U | z.re < √(2 * μ)} :=
        (hUo.inter (isOpen_Iio.preimage continuous_re)).measurableSet
      refine (integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _) (hint.const_mul (|C| ^ 2))
        (ae_restrict_of_forall_mem hUμ fun z hz => ?_)).trans ?_
      · have k6 := ((hpt z hz.1).2.2.2.2.2.1 (planeOperator A₁ A₁' Q g₁ z)).2
        rw [← (h5 z hz.1).2] at k6
        rw [sq_abs]
        refine (pow_le_pow_left₀ (norm_nonneg _) k6 2).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg C)
      · rw [integral_const_mul]
        calc _ ≤ |C| ^ 2 * (|C| * √μ) := by
              gcongr
              exact hle.trans (by gcongr; exact le_abs_self C)
          _ = _ := by ring

/-- **Motions at an edge** of a disc are normal fields of its surface, with a small error in the
linearised equation behind the edge. -/
theorem exists_isEdgeMotion (F : PlugField o ι a b c thin T L) {ε : ℝ}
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
      ∀ {X : ℝ × ℝ → Fin g → ℂ} {θ : ℝ → ℝ}, ContDiff ℝ ∞ X → HasCompactSupport X →
      (∀ t : ℝ, X (0, t) ∈ realVectors g ∧ X (1, t) ∈ realVectors g) → ContDiff ℝ ∞ θ →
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
        ∃ η w : ℝ → M → ℍ[ℝ], N.IsEdgeMotion τ v Ω Z' σ P' B' d' foot Φ u ξ ℓ C
          (fun j z => f j (z.im, z.re)) X θ j η w := by
  have hδ : 0 < δ := hℓ.trans_le hℓδ
  obtain ⟨ℓ', hℓ', hm⟩ := exists_edgeVelocity ha hb hu h hsm hξ hℓ hP hf fun s r hr => ⟨by
    obtain rfl | h0 := hr.1.eq_or_lt
    · rwa [hf.im_eq_zero, abs_zero]
    · exact (hfK ⟨r, s⟩ ⟨h0, hr.2⟩).1.trans_lt (half_lt_self hδ), hfq s r hr⟩
  refine ⟨ℓ', hℓ', ?_, fun {X θ} hX hXc hXr hθ hθ0 => ?_⟩
  · obtain ⟨K₀, m, -, -, h1⟩ := hm (η := fun _ => 0) contDiff_const HasCompactSupport.zero fun t =>
      ⟨fun _ => rfl, fun _ => rfl⟩
    exact fun z hz => (h1 z hz).2.1
  obtain ⟨K₀, m, hm1, hm2, hm3⟩ := hm hX hXc hXr
  obtain ⟨K₁, hK₁, hK₁'⟩ := exists_norm_cutoff_le (ℓ := ℓ) (L := imCLM) hℓ'.1 hθ hθ0 hm1 hm2
  have hθm (z : ℂ) (hz : z.re ∈ Ioo 0 ℓ) (h1 : θ z.re ≠ 0) : z.re ≤ ℓ / 4 ∧ z.re ∈ Ioo 0 ℓ' := by
    have h2 : z.re < ℓ' / 4 := by
      by_contra h
      exact h1 (hθ0 _ (not_lt.1 h))
    exact ⟨by linarith [hℓ'.2], hz.1, by linarith [hℓ'.1]⟩
  have hXm (z : ℂ) (hz : z.re ∈ Ioo 0 ℓ) :
      let q : ℝ × ℝ := (1 / 2 + zeroSign j * (1 / 2 - z.re), z.im)
      (X q = 0 → θ z.re • m z = 0) ∧ ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c : ℂ) (r : ℝ),
        closedBall c r ⊆ φ.target → stripForm u q ∈ onePoint φ c r g →
        P j (f j (z.im, z.re)) = φ.symm (c + coordinate φ c r (stripForm u q)) →
        θ z.re • pointVelocity Φ φ c r (q, CR.rep ξ q) (X q) =
          fderiv ℝ (φ ∘ P j) (f j (z.im, z.re)) (θ z.re • m z) := by
    intro q
    by_cases h1 : θ z.re = 0
    · simp [h1]
    obtain ⟨h2, -, h3⟩ := hm3 z (hθm z hz h1).2
    exact ⟨fun h => by rw [h2 h, smul_zero], fun φ hφ c r hc hq hs => by
      rw [map_smul, h3 φ hφ c r hc hq hs]⟩
  exact exists_edgeMotion F hε hF hw hd hK hκ hℓ hℓ1 hℓδ H ha₀ ha₁ hab hb₁ hH hH1 (P := P) (ν := ν)
    (f := fun j z => f j (z.im, z.re)) (u := u) (ξ := ξ) (Φ := Φ) j
    (fun z hz => ⟨hP.contMDiffOn.contMDiffAt
      ((isOpen_lt (by fun_prop) continuous_const).mem_nhds hz), hP.injective_mfderiv z hz⟩) hν hPc
    (hf.contDiffOn.comp (imCLM.contDiff.prodMk reCLM.contDiff).contDiffOn
      fun z hz => ⟨mem_univ _, by linarith [hz.1], hz.2⟩)
    hfK (fun z hz => hfq z.im z.re (Ioo_subset_Ico_self hz)) (X := X)
    (θ := θ) (fun t ht => hθ0 t (by linarith [hℓ'.2])) (hXc.isCompact.image continuous_snd) hK₁
    (fun z hz => ⟨(hK₁' z hz).1, (hK₁' z hz).2.1, (hK₁' z hz).2.2, fun h1 =>
      ⟨(hθm z hz (left_ne_zero_of_smul h1)).1, (1 / 2 + zeroSign j * (1 / 2 - z.re), z.im),
        subset_tsupport _ fun h2 => h1 ((hXm z hz).1 h2), rfl⟩⟩) hXm

end SeibergWitten.HeegaardPlug
