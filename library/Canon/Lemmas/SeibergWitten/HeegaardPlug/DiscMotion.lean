/-
Motions of a holomorphic disc as normal fields of its surface.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.DenseRange
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscSetting
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeMotion
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableCover

/-!
# Motions of a holomorphic disc

A field along a holomorphic disc moves the points of its tuples. We show that this motion goes on as
a normal field of the surface of the disc. If the surface is long enough behind the edges of the
pages, the linearised equation has there nearly the same values as that of the disc.

## Main definitions

* `SeibergWitten.HeegaardPlug.DiscSetting.HasValue`: the values of the linearised equation of the
  surface.
* `SeibergWitten.HeegaardPlug.DiscSetting.IsMotionField`: normal fields that belong to a motion of
  the tuples.
* `SeibergWitten.HeegaardPlug.DiscSetting.IsValueField`: the right sides that belong to a field
  along the disc.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.exists_isMotionField`
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer
open Manifold MeasureTheory Metric FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface
open SeibergWitten.LargeField SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open HeegaardFloer.CurveFamily (IsCurveFamily)
open scoped ComplexConjugate ContDiff ENNReal Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Disc

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {u : C(closedBall (0 : ℂ) 1, X)}
  {ξ : TR.StripSections d p}

/-- The linearised equation has integrable values at fields with compact support. -/
private theorem integrableOn_linearExpr_sub
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hab : TR.IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (TR.chartLead Φ fun _ => J) (TR.chartZero Φ fun _ => J))
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) (hξ : TR.IsSectionOf Φ ρ ξ u)
    {η f : ℝ × ℝ → Fin d → ℂ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    IntegrableOn (fun q => ‖linearExpr Φ J (CR.rep ξ) η q - f q‖ ^ 2) openStrip := by
  obtain ⟨r, hrρ, hr⟩ := hξ.1
  have hb := (Transverse.exists_bounds_section h hsm hends hξ).1
  have hA : ContinuousOn (fun q => GLUB.chartA Φ J (q, CR.rep ξ q)) strip :=
    (Transverse.contDiffOn_chartPotential h hJ).1.continuousOn.comp
      (continuousOn_id.prodMk (hb.1 ()).continuousOn) fun q hq =>
        ⟨hq, mem_ball_zero_iff.2 ((hr q).trans_lt hrρ)⟩
  have hB := ((Transverse.hasUniformDerivBounds_chartPotential h hJ hab
    ((norm_nonneg _).trans (hr 0)) hrρ hb fun q _ => hr q).1 ()).continuousOn
  have h1 : ContinuousOn (fun q => ‖fderiv ℝ η q (1, 0) +
      GLUB.chartA Φ J (q, CR.rep ξ q) (fderiv ℝ η q (0, 1)) +
        Transverse.chartPotential Φ J (CR.rep ξ) q (η q) - f q‖ ^ 2) strip := by
    have h2 := hη.continuous_fderiv (by simp)
    exact ((((h2.clm_apply continuous_const).continuousOn.add
      (hA.clm_apply (h2.clm_apply continuous_const).continuousOn)).add
        (hB.clm_apply hη.continuous.continuousOn)).sub hf.continuousOn).norm.pow 2
  set K : Set (ℝ × ℝ) := tsupport η ∪ tsupport f with hK
  have hKc : IsCompact (strip ∩ K) :=
    (hηc.isCompact.union hfc.isCompact).inter_left (isClosed_Icc.prod isClosed_univ)
  have h2 : IntegrableOn (fun q => ‖linearExpr Φ J (CR.rep ξ) η q - f q‖ ^ 2)
      (openStrip ∩ K) := by
    refine (((h1.mono inter_subset_left).integrableOn_compact hKc).mono_set
      (inter_subset_inter_left _ Transverse.openStrip_subset_strip)).congr_fun (fun q hq => ?_)
        (isOpen_openStrip.measurableSet.inter
          ((isClosed_tsupport η).union (isClosed_tsupport f)).measurableSet)
    have hd : fderivWithin ℝ (CR.rep ξ) strip q = fderiv ℝ (CR.rep ξ) q :=
      fderivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_openStrip.mem_nhds hq.1)
        Transverse.openStrip_subset_strip)
    simp only [linearExpr, Transverse.chartPotential, hd, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, add_assoc]
  refine h2.of_forall_sdiff_eq_zero isOpen_openStrip.measurableSet fun q hq => ?_
  have h3 : q ∉ K := fun h => hq.2 ⟨hq.1, h⟩
  rw [hK, mem_union, not_or] at h3
  have h4 : η =ᶠ[𝓝 q] 0 := notMem_tsupport_iff_eventuallyEq.1 h3.1
  have h5 : fderiv ℝ η q = 0 := by simpa using h4.fderiv_eq
  simp [linearExpr, h5, h4.eq_of_nhds, image_eq_zero_of_notMem_tsupport h3.2]

/-- The error of the linearised equation in mean square, over the strip in the plane. -/
private theorem setIntegral_linearExpr_sub
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hab : TR.IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (TR.chartLead Φ fun _ => J) (TR.chartZero Φ fun _ => J))
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) (hξ : TR.IsSectionOf Φ ρ ξ u)
    {η f : ℝ × ℝ → Fin d → ℂ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    let D (ζ : ℂ) : ℝ :=
      ‖linearExpr Φ J (CR.rep ξ) η (ζ.re, ζ.im) - f (ζ.re, ζ.im)‖ ^ 2
    IntegrableOn D (verticalStrip 0 1) ∧ ∫ ζ in verticalStrip 0 1, D ζ =
      ∫ q in strip, ‖linearExpr Φ J (CR.rep ξ) η q - f q‖ ^ 2 := by
  have h1 := volume_preserving_equiv_real_prod
  have h2 : measurableEquivRealProd ⁻¹' openStrip = verticalStrip 0 1 := by
    ext z
    simp [openStrip, Complex.HadamardThreeLines.verticalStrip]
  rw [← h2, ← restrict_openStrip]
  exact ⟨(h1.integrableOn_comp_preimage measurableEquivRealProd.measurableEmbedding).2
    (integrableOn_linearExpr_sub hJ h hab hsm hends hξ hη hηc hf hfc),
    h1.setIntegral_preimage_emb measurableEquivRealProd.measurableEmbedding
      (fun q => ‖linearExpr Φ J (CR.rep ξ) η q - f q‖ ^ 2) openStrip⟩

end Disc

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {x y : SymmetricProductSpace S g} {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {ξ : StripSections g p}

/-- **Sums of normal fields.** -/
private theorem sum_normalFields {J : Type*} [Fintype J]
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → M → Fin 3 → ℝ}
    {τ : (y : M) → TangentSpace (𝓡 3) y} {Ω : Set (ℝ × M)} {σ P B : ℝ → M → ℍ[ℝ]} {d : ℝ}
    {foot : ℝ × M → ℝ × M} {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hS : IsCurveSetting he τ v Ω σ P B d foot R') {Z' : Set (ℝ × M)} (hZ' : IsClosed Z')
    (hZ'Ω : Z' ⊆ Ω) {η w : J → ℝ → M → ℍ[ℝ]} {C : J → ℝ} (h1 : ∀ j, IsTestField univ (η j))
    (h2 : ∀ j, IsTestField univ (w j))
    (h3 : ∀ j t y, imQ (v t y) * η j t y = η j t y * imQ (direction he τ y))
    (h4 : ∀ j t y, σ t y = 0 →
      w j t y = curveOperator he τ P B σ (normalField he τ v σ d foot (η j)) t y)
    (h5 : ∀ j, IsTestField (curveRegion σ d foot Z') (spread σ d foot (η j)))
    (h6 : ∀ j, curveIntegral e σ foot (fun t y => ‖η j t y‖ ^ 2) ≤ C j ^ 2) :
    let η₀ (t : ℝ) (y : M) : ℍ[ℝ] := ∑ j, η j t y
    let w₀ (t : ℝ) (y : M) : ℍ[ℝ] := ∑ j, w j t y
    IsTestField univ η₀ ∧ IsTestField univ w₀ ∧
      (∀ t y, imQ (v t y) * η₀ t y = η₀ t y * imQ (direction he τ y)) ∧
      (∀ t y, σ t y = 0 →
        w₀ t y = curveOperator he τ P B σ (normalField he τ v σ d foot η₀) t y) ∧
      IsTestField (curveRegion σ d foot Z') (spread σ d foot η₀) ∧
      curveIntegral e σ foot (fun t y => ‖η₀ t y‖ ^ 2) ≤ (∑ j, |C j|) ^ 2 := by
  intro η₀ w₀
  have hn := contMDiff_direction he τ hS.contMDiff_field hS.field_ne_zero
  refine ⟨.sum h1, .sum h2, fun t y => ?_, fun t y h0 => ?_, ?_, ?_⟩
  · simp only [η₀, Finset.mul_sum, Finset.sum_mul, h3]
  · refine (Finset.sum_congr rfl fun j _ => h4 j t y h0).trans ?_
    rw [← curveOperator_sum fun j => (isTestField_normalField hn hS.contMDiff (h5 j)).1]
    exact congrArg (fun N => curveOperator he τ P B σ N t y)
      (funext₂ fun _ _ => normalField_sum.symm)
  · rw [show spread σ d foot η₀ = fun t y => ∑ j, spread σ d foot (η j) t y from
      funext₂ fun t y => by simp only [spread, η₀, Finset.smul_sum]]
    exact .sum h5
  · refine (Real.sqrt_le_left (Finset.sum_nonneg fun j _ => abs_nonneg _)).1 ?_
    exact (sqrt_curveIntegral_le_sum hn (fun y => dotProduct_direction_self he τ
      (hS.field_ne_zero y)) hS.contMDiff hS.exists_norm_pathDerivs_le hS.dotProduct_self
      hS.isNormalSection hS.isRetraction hS.exists_norm_le hZ' hZ'Ω (fun j => (h1 j).isCompactPath)
      (IsTestField.sum h1).isCompactPath
      (fun j t y h0 hy => mem_of_isTestField_spread hS.isRetraction (h5 j) h0 hy)
      fun t y _ => norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
        (Real.sqrt_le_left (abs_nonneg _)).2 ((h6 j).trans_eq (sq_abs _).symm))

omit [T2Space M] [CompactSpace M] [RiemannSurface S] [CompactSpace S] [Nonempty S] in
/-- The motions at the edges and in the pages add up. -/
private theorem sum_value {F : PlugField o ι a b c thin T L} {A : Set M} {w₀ d₀ : ℝ}
    {H : Handle w₀ d₀} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
    {N : AlignedField F A H P ν ε δ μ B} {τ : (y : M) → TangentSpace (𝓡 3) y}
    {v : ℝ → M → Fin 3 → ℝ} {Ω Z : Set (ℝ × M)} {σ P' B' : ℝ → M → ℍ[ℝ]} {d : ℝ}
    {foot : ℝ × M → ℝ × M} {ℓ : ℝ} {C : Fin g ⊕ Fin g → ℝ} {f : Fin g ⊕ Fin g → ℂ → ℂ}
    {X : ℝ × ℝ → Fin g → ℂ} {θ : ℝ → ℝ} {η w : Fin g ⊕ Fin g → ℝ → M → ℍ[ℝ]}
    (hη : ∀ j, N.IsEdgeMotion τ v Ω Z σ P' B' d foot Φ u ξ ℓ (C j) f X θ j (η j) (w j))
    (hθ : ∀ t ≥ ℓ, θ t = 0) (hfq : ∀ (j : Fin g ⊕ Fin g) (z : ℂ), z.re ∈ Ioo 0 ℓ → ∀ p,
      p ∈ points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - z.re), z.im)) ↔
        ∃ i, zeroSign i = zeroSign j ∧ p = P i (f i z)) {ζ : ℂ} (hμ : 0 < μ) (hε : ε ≤ 1 / 4)
    (h1 : μ / (1 - 2 * ε + 2 * μ) + √(2 * μ) ≤ ζ.re)
    (h2 : μ / (1 - 2 * ε + 2 * μ) + √(2 * μ) ≤ 1 - ζ.re)
    (hζ : ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε))
    (hn : (points (stripForm u (ζ.re, ζ.im))).Nodup) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {c' : ℂ} {r : ℝ} (hc : closedBall c' r ⊆ φ.target)
    (hq : stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g) {η₀ : ℝ → M → ℍ[ℝ]} :
    let s := φ.symm (c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im)))
    let p := F.pageMap (narrowPoint ε μ (ζ, s))
    s ≠ c.symm 0 → p ∈ interior Ω → η₀ p.1 p.2 = pageMotion F ε μ σ Φ u ξ φ c' r ζ
      ((1 - θ ζ.re - θ (1 - ζ.re)) • X (ζ.re, ζ.im)) →
      η₀ p.1 p.2 + ∑ j, η j p.1 p.2 = pageMotion F ε μ σ Φ u ξ φ c' r ζ (X (ζ.re, ζ.im)) := by
  classical
  intro s p h0 hp hη₀
  have hc₁ : 0 < 1 - 2 * ε + 2 * μ := by linarith
  have hx : 0 < μ / (1 - 2 * ε + 2 * μ) + √(2 * μ) := by positivity
  have hsign (j : Fin g ⊕ Fin g) : zeroSign j * zeroSign j = 1 := by
    cases j <;> norm_num [zeroSign]
  have h3 (j : Fin g ⊕ Fin g) : μ / (1 - 2 * ε + 2 * μ) + √(2 * μ) ≤
      1 / 2 - zeroSign j * (ζ.re - 1 / 2) := by
    cases j <;> simp only [zeroSign, Sum.elim_inl, Sum.elim_inr] <;> linarith
  obtain ⟨t, k1, -⟩ := exists_points_eq_cons_coordinate hq rfl
  have h4 := sum_edges hn (k1 ▸ Multiset.mem_cons_self _ t)
    (e := fun j => P j (f j ⟨1 / 2 - zeroSign j * (ζ.re - 1 / 2), ζ.im⟩)) (t := ζ.re) hθ
    fun j hj p => by
      have h5 := hfq j ⟨1 / 2 - zeroSign j * (ζ.re - 1 / 2), ζ.im⟩ ⟨hx.trans_le (h3 j), hj⟩ p
      rw [show 1 / 2 + zeroSign j * (1 / 2 - (1 / 2 - zeroSign j * (ζ.re - 1 / 2))) = ζ.re by
        linear_combination (ζ.re - 1 / 2) * hsign j] at h5
      refine h5.trans (exists_congr fun i => and_congr_right fun hi => ?_)
      rw [hi]
  have h5 (j : Fin g ⊕ Fin g) : η j p.1 p.2 =
      (if s = P j (f j ⟨1 / 2 - zeroSign j * (ζ.re - 1 / 2), ζ.im⟩) then
        θ (1 / 2 - zeroSign j * (ζ.re - 1 / 2)) else 0) •
          pageMotion F ε μ σ Φ u ξ φ c' r ζ (X (ζ.re, ζ.im)) := by
    obtain ⟨h6, h7⟩ := (hη j).value ζ (h3 j) hζ φ hφ c' r hc hq h0 hp
    split_ifs with h
    · exact h7 h
    · rw [zero_smul]
      exact h6 h
  rw [Finset.sum_congr rfl fun j _ => h5 j, ← Finset.sum_smul, h4, hη₀, map_smul, ← add_smul]
  convert one_smul ℝ _
  ring

section Fields

variable {F : PlugField o ι a b c thin T L} {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ a₀ a₁ b₁ t : ℝ} {f : Fin g ⊕ Fin g → ℂ → ℂ}

/-- The normal field `η` along the surface has at most the norm `K'`, and the linearised equation
has the value `w` at this field. -/
structure DiscSetting.HasValue {q : ℂ → SymmetricProductSpace S g}
    (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q f t) (K' : ℝ) (η w : ℝ → M → ℍ[ℝ]) : Prop where
  isTestField : IsTestField univ η
  isTestField_spread :
    IsTestField (curveRegion D.σ D.radius D.foot D.region) (spread D.σ D.radius D.foot η)
  imQ_mul (t : ℝ) (y : M) :
    imQ (D.v t y) * η t y = η t y * imQ (direction D.field.isFrame D.u y)
  isTestField_equation : IsTestField univ w
  eq_curveOperator (t : ℝ) (y : M) (h0 : D.σ t y = 0) :
    w t y = curveOperator D.field.isFrame D.u D.form D.spinor D.σ
      (normalField D.field.isFrame D.u D.v D.σ D.radius D.foot η) t y
  curveIntegral_le : curveIntegral D.field.frame D.σ D.foot (fun t y => ‖η t y‖ ^ 2) ≤ K' ^ 2

variable (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t)
  (Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g) (ξ : StripSections g p) (S₀ : Set ℂ)

/-- Over the part `S₀` of the strip the normal field `η` of the surface moves the points of the disc
as the field `X` moves its tuples. The linearised equation has the value `w` at this field. -/
structure DiscSetting.IsMotionField (X : ℝ × ℝ → Fin g → ℂ) (K' : ℝ) (η w : ℝ → M → ℍ[ℝ]) :
    Prop extends D.HasValue K' η w where
  eq_pageMotion (ζ : ℂ) (hζ : ζ ∈ S₀) (φ : OpenPartialHomeomorph S ℂ)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (c' : ℂ) (r : ℝ) (hc : closedBall c' r ⊆ φ.target)
    (hq : stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g) :
    let p := F.pageMap (narrowPoint ε D.μ
      (ζ, φ.symm (c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im)))))
    η p.1 p.2 = pageMotion F ε D.μ D.σ Φ u ξ φ c' r ζ (X (ζ.re, ζ.im))

/-- The right side `s` for the linearised equation of the surface belongs to the field `Y` along the
disc. It is zero except over the part `S₀` of the strip. -/
structure DiscSetting.IsValueField (Y : ℝ × ℝ → Fin g → ℂ) (s : ℝ → M → ℍ[ℝ]) : Prop where
  isTestField : IsTestField univ s
  exists_eq (t : ℝ) (y : M) (h0 : D.σ t y = 0) (hs : s t y ≠ 0) : ∃ ζ ∈ S₀,
    ∃ x ∈ points (stripForm u (ζ.re, ζ.im)), F.pageMap (narrowPoint ε D.μ (ζ, x)) = (t, y)
  mul_eq (ζ : ℂ) (hζ : ε - D.μ + (1 - 2 * ε + 2 * D.μ) * ζ.re ∈ Ioo ε (1 - ε))
    (φ : OpenPartialHomeomorph S ℂ) (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (c' : ℂ) (r : ℝ)
    (hc : closedBall c' r ⊆ φ.target) (hq : stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g) :
    let x (ζ : ℂ) : S := φ.symm (c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im)))
    let p (ζ : ℂ) : ℝ × M := F.pageMap (narrowPoint ε D.μ (ζ, x ζ))
    x ζ ≠ c.symm 0 → p ζ ∈ interior D.domain → ∀ h : ℍ[ℝ],
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) p ζ (1 : ℂ) = tangentVector D.field.frame (p ζ) h →
        h * s (p ζ).1 (p ζ).2 = pageMotion F ε D.μ D.σ Φ u ξ φ c' r ζ (Y (ζ.re, ζ.im))

variable {D Φ ξ S₀}

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannSurface S]
  [CompactSpace S] [Nonempty S] in
/-- The surface of the disc in the pages. -/
theorem DiscSetting.isPageSection (hd : 0 < d) (hε : ε ∈ Ioc 0 (1 / 4))
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1) (haB : a₀ < D.size) :
    IsPageSection F ε D.μ u D.field.frame D.v D.domain D.σ ∧
      ∀ ζ : ℂ, ε - D.μ + (1 - 2 * ε + 2 * D.μ) * ζ.re ∈ Ioo ε (1 - ε) →
        ∀ s ∈ points (stripForm u (ζ.re, ζ.im)), s ≠ c.symm 0 →
          let p := F.pageMap (narrowPoint ε D.μ (ζ, s))
          t ≤ ‖F.winding p.2‖ → p ∈ D.region := by
  have h1 {ζ : ℂ} (hζ : ε - D.μ + (1 - 2 * ε + 2 * D.μ) * ζ.re ∈ Ioo ε (1 - ε)) {s : S}
      (hs : s ∈ points (stripForm u (ζ.re, ζ.im))) (h0 : s ≠ c.symm 0) :=
    D.isDiscSection.page_props haB (D.isRaised.radius_eq ▸ D.radius_le) hd hε D.pos
      (fun x hx hx' => ⟨D.page_notMem x hx hx', (hF x hx hx').2⟩) hζ hs h0
  exact ⟨fun ζ hζ s hs h0 hp => ⟨(h1 hζ hs h0).2.2.2.1 hp, (h1 hζ hs h0).2.2.2.2⟩,
    fun ζ hζ s hs h0 => D.mem_region _ (h1 hζ hs h0).1 (h1 hζ hs h0).2.1⟩

/-- **The error** in the linearised equation of the surface of a disc, for a motion of the tuples in
the pages and at the edges. -/
private theorem DiscSetting.curveIntegral_sub_le (hε : ε ∈ Ioc 0 (1 / 4))
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hξ : IsSectionOf Φ ρ ξ u) (hca : ∀ i, c.symm 0 ∉ range (a i) ∪ range (b i))
    (hz : ∀ ζ ∈ verticalStrip 0 1, IsCleanAt (c.symm 0) (fun ζ => stripForm u (ζ.re, ζ.im)) ζ)
    (hμ : D.μ ≤ ε / 2) (hσ : IsPageSection F ε D.μ u D.field.frame D.v D.domain D.σ)
    -- the edges
    (hPc : ∀ (j : Fin g ⊕ Fin g) (z : ℂ), |z.im| < δ → P j z ≠ c.symm 0)
    (hf : ∀ (j : Fin g ⊕ Fin g) (z : ℂ), z.re ∈ Ioo 0 ℓ → |(f j z).im| < δ) (hℓ1 : ℓ ≤ 1) {ℓ₀ : ℝ}
    (hℓ₀ : ℓ₀ ∈ Ioc 0 ℓ) (hμℓ : √(2 * D.μ) + 2 * (D.μ / (1 - 2 * ε + 2 * D.μ)) < ℓ₀ / 8)
    (hfq : ∀ (j : Fin g ⊕ Fin g) (z : ℂ), z.re ∈ Ioo 0 ℓ → ∀ p,
      p ∈ points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - z.re), z.im)) ↔
        ∃ i, zeroSign i = zeroSign j ∧ p = P i (f i z))
    (hn : ∀ (j : Fin g ⊕ Fin g) (z : ℂ), z.re ∈ Ioo 0 ℓ₀ →
      (points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - z.re), z.im))).Nodup)
    -- the pages
    {E S₁ : Set ℂ} (hS₁ : IsCompact S₁) (hSE : S₁ ⊆ interior E)
    (hE : ∀ ζ ∈ E, ε - D.μ + (1 - 2 * ε + 2 * D.μ) * ζ.re ∈ Ioo ε (1 - ε) →
      (points (stripForm u (ζ.re, ζ.im))).Nodup ∧ ∀ s ∈ points (stripForm u (ζ.re, ζ.im)),
        s ≠ c.symm 0 ∧ F.pageMap (narrowPoint ε D.μ (ζ, s)) ∈ interior D.domain)
    -- the motion
    {X Y : ℝ × ℝ → Fin g → ℂ} (hX : ContDiff ℝ ∞ X)
    (hXS : ∀ ζ : ℂ, (ζ.re, ζ.im) ∈ tsupport X → ζ ∈ S₁) {K₀ : ℝ} (hK₀ : ∀ {ζ : ℂ},
      ε - D.μ + (1 - 2 * ε + 2 * D.μ) * ζ.re ∈ Ioo ε (1 - ε) →
      ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c' : ℂ) (r : ℝ), closedBall c' r ⊆ φ.target →
      stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g →
      let s : S := φ.symm (c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im)))
      s ≠ c.symm 0 → F.pageMap (narrowPoint ε D.μ (ζ, s)) ∈ interior D.domain →
      ∀ X : Fin g → ℂ, ‖pageMotion F ε D.μ D.σ Φ u ξ φ c' r ζ X‖ ≤ K₀ * ‖X‖)
    (hint : IntegrableOn (fun ζ : ℂ => ‖linearExpr Φ (complexStructurePath _) (CR.rep ξ) X
      (ζ.re, ζ.im) - Y (ζ.re, ζ.im)‖ ^ 2) (verticalStrip 0 1))
    {θ : ℝ → ℝ} (hθ : ∀ t ≥ ℓ, θ t = 0) {C : Fin g ⊕ Fin g → ℝ}
    {η w : Fin g ⊕ Fin g → ℝ → M → ℍ[ℝ]}
    (hη : ∀ j, D.field.IsEdgeMotion D.u D.v D.domain D.region D.σ D.form D.spinor D.radius D.foot Φ
      u ξ ℓ (C j) f X θ j (η j) (w j))
    -- the fields in the pages, and the right side
    {η₁ w₁ s : ℝ → M → ℍ[ℝ]} (hs : D.IsValueField Φ ξ S₀ Y s)
    (hv : ∀ ζ : ℂ, ε - D.μ + (1 - 2 * ε + 2 * D.μ) * ζ.re ∈ Ioo ε (1 - ε) →
      ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c' : ℂ) (r : ℝ), closedBall c' r ⊆ φ.target →
      stripForm u (ζ.re, ζ.im) ∈ onePoint φ c' r g →
      let s : S := φ.symm (c' + coordinate φ c' r (stripForm u (ζ.re, ζ.im)))
      let p := F.pageMap (narrowPoint ε D.μ (ζ, s))
      s ≠ c.symm 0 → p ∈ interior D.domain → η₁ p.1 p.2 =
        pageMotion F ε D.μ D.σ Φ u ξ φ c' r ζ ((1 - θ ζ.re - θ (1 - ζ.re)) • X (ζ.re, ζ.im)))
    (hsupp : ∀ t y, D.σ t y = 0 → w₁ t y ≠ s t y → ∃ ζ ∈ S₁, ζ.re ∈ Icc (ℓ₀ / 8) (1 - ℓ₀ / 8) ∧
      ∃ s ∈ points (stripForm u (ζ.re, ζ.im)), F.pageMap (narrowPoint ε D.μ (ζ, s)) = (t, y))
    -- their sum
    {η₀ w₂ : ℝ → M → ℍ[ℝ]} (h1 : IsTestField univ η₀) (h2 : IsTestField univ w₂)
    (h3 : ∀ t y, imQ (D.v t y) * η₀ t y = η₀ t y * imQ (direction D.field.isFrame D.u y))
    (h4 : ∀ t y, D.σ t y = 0 → w₂ t y = curveOperator D.field.isFrame D.u D.form D.spinor D.σ
      (normalField D.field.isFrame D.u D.v D.σ D.radius D.foot η₀) t y)
    (h5 : IsTestField univ (spread D.σ D.radius D.foot η₀))
    (h6 : ∀ t y, η₀ t y = η₁ t y + ∑ j, η j t y) (h7 : ∀ t y, w₂ t y = w₁ t y + ∑ j, w j t y) :
    curveIntegral D.field.frame D.σ D.foot (fun t y => ‖w₂ t y - s t y‖ ^ 2) ≤
      g * (K₀ ^ 2 * ∫ ζ in verticalStrip 0 1, ‖linearExpr Φ (complexStructurePath _) (CR.rep ξ) X
        (ζ.re, ζ.im) - Y (ζ.re, ζ.im)‖ ^ 2) + ∑ j, C j * √D.μ := by
  have hS := D.isDiscSection.isCurveSetting
  have hμ' : D.μ ∈ Ioc 0 (ε / 2) := ⟨D.pos, hμ⟩
  have hc₁ : 0 < 1 - 2 * ε + 2 * D.μ := by linarith [hε.2, D.pos]
  have hμ₂ : 0 < √(2 * D.μ) := Real.sqrt_pos.2 (by linarith [D.pos])
  have hμc : (1 - 2 * ε + 2 * D.μ) * (D.μ / (1 - 2 * ε + 2 * D.μ)) = D.μ :=
    mul_div_cancel₀ _ hc₁.ne'
  refine (curveIntegral_edges_le F hε hF ha hb hu h hhol hξ hca hz hμ' hS hσ D.page_notMem hPc hf
    hℓ1 hℓ₀ hμℓ hfq hn hS₁ hSE hE hXS (fun j => (hη j).isEdgePart) (w₁ := fun t y => w₁ t y - s t y)
    (fun t y h0 hy => hsupp t y h0 (sub_ne_zero.1 hy)) (h2.sub hs.isTestField)
    (fun t y => by rw [h7, add_sub_right_comm])
    (f₀ := fun ζ => K₀ * ‖linearExpr Φ (complexStructurePath _) (CR.rep ξ) X (ζ.re, ζ.im) -
      Y (ζ.re, ζ.im)‖) (by
        simp only [mul_pow]
        exact hint.const_mul _)
    fun ζ hζE hζ φ hφ c' r hc hq h' hh' => ?_).trans_eq (by simp only [mul_pow, integral_const_mul])
  have hnarrow {ζ : ℂ} (hζ : ζ.re ∈ Ioo (D.μ / (1 - 2 * ε + 2 * D.μ) + √(2 * D.μ))
      (1 - (D.μ / (1 - 2 * ε + 2 * D.μ) + √(2 * D.μ)))) :
      ε - D.μ + (1 - 2 * ε + 2 * D.μ) * ζ.re ∈ Ioo ε (1 - ε) := by
    constructor <;> nlinarith [hζ.1, hζ.2]
  obtain ⟨t, k1, -⟩ := exists_points_eq_cons_coordinate hq rfl
  obtain ⟨k2, k3⟩ := (hE ζ (interior_subset hζE) (hnarrow hζ)).2 _ (k1 ▸ Multiset.mem_cons_self _ _)
  refine norm_mul_norm_sub_le F hε hF ha hb hu h hhol hξ hca hz hμ' hS hσ (hnarrow hζ) hφ hc hq hX
    (Y := Y) (w' := s) h1 h5 h3 h4 (hK₀ (hnarrow hζ) φ hφ c' r hc hq k2 k3) k2 k3 ?_ h' hh'
      (hs.mul_eq ζ (hnarrow hζ) φ hφ c' r hc hq k2 k3 h' hh')
  filter_upwards [(eventually_page F hε (fun x hx hx' => (hF x hx hx').1) D.pos (hnarrow hζ) hφ hc
    hq isOpen_interior k2 k3).2, isOpen_interior.mem_nhds hζE,
    (isOpen_Ioo.preimage continuous_re).mem_nhds hζ] with ζ' k6 k7 k8
  obtain ⟨k9, k10⟩ := hE ζ' (interior_subset k7) k6.1
  exact (h6 _ _).trans (sum_value hη hθ hfq D.pos hε.2 (le_of_lt k8.1) (by linarith [k8.2]) k6.1 k9
    hφ hc k6.2.1 k6.2.2.2.1 k6.2.2.2.2 (hv ζ' k6.1 φ hφ c' r hc k6.2.1 k6.2.2.2.1 k6.2.2.2.2))

end Fields

/-- **Motions of a disc are normal fields** of its surface, if the handles are small and the
barriers are high. Up to the factor `K₀` and a small number, the error of the linearised equation in
mean square is that of the linearised equation of the disc. -/
theorem PlugField.exists_isMotionField (F : PlugField o ι a b c thin T L)
    (hD : IsPlugDiagram a b c T) {ε : ℝ} (hε : ε ∈ Ioc 0 (1 / 4))
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    -- the disc
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (h : IsDiscChart (torus (range ∘ a)) (torus (range ∘ b)) x y Φ Ψ V W ρ R)
    (hΦ : IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (chartLead Φ fun _ => complexStructurePath _) (chartZero Φ fun _ => complexStructurePath _))
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin g → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin g → ℂ) u x y) (hξ : IsSectionOf Φ ρ ξ u)
    (hz : ∀ ζ ∈ verticalStrip 0 1, IsCleanAt (c.symm 0) (fun ζ => stripForm u (ζ.re, ζ.im)) ζ)
    -- its edges
    {w d K κ ℓ δ a₀ a₁ b₁ : ℝ} (hw : 0 < w) (hd : 2 < d) (hK : 1 ≤ K) (hκ : 0 < κ) (hℓ : 0 < ℓ)
    (hℓ1 : ℓ ≤ 1) (hℓδ : ℓ ≤ δ) (H : Handle w d) (ha₀ : 1 ≤ a₀) (ha₁ : a₀ + 9 ≤ a₁) (hab : a₁ < b₁)
    (hb₁ : b₁ + 1 ≤ H.tubeLength) (hH : ∀ t ≥ a₀, H.speed t = 1)
    (hH1 : ∀ t ∈ Icc a₀ b₁, H.rate t = 1) {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {C : ℕ → ℝ} {f : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ (P j) ∧ IsSqueeze w δ (P j) (ν j) ∧
      ∀ z : ℂ, |z.im| < δ → P j z ∉ c.symm '' closedBall 0 1)
    (hf : ∀ j, IsEdge (zeroSign j) κ ℓ C (ν j) (f j) ∧ ∀ z : ℂ, z.re ∈ Ioo 0 ℓ →
      |(f j (z.im, z.re)).im| ≤ δ / 2 ∧
        ‖fderiv ℝ (fun z : ℂ => f j (z.im, z.re)) z‖ ≤ K * Real.exp (-κ * |z.im|))
    (hfq : ∀ (j : Fin g ⊕ Fin g) (s : ℝ), ∀ r ∈ Ico 0 ℓ, ∀ p,
      p ∈ points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - r), s)) ↔
        ∃ i, zeroSign i = zeroSign j ∧ p = P i (f i (s, r))) :
    ∃ (Z : Set (ℝ × ℝ)) (K₀ : ℝ), Z.Finite ∧ ∀ (X Y : ℝ × ℝ → Fin g → ℂ) (S₀ : Set ℂ),
      ContDiff ℝ ∞ X → HasCompactSupport X →
      (∀ t : ℝ, X (0, t) ∈ realVectors g ∧ X (1, t) ∈ realVectors g) →
      (∀ q ∈ Z, ∀ᶠ q' in 𝓝 q, X q' = 0) → Continuous Y → HasCompactSupport Y → IsCompact S₀ →
      (∀ ζ ∈ S₀, ζ ∈ verticalStrip 0 1 ∧ (points (stripForm u (ζ.re, ζ.im))).Nodup ∧
        c.symm 0 ∉ points (stripForm u (ζ.re, ζ.im))) →
      ∀ δ' > 0, ∃ K' : ℝ, ∃ t > 0, ∀ (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁
          (fun ζ => stripForm u (ζ.re, ζ.im)) (fun j z => f j (z.im, z.re)) t) (s : ℝ → M → ℍ[ℝ]),
        D.IsValueField Φ ξ S₀ Y s → ∃ η w : ℝ → M → ℍ[ℝ], D.IsMotionField Φ ξ S₀ X K' η w ∧
          curveIntegral D.field.frame D.σ D.foot (fun t y => ‖w t y - s t y‖ ^ 2) ≤
            g * (K₀ ^ 2 * ∫ q in strip,
              ‖linearExpr Φ (complexStructurePath _) (CR.rep ξ) X q - Y q‖ ^ 2) + δ' := by
  classical
  have ha := hD.isCurveFamily_lower
  have hb := hD.isCurveFamily_upper
  have hca (i : Fin g) : c.symm 0 ∉ range (a i) ∪ range (b i) := by
    have h1 : c.symm 0 ∈ c.symm '' closedBall 0 2 := ⟨0, by simp, rfl⟩
    rintro (h2 | h2)
    · exact disjoint_left.1 (hD.disjoint_lower i) h2 h1
    · exact disjoint_left.1 (hD.disjoint_upper i) h2 h1
  have hδ : 0 < δ := hℓ.trans_le hℓδ
  have hfδ (j : Fin g ⊕ Fin g) (s r : ℝ) (hr : r ∈ Ico 0 ℓ) : |(f j (s, r)).im| < δ := by
    obtain rfl | h0 := hr.1.eq_or_lt
    · rwa [(hf j).1.im_eq_zero, abs_zero]
    · exact ((hf j).2 ⟨r, s⟩ ⟨h0, hr.2⟩).1.trans_lt (half_lt_self hδ)
  have hPc (j : Fin g ⊕ Fin g) (z : ℂ) (hz : |z.im| < δ) : P j z ≠ c.symm 0 :=
    fun h => (hP j).2.2 z hz ⟨0, by simp, h.symm⟩
  obtain ⟨Z, hZ, hZq, hpages⟩ := exists_pages F ha hb hu hhol hca
  obtain ⟨K₀, hK₀⟩ := exists_norm_pageMotion_le F hε hF ha hb hu h hhol hξ hca hz
  choose ℓ' hℓ' hn hedge using fun j => exists_isEdgeMotion F hε hF ha hb hu h hsm hξ hw hd hK hκ hℓ
    hℓ1 hℓδ H ha₀ ha₁ hab hb₁ hH hH1 j (hP j).1 (hP j).2.1 (hP j).2.2 (hf j).1 (hf j).2
    fun s r hr => (hfq j s r hr _).2 ⟨j, rfl, rfl⟩
  refine ⟨Z, K₀, hZ, fun X Y S₀ hX hXc hXr hXZ hY hYc hS₀ hS₀q δ' hδ' => ?_⟩
  obtain ⟨hXi, hXe⟩ := setIntegral_linearExpr_sub isAlmostComplexPath_complexStructurePath h hΦ hsm
    hends hξ hX hXc hY hYc
  -- the distance from the edges
  set S₁ : Set ℂ := {ζ | (ζ.re, ζ.im) ∈ tsupport X} with hS₁
  have hS₁c : IsCompact S₁ :=
    equivRealProdCLM.toHomeomorph.isClosedEmbedding.isCompact_preimage hXc.isCompact
  obtain ⟨ρ₀, hρ₀, hS₀ρ⟩ := hS₀.exists_forall_le' (f := fun ζ => min ζ.re (1 - ζ.re)) (a := 0)
    (by fun_prop) fun ζ hζ => lt_min (hS₀q ζ hζ).1.1 (sub_pos.2 (hS₀q ζ hζ).1.2)
  obtain ⟨ℓ₀, ⟨hℓ₀, hℓ₀ρ⟩, hℓ₀'⟩ := ((eventually_mem_set.2 (Ioc_mem_nhdsGT (lt_min hℓ hρ₀))).and
    (eventually_all.2 fun j => Ioc_mem_nhdsGT (hℓ' j).1)).exists
  obtain ⟨hℓ₀ℓ, hℓ₀ρ⟩ := le_min_iff.1 hℓ₀ρ
  have hρ (ζ : ℂ) (hζ : ζ ∈ S₀) : ζ.re ∈ Icc ℓ₀ (1 - ℓ₀) := by
    obtain ⟨h1, h2⟩ := le_min_iff.1 (hS₀ρ ζ hζ)
    exact ⟨hℓ₀ρ.trans h1, by linarith⟩
  have hℓ₀1 : ℓ₀ ≤ 1 := hℓ₀ℓ.trans hℓ1
  obtain ⟨θ, hθ, hθ1, hθ0⟩ := exists_edgeCutoff hℓ₀
  choose C₁ α₁ μ₁ hμ₁ hedge' using fun j => hedge j hX hXc hXr hθ
    fun t ht => hθ0 t (by linarith [(hℓ₀' j).2])
  -- the pages
  obtain ⟨E, hSE, hEq, r₁, hr₁, hEw⟩ := hpages _ (hS₁c.union hS₀) (by
    rintro ζ (hζ | hζ) h1
    · exact notMem_tsupport_iff_eventuallyEq.2 (hXZ _ h1) hζ
    · exact hZq _ h1 (hS₀q ζ hζ).2)
  obtain ⟨hX₁, hX₁c, hX₁s⟩ := cutoff_smul hℓ₀1 hθ hθ1 hθ0 hX hXc
  have hg (ζ : ℂ) (hζ : ζ ∈ E ∩ {ζ | ζ.re ∈ Ioo (ℓ₀ / 16) (1 - ℓ₀ / 16)}) : ζ ∈ verticalStrip 0 1 :=
    ⟨by linarith [hζ.2.1], by linarith [hζ.2.2]⟩
  have hnarrow {μ : ℝ} (hμ : 0 ≤ μ) (h1 : μ ≤ ℓ₀ / 64) {t : ℝ}
      (ht : t ∈ Ioo (ℓ₀ / 16) (1 - ℓ₀ / 16)) : ε - μ + (1 - 2 * ε + 2 * μ) * t ∈ Ioo ε (1 - ε) := by
    have := hε.2
    constructor <;> nlinarith [ht.1, ht.2]
  obtain ⟨C₂, hpage⟩ := exists_pageField_le F hε hF ha hb hu h hhol hξ hca hz hX₁ hX₁c
    (A' := E ∩ {ζ | ζ.re ∈ Ioo (ℓ₀ / 16) (1 - ℓ₀ / 16)}) (μ₂ := min (ε / 2) (ℓ₀ / 64))
    (fun μ hμ => by
      obtain ⟨h1, h2⟩ := le_min_iff.1 hμ.2
      exact ⟨⟨hμ.1, h1⟩, fun ζ hζ => hnarrow hμ.1 h2 hζ.2⟩)
    (fun ζ hζ => ⟨hg ζ hζ, hEq ζ hζ.1 (hg ζ hζ)⟩) (fun ζ hζ => by
      obtain ⟨h1, h2⟩ := hX₁s _ hζ
      exact mem_interior_iff_mem_nhds.2 (inter_mem (mem_interior_iff_mem_nhds.1 (hSE (.inl h1)))
        ((isOpen_Ioo.preimage continuous_re).mem_nhds ⟨by linarith [h2.1], by linarith [h2.2]⟩)))
  -- the numbers
  obtain ⟨μ₀, ⟨hμ₀, hμ₀2⟩, hμ₀1, hμ₀3, hμ₀4⟩ : ∃ μ₀ : ℝ, μ₀ ∈ Ioc 0 (min (ε / 2) (ℓ₀ / 64)) ∧
      (∀ j, μ₀ ∈ Ioc 0 (μ₁ j)) ∧ √(2 * μ₀) + 4 * μ₀ < ℓ₀ / 8 ∧ (∑ j, |C₁ j|) * √μ₀ < δ' := by
    have h1 : ContinuousWithinAt (fun μ : ℝ => √(2 * μ) + 4 * μ) (Ioi 0) 0 :=
      Continuous.continuousWithinAt (by fun_prop)
    have h2 : ContinuousWithinAt (fun μ : ℝ => (∑ j, |C₁ j|) * √μ) (Ioi 0) 0 :=
      Continuous.continuousWithinAt (by fun_prop)
    exact ((eventually_mem_set.2 (Ioc_mem_nhdsGT (lt_min (half_pos hε.1) (by positivity)))).and
      ((eventually_all.2 fun j => Ioc_mem_nhdsGT (hμ₁ j)).and
        ((h1.eventually_lt_const (by simpa using by positivity)).and
          (h2.eventually_lt_const (by simpa using hδ'))))).exists
  have hα : 0 < ∑ j, |α₁ j| + 1 := by positivity
  obtain ⟨t, ht, htμ, htr, ht1, htα⟩ : ∃ t > 0, t ≤ μ₀ ∧ t ≤ r₁ ∧ t ≤ 1 ∧
      t ≤ (∑ j, |α₁ j| + 1)⁻¹ :=
    ⟨min (min μ₀ r₁) (min 1 (∑ j, |α₁ j| + 1)⁻¹), by positivity, by simp, by simp, by simp, by simp⟩
  refine ⟨∑ j : Option (Fin g ⊕ Fin g), |j.elim C₂ C₁|, t, ht, fun D s hs => ?_⟩
  obtain ⟨hμε, hμℓ⟩ := le_min_iff.1 ((D.le.trans htμ).trans hμ₀2)
  have hc₁ : 1 / 2 ≤ 1 - 2 * ε + 2 * D.μ := by linarith [hε.2, D.pos]
  have hμc : D.μ / (1 - 2 * ε + 2 * D.μ) ≤ 2 * D.μ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [D.pos]
  have hμc0 : 0 < D.μ / (1 - 2 * ε + 2 * D.μ) := div_pos D.pos (by linarith)
  have hμ2 : √(2 * D.μ) + 2 * (D.μ / (1 - 2 * ε + 2 * D.μ)) < ℓ₀ / 8 := by
    have : √(2 * D.μ) ≤ √(2 * μ₀) := Real.sqrt_le_sqrt (by linarith [D.le])
    linarith [D.le]
  have hS := D.isDiscSection.isCurveSetting
  have haB : a₀ < D.size := by
    linarith [H.tubeLength_le_core, H.le_radius (d + 1) (by linarith), D.radius_le]
  obtain ⟨hσ, hregion⟩ := D.isPageSection (by linarith) hε hF haB
  have hEμ (ζ : ℂ) (hζE : ζ ∈ E) (hζ : ε - D.μ + (1 - 2 * ε + 2 * D.μ) * ζ.re ∈ Ioo ε (1 - ε)) :
      (points (stripForm u (ζ.re, ζ.im))).Nodup ∧ ∀ s ∈ points (stripForm u (ζ.re, ζ.im)),
        s ≠ c.symm 0 ∧ F.pageMap (narrowPoint ε D.μ (ζ, s)) ∈ D.region := by
    have h01 : ζ ∈ verticalStrip 0 1 := by
      have h1 : 0 < 1 - 2 * ε + 2 * D.μ := by linarith
      exact ⟨pos_of_mul_pos_right (by linarith [hζ.1, D.pos]) h1.le,
        sub_pos.1 (pos_of_mul_pos_right (by linarith [hζ.2, D.pos]) h1.le)⟩
    obtain ⟨h1, h2⟩ := hEq ζ hζE h01
    refine ⟨h1, fun s hs => ?_⟩
    have h3 : s ≠ c.symm 0 := fun h => h2 (h ▸ hs)
    exact ⟨h3, hregion ζ hζ s hs h3 (htr.trans (hEw ζ hζE h01 s hs _
      (F.mem_source_narrowPoint hε (x := (ζ, s)) ⟨hζ, h3⟩).1))⟩
  have hXμ (ζ : ℂ)
      (hζ : (ζ.re, ζ.im) ∈ tsupport fun q : ℝ × ℝ => (1 - θ q.1 - θ (1 - q.1)) • X q) :=
    (hEμ ζ (interior_subset (hSE (.inl (hX₁s _ hζ).1))) (hnarrow D.pos.le hμℓ
      ⟨by linarith [(hX₁s _ hζ).2.1], by linarith [(hX₁s _ hζ).2.2]⟩)).2
  -- the fields
  choose η₂ w₂ hη₂ using fun j => hedge' j D.pos (D.le.trans (htμ.trans (hμ₀1 j).2)) D.width_pos
    D.isRaised ((le_abs_self _).trans ((Finset.single_le_sum (fun i _ => abs_nonneg (α₁ i))
      (Finset.mem_univ j)).trans ((le_add_of_nonneg_right zero_le_one).trans
        (((le_inv_comm₀ ht hα).1 htα).trans D.inv_le_integral)))) D.radius_le haB D.page_notMem
          D.isDiscSection D.region_subset fun p hp hp' hw => D.mem_region p hp hp' (ht1.trans hw)
  obtain ⟨η₁, w₁, k1, k2, k3, k4, k5, k6, k7, k8⟩ := hpage (μ := D.μ)
    ⟨D.pos, (D.le.trans htμ).trans hμ₀2⟩ hS hσ fun ζ hζ s hs =>
      D.region_subset ((hEμ ζ hζ.1 (hnarrow D.pos.le hμℓ hζ.2)).2 s hs).2
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := sum_normalFields hS D.isClosed_region
    (D.region_subset.trans interior_subset) (J := Option (Fin g ⊕ Fin g))
    (η := fun j => j.elim η₁ η₂) (w := fun j => j.elim w₁ w₂) (C := fun j => j.elim C₂ C₁)
    (fun | none => k1 | some j => (hη₂ j).isTestField)
    (fun | none => k2 | some j => (hη₂ j).isTestField_equation)
    (fun | none => k3 | some j => (hη₂ j).imQ_mul)
    (fun | none => k4 | some j => (hη₂ j).eq_curveOperator)
    (fun
      | none => k6 _ fun p _ ⟨ζ, hζ, s, hs, h1⟩ _ => h1 ▸ (hXμ ζ hζ s hs).2
      | some j => (hη₂ j).isTestField_spread)
    (fun | none => k7 | some j => (hη₂ j).curveIntegral_le)
  have hfq' (j : Fin g ⊕ Fin g) (z : ℂ) (hz : z.re ∈ Ioo 0 ℓ) :=
    hfq j z.im z.re (Ioo_subset_Ico_self hz)
  refine ⟨_, _, ⟨⟨l1, l5, l3, l2, l4, l6⟩, fun ζ hζ φ hφ c' r hc hq => ?_⟩, ?_⟩
  · obtain ⟨t', h1, -⟩ := exists_points_eq_cons_coordinate hq rfl
    have h2 := hnarrow D.pos.le hμℓ (t := ζ.re)
      ⟨by linarith [(hρ ζ hζ).1], by linarith [(hρ ζ hζ).2]⟩
    obtain ⟨h3, h4⟩ := hEμ ζ (interior_subset (hSE (.inr hζ))) h2
    obtain ⟨h5, h6⟩ := h4 _ (h1 ▸ Multiset.mem_cons_self _ _)
    have h7 := D.region_subset h6
    exact (Fintype.sum_option _).trans (sum_value (f := fun j z => f j (z.im, z.re)) hη₂
      (fun t ht => hθ0 t (by linarith)) hfq' D.pos hε.2 (by linarith [(hρ ζ hζ).1])
      (by linarith [(hρ ζ hζ).2]) h2 h3 hφ hc hq h5 h7 (k8 ζ h2 φ hφ c' r hc hq h5 h7))
  · refine (DiscSetting.curveIntegral_sub_le hε hF ha hb hu h hhol hξ hca hz hμε hσ hPc
      (fun j z hz => hfδ j z.im z.re (Ioo_subset_Ico_self hz)) hℓ1 ⟨hℓ₀, hℓ₀ℓ⟩ hμ2 hfq'
      (fun j z hz => hn j z ⟨hz.1, hz.2.trans_le (hℓ₀' j).2⟩) (hS₁c.union hS₀) hSE
      (fun ζ hζE hζ => (hEμ ζ hζE hζ).imp_right fun h s hs =>
        (h s hs).imp_right fun h => D.region_subset h) hX (fun ζ hζ => .inl hζ)
      (fun hζ φ hφ c' r hc hq h0 hp =>
        (hK₀ ⟨D.pos, hμε⟩ hS hσ hζ φ hφ c' r hc hq h0 hp).1) hXi (fun t ht => hθ0 t (by linarith))
      hη₂ (η₁ := η₁) (w₁ := w₁) hs k8 (fun t y h0 hy => ?_) l1 l2 l3 l4
      ⟨l5.1, l5.2.1, subset_univ _⟩ (fun t y => Fintype.sum_option _)
      fun t y => Fintype.sum_option _).trans ?_
    · by_cases h1 : s t y = 0
      · by_contra! h2
        exact hy (by rw [h1, (k5 t y h0 fun ζ hζ => h2 ζ (.inl (hX₁s _ hζ).1) (hX₁s _ hζ).2).2])
      · obtain ⟨ζ, hζ, h2⟩ := hs.exists_eq t y h0 h1
        exact ⟨ζ, .inr hζ, ⟨by linarith [(hρ ζ hζ).1], by linarith [(hρ ζ hζ).2]⟩, h2⟩
    · rw [hXe]
      refine add_le_add_right ?_ _
      refine le_trans ?_ hμ₀4.le
      rw [Finset.sum_mul]
      gcongr with j
      · exact le_abs_self _
      · exact D.le.trans htμ

end SeibergWitten.HeegaardPlug
