import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.LevelSpin
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MiddleHandles
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SaddleModel

/-!
# The spin structure of a filling on an attaching circle

The attaching circle of a saddle bounds the core disc. So a spin structure of the filling is odd
on its curve of frames made of the tangent, the two vectors of the cocore and the outward radius,
and the restricted spin structure of the level is odd on the first three vectors of it. In the
level these are the tangent and the framing of the attaching tube, with any third vector.

## Main results

* `Canon.Bordism.MiddleHandles.monodromy_coreTurn`;
* `Canon.Bordism.MiddleHandles.restrictsTo_monodromy_coreCircle`;
* `Canon.Bordism.MiddleHandles.monodromy_attachingCircle`.
-/

noncomputable section

open Module Set Function Bundle
open scoped Manifold ContDiff Topology Real

namespace Canon

/-- The domain of a saddle chart is open. -/
theorem isOpen_saddleDomain (δ lo hi c : ℝ) : IsOpen (saddleDomain δ lo hi c) :=
  (isOpen_lt (f := fun p : ℂ × ℂ => ‖p.1‖ * ‖p.2‖) (by fun_prop) continuous_const).inter
    (isOpen_Ioo.preimage (f := fun p : ℂ × ℂ => c - ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) (by fun_prop))

/-- The core vectors turned by a point of the circle, with the framing rotated into the radius
by the angle with cosine `c` and sine `r`. -/
private def turnVector (c r : ℝ) (z : Circle) : Fin 4 → ℂ × ℂ :=
  ![(Complex.I * z, 0), (-r • (z : ℂ), c • (1 : ℂ)), (0, Complex.I), (c • (z : ℂ), r • (1 : ℂ))]

/-- The reference axes of a saddle chart. -/
private def saddleBasis : Basis (Fin 4) ℝ (ℂ × ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank
    (b := ![(Complex.I, 0), (1, 0), (0, 1), (0, Complex.I)]) (by
      refine Fintype.linearIndependent_iff.2 fun g hg => ?_
      simp [Fin.sum_univ_four, Prod.ext_iff, Complex.ext_iff] at hg
      intro i
      fin_cases i <;> simp <;> tauto)
    (by simp [Complex.finrank_real_complex])

/-- The turned vectors are as positive as the axes. -/
private theorem det_turnVector {c r : ℝ} (hcr : c ^ 2 + r ^ 2 = 1) (z : Circle) :
    saddleBasis.det (turnVector c r z) = 1 := by
  have hrep : ∀ v : ℂ × ℂ, ∀ i, saddleBasis.repr v i = ![v.1.im, v.1.re, v.2.re, v.2.im] i := by
    intro v i
    have key : v = ∑ k, (![v.1.im, v.1.re, v.2.re, v.2.im] k : ℝ) • saddleBasis k := by
      simp [saddleBasis, Fin.sum_univ_four, Prod.ext_iff, Complex.ext_iff]
    conv_lhs => rw [key]
    rw [saddleBasis.repr_sum_self]
  have hz : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    have h := Circle.normSq_coe z
    rwa [Complex.normSq_apply] at h
  rw [Basis.det_apply, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Basis.toMatrix_apply, hrep, turnVector,
    Matrix.det_fin_three, Fin.succAbove, Complex.mul_re, Complex.mul_im]
  linear_combination (c ^ 2 + r ^ 2) * hz + hcr

namespace Bordism.MiddleHandles

variable {M N N' : ClosedOrientedManifold 3} {W : Bordism M (ClosedOrientedManifold.empty 3)}
  {f : W.carrier → ℝ} {a b : ℝ} {ι : N.carrier → W.carrier} {ι' : N'.carrier → W.carrier}
  (H : W.MiddleHandles f a b ι ι') (j : Fin H.count)

/-- A core circle and the segments to the centre lie in the chart. -/
theorem core_mem_saddleDomain {ρ s : ℝ} (hρ : H.value j - ρ ^ 2 ∈ Ioo H.lo H.hi)
    (hs : s ^ 2 ≤ ρ ^ 2)
    (z : Circle) : (s • (z : ℂ), (0 : ℂ)) ∈ saddleDomain H.width H.lo H.hi (H.value j) := by
  refine ⟨by simpa using H.width_pos, ?_⟩
  have := H.value_mem j
  have := H.lt_hi
  simp only [norm_smul, Circle.norm_coe, mul_one, norm_zero, Real.norm_eq_abs, sq_abs]
  constructor <;> linarith [hρ.1, sq_nonneg s, this, (H.value_mem j).2]

/-- The turned vectors at a point of the core disc, with positive lengths, are a positive
frame. -/
private theorem isPositiveTangentFrame_turn_smul {p : ℂ × ℂ}
    (hp : p ∈ saddleDomain H.width H.lo H.hi (H.value j)) {c r : ℝ} (hcr : c ^ 2 + r ^ 2 = 1)
    (z : Circle) {l : Fin 4 → ℝ} (hl : ∀ k, 0 < l k) :
    IsPositiveTangentFrame W.orientation
      fun k => tangentMap 𝓘(ℝ, ℂ × ℂ) (collarModel 3) (H.chart j)
        ⟨p, l k • turnVector c r z k⟩ := by
  obtain ⟨x, h, hx, g, hg, hgo, hpos⟩ := H.chart_oriented j p hp
  refine ⟨x, h, hx, g, hg, hgo, ?_⟩
  let D : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) :=
    differential 𝓘(ℝ, ℂ × ℂ) (collarModel 3) (H.chart j) p
  let g' : (ℂ × ℂ) [⋀^Fin 4]→ₗ[ℝ] ℝ :=
    (g.domDomCongr (finCongr h)).compLinearMap D.toLinearMap
  have hpos' : 0 < g' saddleBasis := by
    simp [g', saddleBasis]
    exact hpos
  show 0 < g' (fun k => l k • turnVector c r z k)
  rw [g'.map_smul_univ, g'.eq_smul_basis_det saddleBasis, AlternatingMap.smul_apply,
    det_turnVector hcr, smul_eq_mul, smul_eq_mul, mul_one]
  exact mul_pos (Finset.prod_pos fun k _ => hl k) hpos'

/-- The turned vectors at a point of the core disc are a positive frame. -/
private theorem isPositiveTangentFrame_turn {p : ℂ × ℂ}
    (hp : p ∈ saddleDomain H.width H.lo H.hi (H.value j)) {c r : ℝ} (hcr : c ^ 2 + r ^ 2 = 1)
    (z : Circle) :
    IsPositiveTangentFrame W.orientation
      fun k => tangentMap 𝓘(ℝ, ℂ × ℂ) (collarModel 3) (H.chart j) ⟨p, turnVector c r z k⟩ := by
  simpa using H.isPositiveTangentFrame_turn_smul j hp hcr z (l := fun _ => 1) fun _ => one_pos

/-- The differential of a saddle chart is continuous over its domain. -/
theorem continuousOn_tangentMap_chart :
    ContinuousOn (tangentMap 𝓘(ℝ, ℂ × ℂ) (collarModel 3) (H.chart j))
      (TotalSpace.proj ⁻¹' saddleDomain H.width H.lo H.hi (H.value j)) := by
  have hUo := isOpen_saddleDomain H.width H.lo H.hi (H.value j)
  have hdiff : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (collarModel 3) ∞ (H.chart j)
      (saddleDomain H.width H.lo H.hi (H.value j)) := fun p hp =>
    ((H.chart_isLocalDiffeomorphAt j p hp).contMDiffAt).contMDiffWithinAt
  refine (hdiff.continuousOn_tangentMapWithin (by simp) hUo.uniqueMDiffOn).congr fun v hv => ?_
  exact (tangentMapWithin_eq_tangentMap (hUo.uniqueMDiffOn v.proj hv)
    ((hdiff.contMDiffAt (hUo.mem_nhds hv)).mdifferentiableAt (by simp))).symm

/-- A spin structure of the filling is odd on the frames of an attaching circle completed by the
outward radius. -/
theorem monodromy_coreTurn (τ : ManifoldSpinStructure W.orientation 4) {ρ : ℝ}
    (hρ : H.value j - ρ ^ 2 ∈ Ioo H.lo H.hi) (δ : C(Circle, PositiveFrames W.orientation 4))
    (hδ : ∀ (z : Circle) k, (δ z).1 k = tangentMap 𝓘(ℝ, ℂ × ℂ) (collarModel 3) (H.chart j)
      ⟨(ρ • (z : ℂ), 0),
        (![(Complex.I * z, 0), (0, 1), (0, Complex.I), ((z : ℂ), 0)] k : ℂ × ℂ)⟩) :
    τ.monodromy (closedCurveClass δ) = 1 := by
  set U := saddleDomain H.width H.lo H.hi (H.value j) with hU
  have hs : ∀ t : unitInterval, ((1 - (t : ℝ)) * ρ) ^ 2 ≤ ρ ^ 2 := fun t => by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg ρ) (pow_le_one₀ (by linarith [t.2.2])
      (by linarith [t.2.1]))
  have hmem : ∀ q : unitInterval × Circle, (((1 - (q.1 : ℝ)) * ρ) • (q.2 : ℂ), (0 : ℂ)) ∈ U :=
    fun q => H.core_mem_saddleDomain j hρ (hs q.1) q.2
  have htan := H.continuousOn_tangentMap_chart j
  have hc : ∀ k, Continuous fun q : unitInterval × Circle =>
      turnVector (Real.cos (π / 2 * q.1)) (Real.sin (π / 2 * q.1)) q.2 k := by
    intro k
    fin_cases k <;> refine Continuous.prodMk ?_ ?_ <;> fun_prop
  let F : C(unitInterval × Circle, PositiveFrames W.orientation 4) :=
    ⟨fun q => ⟨fun k => tangentMap 𝓘(ℝ, ℂ × ℂ) (collarModel 3) (H.chart j)
        ⟨(((1 - (q.1 : ℝ)) * ρ) • (q.2 : ℂ), 0),
          turnVector (Real.cos (π / 2 * q.1)) (Real.sin (π / 2 * q.1)) q.2 k⟩,
      H.isPositiveTangentFrame_turn j (hmem q) (Real.cos_sq_add_sin_sq _) q.2⟩,
    (continuous_pi fun k => htan.comp_continuous
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ × ℂ)).symm.continuous.comp
        ((by fun_prop : Continuous fun q : unitInterval × Circle =>
          (((1 - (q.1 : ℝ)) * ρ) • (q.2 : ℂ), (0 : ℂ))).prodMk (hc k))) hmem).subtype_mk _⟩
  let δ₁ : C(Circle, PositiveFrames W.orientation 4) := F.comp ⟨fun z => (1, z), by fun_prop⟩
  have h0 : ∀ z, F (0, z) = δ z := fun z => by
    refine Subtype.ext (funext fun k => ?_)
    rw [hδ]
    show tangentMap _ _ _ _ = _
    refine congrArg _ (TotalSpace.ext (by simp) (heq_of_eq ?_))
    fin_cases k <;> simp [turnVector] <;> rfl
  let e : PositiveFrames W.orientation 4 := δ₁ 1
  have hturn : IsPlaneTurn δ₁ := by
    refine ⟨e, fun θ k => ⟨?_, ?_⟩⟩
    · show H.chart j _ = H.chart j _
      simp
    intro v
    let D : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) :=
      differential 𝓘(ℝ, ℂ × ℂ) (collarModel 3) (H.chart j) (0, 0)
    have hval : ∀ (z : Circle) (i : Fin 4),
        ((δ₁ z).1 i).2 = D (turnVector 0 1 z i) := fun z i => by
      show differential 𝓘(ℝ, ℂ × ℂ) (collarModel 3) (H.chart j) _ _ = _
      congr 2 <;> simp
    have hv : ∀ i, v i = D (turnVector 0 1 1 i) := hval 1
    rw [hval, hv, hv, hv]
    have h01 : turnVector 0 1 (Circle.exp θ) k =
        if k = 0 then Real.cos θ • turnVector 0 1 1 0 + Real.sin θ • turnVector 0 1 1 1
        else if k = 1 then -Real.sin θ • turnVector 0 1 1 0 + Real.cos θ • turnVector 0 1 1 1
        else turnVector 0 1 1 k := by
      fin_cases k <;> simp [turnVector, Prod.ext_iff, Complex.ext_iff, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Circle.coe_exp, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    rw [h01]
    split_ifs
    · exact (D.map_add _ _).trans (congrArg₂ _ (D.map_smul _ _) (D.map_smul _ _))
    · exact (D.map_add _ _).trans (congrArg₂ _ (D.map_smul _ _) (D.map_smul _ _))
    · rfl
  rw [closedCurveClass_eq_of_homotopic (γ := δ) (δ := δ₁)
    ⟨⟨F, fun z => h0 z, fun _ => rfl⟩⟩]
  exact τ.monodromy_planeTurn δ₁ hturn

/-- The radius of a core circle descends. -/
theorem differential_radius_neg (hf : ContMDiff (collarModel 3) 𝓘(ℝ, ℝ) ∞ f) {ρ : ℝ} (h0 : 0 < ρ)
    (hρ : H.value j - ρ ^ 2 ∈ Ioo H.lo H.hi) (z : Circle) :
    differential (collarModel 3) 𝓘(ℝ, ℝ) f (H.chart j (ρ • (z : ℂ), 0))
      (differential 𝓘(ℝ, ℂ × ℂ) (collarModel 3) (H.chart j) (ρ • (z : ℂ), 0) ((z : ℂ), 0)) < 0 := by
  set p : ℂ × ℂ := (ρ • (z : ℂ), 0)
  have hp : p ∈ saddleDomain H.width H.lo H.hi (H.value j) :=
    H.core_mem_saddleDomain j hρ le_rfl z
  have hg : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) (f ∘ H.chart j) p :=
    (hf.mdifferentiableAt (by simp)).comp p
      ((H.chart_isLocalDiffeomorphAt j p hp).mdifferentiableAt (by simp))
  have hcomp : differential 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) (f ∘ H.chart j) p ((z : ℂ), 0) =
      differential (collarModel 3) 𝓘(ℝ, ℝ) f (H.chart j p)
        (differential 𝓘(ℝ, ℂ × ℂ) (collarModel 3) (H.chart j) p ((z : ℂ), 0)) := by
    rw [differential_comp (hf.mdifferentiableAt (by simp))
      ((H.chart_isLocalDiffeomorphAt j p hp).mdifferentiableAt (by simp))]
    rfl
  rw [← hcomp]
  let l : ℝ → ℂ × ℂ := fun u => p + u • ((z : ℂ), (0 : ℂ))
  have hl : HasDerivAt l ((z : ℂ), (0 : ℂ)) 0 := by
    simpa [l] using ((hasDerivAt_id (0 : ℝ)).smul_const ((z : ℂ), (0 : ℂ))).const_add p
  have hd := (((mdifferentiableAt_iff_differentiableAt.1 hg).hasFDerivAt).comp_hasDerivAt_of_eq
    (0 : ℝ) hl (by simp [l]))
  have hev : (f ∘ H.chart j ∘ l) =ᶠ[𝓝 (0 : ℝ)] fun u => H.value j - (ρ + u) ^ 2 := by
    have hlc : ContinuousAt l 0 := hl.continuousAt
    filter_upwards [hlc.preimage_mem_nhds ((isOpen_saddleDomain ..).mem_nhds
      (show l 0 ∈ saddleDomain H.width H.lo H.hi (H.value j) by
        rwa [show l 0 = p by simp [l]]))] with u hu
    show f (H.chart j (l u)) = _
    rw [H.chart_height j _ hu]
    have : (l u).1 = (ρ + u) • (z : ℂ) := by simp [l, p, add_smul]
    have h2 : (l u).2 = 0 := by simp [l, p]
    rw [this, h2, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, sq_abs, norm_zero]
    ring
  have hval : HasDerivAt (fun u => H.value j - (ρ + u) ^ 2) (-(2 * ρ)) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add ρ).pow 2).const_sub (H.value j)
  have := (hd.congr_of_eventuallyEq hev.symm).unique hval
  rw [show differential 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) (f ∘ H.chart j) p =
    fderiv ℝ (f ∘ H.chart j) p from mfderiv_eq_fderiv]
  exact this.trans_lt (by linarith)

/-- The restricted spin structure is odd on the frames of an attaching circle made of the tangent
and the two vectors of the cocore. -/
theorem restrictsTo_monodromy_coreCircle (hf : ContMDiff (collarModel 3) 𝓘(ℝ, ℝ) ∞ f)
    {τ : ManifoldSpinStructure W.orientation 4} {s : ManifoldSpinStructure N.orientation 3}
    (h : W.RestrictsTo τ f ι s) {ρ : ℝ} (h0 : 0 < ρ)
    (hρ : H.value j - ρ ^ 2 ∈ Ioo H.lo H.hi) (γ : C(Circle, PositiveFrames N.orientation 3))
    (hγ : ∀ (z : Circle) k, tangentMap (𝓡 3) (collarModel 3) ι ((γ z).1 k) =
      tangentMap 𝓘(ℝ, ℂ × ℂ) (collarModel 3) (H.chart j)
        ⟨(ρ • (z : ℂ), 0), (![(Complex.I * z, 0), (0, 1), (0, Complex.I)] k : ℂ × ℂ)⟩) :
    s.monodromy (closedCurveClass γ) = 1 := by
  set U := saddleDomain H.width H.lo H.hi (H.value j)
  have hmem : ∀ z : Circle, (ρ • (z : ℂ), (0 : ℂ)) ∈ U := fun z =>
    H.core_mem_saddleDomain j hρ le_rfl z
  let v : Circle → Fin 4 → ℂ × ℂ := fun z =>
    ![(Complex.I * z, 0), (0, 1), (0, Complex.I), ((z : ℂ), 0)]
  have hv : ∀ z, v z = turnVector 1 0 z := fun z => by
    funext k; fin_cases k <;> simp [v, turnVector]
  have htan := H.continuousOn_tangentMap_chart j
  have hc : ∀ k, Continuous fun z : Circle => v z k := by
    intro k
    fin_cases k <;> refine Continuous.prodMk ?_ ?_ <;> fun_prop
  have hpos : ∀ z : Circle, IsPositiveTangentFrame W.orientation fun k =>
      tangentMap 𝓘(ℝ, ℂ × ℂ) (collarModel 3) (H.chart j) ⟨(ρ • (z : ℂ), 0), v z k⟩ := fun z => by
    rw [hv z]
    exact H.isPositiveTangentFrame_turn j (hmem z) (by norm_num) z
  let δ : C(Circle, PositiveFrames W.orientation 4) :=
    ⟨fun z => ⟨_, hpos z⟩, (continuous_pi fun k => htan.comp_continuous
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ × ℂ)).symm.continuous.comp
        ((by fun_prop : Continuous fun z : Circle => (ρ • (z : ℂ), (0 : ℂ))).prodMk (hc k)))
      hmem).subtype_mk hpos⟩
  rw [← h γ δ (fun z i => ?_) fun z => H.differential_radius_neg j hf h0 hρ z]
  · exact H.monodromy_coreTurn j τ hρ δ fun _ _ => rfl
  · rw [hγ]
    fin_cases i <;> rfl

/-- The curves in the level to which the two first vectors along an attaching circle are tangent
go to straight curves of the chart. -/
private theorem tangentMap_level {ι₀ : N.carrier → W.carrier} {g : ℝ → N.carrier}
    {h : ℝ → ℂ × ℂ} {t : ℝ} {v : ℂ × ℂ} (hι : MDifferentiableAt (𝓡 3) (collarModel 3) ι₀ (g t))
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) g t) (heq : ι₀ ∘ g = H.chart j ∘ h)
    (hmem : h t ∈ saddleDomain H.width H.lo H.hi (H.value j)) (hh : HasDerivAt h v t) :
    tangentMap (𝓡 3) (collarModel 3) ι₀ (tangentMap 𝓘(ℝ, ℝ) (𝓡 3) g ⟨t, (1 : ℝ)⟩) =
      tangentMap 𝓘(ℝ, ℂ × ℂ) (collarModel 3) (H.chart j) ⟨h t, v⟩ := by
  rw [← tangentMap_comp_at ⟨t, (1 : ℝ)⟩ hι hg, heq,
    tangentMap_comp_at ⟨t, (1 : ℝ)⟩
      ((H.chart_isLocalDiffeomorphAt j _ hmem).mdifferentiableAt (by simp))
      (mdifferentiableAt_iff_differentiableAt.2 hh.differentiableAt)]
  refine congrArg _ (TotalSpace.ext rfl (heq_of_eq ?_))
  show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℂ) h t (1 : ℝ) = v
  rw [mfderiv_eq_fderiv, hh.hasFDerivAt.fderiv]
  exact one_smul ℝ v

/-- The restricted spin structure is odd on every curve of frames along an attaching circle which
starts with its tangent and its framing. -/
theorem monodromy_attachingCircle (hf : ContMDiff (collarModel 3) 𝓘(ℝ, ℝ) ∞ f)
    (hl : W.IsRegularLevel f a ι) (hv : a < H.value j)
    {τ : ManifoldSpinStructure W.orientation 4} {s : ManifoldSpinStructure N.orientation 3}
    (h : W.RestrictsTo τ f ι s) (γ : C(Circle, PositiveFrames N.orientation 3))
    (h0 : ∀ t : ℝ, (γ (Circle.exp (2 * π * t))).1 0 = tangentMap 𝓘(ℝ, ℝ) (𝓡 3)
      (fun u => H.tube j (Circle.exp (2 * π * u), 0)) ⟨t, (1 : ℝ)⟩)
    (h1 : ∀ t : ℝ, (γ (Circle.exp (2 * π * t))).1 1 = tangentMap 𝓘(ℝ, ℝ) (𝓡 3)
      (fun r : ℝ => H.tube j (Circle.exp (2 * π * t), (r : ℂ))) ⟨0, (1 : ℝ)⟩) :
    s.monodromy (closedCurveClass γ) = 1 := by
  set d := H.value j - a with hd
  have hd0 : 0 < d := sub_pos.2 hv
  set ρ := √d with hρdef
  have hρ2 : ρ ^ 2 = d := Real.sq_sqrt hd0.le
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 hd0
  have hρ : H.value j - ρ ^ 2 ∈ Ioo H.lo H.hi := by
    rw [hρ2, hd, sub_sub_cancel]
    exact ⟨H.lo_lt, hv.trans ((H.value_mem j).2.trans H.lt_hi)⟩
  have hmem : ∀ z : Circle, (ρ • (z : ℂ), (0 : ℂ)) ∈ saddleDomain H.width H.lo H.hi (H.value j) :=
    fun z => H.core_mem_saddleDomain j hρ le_rfl z
  have hcore : ∀ z : Circle, saddlePoint H.width d z 0 = (ρ • (z : ℂ), 0) := fun z => by
    simp [saddlePoint, squeeze_zero, saddleRadius, Real.sqrt_sq hd0.le, hρdef]
  have htube : ∀ p, MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (H.tube j) p := fun p =>
    ((H.gluing.link.tube j).isLocalDiffeomorph p).mdifferentiableAt (by simp)
  have hι : ∀ x, MDifferentiableAt (𝓡 3) (collarModel 3) ι x := fun x =>
    hl.contMDiff.mdifferentiableAt (by simp)
  -- the tangent and the framing in the chart
  let a₀ : ℝ := 2 * π * ρ
  let a₁ : ℝ := ρ⁻¹ * H.width
  have ha₀ : 0 < a₀ := by positivity
  have ha₁ : 0 < a₁ := mul_pos (inv_pos.2 hρ0) H.width_pos
  have e0 : ∀ z : Circle, tangentMap (𝓡 3) (collarModel 3) ι ((γ z).1 0) =
      tangentMap 𝓘(ℝ, ℂ × ℂ) (collarModel 3) (H.chart j)
        ⟨(ρ • (z : ℂ), 0), a₀ • (Complex.I * z, 0)⟩ := by
    intro z
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp (2 * π * t) = z :=
      ⟨(z : ℂ).arg / (2 * π), by
        rw [mul_div_cancel₀ _ (by positivity)]
        exact Circle.exp_arg z⟩
    rw [h0]
    have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun u : ℝ => Circle.exp (2 * π * u)) t :=
      (contMDiff_circleExp (m := ⊤).mdifferentiableAt (by simp)).comp t
        (mdifferentiableAt_iff_differentiableAt.2 (by fun_prop))
    refine H.tangentMap_level j
      (g := fun u => H.tube j (Circle.exp (2 * π * u), 0))
      (h := fun u => (ρ • (Circle.exp (2 * π * u) : ℂ), (0 : ℂ))) (hι _)
      ((htube _).comp t (hc.prodMk mdifferentiableAt_const)) ?_ (hmem _) ?_
    · funext u
      simp only [Function.comp_apply, H.tube_eq, ← hd, hcore]
    · have hexp : HasDerivAt (fun u : ℝ => (Circle.exp (2 * π * u) : ℂ))
          (Complex.exp ((2 * π * t : ℝ) * Complex.I) * ((2 * π : ℝ) * Complex.I)) t := by
        simpa [Circle.coe_exp] using
          ((((hasDerivAt_id t).const_mul (2 * π)).ofReal_comp).mul_const Complex.I).cexp
      refine ((hexp.const_smul ρ).prodMk (hasDerivAt_const t (0 : ℂ))).congr_deriv (Prod.ext ?_ ?_)
      · show _ = a₀ • (Complex.I * (Circle.exp (2 * π * t) : ℂ))
        simp [a₀, Circle.coe_exp, Complex.real_smul]
        ring
      · show _ = a₀ • (0 : ℂ)
        simp
  have e1 : ∀ z : Circle, tangentMap (𝓡 3) (collarModel 3) ι ((γ z).1 1) =
      tangentMap 𝓘(ℝ, ℂ × ℂ) (collarModel 3) (H.chart j)
        ⟨(ρ • (z : ℂ), 0), a₁ • ((0 : ℂ), (1 : ℂ))⟩ := by
    intro z
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp (2 * π * t) = z :=
      ⟨(z : ℂ).arg / (2 * π), by
        rw [mul_div_cancel₀ _ (by positivity)]
        exact Circle.exp_arg z⟩
    rw [h1]
    set z := Circle.exp (2 * π * t) with hz
    have := H.tangentMap_level j (ι₀ := ι) (t := 0)
      (g := fun r : ℝ => H.tube j (z, (r : ℂ)))
      (h := fun r : ℝ => saddlePoint H.width d z (r : ℂ)) (hι _)
      ((htube _).comp (0 : ℝ) (mdifferentiableAt_const.prodMk
        (mdifferentiableAt_iff_differentiableAt.2 Complex.ofRealCLM.differentiableAt)))
      (funext fun r => H.tube_eq j z r)
      (by rw [Complex.ofReal_zero, hcore]; exact hmem z)
      (by simpa [Complex.real_smul] using hasDerivAt_saddlePoint H.width_pos hd0 z (u := 1) norm_one)
    rw [this, Complex.ofReal_zero, hcore]
    refine congrArg _ (TotalSpace.ext rfl (heq_of_eq ?_))
    simp [a₁, hρdef, Complex.real_smul]
    rfl
  -- the frames of the chart, with lengths
  let v : Circle → Fin 4 → ℂ × ℂ := fun z =>
    ![(Complex.I * z, 0), (0, 1), (0, Complex.I), ((z : ℂ), 0)]
  let l : unitInterval → Fin 4 → ℝ := fun u =>
    ![(1 - (u : ℝ)) * a₀ + u, (1 - (u : ℝ)) * a₁ + u, 1, 1]
  have hl0 : ∀ u k, 0 < l u k := by
    intro u k
    fin_cases k <;> simp [l] <;> rcases u.2.2.lt_or_eq with h | h <;> nlinarith [u.2.1]
  have hpos : ∀ q : unitInterval × Circle, IsPositiveTangentFrame W.orientation fun k =>
      tangentMap 𝓘(ℝ, ℂ × ℂ) (collarModel 3) (H.chart j)
        ⟨(ρ • (q.2 : ℂ), 0), l q.1 k • v q.2 k⟩ := by
    intro q
    have hv' : turnVector 1 0 q.2 = v q.2 := by
      funext k; fin_cases k <;> simp [v, turnVector]
    have := H.isPositiveTangentFrame_turn_smul j (hmem q.2) (c := 1) (r := 0) (by norm_num) q.2
      (hl0 q.1)
    rwa [hv'] at this
  have hcl : ∀ k, Continuous fun u => l u k := by
    intro k
    fin_cases k <;> simp [l] <;> fun_prop
  have hcv : ∀ k, Continuous fun z => v z k := by
    intro k
    fin_cases k <;> refine Continuous.prodMk ?_ ?_ <;> fun_prop
  have hc : ∀ k, Continuous fun q : unitInterval × Circle => l q.1 k • v q.2 k := fun k =>
    ((hcl k).comp continuous_fst).smul ((hcv k).comp continuous_snd)
  let F : C(unitInterval × Circle, PositiveFrames W.orientation 4) :=
    ⟨fun q => ⟨_, hpos q⟩, (continuous_pi fun k =>
      (H.continuousOn_tangentMap_chart j).comp_continuous
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ × ℂ)).symm.continuous.comp
          ((by fun_prop : Continuous fun q : unitInterval × Circle =>
            (ρ • (q.2 : ℂ), (0 : ℂ))).prodMk (hc k))) fun q => hmem q.2).subtype_mk hpos⟩
  let δ : unitInterval → C(Circle, PositiveFrames W.orientation 4) := fun u =>
    F.comp ⟨fun z => (u, z), by fun_prop⟩
  have hproj : ∀ z i, ((γ z).1 i).proj = ((γ z).1 0).proj := fun z i => by
    obtain ⟨y, -, hy, -⟩ := (γ z).2
    exact (hy i).trans (hy 0).symm
  have hfoot : ∀ z, ι ((γ z).1 0).proj = H.chart j (ρ • (z : ℂ), 0) := fun z =>
    congrArg TotalSpace.proj (e0 z)
  -- the frames of the level completed by the radius
  have hdesc : ∀ z, differential (collarModel 3) 𝓘(ℝ, ℝ) f ((δ 0 z).1 3).proj
      ((δ 0 z).1 3).2 < 0 := fun z => by
    show differential (collarModel 3) 𝓘(ℝ, ℝ) f (H.chart j (ρ • (z : ℂ), 0))
      (differential 𝓘(ℝ, ℂ × ℂ) (collarModel 3) (H.chart j) (ρ • (z : ℂ), 0)
        ((1 : ℝ) • ((z : ℂ), (0 : ℂ)))) < 0
    rw [one_smul]
    exact H.differential_radius_neg j hf hρ0 hρ z
  let δ' : C(Circle, PositiveFrames W.orientation 4) :=
    ⟨fun z => ⟨Fin.snoc (fun i => tangentMap (𝓡 3) (collarModel 3) ι ((γ z).1 i)) ((δ 0 z).1 3),
      hl.oriented _ (γ z).1 _ (hproj z) (γ z).2 (hfoot z).symm (hdesc z)⟩,
    (continuous_pi fun k => Fin.lastCases
      (by
        simp only [Fin.snoc_last]
        exact (continuous_apply 3).comp (continuous_subtype_val.comp (δ 0).continuous))
      (fun i => by
        simp only [Fin.snoc_castSucc]
        exact (hl.contMDiff.continuous_tangentMap (by simp)).comp ((continuous_apply i).comp
          (continuous_subtype_val.comp γ.continuous))) k).subtype_mk _⟩
  have hcs : ∀ z i, (δ' z).1 (Fin.castSucc i) =
      tangentMap (𝓡 3) (collarModel 3) ι ((γ z).1 i) := fun z i =>
    Fin.snoc_castSucc (α := fun _ : Fin 4 => TangentBundle (collarModel 3) W.carrier)
      ((δ 0 z).1 3) (fun i => tangentMap (𝓡 3) (collarModel 3) ι ((γ z).1 i)) i
  have hlast : ∀ z, (δ' z).1 (Fin.last 3) = (δ 0 z).1 3 := fun z =>
    Fin.snoc_last (α := fun _ : Fin 4 => TangentBundle (collarModel 3) W.carrier)
      ((δ 0 z).1 3) (fun i => tangentMap (𝓡 3) (collarModel 3) ι ((γ z).1 i))
  have h20 : closedCurveClass δ' = closedCurveClass (δ 0) := by
    refine closedCurveClass_eq_of_forall_ne δ' (δ 0) 2 (fun z i hi => ?_) fun z => ?_
    · fin_cases i
      · refine ((hcs z 0).trans (e0 z)).trans ?_
        refine congrArg _ (TotalSpace.ext rfl (heq_of_eq ?_))
        refine congrArg₂ (· • ·) ?_ rfl
        simp [l]
      · refine ((hcs z 1).trans (e1 z)).trans ?_
        refine congrArg _ (TotalSpace.ext rfl (heq_of_eq ?_))
        refine congrArg₂ (· • ·) ?_ rfl
        simp [l]
      · exact absurd rfl hi
      · exact hlast z
    · rw [show (2 : Fin 4) = Fin.castSucc (2 : Fin 3) from rfl, hcs]
      show ι ((γ z).1 2).proj = _
      rw [hproj, hfoot]
      rfl
  have h01 : closedCurveClass (δ 0) = closedCurveClass (δ 1) :=
    closedCurveClass_eq_of_homotopic ⟨⟨F, fun _ => rfl, fun _ => rfl⟩⟩
  rw [← h γ δ' hcs (fun z => by rw [hlast]; exact hdesc z), h20, h01]
  exact H.monodromy_coreTurn j τ hρ (δ 1) fun z k => by
    simp [δ, F, l, v]
    fin_cases k <;> simp

end Bordism.MiddleHandles

end Canon

end
