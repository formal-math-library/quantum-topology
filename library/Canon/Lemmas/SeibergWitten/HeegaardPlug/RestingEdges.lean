/-
The surface of a holomorphic disc behind an edge comes to rest at the ends.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceArcs
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartOperator

/-!
# Limits behind the edges

Behind the edges of the pages the surface of a holomorphic disc runs along lines which come to rest
at the ends of the disc. So do its tangent planes and the frames of its normal planes. The limits
depend on those of the lines only.

## Main result

* `SeibergWitten.HeegaardPlug.exists_edgeLimit`: **the surface behind an edge comes to rest**.
-/

open Complex Filter FloerAnalysis Function HeegaardFloer Manifold Metric Set SymmetricProductSpace
open SeibergWitten.LargeField SeibergWitten.VortexPosition SeibergWitten.VortexSurface Topology
open scoped ComplexConjugate ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Functions with a limit tend to it, also if the second coordinate moves a little. -/
theorem HasExpLimit.tendsto_nhds {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {κ ε : ℝ}
    {I J : Set ℝ} {u u₀ : ℝ × ℝ → F} (h : HasExpLimit κ ε I J u u₀) (hκ : 0 < κ)
    (hε : ε = 1 ∨ ε = -1) (hI : IsOpen I) (hJI : J ⊆ I) {t : ℝ} (hJ : J ∈ 𝓝 t) :
    Tendsto u (comap Prod.snd (𝓝 t) ⊓ comap (fun q => ε * q.1) atTop) (𝓝 (u₀ (0, t))) := by
  have hεε (s : ℝ) : ε * (ε * s) = s := by rcases hε with rfl | rfl <;> ring
  have h1 : Tendsto (fun q : ℝ × ℝ => (ε * q.1, q.2))
      (comap Prod.snd (𝓝 t) ⊓ comap (fun q => ε * q.1) atTop) (atTop ×ˢ 𝓟 J) :=
    (tendsto_comap.mono_left inf_le_right).prodMk
      (tendsto_principal.2 ((tendsto_comap.mono_left inf_le_left).eventually hJ))
  have h2 : ContinuousAt (fun t => u₀ (0, t)) t :=
    (h.contDiffOn_limit.continuousOn.continuousAt (x := (0, t)) ((isOpen_univ.prod hI).mem_nhds
      ⟨mem_univ _, hJI (mem_of_mem_nhds hJ)⟩)).comp (f := fun t : ℝ => ((0 : ℝ), t)) (by fun_prop)
  have h3 := ((h.tendsto_sub hκ hε).comp h1).add
    (h2.tendsto.comp (tendsto_comap.mono_left (inf_le_left (b := comap (fun q : ℝ × ℝ => ε * q.1)
      atTop))))
  refine (h3.congr fun q => ?_).trans_eq (by rw [zero_add])
  simp [hεε]

/-- The vector of a guide, in terms of the quarter turn and the derivatives of the curve. -/
private def unitVector (σ : ℝ) (p : ℂ × ℂ × ℂ) : ℂ × ℝ :=
  let v : ℂ × ℝ := (p.2.2 + σ * quarterTurn p.1 p.2.1, 1 - σ * (conj p.2.1 * p.2.2).im)
  (√(turnSq p.1 v))⁻¹ • v

/-- The frame along a guide, in terms of the quarter turn and the derivatives of the curve. -/
private def unitFrame (σ : ℝ) (p : ℂ × ℂ × ℂ) : ℂ →L[ℝ] ℂ :=
  turnFrame p.1 ∘L graphFrame (unitVector σ p).2
    (graphShear σ (unitVector σ p).2 (turnCoord p.1 (unitVector σ p).1) (turnCoord p.1 p.2.1))

private theorem continuousAt_unitFrame (σ : ℝ) {n b : ℂ} (hn : 0 < n.im) :
    ContinuousAt (unitFrame σ) (n, 0, b) := by
  have h0 : 0 < turnSq n (b, 1) := by
    have h1 : turnSq n (b, 1) = ((n.im * b.re - n.re * b.im) ^ 2 + b.im ^ 2) / n.im + 1 := by
      simp [turnSq, quarterTurn]
      field_simp
      ring
    rw [h1]
    positivity
  have h1 : ContinuousAt (fun p : ℂ × ℂ × ℂ => quarterTurn p.1 p.2.1) (n, 0, b) := by
    unfold quarterTurn
    fun_prop (disch := simpa using hn.ne')
  have h2 : ContinuousAt (fun p : ℂ × ℂ × ℂ => (p.2.2 + σ * quarterTurn p.1 p.2.1,
      1 - σ * (conj p.2.1 * p.2.2).im)) (n, 0, b) := by
    fun_prop
  have h20 : ((b + σ * quarterTurn n 0, 1 - σ * (conj 0 * b).im) : ℂ × ℝ) = (b, 1) := by
    simp [quarterTurn]
  have h3 : ContinuousAt (unitVector σ) (n, 0, b) := by
    have h4 := (contDiffAt_turnSq (ν := n) hn.ne' (b, 1)).continuousAt
    have h5 := ContinuousAt.comp_of_eq h4 (continuousAt_fst.prodMk h2) (by rw [h20])
    refine (ContinuousAt.inv₀ h5.sqrt ?_).smul h2
    simp only [comp_apply, h20]
    exact (Real.sqrt_pos.2 h0).ne'
  have h4 : 0 < (unitVector σ (n, 0, b)).2 := by
    simp only [unitVector, h20]
    simpa using h0
  have h5 : ContinuousAt (fun p : ℂ × ℂ × ℂ => turnCoord p.1) (n, 0, b) :=
    ContinuousAt.comp_of_eq (contDiffOn_turnCoord.contDiffAt
      ((isOpen_lt continuous_const continuous_im).mem_nhds hn)).continuousAt continuousAt_fst rfl
  have h6 : ContinuousAt (fun p : ℂ × ℂ × ℂ => turnFrame p.1) (n, 0, b) :=
    ContinuousAt.comp_of_eq (contDiffOn_turnFrame.contDiffAt
      ((isOpen_lt continuous_const continuous_im).mem_nhds hn)).continuousAt continuousAt_fst rfl
  have h7 : ContinuousAt (fun p : ℂ × ℂ × ℂ => turnCoord p.1 (unitVector σ p).1) (n, 0, b) :=
    h5.clm_apply h3.fst
  have h8 : ContinuousAt (fun p : ℂ × ℂ × ℂ => turnCoord p.1 p.2.1) (n, 0, b) :=
    h5.clm_apply continuousAt_snd.fst
  have h9 : ContinuousAt (fun p => graphShear σ (unitVector σ p).2
      (turnCoord p.1 (unitVector σ p).1) (turnCoord p.1 p.2.1)) (n, 0, b) := by
    have h10 : ContinuousAt (fun p => graphScale σ (unitVector σ p).2
        (turnCoord p.1 (unitVector σ p).1) (turnCoord p.1 p.2.1)) (n, 0, b) := by
      refine (continuousAt_const.add (h8.norm.pow 2)).div (h3.snd.sub (continuousAt_const.mul
        (continuous_im.continuousAt.comp ((continuous_conj.continuousAt.comp h7).mul h8)))) ?_
      simpa using h4.ne'
    refine ((((continuous_ofReal.continuousAt.comp h10).mul (continuous_ofReal.continuousAt.comp
      (continuous_im.continuousAt.comp h7))).mul h7).sub (continuousAt_const.mul (h7.mul h8))).div
        (continuous_ofReal.continuousAt.comp h3.snd) ?_
    simpa using h4.ne'
  refine h6.clm_comp (ContinuousAt.add ?_ ?_)
  · exact ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ) reCLM).continuous.continuousAt.comp
      ((continuous_ofReal.continuousAt.comp h3.snd).inv₀ (by simpa using h4.ne'))
  · exact ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ) imCLM).continuous.continuousAt.comp
      (continuousAt_const.add h9)

variable {σ K κ ℓ η μ d D ς : ℝ} {ν : ℂ × ℝ → ℂ} {h : ℝ → ℝ} {ξ : ℝ × ℝ → ℂ}
  {V : ℝ × ℂ × ℝ → ℂ × ℝ}

/-- The frame along a guide. -/
private theorem IsGuide.guideFrame_eq (hξ : IsGuide σ K κ ℓ η μ d D ν h ξ V) (hσ : σ ^ 2 = 1)
    (hμ : 0 < μ) {q : ℝ × ℝ} (hq : q.2 ∈ Ioo (-μ) D) (hν : 0 < (ν (ξ q, q.2)).im) :
    let V₁ (x : ℝ × ℂ × ℝ) : ℂ × ℝ :=
      if x.2.2 ≤ 0 then (0, 1) else (√(turnSq (ν x.2) (V x)))⁻¹ • V x
    guideFrame σ ν ξ V₁ q =
      unitFrame σ (ν (ξ q, q.2), fderiv ℝ ξ q (1, 0), fderiv ℝ ξ q (0, 1)) := by
  intro V₁
  have h1 : guideField ξ V₁ q =
      unitVector σ (ν (ξ q, q.2), fderiv ℝ ξ q (1, 0), fderiv ℝ ξ q (0, 1)) := by
    simp only [guideField, V₁]
    split_ifs with h0
    · exact (Guide.vector_eq (E := ⟨ξ, ν, σ, 0⟩) hσ hν
        (hξ.fderiv_apply q.1 q.2 ⟨hq.1, h0.trans_lt (by positivity)⟩)).symm
    · have ht : q.2 ∈ Ioo 0 D := ⟨not_le.1 h0, hq.2⟩
      obtain ⟨k, hk, h4⟩ := hξ.exists_smul_eq q.1 q.2 ht
      have h6 := hξ.turnSq_eq_one q.1 q.2 ht
      simp only [unitVector]
      rw [← h4, turnSq_smul, h6, Real.sqrt_one, inv_one, one_smul, mul_one, Real.sqrt_sq hk.le,
        inv_smul_smul₀ hk.ne']
  simp only [guideFrame, guidePart, guideSpeed, guideTurn, h1, unitFrame]

/-- The curve of a guide and its frame come to rest. -/
private theorem IsGuide.tendsto_guideFrame (hξ : IsGuide σ K κ ℓ η μ d D ν h ξ V) (hσ : σ ^ 2 = 1)
    (hκ : 0 < κ) (hμ : 0 < μ) (hμℓ : μ ≤ ℓ) (hς : ς = 1 ∨ ς = -1) {L : ℝ → ℂ}
    (hL : ∀ t ∈ Ioo (-ℓ) D, Tendsto (fun s => ξ (ς * s, t)) atTop (𝓝 (L t))) {t : ℝ}
    (ht : t ∈ Ioo (-μ) D) (hν : ContinuousAt ν (L t, t)) (hν0 : 0 < (ν (L t, t)).im) :
    let V₁ (x : ℝ × ℂ × ℝ) : ℂ × ℝ :=
      if x.2.2 ≤ 0 then (0, 1) else (√(turnSq (ν x.2) (V x)))⁻¹ • V x
    let l : Filter (ℝ × ℝ) := comap Prod.snd (𝓝 t) ⊓ comap (fun q => ς * q.1) atTop
    Tendsto ξ l (𝓝 (L t)) ∧ Tendsto (fderiv ℝ ξ) l (𝓝 (fderiv ℝ (fun x => L x.2) (0, t))) ∧
      Tendsto (guideFrame σ ν ξ V₁) l (𝓝 (unitFrame σ (ν (L t, t), 0, deriv L t))) := by
  intro V₁ l
  have ht' : t ∈ Ioo (-ℓ) D := ⟨by linarith [ht.1], ht.2⟩
  obtain ⟨L', hL'⟩ := hξ.exists_hasExpLimit hκ hς
  replace hL' := hL' _ subset_rfl
  have h1 (s : ℝ) (hs : s ∈ Ioo (-ℓ) D) : L' s = L s :=
    tendsto_nhds_unique (hL'.tendsto hκ hς hs) (hL s hs)
  have h2 := hL'.tendsto_nhds hκ hς isOpen_Ioo subset_rfl (isOpen_Ioo.mem_nhds ht')
  have h3 := (hL'.fderiv isOpen_Ioo subset_rfl).tendsto_nhds hκ hς isOpen_Ioo subset_rfl
    (isOpen_Ioo.mem_nhds ht')
  have h4 : (fun x : ℝ × ℝ => L' x.2) =ᶠ[𝓝 (0, t)] fun x => L x.2 :=
    (continuousAt_snd.eventually (isOpen_Ioo.mem_nhds ht')).mono fun x hx => h1 _ hx
  rw [h1 t ht'] at h2
  rw [h4.fderiv_eq] at h3
  refine ⟨h2, h3, ?_⟩
  have hl : Tendsto Prod.snd l (𝓝 t) := tendsto_comap.mono_left inf_le_left
  have h5 : HasFDerivAt (fun x : ℝ × ℝ => L x.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv L t)).comp (.snd ℝ ℝ ℝ)) (0, t) := by
    have h6 : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => L x.2) (0, t) :=
      (hL'.contDiffOn_limit.contDiffAt (x := (0, t)) ((isOpen_univ.prod isOpen_Ioo).mem_nhds
        ⟨mem_univ _, ht'⟩)).congr_of_eventuallyEq h4.symm
    have h7 : DifferentiableAt ℝ L t := (h6.differentiableAt (by simp)).comp t
      (f := fun s : ℝ => ((0 : ℝ), s)) (by fun_prop)
    exact h7.hasDerivAt.hasFDerivAt.comp (0, t) hasFDerivAt_snd
  have h6 : Tendsto (fun q => ν (ξ q, q.2)) l (𝓝 (ν (L t, t))) :=
    hν.tendsto.comp (h2.prodMk_nhds hl)
  have h7 (a : ℝ × ℝ) : Tendsto (fun q => fderiv ℝ ξ q a) l (𝓝 (a.2 • deriv L t)) := by
    have h8 := (continuous_eval_const a).continuousAt.tendsto.comp h3
    rw [h5.fderiv] at h8
    exact h8
  have h8 := h7 (1, 0)
  have h9 := h7 (0, 1)
  rw [zero_smul] at h8
  rw [one_smul] at h9
  refine ((continuousAt_unitFrame σ (b := deriv L t) hν0).tendsto.comp
    (h6.prodMk_nhds (h8.prodMk_nhds h9))).congr' ?_
  filter_upwards [hl.eventually (isOpen_Ioo.mem_nhds ht),
    h6.eventually ((isOpen_lt continuous_const continuous_im).mem_nhds hν0)] with q hq hq'
  exact (hξ.guideFrame_eq hσ hμ hq hq').symm

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

/-- The tangent vectors and the normal frame of a surface of moving arcs in the coordinates `G`. -/
private theorem surfaceMap_line {v : ℝ → Y → Fin 3 → ℝ} {K : ℝ} {U : Set ℂ} {F : ℂ → ℝ × Y}
    {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {A A' C : ℂ → ℂ →L[ℝ] ℂ} (hF : IsSurfaceChart he v K U F E A A' C)
    {z : ℂ} (hz : z ∈ U) {y : ℂ → ℝ × ℝ} {y' : ℂ →L[ℝ] ℝ × ℝ} (hy : HasFDerivAt y y' z)
    {ξ : ℝ × ℝ → ℂ} (hξ : DifferentiableAt ℝ ξ (y z)) {G : ℂ × ℝ → Y}
    (hG : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) G (ξ (y z), (y z).2))
    (hFG : F =ᶠ[𝓝 z] fun z => ((y z).1, G (ξ (y z), (y z).2))) {B : ℂ →L[ℝ] ℂ}
    (hE : ∀ b, tangentVector e (F z) (E z b) =
      ((0, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) G (ξ (y z), (y z).2) (B b, (0 : ℝ))) :
        ℝ × EuclideanSpace ℝ (Fin 3))) (a b : ℂ) :
    surfaceMap he F E z (a, b) =
      boxQuaternion he (fun p => (p.2.im, G (p.1, p.2.re))) (ξ (y z), (y z).2)
        (fderiv ℝ ξ (y z) (y' a) + B b, ⟨(y' a).2, (y' a).1⟩) := by
  let T (p : ℝ × Y) (q : ℍ[ℝ]) : ℝ × EuclideanSpace ℝ (Fin 3) := tangentVector e p q
  let Φ (p : ℂ × ℂ) : ℝ × Y := (p.2.im, G (p.1, p.2.re))
  let p₀ : ℂ × ℂ := (ξ (y z), (y z).2)
  have hadd (p : ℝ × Y) (q q' : ℍ[ℝ]) : T p (q + q') = T p q + T p q' := by
    refine Prod.ext (by simp [T, tangentVector]) ?_
    simp only [T, tangentVector, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      add_smul, Prod.snd_add]
    abel
  have h1 : T (F z) (surfaceMap he F E z (a, b)) =
      ((y' a).1, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) G (ξ (y z), (y z).2)
        (fderiv ℝ ξ (y z) (y' a) + B b, (y' a).2)) := by
    have h2 : surfaceMap he F E z (a, b) = surfaceMap he F E z (a, 0) + E z b := by
      simp [surfaceMap]
    have h3 : HasFDerivAt (fun z => (ξ (y z), (y z).2))
        (((fderiv ℝ ξ (y z)).comp y').prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp y')) z :=
      (hξ.hasFDerivAt.comp z hy).prodMk hy.snd
    have h4 := (hy.fst.hasMFDerivAt.prodMk
      (hG.hasMFDerivAt.comp z h3.hasMFDerivAt)).congr_of_eventuallyEq hFG
    have h5 : T (F z) (surfaceMap he F E z (a, 0)) = ((y' a).1,
        mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) G (ξ (y z), (y z).2) (fderiv ℝ ξ (y z) (y' a), (y' a).2)) :=
      (hF.mfderiv_eq hz a).symm.trans (DFunLike.congr_fun h4.mfderiv a)
    rw [h2, hadd, h5, show T (F z) (E z b) = _ from hE b]
    refine Prod.ext (add_zero _) ?_
    exact (map_add (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) G (ξ (y z), (y z).2)) _ _).symm.trans
      (congrArg _ (Prod.ext rfl (add_zero _)))
  have h2 (x : ℂ × ℂ) : T (Φ p₀) (boxQuaternion he Φ p₀ x) =
      (x.2.im, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) G (ξ (y z), (y z).2) (x.1, x.2.re)) := by
    have h2 : HasFDerivAt (fun p : ℂ × ℂ => (p.1, p.2.re))
        ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod (reCLM.comp (.snd ℝ ℂ ℂ))) p₀ :=
      hasFDerivAt_fst.prodMk (reCLM.hasFDerivAt.comp p₀ hasFDerivAt_snd)
    have h3 : HasFDerivAt (fun p : ℂ × ℂ => p.2.im) (imCLM.comp (.snd ℝ ℂ ℂ)) p₀ :=
      imCLM.hasFDerivAt.comp p₀ hasFDerivAt_snd
    have h4 := h3.hasMFDerivAt.prodMk (hG.hasMFDerivAt.comp p₀ h2.hasMFDerivAt)
    exact (tangentVector_boxQuaternion Φ p₀ x).trans
      ((boxDeriv_eq_mfderiv h4.mdifferentiableAt x).trans (DFunLike.congr_fun h4.mfderiv x))
  refine injective_tangentVector he (p := F z)
    (h1.trans ((h2 (_, ⟨(y' a).2, (y' a).1⟩)).symm.trans ?_))
  have h3 : F z = ((y z).1, G (ξ (y z), (y z).2)) := hFG.self_of_nhds
  change T (Φ p₀) _ = T (F z) _
  rw [h3]
  rfl

/-- The differential of a moving arc with a frame. -/
private def arcDeriv (y' : ℂ →L[ℝ] ℝ × ℝ) (q : (ℝ × ℝ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ)) :
    ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  (ContinuousLinearMap.inl ℝ ℂ ℂ).comp (q.1.comp (y'.comp (.fst ℝ ℂ ℂ)) + q.2.comp (.snd ℝ ℂ ℂ)) +
    (ContinuousLinearMap.inr ℝ ℂ ℂ).comp
      ((ofRealCLM.comp (.snd ℝ ℝ ℝ) + (ContinuousLinearMap.toSpanSingleton ℝ I).comp
        (.fst ℝ ℝ ℝ)).comp (y'.comp (.fst ℝ ℂ ℂ)))

private theorem continuous_arcDeriv (y' : ℂ →L[ℝ] ℝ × ℝ) : Continuous (arcDeriv y') := by
  unfold arcDeriv
  fun_prop

private theorem arcDeriv_apply (y' : ℂ →L[ℝ] ℝ × ℝ) (q : (ℝ × ℝ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ)) (a b : ℂ) :
    arcDeriv y' q (a, b) = (q.1 (y' a) + q.2 b, ⟨(y' a).2, (y' a).1⟩) := by
  refine Prod.ext (by simp [arcDeriv]) (Complex.ext (by simp [arcDeriv]) (by simp [arcDeriv]))

/-- The derivative of the time and the place in the coordinates of the strip. -/
private def edgeTimeCLM (σ c : ℝ) : ℂ →L[ℝ] ℝ × ℝ := (c • imCLM).prod ((σ * c) • reCLM)

private theorem hasFDerivAt_edgeTime (σ c : ℝ) (z : ℂ) :
    HasFDerivAt (fun z => edgeTime c (edgeCoord σ z)) (edgeTimeCLM σ c) z := by
  have h1 := ((c • imCLM).hasFDerivAt (x := z)).prodMk
    (((σ * c) • reCLM).hasFDerivAt.const_add (-c * (1 / 2 + σ * (1 / 2))) (x := z))
  refine h1.congr_of_eventuallyEq (.of_forall fun z => ?_)
  simp [edgeTime, edgeCoord]
  ring

/-- The surface along a line behind an edge comes to rest. -/
private theorem tendsto_surfaceMap_line {v : ℝ → Y → Fin 3 → ℝ} {K' : ℝ} {U : Set ℂ}
    {F : ℂ → ℝ × Y} {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {A A' C : ℂ → ℂ →L[ℝ] ℂ}
    (hF : IsSurfaceChart he v K' U F E A A' C)
    (hξ : IsGuide σ K κ ℓ η μ d D ν h ξ V) (hσ : σ ^ 2 = 1)
    (hκ : 0 < κ) (hμ : 0 < μ) (hμℓ : μ ≤ ℓ) (hς : ς = 1 ∨ ς = -1) {L : ℝ → ℂ}
    (hL : ∀ t ∈ Ioo (-ℓ) D, Tendsto (fun s => ξ (ς * s, t)) atTop (𝓝 (L t))) {c x t : ℝ}
    (hc : 0 < c) (ht : t ∈ Ioo (-μ) D) (hx : t = -c * (1 / 2 + σ * (1 / 2 - x)))
    (hν : ContinuousAt ν (L t, t)) (hν0 : 0 < (ν (L t, t)).im) {G : ℂ × ℝ → Y}
    {O : Set (ℂ × ℝ)} (hO : IsOpen O) (hG : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ G O)
    (hLO : (L t, t) ∈ O) (hU : ∀ᶠ s in 𝓝 x, ∀ z : ℂ, z.re = s → z ∈ U ∧
      let V₁ (x : ℝ × ℂ × ℝ) : ℂ × ℝ :=
        if x.2.2 ≤ 0 then (0, 1) else (√(turnSq (ν x.2) (V x)))⁻¹ • V x
      let y := edgeTime c (edgeCoord σ z)
      F z = (y.1, G (ξ y, y.2)) ∧ ∀ b, tangentVector e (F z) (E z b) =
        ((0, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) G (ξ y, y.2) (guideFrame σ ν ξ V₁ y b, (0 : ℝ))) :
          ℝ × EuclideanSpace ℝ (Fin 3))) :
    let l : Filter ℂ := comap re (𝓝 x) ⊓ comap (fun z => ς * z.im) atTop
    Tendsto (fun z => (F z).2) l (𝓝 (G (L t, t))) ∧ Tendsto (surfaceMap he F E) l
      (𝓝 ((boxQuaternion he (fun p => (p.2.im, G (p.1, p.2.re))) (L t, t)).comp
        (arcDeriv (edgeTimeCLM σ c)
          (fderiv ℝ (fun x => L x.2) (0, t), unitFrame σ (ν (L t, t), 0, deriv L t))))) := by
  intro l
  let y (z : ℂ) : ℝ × ℝ := edgeTime c (edgeCoord σ z)
  have hre : Tendsto re l (𝓝 x) := tendsto_comap.mono_left inf_le_left
  have him : Tendsto (fun z => ς * z.im) l atTop := tendsto_comap.mono_left inf_le_right
  have hy2 : Tendsto (fun z => (y z).2) l (𝓝 t) := by
    rw [hx]
    exact ((hre.const_sub _).const_mul σ).const_add _ |>.const_mul _
  have hy1 : Tendsto (fun z => ς * (y z).1) l atTop :=
    (him.const_mul_atTop hc).congr fun z => mul_left_comm _ _ _
  have hy : Tendsto y l (comap Prod.snd (𝓝 t) ⊓ comap (fun q => ς * q.1) atTop) :=
    tendsto_inf.2 ⟨tendsto_comap_iff.2 hy2, tendsto_comap_iff.2 hy1⟩
  obtain ⟨h1, h2, h3⟩ := hξ.tendsto_guideFrame hσ hκ hμ hμℓ hς hL ht hν hν0
  replace h1 := (h1.comp hy).prodMk_nhds hy2
  refine ⟨?_, ?_⟩
  · refine ((hG.continuousOn.continuousAt (hO.mem_nhds hLO)).tendsto.comp h1).congr' ?_
    filter_upwards [hre.eventually hU] with z hz
    rw [(hz z rfl).2.1]
    rfl
  let Φ (p : ℂ × ℂ) : ℝ × Y := (p.2.im, G (p.1, p.2.re))
  have h4 : ContinuousAt (boxQuaternion he Φ) (L t, t) := by
    have h5 : Continuous fun p : ℂ × ℂ => (p.1, p.2.re) := by fun_prop
    have h6 : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℝ) ∞ fun p : ℂ × ℂ => (p.1, p.2.re) :=
      (contDiff_fst.prodMk (reCLM.contDiff.comp contDiff_snd)).contMDiff
    have h7 : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ fun p : ℂ × ℂ => p.2.im :=
      (imCLM.contDiff.comp contDiff_snd).contMDiff
    have h8 := h7.contMDiffOn.prodMk (hG.comp h6.contMDiffOn
      (s := (fun p : ℂ × ℂ => (p.1, p.2.re)) ⁻¹' O) fun _ h => h)
    exact (continuousOn_boxQuaternion (he := he) (hO.preimage h5) h8).continuousAt
      ((hO.preimage h5).mem_nhds (by simpa using hLO))
  have h5 : Tendsto (fun z => boxQuaternion he Φ (ξ (y z), (y z).2)) l
      (𝓝 (boxQuaternion he Φ (L t, t))) := h4.tendsto.comp
    (((continuous_fst.tendsto _).comp h1).prodMk_nhds ((continuous_ofReal.tendsto _).comp hy2))
  refine (((continuous_fst.clm_comp continuous_snd).tendsto _).comp (h5.prodMk_nhds
    ((continuous_arcDeriv _).continuousAt.tendsto.comp
      ((h2.comp hy).prodMk_nhds (h3.comp hy))))).congr' ?_
  filter_upwards [hre.eventually (eventually_eventually_nhds.2 hU), h1.eventually (hO.mem_nhds hLO),
    hy2.eventually (isOpen_Ioo.mem_nhds ht)] with z hz hzO hzt
  obtain ⟨hzU, -, hE⟩ := hz.self_of_nhds z rfl
  have h6 := surfaceMap_line hF hzU (hasFDerivAt_edgeTime σ c z)
    ((hξ.contDiffOn_curve.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      ⟨mem_univ _, by linarith [hzt.1], hzt.2⟩)).differentiableAt (by simp))
    ((hG.contMDiffAt (hO.mem_nhds hzO)).mdifferentiableAt (by simp))
    ((continuous_re.continuousAt.eventually hz).mono fun w hw => (hw w rfl).2.1) hE
  refine ContinuousLinearMap.ext fun ⟨a, b⟩ => Eq.trans ?_ (h6 a b).symm
  refine congrArg (boxQuaternion he Φ (ξ (y z), (y z).2)) ?_
  exact arcDeriv_apply _ _ a b

/-- A surface that does not move comes to rest. -/
private theorem tendsto_surfaceMap_steady {v : ℝ → Y → Fin 3 → ℝ} {K' : ℝ} {U : Set ℂ}
    {F : ℂ → ℝ × Y} {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {A A' C : ℂ → ℂ →L[ℝ] ℂ}
    (hF : IsSurfaceChart he v K' U F E A A' C) {c x : ℝ} {p : ℝ → Y} {W : ℝ → ℂ →L[ℝ] ℍ[ℝ]}
    (hU : ∀ᶠ s in 𝓝 x, ∀ z : ℂ, z.re = s → z ∈ U ∧ F z = (c * z.im, p s) ∧ E z = W s) :
    let l : Filter ℂ := comap re (𝓝 x) ⊓ comap (fun z => ς * z.im) atTop
    Tendsto (fun z => (F z).2) l (𝓝 (p x)) ∧ Tendsto (surfaceMap he F E) l
      (𝓝 (surfaceMap he (fun z => (c * z.im, p z.re)) (fun z => W z.re) x)) := by
  intro l
  have hre : Tendsto re l (𝓝 x) := tendsto_comap.mono_left inf_le_left
  have h0 : Tendsto (fun z : ℂ => (z.re : ℂ)) l (𝓝 x) := (continuous_ofReal.tendsto x).comp hre
  have hx : (x : ℂ) ∈ U := (hU.self_of_nhds x (ofReal_re x)).1
  have hp {s : ℝ}
      (hs : ∀ᶠ s in 𝓝 s, ∀ z : ℂ, z.re = s → z ∈ U ∧ F z = (c * z.im, p s) ∧ E z = W s) :
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) p s := by
    have h1 := (hF.contMDiffOn.contMDiffAt (hF.isOpen.mem_nhds
      (hs.self_of_nhds s (ofReal_re s)).1)).mdifferentiableAt (by simp)
    have h2 := h1.snd.comp s (f := fun s : ℝ => (s : ℂ))
      (ofRealCLM.differentiableAt.mdifferentiableAt)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hs] with r hr
    simp [(hr r (ofReal_re r)).2.1]
  let T (p : ℝ × Y) (q : ℍ[ℝ]) : ℝ × EuclideanSpace ℝ (Fin 3) := tangentVector e p q
  have key {s : ℝ} (hs : ∀ᶠ s in 𝓝 s, ∀ z : ℂ, z.re = s → z ∈ U ∧ F z = (c * z.im, p s) ∧ E z = W s)
      {z : ℂ} (hz : z.re = s) (a : ℂ) : T (0, p s) (surfaceMap he F E z (a, 0)) =
        (c * a.im, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) p s a.re) := by
    subst hz
    obtain ⟨h1, h2, -⟩ := hs.self_of_nhds z rfl
    have h3 := ((c • imCLM).hasFDerivAt (x := z)).hasMFDerivAt.prodMk
      ((hp hs).hasMFDerivAt.comp z (f := re) reCLM.hasFDerivAt.hasMFDerivAt)
    have h4 := h3.congr_of_eventuallyEq (f₁ := F) ((continuous_re.continuousAt.eventually hs).mono
      fun w hw => (hw w rfl).2.1)
    have h5 : T (F z) (surfaceMap he F E z (a, 0)) =
        (c * a.im, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) p z.re a.re) :=
      (hF.mfderiv_eq h1 a).symm.trans (DFunLike.congr_fun h4.mfderiv a)
    rw [← h5, h2]
    rfl
  have h1 : ∀ᶠ z in l, surfaceMap he F E z.re = surfaceMap he F E z := by
    filter_upwards [hre.eventually (eventually_eventually_nhds.2 hU)] with z hz
    refine ContinuousLinearMap.ext fun a => ?_
    have h2 (w : ℂ) : surfaceMap he F E w a = surfaceMap he F E w (a.1, 0) + E w a.2 := by
      simp [surfaceMap]
    rw [h2, h2, (hz.self_of_nhds z rfl).2.2, (hz.self_of_nhds _ (ofReal_re _)).2.2]
    exact congrArg (· + _) (injective_tangentVector he (p := (0, p z.re))
      ((key hz (ofReal_re _) a.1).trans (key hz rfl a.1).symm))
  have h2 : surfaceMap he F E x =
      surfaceMap he (fun z => (c * z.im, p z.re)) (fun z => W z.re) x := by
    have h3 : ContinuousAt (fun y : ℂ × ℂ => y.1.re) ((x : ℂ), 0) := by fun_prop
    have h4 : (fun y : ℂ × ℂ => F y.1) =ᶠ[𝓝 ((x : ℂ), 0)] fun y => (c * y.1.im, p y.1.re) :=
      (h3.eventually (p := fun s => ∀ z : ℂ, z.re = s → z ∈ U ∧ F z = (c * z.im, p s) ∧ E z = W s)
        (by simpa using hU)).mono fun y hy => (hy y.1 rfl).2.1
    have h5 : EmbeddedContact.boxDeriv (fun y : ℂ × ℂ => F y.1) ((x : ℂ), 0) =
        EmbeddedContact.boxDeriv (fun y => (c * y.1.im, p y.1.re)) ((x : ℂ), 0) :=
      congrArg₂ (fun f g : ℂ × ℂ →L[ℝ] _ => f.prod g) (h4.fun_comp Prod.fst).fderiv_eq
        (h4.fun_comp Prod.snd).mfderiv_eq
    have h6 (a : ℂ × ℂ) : boxQuaternion he (fun y => F y.1) ((x : ℂ), 0) a =
        boxQuaternion he (fun y => (c * y.1.im, p y.1.re)) ((x : ℂ), 0) a := by
      refine injective_tangentVector he (p := F x) ((tangentVector_boxQuaternion _ _ a).trans
        ((congrArg (fun f => f a) h5).trans ((tangentVector_boxQuaternion (he := he)
          (fun y => (c * y.1.im, p y.1.re)) ((x : ℂ), 0) a).symm.trans ?_)))
      change T _ _ = T (F x) _
      rw [(hU.self_of_nhds x (ofReal_re x)).2.1, ofReal_re]
    refine ContinuousLinearMap.ext fun a => ?_
    simp only [surfaceMap, ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply, h6,
      (hU.self_of_nhds x (ofReal_re x)).2.2, ofReal_re]
  refine ⟨?_, ?_⟩
  · refine ((hp hU).continuousAt.tendsto.comp hre).congr' ?_
    filter_upwards [hre.eventually hU] with z hz
    rw [(hz z rfl).2.1]
    rfl
  · rw [← h2]
    exact ((hF.contDiffOn_surfaceMap.continuousOn.continuousAt
      (hF.isOpen.mem_nhds hx)).tendsto.comp h0).congr' h1

/-- **The surface behind an edge comes to rest**, and its limit depends on the limits `L` of the
lines only. Behind the place `D` it is at the points `q`, with the normal frame `W`. -/
theorem exists_edgeLimit (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hσ : σ ^ 2 = 1) (hμ : 0 < μ) {c : ℝ} (hc : 0 < c)
    {G : ℂ × ℝ → Y} {O : Set (ℂ × ℝ)} (hO : IsOpen O) (hG : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ G O)
    {L : ℝ → ℂ}
    (hL : ∀ t ∈ Ioo (-μ) D, (L t, t) ∈ O ∧ ContinuousAt ν (L t, t) ∧ 0 < (ν (L t, t)).im)
    (q : ℝ → Y) (W : ℝ → ℂ → EuclideanSpace ℝ (Fin 3)) :
    let τ (x : ℝ) : ℝ := -c * (1 / 2 + σ * (1 / 2 - x))
    let P (x : ℝ) : Y := if τ x < D then G (L (τ x), τ x) else q x
    ∃ Θ : ℝ → ℂ × ℂ →L[ℝ] ℍ[ℝ], ∀ {K κ ℓ η d ς : ℝ} {h : ℝ → ℝ} {ξ : ℝ × ℝ → ℂ}
      {V : ℝ × ℂ × ℝ → ℂ × ℝ} (_ : IsGuide σ K κ ℓ η μ d D ν h ξ V) (_ : 0 < κ) (_ : μ ≤ ℓ)
      (_ : ς = 1 ∨ ς = -1) (_ : ∀ t ∈ Ioo (-ℓ) D, Tendsto (fun s => ξ (ς * s, t)) atTop (𝓝 (L t)))
      {v : ℝ → Y → Fin 3 → ℝ} {K' a : ℝ} {U : Set ℂ} {F : ℂ → ℝ × Y} {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]}
      {A A' C : ℂ → ℂ →L[ℝ] ℂ} (_ : IsSurfaceChart he v K' U F E A A' C)
      (_ : ∀ z : ℂ, τ z.re ∈ Ioo (-μ) a → z ∈ U)
      (_ : ∀ z ∈ U, τ z.re ∈ Ioo (-μ) D →
        let V₁ (x : ℝ × ℂ × ℝ) : ℂ × ℝ :=
          if x.2.2 ≤ 0 then (0, 1) else (√(turnSq (ν x.2) (V x)))⁻¹ • V x
        let y := edgeTime c (edgeCoord σ z)
        F z = (y.1, G (ξ y, y.2)) ∧ ∀ b, tangentVector e (F z) (E z b) =
          ((0, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) G (ξ y, y.2) (guideFrame σ ν ξ V₁ y b, (0 : ℝ))) :
            ℝ × EuclideanSpace ℝ (Fin 3)))
      (_ : ∀ z ∈ U, D ≤ τ z.re → F z = (c * z.im, q z.re) ∧
        ∀ b, tangentVector e (F z) (E z b) = ((0, W z.re b) : ℝ × EuclideanSpace ℝ (Fin 3)))
      {x : ℝ}, τ x ∈ Ioo (-μ) a →
      let l : Filter ℂ := comap re (𝓝 x) ⊓ comap (fun z => ς * z.im) atTop
      Tendsto (fun z => (F z).2) l (𝓝 (P x)) ∧ Tendsto (surfaceMap he F E) l (𝓝 (Θ x)) := by
  intro τ P
  have hτ : Continuous τ := by fun_prop
  let p (x : ℝ) : Y := if τ x < D then G (0, τ x) else q x
  let W₁ (x : ℝ) (b : ℂ) : EuclideanSpace ℝ (Fin 3) :=
    if τ x < D then mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) G (0, τ x) (unitFrame σ (ν (0, τ x), 0, 0) b, (0 : ℝ))
    else W x b
  have hT (x : ℝ) : ∃ T : ℂ →L[ℝ] ℍ[ℝ], ∀ S : ℂ →L[ℝ] ℍ[ℝ],
      (∀ b, tangentVector e (0, p x) (S b) = ((0, W₁ x b) : ℝ × EuclideanSpace ℝ (Fin 3))) →
        S = T := by
    by_cases h : ∃ T : ℂ →L[ℝ] ℍ[ℝ],
      ∀ b, tangentVector e (0, p x) (T b) = ((0, W₁ x b) : ℝ × EuclideanSpace ℝ (Fin 3))
    · obtain ⟨T, hT⟩ := h
      exact ⟨T, fun S hS => ContinuousLinearMap.ext fun b =>
        injective_tangentVector he ((hS b).trans (hT b).symm)⟩
    · exact ⟨0, fun S hS => absurd ⟨S, hS⟩ h⟩
  choose T hT using hT
  refine ⟨fun x => if τ x < D then
    (boxQuaternion he (fun p => (p.2.im, G (p.1, p.2.re))) (L (τ x), τ x)).comp
      (arcDeriv (edgeTimeCLM σ c) (fderiv ℝ (fun x => L x.2) (0, τ x),
        unitFrame σ (ν (L (τ x), τ x), 0, deriv L (τ x))))
    else surfaceMap he (fun z => (c * z.im, p z.re)) (fun z => T z.re) x, ?_⟩
  intro K κ ℓ η d ς h ξ V hξ hκ hμℓ hς hξL v K' a U F E A A' C hF hU hline haxis x hx
  have hxU : ∀ᶠ s in 𝓝 x, τ s ∈ Ioo (-μ) a := hτ.continuousAt.eventually (isOpen_Ioo.mem_nhds hx)
  beta_reduce
  simp only [P]
  split_ifs with h1
  · obtain ⟨h2, h3, h4⟩ := hL _ ⟨hx.1, h1⟩
    refine tendsto_surfaceMap_line hF hξ hσ hκ hμ hμℓ hς hξL hc ⟨hx.1, h1⟩ rfl h3 h4 hO hG h2 ?_
    filter_upwards [hxU, hτ.continuousAt.eventually (isOpen_Iio.mem_nhds h1)] with s hs hs' z hz
    subst hz
    exact ⟨hU z hs, hline z (hU z hs) ⟨hs.1, hs'⟩⟩
  · rw [show q x = p x from (if_neg h1).symm]
    refine tendsto_surfaceMap_steady hF ?_
    filter_upwards [hxU, hτ.continuousAt.eventually (isOpen_Ioi.mem_nhds
      (show D - μ < τ x by linarith [not_lt.1 h1]))] with s hs hs' z hz
    subst hz
    have hFE {w : ℂ → EuclideanSpace ℝ (Fin 3)} (h2 : F z = (c * z.im, p z.re))
        (h3 : ∀ b, tangentVector e (F z) (E z b) = ((0, w b) : ℝ × EuclideanSpace ℝ (Fin 3)))
        (h4 : ∀ b, w b = W₁ z.re b) : z ∈ U ∧ F z = (c * z.im, p z.re) ∧ E z = T z.re := by
      refine ⟨hU z hs, h2, hT _ _ fun b => ?_⟩
      rw [← h4, ← h3, h2]
      rfl
    rcases lt_or_ge (τ z.re) D with h2 | h2
    · obtain ⟨h3, h4⟩ := hline z (hU z hs) ⟨hs.1, h2⟩
      set y := edgeTime c (edgeCoord σ z) with hy
      have hy2 : y.2 = τ z.re := rfl
      have h5 : ξ y = 0 := hξ.curve_eq_zero y.1 y.2 ⟨le_of_lt hs', h2⟩
      have h6 : fderiv ℝ ξ y = 0 := by
        have h7 : ξ =ᶠ[𝓝 y] fun _ => 0 := by
          filter_upwards [continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds
            (⟨hs', h2⟩ : y.2 ∈ Ioo (D - μ) D))] with w hw
          exact hξ.curve_eq_zero w.1 w.2 ⟨hw.1.le, hw.2⟩
        rw [h7.fderiv_eq, fderiv_fun_const, Pi.zero_apply]
      have h7 : L (τ z.re) = 0 := by
        refine tendsto_nhds_unique (hξL (τ z.re) ⟨by linarith [hs.1], h2⟩) ?_
        refine tendsto_const_nhds.congr fun s => (hξ.curve_eq_zero _ _ ⟨le_of_lt hs', h2⟩).symm
      obtain ⟨-, -, h8⟩ := hL _ ⟨hs.1, h2⟩
      have h9 := hξ.guideFrame_eq hσ hμ (q := y) ⟨hs.1, h2⟩ (by rwa [h5, ← h7, hy2])
      refine hFE ?_ h4 fun b => ?_
      · rw [h3, h5]
        simp only [p, hy2, if_pos h2]
        rfl
      · refine Eq.trans ?_ (if_pos h2).symm
        rw [h9, h6, h5]
        rfl
    · obtain ⟨h3, h4⟩ := haxis z (hU z hs) h2
      refine hFE ?_ h4 fun b => ?_
      · rw [h3]
        simp only [p, if_neg (not_lt.2 h2)]
      · exact (if_neg (not_lt.2 h2)).symm

end SeibergWitten.HeegaardPlug
