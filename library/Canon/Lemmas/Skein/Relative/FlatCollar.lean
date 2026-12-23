/-
The flat collar of the zero section of a bundle of intervals at a boundary chart of its base.
-/
import Canon.Lemmas.Skein.Relative.EndCollar
import Canon.Lemmas.Skein.HalfPlaneBand
import Canon.Lemmas.Skein.Fibred.ZeroSection
import Canon.Lemmas.Manifold.StrictlyInward

/-!
# The flat collar at a standard end

Let `p : W → F` and `s : F → W` form a smooth bundle of intervals with zero section over a
surface `F` with boundary, and let `χ` be smooth local coordinates of `F` with values in the
closed half-plane.  The *flat collar* is the band `(σ, t) ↦ s (χ⁻¹ (lam σ, t))` of the zero
section: it starts on the arc `t ↦ s (χ⁻¹ (0, t))` over the boundary of `F` and runs into the
interior along the zero section.

## Main definitions

* `Skein.flatCollar s χ lam`: the flat collar, with the depth scaled by `lam`.

## Main results

* `Manifold.IsIBundleWithZeroSection.isChartCollar_flatCollar`: the flat collar, read in a chart
  of `W` containing it, is a collar (`Skein.IsChartCollar`) of every framed point which runs
  along its starting arc: it is smooth, injective and immersed, its points of positive depth
  are interior points of `W`, and it leaves the boundary of `W` strictly inward.
* `Skein.collarMap_extChartAt_flatCollar`: the collar map of this collar is the flat collar.

The strict inwardness is the only point which needs an argument: near a point of the zero
section the total space is parametrised, through a local trivialisation, by the coordinates of
the base and a height, the flat collar is the image of a straight rectangle of the half-plane
at height zero, and a parametrisation with a smooth inverse carries strictly inward vectors to
strictly inward vectors (`Manifold.exists_smul_sub_fderivWithin_of_rightInverse`).
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open HalfPlaneBand (pt pt_val pt_eq_iff pt_mem_boundary_iff contMDiffOn_pt)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {p : W → F} {s : F → W}

/-- The flat collar of the zero section `s` in the local coordinates `χ` of the base, with the
depth scaled by `lam`: the point of depth `σ` and parameter `t` is the point of the zero section
over the point with coordinates `(lam σ, t)`. -/
def flatCollar (s : F → W) (χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)) (lam : ℝ)
    (q : ℝ × ℝ) : W :=
  s (χ.symm (pt (lam * q.1) q.2))

omit [TopologicalSpace W] [ChartedSpace H W] [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- The flat collar starts on the arc of the zero section over the boundary line of the
coordinates. -/
theorem flatCollar_zero (s : F → W) (χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2))
    (lam t : ℝ) : flatCollar s χ lam (0, t) = s (χ.symm (pt 0 t)) := by
  simp [flatCollar]

/-- The scaled depth of a point of the rectangle `[0, 1] × [c, d]`. -/
theorem mul_fst_mem_Icc {lam c d : ℝ} (hlam : 0 < lam) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc c d) : lam * q.1 ∈ Icc 0 lam :=
  ⟨mul_nonneg hlam.le hq.1.1, mul_le_of_le_one_right hlam.le hq.1.2⟩

/-- The flat collar is smooth on the rectangle `[0, 1] × [c, d]` when the rectangle
`[0, lam] × [c, d]` lies in the image of the coordinates. -/
theorem contMDiffOn_flatCollar (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    {χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
    (hχs : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ χ.symm χ.target) {c d lam : ℝ} (hlam : 0 < lam)
    (htarget : ∀ σ ∈ Icc 0 lam, ∀ t ∈ Icc c d, pt σ t ∈ χ.target) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (flatCollar s χ lam) (Icc 0 1 ×ˢ Icc c d) := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun q : ℝ × ℝ => pt (lam * q.1) q.2)
      (Icc 0 1 ×ˢ Icc c d) :=
    contMDiffOn_pt (contDiffOn_const.mul contDiffOn_fst) contDiffOn_snd
      fun q hq => (mul_fst_mem_Icc hlam hq).1
  have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun q : ℝ × ℝ => χ.symm (pt (lam * q.1) q.2))
      (Icc 0 1 ×ˢ Icc c d) :=
    hχs.comp h1 fun q hq => htarget _ (mul_fst_mem_Icc hlam hq) _ hq.2
  exact hps.contMDiff_section.comp_contMDiffOn h2

/-- The points of positive depth of the flat collar are interior points. -/
theorem isInteriorPoint_flatCollar [IsManifold (𝓡∂ 2) ∞ F]
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    {χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
    (hχ : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ χ χ.source)
    (hχs : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ χ.symm χ.target) {lam : ℝ} {q : ℝ × ℝ}
    (hq : 0 < lam * q.1) (ht : pt (lam * q.1) q.2 ∈ χ.target) :
    I.IsInteriorPoint (flatCollar s χ lam q) := by
  refine hps.isInteriorPoint_section ?_
  have hloc : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ χ (χ.symm (pt (lam * q.1) q.2)) :=
    ⟨{ toPartialEquiv := χ.toPartialEquiv
       open_source := χ.open_source
       open_target := χ.open_target
       contMDiffOn_toFun := hχ
       contMDiffOn_invFun := hχs }, χ.map_target ht, fun _ _ => rfl⟩
  rw [hloc.isInteriorPoint_iff (by simp), χ.right_inv ht,
    ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  exact absurd (pt_mem_boundary_iff.1 hb) (not_le.2 hq)

/-- The flat collar is injective on the rectangle `[0, 1] × [c, d]` when the rectangle
`[0, lam] × [c, d]` lies in the image of the coordinates. -/
theorem injOn_flatCollar (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    {χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {c d lam : ℝ} (hlam : 0 < lam)
    (htarget : ∀ σ ∈ Icc 0 lam, ∀ t ∈ Icc c d, pt σ t ∈ χ.target) :
    InjOn (flatCollar s χ lam) (Icc 0 1 ×ˢ Icc c d) := by
  intro q hq q' hq' h
  have h1 : χ.symm (pt (lam * q.1) q.2) = χ.symm (pt (lam * q'.1) q'.2) := by
    have := congrArg p h
    simpa only [flatCollar, hps.proj_section] using this
  have h2 : pt (lam * q.1) q.2 = pt (lam * q'.1) q'.2 :=
    χ.symm.injOn (htarget _ (mul_fst_mem_Icc hlam hq) _ hq.2)
      (htarget _ (mul_fst_mem_Icc hlam hq') _ hq'.2) h1
  obtain ⟨h3, h4⟩ := pt_eq_iff.1 h2
  rw [max_eq_left (mul_fst_mem_Icc hlam hq).1, max_eq_left (mul_fst_mem_Icc hlam hq').1] at h3
  exact Prod.ext (mul_left_cancel₀ hlam.ne' h3) h4

/-- The flat collar, read in a chart of the total space which contains it, is smooth. -/
theorem contDiffOn_extChartAt_flatCollar [IsManifold I ∞ W]
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    {χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
    (hχs : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ χ.symm χ.target) {x₀ : W} {c d lam : ℝ} (hlam : 0 < lam)
    (htarget : ∀ σ ∈ Icc 0 lam, ∀ t ∈ Icc c d, pt σ t ∈ χ.target)
    (hsource : ∀ σ ∈ Icc 0 lam, ∀ t ∈ Icc c d, s (χ.symm (pt σ t)) ∈ (chartAt H x₀).source) :
    ContDiffOn ℝ ∞ (fun q => extChartAt I x₀ (flatCollar s χ lam q)) (Icc 0 1 ×ˢ Icc c d) := by
  have h : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞
      (fun q => extChartAt I x₀ (flatCollar s χ lam q)) (Icc 0 1 ×ˢ Icc c d) :=
    (contMDiffOn_extChartAt (I := I) (x := x₀) (n := ∞)).comp
      (contMDiffOn_flatCollar hps hχs hlam htarget)
      fun q hq => hsource _ (mul_fst_mem_Icc hlam hq) _ hq.2
  exact contMDiffOn_iff_contDiffOn.1 h

/-- The flat collar, read in a chart of the total space which contains it, is immersed: the
coordinates of the base, read along the projection, give back the depth and the parameter. -/
theorem injective_fderivWithin_flatCollar [IsManifold I ∞ W]
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    {χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
    (hχ : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ χ χ.source)
    (hχs : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ χ.symm χ.target) {x₀ : W} {c d lam : ℝ} (hcd : c < d)
    (hlam : 0 < lam) (htarget : ∀ σ ∈ Icc 0 lam, ∀ t ∈ Icc c d, pt σ t ∈ χ.target)
    (hsource : ∀ σ ∈ Icc 0 lam, ∀ t ∈ Icc c d, s (χ.symm (pt σ t)) ∈ (chartAt H x₀).source)
    {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc c d) :
    Function.Injective (fderivWithin ℝ (fun q => extChartAt I x₀ (flatCollar s χ lam q))
      (Icc 0 1 ×ˢ Icc c d) q) := by
  set G : ℝ × ℝ → E := fun q => extChartAt I x₀ (flatCollar s χ lam q) with hG
  set R : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc c d with hR
  have hsrc : ∀ q' ∈ R, flatCollar s χ lam q' ∈ (chartAt H x₀).source := fun q' hq' =>
    hsource _ (mul_fst_mem_Icc hlam hq') _ hq'.2
  have hGd : DifferentiableWithinAt ℝ G R q :=
    (contDiffOn_extChartAt_flatCollar hps hχs hlam htarget hsource q hq).differentiableWithinAt
      (by simp)
  -- the coordinates of the base read along the projection, in the chart
  have hpx : p (flatCollar s χ lam q) = χ.symm (pt (lam * q.1) q.2) := hps.proj_section _
  have hf : ContMDiffAt I (𝓡∂ 2) ∞ (fun x => χ (p x)) (flatCollar s χ lam q) := by
    have h1 : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ χ (p (flatCollar s χ lam q)) :=
      hχ.contMDiffAt (χ.open_source.mem_nhds
        (hpx ▸ χ.map_target (htarget _ (mul_fst_mem_Icc hlam hq) _ hq.2)))
    exact h1.comp _ hps.contMDiff_proj.contMDiffAt
  have hL := ((contMDiffAt_iff_of_mem_source (hsrc q hq)
    (mem_chart_source _ (χ (p (flatCollar s χ lam q))))).1 hf).2
  set L : E → EuclideanSpace ℝ (Fin 2) :=
    extChartAt (𝓡∂ 2) (χ (p (flatCollar s χ lam q))) ∘ (fun x => χ (p x)) ∘
      (extChartAt I x₀).symm with hLdef
  set N : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
    (lam⁻¹ • EuclideanSpace.proj (0 : Fin 2)).prod (EuclideanSpace.proj (1 : Fin 2)) with hN
  have hLd : HasFDerivWithinAt L (fderivWithin ℝ L (range I) (G q)) (range I) (G q) :=
    (hL.differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hK : HasFDerivWithinAt (fun y => N (L y))
      (N.comp (fderivWithin ℝ L (range I) (G q))) (range I) (G q) :=
    N.hasFDerivAt.comp_hasFDerivWithinAt (G q) hLd
  have hmaps : MapsTo G R (range I) := fun q' _ => by
    simp only [hG, extChartAt_coe, Function.comp_apply]
    exact mem_range_self _
  have hcomp : HasFDerivWithinAt ((fun y => N (L y)) ∘ G)
      ((N.comp (fderivWithin ℝ L (range I) (G q))).comp (fderivWithin ℝ G R q)) R q :=
    hK.comp q hGd.hasFDerivWithinAt hmaps
  have hid : ∀ q' ∈ R, N (L (G q')) = q' := by
    intro q' hq'
    have h1 : (extChartAt I x₀).symm (G q') = flatCollar s χ lam q' :=
      (extChartAt I x₀).left_inv (by rw [extChartAt_source]; exact hsrc q' hq')
    have h2 : χ (p (flatCollar s χ lam q')) = pt (lam * q'.1) q'.2 := by
      rw [flatCollar, hps.proj_section]
      exact χ.right_inv (htarget _ (mul_fst_mem_Icc hlam hq') _ hq'.2)
    have h3 : L (G q') = !₂[lam * q'.1, q'.2] := by
      simp only [hLdef, Function.comp_apply, h1, h2, extChartAt_self_apply]
      rw [modelWithCornersEuclideanHalfSpace_toFun, pt_val,
        max_eq_left (mul_fst_mem_Icc hlam hq').1]
    rw [h3]
    refine Prod.ext ?_ ?_
    · simp [hN, hlam.ne']
    · simp [hN]
  have hid' : HasFDerivWithinAt ((fun y => N (L y)) ∘ G) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) R q :=
    (hasFDerivWithinAt_id q R).congr (fun q' hq' => hid q' hq') (hid q hq)
  have hU : UniqueDiffWithinAt ℝ R q :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc hcd) q hq
  have hAB := hU.eq hcomp hid'
  intro v w hvw
  have hv := DFunLike.congr_fun hAB v
  have hw := DFunLike.congr_fun hAB w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv hw
  rw [← hv, ← hw, hvw]

/-- The flat collar, read in a chart of the total space which contains it, leaves the boundary
strictly inward: a positive multiple of its velocity in the depth leads from its starting point
to an interior point of the range of the model. -/
theorem exists_inward_flatCollar [IsManifold I ∞ W] [IsManifold (𝓡∂ 2) ∞ F]
    (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    {χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
    (hχ : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ χ χ.source)
    (hχs : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ χ.symm χ.target) {x₀ : W} {c d lam : ℝ} (hcd : c < d)
    (hlam : 0 < lam) (htarget : ∀ σ ∈ Icc 0 lam, ∀ t ∈ Icc c d, pt σ t ∈ χ.target)
    (hsource : ∀ σ ∈ Icc 0 lam, ∀ t ∈ Icc c d, s (χ.symm (pt σ t)) ∈ (chartAt H x₀).source)
    {t : ℝ} (ht : t ∈ Icc c d) :
    ∃ τ : ℝ, 0 < τ ∧ extChartAt I x₀ (flatCollar s χ lam (0, t)) +
      τ • fderivWithin ℝ (fun q => extChartAt I x₀ (flatCollar s χ lam q))
        (Icc 0 1 ×ˢ Icc c d) (0, t) (1, 0) ∈ interior (range I) := by
  set G : ℝ × ℝ → E := fun q => extChartAt I x₀ (flatCollar s χ lam q) with hG
  set R : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc c d with hR
  have h0R : ((0 : ℝ), t) ∈ R := ⟨⟨le_rfl, zero_le_one⟩, ht⟩
  have hpt : pt 0 t ∈ χ.target := htarget 0 ⟨le_rfl, hlam.le⟩ t ht
  set b : F := χ.symm (pt 0 t) with hb
  obtain ⟨e, hbe, he, hes, hs⟩ := hps b
  -- the zero section in the trivialisation
  have hsec : ∀ y ∈ e.baseSet,
      e.toOpenPartialHomeomorph.symm (y, Fibred.heightLevel 0) = s y := by
    intro y hy
    have hsy : s y ∈ e.source := e.mem_source.2 (by rw [(hs y hy).1]; exact hy)
    have h1 : e (s y) = (y, Fibred.heightLevel 0) := by
      refine Prod.ext ?_ (Subtype.ext ?_)
      · rw [e.coe_fst hsy]
        exact (hs y hy).1
      · rw [(hs y hy).2, Fibred.coe_heightLevel, OpenPartialHomeomorph.univUnitBall_apply_zero]
        norm_num
    rw [← h1]
    exact e.toOpenPartialHomeomorph.left_inv hsy
  -- the parametrisation of the total space by the coordinates of the base and the height
  set Φ : EuclideanHalfSpace 2 × ℝ → W := fun m =>
    e.toOpenPartialHomeomorph.symm (χ.symm m.1, Fibred.heightLevel m.2) with hΦ
  set Ψ : W → EuclideanHalfSpace 2 × ℝ := fun x =>
    (χ (e x).1, Fibred.levelHeight (e x).2) with hΨ
  set m₀ : EuclideanHalfSpace 2 × ℝ := (pt 0 t, 0) with hm₀
  have hΦm₀ : Φ m₀ = s b := hsec b hbe
  have hbt : (b, Fibred.heightLevel 0) ∈ e.target := e.mem_target.2 hbe
  have heΦ : e (Φ m₀) = (b, Fibred.heightLevel 0) := e.toOpenPartialHomeomorph.right_inv hbt
  have hΦsrc : Φ m₀ ∈ e.source := e.toOpenPartialHomeomorph.map_target hbt
  have hbχ : b ∈ χ.source := χ.map_target hpt
  have hΦs : ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) I 1 Φ m₀ := by
    have h1 : ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod (𝓡∂ 1)) ∞
        (Prod.map χ.symm Fibred.heightLevel) m₀ :=
      ContMDiffAt.prodMap (hχs.contMDiffAt (χ.open_target.mem_nhds hpt))
        Fibred.contMDiff_heightLevel.contMDiffAt
    have h2 : ContMDiffAt ((𝓡∂ 2).prod (𝓡∂ 1)) I ∞ e.toOpenPartialHomeomorph.symm
        (Prod.map χ.symm Fibred.heightLevel m₀) :=
      hes.contMDiffAt (e.open_target.mem_nhds hbt)
    exact (h2.comp m₀ h1).of_le (by simp)
  have hΨs : ContMDiffAt I ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 1 Ψ (Φ m₀) := by
    have h1 : ContMDiffAt I ((𝓡∂ 2).prod (𝓡∂ 1)) ∞ e (Φ m₀) :=
      he.contMDiffAt (e.open_source.mem_nhds hΦsrc)
    have h2 : ContMDiffAt ((𝓡∂ 2).prod (𝓡∂ 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (Prod.map χ Fibred.levelHeight) (e (Φ m₀)) := by
      rw [heΦ]
      exact ContMDiffAt.prodMap (hχ.contMDiffAt (χ.open_source.mem_nhds hbχ))
        (Fibred.contMDiffAt_levelHeight 0)
    exact (h2.comp (Φ m₀) h1).of_le (by simp)
  have hΨΦ : Ψ (Φ m₀) = m₀ := by
    change (χ (e (Φ m₀)).1, Fibred.levelHeight (e (Φ m₀)).2) = m₀
    rw [heΦ]
    change (χ b, Fibred.levelHeight (Fibred.heightLevel 0)) = m₀
    rw [Fibred.levelHeight_heightLevel, hb, χ.right_inv hpt]
  have hinv : ∀ᶠ x in 𝓝 (Φ m₀), Φ (Ψ x) = x := by
    have h1 : ∀ᶠ x in 𝓝 (Φ m₀), x ∈ e.source := e.open_source.mem_nhds hΦsrc
    have hcont : ContinuousAt e (Φ m₀) := e.continuousAt hΦsrc
    have h2 : ∀ᶠ x in 𝓝 (Φ m₀), (e x).1 ∈ χ.source :=
      (continuousAt_fst.comp hcont).eventually_mem
        (χ.open_source.mem_nhds (by simp only [Function.comp_apply, heΦ]; exact hbχ))
    have h3 : ∀ᶠ x in 𝓝 (Φ m₀), ((e x).2 : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      (continuous_subtype_val.continuousAt.comp (continuousAt_snd.comp hcont)).eventually_mem
        (isOpen_Ioo.mem_nhds (by
          simp only [Function.comp_apply, heΦ]
          exact Fibred.heightLevel_mem_Ioo 0))
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    simp only [hΦ, hΨ]
    rw [χ.left_inv hx2, Fibred.heightLevel_levelHeight hx3]
    exact e.toOpenPartialHomeomorph.left_inv hx1
  -- the parametrisation carries the inward direction of the half-plane to an inward vector
  have hm₀src : m₀ ∈ (chartAt (ModelProd (EuclideanHalfSpace 2) ℝ) m₀).source :=
    mem_chart_source _ m₀
  have hxsrc : Φ m₀ ∈ (chartAt H x₀).source := by
    rw [hΦm₀]
    exact hsource 0 ⟨le_rfl, hlam.le⟩ t ht
  have hz₀ : extChartAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) m₀ m₀ =
      ((!₂[0, t] : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) := by
    simp [hm₀, chartAt_self_eq, pt_val]
  have hv : ∃ c' : ℝ, 0 < c' ∧ ∃ w ∈ interior (range ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))),
      ((EuclideanSpace.single (0 : Fin 2) lam, (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ) =
        c' • (w - extChartAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) m₀ m₀) := by
    refine ⟨1, one_pos, ((!₂[lam, t] : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)), ?_, ?_⟩
    · rw [ModelWithCorners.range_prod, interior_prod_eq,
        interior_range_modelWithCornersEuclideanHalfSpace]
      simp [hlam]
    · rw [hz₀, one_smul]
      refine Prod.ext ?_ ?_
      · ext i
        fin_cases i <;> simp
      · simp
  obtain ⟨c', hc', w', hw', hkey⟩ := Manifold.exists_smul_sub_fderivWithin_of_rightInverse
    hm₀src hxsrc hΦs hΨs hΨΦ hinv hv
  -- the collar is the parametrisation along a linear map of the rectangle
  set Θ : EuclideanSpace ℝ (Fin 2) × ℝ → E :=
    extChartAt I x₀ ∘ Φ ∘ (extChartAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) m₀).symm with hΘ
  set A₀ : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    (HalfPlaneBand.planeMap (lam • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (ContinuousLinearMap.snd ℝ ℝ ℝ)).prod 0 with hA₀
  have hA₀q : ∀ q : ℝ × ℝ,
      A₀ q = ((!₂[lam * q.1, q.2] : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) := by
    intro q
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i
    · simp [hA₀, HalfPlaneBand.planeMap_apply_zero]
    · simp [hA₀, HalfPlaneBand.planeMap_apply_one]
  have hsymm : ∀ q : ℝ × ℝ, (extChartAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) m₀).symm (A₀ q) =
      (pt (lam * q.1) q.2, 0) := by
    intro q
    rw [hA₀q]
    simp [pt, chartAt_self_eq]
  have hbase : ∀ᶠ q in 𝓝[R] (0, t), χ.symm (pt (lam * q.1) q.2) ∈ e.baseSet := by
    have hc : ContinuousWithinAt (fun q => p (flatCollar s χ lam q)) R (0, t) :=
      hps.contMDiff_proj.continuous.continuousAt.comp_continuousWithinAt
        ((contMDiffOn_flatCollar hps hχs hlam htarget).continuousOn (0, t) h0R)
    have hmem : e.baseSet ∈ 𝓝 (p (flatCollar s χ lam (0, t))) := by
      rw [flatCollar_zero, hps.proj_section]
      exact e.open_baseSet.mem_nhds hbe
    filter_upwards [hc.eventually_mem hmem] with q hq
    simpa only [flatCollar, hps.proj_section] using hq
  have hGΘ : ∀ᶠ q in 𝓝[R] (0, t), G q = Θ (A₀ q) := by
    filter_upwards [hbase] with q hq
    simp only [hG, hΘ, Function.comp_apply, hsymm q, hΦ]
    rw [hsec _ hq]
    rfl
  have hΘd : DifferentiableWithinAt ℝ Θ (range ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)))
      (extChartAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) m₀ m₀) :=
    ((contMDiffAt_iff_of_mem_source hm₀src hxsrc).1 hΦs).2.differentiableWithinAt one_ne_zero
  have hA₀0 : A₀ (0, t) = extChartAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) m₀ m₀ := by
    rw [hA₀q, hz₀]
    simp
  have hmaps : MapsTo A₀ R (range ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) := by
    intro q hq
    rw [hA₀q, ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace]
    refine ⟨?_, by simp⟩
    simpa using (mul_fst_mem_Icc hlam hq).1
  have hcomp : HasFDerivWithinAt (Θ ∘ A₀)
      ((fderivWithin ℝ Θ (range ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)))
        (extChartAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) m₀ m₀)).comp A₀) R (0, t) :=
    HasFDerivWithinAt.comp (0, t) (hA₀0 ▸ hΘd.hasFDerivWithinAt) A₀.hasFDerivWithinAt hmaps
  have hU : UniqueDiffWithinAt ℝ R (0, t) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc hcd) _ h0R
  have hGder : fderivWithin ℝ G R (0, t) =
      (fderivWithin ℝ Θ (range ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)))
        (extChartAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) m₀ m₀)).comp A₀ :=
    (hcomp.congr_of_eventuallyEq hGΘ (hGΘ.self_of_nhdsWithin h0R)).fderivWithin hU
  have h1 : A₀ (1, 0) = (EuclideanSpace.single (0 : Fin 2) lam, (0 : ℝ)) := by
    rw [hA₀q]
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i <;> simp
  refine ⟨c'⁻¹, inv_pos.2 hc', ?_⟩
  rw [hGder, ContinuousLinearMap.comp_apply, h1, hkey, hΦm₀, flatCollar_zero, smul_smul,
    inv_mul_cancel₀ hc'.ne', one_smul, add_sub_cancel]
  exact hw'

/-- **The flat collar at a standard end is a collar.**  Let `p`, `s` be a smooth bundle of
intervals with zero section over a surface with boundary, `χ` smooth local coordinates of the
surface with values in the closed half-plane, and let the piece `[c, d]` of the framed point
`ξ i` run along the zero section over the boundary line of the coordinates:
`ξ i t = s (χ⁻¹ (0, t))`.  If the rectangle `[0, lam] × [c, d]` lies in the image of the
coordinates and the zero section over it lies in the domain of the chart of the total space at
`x₀`, then the flat collar `(σ, t) ↦ s (χ⁻¹ (lam σ, t))`, read in this chart, is a collar of
the piece. -/
theorem _root_.Manifold.IsIBundleWithZeroSection.isChartCollar_flatCollar [IsManifold I ∞ W]
    [IsManifold (𝓡∂ 2) ∞ F] (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    {χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
    (hχ : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ χ χ.source)
    (hχs : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ χ.symm χ.target) {k : ℕ} {ξ : Fin k → ℝ → W}
    {i : Fin k} {x₀ : W} {c d lam : ℝ} (hcd : c < d) (hc : -1 ≤ c) (hd : d ≤ 1)
    (hlam : 0 < lam) (htarget : ∀ σ ∈ Icc 0 lam, ∀ t ∈ Icc c d, pt σ t ∈ χ.target)
    (hsource : ∀ σ ∈ Icc 0 lam, ∀ t ∈ Icc c d, s (χ.symm (pt σ t)) ∈ (chartAt H x₀).source)
    (hξ : ∀ t ∈ Icc c d, ξ i t = s (χ.symm (pt 0 t))) :
    IsChartCollar I ξ i x₀ c d fun q => extChartAt I x₀ (flatCollar s χ lam q) where
  lt := hcd
  le_left := hc
  le_right := hd
  source t ht := by
    rw [hξ t ht]
    exact hsource 0 ⟨le_rfl, hlam.le⟩ t ht
  contDiffOn := contDiffOn_extChartAt_flatCollar hps hχs hlam htarget hsource
  zero t ht := by rw [flatCollar_zero, hξ t ht]
  target q hq := (extChartAt I x₀).map_source (by
    rw [extChartAt_source]
    exact hsource _ (mul_fst_mem_Icc hlam hq) _ hq.2)
  mem_interior q hq := by
    have hq' : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc c d := ⟨⟨hq.1.1.le, hq.1.2⟩, hq.2⟩
    have hint : I.IsInteriorPoint (flatCollar s χ lam q) :=
      isInteriorPoint_flatCollar hps hχ hχs (mul_pos hlam hq.1.1)
        (htarget _ (mul_fst_mem_Icc hlam hq') _ hq.2)
    have hsrc := hsource _ (mul_fst_mem_Icc hlam hq') _ hq.2
    exact OpenPartialHomeomorph.interior_extend_target_subset_interior_range _
      ((I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x₀) hsrc).1
        hint)
  injOn q hq q' hq' h := by
    refine injOn_flatCollar hps hlam htarget hq hq' ((extChartAt I x₀).injOn ?_ ?_ h)
    · rw [extChartAt_source]
      exact hsource _ (mul_fst_mem_Icc hlam hq) _ hq.2
    · rw [extChartAt_source]
      exact hsource _ (mul_fst_mem_Icc hlam hq') _ hq'.2
  immersion _ hq := injective_fderivWithin_flatCollar hps hχ hχs hcd hlam htarget hsource hq
  inward _ ht := exists_inward_flatCollar hps hχ hχs hcd hlam htarget hsource ht

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- The collar map of the flat collar read in a chart is the flat collar. -/
theorem collarMap_extChartAt_flatCollar {χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
    {x₀ : W} {c d lam : ℝ} (hlam : 0 < lam)
    (hsource : ∀ σ ∈ Icc 0 lam, ∀ t ∈ Icc c d, s (χ.symm (pt σ t)) ∈ (chartAt H x₀).source)
    {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc c d) :
    collarMap I x₀ (fun q => extChartAt I x₀ (flatCollar s χ lam q)) q = flatCollar s χ lam q :=
  (extChartAt I x₀).left_inv (by
    rw [extChartAt_source]
    exact hsource _ (mul_fst_mem_Icc hlam hq) _ hq.2)

end Skein
