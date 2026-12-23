/-
Framed charts with coordinates at the marks and bump functions.
-/
import Canon.Lemmas.StableMappingClass.Recon.Framed.Chart
import Canon.Lemmas.StableMappingClass.Recon.Framed.Trivialisation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Coordinates at the marks in a framed chart

In a framed chart with fibred charts in which the framing is constant, a framed curve with class
in the chart has at each mark the reading of the fibred chart through its unique isomorphism to a
curve of the chart, divided by the scalar: it sends the vector to one.  A bump function of the
parameters gives the chart a weight on the space of framed curves.

## Main definitions

* `StableMappingClass.Recon.MarkChart g n d`: such a chart.
* `StableMappingClass.Recon.MarkChart.weight`, `StableMappingClass.Recon.MarkChart.reading`.

## Main results

* `StableMappingClass.Recon.MarkChart.hasMFDerivAt_reading`.
* `StableMappingClass.Recon.exists_markChart`: charts with positive weight round every point.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {g n d d' : ℕ}

/-- An isomorphism of framed curves remains one when both are scaled by the same further
scalars. -/
theorem IsFramedIso.rescale {B : BallFamilyData g n d} {B' : BallFamilyData g n d'} {v : Framing B}
    {v' : Framing B'} {b : BallBase d} {b' : BallBase d'} {t s : Fin n → ℂˣ}
    {e : RiemannSurface.Biholomorph (B.curve b).carrier (B'.curve b').carrier}
    (he : IsFramedIso ((v.scale t).framedCurve b) ((v'.scale s).framedCurve b') e)
    (t' : Fin n → ℂˣ) :
    IsFramedIso ((v.scale t').framedCurve b) ((v'.scale (s * (t' / t))).framedCurve b') e := by
  refine ⟨he.1, fun j => ?_⟩
  have h : curveDeriv e.toEquiv ((B.curve b).mark j) ((t j : ℂ) * v.vector b j) =
      (s j : ℂ) * v'.vector b' j := he.2 j
  change curveDeriv e.toEquiv ((B.curve b).mark j) ((t' j : ℂ) * v.vector b j) =
    ((s * (t' / t)) j : ℂ) * v'.vector b' j
  rw [show (t' j : ℂ) * v.vector b j = ((t' j : ℂ) / t j) • ((t j : ℂ) * v.vector b j) by
    rw [smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ (t j).ne_zero], map_smul, h, smul_eq_mul,
    Pi.mul_apply, Pi.div_apply, Units.val_mul, Units.val_div_eq_div_val]
  ring

/-- A framed chart with a fibred chart at every mark in which the framing is constant, and a bump
function of the parameters. -/
structure MarkChart (g n d : ℕ) where
  /-- The family. -/
  family : BallFamilyData g n d
  /-- Its framing. -/
  framing : Framing family
  isHolomorphic : framing.IsHolomorphic
  /-- The parameters and scalars of the chart. -/
  params : Set (BallBase d × (Fin n → ℂˣ))
  isOpen_params : IsOpen params
  isOpenEmbedding : IsOpenEmbedding (params.domRestrict fun q => q.2 • framing.classMap q.1)
  /-- The fibred charts at the marks. -/
  fibred : Fin n → OpenPartialHomeomorph family.total (ℂ × (Fin d → ℂ))
  isFibredChartAt : ∀ j, IsFibredChartAt family (fibred j)
  mark_mem : ∀ j, ∀ q ∈ params, family.incl q.1 ((family.curve q.1).mark j) ∈ (fibred j).source
  vector_eq : ∀ j, ∀ q ∈ params,
    mfderiv 𝓘(ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ)) (fibred j ∘ family.incl q.1) ((family.curve q.1).mark j)
      (framing.vector q.1 j) = ((1 : ℂ), (0 : Fin d → ℂ))
  /-- The bump function. -/
  bump : (Fin d → ℂ) × (Fin n → ℂ) → ℝ
  contDiff_bump : ContDiff ℝ ∞ bump
  bump_nonneg : ∀ p, 0 ≤ bump p
  hasCompactSupport_bump : HasCompactSupport bump
  tsupport_subset : tsupport bump ⊆ framedParams '' params

namespace MarkChart

variable (a : MarkChart g n d)

/-- The class of a parameter with scalars. -/
def classAt (q : BallBase d × (Fin n → ℂˣ)) : FramedModuli g n :=
  q.2 • a.framing.classMap q.1

/-- On the chart the classes differ. -/
theorem injOn_classAt : InjOn a.classAt a.params :=
  injOn_iff_injective.2 a.isOpenEmbedding.injective

/-- The bump function on the space of framed curves, zero off the chart. -/
def weight : FramedModuli g n → ℝ :=
  Function.extend (fun q : a.params => a.classAt q) (fun q => a.bump (framedParams q.1)) 0

/-- The weight at a point of the chart. -/
theorem weight_classAt {q : BallBase d × (Fin n → ℂˣ)} (hq : q ∈ a.params) :
    a.weight (a.classAt q) = a.bump (framedParams q) :=
  (show Injective fun q : a.params => a.classAt q from a.isOpenEmbedding.injective).extend_apply
    _ _ ⟨q, hq⟩

/-- The weight is not negative. -/
theorem weight_nonneg (z : FramedModuli g n) : 0 ≤ a.weight z := by
  by_cases h : ∃ q : a.params, a.classAt q = z
  · obtain ⟨q, rfl⟩ := h
    rw [a.weight_classAt q.2]
    exact a.bump_nonneg _
  · rw [weight, extend_apply' _ _ _ h]
    exact le_rfl

/-- The parameters where the bump function lives. -/
def supportParams : Set (BallBase d × (Fin n → ℂˣ)) :=
  framedParams ⁻¹' tsupport a.bump

/-- They are in the chart. -/
theorem supportParams_subset : a.supportParams ⊆ a.params :=
  (preimage_mono a.tsupport_subset).trans
    (preimage_image_eq _ (isOpenEmbedding_params _ _).injective).subset

/-- They form a compact set. -/
theorem isCompact_supportParams : IsCompact a.supportParams := by
  rw [(isOpenEmbedding_params _ _).isInducing.isCompact_iff, supportParams,
    image_preimage_eq_of_subset (a.tsupport_subset.trans (image_subset_range _ _))]
  exact a.hasCompactSupport_bump

/-- A point of nonzero weight comes from there. -/
theorem exists_of_weight_ne_zero {z : FramedModuli g n} (h : a.weight z ≠ 0) :
    ∃ q ∈ a.supportParams, a.classAt q = z := by
  by_cases hz : ∃ q : a.params, a.classAt q = z
  · obtain ⟨q, rfl⟩ := hz
    rw [a.weight_classAt q.2] at h
    exact ⟨q, subset_tsupport _ h, rfl⟩
  · exact absurd (by rw [weight, extend_apply' _ _ _ hz]; rfl) h

/-- The classes there form a closed set. -/
theorem isClosed_image_supportParams (hn : 0 < n) (hg : 2 < 2 * g + n) :
    IsClosed (a.classAt '' a.supportParams) := by
  have := FramedModuli.t2Space (g := g) hn hg
  exact (a.isCompact_supportParams.image a.framing.continuous_smul_classMap).isClosed

/-- The reading of the fibred chart on a curve of the chart. -/
def readAt (j : Fin n) (q : BallBase d × (Fin n → ℂˣ)) (z : (a.family.curve q.1).carrier) : ℂ :=
  ((a.fibred j (a.family.incl q.1 z)).1 -
    (a.fibred j (a.family.incl q.1 ((a.family.curve q.1).mark j))).1) / q.2 j

/-- The reading on a framed curve, through an isomorphism to a curve of the chart. -/
def reading (X : FramedCurve g n) (j : Fin n) (y : X.curve.carrier) : ℂ :=
  Classical.epsilon fun z : ℂ => ∃ q ∈ a.params, ∃ e,
    IsFramedIso X ((a.framing.scale q.2).framedCurve q.1) e ∧ z = a.readAt j q (e.toEquiv y)

variable {a} {X Y : FramedCurve g n}

/-- The reading is given by any isomorphism to a curve of the chart. -/
theorem reading_eq (hn : 0 < n) (hg : 2 < 2 * g + n) {q : BallBase d × (Fin n → ℂˣ)}
    (hq : q ∈ a.params)
    {e : RiemannSurface.Biholomorph X.curve.carrier (a.family.curve q.1).carrier}
    (he : IsFramedIso X ((a.framing.scale q.2).framedCurve q.1) e) (j : Fin n)
    (y : X.curve.carrier) : a.reading X j y = a.readAt j q (e.toEquiv y) := by
  obtain ⟨q', hq', e', he', h⟩ := Classical.epsilon_spec
    (p := fun z : ℂ => ∃ q ∈ a.params, ∃ e,
      IsFramedIso X ((a.framing.scale q.2).framedCurve q.1) e ∧ z = a.readAt j q (e.toEquiv y))
    ⟨_, q, hq, e, he, rfl⟩
  obtain rfl : q' = q :=
    a.injOn_classAt hq' hq (FramedModuli.mk_eq_mk_iff.2 ⟨_, he'.symm.trans he⟩)
  refine h.trans ?_
  rw [show e'.toEquiv y = e.toEquiv y from he'.unique hn hg he y]

/-- Isomorphisms preserve the reading. -/
theorem reading_iso {e : RiemannSurface.Biholomorph X.curve.carrier Y.curve.carrier}
    (he : IsFramedIso X Y e) (j : Fin n) (y : X.curve.carrier) :
    a.reading Y j (e.toEquiv y) = a.reading X j y := by
  unfold reading
  congr 1
  funext z
  refine propext ⟨fun ⟨q, hq, e', he', h⟩ => ⟨q, hq, biholTrans e e', he.trans he', h⟩,
    fun ⟨q, hq, e', he', h⟩ => ⟨q, hq, biholTrans (biholSymm e) e', he.symm.trans he', ?_⟩⟩
  rw [h]
  exact congrArg (fun x => a.readAt j q (e'.toEquiv x)) (e.toEquiv.symm_apply_apply y).symm

/-- At the mark the reading is zero. -/
theorem reading_mark (hn : 0 < n) (hg : 2 < 2 * g + n) {q : BallBase d × (Fin n → ℂˣ)}
    (hq : q ∈ a.params)
    {e : RiemannSurface.Biholomorph X.curve.carrier (a.family.curve q.1).carrier}
    (he : IsFramedIso X ((a.framing.scale q.2).framedCurve q.1) e) (j : Fin n) :
    a.reading X j (X.curve.mark j) = 0 := by
  have hm : e.toEquiv (X.curve.mark j) = (a.family.curve q.1).mark j := (he.1.2 j).symm
  rw [reading_eq hn hg hq he, hm, readAt]
  exact (congrArg (· / _) (sub_self _)).trans (zero_div _)

/-- **The reading sends the vector to one.** -/
theorem hasMFDerivAt_reading (hn : 0 < n) (hg : 2 < 2 * g + n) {q : BallBase d × (Fin n → ℂˣ)}
    (hq : q ∈ a.params)
    {e : RiemannSurface.Biholomorph X.curve.carrier (a.family.curve q.1).carrier}
    (he : IsFramedIso X ((a.framing.scale q.2).framedCurve q.1) e) (j : Fin n) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (a.reading X j) (X.curve.mark j)
      (ContinuousLinearMap.mul ℝ ℂ (X.vector j)⁻¹) := by
  rw [show a.reading X j = fun y => a.readAt j q (e.toEquiv y) from
    funext fun y => reading_eq hn hg hq he j y]
  set m' := (a.family.curve q.1).mark j
  have hm : e.toEquiv (X.curve.mark j) = m' := (he.1.2 j).symm
  have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ)) (a.fibred j ∘ a.family.incl q.1) m' :=
    (((a.isFibredChartAt j).mdifferentiableOn _ (a.mark_mem j q hq)).mdifferentiableAt
      ((a.fibred j).open_source.mem_nhds (a.mark_mem j q hq))).comp _
        ((a.family.isFibre_incl q.1).1 _)
  let D : ℂ →L[ℂ] ℂ × (Fin d → ℂ) :=
    mfderiv 𝓘(ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ)) (a.fibred j ∘ a.family.incl q.1) m'
  let F : ℂ × (Fin d → ℂ) → ℂ := fun p =>
    (p.1 - (a.fibred j (a.family.incl q.1 m')).1) / (q.2 j : ℂ)
  have hF : ∀ p, HasFDerivAt F
      ((q.2 j : ℂ)⁻¹ • ContinuousLinearMap.fst ℂ ℂ (Fin d → ℂ)) p := fun p => by
    simp only [F, div_eq_inv_mul]
    exact (((ContinuousLinearMap.fst ℂ ℂ (Fin d → ℂ)).hasFDerivAt).sub_const _).const_mul _
  have hlift : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) e.toEquiv (X.curve.mark j)
      (curveDeriv e.toEquiv (X.curve.mark j)) := (e.mdifferentiable_toFun _).hasMFDerivAt
  have hmid : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ)) (a.fibred j ∘ a.family.incl q.1)
      (e.toEquiv (X.curve.mark j)) D := by
    rw [hm]
    exact hd.hasMFDerivAt
  have hG : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) (fun y => a.readAt j q (e.toEquiv y)) (X.curve.mark j)
      ((((q.2 j : ℂ)⁻¹ • ContinuousLinearMap.fst ℂ ℂ (Fin d → ℂ)).comp D).comp
        (curveDeriv e.toEquiv (X.curve.mark j))) :=
    ((hF _).hasMFDerivAt.comp _ hmid).comp (X.curve.mark j) hlift
  obtain ⟨A, hA, hAe⟩ : ∃ A : ℂ →L[ℂ] ℂ,
      HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) (fun y => a.readAt j q (e.toEquiv y)) (X.curve.mark j) A ∧
        A (X.vector j) = 1 := by
    refine ⟨_, hG, ?_⟩
    have h1 : curveDeriv e.toEquiv (X.curve.mark j) (X.vector j) =
        (q.2 j : ℂ) • a.framing.vector q.1 j := he.2 j
    change (q.2 j : ℂ)⁻¹ • (D (curveDeriv e.toEquiv (X.curve.mark j) (X.vector j))).1 = 1
    rw [h1, D.map_smul, show D (a.framing.vector q.1 j) = _ from a.vector_eq j q hq]
    change (q.2 j : ℂ)⁻¹ • ((q.2 j : ℂ) • (1 : ℂ)) = 1
    rw [inv_smul_smul₀ (q.2 j).ne_zero]
  have h := hasMFDerivAt_real hA.mdifferentiableAt hA.mfderiv.symm
  rwa [show A.restrictScalars ℝ = ContinuousLinearMap.mul ℝ ℂ (X.vector j)⁻¹ from
    ContinuousLinearMap.ext fun w => by
      change A w = (X.vector j)⁻¹ * w
      have hs : A ((w / X.vector j) • X.vector j) = (w / X.vector j) • A (X.vector j) :=
        A.map_smul _ _
      rw [smul_eq_mul, div_mul_cancel₀ _ (X.vector_ne j), hAe, smul_eq_mul, mul_one] at hs
      rw [hs, div_eq_inv_mul]] at h

end MarkChart

/-- **Charts with positive weight round every framed curve.** -/
theorem exists_markChart (hn : 0 < n) (hg : 2 < 2 * g + n) (hS : HasRigidSlices g n d)
    (x : FramedModuli g n) :
    ∃ a : MarkChart g n d, ∀ᶠ z in 𝓝 x, 0 < a.weight z := by
  obtain ⟨B, v, -, hv, -, hx, W, hW, hc, hemb⟩ := exists_framedChart hn hg hS x
  choose Φ hΦ hmem hev using fun j => hv j (ballCentre d)
  obtain ⟨O, hO, hOo, hcO⟩ := _root_.eventually_nhds_iff.1
    ((eventually_all.2 fun j => (B.continuous_incl_mark j).continuousAt.eventually_mem
      ((Φ j).open_source.mem_nhds (hmem j))).and (eventually_all.2 hev))
  have hP : IsOpen (W ∩ Prod.fst ⁻¹' O) := hW.inter (hOo.preimage continuous_fst)
  obtain ⟨f, hfs, hfc, hfd, hfr, hf1⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (((isOpenEmbedding_params _ _).isOpenMap _ hP).mem_nhds
      (mem_image_of_mem framedParams
        (⟨hc, hcO⟩ : (ballCentre d, (1 : Fin n → ℂˣ)) ∈ W ∩ Prod.fst ⁻¹' O)))
  set a : MarkChart g n d :=
    { family := B
      framing := v
      isHolomorphic := hv
      params := W ∩ Prod.fst ⁻¹' O
      isOpen_params := hP
      isOpenEmbedding := hemb.comp (IsOpenEmbedding.inclusion inter_subset_left
        (hP.preimage continuous_subtype_val))
      fibred := Φ
      isFibredChartAt := hΦ
      mark_mem := fun j q hq => (hO _ hq.2).1 j
      vector_eq := fun j q hq => (hO _ hq.2).2 j
      bump := f
      contDiff_bump := hfd
      bump_nonneg := fun p => (hfr (mem_range_self p)).1
      hasCompactSupport_bump := hfc
      tsupport_subset := hfs }
  refine ⟨a, ?_⟩
  have hV : IsOpen (a.classAt '' (a.params ∩ framedParams ⁻¹' (f ⁻¹' Ioi 0))) := by
    have h := a.isOpenEmbedding.isOpenMap _
      (((isOpen_Ioi (a := (0 : ℝ))).preimage hfd.continuous).preimage
      ((isOpenEmbedding_params _ _).continuous.comp
        (continuous_subtype_val (p := (· ∈ a.params)))))
    refine (Eq.mp ?_ h)
    congr 1
    ext z
    exact ⟨fun ⟨⟨q, hq⟩, hqf, e⟩ => ⟨q, ⟨hq, hqf⟩, e⟩, fun ⟨q, hq, e⟩ => ⟨⟨q, hq.1⟩, hq.2, e⟩⟩
  filter_upwards [hV.mem_nhds ⟨(ballCentre d, 1), ⟨⟨hc, hcO⟩, show 0 < f _ by
      rw [hf1]; exact one_pos⟩, (one_smul _ _).trans hx⟩] with z hz
  obtain ⟨q, hq, rfl⟩ := hz
  rw [a.weight_classAt hq.1]
  exact hq.2

end StableMappingClass.Recon
