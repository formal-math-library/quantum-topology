/-
The clocks of the points of a disc are clocks of one-forms on the three-manifold.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.RegularDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageFunctions
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageGradient
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SolvablePages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceParts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UprightChart
import Canon.Lemmas.SeibergWitten.VortexSurface.ClockNormal
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine
import Canon.Lemmas.SeibergWitten.VortexSurface.UprightPoint

/-!
# The clock of a sheet

The mean position of a point of the tuples of a holomorphic disc, over a small rectangle in the
strip, is a clock for the discs near this one. It is the clock of a one-form for the surfaces of the
discs: the form is a multiple of the field in the pages, by a function that is linear in a
coordinate of the pages.

## Main results

* `SeibergWitten.HeegaardPlug.DiscSetting.exists_narrowPoint_eq`: the zeros of the section in the
  pages.
* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_isDualField_clockNormal`: the clock of a sheet.
* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_isDualField`: the form of this clock.
-/

open Complex Filter FloerAnalysis.GenericCurves HeegaardFloer Manifold MeasureTheory Metric
open FurtherProofs.MonopoleKnot Set SeibergWitten.DiscSurface SeibergWitten.LargeField
open SeibergWitten.VortexSurface SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The derivative of a function on `M` along coordinates. -/
private theorem inner_gradient_eq {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y} {G : ℂ × ℂ → ℝ × M}
    {x a : ℂ × ℂ} (hG : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G x) {f : M → ℝ}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (G x).2) {w : ℍ[ℝ]}
    (h : mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G x a = tangentVector e (G x) w)
    {L : ℂ × ℂ →L[ℝ] ℝ} (hL : HasFDerivAt (fun x => f (G x).2) L x) :
    ⟪imQ fun k => frameDeriv e k f (G x).2, w⟫ = L a := by
  have h1 := (hf.hasMFDerivAt.comp x ((hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (G x)).comp x
    hG.hasMFDerivAt)).hasFDerivAt
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (G x).2
  have h2 : L a = A (tangentVector e (G x) w).2 := (DFunLike.congr_fun (hL.unique h1) a).trans
    (congrArg (fun v : ℝ × EuclideanSpace ℝ (Fin 3) => A v.2) h)
  have h3 (r s t : ℝ) (u v w : EuclideanSpace ℝ (Fin 3)) :
      A (r • u + s • v + t • w) = r * A u + s * A v + t * A w := by simp
  refine Eq.trans ?_ ((h3 _ _ _ _ _ _).symm.trans h2.symm)
  simp [Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK, mul_comm]
  rfl

variable [IsManifold (𝓡 3) ∞ M]

/-- The differential of coordinates, in terms of a part of a curve and a frame of the normal
planes. -/
private theorem mfderiv_eq_surfaceMap {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → M → Fin 3 → ℝ}
    {K : ℝ} {U : Set ℂ} {G : ℂ × ℂ → ℝ × M} {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {A A' C : ℂ → ℂ →L[ℝ] ℂ}
    (hF : IsSurfaceChart he v K U (fun z => G (z, 0)) E A A' C) {z : ℂ} (hz : z ∈ U)
    (hG : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (z, 0))
    (hE : ∀ y : ℂ, mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (z, 0) ((0 : ℂ), y) =
      tangentVector e (G (z, 0)) (E z y)) (a : ℂ × ℂ) :
    mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (z, 0) a =
      tangentVector e (G (z, 0)) (surfaceMap he (fun z => G (z, 0)) E z a) := by
  let D : ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (z, 0)
  have h1 : D (a.1, 0) =
      tangentVector e (G (z, 0)) (surfaceMap he (fun z => G (z, 0)) E z (a.1, 0)) := by
    have h1 := hG.hasMFDerivAt.comp z (f := fun z : ℂ => (z, (0 : ℂ)))
      (ContinuousLinearMap.inl ℝ ℂ ℂ).hasFDerivAt.hasMFDerivAt
    exact (DFunLike.congr_fun h1.mfderiv a.1).symm.trans (hF.mfderiv_eq hz a.1)
  have h2 : surfaceMap he (fun z => G (z, 0)) E z a =
      (1 : ℝ) • surfaceMap he (fun z => G (z, 0)) E z (a.1, 0) + (1 : ℝ) • E z a.2 := by
    simp [surfaceMap]
  have h3 : D a = D (a.1, 0) + D (0, a.2) := by
    rw [← map_add]
    simp
  refine h3.trans
    ((congrArg₂ (fun x y : ℝ × EuclideanSpace ℝ (Fin 3) => x + y) h1 (hE a.2)).trans ?_)
  rw [h2, tangentVector_smul_add_smul, one_smul, one_smul]
  rfl

/-- Functions with compact support in another coordinate. -/
private theorem hasCompactSupport_comp_div {f : ℝ → ℝ} (hf : HasCompactSupport f) {l : ℝ}
    (hl : l ≠ 0) : HasCompactSupport fun t => f (t / l) := by
  simp only [div_eq_mul_inv]
  exact hf.comp_homeomorph (Homeomorph.mulRight₀ _ (inv_ne_zero hl))

variable [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M}
  {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)}
  {T L w d : ℝ}

variable {F : PlugField o ι a b c thin T L} {φ : OpenPartialHomeomorph S ℂ} {k : S → ℝ}
  {α β : ℝ → ℝ} {e c' : ℂ} {ε μ r : ℝ} {q : ℂ → SymmetricProductSpace S g} {p : PageFunction c}

/-- The lines of the sheet are in the pages. -/
private theorem exists_forall_mem_Ioo {K : Set S} (hε : ε ∈ Ioc 0 (1 / 4))
    (hc : IsStripClock q K φ c' r α β) : ∃ t₀ > 0, ∀ μ ∈ Ioc 0 t₀, ∀ s ∈ tsupport α,
      ε - μ + (1 - 2 * ε + 2 * μ) * s ∈ Ioo ε (1 - ε) := by
  have hα : IsCompact (tsupport α) := isCompact_Icc.of_isClosed_subset (isClosed_tsupport α)
    (hc.tsupport_subset.trans Ioo_subset_Icc_self)
  obtain ⟨r₁, hr₁, h1⟩ := hα.exists_forall_le' continuousOn_id
    fun x hx => (hc.tsupport_subset hx).1
  obtain ⟨r₂, hr₂, h2⟩ := hα.exists_forall_le' (continuousOn_const.sub continuousOn_id)
    fun x hx => sub_pos.2 (hc.tsupport_subset hx).2
  refine ⟨min (r₁ / 4) (r₂ / 4), by positivity, fun μ ⟨hμ, hμr⟩ s hs => ?_⟩
  have h3 : r₁ ≤ s := h1 s hs
  have h4 : r₂ ≤ 1 - s := h2 s hs
  have h5 : 0 ≤ 1 / 2 - 2 * ε + 2 * μ := by linarith [hε.2]
  have h6 := mul_nonneg h5 (hr₁.le.trans h3)
  have h7 := mul_nonneg h5 (hr₂.le.trans h4)
  obtain ⟨h8, h9⟩ := le_min_iff.1 hμr
  constructor <;> linarith

/-- The function on the pages. -/
private theorem exists_pageFunction [T2Space S] (hε : 0 < ε) (hl : 1 - 2 * ε + 2 * μ ≠ 0)
    (hα : ContDiff ℝ ∞ α)
    (hαμ : ∀ s ∈ tsupport α, ε - μ + (1 - 2 * ε + 2 * μ) * s ∈ Ioo ε (1 - ε))
    (hc : closedBall c' r ⊆ φ.target) (hk : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ k)
    (hks : tsupport k ⊆ φ.symm '' ball c' r \ c.symm '' closedBall 0 1) :
    ∃ p : PageFunction c, (∀ s t, p.1 (s, t) = -((1 - 2 * ε + 2 * μ)⁻¹ ^ 2) *
        α ((2 - t - ε + μ) / (1 - 2 * ε + 2 * μ)) * k s) ∧
      tsupport p.1 ⊆ tsupport k ×ˢ {t | t ∈ Ioo (1 + ε) (2 - ε) ∧
        (2 - t - ε + μ) / (1 - 2 * ε + 2 * μ) ∈ tsupport α} := by
  let f (x : S × ℝ) : ℝ :=
    -((1 - 2 * ε + 2 * μ)⁻¹ ^ 2) * α ((2 - x.2 - ε + μ) / (1 - 2 * ε + 2 * μ)) * k x.1
  let A : Set ℝ := {t | (2 - t - ε + μ) / (1 - 2 * ε + 2 * μ) ∈ tsupport α}
  have h1 {t : ℝ} (ht : t ∈ A) : t ∈ Ioo (1 + ε) (2 - ε) := by
    have h2 := hαμ _ ht
    rw [mul_div_cancel₀ _ hl] at h2
    constructor <;> linarith [h2.1, h2.2]
  have h2 : IsClosed A := (isClosed_tsupport α).preimage (by fun_prop)
  have h3 : IsCompact (tsupport k ×ˢ A) := by
    refine IsCompact.prod (((isCompact_closedBall c' r).image_of_continuousOn
      (φ.continuousOn_symm.mono hc)).of_isClosed_subset (isClosed_tsupport k) (hks.trans
        (sdiff_subset.trans (image_mono ball_subset_closedBall)))) ?_
    exact isCompact_Icc.of_isClosed_subset h2 fun t ht => Ioo_subset_Icc_self (h1 ht)
  have h4 : Function.support f ⊆ tsupport k ×ˢ A := fun x hx => by
    obtain ⟨h4, h5⟩ := mul_ne_zero_iff.1 hx
    exact ⟨subset_tsupport _ h5, subset_tsupport _ (mul_ne_zero_iff.1 h4).2⟩
  have h5 : tsupport f ⊆ tsupport k ×ˢ A := closure_minimal h4 h3.isClosed
  refine ⟨⟨f, ?_, HasCompactSupport.of_support_subset_isCompact h3 h4, fun x hx => ?_⟩,
    fun s t => rfl, fun x hx => ⟨(h5 hx).1, h1 (h5 hx).2, (h5 hx).2⟩⟩
  · have h6 : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun x : S × ℝ =>
        α ((2 - x.2 - ε + μ) / (1 - 2 * ε + 2 * μ)) :=
      ContMDiff.comp (g := fun t => α ((2 - t - ε + μ) / (1 - 2 * ε + 2 * μ)))
        (hα.comp (by fun_prop)).contMDiff contMDiff_snd
    exact (contMDiff_const.mul h6).mul (hk.comp contMDiff_fst)
  · have h6 := h1 (h5 hx).2
    exact ⟨(hks (h5 hx).1).2, by linarith [h6.1], by linarith [h6.2]⟩

omit [ChartedSpace ℂ S] in
/-- The disc about the basepoint is closed. -/
private theorem isClosed_disc [T2Space S] (hc : closedBall 0 2 ⊆ c.target) :
    IsClosed (c.symm '' closedBall (0 : ℂ) 1) :=
  ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (c.continuousOn_symm.mono
    ((closedBall_subset_closedBall one_le_two).trans hc))).isClosed

/-- The point of a tuple in the disc of the coordinates. -/
private theorem sheet_props (hc : IsStripClock q (c.symm '' closedBall 0 1) φ c' r α β) {ζ : ℂ}
    (hζ : ζ ∈ tsupport α ×ℂ tsupport β) :
    let s := φ.symm (c' + coordinate φ c' r (q ζ) + 0)
    (s ∈ φ.source ∧ φ s ∈ ball c' r ∧ s ∉ c.symm '' closedBall 0 1) ∧
      φ s = c' + coordinate φ c' r (q ζ) + 0 ∧ s ∈ points (q ζ) := by
  intro s
  obtain ⟨t, h1, h2, h3, -⟩ := exists_points_eq_cons_coordinate (hc.mem_onePoint ζ hζ.1 hζ.2)
    (p := s) (by rw [← add_zero (c' + _)])
  have h4 : s ∈ points (q ζ) := h1 ▸ Multiset.mem_cons_self _ _
  refine ⟨⟨h2, mem_ball_iff_norm.2 h3, hc.notMem ζ hζ.1 hζ.2 s h4⟩, ?_, h4⟩
  rw [coordinate_eq_of_mem (hc.mem_onePoint ζ hζ.1 hζ.2) h4 h2 h3, add_sub_cancel, add_zero]

variable [RiemannSurface S] [Nonempty S] {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {δ K κ ℓ l a₀ a₁ b₁ t : ℝ} {X : Fin g ⊕ Fin g → ℂ → ℂ}

/-- The zeros of the section in the pages are points of the tuples. -/
theorem DiscSetting.exists_narrowPoint_eq (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X)
    (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t) {s : ℝ} {x : S × ℝ} (hx : x ∈ F.page.source)
    (hx2 : x.2 ∈ Ioo (1 + ε) (2 - ε)) (hs : (s, F.page x) ∈ D.region)
    (h0 : D.σ s (F.page x) = 0) : ∃ ζ : ℂ, x.1 ∈ points (q ζ) ∧
      narrowPoint ε D.μ (ζ, x.1) = (⟨2 - x.2, s + F.height x.1⟩, x.1) := by
  have hw : F.winding (F.page x) ≠ 0 := F.winding_page x hx ▸ exp_ne_zero _
  have h1 := (D.isDiscSection.eq_zero_iff _ (D.region_subset hs) hw).1 h0
  have h2 := D.field.page_notMem D.pos D.page_notMem hx hx2
  have hε := h.mem_Ioc
  obtain (⟨ζ, hζ, p, hp, hpc, h3⟩ | ⟨j, t', ht', h3⟩) | ⟨j, r, hr, h3⟩ := h1
  · have h4 : (p, 2 - ζ.re) ∈ F.page.source := PlugField.mem_page_source_of_mem_Ioo hpc
      ⟨by linarith [hζ.2, hε.1], by linarith [hζ.1, hε.1]⟩
    obtain rfl : (p, 2 - ζ.re) = x := F.page.injOn h4 hx (congrArg Prod.snd h3)
    have h5 : ζ.im - F.height p = s := congrArg Prod.fst h3
    have h6 : ((1 - 2 * ε + 2 * D.μ : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (by linarith [D.pos, hε.2] : 0 < 1 - 2 * ε + 2 * D.μ).ne'
    refine ⟨_, hp, Prod.ext ?_ rfl⟩
    rw [narrowPoint, mul_div_cancel₀ _ h6, add_sub_cancel]
    exact Complex.ext (sub_sub_cancel _ _).symm (by linarith)
  · exact (h2 j (.inr ⟨_, ⟨(D.isDiscSection.isGuided.curve_mem j D.pos s ht').2, ht'.1⟩,
      h3⟩)).elim
  · have h4 : ‖spacePoint (r, 0)‖ < D.size := by
      have h5 := H.strictMono_radius (show 0 < d + 1 by linarith [h.two_lt])
      rw [D.isRaised.radius_eq] at hr
      refine lt_of_le_of_lt ?_ (show H.radius 0 < D.size by linarith [D.radius_le])
      rw [← sq_le_sq₀ (norm_nonneg _) (hr.1.trans hr.2), norm_spacePoint_sq]
      simpa using pow_le_pow_left₀ hr.1 hr.2 2
    exact (h2 j (.inl (h3.subst (motive := (· ∈ (D.field.handle j).target))
      ((D.field.handle j).map_source ((D.field.isScaled j).source_eq ▸
        mem_ball_zero_iff.2 h4))))).elim

/-- The zeros of the section in the support of the clock are in the sheet. -/
private theorem exists_mem_rectangle (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X)
    (hc : IsStripClock q (c.symm '' closedBall 0 1) φ c' r α β)
    (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t) {x : S × ℝ} (hx : x ∈ F.page.source)
    (hxφ : x.1 ∈ φ.source ∧ φ x.1 ∈ ball c' r ∧ x.1 ∉ c.symm '' closedBall 0 1)
    (hx2 : x.2 ∈ Ioo (1 + ε) (2 - ε)) {s : ℝ} (hs : (s, F.page x) ∈ D.region)
    (h0 : D.σ s (F.page x) = 0)
    (hα : (2 - x.2 - ε + D.μ) / (1 - 2 * ε + 2 * D.μ) ∈ tsupport α)
    (hβ : s / (1 - 2 * ε + 2 * D.μ) ∈ tsupport β) : ∃ ζ ∈ tsupport α ×ℂ tsupport β,
      F.pageMap (narrowPoint ε D.μ (ζ, φ.symm (c' + coordinate φ c' r (q ζ) + 0))) =
        (s, F.page x) := by
  obtain ⟨ζ, h1, h2⟩ := D.exists_narrowPoint_eq h hx hx2 hs h0
  have hl : 1 - 2 * ε + 2 * D.μ ≠ 0 :=
    (by linarith [D.pos, h.mem_Ioc.2] : 0 < 1 - 2 * ε + 2 * D.μ).ne'
  have h3 : ε - D.μ + (1 - 2 * ε + 2 * D.μ) * ζ.re = 2 - x.2 := by
    simpa [narrowPoint] using congrArg (fun x : ℂ × S => x.1.re) h2
  have h4 : (1 - 2 * ε + 2 * D.μ) * ζ.im = s := by
    simpa [narrowPoint, F.height_eq_zero _ hxφ.2.2] using congrArg (fun x : ℂ × S => x.1.im) h2
  have h5 : ζ ∈ tsupport α ×ℂ tsupport β := by
    rw [← h3, sub_add, add_sub_cancel_left, mul_div_cancel_left₀ _ hl] at hα
    rw [← h4, mul_div_cancel_left₀ _ hl] at hβ
    exact ⟨hα, hβ⟩
  refine ⟨ζ, h5, ?_⟩
  rw [coordinate_eq_of_mem (hc.mem_onePoint ζ h5.1 h5.2) h1 hxφ.1 (mem_ball_iff_norm.1 hxφ.2.1),
    add_sub_cancel, add_zero, φ.left_inv hxφ.1, h2]
  refine Prod.ext (add_sub_cancel_right _ _) (congrArg F.page (Prod.ext rfl (sub_sub_cancel _ _)))

/-- The map to the three-manifold near a point of the sheet. -/
private theorem eventually_sheet (hD : IsPlugDiagram a b c T)
    (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X)
    (hc : IsStripClock q (c.symm '' closedBall 0 1) φ c' r α β) {ζ : ℂ}
    (hζ : ζ ∈ tsupport α ×ℂ tsupport β)
    (hζμ : ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε)) {s : ℂ × ℂ → S}
    (hs : s = fun x => φ.symm (c' + coordinate φ c' r (q x.1) + x.2)) {G : ℂ × ℂ → ℝ × M}
    (hG₁ : G = fun x => F.pageMap (narrowPoint ε μ (x.1, s x))) :
    MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (ζ, 0) ∧ ContinuousAt s (ζ, 0) ∧
      ∀ᶠ x in 𝓝 (ζ, (0 : ℂ)), (G x).1 = (1 - 2 * ε + 2 * μ) * x.1.im ∧ (G x).2 ∈ F.page.target ∧
        F.page.symm (G x).2 = (s x, 2 - (ε - μ + (1 - 2 * ε + 2 * μ) * x.1.re)) ∧
        φ (s x) = c' + coordinate φ c' r (q x.1) + x.2 := by
  subst hs hG₁
  have hJ := isClosed_disc hD.closedBall_subset
  obtain ⟨⟨-, h1, h2⟩, h3, -⟩ := sheet_props hc hζ
  have hG := isSheetChart_of_contMDiffAt h.contMDiffAt hc.mem_maximalAtlas hc.closedBall_subset
  have h4 : (ζ, (0 : ℂ)) ∈ {x : ℂ × ℂ | x.1 ∈ verticalStrip 0 1 ∧ q x.1 ∈ onePoint φ c' r g ∧
      c' + coordinate φ c' r (q x.1) + x.2 ∈ ball c' r} :=
    ⟨hc.tsupport_subset hζ.1, hc.mem_onePoint ζ hζ.1 hζ.2, h3 ▸ h1⟩
  have h5 := hG.contMDiffOn.contMDiffAt (hG.isOpen.mem_nhds h4)
  have h6 (s' : S) (hs : s' ∉ c.symm '' closedBall 0 1) : s' ≠ c.symm 0 :=
    fun h0 => hs ⟨0, by simp, h0.symm⟩
  refine ⟨?_, h5.continuousAt.snd, ?_⟩
  · exact ((F.contMDiffAt_pageMap_narrowPoint h.mem_Ioc (x := (ζ, _)) ⟨hζμ, h6 _ h2⟩
      fun x hx hx2 => (h.isProductAt x hx hx2).1).comp (ζ, (0 : ℂ)) h5).mdifferentiableAt (by simp)
  · have h7 : ContinuousAt (fun x : ℂ × ℂ => ε - μ + (1 - 2 * ε + 2 * μ) * x.1.re) (ζ, 0) := by
      fun_prop
    filter_upwards [hG.isOpen.mem_nhds h4, h5.continuousAt.snd.eventually_mem
      (hJ.isOpen_compl.mem_nhds h2), h7.eventually_mem (isOpen_Ioo.mem_nhds hζμ)] with x h8 h9 h10
    obtain ⟨h11, -⟩ := F.mem_source_narrowPoint h.mem_Ioc (x := (x.1, _)) ⟨h10, h6 _ h9⟩
    refine ⟨?_, F.page.map_source h11, ?_,
      φ.right_inv (hc.closedBall_subset (ball_subset_closedBall h8.2.2))⟩
    · refine (congrArg (_ - ·) (F.height_eq_zero _ h9)).trans ?_
      simp [narrowPoint]
    · refine (F.page.left_inv h11).trans (Prod.ext rfl ?_)
      simp [narrowPoint]

variable [T2Space M] [CompactSpace M]

/-- The function of the clock and the derivative of its form at a point of the sheet, in a frame
that is the one of the plug near this point. -/
private theorem clock_props (hD : IsPlugDiagram a b c T)
    (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X)
    (hc : IsStripClock q (c.symm '' closedBall 0 1) φ c' r α β) (hμ : 0 < μ) {ζ : ℂ}
    (hζ : ζ ∈ tsupport α ×ℂ tsupport β)
    (hζμ : ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε)) {G : ℂ × ℂ → ℝ × M}
    (hG : G = fun x => F.pageMap (narrowPoint ε μ
      (x.1, φ.symm (c' + coordinate φ c' r (q x.1) + x.2))))
    (hp : ∀ s t, p.1 (s, t) = -((1 - 2 * ε + 2 * μ)⁻¹ ^ 2) *
      α ((2 - t - ε + μ) / (1 - 2 * ε + 2 * μ)) * k s)
    (hk : ∀ᶠ s in 𝓝 (φ.symm (c' + coordinate φ c' r (q ζ))), k s = ⟪e, φ s⟫)
    {f : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (hfF : ∀ᶠ y in 𝓝 (G (ζ, 0)).2, ∀ k, f k y = F.frame k y) {N : ℂ × ℂ → ℍ[ℝ]}
    (hN : ∀ a, mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (ζ, 0) a =
      tangentVector f (G (ζ, 0)) (N a)) :
    let y := (G (ζ, 0)).2
    let A (k : Fin 3) : ℝ := frameDeriv f k (F.page.target.indicator (p.1 ∘ F.page.symm)) y
    (G (ζ, 0)).1 = (1 - 2 * ε + 2 * μ) * ζ.im ∧ F.field y ⬝ᵥ F.field y = 1 ∧
      (∀ a, (N a).re = (1 - 2 * ε + 2 * μ) * a.1.im) ∧
      (∀ a, ⟪imQ (F.field y), N a⟫ = -((1 - 2 * ε + 2 * μ) * a.1.re)) ∧
      (∀ b, ⟪imQ A, N (0, b)⟫ = -((1 - 2 * ε + 2 * μ)⁻¹ ^ 2) * (α ζ.re * ⟪e, b⟫)) ∧
      (fun k => frameCurl he (fun i y => F.pageField p y i) k y) = A ⨯₃ F.field y := by
  obtain ⟨hGd, hGs, hGe⟩ := eventually_sheet hD h hc hζ hζμ rfl hG
  have hl : 1 - 2 * ε + 2 * μ ≠ 0 := (by linarith [h.mem_Ioc.2] : 0 < 1 - 2 * ε + 2 * μ).ne'
  obtain ⟨ht, hy, hys, hφs⟩ := hGe.self_of_nhds
  intro y A
  set x := F.page.symm y with hxy
  have hx : x ∈ F.page.source := F.page.map_target hy
  have hxy' : F.page x = y := F.page.right_inv hy
  have hx2 : x.2 ∈ Ioo (1 + ε) (2 - ε) := by
    rw [hys]
    constructor <;> linarith [hζμ.1, hζμ.2]
  have hF := h.isProductAt x hx hx2
  have hh : F.height =ᶠ[𝓝 x.1] fun _ => 0 := by
    rw [hys]
    filter_upwards [(isClosed_disc hD.closedBall_subset).isOpen_compl.mem_nhds
      (sheet_props hc hζ).1.2.2] with p hp using F.height_eq_zero p hp
  have hf := (F.contMDiff_indicator p).mdifferentiable (by simp) y
  refine ⟨ht, hxy' ▸ hF.2, fun a => ?_, fun a => ?_, fun b => ?_, ?_⟩
  · have h2 : HasFDerivAt (fun x => (G x).1) ((1 - 2 * ε + 2 * μ) • imCLM.comp (.fst ℝ ℂ ℂ))
        (ζ, 0) := ((imCLM.hasFDerivAt.comp _ hasFDerivAt_fst).const_smul _).congr_of_eventuallyEq
      (hGe.mono fun x hx => hx.1)
    have h3 := ((hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (G (ζ, 0))).comp _
      hGd.hasMFDerivAt).hasFDerivAt
    exact (congrArg Prod.fst (hN a)).symm.trans (DFunLike.congr_fun (h2.unique h3) a).symm
  · have h3 : HasFDerivAt (fun x => (F.page.symm (G x).2).2)
        (-((1 - 2 * ε + 2 * μ) • reCLM.comp (.fst ℝ ℂ ℂ))) (ζ, 0) :=
      ((((reCLM.hasFDerivAt.comp _ hasFDerivAt_fst).const_smul _).const_add _).const_sub
        2).congr_of_eventuallyEq (hGe.mono fun x hx => congrArg Prod.snd hx.2.2.1)
    have h4 (k : Fin 3) : F.field y k = frameDeriv f k (fun y => (F.page.symm y).2) y := by
      have h5 := F.field_eq_frameDeriv hx hF.1 hF.2 hh k
      rw [hxy'] at h5
      rw [h5, frameDeriv, frameDeriv, hfF.self_of_nhds]
    rw [funext h4]
    have h6 := (F.isSmoothChart_page.contMDiffOn_symm.contMDiffAt
      (F.page.open_target.mem_nhds hy)).snd.mdifferentiableAt (by simp)
    exact (inner_gradient_eq hGd h6 (hN a) h3).trans (by simp)
  · have h3 := (hf.hasMFDerivAt.comp _ ((hasMFDerivAt_snd
      (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (G (ζ, 0))).comp _ hGd.hasMFDerivAt)).hasFDerivAt
    refine (inner_gradient_eq hGd hf (hN (0, b)) h3).trans ?_
    have h4 := h3.comp (0 : ℂ) (hasFDerivAt_prodMk_right ζ (0 : ℂ))
    have h5 := (((innerSL ℝ e).hasFDerivAt.comp (0 : ℂ) ((hasFDerivAt_id (0 : ℂ)).const_add
      (c' + coordinate φ c' r (q ζ)))).const_mul (α ζ.re)).const_mul
        (-((1 - 2 * ε + 2 * μ)⁻¹ ^ 2))
    have h6 : Tendsto (fun w : ℂ => (ζ, w)) (𝓝 0) (𝓝 (ζ, 0)) :=
      (Continuous.prodMk_right ζ).tendsto 0
    refine (DFunLike.congr_fun (h4.unique (h5.congr_of_eventuallyEq ?_)) b).trans (by simp)
    rw [← add_zero (c' + coordinate φ c' r (q ζ))] at hk
    filter_upwards [h6.eventually hGe, h6.eventually (hGs.eventually hk)] with w h7 h8
    simp only [Function.comp_apply, indicator_of_mem h7.2.1, h7.2.2.1, hp, h8, h7.2.2.2]
    rw [show 2 - (2 - (ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re)) - ε + μ = (1 - 2 * ε + 2 * μ) * ζ.re by
      ring, mul_div_cancel_left₀ _ hl, mul_assoc]
    rfl
  · have h6 := F.frameCurl_smul_field he hx ?_ hh (hxy' ▸ hfF) (hxy' ▸ hf)
    · rwa [hxy'] at h6
    · filter_upwards [F.page.open_source.mem_nhds hx, continuous_snd.continuousAt.eventually_mem
        (isOpen_Ioo.mem_nhds hx2)] with x h7 h8 using h.isProductAt x h7 h8

/-- **The clock of a sheet** at a point of the sheet. -/
private theorem mul_inner_clockNormal (hD : IsPlugDiagram a b c T)
    (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X)
    (hc : IsStripClock q (c.symm '' closedBall 0 1) φ c' r α β)
    (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t) {ζ : ℂ} (hζ : ζ ∈ tsupport α ×ℂ tsupport β)
    (hζμ : ε - D.μ + (1 - 2 * ε + 2 * D.μ) * ζ.re ∈ Ioo ε (1 - ε)) {G : ℂ × ℂ → ℝ × M}
    (hG : G = fun x => F.pageMap (narrowPoint ε D.μ
      (x.1, φ.symm (c' + coordinate φ c' r (q x.1) + x.2))))
    (hp : ∀ s t, p.1 (s, t) = -((1 - 2 * ε + 2 * D.μ)⁻¹ ^ 2) *
      α ((2 - t - ε + D.μ) / (1 - 2 * ε + 2 * D.μ)) * k s)
    (hk : ∀ᶠ s in 𝓝 (φ.symm (c' + coordinate φ c' r (q ζ))), k s = ⟪e, φ s⟫) {K₁ : ℝ} {U : Set ℂ}
    {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {A A' C : ℂ → ℂ →L[ℝ] ℂ}
    (hF : IsSurfaceChart D.field.isFrame D.v K₁ U (fun z => G (z, 0)) E A A' C) (hζU : ζ ∈ U)
    (hE : ∀ y : ℂ, mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (ζ, 0) ((0 : ℂ), y) =
      tangentVector D.field.frame (G (ζ, 0)) (E ζ y))
    (h0 : ∀ z ∈ U, G (z, 0) ∈ interior D.domain ∧ D.σ (G (z, 0)).1 (G (z, 0)).2 = 0)
    (hv : ∀ᶠ x in 𝓝 (G (ζ, 0)),
      D.v x.1 x.2 = F.field x.2 ∧ ∀ k, D.field.frame k x.2 = F.frame k x.2) (b : ℂ) :
    let M₁ := surfaceMap D.field.isFrame (fun z => G (z, 0)) E ζ
    √(‖M₁ (1, 0)‖ ^ 2 * ‖M₁ (I, 0)‖ ^ 2 - ⟪M₁ (1, 0), M₁ (I, 0)⟫ ^ 2) *
      ⟪clockNormal D.field.isFrame D.u D.v D.σ (fun t => β (t / (1 - 2 * ε + 2 * D.μ)))
        (F.pageField p) (G (ζ, 0)).1 (G (ζ, 0)).2,
        derivMap D.field.frame D.σ (G (ζ, 0)) (E ζ b)⟫ = ⟪(α ζ.re * β ζ.im) • e, b⟫ := by
  intro M₁
  have hS := D.isDiscSection.isCurveSetting
  have hn := contMDiff_direction D.field.isFrame D.u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : M) := dotProduct_direction_self D.field.isFrame D.u (hS.field_ne_zero y)
  have hl : 1 - 2 * ε + 2 * D.μ ≠ 0 :=
    (by linarith [D.pos, h.mem_Ioc.2] : 0 < 1 - 2 * ε + 2 * D.μ).ne'
  obtain ⟨ht, -, h1, h2, h3, h5⟩ := clock_props hD h hc D.pos hζ hζμ hG hp hk D.field.isFrame
    ((((Continuous.prodMk_right (G (ζ, 0)).1).tendsto (G (ζ, 0)).2).eventually hv).mono
      fun _ h => h.2) (mfderiv_eq_surfaceMap hF hζU (eventually_sheet hD h hc hζ hζμ rfl hG).1 hE)
  rw [← hv.self_of_nhds.1] at h2 h5
  have h4 := (hF.isCurvePoint hS.contMDiff_field hS.field_ne_zero hS.contMDiff hS.dotProduct_self
    hS.isNormalSection h0 hζU).sqrt_mul_inner_cross hl h1 h2 (fun k => frameDeriv D.field.frame k
      (F.page.target.indicator (p.1 ∘ F.page.symm)) (G (ζ, 0)).2) b
  have h6 : E ζ b = M₁ (0, b) := by simp [M₁, surfaceMap, Prod.mk_zero_zero]
  rw [hS.isNormalSection.clockNormal_eq (interior_subset (h0 ζ hζU).1) (h0 ζ hζU).2 hn hn1
    hS.contMDiff hS.dotProduct_self, h5, h6, inner_neg_left, real_inner_smul_left, mul_neg,
    mul_left_comm, h4, h3, ht, mul_div_cancel_left₀ _ hl, real_inner_smul_left]
  field_simp

/-- The derivative of the clock is not zero. -/
private theorem clockField_ne_zero (hD : IsPlugDiagram a b c T)
    (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X)
    (hc : IsStripClock q (c.symm '' closedBall 0 1) φ c' r α β) (hμ : 0 < μ) {ζ : ℂ}
    (hζ : (α ζ.re * β ζ.im) • e ≠ 0) (hζμ : ε - μ + (1 - 2 * ε + 2 * μ) * ζ.re ∈ Ioo ε (1 - ε))
    (hp : ∀ s t, p.1 (s, t) = -((1 - 2 * ε + 2 * μ)⁻¹ ^ 2) *
      α ((2 - t - ε + μ) / (1 - 2 * ε + 2 * μ)) * k s)
    (hk : ∀ᶠ s in 𝓝 (φ.symm (c' + coordinate φ c' r (q ζ))), k s = ⟪e, φ s⟫)
    {f : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (hfF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      ∀ k, f k (F.page x) = F.frame k (F.page x)) :
    clockField he (fun t => β (t / (1 - 2 * ε + 2 * μ))) (F.pageField p) ≠ 0 := by
  obtain ⟨⟨hα, hβ⟩, he0⟩ := (smul_ne_zero_iff.1 hζ).imp_left mul_ne_zero_iff.1
  have hζ' : ζ ∈ tsupport α ×ℂ tsupport β := ⟨subset_tsupport _ hα, subset_tsupport _ hβ⟩
  have hl : 1 - 2 * ε + 2 * μ ≠ 0 := (by linarith [h.mem_Ioc.2] : 0 < 1 - 2 * ε + 2 * μ).ne'
  let G (x : ℂ × ℂ) : ℝ × M :=
    F.pageMap (narrowPoint ε μ (x.1, φ.symm (c' + coordinate φ c' r (q x.1) + x.2)))
  obtain ⟨hGd, -, hGe⟩ := eventually_sheet hD h hc hζ' hζμ rfl (rfl : G = _)
  obtain ⟨-, hy, hys, -⟩ := hGe.self_of_nhds
  have hx2 : (F.page.symm (G (ζ, 0)).2).2 ∈ Ioo (1 + ε) (2 - ε) := by
    rw [hys]
    constructor <;> linarith [hζμ.1, hζμ.2]
  have hff : ∀ᶠ y in 𝓝 (G (ζ, 0)).2, ∀ k, f k y = F.frame k y := by
    filter_upwards [(F.page.isOpen_image_source_inter (isOpen_Ioo.preimage continuous_snd)).mem_nhds
      ⟨_, ⟨F.page.map_target hy, hx2⟩, F.page.right_inv hy⟩]
    rintro _ ⟨x, hx, rfl⟩ k
    exact hfF x hx.1 hx.2 k
  obtain ⟨ht, hv, -, h2, h3, h5⟩ := clock_props hD h hc hμ hζ' hζμ (rfl : G = _) hp hk he hff
    (N := boxQuaternion he G (ζ, 0)) fun a =>
      (boxDeriv_eq_mfderiv hGd _).symm.trans (VortexPosition.tangentVector_boxQuaternion _ _ _).symm
  intro h0
  have h6 := congrArg (fun p : SpinorPair => p.fst)
    (congrFun (congrFun h0 (G (ζ, 0)).1) (G (ζ, 0)).2)
  simp only [clockField, h5, ht, mul_div_cancel_left₀ _ hl] at h6
  have h7 := (smul_eq_zero_iff_right (mul_ne_zero two_ne_zero hβ)).1 h6
  have h8 := VortexSurface.imQ_mul_imQ_cross hv fun k =>
    frameDeriv f k (F.page.target.indicator (p.1 ∘ F.page.symm)) (G (ζ, 0)).2
  have h9 := h3 e
  rw [h7, mul_zero, eq_comm, sub_eq_zero] at h8
  rw [h8, real_inner_smul_left, h2, zero_re, mul_zero, neg_zero, mul_zero, eq_comm,
    real_inner_self_eq_norm_sq] at h9
  exact (mul_ne_zero (neg_ne_zero.2 (pow_ne_zero 2 (inv_ne_zero hl)))
    (mul_ne_zero hα (pow_ne_zero 2 (norm_ne_zero_iff.2 he0)))) h9

/-- **The clock of a sheet** is the clock of a weight and a function on the pages, for all surfaces
of a disc whose section is normal where this clock is not zero. Its normal field is a velocity
across the sheet. -/
theorem IsDiscPlan.exists_isDualField_clockNormal [MeasurableSpace M] [BorelSpace M]
    (hD : IsPlugDiagram a b c T) (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X)
    (C : StripClock q (c.symm '' closedBall 0 1)) :
    ∃ t₀ > 0, ∀ (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t₀) {p : PageFunction c},
      (∀ s t, p.1 (s, t) = -((1 - 2 * ε + 2 * D.μ)⁻¹ ^ 2) *
        C.re ((2 - t - ε + D.μ) / (1 - 2 * ε + 2 * D.μ)) * C.weight s) →
      let s := clockNormal D.field.isFrame D.u D.v D.σ
        (fun t => C.im (t / (1 - 2 * ε + 2 * D.μ))) (F.pageField p)
      let G₀ (x : ℂ × ℂ) : ℂ × S :=
        (x.1, C.chart.symm (C.center + coordinate C.chart C.center C.radius (q x.1) + x.2))
      let G (x : ℂ × ℂ) : ℝ × M := F.pageMap (narrowPoint ε D.μ (G₀ x))
      (∀ t y, D.σ t y = 0 → s t y ≠ 0 → (t, y) ∈ interior D.domain) →
        D.IsDualField G₀ (fun ζ => (C.re ζ.re * C.im ζ.im) • C.direction) 0 s ∧
        ∀ t y, D.σ t y = 0 → s t y ≠ 0 → ∃ ζ ∈ tsupport C.re ×ℂ tsupport C.im, G (ζ, 0) = (t, y) ∧
          ∃ (b : ℂ) (w : ℍ[ℝ]), s t y = derivMap D.field.frame D.σ (G (ζ, 0)) w ∧
            mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (ζ, 0) ((0 : ℂ), b) =
              tangentVector D.field.frame (G (ζ, 0)) w := by
  have hε := h.mem_Ioc
  have hc := C.isStripClock
  have hR : IsCompact (tsupport C.re ×ℂ tsupport C.im) := (isCompact_Icc.of_isClosed_subset
    (isClosed_tsupport _) (hc.tsupport_subset.trans Ioo_subset_Icc_self)).reProdIm
      hc.hasCompactSupport
  have hG := isSheetChart_of_contMDiffAt h.contMDiffAt hc.mem_maximalAtlas hc.closedBall_subset
  let N := {x : ℂ × ℂ | x.1 ∈ verticalStrip 0 1 ∧ q x.1 ∈ onePoint C.chart C.center C.radius g ∧
    C.center + coordinate C.chart C.center C.radius (q x.1) + x.2 ∈ ball C.center C.radius}
  let G₀ (x : ℂ × ℂ) : ℂ × S :=
    (x.1, C.chart.symm (C.center + coordinate C.chart C.center C.radius (q x.1) + x.2))
  change IsSheetChart q N G₀ _ at hG
  -- a compact neighbourhood of the rectangle
  have hU : IsOpen ({z : ℂ | (z, 0) ∈ N} ∩ (fun z => (G₀ (z, 0)).2) ⁻¹' {c.symm 0}ᶜ) := by
    have h1 : Continuous fun z : ℂ => (z, (0 : ℂ)) := by fun_prop
    refine ContinuousOn.isOpen_inter_preimage (fun z hz => ?_) (hG.isOpen.preimage h1)
      isOpen_compl_singleton
    exact (ContinuousAt.comp (f := fun z : ℂ => (z, (0 : ℂ))) (hG.contMDiffOn.contMDiffAt
      (hG.isOpen.mem_nhds hz)).continuousAt.snd h1.continuousAt).continuousWithinAt
  obtain ⟨Q, hQ, hRQ, hQU⟩ := exists_compact_between hR hU fun ζ hζ => by
    obtain ⟨⟨-, h1, h2⟩, h3, -⟩ := sheet_props hc hζ
    exact ⟨⟨hc.tsupport_subset hζ.1, hc.mem_onePoint ζ hζ.1 hζ.2, h3 ▸ h1⟩,
      fun h0 => h2 ⟨0, by simp, h0.symm⟩⟩
  obtain ⟨K₁, hK₁, t₁, ht₁, h1⟩ := h.exists_isSurfaceChart_sheet hG hQ fun z hz =>
    ⟨(hQU hz).1, (hQU hz).1.1, (hQU hz).2⟩
  obtain ⟨t₂, ht₂, h2⟩ := exists_forall_mem_Ioo hε hc
  refine ⟨min t₁ (min t₂ 1), by positivity, fun D p hp => ?_⟩
  intro s _ _ hsD
  obtain ⟨ht1, ht2, ht3⟩ : min t₁ (min t₂ 1) ≤ t₁ ∧ D.μ ≤ t₂ ∧ min t₁ (min t₂ 1) ≤ 1 :=
    ⟨min_le_left _ _, D.le.trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hαμ := h2 D.μ ⟨D.pos, ht2⟩
  have hl : 0 < 1 - 2 * ε + 2 * D.μ := by linarith [D.pos, hε.2]
  obtain ⟨p', hp', hps⟩ := exists_pageFunction (c := c) hε.1 hl.ne' hc.contDiff_re hαμ
    hc.closedBall_subset C.contMDiff_weight C.tsupport_subset_diff
  obtain rfl : p = p' := Subtype.ext (funext fun x => (hp x.1 x.2).trans (hp' x.1 x.2).symm)
  obtain ⟨h2, E, hE, hE1⟩ := h1 D ht1
  have hS := D.isDiscSection.isCurveSetting
  have hn := contMDiff_direction D.field.isFrame D.u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : M) := dotProduct_direction_self D.field.isFrame D.u (hS.field_ne_zero y)
  set F₁ : ℂ → ℝ × M := fun z => F.pageMap (narrowPoint ε D.μ (G₀ (z, 0)))
  have h0 (z : ℂ) (hz : z ∈ interior Q) : F₁ z ∈ interior D.domain ∧ D.σ (F₁ z).1 (F₁ z).2 = 0 :=
    (h2 z (interior_subset hz)).imp_left fun h => D.region_subset h
  obtain ⟨k', -, hk'⟩ := hE.exists_isCurveChart hS.contMDiff_field hS.field_ne_zero hS.contMDiff
    hS.dotProduct_self hS.isNormalSection hS.isRetraction hS.exists_norm_le hK₁ h0
  obtain ⟨a', hα⟩ := hE.exists_isDualChart hS.contMDiff_field hS.field_ne_zero hS.contMDiff
    hS.exists_norm_pathDerivs_le hS.dotProduct_self hS.isNormalSection hS.isRetraction
    hS.exists_norm_le hK₁ h0 hk'
  have hf : tsupport (fun ζ : ℂ => (C.re ζ.re * C.im ζ.im) • C.direction) ⊆
      tsupport C.re ×ℂ tsupport C.im := by
    refine closure_minimal (fun ζ hζ => ?_) hR.isClosed
    have h3 := mul_ne_zero_iff.1 (smul_ne_zero_iff.1 hζ).1
    exact ⟨subset_tsupport _ h3.1, subset_tsupport _ h3.2⟩
  have hsheet : D.IsSheetOn G₀ (fun ζ => (C.re ζ.re * C.im ζ.im) • C.direction) F₁ E 0 :=
    fun z hz => by
      rw [add_zero] at hz ⊢
      exact ⟨.of_forall fun y => by rw [add_zero], hE1 z (interior_subset (hRQ (hf hz)))⟩
  have hB : D.handle.radius (d + 1) + 1 ≤ D.size := D.isRaised.radius_eq ▸ D.radius_le
  have ha₀ : a₀ < D.size := by
    have h5 := H.le_radius (d + 1) (by linarith [h.two_lt])
    linarith [h.add_le_tubeLength, H.tubeLength_le_core, D.radius_le, h.two_lt, h.add_le, h.nine_le,
      h.lt]
  have hs0 (t : ℝ) (y : M) (hσ : D.σ t y = 0) (hs : s t y ≠ 0) :
      (t, y) ∈ D.region ∧ (t, y) ∈ F₁ '' (tsupport C.re ×ℂ tsupport C.im) := by
    have h3 := hsD t y hσ hs
    obtain ⟨h4, h5⟩ := mem_tsupport_of_clockNormal_ne_zero hs
    obtain ⟨x, hx, rfl⟩ := F.tsupport_indicator_subset p (tsupport_smul_subset_left _ _ h5)
    obtain ⟨hx1, hx2, hx3⟩ := hps hx
    obtain ⟨⟨z, hz, hzx⟩, hxJ⟩ := C.tsupport_subset_diff hx1
    have hzC := hc.closedBall_subset (ball_subset_closedBall hz)
    have hxs : x ∈ F.page.source := PlugField.mem_page_source_of_mem_Ioo
      (fun h => hxJ ⟨0, by simp, h.symm⟩) (p.2.2.2 hx).2
    have h6 : (t, F.page x) ∈ D.region := by
      refine D.mem_region _ ((D.isDiscSection.eq_zero_iff _ h3
        (F.winding_page x hxs ▸ exp_ne_zero _)).1 hσ) (fun i => ?_)
          (ht3.trans_eq (F.norm_winding_page hxs hxJ).symm)
      rintro ⟨w, hw, h6⟩
      exact D.field.page_notMem D.pos D.page_notMem hxs hx2 i (.inl (h6.subst
        (motive := (· ∈ (D.field.handle i).target)) ((D.field.handle i).map_source
          ((D.field.isScaled i).source_eq ▸
            mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw).trans_lt ha₀)))))
    exact ⟨h6, exists_mem_rectangle h hc D hxs ⟨hzx ▸ C.chart.map_target hzC, by
      rwa [← hzx, C.chart.right_inv hzC], hxJ⟩ hx2 h6 hσ hx3 (subset_tsupport _ h4)⟩
  have hs := isTestField_clockNormal (he := D.field.isFrame) (u := D.u)
    hS.isNormalSection.contMDiff hn hS.contMDiff (hc.contDiff_im.comp (by fun_prop))
    (hasCompactSupport_comp_div hc.hasCompactSupport hl.ne')
    ((F.contMDiff_indicator p).smul F.contMDiff)
  have hsv := imQ_mul_clockNormal (he := D.field.isFrame) (u := D.u) (σ := D.σ)
    (b := fun t => C.im (t / (1 - 2 * ε + 2 * D.μ))) (η := F.pageField p) hn1 hS.dotProduct_self
  obtain ⟨h', -, hh', -⟩ := hα.exists_coordinates s hs hsv
    ((closure_minimal (fun p hp => (hs0 p.1 p.2 hp.1 hp.2).1) D.isClosed_region).trans
      (D.region_subset.trans interior_subset))
  refine ⟨hsheet.isDualField hα hs hsv (fun s y h3 h4 => (hs0 s y h3 h4).1)
    fun φ' g' hφ' hg' => ?_, fun t y h3 h4 => ?_⟩
  swap
  · obtain ⟨-, ζ, hζ, h5⟩ := hs0 t y h3 h4
    have h6 := hh' ζ (hRQ hζ)
    simp only [h5] at h6
    exact ⟨ζ, hζ, h5, h' ζ, E ζ (h' ζ), h6.trans (h5 ▸ rfl), hE1 ζ (interior_subset (hRQ hζ)) _⟩
  refine ((hα.curveIntegral_eq _ (hs.1.continuous.inner hφ') _ hR hRQ fun s y h3 h4 =>
    (hs0 s y h3 fun h5 => h4 ?_).2).trans ?_).trans (setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := tsupport C.re ×ℂ tsupport C.im) fun ζ hζ => ?_)
  · exact (congrArg (⟪·, φ' s y⟫) h5).trans (inner_zero_left _)
  swap
  · rw [add_zero, image_eq_zero_of_notMem_tsupport fun h => hζ (hf h), inner_zero_left]
  refine setIntegral_congr_fun hR.measurableSet fun ζ hζ => ?_
  have hζQ := hRQ hζ
  rw [hg' ζ hζQ, hα.density_eq ζ hζQ _ _ (hE.mfderiv_eq hζQ 1) (hE.mfderiv_eq hζQ I), mul_comm,
    add_zero]
  exact mul_inner_clockNormal hD h hc D hζ (hαμ _ hζ.1) rfl hp (C.weight_eq ζ hζ.1 hζ.2) hE hζQ
    (hE1 ζ (interior_subset hζQ)) h0 (D.isDiscSection.page_props ha₀ hB (by linarith [h.two_lt]) hε
      D.pos (fun x hx hx2 => ⟨D.page_notMem x hx hx2, (h.isProductAt x hx hx2).2⟩) (hαμ _ hζ.1)
        (sheet_props hc hζ).2.2 (hQU (interior_subset hζQ)).2).2.2.2.2 (g' ζ)

/-- **The form of the clock of a sheet.** It is one for all surfaces of a disc whose region contains
the pages. -/
theorem IsDiscPlan.exists_isDualField [MeasurableSpace M] [BorelSpace M]
    (hD : IsPlugDiagram a b c T) (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X)
    (C : StripClock q (c.symm '' closedBall 0 1)) :
    ∃ t₀ > 0, ∀ μ ∈ Ioc 0 t₀, ∃ p : PageFunction c,
      (∀ s t, p.1 (s, t) = -((1 - 2 * ε + 2 * μ)⁻¹ ^ 2) *
        C.re ((2 - t - ε + μ) / (1 - 2 * ε + 2 * μ)) * C.weight s) ∧
      tsupport p.1 ⊆ univ ×ˢ Ioo (1 + ε) (2 - ε) ∧
      ContDiff ℝ ∞ (fun t => C.im (t / (1 - 2 * ε + 2 * μ))) ∧
      HasCompactSupport (fun t => C.im (t / (1 - 2 * ε + 2 * μ))) ∧
      (∀ {f : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
        (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ),
        (∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
          ∀ k, f k (F.page x) = F.frame k (F.page x)) →
        (∃ ζ : ℂ, (C.re ζ.re * C.im ζ.im) • C.direction ≠ 0) →
          clockField hf (fun t => C.im (t / (1 - 2 * ε + 2 * μ))) (F.pageField p) ≠ 0) ∧
      ∀ D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t₀, D.μ = μ → D.HasPages → D.IsDualField
        (fun x => (x.1, C.chart.symm
          (C.center + coordinate C.chart C.center C.radius (q x.1) + x.2)))
        (fun ζ => (C.re ζ.re * C.im ζ.im) • C.direction) 0 (clockNormal D.field.isFrame D.u D.v D.σ
          (fun t => C.im (t / (1 - 2 * ε + 2 * μ))) (F.pageField p)) := by
  have hε := h.mem_Ioc
  have hc := C.isStripClock
  obtain ⟨t₁, ht₁, h1⟩ := h.exists_isDualField_clockNormal hD C
  obtain ⟨t₂, ht₂, h2⟩ := exists_forall_mem_Ioo hε hc
  obtain ⟨B, hB, hβ⟩ := hc.hasCompactSupport.isCompact.isBounded.exists_pos_norm_le
  obtain ⟨t₀, ht₀, ⟨ht1, ht2⟩, ht3⟩ :
      ∃ t₀ : ℝ, 0 < t₀ ∧ (t₀ ≤ t₁ ∧ t₀ ≤ t₂) ∧ t₀ ≤ (3 * B + 1)⁻¹ :=
    ⟨min (min t₁ t₂) (3 * B + 1)⁻¹, by positivity, by simp⟩
  refine ⟨t₀, ht₀, fun μ hμ => ?_⟩
  have hαμ := h2 μ ⟨hμ.1, hμ.2.trans ht2⟩
  have hl : 0 < 1 - 2 * ε + 2 * μ := by linarith [hμ.1, hε.2]
  obtain ⟨p, hp, hps⟩ := exists_pageFunction (c := c) hε.1 hl.ne' hc.contDiff_re hαμ
    hc.closedBall_subset C.contMDiff_weight C.tsupport_subset_diff
  refine ⟨p, hp, fun x hx => ⟨mem_univ _, (hps hx).2.1⟩, hc.contDiff_im.comp (by fun_prop),
    hasCompactSupport_comp_div hc.hasCompactSupport hl.ne', fun hf hfF ⟨ζ, hζ⟩ => ?_, ?_⟩
  · have h3 := mul_ne_zero_iff.1 (smul_ne_zero_iff.1 hζ).1
    exact clockField_ne_zero hD h hc hμ.1 hζ (hαμ _ (subset_tsupport _ h3.1)) hp
      (C.weight_eq ζ (subset_tsupport _ h3.1) (subset_tsupport _ h3.2)) hf hfF
  rintro D rfl hDp
  have h3 := (h1 (D.ofLE ht1) hp fun s y h0 hs => ?_).1
  · exact ⟨h3.isTestField, h3.isNormal, h3.mem_region, h3.abs_sub_le⟩
  obtain ⟨h4, h5⟩ := mem_tsupport_of_clockNormal_ne_zero hs
  obtain ⟨x, hx, rfl⟩ := F.tsupport_indicator_subset p (tsupport_smul_subset_left _ _ h5)
  obtain ⟨hx1, hx2, -⟩ := hps hx
  have hxJ := (C.tsupport_subset_diff hx1).2
  have hxs : x ∈ F.page.source := PlugField.mem_page_source_of_mem_Ioo
    (fun h => hxJ ⟨0, by simp, h.symm⟩) (p.2.2.2 hx).2
  have h7 : t₀ ≤ 1 := ht3.trans (inv_le_one_of_one_le₀ (by linarith))
  refine D.region_subset (hDp s x hxs hx2 ?_ (by rwa [F.norm_winding_page hxs hxJ]))
  have h8 : ‖s / (1 - 2 * ε + 2 * D.μ)‖ ≤ B := hβ _ (subset_tsupport _ h4)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hl, div_le_iff₀ hl] at h8
  refine (h8.trans ?_).trans ((le_inv_comm₀ ht₀ (by positivity)).1 ht3)
  nlinarith [D.le, hε.1]

end SeibergWitten.HeegaardPlug
