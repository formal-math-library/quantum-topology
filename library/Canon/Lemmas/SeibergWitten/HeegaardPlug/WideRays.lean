/-
The wide curves of holomorphic discs over the rays of the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NarrowPage
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayPlaces
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideDiscCurve

/-!
# Wide curves over the rays

Behind the edges of its strip the surface of a holomorphic disc goes on along the rays of the
handles. There the functions on the wide strip are explicit, the same for all discs.

## Main results

* `SeibergWitten.HeegaardPlug.DiscSetting.hasRaySheets`: the sheets of a disc end at the rays.
* `SeibergWitten.HeegaardPlug.DiscSetting.IsWideCurve.isRayCurve`: **the wide curve of a disc** is
  explicit over the rays.
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer Manifold
open Metric SeibergWitten.DiscSurface SeibergWitten.VortexSurface Set
open scoped ContDiff ENNReal Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [Nonempty S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ t : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {X : Fin g ⊕ Fin g → ℂ → ℂ}

section Sheet

variable {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t} {A : EdgeAxis w d} {j : Fin g ⊕ Fin g}
  {C x₀ x₁ : ℝ} {F₁ : ℂ → ℝ × M} {E k : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n n' : ℂ → ℂ} {S₀ : ℂ → ℂ →L[ℝ] ℂ}
  {B : Set ℝ} {m c' : ℂ → ℝ}

/-- On the ray of a handle the sheet behind the edge is explicit. -/
private theorem DiscSetting.IsEdgeSheet.eventually_eq
    (h : D.IsEdgeSheet A j C x₀ x₁ F₁ E k n n' S₀ B m c')
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X) {z : ℂ} {r : ℝ}
    (hz : x₁ - 8 * D.μ < (edgeCoord (zeroSign j) z).re) (hr : r < H.tubeLength - 1 / 2)
    (hzr : A.point ((D.field.delay j + (1 - 2 * ε) * (edgeCoord (zeroSign j) z).re) / D.μ) = r) :
    ∀ᶠ y in 𝓝 z, (edgeCoord (zeroSign j) y).re ∈
        Ioc (x₁ - 8 * D.μ) (-D.field.delay j / (1 - 2 * ε)) ∧
      F₁ y = ((1 - 2 * ε) * y.im, D.field.handle j
        (spacePoint ((r + -zeroSign j * (1 - 2 * ε) / D.μ * (y.re - z.re) : ℝ), 0))) := by
  have hμ := D.pos
  have hc : 0 < 1 - 2 * ε := by linarith [hP.mem_Ioc.2]
  obtain ⟨τ₀, hτ₀, h1⟩ := h.exists_point
  have h2 := (h.ray τ₀ h1.le).2.2.2
  obtain ⟨τ, hτ⟩ : ∃ τ : ℂ → ℝ, ∀ y, τ y =
    (D.field.delay j + (1 - 2 * ε) * (edgeCoord (zeroSign j) y).re) / D.μ := ⟨_, fun _ => rfl⟩
  rw [← hτ] at hzr
  have h3 : τ z < τ₀ := h.strictMono.lt_iff_lt.1 (by rwa [hzr, h1])
  have h4 : Continuous fun y : ℂ => (edgeCoord (zeroSign j) y).re :=
    continuous_re.comp (continuous_iff_continuousAt.2 fun z =>
      (hasFDerivAt_edgeCoord _ z).continuousAt)
  have h5 : Continuous τ := by
    rw [funext hτ]
    fun_prop
  filter_upwards [h4.continuousAt.eventually (lt_mem_nhds hz),
    h5.continuousAt.eventually (gt_mem_nhds h3)] with y hy hy'
  have h6 : (edgeCoord (zeroSign j) y).re ∈
      Ioc (x₁ - 8 * D.μ) (-D.field.delay j / (1 - 2 * ε)) := by
    refine ⟨hy, ?_⟩
    have h6 := (hτ y).symm.trans_le (hy'.le.trans hτ₀)
    rw [div_le_iff₀ hμ] at h6
    rw [le_div_iff₀ hc]
    linarith
  refine ⟨h6, (h.axis y h6).1.trans ?_⟩
  have h7 : A.point (τ y) = r + -zeroSign j * (1 - 2 * ε) / D.μ * (y.re - z.re) := by
    have h8 : τ y - τ z = -zeroSign j * (1 - 2 * ε) / D.μ * (y.re - z.re) := by
      rw [hτ, hτ]
      simp only [edgeCoord]
      field_simp
      ring
    linarith [h2 _ hy'.le, h2 _ h3.le]
  rw [← h7, hτ]

/-- **On the ray of a handle** the functions on the sheet behind the edge are explicit. -/
private theorem DiscSetting.IsEdgeSheet.isRayLift
    (h : D.IsEdgeSheet A j C x₀ x₁ F₁ E k n n' S₀ B m c')
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X) {z : ℂ} {r : ℝ}
    (hz : x₁ - 8 * D.μ < (edgeCoord (zeroSign j) z).re) (hr : r ∈ Ioo 0 (H.tubeLength - 1 / 2))
    (hzr : A.point ((D.field.delay j + (1 - 2 * ε) * (edgeCoord (zeroSign j) z).re) / D.μ) = r) :
    let y := D.field.handle j (spacePoint (r, 0))
    F₁ z = ((1 - 2 * ε) * z.im, y) ∧ D.σ ((1 - 2 * ε) * z.im) y = 0 ∧
      ∀ b, D.field.IsRayLift j r D.σ D.v ((1 - 2 * ε) * z.im) b
        (derivMap D.field.frame D.σ (F₁ z) (E z b)) (k z b) := by
  have hμ := D.pos
  have h1 := h.eventually_eq hP hz hr.2 hzr
  obtain ⟨h2, h3⟩ := h1.self_of_nhds
  obtain ⟨p, hp⟩ : ∃ p, p = spacePoint (r, 0) := ⟨_, rfl⟩
  rw [sub_self, mul_zero, add_zero, ← hp] at h3
  rw [← hp]
  have hs : p ∈ (D.field.handle j).source := by
    obtain ⟨τ₀, hτ₀, e1⟩ := h.exists_point
    rw [hp]
    refine D.field.axis_mem_source j ((abs_of_pos hr.1).trans_lt (hr.2.trans_le ?_))
    have e2 := h.strictMono.monotone hτ₀
    rw [e1, h.point_zero] at e2
    linarith [D.radius_le, H.strictMono_radius.monotone (by linarith [hP.two_lt] : 0 ≤ d + 1)]
  have h4 : z ∈ edgePart j (x₁ - 8 * D.μ) (ℓ / 4) :=
    ⟨hz, h2.2.trans_lt ((div_neg_of_neg_of_pos (neg_neg_of_pos (D.field.delay_pos hμ
      (by linarith [hP.two_lt]) j)) (by linarith [hP.mem_Ioc.2])).trans
        (by linarith [hP.edge_mem_Ioc.1]))⟩
  have h5 := (h.mem_region z h4).2.1
  have h6 := (h.factors z h4).2.2.2.2
  obtain ⟨-, -, -, -, h7⟩ := h.axis z h2
  have h8 := (h.ray _ (hzr.trans_le hr.2.le)).2.2.1
  rw [hzr, ← hp] at h7
  rw [h.factor_eq_one z h2] at h6
  rw [h3] at h5 h6 h7 ⊢
  refine ⟨rfl, h5, fun b u u' hu hu' => ?_⟩
  rw [← hp] at hu hu'
  -- the derivative of the sheet along the ray
  have h9 : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F₁ z (1 : ℂ) =
      tangentVector D.field.frame ((1 - 2 * ε) * z.im, D.field.handle j p) u' := by
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℝ, k₀ = -zeroSign j * (1 - 2 * ε) / D.μ := ⟨_, rfl⟩
    rw [← hk₀] at hu' h1
    let L : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      isBoundedLinearMap_spacePoint.toContinuousLinearMap
    obtain ⟨f, hf⟩ : ∃ f : ℂ → EuclideanSpace ℝ (Fin 3), ∀ y, f y =
        spacePoint ((r + k₀ * (y.re - z.re) : ℝ), 0) := ⟨_, fun _ => rfl⟩
    have hfz : f z = p := by simp [hf, hp]
    have e1 : HasFDerivAt (fun y : ℂ => r + k₀ * (y.re - z.re)) (k₀ • reCLM) z :=
      (((reCLM.hasFDerivAt (x := z)).sub_const z.re).const_mul k₀).const_add r
    have e2 : HasFDerivAt f (L.comp ((ofRealCLM.comp (k₀ • reCLM)).prod 0)) z :=
      funext hf ▸ L.hasFDerivAt.comp _
        ((ofRealCLM.hasFDerivAt.comp _ e1).prodMk (hasFDerivAt_const 0 _))
    have e3 : HasMFDerivAt (𝓡 3) (𝓡 3) (D.field.handle j) (f z)
        (mfderiv (𝓡 3) (𝓡 3) (D.field.handle j) p) := by
      rw [hfz]
      exact (((D.field.isScaled j).isSmoothChart.contMDiffOn.contMDiffAt
        ((D.field.handle j).open_source.mem_nhds hs)).mdifferentiableAt (by simp)).hasMFDerivAt
    have e4 := (((imCLM.hasFDerivAt (x := z)).const_mul (1 - 2 * ε)).hasMFDerivAt.prodMk
      (e3.comp z e2.hasMFDerivAt)).congr_of_eventuallyEq (f₁ := F₁) (h1.mono fun y hy => by
        rw [hy.2, ← hf]
        rfl)
    refine (congrArg (fun L : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) => L 1) e4.mfderiv).trans ?_
    rw [hu']
    refine Prod.ext (?_ : (1 - 2 * ε) * (1 : ℂ).im = 0)
      (congrArg (mfderiv (𝓡 3) (𝓡 3) (D.field.handle j) p) ?_)
    · rw [one_im, mul_zero]
    show spacePoint (((k₀ * (1 : ℂ).re : ℝ) : ℂ), 0) = _
    rw [one_re, mul_one]
  have h10 : E z b = u := by
    refine injective_tangentVector D.field.isFrame ((h7 b).2.trans (Eq.trans ?_ hu.symm))
    rw [h8]
    simp [mul_assoc, mul_left_comm (zeroSign j)]
    rfl
  have h11 := h6 b u' h9
  rw [one_mul, h10] at h11
  subst hp
  rw [h10]
  exact ⟨derivMap_apply .., h11⟩

end Sheet

variable {f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [MeasurableSpace M] [BorelSpace M] [RiemannSurface S] [Nonempty S] in
/-- The pages are not near the zeros. -/
theorem DiscSetting.IsMotionMap.notMem_ball
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm f (ζ.re, ζ.im)) X t}
    {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g} {ξ : StripSections g p} {E : Set ℂ}
    {π : ℝ × M → ℂ} {N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]} (h : D.IsMotionMap Φ ξ E π N N')
    {x₁ r : ℝ} (hE : D.IsOverPages x₁ r E) (hε : ε ∈ Ioc 0 (1 / 4)) {r' : ℝ} (hr' : r' ≤ D.size)
    {x : ℝ × M}
    (hx : ((-D.μ / (1 - 2 * ε) : ℝ) +
      ((1 - 2 * ε + 2 * D.μ) / (1 - 2 * ε) : ℝ) * π x : ℂ).re ∈ Ioo 0 1) (j : Fin g ⊕ Fin g) :
    x.2 ∉ D.field.handle j '' ball 0 r' := by
  have hc : 0 < 1 - 2 * ε := by linarith [hε.2]
  obtain ⟨h1, s', h2, h3⟩ | ⟨h1, -⟩ := h.exists_eq x
  · obtain ⟨h4, h5⟩ := F.mem_source_narrowPoint hε (x := (π x, s'))
      ⟨hE.mem_Ioo _ h1, (hE.mem_region _ h1 s' h2).1⟩
    rintro ⟨y, hy, h6⟩
    refine D.field.page_notMem D.pos D.page_notMem h4 h5 j (.inl ?_)
    have h7 := (D.field.handle j).map_source
      ((D.field.isScaled j).source_eq ▸ ball_subset_ball hr' hy)
    rwa [h6, ← h3] at h7
  · rw [h.eq_two x h1, add_re, ofReal_re, re_ofReal_mul, re_ofNat] at hx
    have h3 := hx.2
    rw [div_mul_eq_mul_div, ← add_div, div_lt_one hc] at h3
    linarith [D.pos]

variable [T2Space M]

omit [MeasurableSpace M] [BorelSpace M] in
/-- The rays are behind the edges. -/
private theorem DiscSetting.rayPlace_nonpos {s : FineScale w d} (hs : 156 ≤ s.room)
    (D : DiscSetting F s.handle P ν ε δ K κ ℓ a₀ s.strip s.right q X t)
    (hP : IsDiscPlan F s.handle P ν ε δ K κ ℓ l a₀ s.strip s.right q X) (j : Fin g ⊕ Fin g) :
    D.field.rayPlace s (s.right + 3 / 4 * s.room) j ≤ 0 := by
  have hμ := D.pos
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by linarith [hP.mem_Ioc.2])
  linarith [D.field.delay_pos hμ (by linarith [hP.two_lt]) j, mul_nonpos_of_nonneg_of_nonpos hμ.le
    (s.point_invFun (o := o) (ι := ι) (a := a) (b := b) (c := c) (T := T) (L := L) hs
      hP.circumference_pos hP.two_lt (r := s.right + 3 / 4 * s.room)
      (by linarith [s.hasLongRay.add_le_tubeLength, s.room_pos]) j).2]

/-- **The sheets of a disc end at the rays** of the handles. -/
theorem DiscSetting.hasRaySheets {s : FineScale w d} (hs : 156 ≤ s.room)
    {D : DiscSetting F s.handle P ν ε δ K κ ℓ a₀ s.strip s.right q X t}
    (hP : IsDiscPlan F s.handle P ν ε δ K κ ℓ l a₀ s.strip s.right q X) {C : ℝ}
    {F₁ : Fin g ⊕ Fin g → ℂ → ℝ × M} {E k : Fin g ⊕ Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]}
    {n₁ n₂ : Fin g ⊕ Fin g → ℂ → ℂ} {S₀ : Fin g ⊕ Fin g → ℂ → ℂ →L[ℝ] ℂ}
    {B : Fin g ⊕ Fin g → Set ℝ} {m c' : Fin g ⊕ Fin g → ℂ → ℝ}
    (hS : ∀ j, D.IsEdgeSheet (s.axis o ι a b c T L j) j C (D.field.rayPlace s s.right j)
      (D.field.rayPlace s s.strip j) (F₁ j) (E j) (k j) (n₁ j) (n₂ j) (S₀ j) (B j) (m j) (c' j))
    {ℓ' : ℝ} (hℓ' : ℓ' ∈ Ioc 0 (ℓ / 4)) :
    D.field.HasRaySheets s ℓ' D.σ D.v (D.edgeSheets F₁ E k n₂ S₀) := by
  have hμ := D.pos
  have hε := hP.mem_Ioc
  have hc : 0 < 1 - 2 * ε := by linarith [hε.2]
  have hlong := s.hasLongRay
  have hst : s.strip = s.start + 5 * s.room / 8 := rfl
  have hpl {r : ℝ} (hr : r ≤ s.handle.tubeLength - 1 / 2) (j : Fin g ⊕ Fin g) :
      (s.axis o ι a b c T L j).point ((D.field.delay j + (1 - 2 * ε) * D.field.rayPlace s r j) /
        D.μ) = r :=
    D.field.point_rayPlace s hs hP.circumference_pos hP.two_lt (by linarith [hε.2]) hμ.ne' hr j
  have hadd {r r' : ℝ} (hr : r ≤ s.handle.tubeLength - 1 / 2)
      (hr' : r' ≤ s.handle.tubeLength - 1 / 2) (j : Fin g ⊕ Fin g) :=
    D.field.rayPlace_eq_add s hs hP.circumference_pos hP.two_lt hr hr' j
  have hb : s.right + s.room ≤ s.handle.tubeLength - 1 := by linarith [hlong.add_le_tubeLength]
  have hlow (j : Fin g ⊕ Fin g) : D.field.rayPlace s (s.strip - 4 * (1 - 2 * ε)) j =
      D.field.rayPlace s s.strip j - 4 * D.μ := by
    rw [hadd (r' := s.strip) (by linarith [hlong.lt, hlong.add_le])
      (by linarith [hlong.lt, hlong.add_le])]
    field_simp
    ring
  have hmono (j : Fin g ⊕ Fin g) {x y : ℝ} : (s.axis o ι a b c T L j).point
      ((D.field.delay j + (1 - 2 * ε) * x) / D.μ) < (s.axis o ι a b c T L j).point
        ((D.field.delay j + (1 - 2 * ε) * y) / D.μ) ↔ x < y := by
    rw [(hS j).strictMono.lt_iff_lt, div_lt_div_iff_of_pos_right hμ, add_lt_add_iff_left,
      mul_lt_mul_iff_of_pos_left hc]
  have hdelay (j : Fin g ⊕ Fin g) : -D.field.delay j / (1 - 2 * ε) < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (D.field.delay_pos hμ (by linarith [hP.two_lt]) j)) hc
  have hrad : s.handle.radius 0 < D.size := by
    linarith [D.radius_le, s.handle.strictMono_radius.monotone
      (by linarith [hP.two_lt] : 0 ≤ d + 1)]
  have hrad' (j : Fin g ⊕ Fin g) : s.handle.tubeLength - 1 / 2 ≤ s.handle.radius 0 := by
    obtain ⟨τ₀, h1, h2⟩ := (hS j).exists_point
    rw [← h2, ← (hS j).point_zero]
    exact (hS j).strictMono.monotone h1
  refine ⟨fun i e r hr t => ?_, fun i e z hz hz' => ?_⟩
  · intro j z y
    have hr' : r ≤ s.handle.tubeLength - 1 / 2 := by linarith [hr.2]
    have h1 : (edgeCoord (zeroSign j) z).re = D.field.rayPlace s r j := by
      rw [re_edgeCoord_edgeHandle]
      cases e <;> simp [z, j, edgePlaces, edgeHandle]
    have h2 := hpl hr' j
    have h3 : D.field.rayPlace s s.strip j - 4 * D.μ < D.field.rayPlace s r j := by
      rw [← hlow, ← hmono j, h2, hpl (by linarith [hlong.lt, hlong.add_le])]
      exact hr.1
    rw [← h1] at h2 h3
    have hr0 : r ∈ Ioo 0 (s.handle.tubeLength - 1 / 2) :=
      ⟨by linarith [hr.1, hε.1, hlong.one_le], by linarith [hr.2]⟩
    have h4 := ((hS j).eventually_eq hP (by linarith) hr0.2 h2).self_of_nhds.1.2
    have h5 := (hS j).isRayLift hP (by linarith) hr0 h2
    have h6 : (1 - 2 * ε) * z.im = t := mul_div_cancel₀ t hc.ne'
    rw [h6] at h5
    exact ⟨mem_sheetPart_edgePlaces.2 ⟨h3, h4.trans_lt ((hdelay j).trans hℓ'.1)⟩, h5⟩
  · obtain ⟨j, hj⟩ : ∃ j, j = edgeHandle i e := ⟨_, rfl⟩
    rw [mem_sheetPart_edgePlaces, ← hj] at hz
    obtain ⟨x, hx⟩ : ∃ x, x = (edgeCoord (zeroSign j) z).re := ⟨_, rfl⟩
    have hx0 : x ≤ 0 := by
      by_contra! h1
      rw [← hx] at hz
      rw [hx, hj, re_edgeCoord_edgeHandle] at h1 hz
      have h2 := hP.edge_mem_Ioc.2
      refine hz' ?_
      cases e <;> simp only [if_true, Bool.false_eq_true, if_false] at h1 hz <;>
        constructor <;> linarith [hz.2, hℓ'.2]
    have hz1 : D.field.rayPlace s s.strip j - 8 * D.μ < x := by linarith [hz.1]
    obtain ⟨r, hr⟩ : ∃ r, r = (s.axis o ι a b c T L j).point
      ((D.field.delay j + (1 - 2 * ε) * x) / D.μ) := ⟨_, rfl⟩
    rcases lt_or_ge x (D.field.rayPlace s (s.right + s.room) j) with h1 | h1
    · have h2 := (hmono j).2 h1
      have h3 := (hmono j).2 (hx ▸ hlow j ▸ hz.1)
      rw [← hr, hpl (by linarith)] at h2
      rw [← hr, hpl (by linarith [hlong.lt, hlong.add_le])] at h3
      have h4 := ((hS j).eventually_eq hP (hx ▸ hz1) (by linarith) (hx ▸ hr.symm)).self_of_nhds.2
      rw [sub_self, mul_zero, add_zero, hj] at h4
      exact .inl ⟨r, ⟨h3, h2⟩, (congrArg Prod.snd h4).symm⟩
    refine .inr ⟨fun i' => ?_, ?_⟩
    · show (F₁ (edgeHandle i e) z).2 ∉ _
      rw [← hj]
      rintro ⟨p, hp, h2⟩
      rcases le_or_gt x (-D.field.delay j / (1 - 2 * ε)) with h3 | h3
      · rw [((hS j).axis z ⟨hx ▸ hz1, hx ▸ h3⟩).1, ← hx, ← hr] at h2
        have h4 := not_lt.1 (mt (hmono j).1 h1.not_gt)
        rw [← hr, hpl (by linarith)] at h4
        have h5 : r ≤ s.handle.radius 0 := by
          rw [← (hS j).point_zero, hr]
          refine (hS j).strictMono.monotone (div_nonpos_of_nonpos_of_nonneg ?_ hμ.le)
          linarith [(le_div_iff₀ hc).1 h3]
        exact D.field.axis_notMem_ball (norm_nonneg p)
          ⟨(mem_ball_zero_iff.1 hp).trans_le h4, h5.trans_lt hrad⟩ i' j
          ⟨p, mem_closedBall_zero_iff.2 le_rfl, h2⟩
      · rw [((hS j).line z ⟨hx ▸ h3, by linarith [hz.2, hℓ'.2]⟩).1] at h2
        have h4 := (D.isDiscSection.isGuided.curve_mem j hμ ((1 - 2 * ε) *
          (edgeCoord (zeroSign j) z).im) (t := -(1 - 2 * ε) * (edgeCoord (zeroSign j) z).re) (by
            rw [← hx]
            constructor
            · nlinarith
            · linarith [(div_lt_iff₀ hc).1 h3])).2
        refine D.field.line_notMem_ball (D.isRaised.radius_eq ▸ hrad) le_rfl h4 ⟨p, ?_, h2⟩
        rw [D.isRaised.radius_eq]
        exact ball_subset_closedBall (ball_subset_ball (by linarith [hrad' j]) hp)
    · have h2 := D.rayPlace_nonpos hs hP
      have h3 : D.field.rayPlace s (s.right + 3 / 4 * s.room) j ≤ x := by
        refine ((hmono j).1 ?_).le.trans h1
        rw [hpl (by linarith [s.room_pos]), hpl (by linarith)]
        linarith [s.room_pos]
      rw [hx, hj, re_edgeCoord_edgeHandle] at h3 hx0
      cases e <;> simp only [if_true, Bool.false_eq_true, if_false, edgePlaces, edgeHandle]
        at h3 hx0 ⊢
      · exact ⟨h3, by linarith [h2 (.inl i)]⟩
      · exact ⟨by linarith [h2 (.inr i)], by linarith⟩

/-- **The wide curve of a disc is explicit over the rays** of the handles. -/
theorem _root_.SeibergWitten.HeegaardPlug.DiscSetting.IsWideCurve.isRayCurve {s : FineScale w d}
    (hs : 156 ≤ s.room)
    {D : DiscSetting F s.handle P ν ε δ K κ ℓ a₀ s.strip s.right
      (fun ζ => stripForm f (ζ.re, ζ.im)) X t}
    (hP : IsDiscPlan F s.handle P ν ε δ K κ ℓ l a₀ s.strip s.right
      (fun ζ => stripForm f (ζ.re, ζ.im)) X)
    {s₀ : S} {x y : SymmetricProductSpace S g} {n : ℕ} {R : RegularDisc p a b s₀ x y f n}
    {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} {K₁ ℓ' : ℝ} {Q : WideCurve M g}
    (h : D.IsWideCurve R G (s.axis o ι a b c T L) K₁ ℓ' (D.field.rayPlace s s.right)
      (D.field.rayPlace s s.strip) Q) (hℓ' : ℓ' ∈ Ioc 0 (ℓ / 4)) {Z : StripSize g}
    (h1 : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t, ∀ b : EuclideanSpace ℂ (Fin g),
      Q.S (x, t) (I • b) = I • Q.S (x, t) b)
    (h2 : ∀ t y i, Q.σ t y = 0 → Q.π (t, y) ∈ VortexSurface.stripPart Z.r Q.Z Z.q' i →
      ∀ b : EuclideanSpace ℂ (Fin g),
        Q.L (t, y) (I • b) = -(Q.L (t, y) b * imQ (direction D.field.isFrame D.u y)) ∧
        Q.L' (t, y) (I • b) = -(Q.L' (t, y) b * imQ (direction D.field.isFrame D.u y)))
    (h3 : ∀ i, ∀ x ∈ Ioo (Z.p₁ i false) (Z.p₁ i true), ∀ t,
      |Q.m i (x, t)| ≤ Z.exchange / (8 * Z.r) ∧ |Q.c i (x, t)| ≤ Z.exchange / (8 * Z.r))
    (h4 : ∀ i e, ∀ x ≤ D.field.rayPlace s (s.right + s.room) (edgeHandle i e), ∀ t,
      let k := (1 - 2 * ε) / D.μ
      let r := max (s.strip - 4 * (1 - 2 * ε))
        (s.right + k * (x - D.field.rayPlace s s.right (edgeHandle i e)))
      let x' := if e then 1 - x else x
      Q.m i (x', t) = -zeroSign (edgeHandle i e) * (k * D.handle.rate r) ∧ Q.c i (x', t) = 0) :
    D.field.IsRayCurve s Z D.field.isFrame D.u Q := by
  obtain ⟨r, E, π, N, N', F₁, E', k, n₁, n₂, S₀, B, m, c', -, -, hE, hm, hS, -, -, -, hj⟩ :=
    h.exists_isAtlas
  obtain ⟨e1, e2, -⟩ := h.setting_eq
  have hε := hP.mem_Ioc
  have h6 := D.rayPlace_nonpos hs hP
  have h5 := DiscSetting.hasRaySheets hs hP hS hℓ'
  rw [← e1, ← e2] at h5
  refine h5.isRayCurve hj (fun i => ?_) (fun t y _ hy => ?_) h1 h2 h3 h4
  · simp only [edgePlaces, if_true, Bool.false_eq_true, if_false]
    exact ⟨h6 _, by linarith [h6 (.inl i)]⟩
  · refine hm.notMem_ball hE hε ?_ hy
    linarith [D.radius_le, s.hasLongRay.add_le_tubeLength, s.handle.tubeLength_le_core,
      s.handle.le_radius (d + 1) (by linarith [hP.two_lt])]

end SeibergWitten.HeegaardPlug
