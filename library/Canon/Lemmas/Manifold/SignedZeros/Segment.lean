/-
The signed number of zeros does not change along a segment of maps.
-/
import Canon.Lemmas.Analysis.JacobianDegreeCount
import Canon.Lemmas.Manifold.SignedZeros.Atlas
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The signed number of zeros along a segment of maps

Two smooth maps `f` and `g` from an oriented manifold to its model space have the same signed
number of zeros in a compact set, if these are regular and the maps `f + s (g - f)` have no zeros
on the frontier.  The map `f` is changed into `g` by finitely many steps, each in one ball, and at
each step the preimages of almost every value near zero are counted.

## Main results

* `SignedZeros.IsOrientedAtlas.eventually_count_sub_eq`: values near zero have as many preimages.
* `SignedZeros.IsOrientedAtlas.count_eq_of_segment`: the count along a segment.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

namespace SignedZeros

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {κ : X → OpenPartialHomeomorph X E} {K : Set X} {f g : X → E} {x x₀ : X}

/-- Subtraction of a constant does not change the signs. -/
theorem jacobianSign_sub_const (f : X → E) (v : E) :
    jacobianSign κ (fun x => f x - v) = jacobianSign κ f := by
  funext x
  rw [jacobianSign, jacobianSign, show (fun x => f x - v) ∘ (κ x).symm =
    fun p => (f ∘ (κ x).symm) p - v from rfl, fderiv_sub_const]

/-- A sign is not zero when the determinant is not zero. -/
theorem jacobianSign_ne_zero_iff :
    jacobianSign κ f x ≠ 0 ↔ (fderiv ℝ (f ∘ (κ x).symm) (κ x x)).det ≠ 0 := by
  rw [jacobianSign]
  rcases lt_trichotomy (fderiv ℝ (f ∘ (κ x).symm) (κ x x)).det 0 with h | h | h
  · simp [sign_neg h, h.ne]
  · simp [h]
  · simp [sign_pos h, h.ne']

/-- Bump functions interpolate between smooth maps. -/
theorem SmoothAt.interpolation {σ : X → ℝ} (hσ : SmoothAt κ σ x) (hf : SmoothAt κ f x)
    (hg : SmoothAt κ g x) (v : E) : SmoothAt κ (fun x => f x + σ x • (g x - f x) - v) x :=
  (ContDiffAt.add hf (ContDiffAt.smul hσ (ContDiffAt.sub hg hf))).sub contDiffAt_const

namespace IsOrientedAtlas

variable (hκ : IsOrientedAtlas κ)
include hκ

/-- Near a regular point a map is injective and open. -/
theorem exists_injOn [FiniteDimensional ℝ E] (hf : SmoothAt κ f x) (h : jacobianSign κ f x ≠ 0) :
    (∃ U ∈ 𝓝 x, InjOn f U) ∧ ∀ V ∈ 𝓝 x, f '' V ∈ 𝓝 (f x) := by
  have hx := hκ.mem_source x
  let A := (fderiv ℝ (f ∘ (κ x).symm) (κ x x)).toContinuousLinearEquivOfDetNeZero
    (jacobianSign_ne_zero_iff.1 h)
  have hA : HasStrictFDerivAt (f ∘ (κ x).symm) (A : E →L[ℝ] E) (κ x x) :=
    ContDiffAt.hasStrictFDerivAt hf (by simp)
  let e := hA.toOpenPartialHomeomorph (f ∘ (κ x).symm)
  have he : κ x x ∈ e.source := hA.mem_toOpenPartialHomeomorph_source
  have hxe : ∀ᶠ y in 𝓝 x, κ x y ∈ e.source :=
    ((κ x).continuousAt hx).eventually (e.open_source.mem_nhds he)
  refine ⟨⟨(κ x).source ∩ κ x ⁻¹' e.source, inter_mem ((κ x).open_source.mem_nhds hx) hxe,
    fun y hy z hz hyz => ?_⟩, fun V hV => ?_⟩
  · refine (κ x).injOn hy.1 hz.1 (e.injOn hy.2 hz.2 ?_)
    change f ((κ x).symm (κ x y)) = f ((κ x).symm (κ x z))
    rwa [(κ x).left_inv hy.1, (κ x).left_inv hz.1]
  · have h1 : map (f ∘ (κ x).symm) (𝓝 (κ x x)) = 𝓝 (f x) := by
      rw [hA.map_nhds_eq_of_equiv, Function.comp_apply, (κ x).left_inv hx]
    rw [← h1, mem_map]
    filter_upwards [(κ x).tendsto_symm hx hV] with p hp using ⟨_, hp, rfl⟩

/-- Near a regular point the sign is constant. -/
theorem eventually_jacobianSign_eq (hf : ∀ᶠ y in 𝓝 x, SmoothAt κ f y)
    (h : jacobianSign κ f x ≠ 0) : ∀ᶠ y in 𝓝 x, jacobianSign κ f y = jacobianSign κ f x := by
  have hx := hκ.mem_source x
  have hf0 : ContDiffAt ℝ ∞ (f ∘ (κ x).symm) (κ x x) := hf.self_of_nhds
  have hc : ContinuousAt (fun p => (fderiv ℝ (f ∘ (κ x).symm) p).det) (κ x x) :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      (hf0.fderiv_right (m := 0) (by simp)).continuousAt
  have hs : ∀ᶠ p in 𝓝 (κ x x), SignType.sign (fderiv ℝ (f ∘ (κ x).symm) p).det =
      SignType.sign (fderiv ℝ (f ∘ (κ x).symm) (κ x x)).det := by
    rcases (jacobianSign_ne_zero_iff.1 h).lt_or_gt with h' | h'
    · filter_upwards [hc.eventually (eventually_lt_nhds h')] with p hp
      rw [sign_neg hp, sign_neg h']
    · filter_upwards [hc.eventually (eventually_gt_nhds h')] with p hp
      rw [sign_pos hp, sign_pos h']
  filter_upwards [hf, (κ x).open_source.mem_nhds hx, ((κ x).continuousAt hx).eventually hs] with
    y hy hys hyd
  rw [← hκ.sign_det hy hys, hyd, jacobianSign]

variable [FiniteDimensional ℝ E]

/-- Almost every value is regular over a compact set. -/
theorem ae_regular [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (hK : IsCompact K) (hf : ∀ x ∈ K, SmoothAt κ f x) :
    ∀ᵐ v ∂μ, ∀ x ∈ K, f x = v → jacobianSign κ f x ≠ 0 := by
  obtain ⟨T, -, hT⟩ := hK.elim_nhds_subcover (fun x => (κ x).source)
    fun x _ => (κ x).open_source.mem_nhds (hκ.mem_source x)
  have hnull : ∀ a ∈ T, ∀ᵐ v ∂μ, v ∉ (f ∘ (κ a).symm) ''
      {p | (κ a).symm p ∈ K ∧ p ∈ (κ a).target ∧ (fderiv ℝ (f ∘ (κ a).symm) p).det = 0} := by
    refine fun a _ => measure_eq_zero_iff_ae_notMem.1
      (addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (fun p hp => ?_) fun p hp => hp.2.2)
    have h := (hκ.smoothAt_iff ((κ a).map_target hp.2.1)).1 (hf _ hp.1)
    rw [(κ a).right_inv hp.2.1] at h
    exact (h.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  filter_upwards [(eventually_all_finset T).2 hnull] with v hv x hx hxv h0
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hT hx)
  refine hv a ha ⟨κ a x, ⟨by rwa [(κ a).left_inv hxa], (κ a).map_source hxa, ?_⟩, ?_⟩
  · have h := hκ.sign_det (hf x hx) hxa
    rw [h0] at h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · simp [sign_neg h'] at h
    · simp [sign_pos h'] at h
  · rw [Function.comp_apply, (κ a).left_inv hxa, hxv]

/-- Almost every value is not taken on the sphere of a coordinate ball. -/
theorem ae_ne_of_mem_sphere [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {r : ℝ} (hr : 0 < r) (hr' : closedBall (κ x₀ x₀) r ⊆ (κ x₀).target)
    (hf : ∀ p ∈ closedBall (κ x₀ x₀) r, SmoothAt κ f ((κ x₀).symm p)) :
    ∀ᵐ v ∂μ, ∀ p ∈ sphere (κ x₀ x₀) r, f ((κ x₀).symm p) ≠ v := by
  have h : μ ((f ∘ (κ x₀).symm) '' sphere (κ x₀ x₀) r) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ (fun p hp => ?_)
      (Measure.addHaar_sphere_of_ne_zero μ _ hr.ne')
    have hp' := sphere_subset_closedBall hp
    have h := (hκ.smoothAt_iff ((κ x₀).map_target (hr' hp'))).1 (hf p hp')
    rw [(κ x₀).right_inv (hr' hp')] at h
    exact (h.differentiableAt (by simp)).differentiableWithinAt
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with v hv p hp hpv
  exact hv ⟨p, hp, hpv⟩

variable [T2Space X]

/-- There are finitely many regular zeros in a compact set. -/
theorem finite_zeros (hK : IsCompact K) (hf : ∀ x ∈ K, SmoothAt κ f x)
    (hreg : ∀ x ∈ K, f x = 0 → jacobianSign κ f x ≠ 0) : (K ∩ f ⁻¹' {0}).Finite := by
  have hc : ContinuousOn f K := fun x hx => (hκ.continuousAt (hf x hx)).continuousWithinAt
  refine (hK.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton)
    inter_subset_left).finite (isDiscrete_iff_discreteTopology.2
      (discreteTopology_subtype_iff.2 fun x hx => ?_))
  obtain ⟨U, hU, hinj⟩ := (hκ.exists_injOn (hf x hx.1) (hreg x hx.1 hx.2)).1
  rw [← disjoint_iff, disjoint_principal_right]
  filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with y hy hyx hy0
  exact hyx (hinj hy (mem_of_mem_nhds hU) (hy0.2.trans hx.2.symm))

/-- **Values near zero**: they have as many preimages as zero, if the zeros are regular points in
the interior. -/
theorem eventually_count_sub_eq (hK : IsCompact K) (hf : ∀ x ∈ K, SmoothAt κ f x)
    (hint : ∀ x ∈ K, f x = 0 → x ∈ interior K)
    (hreg : ∀ x ∈ K, f x = 0 → jacobianSign κ f x ≠ 0) :
    ∀ᶠ v in 𝓝 (0 : E), count κ (fun x => f x - v) K = count κ f K := by
  have hfin := hκ.finite_zeros hK hf hreg
  have hc : ContinuousOn f K := fun x hx => (hκ.continuousAt (hf x hx)).continuousWithinAt
  obtain ⟨U, hU, hd⟩ := hfin.t2_separation
  -- small neighbourhoods of the zeros
  have hW : ∀ z ∈ K ∩ f ⁻¹' {0}, ∃ W ∈ 𝓝 z, IsOpen W ∧ W ⊆ U z ∧ W ⊆ K ∧ InjOn f W ∧
      ∀ y ∈ W, jacobianSign κ f y = jacobianSign κ f z := fun z hz => by
    have hzK := mem_interior_iff_mem_nhds.1 (hint z hz.1 hz.2)
    obtain ⟨V, hV, hinj⟩ := (hκ.exists_injOn (hf z hz.1) (hreg z hz.1 hz.2)).1
    obtain ⟨W, hW, hWo, hzW⟩ := mem_nhds_iff.1 (inter_mem (inter_mem ((hU z).2.mem_nhds (hU z).1)
      hzK) (inter_mem hV (hκ.eventually_jacobianSign_eq (mem_of_superset hzK hf)
        (hreg z hz.1 hz.2))))
    exact ⟨W, hWo.mem_nhds hzW, hWo, fun y hy => (hW hy).1.1, fun y hy => (hW hy).1.2,
      hinj.mono fun y hy => (hW hy).2.1, fun y hy => (hW hy).2.2⟩
  choose! W hWn hWo hWU hWK hWi hWs using hW
  have hC : IsCompact (K \ ⋃ z ∈ K ∩ f ⁻¹' {0}, W z) :=
    hK.diff (isOpen_biUnion hWo)
  have h0 : ∀ᶠ v in 𝓝 (0 : E), v ∉ f '' (K \ ⋃ z ∈ K ∩ f ⁻¹' {0}, W z) := by
    refine (hC.image_of_continuousOn (hc.mono sdiff_subset)).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨x, hx, hx0⟩
    exact hx.2 (mem_biUnion (show x ∈ K ∩ f ⁻¹' {0} from ⟨hx.1, hx0⟩)
      (mem_of_mem_nhds (hWn x ⟨hx.1, hx0⟩)))
  have h1 : ∀ᶠ v in 𝓝 (0 : E), ∀ z ∈ K ∩ f ⁻¹' {0}, v ∈ f '' W z :=
    (eventually_all_finite hfin).2 fun z hz => by
      have := (hκ.exists_injOn (hf z hz.1) (hreg z hz.1 hz.2)).2 _ (hWn z hz)
      rwa [show f z = 0 from hz.2] at this
  filter_upwards [h0, h1] with v hv0 hv1
  choose! e he hev using hv1
  rw [count, count]
  refine (finsum_mem_eq_of_bijOn e ⟨fun z hz => ?_, fun z hz z' hz' hzz => ?_, fun y hy => ?_⟩
    fun z hz => ?_).symm
  · exact ⟨hWK z hz (he z hz), sub_eq_zero.2 (hev z hz)⟩
  · by_contra hne
    exact disjoint_left.1 (hd hz hz' hne) (hWU z hz (he z hz)) (hzz ▸ hWU z' hz' (he z' hz'))
  · have hyW : y ∈ ⋃ z ∈ K ∩ f ⁻¹' {0}, W z := by
      by_contra h
      exact hv0 ⟨y, ⟨hy.1, h⟩, sub_eq_zero.1 hy.2⟩
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 hyW
    exact ⟨z, hz, hWi z hz (he z hz) hyz ((hev z hz).trans (sub_eq_zero.1 hy.2).symm)⟩
  · rw [jacobianSign_sub_const, hWs z hz _ (he z hz)]

/-- **A change in one ball** keeps the count. -/
theorem count_eq_of_eqOn_compl (hK : IsCompact K) {r : ℝ} (hr : 0 < r)
    (hr' : closedBall (κ x₀ x₀) r ⊆ (κ x₀).target)
    (hrK : ∀ p ∈ closedBall (κ x₀ x₀) r, (κ x₀).symm p ∈ K) (hf : ∀ x ∈ K, SmoothAt κ f x)
    (hg : ∀ x ∈ K, SmoothAt κ g x)
    (heq : ∀ x ∉ (κ x₀).symm '' closedBall (κ x₀ x₀) (r / 2), g x = f x)
    (hs : ∀ p ∈ sphere (κ x₀ x₀) r, f ((κ x₀).symm p) ≠ 0)
    (hfr : ∀ x ∈ K, f x = 0 → jacobianSign κ f x ≠ 0)
    (hgr : ∀ x ∈ K, g x = 0 → jacobianSign κ g x ≠ 0) : count κ f K = count κ g K := by
  set c := κ x₀ x₀
  set B := (κ x₀).symm '' ball c r
  have hsub : closedBall c (r / 2) ⊆ ball c r := closedBall_subset_ball (by linarith)
  have hBt : ball c r ⊆ (κ x₀).target := ball_subset_closedBall.trans hr'
  have hL : IsClosed ((κ x₀).symm '' closedBall c (r / 2)) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      ((κ x₀).continuousOn_symm.mono (hsub.trans hBt))).isClosed
  have hgerm : ∀ x ∉ B, g =ᶠ[𝓝 x] f := fun x hx => by
    filter_upwards [hL.isOpen_compl.mem_nhds fun h => hx (image_mono hsub h)] with y hy
      using heq y hy
  -- the part in the ball, in coordinates
  have hball : ∀ h : X → E, (∀ x ∈ K, SmoothAt κ h x) →
      ∑ᶠ x ∈ K ∩ h ⁻¹' {0} ∩ B, jacobianSign κ h x =
        ∑ᶠ p ∈ ball c r ∩ (h ∘ (κ x₀).symm) ⁻¹' {0},
          (SignType.sign (fderiv ℝ (h ∘ (κ x₀).symm) p).det : ℤ) := by
    intro h hh
    refine (finsum_mem_eq_of_bijOn (κ x₀).symm ⟨?_, (κ x₀).symm.injOn.mono fun p hp => hBt hp.1,
      ?_⟩ fun p hp => ?_).symm
    · exact fun p hp => ⟨⟨hrK p (ball_subset_closedBall hp.1), hp.2⟩, p, hp.1, rfl⟩
    · rintro x ⟨hx, p, hp, rfl⟩
      exact ⟨p, ⟨hp, hx.2⟩, rfl⟩
    · have := hκ.sign_det (hh _ (hrK p (ball_subset_closedBall hp.1)))
        ((κ x₀).map_target (hBt hp.1))
      rwa [(κ x₀).right_inv (hBt hp.1)] at this
  have hsm : ∀ h : X → E, (∀ x ∈ K, SmoothAt κ h x) →
      ContDiffOn ℝ ∞ (h ∘ (κ x₀).symm) (closedBall c r) := fun h hh p hp => by
    have := (hκ.smoothAt_iff ((κ x₀).map_target (hr' hp))).1 (hh _ (hrK p hp))
    rw [(κ x₀).right_inv (hr' hp)] at this
    exact this.contDiffWithinAt
  have hdet : ∀ h : X → E, (∀ x ∈ K, SmoothAt κ h x) →
      (∀ x ∈ K, h x = 0 → jacobianSign κ h x ≠ 0) →
      ∀ p ∈ ball c r, (h ∘ (κ x₀).symm) p = 0 → (fderiv ℝ (h ∘ (κ x₀).symm) p).det ≠ 0 := by
    intro h hh hreg p hp h0 hd
    have hpK := hrK p (ball_subset_closedBall hp)
    have := hκ.sign_det (hh _ hpK) ((κ x₀).map_target (hBt hp))
    rw [(κ x₀).right_inv (hBt hp), hd, sign_zero] at this
    exact hreg _ hpK h0 this.symm
  rw [count, count, ← finsum_mem_inter_add_sdiff B (hκ.finite_zeros hK hf hfr),
    ← finsum_mem_inter_add_sdiff B (hκ.finite_zeros hK hg hgr)]
  congr 1
  · rw [hball f hf, hball g hg]
    refine Degree.finsum_sign_det_eq_of_eqOn_closedBall (V := closedBall c r)
      (K := closedBall c (r / 2)) subset_rfl (hsm f hf) (hsm g hg) (isCompact_closedBall _ _) hsub
      (fun p hp hpL => heq _ ?_) hs (hdet f hf hfr) (hdet g hg hgr)
    rintro ⟨q, hq, hqp⟩
    exact hpL ((κ x₀).symm.injOn (hBt (hsub hq)) (hr' hp) hqp ▸ hq)
  · refine finsum_mem_congr (ext fun x => ?_) fun x hx =>
      (hκ.jacobianSign_congr (hgerm x hx.2)).symm
    refine and_congr_left fun hx => and_congr_right fun _ => ?_
    simp only [mem_preimage, mem_singleton_iff, (hgerm x hx).eq_of_nhds]

/-- **From `f` to `g` ball by ball**: some function `σ` with values in `[0, 1]` is one near the
centres of given balls, and `f` and `f + σ (g - f)` take almost every value equally often. -/
theorem exists_interpolation [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (hK : IsCompact K) (hf : ∀ x ∈ K, SmoothAt κ f x)
    (hg : ∀ x ∈ K, SmoothAt κ g x) {ρ : X → X → ℝ} {r : X → ℝ} (T : Finset X)
    (hr : ∀ a ∈ T, 0 < r a ∧ closedBall (κ a a) (r a) ⊆ (κ a).target ∧
      ∀ p ∈ closedBall (κ a a) (r a), (κ a).symm p ∈ K)
    (hρ : ∀ a ∈ T, (∀ x, SmoothAt κ (ρ a) x) ∧ (∀ x, ρ a x ∈ Icc (0 : ℝ) 1) ∧
      ∀ x ∉ (κ a).symm '' closedBall (κ a a) (r a / 2), ρ a x = 0) :
    ∃ σ : X → ℝ, (∀ x, SmoothAt κ σ x) ∧ (∀ x, σ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ a ∈ T, ∀ x, ρ a x = 1 → σ x = 1) ∧ ∀ᵐ v ∂μ, count κ (fun x => f x - v) K =
        count κ (fun x => f x + σ x • (g x - f x) - v) K := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun x => contDiffAt_const, by simp, by simp, by simp⟩
  | insert a T ha ih =>
    obtain ⟨σ, hσ, hσI, hσ1, hσv⟩ := ih (fun b hb => hr b (Finset.mem_insert_of_mem hb))
      fun b hb => hρ b (Finset.mem_insert_of_mem hb)
    obtain ⟨hra, hrt, hrK⟩ := hr a (Finset.mem_insert_self a T)
    obtain ⟨hρa, hρI, hρ0⟩ := hρ a (Finset.mem_insert_self a T)
    let τ : X → ℝ := fun x => σ x + ρ a x * (1 - σ x)
    have hτ : ∀ x, SmoothAt κ τ x := fun x =>
      ContDiffAt.add (hσ x) (ContDiffAt.mul (hρa x) (ContDiffAt.sub contDiffAt_const (hσ x)))
    refine ⟨τ, hτ, fun x => ?_, fun b hb x hx => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hσI x
      obtain ⟨h3, h4⟩ := hρI x
      exact ⟨by simp only [τ]; nlinarith, by simp only [τ]; nlinarith⟩
    · rcases Finset.mem_insert.1 hb with rfl | hb
      · simp only [τ, hx]
        ring
      · simp only [τ, hσ1 b hb x hx]
        ring
    have hh : ∀ θ : X → ℝ, (∀ x, SmoothAt κ θ x) → ∀ v, ∀ x ∈ K,
        SmoothAt κ (fun x => f x + θ x • (g x - f x) - v) x := fun θ hθ v x hx =>
      (hθ x).interpolation (hf x hx) (hg x hx) v
    have hh0 : ∀ θ : X → ℝ, (∀ x, SmoothAt κ θ x) → ∀ x ∈ K,
        SmoothAt κ (fun x => f x + θ x • (g x - f x)) x := fun θ hθ x hx => by
      simpa using hh θ hθ 0 x hx
    filter_upwards [hσv, hκ.ae_regular μ hK (hh0 σ hσ), hκ.ae_regular μ hK (hh0 τ hτ),
      hκ.ae_ne_of_mem_sphere μ hra hrt fun p hp => hh0 σ hσ _ (hrK p hp)] with v h1 h2 h3 h4
    rw [h1]
    refine hκ.count_eq_of_eqOn_compl hK hra hrt hrK (hh σ hσ v) (hh τ hτ v) (fun x hx => ?_)
      (fun p hp => sub_ne_zero.2 (h4 p hp)) (fun x hx h0 => ?_) fun x hx h0 => ?_
    · simp [τ, hρ0 x hx]
    · rw [jacobianSign_sub_const]
      exact h2 x hx (sub_eq_zero.1 h0)
    · rw [jacobianSign_sub_const]
      exact h3 x hx (sub_eq_zero.1 h0)

/-- **The count along a segment**: if the zeros of the maps `f + s (g - f)` in a compact set lie in
its interior, and those of `f` and `g` are regular, both have as many, with signs. -/
theorem count_eq_of_segment (hK : IsCompact K) (hf : ∀ x ∈ K, SmoothAt κ f x)
    (hg : ∀ x ∈ K, SmoothAt κ g x)
    (hseg : ∀ x ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, f x + s • (g x - f x) = 0 → x ∈ interior K)
    (hfr : ∀ x ∈ K, f x = 0 → jacobianSign κ f x ≠ 0)
    (hgr : ∀ x ∈ K, g x = 0 → jacobianSign κ g x ≠ 0) : count κ f K = count κ g K := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  have hfc : ContinuousOn f K := fun x hx => (hκ.continuousAt (hf x hx)).continuousWithinAt
  have hgc : ContinuousOn g K := fun x hx => (hκ.continuousAt (hg x hx)).continuousWithinAt
  -- the zeros of all maps of the segment
  let Z : Set X := Prod.snd '' ((Icc (0 : ℝ) 1 ×ˢ K) ∩
    (fun q : ℝ × X => f q.2 + q.1 • (g q.2 - f q.2)) ⁻¹' {0})
  have hZmem : ∀ x ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, f x + s • (g x - f x) = 0 → x ∈ Z :=
    fun x hx s hs h => ⟨(s, x), ⟨⟨hs, hx⟩, h⟩, rfl⟩
  have hZK : ∀ x ∈ Z, x ∈ interior K := by
    rintro _ ⟨⟨s, x⟩, ⟨⟨hs, hx⟩, h⟩, rfl⟩
    exact hseg x hx s hs h
  have hZ : IsCompact Z := by
    have hI : IsCompact (Icc (0 : ℝ) 1 ×ˢ K) := isCompact_Icc.prod hK
    have hc : ContinuousOn (fun q : ℝ × X => f q.2 + q.1 • (g q.2 - f q.2))
        (Icc (0 : ℝ) 1 ×ˢ K) := by
      have h2 : MapsTo Prod.snd (Icc (0 : ℝ) 1 ×ˢ K) K := fun q hq => hq.2
      exact (hfc.comp continuousOn_snd h2).add (continuousOn_fst.smul
        ((hgc.comp continuousOn_snd h2).sub (hfc.comp continuousOn_snd h2)))
    exact (hI.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hI.isClosed isClosed_singleton)
      inter_subset_left).image continuous_snd
  -- balls and bump functions
  have hball : ∀ z ∈ Z, ∃ r, 0 < r ∧ closedBall (κ z z) r ⊆ (κ z).target ∧
      ∀ p ∈ closedBall (κ z z) r, (κ z).symm p ∈ K := fun z hz => by
    have h1 := (κ z).open_target.mem_nhds ((κ z).map_source (hκ.mem_source z))
    have h2 := (κ z).tendsto_symm (hκ.mem_source z) (mem_interior_iff_mem_nhds.1 (hZK z hz))
    obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem h1 h2)
    exact ⟨r, hr, fun p hp => (h hp).1, fun p hp => (h hp).2⟩
  choose! r hr using hball
  choose! ρ hρ using fun z (hz : z ∈ Z) => hκ.exists_bump (hr z hz).1 (hr z hz).2.1
  obtain ⟨T, hTZ, hT⟩ := hZ.elim_nhds_subcover (fun z => interior {x | ρ z x = 1})
    fun z hz => interior_mem_nhds.2 (hρ z hz).2.2.1
  obtain ⟨σ, hσ, hσI, hσ1, hσv⟩ := hκ.exists_interpolation μ hK hf hg T
    (fun a ha => hr a (hTZ a ha)) fun a ha => ⟨(hρ a (hTZ a ha)).1, (hρ a (hTZ a ha)).2.1,
      (hρ a (hTZ a ha)).2.2.2⟩
  set h : X → E := fun x => f x + σ x • (g x - f x) with hh
  have hhK : ∀ x ∈ K, SmoothAt κ h x := fun x hx => by
    simpa using (hσ x).interpolation (hf x hx) (hg x hx) 0
  have hgerm : ∀ x ∈ Z, h =ᶠ[𝓝 x] g := fun x hx => by
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hT hx)
    filter_upwards [isOpen_interior.mem_nhds hxa] with y hy
    have hy1 : y ∈ {x | ρ a x = 1} := interior_subset hy
    simp [hh, hσ1 a ha y hy1]
  have hgZ : ∀ x ∈ K, g x = 0 → x ∈ Z := fun x hx h0 =>
    hZmem x hx 1 (right_mem_Icc.2 zero_le_one) (by simp [h0])
  have hcount : count κ h K = count κ g K := by
    refine finsum_mem_congr (ext fun x => and_congr_right fun hx => ?_) fun x hx =>
      hκ.jacobianSign_congr (hgerm x (hgZ x hx.1 hx.2))
    simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun h0 => (hgerm x (hZmem x hx _ (hσI x) h0)).eq_of_nhds ▸ h0,
      fun h0 => (hgerm x (hgZ x hx h0)).eq_of_nhds.trans h0⟩
  have h1 := hκ.eventually_count_sub_eq hK hf (fun x hx h0 => hseg x hx 0
    (left_mem_Icc.2 zero_le_one) (by simp [h0])) hfr
  have h2 := hκ.eventually_count_sub_eq hK hhK (fun x hx h0 => hseg x hx _ (hσI x) h0)
    fun x hx h0 => by
      have hxZ := hZmem x hx _ (hσI x) h0
      rw [hκ.jacobianSign_congr (hgerm x hxZ)]
      exact hgr x hx ((hgerm x hxZ).eq_of_nhds ▸ h0)
  obtain ⟨v, hv, h3⟩ := (Measure.dense_of_ae hσv).inter_nhds_nonempty (h1.and h2)
  rw [← h3.1, ← hcount, ← h3.2]
  exact hv

end IsOrientedAtlas

end SignedZeros
