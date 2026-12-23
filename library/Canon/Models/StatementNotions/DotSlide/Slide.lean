/-
Sliding a dot along a surface.
-/
import Canon.Models.StatementNotions.DotSlide.Straight

/-!
# Dot slides

Two diagrams dotted on one diagram, with the centres of the dots in one connected part of the
surface off its boundary, have the same value: straight diagrams are made small in their charts,
turned to any other chart at the same centre and translated inside a chart, so the set of the
centres of the straight diagrams of one value is open and closed, and two straight diagrams with
one centre have the same value.

## Main results

* `Lasagna.Theory.of_evaluate_eq_of_slide`.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Function Filter Module Metric

noncomputable section

namespace Lasagna

universe v w

namespace DotSlide

/-- The vectors tangent to the surface in a sheet chart are those of the plane. -/
theorem IsSheetChart.exists_of_mem_tangentPlane {S : SurfaceInSpace} {O W : Set Space}
    {Ψ : Space → Space} (h : IsSheetChart S O Ψ W) {x v : Space} (hx : x ∈ W)
    (hxP : x ∈ flatPlane) (hv : v ∈ tangentPlane S (Ψ x)) :
    ∃ a ∈ flatPlane, fderiv ℝ Ψ x a = v := by
  have h0 : EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ flatPlane := by simp [mem_flatPlane]
  have h1 : EuclideanSpace.single (1 : Fin 4) (1 : ℝ) ∈ flatPlane := by simp [mem_flatPlane]
  have hq := (h.frames_iff x hx hxP _ _).2 ⟨_, h0, _, h1, rfl, rfl, by simp [planeDet]⟩
  rw [show tangentPlane S (Ψ x) = _ from tangentPlane_eq_span hq] at hv
  change v ∈ Submodule.span ℝ ({fderiv ℝ Ψ x (EuclideanSpace.single 0 1),
    fderiv ℝ Ψ x (EuclideanSpace.single 1 1)} : Set Space) at hv
  rw [Submodule.mem_span_pair] at hv
  obtain ⟨a, b, rfl⟩ := hv
  exact ⟨_, flatPlane.add_mem (flatPlane.smul_mem a h0) (flatPlane.smul_mem b h1),
    by rw [map_add, map_smul, map_smul]⟩

/-- The chart seen from a point of the plane at another scale. -/
theorem IsSheetChart.dilate {S : SurfaceInSpace} {O W : Set Space} {Ψ : Space → Space}
    (h : IsSheetChart S O Ψ W) {r : ℝ} (hr : 0 < r) {w : Space} (hw : w ∈ flatPlane) :
    IsSheetChart S O (fun x => Ψ (r • x + w)) ((fun x => r • x + w) ⁻¹' W) := by
  have hP : ∀ x, r • x + w ∈ flatPlane ↔ x ∈ flatPlane := fun x => by
    rw [flatPlane.add_mem_iff_left hw, flatPlane.smul_mem_iff hr.ne']
  have haff : ∀ x, HasFDerivAt (fun y : Space => r • y + w)
      (r • ContinuousLinearMap.id ℝ Space) x := fun x =>
    ((hasFDerivAt_id x).const_smul r).add_const w
  have hd : ∀ x, r • x + w ∈ W → ∀ v,
      fderiv ℝ (fun y => Ψ (r • y + w)) x v = fderiv ℝ Ψ (r • x + w) (r • v) := fun x hx v => by
    have e : HasFDerivAt (fun y => Ψ (r • y + w))
        ((fderiv ℝ Ψ (r • x + w)).comp (r • ContinuousLinearMap.id ℝ Space)) x :=
      (h.differentiableAt hx).hasFDerivAt.comp x (haff x)
    rw [e.fderiv]
    rfl
  have hdet : ∀ x, r • x + w ∈ W → 0 < (fderiv ℝ (fun y => Ψ (r • y + w)) x).det := fun x hx => by
    have e : fderiv ℝ (fun y => Ψ (r • y + w)) x =
        (fderiv ℝ Ψ (r • x + w)).comp (r • ContinuousLinearMap.id ℝ Space) :=
      ContinuousLinearMap.ext (hd x hx)
    show 0 < LinearMap.det _
    rw [e, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    refine mul_pos (h.det_pos _ hx) ?_
    rw [ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id, LinearMap.det_smul,
      LinearMap.det_id, mul_one]
    positivity
  refine ⟨h.isOpen.preimage (by fun_prop), h.contDiffOn.comp (by fun_prop) (mapsTo_preimage _ _),
    fun a ha b hb e => smul_right_injective Space hr.ne' (add_right_cancel (h.injOn ha hb e)),
    fun x hx => ?_, hdet, fun x hx => h.mapsTo hx, fun x hx => (h.mem_iff _ hx).trans (hP x),
    fun x hx hxP v v' => ?_, fun x hx hxP => ?_⟩
  · have hi : Injective (fderiv ℝ (fun y => Ψ (r • y + w)) x) := fun a b e => by
      rw [hd x hx, hd x hx] at e
      exact smul_right_injective Space hr.ne' ((h.bijective_fderiv _ hx).1 e)
    exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  · rw [h.frames_iff _ hx ((hP x).2 hxP)]
    constructor
    · rintro ⟨a, ha, b, hb, rfl, rfl, hab⟩
      refine ⟨r⁻¹ • a, flatPlane.smul_mem _ ha, r⁻¹ • b, flatPlane.smul_mem _ hb,
        by rw [hd x hx, smul_inv_smul₀ hr.ne'], by rw [hd x hx, smul_inv_smul₀ hr.ne'], ?_⟩
      have : planeDet (r⁻¹ • a) (r⁻¹ • b) = r⁻¹ ^ 2 * planeDet a b := by simp [planeDet]; ring
      rw [this]
      positivity
    · rintro ⟨a, ha, b, hb, rfl, rfl, hab⟩
      refine ⟨r • a, flatPlane.smul_mem _ ha, r • b, flatPlane.smul_mem _ hb, (hd x hx a).symm,
        (hd x hx b).symm, ?_⟩
      have : planeDet (r • a) (r • b) = r ^ 2 * planeDet a b := by simp [planeDet]; ring
      rw [this]
      positivity
  · obtain ⟨u, hu3, hu2, hu⟩ := h.normal _ hx ((hP x).2 hxP)
    refine ⟨r⁻¹ • u, by simp [hu3], by simpa using mul_pos (inv_pos.2 hr) hu2, ?_⟩
    rw [hd x hx, smul_inv_smul₀ hr.ne']
    exact hu

/-- The determinant of a linear map which keeps the plane and carries `e₂` into the hyperplane. -/
theorem det_eq_planeDet_mul (A : Space →L[ℝ] Space) (hP : ∀ a ∈ flatPlane, A a ∈ flatPlane)
    (hn : A planeNormal 3 = 0) :
    A.det = planeDet (A (EuclideanSpace.single 0 1)) (A (EuclideanSpace.single 1 1)) *
      A planeNormal 2 * A (EuclideanSpace.single 3 1) 3 := by
  have h0 := hP _ (show EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ flatPlane by
    simp [mem_flatPlane])
  have h1 := hP _ (show EuclideanSpace.single (1 : Fin 4) (1 : ℝ) ∈ flatPlane by
    simp [mem_flatPlane])
  show LinearMap.det (A : Space →ₗ[ℝ] Space) = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, Matrix.det_succ_row_zero]
  simp only [planeNormal] at hn
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, LinearMap.toMatrix_apply, Fin.succAbove,
    planeDet, planeNormal, h0.1, h0.2, h1.1, h1.2, hn]
  ring

/-- **Turning.**  Two sheet charts with the same centre agree near it after a slide. -/
theorem exists_slide_of_centre_eq {S : SurfaceInSpace} {O W W' : Set Space}
    {Ψ Ψ' : Space → Space} (h : IsSheetChart S O Ψ W) (h' : IsSheetChart S O Ψ' W')
    (h0 : (0 : Space) ∈ W) (h0' : (0 : Space) ∈ W') (e0 : Ψ 0 = Ψ' 0) :
    ∃ f : Space ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ Space, IsSlide S O f ∧
      ∀ᶠ y in 𝓝 (0 : Space), f (Ψ y) = Ψ' y := by
  obtain ⟨hVo, hinv⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv h.isOpen h.contDiffOn
    h.injOn h.bijective_fderiv
  set V : Set Space := W' ∩ Ψ' ⁻¹' (Ψ '' W)
  have hV : IsOpen V := h'.contDiffOn.continuousOn.isOpen_inter_preimage h'.isOpen hVo
  set H : Space → Space := fun y => invFunOn Ψ W (Ψ' y)
  have h0V : (0 : Space) ∈ V := ⟨h0', 0, h0, e0⟩
  have hH : ContDiffOn ℝ ∞ H V := hinv.comp (h'.contDiffOn.mono inter_subset_left) fun y hy => hy.2
  have hΨH : ∀ y ∈ V, Ψ (H y) = Ψ' y := fun y hy => invFunOn_eq hy.2
  have hHW : ∀ y ∈ V, H y ∈ W := fun y hy => invFunOn_mem hy.2
  have hH0 : H 0 = 0 := h.injOn (hHW 0 h0V) h0 ((hΨH 0 h0V).trans e0.symm)
  have hHd : ∀ y ∈ V, DifferentiableAt ℝ H y := fun y hy =>
    (hH.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)
  have hD : ∀ y ∈ V, fderiv ℝ Ψ' y = (fderiv ℝ Ψ (H y)).comp (fderiv ℝ H y) := fun y hy => by
    rw [← fderiv_comp y (h.differentiableAt (hHW y hy)) (hHd y hy)]
    refine EventuallyEq.fderiv_eq ?_
    filter_upwards [hV.mem_nhds hy] with z hz using (hΨH z hz).symm
  have hP : ∀ y ∈ V, y ∈ flatPlane → H y ∈ flatPlane := fun y hy hyP => by
    rw [← h.mem_iff _ (hHW y hy), hΨH y hy]
    exact (h'.mem_iff y hy.1).2 hyP
  have hn : ∀ y ∈ V, y ∈ flatPlane →
      fderiv ℝ H y planeNormal 3 = 0 ∧ 0 < fderiv ℝ H y planeNormal 2 := by
    intro y hy hyP
    have hpn := h'.isPositiveNormal hy.1 hyP (v := planeNormal) (by simp [planeNormal])
      (by simp [planeNormal])
    rw [hD y hy, ← hΨH y hy] at hpn
    obtain ⟨u, hu3, hu2, hu⟩ := h.normal _ (hHW y hy) (hP y hy hyP)
    obtain ⟨c, hc, hcm⟩ := hpn _ hu
    rw [ContinuousLinearMap.comp_apply, ← map_smul, ← map_sub] at hcm
    obtain ⟨a, ha, he⟩ := h.exists_of_mem_tangentPlane (hHW y hy) (hP y hy hyP) hcm
    rw [(h.bijective_fderiv _ (hHW y hy)).1 he] at ha
    have a2 := ha.1
    have a3 := ha.2
    simp [hu3] at a2 a3
    refine ⟨a3, ?_⟩
    nlinarith [mul_pos hc hu2]
  set A := fderiv ℝ H 0
  have hPA : ∀ a ∈ flatPlane, A a ∈ flatPlane := fun a ha =>
    fderiv_mem_of_mapsTo (hHd 0 h0V) flatPlane.zero_mem
      (by filter_upwards [hV.mem_nhds h0V] with z hz using hP z hz) ha
  have hAinj : Injective A := fun a b e => (h'.bijective_fderiv 0 h0').1 (by
    rw [hD 0 h0V, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e])
  obtain ⟨hn3, hn2⟩ := hn 0 h0V flatPlane.zero_mem
  have hdetP : 0 < planeDet (A (EuclideanSpace.single 0 1)) (A (EuclideanSpace.single 1 1)) := by
    have hq := (h'.frames_iff 0 h0' flatPlane.zero_mem (fderiv ℝ Ψ' 0 (EuclideanSpace.single 0 1))
      (fderiv ℝ Ψ' 0 (EuclideanSpace.single 1 1))).2
      ⟨_, by simp [mem_flatPlane], _, by simp [mem_flatPlane], rfl, rfl, by simp [planeDet]⟩
    rw [← e0, h.frames_iff 0 h0 flatPlane.zero_mem, hD 0 h0V, hH0] at hq
    obtain ⟨a, -, b, -, ha, hb, hab⟩ := hq
    rw [(h.bijective_fderiv 0 h0).1 ha, (h.bijective_fderiv 0 h0).1 hb] at hab
    exact hab
  have hl : 0 < A (EuclideanSpace.single 3 1) 3 := by
    have hdetA : 0 < A.det := by
      have hd' := h'.det_pos 0 h0'
      rw [ContinuousLinearMap.det, hD 0 h0V, ContinuousLinearMap.toLinearMap_comp,
        LinearMap.det_comp] at hd'
      exact pos_of_mul_pos_right hd' (h.det_pos _ (hHW 0 h0V)).le
    rw [det_eq_planeDet_mul A hPA hn3] at hdetA
    exact pos_of_mul_pos_right hdetA (mul_pos hdetP hn2).le
  obtain ⟨Θ₁, hΘ₁, hΘ₁A⟩ :=
    exists_sheetFamily_linear ⟨hPA, hn3, hdetP, hn2, hl⟩ h.isOpen h0
  -- what is left has the identity as differential
  set e : Space ≃L[ℝ] Space := (LinearEquiv.ofBijective (A : Space →ₗ[ℝ] Space)
    ⟨hAinj, LinearMap.injective_iff_surjective.1 hAinj⟩).toContinuousLinearEquiv
  have heA : (e : Space →L[ℝ] Space) = A := rfl
  set G : Space → Space := fun y => e.symm (H y)
  have hGd : ∀ y ∈ V, fderiv ℝ G y = (e.symm : Space →L[ℝ] Space).comp (fderiv ℝ H y) :=
    fun y hy => ((e.symm : Space →L[ℝ] Space).hasFDerivAt.comp y (hHd y hy).hasFDerivAt).fderiv
  have heP : ∀ v ∈ flatPlane, e.symm v ∈ flatPlane := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := exists_preimage_mem (L := (A : Space →ₗ[ℝ] Space)) hAinj hPA hv
    show e.symm (A a) ∈ flatPlane
    rwa [show e.symm (A a) = a from e.symm_apply_apply a]
  have hlast : ∀ v, A v 3 = v 3 * A (EuclideanSpace.single 3 1) 3 := fun v => by
    have hv : v = (v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ)) +
        v 2 • planeNormal + v 3 • EuclideanSpace.single 3 (1 : ℝ) := by
      ext i
      fin_cases i <;> simp [planeNormal]
    conv_lhs => rw [hv]
    have a0 := (hPA _ (show EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ flatPlane by
      simp [mem_flatPlane])).2
    have a1 := (hPA _ (show EuclideanSpace.single (1 : Fin 4) (1 : ℝ) ∈ flatPlane by
      simp [mem_flatPlane])).2
    simp [a0, a1, show A planeNormal 3 = 0 from hn3]
  obtain ⟨Θ₂, hΘ₂, hΘ₂G⟩ := exists_sheetFamily_germ hV h0V (G := G)
    ((e.symm : Space →L[ℝ] Space).contDiff.comp_contDiffOn hH) (by simp [G, hH0])
    (by
      rw [hGd 0 h0V]
      exact ContinuousLinearMap.ext fun v => e.symm_apply_apply v)
    (fun y hy hyP => heP _ (hP y hy hyP))
    (fun y hy hyP => by
      rw [hGd y hy]
      have := hlast (e.symm (fderiv ℝ H y planeNormal))
      rw [show A (e.symm (fderiv ℝ H y planeNormal)) = fderiv ℝ H y planeNormal from
        e.apply_symm_apply _, (hn y hy hyP).1] at this
      exact (mul_eq_zero.1 this.symm).resolve_right hl.ne')
    h.isOpen h0
  obtain ⟨f, hf, hfΨ⟩ := h.exists_slide (hΘ₁.comp hΘ₂)
  refine ⟨f, hf, ?_⟩
  have hc : Tendsto G (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt G 0 := e.symm.continuous.continuousAt.comp (hHd 0 h0V).continuousAt
    simpa [G, hH0] using hc.tendsto
  filter_upwards [hΘ₂G, hc.eventually hΘ₁A, h.isOpen.mem_nhds h0, hV.mem_nhds h0V]
    with y hy hy' hyW hyV
  show f (Ψ y) = Ψ' y
  rw [hfΨ y hyW]
  show Ψ (Θ₁ 1 (Θ₂ 1 y)) = Ψ' y
  rw [hy, hy', show A (G y) = H y from e.apply_symm_apply _, hΨH y hyV]

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink} {E₀ : Diagram L T}
  {D D' : Diagram (fun b : Option ι => b.elim roundUnknot L) T}
  {Ψ Ψ' : Space → Space} {W W' : Set Space}

variable {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N) [Fintype ι]
  [LinearOrder (Option ι)] (d : Option ι → ℤ × ℤ)
  (lab : ∀ b, A.space (b.elim roundUnknot L) (d b))

/-- A path of translations and scalings inside a chart gives a slide. -/
theorem exists_slide_of_affine {S : SurfaceInSpace} {O : Set Space} (h : IsSheetChart S O Ψ W)
    {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') {w w' : Space} (hw : w ∈ flatPlane) (hw' : w' ∈ flatPlane)
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : Space) 1,
      ((1 - s) * r + s * r') • y + ((1 - s) • w + s • w') ∈ W) :
    ∃ f : Space ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ Space, IsSlide S O f ∧
      ∀ y ∈ closedBall (0 : Space) 1, f (Ψ (r • y + w)) = Ψ (r' • y + w') := by
  -- the path `x ↦ k s • (x - w) + (1 - s) • w + s • w'` with `k` from `1` to `r' / r`
  let k : ℝ → ℝ := fun s => (1 - s) + s * (r' / r)
  obtain ⟨Θ, hΘ, hag⟩ := exists_sheetFamily_affine
    (K := (fun y => r • y + w) '' closedBall (0 : Space) 1) (O := W)
    ((isCompact_closedBall 0 1).image (by fun_prop)) h.isOpen (fun s => k s • LinearMap.id)
    (fun s => (1 - s) • w + s • w' - k s • w)
    (by simp only [LinearMap.smul_apply, LinearMap.id_apply, k]; fun_prop)
    (fun x => by simp [k])
    (fun s hs => by
      have hk : 0 < k s := by
        rcases hs.1.eq_or_lt with rfl | h'
        · simp [k]
        · exact add_pos_of_nonneg_of_pos (by linarith [hs.2]) (mul_pos h' (div_pos hr' hr))
      exact fun a b e => smul_right_injective Space hk.ne' e)
    (fun s a ha => flatPlane.smul_mem _ ha) (fun s a ha => flatHyperplane.smul_mem _ ha)
    (fun s => flatPlane.sub_mem (flatPlane.add_mem (flatPlane.smul_mem _ hw)
      (flatPlane.smul_mem _ hw')) (flatPlane.smul_mem _ hw))
    (by
      rintro s hs _ ⟨y, hy, rfl⟩
      convert hseg s hs y hy using 1
      simp only [LinearMap.smul_apply, LinearMap.id_apply, k]
      match_scalars <;> field_simp
      ring)
  obtain ⟨f, hf, hfΨ⟩ := h.exists_slide hΘ
  refine ⟨f, hf, fun y hy => ?_⟩
  have hyW : r • y + w ∈ W := by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩ y hy
  rw [hfΨ _ hyW, hag.self_of_nhdsSet (r • y + w) (mem_image_of_mem _ hy)]
  congr 1
  simp only [LinearMap.smul_apply, LinearMap.id_apply, k]
  match_scalars <;> field_simp <;> ring

/-- **Shrinking.**  A straight diagram may be made smaller in its chart. -/
theorem IsStraightDot.exists_scaled (h : IsStraightDot E₀ D Ψ W) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) :
    ∃ D', IsStraightDot E₀ D' (fun x => Ψ (r • x + 0)) ((fun x => r • x + 0) ⁻¹' W) ∧
      value A d lab D' = value A d lab D := by
  have hball : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ y ∈ closedBall (0 : Space) 1, t • y + 0 ∈ W :=
    fun t ht ht1 y hy => h.subset (by
      rw [add_zero, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht]
      exact mul_le_one₀ ht1 (norm_nonneg _) (mem_closedBall_zero_iff.1 hy))
  obtain ⟨f, hf, hfΨ⟩ := exists_slide_of_affine h.chart one_pos hr flatPlane.zero_mem
    flatPlane.zero_mem fun s hs y hy => by
      rw [smul_zero, smul_zero, add_zero]
      exact hball _ (by nlinarith [hs.1, hs.2]) (by nlinarith [hs.1, hs.2]) y hy
  exact h.exists_slid A d lab hf (h.chart.dilate hr flatPlane.zero_mem)
    (fun y hy => hball r hr.le hr1 y hy) fun y hy => by simpa using hfΨ y hy

/-- **Changing the chart.**  Near its centre a straight diagram is straight in every chart there. -/
theorem IsStraightDot.exists_rechart (h : IsStraightDot E₀ D Ψ W)
    (h' : IsSheetChart E₀.surface (freeRegion E₀) Ψ' W') (h0' : (0 : Space) ∈ W')
    (e0 : Ψ 0 = Ψ' 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ r, 0 < r → r ≤ ε →
      ∃ D', IsStraightDot E₀ D' (fun x => Ψ' (r • x + 0)) ((fun x => r • x + 0) ⁻¹' W') ∧
        value A d lab D' = value A d lab D := by
  obtain ⟨f, hf, hev⟩ := exists_slide_of_centre_eq h.chart h'
    (h.subset (mem_closedBall_self zero_le_one)) h0' e0
  obtain ⟨ε, hε, hεb⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.1 (hev.and (h'.isOpen.eventually_mem h0'))
  refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, fun r hr hrε => ?_⟩
  obtain ⟨D₁, hD₁, hv₁⟩ := h.exists_scaled A d lab hr (hrε.trans (min_le_right _ _))
  have hb : ∀ y ∈ closedBall (0 : Space) 1, r • y + 0 ∈ closedBall (0 : Space) ε := fun y hy => by
    rw [add_zero, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hy)).trans
      (hrε.trans (min_le_left _ _))
  obtain ⟨D₂, hD₂, hv₂⟩ := hD₁.exists_slid A d lab hf (h'.dilate hr flatPlane.zero_mem)
    (fun y hy => (hεb (hb y hy)).2) fun y hy => (hεb (hb y hy)).1
  exact ⟨D₂, hD₂, hv₂.trans hv₁⟩

/-- **Moving the centre** along a segment inside a chart. -/
theorem IsStraightDot.exists_moved (h : IsStraightDot E₀ D Ψ W)
    (h' : IsSheetChart E₀.surface (freeRegion E₀) Ψ' W') {w w' : Space} (hw : w ∈ flatPlane)
    (hw' : w' ∈ flatPlane) (hseg : segment ℝ w w' ⊆ W') (e0 : Ψ 0 = Ψ' w) :
    ∃ D'' Ψ'' W'', IsStraightDot E₀ D'' Ψ'' W'' ∧ Ψ'' 0 = Ψ' w' ∧
      value A d lab D'' = value A d lab D := by
  obtain ⟨ε, hε, -, hrech⟩ := h.exists_rechart A d lab (h'.dilate one_pos hw)
    (by simpa using hseg (left_mem_segment ℝ w w')) (by simpa using e0)
  obtain ⟨δ, hδ, hδW⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
    (f := fun s : ℝ => (1 - s) • w + s • w') (by fun_prop)).exists_thickening_subset_open h'.isOpen
    (by
      rintro _ ⟨s, hs, rfl⟩
      exact hseg ⟨1 - s, s, by linarith [hs.2], hs.1, by ring, rfl⟩)
  set r : ℝ := min ε (δ / 2)
  have hr : 0 < r := lt_min hε (half_pos hδ)
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : Space) 1,
      r • y + ((1 - s) • w + s • w') ∈ W' := fun s hs y hy => by
    refine hδW (mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hs, ?_⟩)
    rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hr.le]
    calc r * ‖y‖ ≤ r := mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hy)
      _ ≤ δ / 2 := min_le_right _ _
      _ < δ := half_lt_self hδ
  obtain ⟨D₁, hD₁, hv₁⟩ := hrech r hr (min_le_left _ _)
  obtain ⟨f, hf, hfΨ⟩ := exists_slide_of_affine h' hr hr hw hw' fun s hs y hy => by
    rw [show (1 - s) * r + s * r = r by ring]
    exact hin s hs y hy
  obtain ⟨D₂, hD₂, hv₂⟩ := hD₁.exists_slid A d lab hf (h'.dilate hr hw')
    (fun y hy => show r • y + w' ∈ W' by simpa using hin 1 ⟨zero_le_one, le_rfl⟩ y hy) fun y hy => by
      simpa using hfΨ y hy
  exact ⟨D₂, _, _, hD₂, by simp, hv₂.trans hv₁⟩

/-- Straight diagrams with one centre have one value. -/
theorem IsStraightDot.value_eq_of_centre (h : IsStraightDot E₀ D Ψ W)
    (h' : IsStraightDot E₀ D' Ψ' W') (e0 : Ψ 0 = Ψ' 0) :
    value A d lab D = value A d lab D' := by
  obtain ⟨ε, hε, hε1, hrech⟩ :=
    h.exists_rechart A d lab h'.chart (h'.subset (mem_closedBall_self zero_le_one)) e0
  obtain ⟨D₁, hD₁, hv₁⟩ := hrech ε hε le_rfl
  obtain ⟨D₂, hD₂, hv₂⟩ := h'.exists_scaled A d lab hε hε1
  rw [← hv₁, ← hv₂]
  exact hD₁.value_eq A d lab hD₂ (fun _ _ => rfl)

end DotSlide

variable {ι : Type} [Fintype ι] [LinearOrder (Option ι)] {L : ι → SphereLink} {T : SphereLink}

/-- **The dot slides.**  Two diagrams dotted on one diagram with the centres of their dots in one
connected set of interior points of its surface have the same value. -/
theorem Theory.of_evaluate_eq_of_slide {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)
    {E₀ : Diagram L T} {D D' : Diagram (fun b : Option ι => b.elim roundUnknot L) T}
    (h : E₀.IsDottedOn D) (h' : E₀.IsDottedOn D') {Z : Set (EuclideanSpace ℝ (Fin 4))}
    (hZ : IsPreconnected Z) (hZS : Z ⊆ E₀.surface.carrier \ E₀.surface.boundary)
    (hD : (D.ball none).toFun 0 ∈ Z) (hD' : (D'.ball none).toFun 0 ∈ Z)
    (d : Option ι → ℤ × ℤ) (lab : ∀ b, A.space (b.elim roundUnknot L) (d b)) :
    DirectSum.of (fun p => A.space T p) (D'.surface.degree N d) (A.evaluate D' d lab) =
      DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d lab) := by
  open DotSlide in
  obtain ⟨D₀, Ψ₀, W₀, h₀, hc₀, hv₀⟩ := exists_straightened A d lab h
  open DotSlide in
  obtain ⟨D₁, Ψ₁, W₁, h₁, hc₁, hv₁⟩ := exists_straightened A d lab h'
  let Good : Set DotSlide.Space := {y | ∃ D'' Ψ W, DotSlide.IsStraightDot E₀ D'' Ψ W ∧ Ψ 0 = y ∧
    DotSlide.value A d lab D'' = DotSlide.value A d lab D}
  have hloc : ∀ y ∈ Z, ∃ O, IsOpen O ∧ y ∈ O ∧
      ∀ x ∈ Z ∩ O, ∀ x' ∈ Z ∩ O, x ∈ Good → x' ∈ Good := by
    intro y hy
    obtain ⟨Ψ, W, hΨ, h0W, rfl, -⟩ := DotSlide.exists_sheetChart E₀.surface
      (DotSlide.isOpen_freeRegion E₀) (hZS hy).1
      (DotSlide.mem_freeRegion (hZS hy).1 (hZS hy).2) (hZS hy).2
    obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.1 hΨ.isOpen 0 h0W
    obtain ⟨hopen, -⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_ball
      (hΨ.contDiffOn.mono hρW) (hΨ.injOn.mono hρW) fun x hx => hΨ.bijective_fderiv x (hρW hx)
    refine ⟨_, hopen, ⟨0, mem_ball_self hρ, rfl⟩, ?_⟩
    rintro _ ⟨hxZ, u, hu, rfl⟩ _ ⟨hxZ', u', hu', rfl⟩ ⟨D'', Ψ'', W'', h'', e, hv⟩
    obtain ⟨D₃, Ψ₃, W₃, h₃, e₃, hv₃⟩ := h''.exists_moved A d lab hΨ
      ((hΨ.mem_iff u (hρW hu)).1 (hZS hxZ).1) ((hΨ.mem_iff u' (hρW hu')).1 (hZS hxZ').1)
      (((convex_ball _ _).segment_subset hu hu').trans hρW) e
    exact ⟨D₃, Ψ₃, W₃, h₃, e₃, hv₃.trans hv⟩
  choose O hO hyO hstep using hloc
  set UG : Set DotSlide.Space := ⋃ y : {y // y ∈ Z ∧ y ∈ Good}, O y y.2.1
  set UN : Set DotSlide.Space := ⋃ y : {y // y ∈ Z ∧ y ∉ Good}, O y y.2.1
  have hGood : (D'.ball none).toFun 0 ∈ Good := by
    by_contra hne
    obtain ⟨x, hxZ, hxG, hxN⟩ := hZ UG UN (isOpen_iUnion fun y => hO _ _)
      (isOpen_iUnion fun y => hO _ _)
      (fun y hy => (em (y ∈ Good)).imp (fun hG => mem_iUnion.2 ⟨⟨y, hy, hG⟩, hyO y hy⟩)
        fun hG => mem_iUnion.2 ⟨⟨y, hy, hG⟩, hyO y hy⟩)
      ⟨_, hD, mem_iUnion.2 ⟨⟨_, hD, D₀, Ψ₀, W₀, h₀, hc₀, hv₀⟩, hyO _ hD⟩⟩
      ⟨_, hD', mem_iUnion.2 ⟨⟨_, hD', hne⟩, hyO _ hD'⟩⟩
    obtain ⟨⟨y, hy, hyG⟩, hxy⟩ := mem_iUnion.1 hxG
    obtain ⟨⟨y', hy', hyN⟩, hxy'⟩ := mem_iUnion.1 hxN
    have hx := hstep y hy y ⟨hy, hyO y hy⟩ x ⟨hxZ, hxy⟩ hyG
    exact hyN (hstep y' hy' x ⟨hxZ, hxy'⟩ y' ⟨hy', hyO y' hy'⟩ hx)
  obtain ⟨D₂, Ψ₂, W₂, h₂, hc₂, hv₂⟩ := hGood
  exact hv₁.symm.trans ((h₁.value_eq_of_centre A d lab h₂ (hc₁.trans hc₂.symm)).trans hv₂)

end Lasagna

end
