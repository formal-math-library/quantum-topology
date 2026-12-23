/-
Coordinate families along smooth paths of pointed curves.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Cousin.CoordinateFamily
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.CoordInv
import Canon.Lemmas.Manifold.AdaptedChart

/-!
# Coordinate families along smooth paths

A smooth family of holomorphic functions with invertible differential at one time and point is,
near them, a family of charts with inverses continuous in time and value: by the inverse function
theorem the map keeping the time is a local homeomorphism, and its slices are the charts.  So
along a smooth path of pointed curves such families cover the surface and hold the coordinates
at the points.

## Main results

* `FarTopology.ConformalBlocks.exists_isCoordinateFamilyNear_of_contMDiffOn`: the charts.
* `FarTopology.ConformalBlocks.PointedCurve.IsSmoothPath.exists_isCoordinateFamilyNear`: a cover.
* `FarTopology.ConformalBlocks.PointedCurve.IsSmoothPath.exists_isCoordinateFamilyNear_coord`:
  the coordinates at the points.
-/

noncomputable section

open BordismB Set Filter Metric Manifold
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

/-- The slice at `τ` of a local homeomorphism of products which keeps the first variable. -/
def fibreSlice {P A B : Type*} [TopologicalSpace P] [TopologicalSpace A] [TopologicalSpace B]
    (G : OpenPartialHomeomorph (P × A) (P × B)) (hG : ∀ q ∈ G.source, (G q).1 = q.1) (τ : P) :
    OpenPartialHomeomorph A B where
  toFun a := (G (τ, a)).2
  invFun b := (G.symm (τ, b)).2
  source := {a | (τ, a) ∈ G.source}
  target := {b | (τ, b) ∈ G.target}
  map_source' a ha := by
    show (τ, (G (τ, a)).2) ∈ G.target
    rw [show ((τ, (G (τ, a)).2) : P × B) = G (τ, a) from Prod.ext (hG _ ha).symm rfl]
    exact G.map_source ha
  map_target' b hb := by
    have h1 : (G.symm (τ, b)).1 = τ := by
      have h := hG _ (G.map_target hb)
      rw [G.right_inv hb] at h
      exact h.symm
    show (τ, (G.symm (τ, b)).2) ∈ G.source
    rw [show ((τ, (G.symm (τ, b)).2) : P × A) = G.symm (τ, b) from Prod.ext h1.symm rfl]
    exact G.map_target hb
  left_inv' a ha := by
    show (G.symm (τ, (G (τ, a)).2)).2 = a
    rw [show ((τ, (G (τ, a)).2) : P × B) = G (τ, a) from Prod.ext (hG _ ha).symm rfl,
      G.left_inv ha]
  right_inv' b hb := by
    have h1 : (G.symm (τ, b)).1 = τ := by
      have h := hG _ (G.map_target hb)
      rw [G.right_inv hb] at h
      exact h.symm
    show (G (τ, (G.symm (τ, b)).2)).2 = b
    rw [show ((τ, (G.symm (τ, b)).2) : P × A) = G.symm (τ, b) from Prod.ext h1.symm rfl,
      G.right_inv hb]
  open_source := G.open_source.preimage (continuous_const.prodMk continuous_id)
  open_target := G.open_target.preimage (continuous_const.prodMk continuous_id)
  continuousOn_toFun := continuous_snd.comp_continuousOn
    (G.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn fun _ ha => ha)
  continuousOn_invFun := continuous_snd.comp_continuousOn
    (G.continuousOn_symm.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hb => hb)

/-- Slices which are holomorphic charts form a coordinate family. -/
theorem isCoordinateFamilyNear_fibreSlice {P : Type*} [TopologicalSpace P]
    {S : BordismB.ClosedOrientedManifold 2} {C : P → ComplexStructure S} {s₀ : P}
    (G : OpenPartialHomeomorph (P × S.carrier) (P × ℂ)) (hG : ∀ q ∈ G.source, (G q).1 = q.1)
    (hm : ∀ s, (fibreSlice G hG s : OpenPartialHomeomorph (C s).Curve ℂ) ∈
      IsManifold.maximalAtlas 𝓘(ℂ) ω (C s).Curve) :
    IsCoordinateFamilyNear C s₀ (fibreSlice G hG) := by
  refine ⟨Eventually.of_forall hm, fun K hK hKt O hO hKO => ?_, fun K hK hKs O hO hKO => ?_⟩
  · have h := hK.eventually_forall_of_forall_eventually
      (P := fun s w => (s, w) ∈ G.target ∧ (G.symm (s, w)).2 ∈ O) (x₀ := s₀) fun w hw => by
      have hmem : (s₀, w) ∈ G.target := hKt hw
      exact Filter.Eventually.and (G.open_target.mem_nhds hmem)
        ((continuous_snd.continuousAt.comp (G.continuousAt_symm hmem)).preimage_mem_nhds
          (hO.mem_nhds (hKO (mem_image_of_mem _ hw))))
    exact h.mono fun s hs => ⟨fun w hw => (hs w hw).1, image_subset_iff.2 fun w hw => (hs w hw).2⟩
  · have h := hK.eventually_forall_of_forall_eventually
      (P := fun s y => (s, y) ∈ G.source ∧ (G (s, y)).2 ∈ O) (x₀ := s₀) fun y hy => by
      have hmem : (s₀, y) ∈ G.source := hKs hy
      exact Filter.Eventually.and (G.open_source.mem_nhds hmem)
        ((continuous_snd.continuousAt.comp (G.continuousAt hmem)).preimage_mem_nhds
          (hO.mem_nhds (hKO (mem_image_of_mem _ hy))))
    exact h.mono fun s hs => ⟨fun y hy => (hs y hy).1, image_subset_iff.2 fun y hy => (hs y hy).2⟩

/-- **A smooth family of holomorphic functions with invertible differential gives charts.**  On a
neighbourhood of the time and point the functions are charts of the structures of their times,
and these form a coordinate family. -/
theorem exists_isCoordinateFamilyNear_of_contMDiffOn {S : BordismB.ClosedOrientedManifold 2}
    {C : ℝ → ComplexStructure S} {z : ℝ → S.carrier → ℂ} {t : ℝ} {x : S.carrier}
    {U : Set (ℝ × S.carrier)} (hU : U ∈ 𝓝 (t, x))
    (hz : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞ (fun q : ℝ × S.carrier => z q.1 q.2) U)
    (hzh : ∀ τ, (C τ).IsHolomorphicOn (z τ) {y | (τ, y) ∈ U})
    (hbij : Function.Bijective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (z t) x)) :
    ∃ ζ, IsCoordinateFamilyNear C t ζ ∧ (∀ᶠ q : ℝ × S.carrier in 𝓝 (t, x), q.2 ∈ (ζ q.1).source) ∧
      ∀ τ, ∀ y ∈ (ζ τ).source, (τ, y) ∈ U ∧ ζ τ y = z τ y := by
  obtain ⟨U', hU'U, hU'o, hU'x⟩ := mem_nhds_iff.1 hU
  let φ := chartAt (EuclideanSpace ℝ (Fin 2)) x
  have hxφ : x ∈ φ.source := mem_chart_source _ x
  have hφs : ContMDiffOn (𝓡 2) (𝓡 2) ∞ φ φ.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)
  have hφt : ContMDiffOn (𝓡 2) (𝓡 2) ∞ φ.symm φ.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)
  let pφ : OpenPartialHomeomorph (ℝ × S.carrier) (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    (OpenPartialHomeomorph.refl ℝ).prod φ
  let j : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × S.carrier := fun a => (a.1, φ.symm a.2)
  have hj : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ j
      (univ ×ˢ φ.target) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk
      (hφt.comp contDiff_snd.contMDiff.contMDiffOn fun a ha => ha.2)
  set V := (univ ×ˢ φ.target) ∩ j ⁻¹' U'
  have hV : IsOpen V :=
    hj.continuousOn.isOpen_inter_preimage (isOpen_univ.prod φ.open_target) hU'o
  have hx0 : φ.symm (φ x) = x := φ.left_inv hxφ
  have ha : (t, φ x) ∈ V :=
    ⟨⟨trivial, φ.map_source hxφ⟩, show (t, φ.symm (φ x)) ∈ U' by rwa [hx0]⟩
  let g : ℝ × EuclideanSpace ℝ (Fin 2) → ℂ := fun a => z a.1 (φ.symm a.2)
  have hg : ContDiffOn ℝ ∞ g V :=
    contMDiffOn_iff_contDiffOn.1 (hz.comp (hj.mono inter_subset_left) fun a ha => hU'U ha.2)
  have hgd := ((hg.contDiffAt (hV.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt
  set D := fderiv ℝ g (t, φ x)
  have hpart : HasFDerivAt (fun v => g (t, v))
      (D.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2)))) (φ x) :=
    hgd.comp (φ x) (hasFDerivAt_prodMk_right t (φ x))
  have hbij' : Function.Bijective fun v => D (0, v) := by
    have hev : z t =ᶠ[𝓝 x] (fun v => g (t, v)) ∘ φ := by
      filter_upwards [φ.open_source.mem_nhds hxφ] with y hy
      exact congrArg (z t) (φ.left_inv hy).symm
    have he : mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (z t) x =
        D.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2))) := by
      rw [hev.mfderiv_eq, mfderiv_comp x hpart.hasMFDerivAt.mdifferentiableAt
        (mdifferentiableAt_extChartAt (I := 𝓡 2) (x := x) hxφ), hpart.hasMFDerivAt.mfderiv,
        show mfderiv (𝓡 2) (𝓡 2) φ x = mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (extChartAt (𝓡 2) x) x from rfl, mfderiv_extChartAt_self]
      rfl
    rw [he] at hbij
    exact hbij
  let Gm : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × ℂ := fun a => (a.1, g a)
  have hGd : HasFDerivAt Gm ((ContinuousLinearMap.fst ℝ ℝ _).prod D) (t, φ x) :=
    hasFDerivAt_fst.prodMk hgd
  have hGb : Function.Bijective ((ContinuousLinearMap.fst ℝ ℝ _).prod D) := by
    refine ⟨fun a b hab => ?_, fun b => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hab
      have h1 : a.1 = b.1 := h1
      refine Prod.ext h1 (sub_eq_zero.1 (hbij'.1 ?_))
      show D (0, a.2 - b.2) = D (0, 0)
      rw [show ((0 : ℝ), a.2 - b.2) = a - b from Prod.ext (sub_eq_zero.2 h1).symm rfl,
        Prod.mk_zero_zero, map_zero, map_sub]
      exact sub_eq_zero.2 h2
    · obtain ⟨v, hv⟩ := hbij'.2 (b.2 - D (b.1, 0))
      refine ⟨(b.1, v), Prod.ext rfl ?_⟩
      show D (b.1, v) = b.2
      rw [show (b.1, v) = (b.1, (0 : EuclideanSpace ℝ (Fin 2))) + (0, v) by simp, map_add,
        show D (0, v) = _ from hv, add_sub_cancel]
  obtain ⟨Γ, haΓ, hΓV, hΓe, hΓs, hΓt⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn hV ha
    (contDiffOn_fst.prodMk hg)
    (A := ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hGb.1)
      (LinearMap.range_eq_top.2 hGb.2)) hGd
  let G : OpenPartialHomeomorph (ℝ × S.carrier) (ℝ × ℂ) := pφ.trans Γ
  have hsrc : ∀ q ∈ G.source, q ∈ U' ∧ G q = (q.1, z q.1 q.2) := fun q hq => by
    obtain ⟨⟨-, hq1⟩, hq2⟩ := hq
    have hinv : j (pφ q) = q := Prod.ext rfl (φ.left_inv hq1)
    refine ⟨hinv ▸ (hΓV hq2).2, ?_⟩
    show Γ (pφ q) = _
    rw [hΓe]
    exact congrArg (Prod.mk q.1) (congrArg (z q.1) (φ.left_inv hq1))
  have hG : ∀ q ∈ G.source, (G q).1 = q.1 := fun q hq => by rw [(hsrc q hq).2]
  have heq : ∀ τ, ∀ y ∈ (fibreSlice G hG τ).source, (τ, y) ∈ U' ∧
      fibreSlice G hG τ y = z τ y := fun τ y hy =>
    ⟨(hsrc _ hy).1, congrArg Prod.snd (hsrc _ hy).2⟩
  refine ⟨fibreSlice G hG, isCoordinateFamilyNear_fibreSlice G hG fun τ => ?_,
    (G.open_source.mem_nhds ?_), fun τ y hy => ⟨hU'U (heq τ y hy).1, (heq τ y hy).2⟩⟩
  swap
  · exact ⟨⟨trivial, hxφ⟩, haΓ⟩
  -- the slices are holomorphic with holomorphic inverses
  set ζ : OpenPartialHomeomorph (C τ).Curve ℂ := fibreSlice G hG τ
  have hinvs : ∀ b ∈ ζ.target, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞
      (fun v => ((fibreSlice G hG τ).symm v : S.carrier)) b := by
    intro b hb
    obtain ⟨hb1, hb2⟩ : (τ, b) ∈ Γ.target ∧ Γ.symm (τ, b) ∈ pφ.target := hb
    refine ContMDiffAt.comp (I' := 𝓡 2) (g := φ.symm) (f := fun v => (Γ.symm (τ, v)).2) b
      (hφt.contMDiffAt (φ.open_target.mem_nhds hb2.2)) ?_
    exact (contDiffAt_snd.comp b ((hΓt.contDiffAt (Γ.open_target.mem_nhds hb1)).comp b
      (contDiffAt_const.prodMk contDiffAt_id))).contMDiffAt
  have hz' : ∀ y ∈ ζ.source, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := (C τ).Curve) ζ y := fun y hy => by
    refine (hzh τ y (hU'U (heq τ y hy).1)).congr_of_eventuallyEq ?_
    filter_upwards [ζ.open_source.mem_nhds hy] with v hv
    exact (heq τ v hv).2
  -- the changes of chart
  intro e he
  have hem := IsManifold.subset_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (M := (C τ).Curve) he
  set T : OpenPartialHomeomorph ℂ ℂ := e.symm ≫ₕ ζ
  have hTd : DifferentiableOn ℂ T T.source := fun a ha => by
    obtain ⟨ha1, ha2⟩ : a ∈ e.target ∧ e.symm a ∈ ζ.source := ha
    exact (mdifferentiableAt_iff_differentiableAt.1 ((hz' _ ha2).comp a
      (((contMDiffOn_symm_of_mem_maximalAtlas hem).contMDiffAt
        (e.open_target.mem_nhds ha1)).mdifferentiableAt (by simp)))).differentiableWithinAt
  have hTsd : DifferentiableOn ℂ T.symm T.target := fun b hb => by
    obtain ⟨hb1, hb2⟩ : b ∈ ζ.target ∧ ζ.symm b ∈ e.source := id hb
    have hTb : DifferentiableAt ℂ T (T.symm b) :=
      hTd.differentiableAt (T.open_source.mem_nhds (T.map_target hb))
    have hreal : DifferentiableAt ℝ T.symm b :=
      mdifferentiableAt_iff_differentiableAt.1
        (((((C τ).contMDiffOn_chart e he).contMDiffAt
          (e.open_source.mem_nhds hb2)).mdifferentiableAt (by simp)).comp b
          ((hinvs b hb1).mdifferentiableAt (by simp)))
    have hne : deriv T (T.symm b) ≠ 0 := by
      intro h0
      have h1 := (hTb.hasDerivAt.complexToReal_fderiv).comp b hreal.hasFDerivAt
      have hid : (T : ℂ → ℂ) ∘ T.symm =ᶠ[𝓝 b] id := by
        filter_upwards [T.open_target.mem_nhds hb] with v hv
        exact T.right_inv hv
      have h2 := DFunLike.congr_fun ((h1.congr_of_eventuallyEq hid.symm).fderiv.symm.trans
        fderiv_id) (1 : ℂ)
      simp [h0] at h2
    exact (T.hasDerivAt_symm hb hne hTb.hasDerivAt).differentiableAt.differentiableWithinAt
  have hT : T ∈ contDiffGroupoid ω 𝓘(ℂ) := by
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    exact ⟨by simpa [contDiffPregroupoid] using
        (hTd.analyticOnNhd T.open_source).contDiffOn (n := ω) T.open_source.uniqueDiffOn,
      by simpa [contDiffPregroupoid] using
        (hTsd.analyticOnNhd T.open_target).contDiffOn (n := ω) T.open_target.uniqueDiffOn⟩
  exact ⟨by simpa [T, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm] using
    (contDiffGroupoid ω 𝓘(ℂ)).symm hT, hT⟩

namespace PointedCurve

variable {S : MarkedSurface} {m : ℕ}

/-- **Coordinate families cover the surface along a smooth path.** -/
theorem IsSmoothPath.exists_isCoordinateFamilyNear {c : ℝ → PointedCurve S m}
    (hc : IsSmoothPath c) (t : ℝ) (y : S.surface.carrier) :
    ∃ ζ, IsCoordinateFamilyNear (fun τ => (c τ).complexStructure) t ζ ∧ y ∈ (ζ t).source := by
  obtain ⟨z, U, hU, hz, hzh, hbij⟩ := hc.1 t y
  obtain ⟨ζ, hζ, hmem, -⟩ := exists_isCoordinateFamilyNear_of_contMDiffOn
    (C := fun τ => (c τ).complexStructure) hU hz hzh hbij
  exact ⟨ζ, hζ, hmem.self_of_nhds⟩

/-- **The coordinates at the points are coordinate families along a smooth path**, after a
restriction to neighbourhoods of the points which serves for the nearby times. -/
theorem IsSmoothPath.exists_isCoordinateFamilyNear_coord {c : ℝ → PointedCurve S m}
    (hc : IsSmoothPath c) (t : ℝ) (i : PointIndex S m) :
    ∃ ζ, IsCoordinateFamilyNear (fun τ => (c τ).complexStructure) t ζ ∧
      (∀ᶠ τ in 𝓝 t, (c τ).point i ∈ (ζ τ).source ∧ ζ τ ((c τ).point i) = 0) ∧
      (∀ τ, ∀ y ∈ (ζ τ).source, y ∈ (c τ).coordDomain i ∧ ζ τ y = (c τ).coord i y) ∧
      ∀ τ, ∀ w ∈ (ζ τ).target, (ζ τ).symm w = (c τ).coordInv i w := by
  obtain ⟨U, hU, hdom, hcoord⟩ := hc.2 t i
  have hh : ∀ τ, (c τ).complexStructure.IsHolomorphicOn ((c τ).coord i) {y | (τ, y) ∈ U} :=
    fun τ y hy => ((contMDiffOn_of_mem_maximalAtlas ((c τ).insertion.2 i).1).contMDiffAt
      (((c τ).insertion.coord i).open_source.mem_nhds (hdom _ hy))).mdifferentiableAt (by simp)
  obtain ⟨ζ, hζ, hmem, heq⟩ := exists_isCoordinateFamilyNear_of_contMDiffOn
    (C := fun τ => (c τ).complexStructure) (z := fun τ => (c τ).coord i) hU hcoord hh
    (bijective_coordinateDifferential_of_preservesAt
      ((c t).preservesAt_coord (hdom _ (mem_of_mem_nhds hU))))
  have hdom' : ∀ τ, ∀ y ∈ (ζ τ).source, y ∈ (c τ).coordDomain i ∧ ζ τ y = (c τ).coord i y :=
    fun τ y hy => ⟨hdom (τ, y) (heq τ y hy).1, (heq τ y hy).2⟩
  refine ⟨ζ, hζ, ?_, hdom', fun τ w hw => ?_⟩
  · filter_upwards [((continuous_id.prodMk (hc.contMDiff_point i).continuous).tendsto t
      ).eventually hmem] with τ hτ
    exact ⟨hτ, (hdom' τ _ hτ).2.trans ((c τ).insertion.2 i).2.2⟩
  · obtain ⟨hy, he⟩ := hdom' τ _ ((ζ τ).map_target hw)
    rw [(ζ τ).right_inv hw] at he
    exact ((c τ).coordInv_coord hy).symm.trans (congrArg ((c τ).coordInv i) he.symm)

end PointedCurve

end FarTopology.ConformalBlocks

end
