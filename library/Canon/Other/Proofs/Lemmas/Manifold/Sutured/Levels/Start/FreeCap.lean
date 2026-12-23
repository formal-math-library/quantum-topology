import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscNeighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Base.EdgeTopology
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.BorderedFill
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Finite
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.LevelRegion
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Start.WidthFlow
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity

/-!
# Capping off in the collar of the sheet

A component of a level outside a thin cut that stays away from the edge lies in the collar of the
sheet, and projects to either copy of the sheet. So when all its curves but one are trivial the
last spans a singular disc in its copy, and so is trivial too.

## Main results

* `Canon.Sutured.WidthFlow.isTrivialCurve_of_forall`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
  {P₀ P : Piece N} {φ : N → ℂ} {z : N → ℝ} {r c ε : ℝ}

/-- A curve of a high component outside the cut is trivial when all others are. -/
theorem WidthFlow.isTrivialCurve_of_forall (S : WidthFlow P φ c) (hc : 0 < c)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) (hl : P₀.IsRegularLevel z r)
    (hsphere : Nonempty ((z ⁻¹' {r} : Set N) ≃ₜ TwoSphere))
    (hheight : P₀.height = P.cutHeight φ ε) (hε : 0 < ε) (hεb : ε ≤ S.bound ^ 2)
    (hre : ∀ x, c / 2 ≤ P.height x → P.cutHeight φ ε x ≤ 0 → 0 ≤ (φ x).re)
    (hoff : ∀ x ∈ P₀.edge, c / 2 ≤ P.height x → x ∉ P₀.filled)
    (hdisc : ∀ f, IsDiscMap f → MapsTo f (closedBall 0 1) (P₀.edge \ P₀.filled) →
      (∀ x ∈ f '' sphere 0 1, c ≤ P.height x) → ∀ x ∈ f '' closedBall 0 1, c ≤ P.height x)
    {Y : Set N} (hY : Y ∈ connectedComponentIn ({y | P₀.height y ≤ 0} ∩ z ⁻¹' {r}) ''
      ({y | P₀.height y ≤ 0} ∩ z ⁻¹' {r}))
    (hYh : ∀ x ∈ Y, c ≤ P.height x) {d : Set N} (hd : d ∈ P₀.levelCurves z r) (hdY : d ⊆ Y)
    (htriv : ∀ d' ∈ P₀.levelCurves z r, d' ≠ d → d' ⊆ Y → P₀.IsTrivialCurve d') :
    P₀.IsTrivialCurve d := by
  set B := P₀.edge ∩ z ⁻¹' {r} with hB_def
  have hYs : Y ⊆ {y | P₀.height y ≤ 0} ∩ z ⁻¹' {r} := by
    obtain ⟨a, -, rfl⟩ := hY
    exact connectedComponentIn_subset _ _
  have hYc : IsPreconnected Y := by
    obtain ⟨a, -, rfl⟩ := hY
    exact isPreconnected_connectedComponentIn
  have hbound : ∀ {t : ℝ}, t ^ 2 ≤ ε → |t| ≤ S.bound := fun h =>
    abs_le_of_sq_le_sq (h.trans hεb) S.bound_pos.le
  have hcut : ∀ {x}, x ∈ P₀.edge → P.cutHeight φ ε x = 0 := fun {x} hx =>
    (congrFun hheight x).symm.trans hx
  have hedge : ∀ {x}, x ∈ P₀.edge → c / 2 ≤ P.height x → S.width x ^ 2 = ε := fun {x} hx hh => by
    rw [S.sq_width x (by linarith) (hre x hh (hcut hx).le)]
    exact sub_eq_zero.1 (hcut hx)
  obtain ⟨δ, hδ, hδd⟩ := hl.exists_circle hz hd
  have hdedge : ∀ x ∈ d, x ∈ P₀.edge ∧ c / 2 ≤ P.height x := fun x hx =>
    ⟨(P₀.pattern.subset_of_mem_curves _ hd hx).1, by linarith [hYh x (hdY hx)]⟩
  obtain ⟨a, ha⟩ : d.Nonempty := hδd ▸ range_nonempty δ
  set σ := S.width a
  have hσ : σ ^ 2 = ε := hedge (hdedge a ha).1 (hdedge a ha).2
  have hσ0 : σ ≠ 0 := fun h => hε.ne' (by rw [← hσ, h, zero_pow two_ne_zero])
  -- along a high connected part of the edge the width is constant
  have hconst : ∀ {C : Set N}, IsPreconnected C → (∀ x ∈ C, x ∈ P₀.edge ∧ c / 2 ≤ P.height x) →
      ∀ x ∈ C, ∀ y ∈ C, S.width x = S.width y := by
    intro C hC hCe x hx y hy
    have h : ∀ u ∈ C, ∀ v ∈ C, S.width u ≤ 0 → 0 ≤ S.width v → False := fun u hu v hv h1 h2 => by
      obtain ⟨w, hw, hw0⟩ := hC.intermediate_value hu hv S.continuous_width.continuousOn ⟨h1, h2⟩
      exact hε.ne' (by rw [← hedge (hCe w hw).1 (hCe w hw).2, hw0, zero_pow two_ne_zero])
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((hedge (hCe x hx).1 (hCe x hx).2).trans
      (hedge (hCe y hy).1 (hCe y hy).2).symm) with e | e
    · exact e
    · rcases le_total (S.width x) 0 with h0 | h0
      · exact (h x hx y hy h0 (by linarith)).elim
      · exact (h y hy x hx (by linarith) h0).elim
  set ψ : N → N := fun x => S.flow (σ - S.width x) x
  have hψc : Continuous ψ := S.continuous_flow.comp
    ((continuous_const.sub S.continuous_width).prodMk continuous_id)
  set Z := {y : P₀.edge | c / 2 < P.height y.1 ∧ 0 < σ * S.width y.1}
  have hZo : IsOpen Z := (isOpen_lt continuous_const
    (P.continuous_height.comp continuous_subtype_val)).inter
      (isOpen_lt continuous_const (continuous_const.mul
        (S.continuous_width.comp continuous_subtype_val)))
  have hψ : ∀ x, c ≤ P.height x → P.cutHeight φ ε x ≤ 0 → ψ x ∈ Subtype.val '' Z := by
    intro x hx hx0
    have hr := hre x (by linarith) hx0
    have hw : S.width x ^ 2 ≤ ε := by
      rw [S.sq_width x (by linarith) hr]
      exact sub_nonpos.1 hx0
    obtain ⟨h1, h2, h3⟩ := S.flow_spec x (by linarith) hr (hbound hw) (σ - S.width x)
      ((abs_sub _ _).trans (by linarith [hbound hσ.le, hbound hw]))
    have hh : 7 * c / 8 < P.height (ψ x) := by linarith [(abs_lt.1 h2).1]
    have hwψ : S.width (ψ x) = σ := by rw [h1, add_sub_cancel]
    refine ⟨⟨ψ x, show P₀.height (ψ x) = 0 from ?_⟩,
      ⟨show c / 2 < P.height (ψ x) by linarith, ?_⟩, rfl⟩
    · rw [hheight, Piece.cutHeight, ← S.sq_width _ (by linarith) h3.le, hwψ, hσ, sub_self]
    · show 0 < σ * S.width (ψ x)
      rw [hwψ]
      exact mul_self_pos.2 hσ0
  have hregion := hl.isBorderedRegion_nonpos hz
  have hfin : (connectedComponentIn ({y | P₀.height y ≤ 0} ∩ z ⁻¹' {r}) ''
      ({y | P₀.height y ≤ 0} ∩ z ⁻¹' {r})).Finite := by
    obtain ⟨e⟩ := hsphere
    have hLc : IsPreconnected (z ⁻¹' {r}) := by
      rw [isPreconnected_iff_preconnectedSpace]
      have : SimplyConnectedSpace TwoSphere := simplyConnectedSpace_sphere (by simp)
      exact e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
    refine hregion.finite_components hLc fun h => ?_
    obtain ⟨g, O, hg, -, hrange, -, hiff⟩ :=
      hregion.chart a (P₀.pattern.subset_of_mem_curves _ hd ha)
    have := (hiff (-Complex.I)).1.1
      (h.ge (hrange ▸ mem_range_self _ : g (-Complex.I) ∈ z ⁻¹' {r} ∩ O).1)
    norm_num at this
  have hbord := hregion.component hfin hY
  -- the border of the component consists of curves of the level
  have hcomp : ∀ b ∈ B ∩ Y, connectedComponentIn (B ∩ Y) b = connectedComponentIn B b := by
    intro b hb
    refine (connectedComponentIn_mono b inter_subset_left).antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hb.1) fun u hu => ⟨connectedComponentIn_subset _ _ hu, ?_⟩)
    obtain ⟨a', -, rfl⟩ := hY
    rw [connectedComponentIn_eq hb.2]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hb.1) ((connectedComponentIn_subset _ _).trans
        (inter_subset_inter_left _ fun v (hv : P₀.height v = 0) => hv.le)) hu
  have hdB : a ∈ B ∩ Y := ⟨P₀.pattern.subset_of_mem_curves _ hd ha, hdY ha⟩
  have hdeq : connectedComponentIn B a = d := by
    obtain ⟨b, -, rfl⟩ := hd
    exact (connectedComponentIn_eq ha).symm
  obtain ⟨f, hfc, hfZ, hf⟩ := hbord.exists_disc_of_caps_map hsphere hYc
    (mem_image_of_mem _ hdB) hψc.continuousOn
    (fun x hx => hψ x (hYh x hx) ((congrFun hheight x).symm.trans_le (hYs hx).1))
    (fun C' hC' hne => by
      obtain ⟨b, hb, rfl⟩ := hC'
      rw [hcomp b hb] at hne ⊢
      rw [hcomp a hdB, hdeq] at hne
      have hbY : connectedComponentIn B b ⊆ Y :=
        hcomp b hb ▸ (connectedComponentIn_subset _ _).trans inter_subset_right
      obtain ⟨g, hg, hgm, hgs⟩ := htriv _ (mem_image_of_mem _ hb.1) hne hbY
      have hgh : ∀ u ∈ g '' closedBall 0 1, c ≤ P.height u :=
        hdisc g hg hgm fun u hu => hYh u (hbY (hgs ▸ hu))
      have hgw : ∀ u ∈ closedBall (0 : ℂ) 1, S.width (g u) = S.width (g 0) := fun u hu =>
        hconst hg.isPreconnected_image (fun w hw => ⟨(hgm.image_subset hw).1,
          by linarith [hgh w hw]⟩) _ (mem_image_of_mem g hu) _
          (mem_image_of_mem g (mem_closedBall_self zero_le_one))
      refine ⟨ψ ∘ g, hψc.comp_continuousOn hg.continuousOn, fun u hu v hv huv => hg.injOn hu hv ?_,
        fun u hu => hψ _ (hgh _ (mem_image_of_mem g hu)) (hcut (hgm hu).1).le, ?_⟩
      · have h := congrArg (S.flow (-(σ - S.width (g 0)))) (show ψ (g u) = ψ (g v) from huv)
        simp only [ψ, hgw u hu, hgw v hv, ← S.flow_add, neg_add_cancel, S.flow_zero] at h
        exact h
      · rw [image_comp, show connectedComponentIn B b = g '' sphere 0 1 from hgs.symm]
        exact image_mono (image_mono sphere_subset_closedBall))
    δ (by rw [hcomp a hdB, hdeq, hδd])
  -- the singular disc in the copy gives an embedded one
  have hψd : ∀ x ∈ d, ψ x = x := fun x hx => by
    have hx' := hconst (hdeq ▸ isPreconnected_connectedComponentIn) hdedge x hx a ha
    simp only [ψ, hx', σ, sub_self, S.flow_zero]
  classical
  have hfZ' : ∀ u ∈ closedBall (0 : ℂ) 1, ∃ q : Z, q.1.1 = f u := fun u hu => by
    obtain ⟨q, hq, hqe⟩ := hfZ hu
    exact ⟨⟨q, hq⟩, hqe⟩
  obtain ⟨q₀, -⟩ := hfZ' 0 (mem_closedBall_self zero_le_one)
  have : Nonempty Z := ⟨q₀⟩
  choose! q hq using hfZ'
  have hqc : ContinuousOn q (closedBall 0 1) :=
    IsInducing.subtypeVal.continuousOn_iff.2 (IsInducing.subtypeVal.continuousOn_iff.2
      (hfc.congr fun u hu => hq u hu))
  have hcircle : ∀ u ∈ sphere (0 : ℂ) 1, ∃ θ : Circle, (θ : ℂ) = u := fun u hu =>
    ⟨⟨u, hu⟩, rfl⟩
  have hfδ : ∀ θ : Circle, f θ = δ θ := fun θ => (hf θ).trans (hψd _ (hδd ▸ mem_range_self θ))
  have : T2Space Z := inferInstance
  obtain ⟨G, hG, hGs⟩ := exists_isDiscMap_of_injOn_sphere
    ((P₀.hasPlaneCharts_edge).subtype hZo) hqc fun u hu v hv huv => by
      obtain ⟨θ, rfl⟩ := hcircle u hu
      obtain ⟨θ', rfl⟩ := hcircle v hv
      have h := congrArg (fun p : Z => p.1.1) huv
      simp only [hq _ (sphere_subset_closedBall hu), hq _ (sphere_subset_closedBall hv), hfδ] at h
      rw [hδ h]
  refine ⟨fun u => (G u).1.1,
    ⟨(continuous_subtype_val.comp continuous_subtype_val).comp_continuousOn hG.continuousOn,
      fun u hu v hv h => hG.injOn hu hv (Subtype.ext (Subtype.ext h))⟩,
    fun u _ => ⟨(G u).1.2, hoff _ (G u).1.2 (le_of_lt (G u).2.1)⟩, ?_⟩
  rw [show (fun u => (G u).1.1) '' sphere 0 1 = (fun p : Z => p.1.1) '' (G '' sphere 0 1) by
    rw [image_image], hGs, image_image, ← hδd]
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨θ, rfl⟩ := hcircle u hu
    exact ⟨θ, ((hq _ (sphere_subset_closedBall hu)).trans (hfδ θ)).symm⟩
  · rintro ⟨θ, rfl⟩
    exact ⟨θ, θ.2, (hq _ (sphere_subset_closedBall θ.2)).trans (hfδ θ)⟩

end Canon.Sutured

end
