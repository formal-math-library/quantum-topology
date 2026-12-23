/-
Paths of the manifold lift to the oriented frame bundle.
-/
import Canon.Lemmas.Manifold.FrameBundlePoint
import Canon.Lemmas.Matrix.DetPosConnected
import Canon.Lemmas.Topology.PathLiftLocal
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Lifting paths to the oriented frame bundle

Near a point `x₀` of an oriented manifold the tangent spaces are identified with the tangent
space at `x₀` by the chart at `x₀`, and the orientation is constant in this identification.  So
a frame can be moved along a path that stays near `x₀`, keeping its coordinates.  Cutting a path
into short pieces, every path of the manifold lifts to a path of frames with a prescribed first
frame.  Two frames at the same point are joined by a path of frames at that point, since the
matrices of positive determinant form a path connected set.  Hence every loop of the manifold is,
up to homotopy, the projection of a loop of frames.

## Main results

* `Manifold.OrientedFrameBundle.exists_path_forall_proj_eq`: the fibres of the oriented frame
  bundle are path connected.
* `Manifold.OrientedFrameBundle.exists_lift`: paths lift to the oriented frame bundle.
* `Manifold.OrientedFrameBundle.surjective_fundamentalGroup_map_proj`: the projection of the
  oriented frame bundle is onto on fundamental groups.
-/

open scoped Manifold Topology
open Module

namespace Manifold

namespace OrientedFrameBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Two frames at the same point are joined by a path of frames at that point: the matrix of
one frame in the other has positive determinant, and the matrices of positive determinant form
a path connected set. -/
theorem exists_path_forall_proj_eq {o : Orientation I M} (p q : OrientedFrameBundle o)
    (h : proj p = proj q) : ∃ γ : Path p q, ∀ t, proj (γ t) = proj p := by
  obtain ⟨b, hbo, hv⟩ := p.2
  obtain ⟨⟨⟨y, w⟩, c, hc, hw⟩, rfl⟩ : ∃ q' : OrientedFrameBundle o, q' = q := ⟨q, rfl⟩
  have hy : y = p.1.1 := h.symm
  subst hy
  have hA : b.toMatrix c ∈ Matrix.DetPos (Fin (finrank ℝ E)) := by
    change 0 < (b.toMatrix c).det
    rw [← Basis.det_apply]
    exact (Basis.orientation_eq_iff_det_pos b c).1 (hbo.trans hc.symm)
  have hJ := (Matrix.joinedIn_detPos_one hA).symm
  have hcont : Continuous fun t : unitInterval =>
      (⟨(p.1.1, fun i => ⟨p.1.1, ∑ j, hJ.somePath t j i • b j⟩),
        isOrientedFrame_sum_smul b hbo (hJ.somePath_mem t)⟩ : OrientedFrameBundle o) := by
    refine Continuous.subtype_mk (continuous_const.prodMk (continuous_pi fun i => ?_)) _
    refine (FiberBundle.continuous_totalSpaceMk E (TangentSpace I : M → Type _) p.1.1).comp ?_
    refine continuous_finsetSum _ fun j _ => Continuous.smul ?_ continuous_const
    exact (continuous_apply i).comp ((continuous_apply j).comp hJ.somePath.continuous)
  refine ⟨⟨⟨_, hcont⟩, ?_, ?_⟩, fun t => rfl⟩
  · refine Subtype.ext (Prod.ext rfl (funext fun i => ?_))
    change (⟨p.1.1, ∑ j, hJ.somePath 0 j i • b j⟩ : TangentBundle I M) = p.1.2 i
    rw [hJ.somePath.source, hv i]
    congr 1
    simp [Matrix.one_apply, Finset.sum_ite_eq']
  · refine Subtype.ext (Prod.ext rfl (funext fun i => ?_))
    have hwi : w i = ⟨p.1.1, c i⟩ := hw i
    change (⟨p.1.1, ∑ j, hJ.somePath 1 j i • b j⟩ : TangentBundle I M) = w i
    rw [hJ.somePath.target, hwi]
    congr 1
    exact b.sum_toMatrix_smul_self c i

/-- Every point of an oriented manifold has an open neighbourhood `U` over which paths lift to
the oriented frame bundle with a prescribed frame at a prescribed time: read in the chart at the
point, the frame is kept constant along the path. -/
theorem exists_isOpen_forall_exists_lift (o : Orientation I M) (x₀ : M) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∀ δ : C(unitInterval, M), (∀ s, δ s ∈ U) →
      ∀ (s₀ : unitInterval) (q : OrientedFrameBundle o), proj q = δ s₀ →
        ∃ m : C(unitInterval, OrientedFrameBundle o), m s₀ = q ∧ ∀ s, proj (m s) = δ s := by
  obtain ⟨V, hVsub, hVo, hxV⟩ := eventually_nhds_iff.1 (o.locally_const x₀)
  refine ⟨V ∩ (chartAt H x₀).source, hVo.inter (chartAt H x₀).open_source,
    ⟨hxV, mem_chart_source H x₀⟩, ?_⟩
  intro δ hδ s₀ q hq
  obtain ⟨⟨⟨y, v⟩, b, hbo, hv⟩, rfl⟩ : ∃ q' : OrientedFrameBundle o, q' = q := ⟨q, rfl⟩
  have hy : y = δ s₀ := hq
  subst hy
  choose A hA hAo using fun s => hVsub (δ s) (hδ s).1
  have hsrc : ∀ s, δ s ∈ (extChartAt I x₀).source := fun s => by
    rw [extChartAt_source]
    exact (hδ s).2
  have hsymm : ∀ s (u : TangentSpace I x₀),
      (A s).symm u = tangentCoordChange I x₀ (δ s) (δ s) u := fun s u =>
    (LinearEquiv.symm_apply_eq (A s)).2 ((hA s _).trans
      ((tangentCoordChange_comp ⟨⟨hsrc s, mem_extChartAt_source (δ s)⟩, hsrc s⟩).trans
        (tangentCoordChange_self (hsrc s)))).symm
  -- the frame at time `s`
  let bs : ∀ s, Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I (δ s)) := fun s =>
    (b.map (A s₀)).map (A s).symm
  have hbs : ∀ s i, (bs s i : E) = tangentCoordChange I x₀ (δ s) (δ s) (A s₀ (b i)) := fun s i => by
    change (A s).symm (A s₀ (b i)) = _
    exact hsymm s _
  have hor : ∀ s, (bs s).orientation = o.toFun (δ s) := fun s => by
    change ((b.map (A s₀)).map (A s).symm).orientation = _
    rw [Basis.orientation_map, Basis.orientation_map, hbo, hAo s₀, ← hAo s,
      ← Orientation.map_symm, Equiv.symm_apply_apply]
  have hcont : Continuous fun s : unitInterval =>
      (⟨(δ s, fun i => ⟨δ s, bs s i⟩), bs s, hor s, fun _ => rfl⟩ : OrientedFrameBundle o) := by
    refine Continuous.subtype_mk (δ.continuous.prodMk (continuous_pi fun i => ?_)) _
    refine continuous_iff_continuousAt.2 fun s₁ => ?_
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨δ.continuous.continuousAt, ?_⟩
    have hev : ∀ᶠ s in 𝓝 s₁,
        ((trivializationAt E (TangentSpace I) (δ s₁)) (⟨δ s, bs s i⟩ : TangentBundle I M)).2 =
          tangentCoordChange I x₀ (δ s₁) (δ s) (A s₀ (b i)) := by
      have hs : ∀ᶠ s in 𝓝 s₁, δ s ∈ (chartAt H (δ s₁)).source :=
        δ.continuous.continuousAt (chart_source_mem_nhds H (δ s₁))
      filter_upwards [hs] with s hs
      change tangentCoordChange I (δ s) (δ s₁) (δ s) (bs s i) = _
      rw [hbs s i]
      exact tangentCoordChange_comp
        ⟨⟨hsrc s, mem_extChartAt_source (δ s)⟩, by rwa [extChartAt_source]⟩
    refine ContinuousAt.congr ?_ (Filter.EventuallyEq.symm hev)
    have hopen : IsOpen ((extChartAt I x₀).source ∩ (extChartAt I (δ s₁)).source) :=
      (isOpen_extChartAt_source x₀).inter (isOpen_extChartAt_source (δ s₁))
    have hat : ContinuousAt (tangentCoordChange I x₀ (δ s₁)) (δ s₁) :=
      (continuousOn_tangentCoordChange x₀ (δ s₁)).continuousAt
        (hopen.mem_nhds ⟨hsrc s₁, mem_extChartAt_source (δ s₁)⟩)
    exact (ContinuousAt.comp (g := tangentCoordChange I x₀ (δ s₁)) hat
      δ.continuous.continuousAt).clm_apply continuousAt_const
  refine ⟨⟨_, hcont⟩, ?_, fun s => rfl⟩
  refine Subtype.ext (Prod.ext rfl (funext fun i => ?_))
  have hvi : v i = ⟨δ s₀, b i⟩ := hv i
  change (⟨δ s₀, (A s₀).symm (A s₀ (b i))⟩ : TangentBundle I M) = v i
  rw [hvi]
  congr 1
  exact LinearEquiv.symm_apply_apply _ _

/-- Paths lift to the oriented frame bundle: for a path `γ` of the manifold and a frame `p` at
its origin there is a path of frames that starts at `p` and lies over `γ`. -/
theorem exists_lift (o : Orientation I M) (γ : C(unitInterval, M)) (p : OrientedFrameBundle o)
    (hp : proj p = γ 0) :
    ∃ ℓ : C(unitInterval, OrientedFrameBundle o), ℓ 0 = p ∧ ∀ s, proj (ℓ s) = γ s :=
  ContinuousMap.exists_lift_of_forall_local (π := fun q : OrientedFrameBundle o => proj q)
    (exists_isOpen_forall_exists_lift o) γ p hp

/-- The projection of the oriented frame bundle is onto on fundamental groups: a loop of the
manifold at the base point of the frame `p₀` lifts to a path of frames from `p₀` to a frame at
the same point, and a path of frames at that point closes it to a loop of frames. -/
theorem surjective_fundamentalGroup_map_proj {o : Orientation I M} (p₀ : OrientedFrameBundle o) :
    Function.Surjective (FundamentalGroup.map (proj : C(OrientedFrameBundle o, M)) p₀) := by
  intro β
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath β)
  obtain ⟨ℓ, hℓ0, hℓ⟩ := exists_lift o (γ : C(unitInterval, M)) p₀ γ.source.symm
  have h1 : proj (ℓ 1) = proj p₀ := (hℓ 1).trans γ.target
  obtain ⟨η, hη⟩ := exists_path_forall_proj_eq (ℓ 1) p₀ h1
  let γ₀ : Path p₀ (ℓ 1) := ⟨ℓ, hℓ0, rfl⟩
  refine ⟨Path.Homotopic.Quotient.mk (γ₀.trans η), ?_⟩
  have hpath : (γ₀.trans η).map proj.continuous = γ.trans (Path.refl (proj p₀)) := by
    refine Path.ext (funext fun u => ?_)
    simp only [Path.map_coe, Function.comp_apply, Path.trans_apply]
    split_ifs with h
    · exact hℓ _
    · exact (hη _).trans h1
  change Path.Homotopic.Quotient.mk ((γ₀.trans η).map proj.continuous) =
    Path.Homotopic.Quotient.mk γ
  rw [hpath]
  exact Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.transRefl γ⟩

end OrientedFrameBundle

end Manifold
