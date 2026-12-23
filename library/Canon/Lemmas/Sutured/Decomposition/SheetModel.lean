/-
Models of polygons on a sheet of a local biholomorphism.
-/
import Canon.Lemmas.FloerAnalysis.IND.Pullback
import Canon.Lemmas.FloerAnalysis.NICE.ModelDomain
import Canon.Lemmas.FloerAnalysis.NICE.CellsDomain

/-!
# Models on a sheet

A disc chart whose closed disc lies in the target of a sheet of a local biholomorphism lifts to a
disc chart upstairs.  If the ends of a bigon or square model are the images of tuples upstairs
whose points are alone in their fibres, and the lifts of its sides lie on the lifted curves, the
model lifts to one of these tuples.  So a polygon lifts with its holomorphic disc.

## Main results

* `FloerAnalysis.Sheet.exists_discChart_pull`: the lifted chart.
* `FloerAnalysis.Sheet.exists_bigonModel_pull`, `FloerAnalysis.Sheet.exists_squareModel_pull`: the
  lifted models.
-/

noncomputable section

open Set Filter Metric Topology HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis.Sheet

open NICE (circlePoint arc DiscChart BigonModel SquareModel norm_circlePoint norm_of_mem_arc)
open Cells SymmetricProductSpace

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace T]
  [ChartedSpace ℂ T] {π : T → S}
  (hπ : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω π) {e : OpenPartialHomeomorph T S}
  (he : EqOn π e e.source)
include hπ he

/-- The inverse of a sheet is holomorphic. -/
theorem mdifferentiableOn_symm : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e.symm e.target := by
  intro u hu
  obtain ⟨e₀, hz, he₀, -, hinv⟩ := IND.exists_sheet hπ (e.symm u)
  have hu₀ : u = e₀ (e.symm u) := by
    rw [← he₀ hz, he (e.map_target hu), e.right_inv hu]
  have hu₀t : u ∈ e₀.target := hu₀ ▸ e₀.map_source hz
  refine ((hinv.contMDiffAt (e₀.open_target.mem_nhds hu₀t)).mdifferentiableAt
    (by simp)).congr_of_eventuallyEq ?_ |>.mdifferentiableWithinAt
  filter_upwards [(e.continuousAt_symm hu).preimage_mem_nhds (e₀.open_source.mem_nhds hz),
    e.open_target.mem_nhds hu] with v hv hvt
  rw [← e₀.left_inv hv, ← he₀ hv, he (e.map_target hvt), e.right_inv hvt]

/-- **The lifted chart.** -/
theorem exists_discChart_pull (C : DiscChart S) (hK : C.param '' closedBall 0 1 ⊆ e.target) :
    ∃ C' : DiscChart T, ∀ z ∈ closedBall (0 : ℂ) 1, C'.param z = e.symm (C.param z) := by
  set r : ℂ → ℂ := fun z => ((max 1 ‖z‖)⁻¹ : ℝ) • z
  have hr : ∀ z ∈ closedBall (0 : ℂ) 1, r z = z := fun z hz => by
    simp [r, max_eq_left (mem_closedBall_zero_iff.1 hz)]
  have hrm : ∀ z, r z ∈ closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos (lt_max_of_lt_left one_pos), inv_mul_le_iff₀ (lt_max_of_lt_left one_pos), mul_one]
    exact le_max_right _ _
  have hrc : Continuous r := ((continuous_const.max continuous_norm).inv₀
    fun z => (lt_max_of_lt_left (one_pos : (0 : ℝ) < 1)).ne').smul continuous_id
  have hb : ∀ z ∈ ball (0 : ℂ) 1, C.param z ∈ e.target := fun z hz =>
    hK ⟨z, ball_subset_closedBall hz, rfl⟩
  have hback : ∀ u ∈ e.target, π (e.symm u) = u := fun u hu => by
    rw [he (e.map_target hu), e.right_inv hu]
  have himg : (fun z => e.symm (C.param (r z))) '' ball 0 1 = e.symm '' (C.param '' ball 0 1) := by
    rw [image_image]
    exact image_congr fun z hz => by rw [hr z (ball_subset_closedBall hz)]
  refine ⟨⟨fun z => e.symm (C.param (r z)), fun q => C.coord (π q),
    e.continuousOn_symm.comp_continuous (C.continuous_param.comp hrc)
      fun z => hK ⟨r z, hrm z, rfl⟩, ?_, fun z hz => ?_, ?_, ?_⟩, fun z hz => ?_⟩
  · refine (((mdifferentiableOn_symm hπ he).comp C.mdifferentiableOn_param hb)).congr fun z hz => ?_
    simp [Function.comp, hr z (ball_subset_closedBall hz)]
  · rw [hr z hz, hback _ (hK ⟨z, hz, rfl⟩)]
    exact C.coord_param z hz
  · rw [himg]
    exact e.isOpen_image_symm_of_subset_target C.isOpen_image (image_subset_iff.2 hb)
  · rw [himg]
    refine C.mdifferentiableOn_coord.comp ((hπ.contMDiff.mdifferentiable (by simp)).mdifferentiableOn)
      ?_
    rintro _ ⟨u, hu, rfl⟩
    rwa [mem_preimage, hback u (image_subset_iff.2 hb hu)]
  · show e.symm (C.param (r z)) = _
    rw [hr z hz]

variable [Nonempty T] {d : ℕ} {P₀ : CurvePair S d} {Q : CurvePair T d}
  (hQ : ∀ c i, π ∘ Q.curve c i = P₀.curve c i) {x y : SymmetricProductSpace T d}
  {x₀ y₀ : SymmetricProductSpace S d} (hxm : SymmetricProductSpace.map π x = x₀)
  (hym : SymmetricProductSpace.map π y = y₀)
  (hx : x ∈ torus (Q.circles false) ∩ torus (Q.circles true))
  (hsingle : ∀ p, p ∈ points x ∨ p ∈ points y → π ⁻¹' {π p} = {p})
include hxm hym hsingle

omit hπ [ChartedSpace ℂ S] [ChartedSpace ℂ T] in
/-- The tuples upstairs are the lifts of their images. -/
theorem points_eq_map_invFun :
    points x = (points x₀).map (Function.invFun π) ∧
      points y = (points y₀).map (Function.invFun π) ∧
      ∀ u ∈ e.target, u ∈ points x₀ ∨ u ∈ points y₀ → Function.invFun π u = e.symm u := by
  have hinv : ∀ p, p ∈ points x ∨ p ∈ points y → Function.invFun π (π p) = p := fun p hp => by
    have h : Function.invFun π (π p) ∈ π ⁻¹' {π p} := Function.invFun_eq ⟨p, rfl⟩
    rwa [hsingle p hp, mem_singleton_iff] at h
  refine ⟨?_, ?_, fun u hu hmem => ?_⟩
  · rw [← hxm, points_map, Multiset.map_map]
    exact ((Multiset.map_congr rfl fun p hp => hinv p (Or.inl hp)).trans
      (Multiset.map_id _)).symm
  · rw [← hym, points_map, Multiset.map_map]
    exact ((Multiset.map_congr rfl fun p hp => hinv p (Or.inr hp)).trans
      (Multiset.map_id _)).symm
  · obtain ⟨p, hp, rfl⟩ : ∃ p, (p ∈ points x ∨ p ∈ points y) ∧ π p = u := by
      rw [← hxm, ← hym, points_map, points_map, Multiset.mem_map, Multiset.mem_map] at hmem
      rcases hmem with ⟨p, hp, h⟩ | ⟨p, hp, h⟩
      exacts [⟨p, Or.inl hp, h⟩, ⟨p, Or.inr hp, h⟩]
    have h : e.symm (π p) ∈ π ⁻¹' {π p} := by
      rw [mem_preimage, mem_singleton_iff, he (e.map_target hu), e.right_inv hu]
    rw [hsingle p hp, mem_singleton_iff] at h
    rw [h, hinv p hp]

include hQ hx

/-- **The lifted bigon model.** -/
theorem exists_bigonModel_pull (M : BigonModel (P₀.circles false) (P₀.circles true) x₀ y₀)
    (hK : M.chart.param '' closedBall 0 1 ⊆ e.target)
    (hs₀ : ∀ ζ ∈ arc M.φ₀ M.φ₁, e.symm (M.chart.param ζ) ∈ Q.circles false M.i)
    (hs₁ : ∀ ζ ∈ arc M.φ₁ (M.φ₀ + 2 * Real.pi),
      e.symm (M.chart.param ζ) ∈ Q.circles true M.j) :
    ∃ M' : BigonModel (Q.circles false) (Q.circles true) x y,
      ∀ z ∈ closedBall (0 : ℂ) 1, M'.chart.param z = e.symm (M.chart.param z) := by
  obtain ⟨C', hC'⟩ := exists_discChart_pull hπ he M.chart hK
  obtain ⟨hpx, hpy, hσ⟩ := points_eq_map_invFun he hxm hym hsingle
  have hmem : ∀ {u v : ℝ}, arc u v ⊆ closedBall (0 : ℂ) 1 := fun {u v} z hz =>
    mem_closedBall_zero_iff.2 (norm_of_mem_arc hz).le
  have hcp : ∀ t, circlePoint t ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (norm_circlePoint t).le
  have hback : ∀ z ∈ closedBall (0 : ℂ) 1, π (C'.param z) = M.chart.param z := fun z hz => by
    rw [hC' z hz, he (e.map_target (hK ⟨z, hz, rfl⟩)), e.right_inv (hK ⟨z, hz, rfl⟩)]
  have hcorner : ∀ t, M.chart.param (circlePoint t) ∈ points x₀ ∨
      M.chart.param (circlePoint t) ∈ points y₀ →
      Function.invFun π (M.chart.param (circlePoint t)) = C'.param (circlePoint t) := fun t ht => by
    rw [hσ _ (hK ⟨_, hcp t, rfl⟩) ht, hC' _ (hcp t)]
  have hdown : ∀ c i z, z ∈ closedBall (0 : ℂ) 1 → C'.param z ∈ Q.circles c i →
      M.chart.param z ∈ P₀.circles c i := fun c i z hz h => by
    obtain ⟨t, ht⟩ := h
    exact ⟨t, by rw [← hQ, Function.comp_apply, ht, hback z hz]⟩
  refine ⟨⟨C', M.φ₀, M.φ₁, M.lt, M.lt', hx.1, hx.2, M.rest.map (Function.invFun π), ?_, ?_, ?_,
    M.i, M.j, fun ζ hζ => ?_, fun ζ hζ => ?_, fun ζ hζ => ?_, fun ζ hζ => ?_⟩, hC'⟩
  · intro q hq hmemK
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hq
    obtain ⟨z, hz, hzr⟩ := hmemK
    obtain ⟨p, -, rfl⟩ : ∃ p, p ∈ points x ∧ π p = r := by
      have h : r ∈ points x₀ := M.points_eq ▸ Multiset.mem_cons_of_mem hr
      rw [← hxm, points_map, Multiset.mem_map] at h
      exact h
    refine M.rest_notMem _ hr ⟨z, hz, ?_⟩
    rw [← hback z hz, hzr, Function.invFun_eq (f := π) ⟨p, rfl⟩]
  · rw [hpx, M.points_eq, Multiset.map_cons,
      hcorner _ (Or.inl (M.points_eq ▸ Multiset.mem_cons_self _ _))]
  · rw [hpy, M.points_eq', Multiset.map_cons,
      hcorner _ (Or.inr (M.points_eq' ▸ Multiset.mem_cons_self _ _))]
  · rw [hC' ζ (hmem hζ)]; exact hs₀ ζ hζ
  · rw [hC' ζ (hmem hζ)]; exact hs₁ ζ hζ
  · filter_upwards [M.side_open ζ hζ, self_mem_nhdsWithin] with ξ h hξ h'
    exact h (hdown false _ ξ hξ h')
  · filter_upwards [M.side_open' ζ hζ, self_mem_nhdsWithin] with ξ h hξ h'
    exact h (hdown true _ ξ hξ h')

/-- **The lifted square model.** -/
theorem exists_squareModel_pull (M : SquareModel (P₀.circles false) (P₀.circles true) x₀ y₀)
    (hK : M.chart.param '' closedBall 0 1 ⊆ e.target)
    (hs₀ : ∀ ζ ∈ arc M.corners.θ₀ M.corners.θ₁, e.symm (M.chart.param ζ) ∈ Q.circles false M.i)
    (hs₂ : ∀ ζ ∈ arc M.corners.θ₂ M.corners.θ₃, e.symm (M.chart.param ζ) ∈ Q.circles false M.j)
    (hs₁ : ∀ ζ ∈ arc M.corners.θ₁ M.corners.θ₂, e.symm (M.chart.param ζ) ∈ Q.circles true M.k)
    (hs₃ : ∀ ζ ∈ arc M.corners.θ₃ (M.corners.θ₀ + 2 * Real.pi),
      e.symm (M.chart.param ζ) ∈ Q.circles true M.l) :
    ∃ M' : SquareModel (Q.circles false) (Q.circles true) x y,
      ∀ z ∈ closedBall (0 : ℂ) 1, M'.chart.param z = e.symm (M.chart.param z) := by
  obtain ⟨C', hC'⟩ := exists_discChart_pull hπ he M.chart hK
  obtain ⟨hpx, hpy, hσ⟩ := points_eq_map_invFun he hxm hym hsingle
  have hmem : ∀ {u v : ℝ}, arc u v ⊆ closedBall (0 : ℂ) 1 := fun {u v} z hz =>
    mem_closedBall_zero_iff.2 (norm_of_mem_arc hz).le
  have hcp : ∀ t, circlePoint t ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (norm_circlePoint t).le
  have hback : ∀ z ∈ closedBall (0 : ℂ) 1, π (C'.param z) = M.chart.param z := fun z hz => by
    rw [hC' z hz, he (e.map_target (hK ⟨z, hz, rfl⟩)), e.right_inv (hK ⟨z, hz, rfl⟩)]
  have hcorner : ∀ t, M.chart.param (circlePoint t) ∈ points x₀ ∨
      M.chart.param (circlePoint t) ∈ points y₀ →
      Function.invFun π (M.chart.param (circlePoint t)) = C'.param (circlePoint t) := fun t ht => by
    rw [hσ _ (hK ⟨_, hcp t, rfl⟩) ht, hC' _ (hcp t)]
  have hdown : ∀ c i z, z ∈ closedBall (0 : ℂ) 1 → C'.param z ∈ Q.circles c i →
      M.chart.param z ∈ P₀.circles c i := fun c i z hz h => by
    obtain ⟨t, ht⟩ := h
    exact ⟨t, by rw [← hQ, Function.comp_apply, ht, hback z hz]⟩
  refine ⟨⟨C', M.corners, hx.1, hx.2, M.rest.map (Function.invFun π), ?_, ?_, ?_,
    M.i, M.j, M.k, M.l, M.ne, M.ne', fun ζ hζ => ?_, fun ζ hζ => ?_, fun ζ hζ => ?_,
    fun ζ hζ => ?_, fun ζ hζ => ?_, fun ζ hζ => ?_, fun ζ hζ => ?_, fun ζ hζ => ?_⟩, hC'⟩
  · intro q hq hmemK
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hq
    obtain ⟨z, hz, hzr⟩ := hmemK
    obtain ⟨p, -, rfl⟩ : ∃ p, p ∈ points x ∧ π p = r := by
      have h : r ∈ points x₀ :=
        M.points_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr)
      rw [← hxm, points_map, Multiset.mem_map] at h
      exact h
    refine M.rest_notMem _ hr ⟨z, hz, ?_⟩
    rw [← hback z hz, hzr, Function.invFun_eq (f := π) ⟨p, rfl⟩]
  · rw [hpx, M.points_eq, Multiset.map_cons, Multiset.map_cons,
      hcorner _ (Or.inl (M.points_eq ▸ Multiset.mem_cons_self _ _)),
      hcorner _ (Or.inl (M.points_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))]
  · rw [hpy, M.points_eq', Multiset.map_cons, Multiset.map_cons,
      hcorner _ (Or.inr (M.points_eq' ▸ Multiset.mem_cons_self _ _)),
      hcorner _ (Or.inr (M.points_eq' ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))]
  · rw [hC' ζ (hmem hζ)]; exact hs₀ ζ hζ
  · rw [hC' ζ (hmem hζ)]; exact hs₂ ζ hζ
  · rw [hC' ζ (hmem hζ)]; exact hs₁ ζ hζ
  · rw [hC' ζ (hmem hζ)]; exact hs₃ ζ hζ
  · filter_upwards [M.side₀_open ζ hζ, self_mem_nhdsWithin] with ξ h hξ h'
    exact h (hdown false _ ξ hξ h')
  · filter_upwards [M.side₂_open ζ hζ, self_mem_nhdsWithin] with ξ h hξ h'
    exact h (hdown false _ ξ hξ h')
  · filter_upwards [M.side₁_open ζ hζ, self_mem_nhdsWithin] with ξ h hξ h'
    exact h (hdown true _ ξ hξ h')
  · filter_upwards [M.side₃_open ζ hζ, self_mem_nhdsWithin] with ξ h hξ h'
    exact h (hdown true _ ξ hξ h')

end FloerAnalysis.Sheet
