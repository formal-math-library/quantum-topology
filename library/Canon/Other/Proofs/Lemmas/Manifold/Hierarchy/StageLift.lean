import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageChain
import Canon.Other.Proofs.Lemmas.Topology.LoopCurve
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifts over small parts of a stage

Read through a map `φ` of a convex set into `O`, the map of a stage to the circle turns along no
loop in the preimage of the stage, as the cone over the loop goes to a disc in `O`. So it has a
real lift on every locally path connected, path connected part of that preimage, in particular on
finitely many arcs there with connected union.

## Main results

* `Canon.Chartwise.IsStageChain.exists_lift_of_convex`
* `Canon.Chartwise.IsStageChain.exists_lift_iUnion_paths`
-/

open Set Metric Topology
open scoped unitInterval Real

noncomputable section

namespace Canon

/-- A map to the circle that has a lift along every circle in a part of a convex set which bounds
a disc there has a lift on each path connected, locally path connected part. -/
theorem exists_circleLift_of_convex {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Y C : Set V} [PathConnectedSpace Y] [LocallyPathConnectedSpace Y] {g : V → Circle}
    (hg : ContinuousOn g Y) (hC : Convex ℝ C) (hYC : Y ⊆ C)
    (hrim : ∀ f : ℂ → V, ContinuousOn f (closedBall 0 1) → MapsTo f (closedBall 0 1) C →
      MapsTo f (sphere 0 1) Y →
      ∃ θ : ℂ → ℝ, ContinuousOn θ (sphere 0 1) ∧ ∀ z ∈ sphere (0 : ℂ) 1,
        Circle.exp (θ z) = g (f z)) :
    ∃ θ : V → ℝ, ContinuousOn θ Y ∧ ∀ x ∈ Y, Circle.exp (θ x) = g x := by
  classical
  let gY : C(Y, Circle) := ⟨fun y => g y, hg.domRestrict⟩
  obtain ⟨a₀⟩ : Nonempty Y := PathConnectedSpace.nonempty
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (gY a₀)
  have hloop : ∀ q : Path a₀ a₀, ∀ Γ : C(I, ℝ), (∀ t, Circle.exp (Γ t) = gY (q t)) → Γ 1 = Γ 0 := by
    intro q Γ hΓ
    let c : Circle → V := fun z => (q.circleCurve z : V)
    have hc : Continuous c := continuous_subtype_val.comp q.circleCurve.continuous
    -- the cone over the loop
    let u : ℂ → Circle := fun z => if h : z = 0 then 1 else
      ⟨z / ‖z‖, mem_sphere_zero_iff_norm.2 (by simp [norm_ne_zero_iff.2 h])⟩
    let f : ℂ → V := fun z => (a₀ : V) + ‖z‖ • (c (u z) - a₀)
    have hu : ∀ z : ℂ, z ≠ 0 → (u z : ℂ) = z / ‖z‖ := fun z hz => by simp [u, hz]
    have hf : Continuous f := by
      refine continuous_iff_continuousAt.2 fun z => ?_
      rcases eq_or_ne z 0 with rfl | hz
      · obtain ⟨B, hB⟩ := (isCompact_univ.image hc).isBounded.exists_norm_le
        have h0 : Filter.Tendsto (fun z => ‖z‖ • (c (u z) - a₀)) (𝓝 (0 : ℂ)) (𝓝 0) := by
          refine squeeze_zero_norm (a := fun z => ‖z‖ * (B + ‖(a₀ : V)‖)) (fun z => ?_) ?_
          · rw [norm_smul, norm_norm]
            exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
              (add_le_add (hB _ (mem_image_of_mem c (mem_univ _))) le_rfl)) (norm_nonneg _)
          · simpa using (tendsto_norm_zero (E := ℂ)).mul_const (B + ‖(a₀ : V)‖)
        show Filter.Tendsto f (𝓝 0) (𝓝 (f 0))
        simpa [f] using h0.const_add (a₀ : V)
      · have hus : ContinuousAt u z := by
          refine (Topology.IsInducing.subtypeVal.continuousAt_iff).2
            (ContinuousAt.congr (f := fun w : ℂ => w / ‖w‖) ?_ ?_)
          · exact continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp
              continuous_norm.continuousAt) (by simpa using hz)
          · filter_upwards [isOpen_ne.mem_nhds hz] with w hw using (hu w hw).symm
        exact continuousAt_const.add (continuous_norm.continuousAt.smul
          ((hc.continuousAt.comp hus).sub continuousAt_const))
    have hfrim : ∀ z : Circle, f z = c z := fun z => by
      have hz : (z : ℂ) ≠ 0 := z.coe_ne_zero
      have : u z = z := Circle.ext (by rw [hu _ hz, Circle.norm_coe]; simp)
      simp [f, this, Circle.norm_coe]
    obtain ⟨θ, hθ, hθg⟩ := hrim f hf.continuousOn
      (fun z hz => hC.add_smul_sub_mem (hYC a₀.2) (hYC (q.circleCurve (u z)).2)
        ⟨norm_nonneg z, mem_closedBall_zero_iff.1 hz⟩)
      fun z hz => (hfrim ⟨z, hz⟩).symm ▸ (q.circleCurve _).2
    let Θ : C(I, ℝ) := ⟨fun t => θ (Circle.exp (2 * π * t) : ℂ),
      hθ.comp_continuous (by fun_prop) fun t => (Circle.exp _).2⟩
    have heq := Circle.isCoveringMap_exp.eq_of_comp_eq Γ.continuous
      (g₂ := fun t => Θ t + (Γ 0 - Θ 0)) (by fun_prop) (funext fun t => ?_) 0 (by ring)
    · have h1 := congrFun heq 1
      have h2 : Θ 1 = Θ 0 := by
        show θ _ = θ _
        simp
      simp only [h2] at h1
      linarith
    · have hΘ : ∀ t, Circle.exp (Θ t) = gY (q t) := fun t => by
        show Circle.exp (θ _) = _
        rw [hθg _ (Circle.exp _).2, hfrim]
        show g _ = g _
        simp only [c, q.circleCurve_exp]
      show Circle.exp (Γ t) = Circle.exp (Θ t + (Γ 0 - Θ 0))
      rw [Circle.exp_add, Circle.exp_sub, hΓ 0, hΘ 0, div_self', mul_one, hΓ, hΘ]
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    Circle.isCoveringMap_exp.isLocalHomeomorph.existsUnique_continuousMap_lifts gY a₀ e₀ he₀
      (fun γ hγ => by
      simpa [and_comm] using Circle.isCoveringMap_exp.exists_path_lifts (gY.comp γ) e₀
        (by simp [hγ, he₀]))
    fun γ γ' Γ Γ' hγ hγ' hΓ0 hΓ'0 hΓ hΓ' h1 => by
      let q : Path a₀ a₀ := (⟨γ, hγ, rfl⟩ : Path a₀ (γ 1)).trans
        (⟨γ', hγ', h1.symm⟩ : Path a₀ (γ 1)).symm
      let M : C(I, ℝ) := ⟨fun t => Γ' t + (Γ 1 - Γ' 1), by fun_prop⟩
      let Q : Path e₀ (M 0) := (⟨Γ, hΓ0, rfl⟩ : Path e₀ (Γ 1)).trans
        (⟨M, rfl, add_sub_cancel (Γ' 1) (Γ 1)⟩ : Path (M 0) (Γ 1)).symm
      have hd : Circle.exp (Γ 1 - Γ' 1) = 1 := by
        rw [Circle.exp_sub, show Circle.exp (Γ 1) = gY (γ 1) from congrFun hΓ 1,
          show Circle.exp (Γ' 1) = gY (γ' 1) from congrFun hΓ' 1, h1, div_self']
      have := hloop q Q.toContinuousMap fun t => by
        show Circle.exp (Q t) = gY (q t)
        simp only [Q, q, Path.trans_apply]
        split_ifs
        · exact congrFun hΓ _
        · show Circle.exp (Γ' _ + (Γ 1 - Γ' 1)) = gY (γ' _)
          rw [Circle.exp_add, hd, mul_one]
          exact congrFun hΓ' _
      rw [show Q.toContinuousMap 1 = Q 1 from rfl, Q.target,
        show Q.toContinuousMap 0 = Q 0 from rfl, Q.source] at this
      have hM : M 0 = Γ' 0 + (Γ 1 - Γ' 1) := rfl
      rw [hM, hΓ'0] at this
      linarith
  refine ⟨fun x => if hx : x ∈ Y then F ⟨x, hx⟩ else 0, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact F.continuous.congr fun x => by simp [x.2]
  · simp only [dif_pos hx]
    exact congrFun hF ⟨x, hx⟩

/-- Finitely many arcs with a connected union make a locally path connected, path connected
space. -/
theorem pathConnectedSpace_iUnion_paths {X ι : Type*} [TopologicalSpace X] [T2Space X] [Finite ι]
    (γ : ι → C(I, X)) (hconn : IsConnected (⋃ i, range (γ i))) :
    PathConnectedSpace (⋃ i, range (γ i)) ∧ LocallyPathConnectedSpace (⋃ i, range (γ i)) := by
  let pr : (Σ _ : ι, I) → (⋃ i, range (γ i)) := fun p => ⟨γ p.1 p.2, mem_iUnion.2 ⟨_, p.2, rfl⟩⟩
  have hpr : Continuous pr := (continuous_sigma fun i => (γ i).continuous).subtype_mk _
  have hsurj : Function.Surjective pr := fun x => by
    obtain ⟨i, t, hit⟩ := mem_iUnion.1 x.2
    exact ⟨⟨i, t⟩, Subtype.ext hit⟩
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have hlpc : LocallyPathConnectedSpace (⋃ i, range (γ i)) :=
    (IsQuotientMap.of_surjective_continuous hsurj hpr).locallyPathConnectedSpace
  have : ConnectedSpace (⋃ i, range (γ i)) := isConnected_iff_connectedSpace.1 hconn
  exact ⟨PathConnectedSpace.of_locallyPathConnectedSpace, hlpc⟩

namespace Chartwise.IsStageChain

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {O : Set N}
  {h : ℕ → N → ℝ} {g : ℕ → N → Circle} {n j : ℕ} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {φ : E → N} {C : Set E}

/-- The map of a stage has a lift on the connected, locally path connected parts of its preimage
in a convex set that goes into `O`. -/
theorem exists_lift_of_convex (hc : IsStageChain O h g n) (hj : j < n) (hC : Convex ℝ C)
    (hφ : ContinuousOn φ C) (hCO : MapsTo φ C O) {Y : Set E} [PathConnectedSpace Y]
    [LocallyPathConnectedSpace Y] (hYC : Y ⊆ C) (hY : Y ⊆ {x | 0 ≤ h j (φ x)}) :
    ∃ θ : E → ℝ, ContinuousOn θ Y ∧ ∀ x ∈ Y, Circle.exp (θ x) = g j (φ x) :=
  exists_circleLift_of_convex (g := g j ∘ φ) ((hc.continuousOn j hj).comp (hφ.mono hYC) hY) hC hYC
    fun f hf hfC hfY => hc.exists_lift_rim j hj (φ ∘ f) (hφ.comp hf hfC)
      (fun _ hz => hCO (hfC hz)) fun _ hz => hY (hfY hz)

/-- The map of a stage has a lift on finitely many arcs with connected union in the preimage of
the stage in a convex set that goes into `O`. -/
theorem exists_lift_iUnion_paths (hc : IsStageChain O h g n) (hj : j < n) (hC : Convex ℝ C)
    (hφ : ContinuousOn φ C) (hCO : MapsTo φ C O) {ι : Type*} [Finite ι] (γ : ι → C(I, E))
    (hconn : IsConnected (⋃ i, range (γ i))) (hγC : ∀ i, range (γ i) ⊆ C)
    (hγ : ∀ i, range (γ i) ⊆ {x | 0 ≤ h j (φ x)}) :
    ∃ θ : E → ℝ,
      ContinuousOn θ (⋃ i, range (γ i)) ∧ ∀ x ∈ ⋃ i, range (γ i), Circle.exp (θ x) = g j (φ x) := by
  obtain ⟨_, _⟩ := pathConnectedSpace_iUnion_paths γ hconn
  exact hc.exists_lift_of_convex hj hC hφ hCO (iUnion_subset hγC) (iUnion_subset hγ)

end Chartwise.IsStageChain

end Canon

end
