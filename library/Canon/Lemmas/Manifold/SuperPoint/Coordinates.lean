import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.SuperPoint.Localize
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Coordinates near a point as globally defined smooth functions

Near a point `x₀` of a Hausdorff manifold without boundary, modelled on a finite-dimensional
space, there are globally defined smooth functions `Y i` and linear operators `P i` on smooth
functions which behave as coordinates and their partial derivatives: Hadamard's lemma holds in
them at `x₀`, the operators satisfy the Leibniz rule near `x₀`, and the value of the
differential of a function on the coordinate vectors near `x₀` is its partial derivative.

## Main results

* `Manifold.SuperPoint.exists_coords`: the coordinates and partial derivatives.
-/

open Filter Set
open scoped Manifold ContDiff Topology

namespace Manifold.SuperPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable (I) in
/-- Functions of the coordinates at `x₀` extend to smooth functions on the manifold, and smooth
functions on the manifold are, near `x₀`, smooth functions of the coordinates, linearly and
compatibly with products. -/
theorem exists_lift (x₀ : M) :
    ∃ (down : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] E → ℝ) (lift : (E → ℝ) → C^∞⟮I, M; ℝ⟯) (V : Set M),
      IsOpen V ∧ x₀ ∈ V ∧ V ⊆ (chartAt H x₀).source ∧
      (∀ f, ContDiff ℝ ∞ (down f)) ∧
      (∀ F G : E → ℝ, ContDiff ℝ ∞ F → ContDiff ℝ ∞ G → lift (F + G) = lift F + lift G) ∧
      (∀ (c : ℝ) (F : E → ℝ), ContDiff ℝ ∞ F → lift (c • F) = c • lift F) ∧
      (∀ f, ∀ y ∈ V, ∀ᶠ z in 𝓝 (extChartAt I x₀ y), down f z = f ((extChartAt I x₀).symm z)) ∧
      (∀ F : E → ℝ, ContDiff ℝ ∞ F → ∀ y ∈ V, lift F y = F (extChartAt I x₀ y)) := by
  classical
  obtain ⟨χ⟩ : Nonempty (SmoothBumpFunction I x₀) := inferInstance
  set e := extChartAt I x₀ with he
  have ht : IsOpen e.target := isOpen_extChartAt_target x₀
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (extChartAt_target_mem_nhds (I := I) x₀)
  let ρ : ContDiffBump (e x₀) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  have hρt : tsupport ρ ⊆ e.target := by rw [ρ.tsupport_eq]; exact hball
  let dn : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] E → ℝ :=
    { toFun := fun f z => if z ∈ e.target then ρ z * f (e.symm z) else 0
      map_add' := fun f g => by
        funext z
        simp only [Pi.add_apply]
        split_ifs
        · show ρ z * (f (e.symm z) + g (e.symm z)) = _
          ring
        · exact (add_zero 0).symm
      map_smul' := fun c f => by
        funext z
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs
        · show ρ z * (c • f (e.symm z)) = _
          rw [smul_eq_mul]; ring
        · exact (mul_zero c).symm }
  let mkC : ∀ F : E → ℝ, ContDiff ℝ ∞ F → C^∞⟮I, M; ℝ⟯ := fun F hF =>
    ⟨fun y => χ y • F (e y), χ.contMDiff_smul
      (hF.contMDiff.comp_contMDiffOn contMDiffOn_extChartAt)⟩
  let lft : (E → ℝ) → C^∞⟮I, M; ℝ⟯ := fun F => if hF : ContDiff ℝ ∞ F then mkC F hF else 0
  have lft_apply : ∀ F : E → ℝ, ContDiff ℝ ∞ F → ∀ y, lft F y = χ y * F (e y) := by
    intro F hF y
    simp only [lft, dif_pos hF]
    rfl
  refine ⟨dn, lft, interior {y | χ y = 1} ∩ ((chartAt H x₀).source ∩ e ⁻¹' Metric.ball (e x₀) (δ / 2)),
    ?_, ⟨?_, mem_chart_source H x₀, Metric.mem_ball_self (half_pos hδ)⟩,
    fun y hy => hy.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · refine isOpen_interior.inter ?_
    have h := isOpen_extChartAt_preimage (I := I) x₀ (Metric.isOpen_ball (x := e x₀) (ε := δ / 2))
    rwa [← he] at h
  · exact mem_interior_iff_mem_nhds.2 χ.eventuallyEq_one
  · intro f
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ e.target
    · have h1 : ContDiffOn ℝ ∞ (fun w => ρ w * f (e.symm w)) e.target :=
        ρ.contDiff.contDiffOn.mul (contMDiffOn_iff_contDiffOn.1
          (f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)))
      refine (h1.contDiffAt (ht.mem_nhds hz)).congr_of_eventuallyEq ?_
      filter_upwards [ht.mem_nhds hz] with w hw
      exact if_pos hw
    · have hz' : z ∉ tsupport ρ := fun h => hz (hρt h)
      refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => (0 : ℝ)) ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz'] with w hw
      show (if w ∈ e.target then ρ w * f (e.symm w) else 0) = 0
      split_ifs
      · rw [hw]; exact zero_mul _
      · rfl
  · intro F G hF hG
    ext y
    rw [lft_apply (F + G) (hF.add hG)]
    show _ = lft F y + lft G y
    rw [lft_apply F hF, lft_apply G hG, Pi.add_apply, mul_add]
  · intro c F hF
    ext y
    rw [lft_apply (c • F) (hF.const_smul c)]
    show _ = c • lft F y
    rw [lft_apply F hF, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
  · intro f y hy
    have h1 : e y ∈ Metric.ball (e x₀) (δ / 2) := hy.2.2
    filter_upwards [Metric.isOpen_ball.mem_nhds h1] with z hz
    have hz1 : z ∈ Metric.closedBall (e x₀) (δ / 2) := Metric.ball_subset_closedBall hz
    have hz2 : z ∈ e.target :=
      hball (Metric.closedBall_subset_closedBall (half_le_self hδ.le) hz1)
    show (if z ∈ e.target then ρ z * f (e.symm z) else 0) = _
    rw [if_pos hz2, ρ.one_of_mem_closedBall hz1, one_mul]
  · intro F hF y hy
    rw [lft_apply F hF, interior_subset hy.1, one_mul]

variable (I) in
/-- **Coordinates at a point**: globally defined smooth functions `Y i` and operators `P i` with
Hadamard's lemma at `x₀`, the Leibniz rule and `P i (Y j) = δᵢⱼ` near `x₀`, and `P i f` the
value of the differential of `f` on the `i`-th coordinate vector near `x₀`. -/
theorem exists_coords (x₀ : M) (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) :
    ∃ (Y : Fin (Module.finrank ℝ E) → C^∞⟮I, M; ℝ⟯)
      (P : Fin (Module.finrank ℝ E) → C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯),
      (∀ f : C^∞⟮I, M; ℝ⟯, ∃ g : Fin (Module.finrank ℝ E) → C^∞⟮I, M; ℝ⟯, ⇑f =ᶠ[𝓝 x₀]
        ⇑(algebraMap ℝ C^∞⟮I, M; ℝ⟯ (f x₀) +
          ∑ i, (Y i - algebraMap ℝ _ (Y i x₀)) * g i)) ∧
      (∀ i (f g : C^∞⟮I, M; ℝ⟯), ⇑(P i (f * g)) =ᶠ[𝓝 x₀] ⇑(P i f * g + f * P i g)) ∧
      (∀ i j, ⇑(P i (Y j)) =ᶠ[𝓝 x₀] fun _ => if i = j then 1 else 0) ∧
      ∀ f : C^∞⟮I, M; ℝ⟯, ∀ᶠ y in 𝓝 x₀, ∀ i,
        mvfderiv I f y (tangentCoordChange I x₀ y y (b i)) = P i f y := by
  classical
  obtain ⟨down, lift, V, hVo, hxV, hVs, hdown, hadd, hsmul, hdn, hlift⟩ := exists_lift I x₀
  set e := extChartAt I x₀ with he
  let c : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ := fun i =>
    LinearMap.toContinuousLinearMap (b.coord i)
  let Y : Fin (Module.finrank ℝ E) → C^∞⟮I, M; ℝ⟯ := fun i => lift (c i)
  have hd : ∀ (i : Fin (Module.finrank ℝ E)) (f : C^∞⟮I, M; ℝ⟯),
      ContDiff ℝ ∞ fun z => fderiv ℝ (down f) z (b i) := fun i f =>
    ((hdown f).fderiv_right (by simp)).clm_apply contDiff_const
  let P : Fin (Module.finrank ℝ E) → C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ := fun i =>
    { toFun := fun f => lift fun z => fderiv ℝ (down f) z (b i)
      map_add' := fun f g => by
        rw [← hadd _ _ (hd i f) (hd i g)]
        congr 1
        funext z
        rw [map_add, fderiv_add ((hdown f).differentiable (by simp) z)
          ((hdown g).differentiable (by simp) z)]
        rfl
      map_smul' := fun a f => by
        rw [RingHom.id_apply, ← hsmul a _ (hd i f)]
        congr 1
        funext z
        rw [map_smul, fderiv_const_smul ((hdown f).differentiable (by simp) z)]
        rfl }
  have hVx : ∀ᶠ y in 𝓝 x₀, y ∈ V := hVo.mem_nhds hxV
  have hPy : ∀ i f, ∀ y ∈ V, P i f y = fderiv ℝ (down f) (e y) (b i) := fun i f y hy =>
    hlift _ (hd i f) y hy
  have hYy : ∀ i, ∀ y ∈ V, Y i y = c i (e y) := fun i y hy => hlift _ (c i).contDiff y hy
  have hsrc : ∀ y ∈ V, y ∈ e.source := fun y hy => by
    rw [he, extChartAt_source]; exact hVs hy
  have hdn' : ∀ f, ∀ y ∈ V, down f (e y) = f y := fun f y hy => by
    rw [(hdn f y hy).self_of_nhds, e.left_inv (hsrc y hy)]
  have hcs : ∀ y ∈ V, ∀ᶠ z in 𝓝 (e y), e.symm z ∈ V ∧ z ∈ e.target := fun y hy => by
    have h1 : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
      have := (continuousAt_extChartAt_symm' (I := I) (x := x₀) (hsrc y hy)).tendsto
      rwa [extChartAt, OpenPartialHomeomorph.extend_left_inv] at this
      exact hVs hy
    exact (h1.eventually (hVo.mem_nhds hy)).and
      (extChartAt_target_mem_nhds' (e.map_source (hsrc y hy)))
  have hsum : ∀ w : E, w = ∑ i, c i w • b i := fun w => (b.sum_repr w).symm
  refine ⟨Y, P, fun f => ?_, fun i f g => ?_, fun i j => ?_, fun f => ?_⟩
  · let F : E → ℝ := fun z => down f (z + e x₀)
    have hF : ContDiff ℝ ∞ F := (hdown f).comp (contDiff_id.add contDiff_const)
    have hg : ∀ i, ContDiff ℝ ∞ fun z => Hadamard.meanFDeriv F (z - e x₀) (b i) := fun i =>
      ((Hadamard.contDiff_meanFDeriv hF).comp (contDiff_id.sub contDiff_const)).clm_apply
        contDiff_const
    refine ⟨fun i => lift fun z => Hadamard.meanFDeriv F (z - e x₀) (b i), ?_⟩
    filter_upwards [hVx] with y hy
    have key := Hadamard.meanFDeriv_apply hF (e y - e x₀)
    conv_lhs at key => arg 2; rw [hsum (e y - e x₀)]
    simp only [F, sub_add_cancel, zero_add, hdn' f y hy, hdn' f x₀ hxV, map_sum,
      map_smul, smul_eq_mul] at key
    let evy : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] ℝ :=
      (Pi.evalAlgHom ℝ (fun _ : M => ℝ) y).comp ContMDiffMap.coeFnAlgHom
    have hevy : ∀ G : C^∞⟮I, M; ℝ⟯, evy G = G y := fun _ => rfl
    rw [← hevy f, ← hevy (algebraMap ℝ _ _ + _)]
    simp only [map_add, map_sum, map_mul, map_sub, AlgHom.commutes]
    simp only [hevy, Algebra.algebraMap_self, RingHom.id_apply, hYy _ y hy, hYy _ x₀ hxV,
      hlift _ (hg _) y hy]
    rw [← sub_eq_iff_eq_add', ← key]
    simp only [F, map_sub]
  · filter_upwards [hVx] with y hy
    show P i (f * g) y = P i f y * g y + f y * P i g y
    have heq : down (f * g) =ᶠ[𝓝 (e y)] down f * down g := by
      filter_upwards [hdn (f * g) y hy, hdn f y hy, hdn g y hy] with z h1 h2 h3
      rw [Pi.mul_apply, h1, h2, h3]
      rfl
    rw [hPy _ _ y hy, hPy _ _ y hy, hPy _ _ y hy, heq.fderiv_eq,
      fderiv_mul ((hdown f).differentiable (by simp) _) ((hdown g).differentiable (by simp) _)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
      hdn' f y hy, hdn' g y hy]
    ring
  · filter_upwards [hVx] with y hy
    have heq : down (Y j) =ᶠ[𝓝 (e y)] c j := by
      filter_upwards [hdn (Y j) y hy, hcs y hy] with z h1 h2
      rw [h1, hYy j _ h2.1, e.right_inv h2.2]
    rw [hPy _ _ y hy, heq.fderiv_eq, ContinuousLinearMap.fderiv]
    show b.coord j (b i) = _
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  · filter_upwards [hVx] with y hy i
    have heq : ⇑f =ᶠ[𝓝 y] down f ∘ e := by
      filter_upwards [hVo.mem_nhds hy] with w hw using (hdn' f w hw).symm
    show (mfderiv I 𝓘(ℝ, ℝ) f y _ : ℝ) = _
    rw [heq.mfderiv_eq]
    refine (mfderiv_comp_apply y ((hdown f).differentiable (by simp) _).mdifferentiableAt
      (mdifferentiableAt_extChartAt (hVs hy)) _).trans ?_
    rw [mfderiv_eq_fderiv, hPy i f y hy,
      Manifold.mfderiv_extChartAt_eq_tangentCoordChange (hVs hy)]
    refine congrArg (fderiv ℝ (down f) (e y)) ?_
    exact (tangentCoordChange_comp (I := I)
      ⟨⟨hsrc y hy, mem_extChartAt_source y⟩, hsrc y hy⟩).trans
        (tangentCoordChange_self (I := I) (hsrc y hy))

variable (I) in
omit [I.Boundaryless] in
/-- The value of a smooth form on the coordinate vectors at `x₀` extends to a smooth function
on the manifold. -/
theorem exists_contMDiffMap_apply_coordVector (x₀ : M) {k : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (hη : IsSmoothForm I η)
    (v : Fin k → E) :
    ∃ h : C^∞⟮I, M; ℝ⟯, ∀ᶠ y in 𝓝 x₀,
      h y = η y fun i => tangentCoordChange I x₀ y y (v i) := by
  obtain ⟨χ⟩ : Nonempty (SmoothBumpFunction I x₀) := inferInstance
  have h1 : ContDiffOn ℝ ∞ (fun z => formInChartB I x₀ η z v) (extChartAt I x₀).target :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ v).contDiff.comp_contDiffOn
      ((ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ) (E := E) (F := ℝ)
        (ι := Fin k)).contDiff.comp_contDiffOn (hη x₀))
  have h2 : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun y => formInChartB I x₀ η (extChartAt I x₀ y) v) (chartAt H x₀).source := by
    refine h1.contMDiffOn.comp contMDiffOn_extChartAt fun y hy => ?_
    exact (extChartAt I x₀).map_source (by rwa [extChartAt_source])
  refine ⟨⟨_, χ.contMDiff_smul h2⟩, ?_⟩
  filter_upwards [χ.eventuallyEq_one, extChartAt_source_mem_nhds (I := I) x₀] with y hy hs
  show χ y • formInChartB I x₀ η (extChartAt I x₀ y) v = _
  rw [hy, Pi.one_apply, one_smul]
  unfold formInChartB
  rw [(extChartAt I x₀).left_inv hs]
  rfl

end Manifold.SuperPoint
