import Canon.Other.Proofs.Lemmas.Manifold.GaugeCovariance
import Canon.Other.Proofs.Lemmas.Manifold.GaugePullback
import Canon.Other.Proofs.Lemmas.Manifold.UnitaryTransport
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Flat connections on a product with the line

A flat connection pulled back to the product of a manifold with the line is, after the gauge of
transport along the line, the pullback of its restriction at time zero. If the map to the
connection's manifold has period `T` in time, the transport over a period is covariantly constant.

## Main results

* `Canon.MatrixOneForm.pullback_extChartAt_symm_self`
* `Canon.IsSUConnection.exists_lineGauge`
-/

noncomputable section

open Set Filter Matrix
open scoped Manifold Topology ContDiff

namespace Canon

variable {E H X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {n : ℕ}

/-- At the centre of a preferred chart the form read in the chart is the form. -/
theorem MatrixOneForm.pullback_extChartAt_symm_self (A : MatrixOneForm I X n) (x : X) (v : E) :
    A.pullback (extChartAt I x).symm (extChartAt I x x) v = A x v := by
  have h := mfderivWithin_range_extChartAt_symm (I := I) (x := x)
  rw [I.range_eq_univ, mfderivWithin_univ] at h
  show A ((extChartAt I x).symm (extChartAt I x x))
    (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x x) v) = A x v
  rw [h, extChartAt_to_inv]
  rfl

variable [FiniteDimensional ℝ E] [BoundarylessManifold I X]
  {E' H' M : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold J ∞ M] [BoundarylessManifold J M]

/-- **The gauge of transport along the line.** -/
theorem IsSUConnection.exists_lineGauge {A : MatrixOneForm J M n} (hA : IsSUConnection A)
    (hflat : IsFlatConnection A) {π : X × ℝ → M} (hπ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) J ∞ π) {T : ℝ}
    (hper : ∀ x t, π (x, t + T) = π (x, t)) :
    ∃ (g : X → ℝ → Matrix (Fin n) (Fin n) ℂ) (P : X → Matrix (Fin n) (Fin n) ℂ),
      IsGaugeTransformation (I.prod 𝓘(ℝ, ℝ)) (fun z : X × ℝ ↦ g z.1 z.2) ∧
      IsGaugeTransformation I P ∧ (∀ x t, g x (t + T) = g x t * P x) ∧
      covariantDifferential (A.comap I fun x ↦ π (x, 0)) P = 0 ∧
      ∀ (z : X × ℝ) (v : E × ℝ),
        gaugeTransform (fun z : X × ℝ ↦ g z.1 z.2) (A.comap (I.prod 𝓘(ℝ, ℝ)) π) z v =
          (A.comap I fun x ↦ π (x, 0)) z.1 v.1 := by
  have hj : ∀ x : X, ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ fun s : ℝ ↦ (x, s) :=
    fun x ↦ contMDiff_const.prodMk contMDiff_id
  have hι : ∀ t : ℝ, ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞ fun x : X ↦ (x, t) :=
    fun t ↦ contMDiff_id.prodMk contMDiff_const
  have hψ : ∀ x : X, ∀ y ∈ (extChartAt I x).target, ∀ t : ℝ,
      ContMDiffAt 𝓘(ℝ, E × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun z : E × ℝ ↦ ((extChartAt I x).symm z.1, z.2)) (y, t) := fun x y hy t ↦ by
    have h := ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds hy)).prodMap (f := (extChartAt I x).symm)
        (contMDiff_id (I := 𝓘(ℝ, ℝ)) (M := ℝ) (n := ∞) t)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h
  -- transport along the line
  set a : X → ℝ → Matrix (Fin n) (Fin n) ℂ := fun x t ↦ A.pullback (fun s ↦ π (x, s)) t 1 with ha
  have has : ∀ i j, ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ fun z : X × ℝ ↦ a z.1 z.2 i j := by
    intro i j z₀
    set χ := extChartAt I z₀.1
    set F := π ∘ fun z : E × ℝ ↦ (χ.symm z.1, z.2)
    have hF : ∀ y ∈ χ.target, ∀ t, ContMDiffAt 𝓘(ℝ, E × ℝ) J ∞ F (y, t) := fun y hy t ↦
      (hπ _).comp _ (hψ _ y hy t)
    have hχ : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E × ℝ) ∞ (fun z : X × ℝ ↦ (χ z.1, z.2)) z₀ :=
      ((contMDiffAt_extChartAt (x := z₀.1)).comp z₀ contMDiffAt_fst).prodMk_space contMDiffAt_snd
    refine ((hA.contDiffOn.contDiffAt_pullback (hF _ (mem_extChartAt_target z₀.1) z₀.2)
      ((0 : E), (1 : ℝ)) i j).contMDiffAt.comp z₀ hχ).congr_of_eventuallyEq ?_
    filter_upwards [((isOpen_extChartAt_source (I := I) z₀.1).preimage continuous_fst).mem_nhds
      (mem_extChartAt_source z₀.1)] with z hz
    have h1 := MatrixOneForm.pullback_comp A (F := F) (φ := fun s : ℝ ↦ (χ z.1, s)) (z := z.2)
      ((hF _ (χ.map_source hz) z.2).mdifferentiableAt (by simp))
      ((differentiableAt_const _).prodMk differentiableAt_id) 1
    have he : (F ∘ fun s : ℝ ↦ (χ z.1, s)) = fun s ↦ π (z.1, s) := by
      funext s
      show π (χ.symm (χ z.1), s) = _
      rw [χ.left_inv hz]
    rw [he, show fderiv ℝ (fun r : ℝ ↦ (χ z.1, r)) z.2 1 = ((0 : E), (1 : ℝ)) from
      congrArg (fun L : ℝ →L[ℝ] E × ℝ ↦ L 1)
        ((hasFDerivAt_const (χ z.1) z.2).prodMk (hasFDerivAt_id z.2)).fderiv]
      at h1
    exact congrFun (congrFun h1 i) j
  obtain ⟨g, hg0, hgm, hgd, hgs⟩ := exists_unitaryTransport (I := I) has
    (fun x t ↦ hA.conjTranspose_eq_neg _ _) (fun x t ↦ hA.trace_eq_zero _ _)
  set G : X × ℝ → Matrix (Fin n) (Fin n) ℂ := fun z ↦ g z.1 z.2
  have hG : IsGaugeTransformation (I.prod 𝓘(ℝ, ℝ)) G := ⟨fun z ↦ hgm _ _, hgs⟩
  have hGd : ∀ i j, MDifferentiable (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) fun z ↦ G z i j := fun i j ↦
    (hgs i j).mdifferentiable (by simp)
  set C := gaugeTransform G (A.comap (I.prod 𝓘(ℝ, ℝ)) π)
  have hCsu : IsSUConnection C := hG.isSUConnection_gaugeTransform (hA.comap hπ)
  have hCflat : IsFlatConnection C :=
    hG.isFlatConnection_gaugeTransform (hA.comap hπ) (hflat.comap hA hπ)
  -- nothing along the line
  have hline : ∀ x t, (C.comap 𝓘(ℝ, ℝ) fun s : ℝ ↦ (x, s)) t (1 : ℝ) = 0 := fun x t ↦ by
    have hmd : matrixDifferential 𝓘(ℝ, ℝ) (fun s ↦ g x s) t (1 : ℝ) = -(a x t * g x t) := by
      ext i j
      have h := (hgd x t i j).hasFDerivAt.hasMFDerivAt.mfderiv
      exact (congrArg (fun L ↦ L (1 : ℝ)) h :).trans (one_smul ℝ _)
    rw [MatrixOneForm.comap_gaugeTransform _ hGd ((hj x).mdifferentiable (by simp)),
      MatrixOneForm.comap_comap _ (hπ.mdifferentiable (by simp))
        ((hj x).mdifferentiable (by simp))]
    refine (gaugeTransform_apply _ _ _ _).trans ?_
    erw [hmd]
    show (g x t)ᴴ * (a x t * g x t + -(a x t * g x t)) = 0
    rw [add_neg_cancel, mul_zero]
  -- nothing changes in time
  have hconst : ∀ x (v : E) t,
      (C.comap I fun y ↦ (y, t)) x v = (C.comap I fun y ↦ (y, (0 : ℝ))) x v := by
    intro x v t
    set χ := extChartAt I x
    set ψ := fun z : E × ℝ ↦ (χ.symm z.1, z.2)
    have hslice : ∀ s, C.pullback ψ (χ x, s) (v, 0) = (C.comap I fun y ↦ (y, s)) x v := fun s ↦ by
      rw [← MatrixOneForm.pullback_extChartAt_symm_self (C.comap I fun y ↦ (y, s)) x v,
        MatrixOneForm.pullback_comap ((hι s).mdifferentiable (by simp) _)
          (((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
            ((isOpen_extChartAt_target x).mem_nhds
              (mem_extChartAt_target x))).mdifferentiableAt (by simp))]
      have h1 := MatrixOneForm.pullback_comp C (F := ψ) (φ := fun y : E ↦ (y, s)) (z := χ x)
        ((hψ x _ (mem_extChartAt_target x) s).mdifferentiableAt (by simp))
        (differentiableAt_id.prodMk (differentiableAt_const _)) v
      rw [show fderiv ℝ (fun y : E ↦ (y, s)) (χ x) v = (v, (0 : ℝ)) from
        congrArg (fun L : E →L[ℝ] E × ℝ ↦ L v) ((hasFDerivAt_id (χ x)).prodMk
          (hasFDerivAt_const s (χ x))).fderiv] at h1
      exact h1.symm
    have hvert : ∀ z : E × ℝ, z.1 ∈ χ.target → C.pullback ψ z (0, 1) = 0 := fun z hz ↦ by
      have h1 := MatrixOneForm.pullback_comp C (F := ψ) (φ := fun r : ℝ ↦ (z.1, r)) (z := z.2)
        ((hψ x _ hz z.2).mdifferentiableAt (by simp))
        ((differentiableAt_const _).prodMk differentiableAt_id) 1
      rw [show fderiv ℝ (fun r : ℝ ↦ (z.1, r)) z.2 1 = ((0 : E), (1 : ℝ)) from
        congrArg (fun L : ℝ →L[ℝ] E × ℝ ↦ L 1)
          ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)).fderiv]
        at h1
      exact h1.symm.trans (hline (χ.symm z.1) z.2)
    have hd : ∀ s i j, HasDerivAt (fun r ↦ C.pullback ψ (χ x, r) (v, 0) i j) 0 s := by
      intro s i j
      have hc := hψ x _ (mem_extChartAt_target x) s
      have h0 := hCflat.curvature_pullback hc ((0 : E), (1 : ℝ)) (v, (0 : ℝ))
      have hD : directionalDerivative (C.pullback ψ) (χ x, s) (v, 0) (0, 1) = 0 := by
        ext k l
        have he : (fun z ↦ C.pullback ψ z ((0 : E), (1 : ℝ)) k l) =ᶠ[𝓝 (χ x, s)] fun _ ↦ (0 : ℂ) :=
          eventually_of_mem (((isOpen_extChartAt_target x).preimage continuous_fst).mem_nhds
            (mem_extChartAt_target x)) fun z hz ↦ congrFun (congrFun (hvert z hz) k) l
        simp [directionalDerivative, he.fderiv_eq]
      rw [curvature, hD, hvert _ (mem_extChartAt_target x)] at h0
      simp only [sub_zero, zero_mul, mul_zero, add_zero] at h0
      have h := (((hCsu.contDiffOn.contDiffAt_pullback hc (v, (0 : ℝ)) i j).differentiableAt
        (by simp)).hasFDerivAt).comp_hasDerivAt s
          ((hasDerivAt_const s (χ x)).prodMk (hasDerivAt_id s))
      exact h.congr_deriv (congrFun (congrFun h0 i) j)
    rw [← hslice, ← hslice]
    ext i j
    exact is_const_of_deriv_eq_zero (fun s ↦ (hd s i j).differentiableAt)
      (fun s ↦ (hd s i j).deriv) t 0
  have hzero : (C.comap I fun y ↦ (y, (0 : ℝ))) = A.comap I fun x ↦ π (x, 0) := by
    rw [MatrixOneForm.comap_gaugeTransform _ hGd ((hι 0).mdifferentiable (by simp)),
      MatrixOneForm.comap_comap _ (hπ.mdifferentiable (by simp))
        ((hι 0).mdifferentiable (by simp)),
      show (fun y ↦ G (y, 0)) = fun _ ↦ 1 from funext hg0, gaugeTransform_one]
    rfl
  -- the period
  have hP : IsGaugeTransformation I fun x ↦ g x T := hG.comp (hι T)
  have hshift : ∀ x t, g x (t + T) = g x t * g x T := by
    intro x t
    have haT : ∀ r, a x (r + T) = a x r := fun r ↦ by
      have h1 := MatrixOneForm.pullback_comp A (F := fun s ↦ π (x, s)) (φ := fun s ↦ s + T) (z := r)
        ((hπ.comp (hj x)).mdifferentiable (by simp) _) (differentiableAt_id.add_const T) 1
      rw [show ((fun s ↦ π (x, s)) ∘ fun s ↦ s + T) = fun s ↦ π (x, s) from funext (hper x),
        show fderiv ℝ (fun s : ℝ ↦ s + T) r 1 = 1 from
          congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) ((hasFDerivAt_id r).add_const T).fderiv] at h1
      exact h1.symm
    refine eqOn_of_skewTransport isOpen_univ isPreconnected_univ (a := a x)
      (u := fun r ↦ g x (r + T)) (v := fun r ↦ g x r * g x T)
      (fun r _ ↦ hA.conjTranspose_eq_neg _ _) (fun r _ i j ↦ ?_) (fun r _ i j ↦ ?_)
      (fun r _ ↦ (mem_specialUnitaryGroup_iff.1 (hgm x _)).1) (mem_univ 0) (by simp [hg0])
      (mem_univ t)
    · simpa [haT] using (hgd x (r + T) i j).comp_add_const r T
    · refine (hasDerivAt_entry_mul (hgd x r) (v := fun _ ↦ g x T) (v' := 0)
        (fun _ _ ↦ hasDerivAt_const r _) i j).congr_deriv ?_
      simp [mul_assoc]
  refine ⟨g, fun x ↦ g x T, hG, hP, hshift, ?_, fun z v ↦ ?_⟩
  · have h : gaugeTransform (fun x ↦ g x T) (A.comap I fun x ↦ π (x, 0)) =
        A.comap I fun x ↦ π (x, 0) := by
      have h1 := MatrixOneForm.comap_gaugeTransform (A.comap (I.prod 𝓘(ℝ, ℝ)) π) hGd
        ((hι T).mdifferentiable (by simp))
      rw [MatrixOneForm.comap_comap _ (hπ.mdifferentiable (by simp))
        ((hι T).mdifferentiable (by simp)),
        show π ∘ (fun y ↦ (y, T)) = fun x ↦ π (x, 0) from funext fun y ↦ by
          simpa using hper y 0] at h1
      rw [← h1, ← hzero]
      funext y
      ext w : 1
      exact hconst y w T
    funext x
    ext w : 1
    have h' := congrArg (fun X ↦ g x T * X) (congrArg (fun B ↦ B x w) h)
    simp only [gaugeTransform_apply, ← mul_assoc, hP.mul_conjTranspose, one_mul] at h'
    rw [covariantDifferential_apply, ← h']
    show _ = 0
    abel
  · obtain ⟨x, t⟩ := z
    obtain ⟨v, s⟩ := v
    have h1 : (C.comap I fun y ↦ (y, t)) x v = C (x, t) (v, (0 : ℝ)) :=
      congrArg (C (x, t)) (congrArg (fun L ↦ L v) (mfderiv_prod_left (I := I) (I' := 𝓘(ℝ, ℝ))
        (x₀ := x) (y₀ := t)) :)
    have h2 : C (x, t) ((0 : E), (1 : ℝ)) = 0 :=
      (congrArg (C (x, t)) (congrArg (fun L ↦ L (1 : ℝ)) (mfderiv_prod_right (I := I)
        (I' := 𝓘(ℝ, ℝ)) (x₀ := x) (y₀ := t)) :)).symm.trans (hline x t)
    have h3 := (h1.symm.trans (hconst x v t)).trans (congrArg (fun B ↦ B x v) hzero :)
    let L : E × ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ := C (x, t)
    have h4 : L (v, s) = L (v, 0) + s • L ((0 : E), (1 : ℝ)) := by
      rw [← map_smul, ← map_add]
      simp
    show L (v, s) = _
    rw [h4, show L ((0 : E), (1 : ℝ)) = 0 from h2, smul_zero, add_zero]
    exact h3

end Canon

end
