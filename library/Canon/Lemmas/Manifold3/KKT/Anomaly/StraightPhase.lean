/-
The rate of the boundary data of a change of framing once the rotation is switched on.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.DataRate
import Canon.Lemmas.Manifold3.KKT.Stokes.EdgeFormRules

/-!
# The rate once the rotation is switched on

In the last two thirds of the parameter the data is the solid angle of a place that is linear in
the direction.  So the forms of the edges see the screen and the motion of the parameter and the
place only through one configuration of screens, which has too few dimensions, and the product
vanishes.  So for every value of the parameter the rate is the one computed while the rotation is
switched on.

## Main results

* `Manifold3.KKT.diagonalValue_framingData`: the rate for all values of the parameter.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace
open Jacobi.Convergence (tripleDet)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT

/-- The preimage under the segment is linear in the direction. -/
theorem segmentPreimage_eq_sum (r : Fin 3 → R3) (t : ℝ) (d : R3) :
    segmentPreimage r t d = ∑ j, d j • segmentPreimage r t (EuclideanSpace.single j 1) := by
  ext i
  fin_cases i <;> simp [segmentPreimage, Fin.sum_univ_three] <;> ring

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {r : M → Fin 3 → R3}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The moved place is linear in the direction. -/
theorem movedPlace_eq_sum (q : ℝ × (M × R3)) :
    movedPlace r q = ∑ j, q.2.2 j • movedPlace r (q.1, q.2.1, EuclideanSpace.single j 1) := by
  simp only [movedPlace, framePlace_eq, turningPoint, movedDirection]
  rw [segmentPreimage_eq_sum, map_sum]
  simp only [map_smul]

/-- The differential of a combination of maps with the coordinates of the direction as
coefficients. -/
theorem mfderiv_sum_coord_smul {g : Fin 3 → ℝ × (M × R3) → R3} {q : ℝ × (M × R3)}
    (hg : ∀ j, ContMDiffAt familyModel 𝓘(ℝ, R3) ∞ (g j) q) (X : ℝ × (R3 × R3)) :
    (show R3 from mfderiv familyModel 𝓘(ℝ, R3) (fun w => ∑ j, w.2.2 j • g j w) q X) =
      ∑ j, (X.2.2 j • g j q +
        q.2.2 j • (show R3 from mfderiv familyModel 𝓘(ℝ, R3) (g j) q X)) := by
  let F : ℝ × (M × R3) → R3 × (Fin 3 → R3) := fun w => (w.2.2, fun j => g j w)
  let c : Fin 3 → R3 × (Fin 3 → R3) →L[ℝ] ℝ := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).comp (ContinuousLinearMap.fst ℝ R3 (Fin 3 → R3))
  let π : Fin 3 → R3 × (Fin 3 → R3) →L[ℝ] R3 := fun j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => R3) j).comp
      (ContinuousLinearMap.snd ℝ R3 (Fin 3 → R3))
  have hF : MDifferentiableAt familyModel 𝓘(ℝ, R3 × (Fin 3 → R3)) F q :=
    ((contMDiff_direction q).prodMk_space (contMDiffAt_pi_space.2 hg)).mdifferentiableAt (by simp)
  have hc : ∀ j, c j (show R3 × (Fin 3 → R3) from
      mfderiv familyModel 𝓘(ℝ, R3 × (Fin 3 → R3)) F q X) = X.2.2 j := fun j => by
    have h := mfderiv_after (φ := (Prod.fst : R3 × (Fin 3 → R3) → R3)) differentiableAt_fst hF X
    rw [fderiv_fst] at h
    exact congrArg (fun y : R3 => y j)
      (h.symm.trans (congrArg (fun L : ℝ × (R3 × R3) →L[ℝ] R3 => L X) (mfderiv_direction q)))
  have hπ : ∀ j, π j (show R3 × (Fin 3 → R3) from
      mfderiv familyModel 𝓘(ℝ, R3 × (Fin 3 → R3)) F q X) =
        (show R3 from mfderiv familyModel 𝓘(ℝ, R3) (g j) q X) := fun j => by
    have h := mfderiv_after (π j).differentiableAt hF X
    rw [(π j).fderiv] at h
    exact h.symm
  have hφ : HasFDerivAt (fun z => ∑ j, c j z • π j z)
      (∑ j, (c j (F q) • π j + (c j).smulRight (π j (F q)))) (F q) :=
    HasFDerivAt.fun_sum fun j _ => (c j).hasFDerivAt.fun_smul (π j).hasFDerivAt
  have h := mfderiv_after hφ.differentiableAt hF X
  rw [hφ.fderiv] at h
  refine h.trans ?_
  generalize (show R3 × (Fin 3 → R3) from
    mfderiv familyModel 𝓘(ℝ, R3 × (Fin 3 → R3)) F q X) = y at hc hπ ⊢
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_apply, ContinuousLinearMap.smulRight_apply, hc j]
  exact (add_comm _ _).trans (congrArg (X.2.2 j • g j q + q.2.2 j • ·) (hπ j))

variable (hdet : ∀ x, 0 < tripleDet (r x 0) (r x 1) (r x 2))
  (hr : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → R3) ∞ r)

include hdet hr

/-- The differential of the moved place. -/
theorem mfderiv_movedPlace {u : ℝ} {x : M} {d : R3} (X : ℝ × (R3 × R3)) :
    (mfderiv familyModel (𝓡 3) (movedPlace r) (u, x, d) X : R3) =
      ∑ j, (X.2.2 j • movedPlace r (u, x, EuclideanSpace.single j 1) +
        d j • (show R3 from mfderiv familyModel (𝓡 3) (movedPlace r)
          (u, x, EuclideanSpace.single j 1) ((X.1, X.2.1, 0) : ℝ × (R3 × R3)))) := by
  let base : Fin 3 → ℝ × (M × R3) → ℝ × (M × R3) :=
    fun j w => (w.1, w.2.1, EuclideanSpace.single j 1)
  set q : ℝ × (M × R3) := (u, x, d)
  have hbase : ∀ j, HasMFDerivAt familyModel familyModel (base j) q
      ((ContinuousLinearMap.fst ℝ ℝ (R3 × R3)).prod
        (((ContinuousLinearMap.fst ℝ R3 R3).comp (ContinuousLinearMap.snd ℝ ℝ (R3 × R3))).prod
          (0 : ℝ × (R3 × R3) →L[ℝ] R3))) := fun j =>
    (hasMFDerivAt_fst q).prodMk (((hasMFDerivAt_fst q.2).comp q (hasMFDerivAt_snd q)).prodMk
      (hasMFDerivAt_const (EuclideanSpace.single j (1 : ℝ)) q))
  have hplace : ∀ j, ContMDiffAt familyModel 𝓘(ℝ, R3) ∞ (movedPlace r) (base j q) := fun j =>
    (contDiff_framePlace.contDiffAt).comp_contMDiffAt (x := base j q)
      (contMDiffAt_points hdet hr (q := base j q)
        (show base j q ∈ directionsSet from by simp [base, directionsSet])).2.1
  have hsmooth : ∀ j, ContMDiff familyModel familyModel ∞ (base j) := fun j =>
    contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk contMDiff_const)
  have hsum : movedPlace r = fun w => ∑ j, w.2.2 j • movedPlace r (base j w) :=
    funext fun w => movedPlace_eq_sum w
  have key := mfderiv_sum_coord_smul (g := fun j w => movedPlace r (base j w))
    (fun j => (hplace j).comp q ((hsmooth j) q)) X
  rw [← hsum] at key
  refine key.trans (Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg (fun y : R3 => X.2.2 j • movedPlace r (base j q) + d j • y)
    (congrArg (fun L : ℝ × (R3 × R3) →L[ℝ] R3 => L X)
      (((hplace j).mdifferentiableAt (by simp)).hasMFDerivAt.comp q (hbase j)).mfderiv)

/-- The product of the data over the edges of a screen vanishes. -/
theorem screenValue_framingData_of_gt {V : Type*} [Fintype V] [DecidableEq V]
    {p : V × Fin 3 → V × Fin 3} {T : Finset (V × Fin 3)} (a : V) (hp : Function.Involutive p)
    (hT : ∀ h, h ∈ T ↔ p h ∉ T) {u : V → R3} (hne : ∀ h ∈ T, edgeDifference p h u ≠ 0) {t : ℝ}
    (ht : 1 / 3 < t) (x : M) (ρ : (V → R3) →ₗ[ℝ] ℝ) (Y : Fin 4 → ℝ × R3) :
    screenValue a hp hT (dataEdgeForm (framingData r) t x p u) ρ Y = 0 := by
  classical
  let G : Fin 3 → ℝ × R3 →ₗ[ℝ] R3 := fun j =>
    (show ℝ × (R3 × R3) →L[ℝ] R3 from mfderiv familyModel (𝓡 3) (movedPlace r)
        (t, x, EuclideanSpace.single j 1)).toLinearMap.comp
      ((LinearMap.fst ℝ ℝ R3).prod ((LinearMap.snd ℝ ℝ R3).prod (0 : ℝ × R3 →ₗ[ℝ] R3)))
  let co : V → Fin 3 → (ℝ × R3) × (V → R3) →ₗ[ℝ] ℝ := fun v j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).toLinearMap.comp
      ((LinearMap.proj (R := ℝ) (φ := fun _ : V => R3) v).comp
        (LinearMap.snd ℝ (ℝ × R3) (V → R3)))
  let Φ : (ℝ × R3) × (V → R3) →ₗ[ℝ] V → R3 :=
    LinearMap.pi (φ := fun _ : V => R3) fun v => ∑ j,
      ((co v j).smulRight (movedPlace r (t, x, EuclideanSpace.single j 1)) +
        u v j • (G j).comp (LinearMap.fst ℝ (ℝ × R3) (V → R3)))
  let Λ : (ℝ × R3) × (V → R3) →ₗ[ℝ] {v // v ≠ a} → R3 :=
    (LinearMap.pi (φ := fun _ : {v // v ≠ a} => R3) fun v : {v // v ≠ a} =>
      LinearMap.proj (R := ℝ) (φ := fun _ : V => R3) v.1 -
        LinearMap.proj (R := ℝ) (φ := fun _ : V => R3) a).comp Φ
  refine edgeForm_eq_zero_of_rank hp hT _ _ (Q := fun _ => True) (fun _ _ => trivial) Λ ?_
    fun h hh _ X Z hX => ?_
  · have hcard : Fintype.card {v // v ≠ a} < Fintype.card V :=
      Fintype.card_subtype_lt (p := fun v => v ≠ a) (x := a) (by simp)
    rw [Module.finrank_pi_fintype]
    simp only [finrank_euclideanSpace_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Fintype.card_subtype_true, Fintype.card_prod, Fintype.card_fin]
    omega
  · have hΛ : ∀ v, Φ X v = Φ X a := fun v => by
      by_cases hv : v = a
      · rw [hv]
      · exact sub_eq_zero.1 (congrFun hX ⟨v, hv⟩)
    have hzero : (mfderiv familyModel (𝓡 3) (movedPlace r) (t, x, edgeDifference p h u)
        ((X.1.1, X.1.2, edgeDifference p h X.2) : ℝ × (R3 × R3)) : R3) = 0 := by
      rw [mfderiv_movedPlace hdet hr]
      refine Eq.trans ?_ (sub_eq_zero.2 ((hΛ (p h).1).trans (hΛ h.1).symm))
      refine Eq.symm ?_
      simp only [Φ, LinearMap.pi_apply, LinearMap.sum_apply]
      refine (Finset.sum_sub_distrib _ _).symm.trans (Finset.sum_congr rfl fun j _ => ?_)
      have key : ∀ (P y : R3) (α β γ δ : ℝ),
          α • P + γ • y - (β • P + δ • y) = (α - β) • P + (γ - δ) • y := fun P y α β γ δ => by
        rw [sub_smul, sub_smul]
        abel
      exact key _ _ _ _ _ _
    refine ⟨?_, ?_⟩ <;>
      rw [dataEdgeForm_apply, framingData_eq_movedPlace hdet hr ht (hne h hh)]
    · erw [hzero]
      exact (solidAngleForm _).map_coord_zero 0 rfl
    · erw [hzero]
      exact (solidAngleForm _).map_coord_zero 1 rfl

/-- **The rate** of the data for every value of the parameter. -/
theorem diagonalValue_framingData {k : ℕ} {D : Jacobi.Diagram (Fin k) Empty} (hD : D.HasNoLoop)
    (t : ℝ) (x : M) (v : Fin 3 → R3) :
    diagonalValue (framingData r) D t x v = turningRate t * graphCoefficient D *
      tripleDet (mapAxis (fun y => rowFrame (r y)) x (v 0))
        (mapAxis (fun y => rowFrame (r y)) x (v 1))
        (mapAxis (fun y => rowFrame (r y)) x (v 2)) := by
  rcases lt_or_ge t (2 / 3) with ht | ht
  · exact diagonalValue_framingData_turning hdet hr ht hD x v
  rw [turningRate_of_ge (le_trans (by norm_num) ht), zero_mul, zero_mul]
  cases k with
  | zero => rfl
  | succ k =>
    simp only [diagonalValue]
    rw [setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_, mul_zero]
    exact screenValue_framingData_of_gt hdet hr 0 _ _
      (fun h _ e => Jacobi.PointClusters.slot_ends_ne hD h (hy.1 (sub_eq_zero.1 e)).symm)
      (lt_of_lt_of_le (by norm_num) ht) x _ _

end Manifold3.KKT

end
