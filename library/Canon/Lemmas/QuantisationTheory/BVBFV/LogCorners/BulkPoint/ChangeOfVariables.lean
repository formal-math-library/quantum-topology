/-
The fibre integrand in parameters of the new point.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.WedgeList
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.HalfSpaceFibre
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The fibre integrand in parameters of the new point

When the coordinates of a tree with one point more depend on those of the old tree and a parameter
of the new point, the integrand over the new point times the Jacobian is the pulled-back form
contracted with the frame of the parameters.  When a scale is a quotient of two parameters the
contraction is the inverse of one of them times a smooth expression.

## Main results

* `QuantisationTheory.BVBFV.ModelTree.det_smul_pulledIntegrand`: the change of parameters.
* `QuantisationTheory.BVBFV.apply_append_quotient_scale`: the contraction at a quotient of scales.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open _root_.BVBFV (frameContraction append_update_castAdd append_update_natAdd apply_append_congr
  apply_append_eq_det_mul)
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {q N : ℕ}

/-- Adding multiples of one vector to the first arguments is linear in the multiples. -/
theorem apply_append_add_smul (Θ : V [⋀^Fin (q + N)]→L[ℝ] ℝ) (v : Fin q → V) (f : Fin N → V)
    (z : V) (s : Fin q → ℝ) :
    Θ (Fin.append (fun i => v i + s i • z) f) =
      Θ (Fin.append v f) + ∑ i, s i * Θ (Fin.append (update v i z) f) := by
  classical
  suffices h : ∀ t : Finset (Fin q),
      Θ (Fin.append (fun i => if i ∈ t then v i + s i • z else v i) f) = Θ (Fin.append v f) +
        ∑ i ∈ t, s i * Θ (Fin.append (update v i z) f) by
    simpa using h Finset.univ
  intro t
  induction t using Finset.induction_on generalizing v with
  | empty => simp
  | insert a t ha ih =>
    have e : (fun i => if i ∈ insert a t then v i + s i • z else v i) =
        fun i => if i ∈ t then update v a (v a + s a • z) i + s i • z
          else update v a (v a + s a • z) i := by
      funext i
      rcases eq_or_ne i a with rfl | hne
      · simp [ha]
      · simp [hne]
    rw [e, ih, Finset.sum_insert ha, append_update_castAdd,
      Θ.map_update_add, Θ.map_update_smul, ← append_update_castAdd, ← append_update_castAdd,
      update_eq_self, smul_eq_mul, add_assoc]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ a := fun h => ha (h ▸ hi)
    have hzero : Θ (Fin.append (update (update v i z) a z) f) = 0 :=
      Θ.map_eq_zero_of_eq _ (i := Fin.castAdd N i) (j := Fin.castAdd N a)
        (by simp [update_of_ne hne]) (by simpa using hne)
    congr 1
    rw [update_comm hne.symm, append_update_castAdd, Θ.map_update_add, Θ.map_update_smul,
      ← append_update_castAdd, ← append_update_castAdd, hzero, smul_zero, add_zero]
    congr 2
    exact update_eq_self_iff.2 (update_of_ne hne.symm z v).symm

/-- **The contraction at a quotient of scales**: with `a` a scale, `b` its quotient and `z` the
direction of `b`, it is `a⁻¹` times an expression smooth at `a = 0`. -/
theorem apply_append_quotient_scale (Θ : V [⋀^Fin (q + N)]→L[ℝ] ℝ) (v : Fin q → V)
    (f : Fin N → V) (k : Fin N) (e z : V) (s : Fin q → ℝ) {a b : ℝ} (ha : a ≠ 0) :
    Θ (Fin.append (fun i => v i + (s i / a) • z) (update f k (e - (b / a) • z))) =
      a⁻¹ * (Θ (Fin.append v (update f k (a • e - b • z))) +
        Θ (Fin.append (fun i => v i + s i • z) (update f k e)) -
          Θ (Fin.append v (update f k e))) := by
  classical
  have hu : e - (b / a) • z = a⁻¹ • (a • e - b • z) := by
    rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul, div_eq_inv_mul]
  have hk : ∀ (w : Fin q → V) (c : ℝ) (x : V), Θ (Fin.append w (update f k (c • x))) =
      c * Θ (Fin.append w (update f k x)) := fun w c x => by
    rw [append_update_natAdd, Θ.map_update_smul, ← append_update_natAdd, smul_eq_mul]
  have hz : ∀ i, Θ (Fin.append (update v i z) (update f k (a • e - b • z))) =
      a * Θ (Fin.append (update v i z) (update f k e)) := fun i => by
    have hsub : Θ (Fin.append (update v i z) (update f k (a • e + (-b) • z))) =
        a * Θ (Fin.append (update v i z) (update f k e)) +
          -b * Θ (Fin.append (update v i z) (update f k z)) := by
      rw [append_update_natAdd, Θ.map_update_add, ← append_update_natAdd, ← append_update_natAdd,
        hk, hk]
    have h0 : Θ (Fin.append (update v i z) (update f k z)) = 0 :=
      Θ.map_eq_zero_of_eq _ (i := Fin.castAdd N i) (j := Fin.natAdd q k) (by simp)
        (by simp [Fin.ext_iff]; omega)
    rw [h0, mul_zero, add_zero] at hsub
    rwa [sub_eq_add_neg, ← neg_smul]
  rw [hu, hk, apply_append_add_smul, apply_append_add_smul Θ v (update f k e) z s]
  simp only [hz]
  rw [add_sub_assoc, add_sub_cancel_left]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, div_mul_cancel₀ _ ha]

end Algebra

variable {P : Type} [DecidableEq P] [Fintype P] {wall : Finset P} {n q : ℕ}

/-- Velocities with those of the points on the hyperplane projected to it. -/
def wallTangent (wall : Finset P) (n : ℕ) :
    (P → EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] (P → EuclideanSpace ℝ (Fin (n + 1))) :=
  ContinuousLinearMap.pi fun i =>
    if i ∈ wall then (hyperplaneProjection n).comp (ContinuousLinearMap.proj i)
    else ContinuousLinearMap.proj i

/-- The new point and the old ones, linearly. -/
def insertPointCLM (P : Type) [Fintype P] (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) × (P → EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ]
      (Option P → EuclideanSpace ℝ (Fin (n + 1))) :=
  ContinuousLinearMap.pi fun o => o.elim (ContinuousLinearMap.fst ℝ _ _)
    fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)

omit [DecidableEq P] in
@[simp] theorem insertPointCLM_apply (u : EuclideanSpace ℝ (Fin (n + 1)))
    (X : P → EuclideanSpace ℝ (Fin (n + 1))) :
    insertPointCLM P n (u, X) = insertPoint u X := by
  funext o
  cases o <;> rfl

/-- The frame of the parameters of the new point. -/
def parameterFrame (P : Type) [Fintype P] (n : ℕ) (l : Fin (n + 1)) :
    TreeCoords P n × EuclideanSpace ℝ (Fin (n + 1)) :=
  (0, EuclideanSpace.single l 1)

namespace ModelTree

variable (𝒯 : ModelTree P wall)
  {ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
  {Ω : (Option P → EuclideanSpace ℝ (Fin (n + 1))) →
    (Option P → EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin (q + (n + 1))]→L[ℝ] ℝ}

/-- The integrand over the new point in the coordinates of a tree. -/
def pulledIntegrand (ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (Ω : (Option P → EuclideanSpace ℝ (Fin (n + 1))) →
      (Option P → EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin (q + (n + 1))]→L[ℝ] ℝ)
    (c : TreeCoords P n) (u : EuclideanSpace ℝ (Fin (n + 1))) :
    TreeCoords P n [⋀^Fin q]→L[ℝ] ℝ :=
  (fibreIntegrand ρ Ω (𝒯.position c) u).compContinuousLinearMap (fderiv ℝ 𝒯.position c)

/-- **The change of parameters**: the Jacobian times the integrand is the pull-back to the new
tree contracted with the frame of the parameters. -/
theorem det_smul_pulledIntegrand {wall' : Finset (Option P)} (𝒯' : ModelTree (Option P) wall')
    {Φ : TreeCoords P n × EuclideanSpace ℝ (Fin (n + 1)) → TreeCoords (Option P) n}
    {u : TreeCoords P n × EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {z : TreeCoords P n × EuclideanSpace ℝ (Fin (n + 1))} (hΦ : DifferentiableAt ℝ Φ z)
    (hu : DifferentiableAt ℝ u z)
    (h : ∀ᶠ z' in 𝓝 z, 𝒯'.position (Φ z') = insertPoint (u z') (𝒯.position z'.1)) :
    ((fderiv ℝ u z).comp (ContinuousLinearMap.inr ℝ (TreeCoords P n) _)).det •
        𝒯.pulledIntegrand ρ Ω z.1 (u z) =
      ρ (u z) • (frameContraction (parameterFrame P n)
        ((𝒯'.pullbackForm Ω (Φ z)).compContinuousLinearMap
          (fderiv ℝ Φ z))).compContinuousLinearMap
            (ContinuousLinearMap.inl ℝ (TreeCoords P n) _) := by
  have hpos : Differentiable ℝ (𝒯.position (n := n)) :=
    (contDiff_pi.2 𝒯.contDiff_position).differentiable (by simp)
  have hpos' : Differentiable ℝ (𝒯'.position (n := n)) :=
    (contDiff_pi.2 𝒯'.contDiff_position).differentiable (by simp)
  have hpt : 𝒯'.position (Φ z) = insertPoint (u z) (𝒯.position z.1) := h.self_of_nhds
  have hD : (fderiv ℝ 𝒯'.position (Φ z)).comp (fderiv ℝ Φ z) =
      (insertPointCLM P n).comp ((fderiv ℝ u z).prod
        ((fderiv ℝ 𝒯.position z.1).comp (ContinuousLinearMap.fst ℝ _ _))) := by
    rw [← fderiv_comp z (hpos' _) hΦ]
    have h2 : HasFDerivAt (fun z' : TreeCoords P n × EuclideanSpace ℝ (Fin (n + 1)) =>
        insertPointCLM P n (u z', 𝒯.position z'.1))
        ((insertPointCLM P n).comp ((fderiv ℝ u z).prod
          ((fderiv ℝ 𝒯.position z.1).comp (ContinuousLinearMap.fst ℝ _ _)))) z :=
      (insertPointCLM P n).hasFDerivAt.comp z
        (hu.hasFDerivAt.prodMk ((hpos z.1).hasFDerivAt.comp z hasFDerivAt_fst))
    exact (h2.congr_of_eventuallyEq (h.mono fun z' hz' => by
      simpa [Function.comp] using hz')).fderiv
  refine ContinuousAlternatingMap.ext fun v => ?_
  set S : Submodule ℝ (Option P → EuclideanSpace ℝ (Fin (n + 1))) :=
    LinearMap.range ((insertPointCLM P n).comp
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (n + 1))) _)).toLinearMap
  have hS : Module.finrank ℝ S ≤ n + 1 :=
    (LinearMap.finrank_range_le _).trans_eq (finrank_euclideanSpace_fin)
  simp only [pulledIntegrand, fibreIntegrand, pullbackForm,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, _root_.BVBFV.frameContraction_apply,
    smul_eq_mul, ContinuousAlternatingMap.smul_apply]
  rw [← mul_assoc, mul_comm _ (ρ (u z)), mul_assoc, hpt]
  congr 1
  set DX : TreeCoords P n × EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] _ :=
    (fderiv ℝ 𝒯'.position (Φ z)).comp (fderiv ℝ Φ z)
  have harg : (fderiv ℝ 𝒯'.position (Φ z)) ∘ (fderiv ℝ Φ z) ∘
      Fin.append (ContinuousLinearMap.inl ℝ (TreeCoords P n) _ ∘ v) (parameterFrame P n) =
      Fin.append (fun i => DX (v i, 0)) fun l => DX (0, EuclideanSpace.single l 1) := by
    funext a
    refine Fin.addCases (fun i => ?_) (fun l => ?_) a <;> simp [DX, parameterFrame]
  rw [harg, apply_append_congr _ S hS (f := fun l => DX (0, EuclideanSpace.single l 1))
    (fun l => ?_) (v := fun i => DX (v i, 0))
    (v' := oldPointsInclusion P n ∘ (fderiv ℝ 𝒯.position z.1) ∘ v) fun i => ?_]
  · have hframe : (fun l => DX (0, EuclideanSpace.single l 1)) =
        ((insertPointCLM P n).comp (ContinuousLinearMap.inl ℝ _ _)).toLinearMap ∘
          ((fderiv ℝ u z).comp (ContinuousLinearMap.inr ℝ (TreeCoords P n) _)).toLinearMap ∘
            (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis := by
      funext l
      simp [DX, hD]
    have hnew : ((insertPointCLM P n).comp (ContinuousLinearMap.inl ℝ _ _)).toLinearMap ∘
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis = newPointFrame P n := by
      funext l o
      cases o <;> simp [newPointFrame, insertPoint]
    rw [hframe, apply_append_eq_det_mul, hnew]
  · refine ⟨fderiv ℝ u z (0, EuclideanSpace.single l 1), ?_⟩
    simp [DX, hD]
  · refine ⟨fderiv ℝ u z (v i, 0), funext fun o => ?_⟩
    cases o <;> simp [DX, hD, oldPointsInclusion, insertPoint]

end ModelTree

end QuantisationTheory.BVBFV

end
