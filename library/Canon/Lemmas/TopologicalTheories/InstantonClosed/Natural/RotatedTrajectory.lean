/-
Critical points, trajectories and admissibility in a rotated frame.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.RotatedFamily

/-!
# Trajectories in a rotated frame

The rotated components of critical points, trajectories and their linearisations are those of the
rotated space of perturbations, so a perturbation is small, generic or admissible in both frames
together.

## Main results

* `FarTopology.InstantonClosed.IsRotation.mem_criticalSet_rotated_iff`: critical points.
* `FarTopology.InstantonClosed.IsRotation.isFlowLine_rotated_iff`: trajectories.
* `FarTopology.InstantonClosed.IsRotation.isGeneric_rotated`: genericity.
* `FarTopology.InstantonClosed.IsRotation.isAdmissible_rotated`: admissibility.
-/

open scoped Manifold ContDiff Quaternion
open Set MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

section Linear

variable {X : Type*} (T : X → Matrix (Fin 3) (Fin 3) ℝ) (u v : Pair X)

/-- A field of matrices is additive on pairs. -/
theorem turnPair_add : turnPair T (u + v) = turnPair T u + turnPair T v :=
  Prod.ext rfl (matForm_add T u.2 v.2)

/-- A field of matrices respects differences of pairs. -/
theorem turnPair_sub : turnPair T (u - v) = turnPair T u - turnPair T v :=
  Prod.ext rfl (matForm_sub T u.2 v.2)

/-- A field of matrices commutes with multiples of pairs. -/
theorem turnPair_smul (c : ℝ) : turnPair T (c • u) = c • turnPair T u :=
  Prod.ext rfl (matForm_smul T u.2 c)

/-- A field of matrices carries the zero pair to zero. -/
theorem turnPair_zero : turnPair T (0 : Pair X) = 0 :=
  Prod.ext rfl (matForm_zero_right T)

end Linear

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

/-- A smooth pair in another frame is smooth. -/
theorem isSmoothPair_turnPair (e e' : OrientedFrame o) {u : Pair M} (hu : IsSmoothPair u) :
    IsSmoothPair (turnPair (e.transition e') u) :=
  ⟨hu.1, hu.2.1, isConnection_matForm e e' hu.2.2⟩

/-- A smooth path of pairs in another frame is smooth. -/
theorem isSmoothPairPath_turnPair (e e' : OrientedFrame o) {u : PairPath M}
    (hu : IsSmoothPairPath u) : IsSmoothPairPath fun t => turnPair (e.transition e') (u t) :=
  ⟨hu.1, fun a => show ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun p : ℝ × M => ∑ k, e.transition e' p.2 a k • (u p.1).2 k p.2) from
    contMDiff_finsetSum fun k _ =>
      ((contMDiff_transition e e' a k).comp contMDiff_snd).smul (hu.2 k)⟩

/-- A pair rotated and rotated back. -/
theorem IsRotation.turnPair_symm (h : IsRotation e e') (u : Pair M) :
    turnPair (e'.transition e) (turnPair (e.transition e') u) = u :=
  Prod.ext rfl (h.matForm_symm u.2)

/-- A section is a smooth path of pairs. -/
theorem isSmoothPairPath_of_mem_sections {u : PairPath M} (hu : u ∈ sections e) :
    IsSmoothPairPath u :=
  ⟨hu.1, hu.2.1⟩

/-- Exponentially decaying sections in another frame. -/
theorem turnPair_mem_sections [CompactSpace M] (e e' : OrientedFrame o) {u : PairPath M}
    (hu : u ∈ sections e) : (fun t => turnPair (e.transition e') (u t)) ∈ sections e' := by
  refine ⟨hu.1, (isSmoothPairPath_turnPair e e' ⟨hu.1, hu.2.1⟩).2,
    fun t x => ⟨(hu.2.2.1 t x).1, fun a => ?_⟩,
    isExpSmall_turnPair (contMDiff_transition e e') ⟨hu.1, hu.2.1⟩ hu.2.2.2⟩
  simp [turnPair, matForm, Fin.sum_univ_three, (hu.2.2.1 t x).2]

namespace IsRotation

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] (h : IsRotation e e')
  {P : PerturbationFamily e} (π : P.Element)
include h

/-- **The vector field in the rotated frame.** -/
theorem vectorField_rotated {A : Form M} (hA : IsConnection A) :
    vectorField (h.rotatedFamily P) (h.rotatedElement π) (matForm (e.transition e') A) =
      matForm (e.transition e') (vectorField P π A) := by
  rw [vectorField, vectorField, h.starCurvature_matForm hA, h.gradient_rotated π hA, matForm_add]

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- A form is a connection when its rotated components are. -/
theorem isConnection_iff {A : Form M} :
    IsConnection (matForm (e.transition e') A) ↔ IsConnection A :=
  ⟨fun hA => h.matForm_symm A ▸ isConnection_matForm e' e hA, isConnection_matForm e e'⟩

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- Rotation of forms is injective. -/
theorem matForm_injective : Function.Injective (matForm (e.transition e') : Form M → Form M) :=
  Function.LeftInverse.injective h.matForm_symm

/-- **Critical points in the rotated frame.** -/
theorem mem_criticalSet_rotated_iff (A : Form M) :
    matForm (e.transition e') A ∈ criticalSet (h.rotatedFamily P) (h.rotatedElement π) ↔
      A ∈ criticalSet P π := by
  simp only [criticalSet, mem_ofPred_eq, h.isConnection_iff]
  refine and_congr_right fun hA => ?_
  rw [h.vectorField_rotated π hA]
  exact ⟨fun h0 => h.matForm_injective (h0.trans (matForm_zero_right _).symm),
    fun h0 => by rw [h0, matForm_zero_right]⟩

/-- The critical set in the rotated frame. -/
theorem criticalSet_rotated :
    criticalSet (h.rotatedFamily P) (h.rotatedElement π) =
      matForm (e.transition e') '' criticalSet P π := by
  ext B
  refine ⟨fun hB => ⟨matForm (e'.transition e) B, ?_, h.symm.matForm_symm B⟩, ?_⟩
  · rwa [← h.mem_criticalSet_rotated_iff π, h.symm.matForm_symm]
  · rintro ⟨A, hA, rfl⟩
    exact (h.mem_criticalSet_rotated_iff π A).2 hA

/-- **The extended Hessian of the perturbed functional in the rotated frame.** -/
theorem hessian_rotated {A : Form M} (hA : IsConnection A) {u : Pair M} (hu : IsSmoothPair u) :
    hessian (h.rotatedFamily P) (h.rotatedElement π) (matForm (e.transition e') A)
        (turnPair (e.transition e') u) =
      turnPair (e.transition e') (hessian P π A u) := by
  have := P.compactSpace
  simp only [hessian, h.extendedHessian_turnPair fun l => (hu.2.2 l).1, turnPair_add]
  exact congrArg _ (Prod.ext rfl (h.gradientDeriv_rotated π hA hu.2.2))

/-- **Non-degeneracy in the rotated frame.** -/
theorem isNondegenerate_rotated {A : Form M} (hA : IsConnection A)
    (hn : IsNondegenerate P π A) :
    IsNondegenerate (h.rotatedFamily P) (h.rotatedElement π) (matForm (e.transition e') A) := by
  intro u hu hk
  have hv : IsSmoothPair (turnPair (e'.transition e) u) := isSmoothPair_turnPair e' e hu
  have hk' := h.hessian_rotated π hA hv
  rw [h.symm.turnPair_symm, hk] at hk'
  obtain ⟨h1, h2⟩ := hn _ hv ((congrArg (turnPair (e'.transition e)) hk'.symm).trans
    (turnPair_zero _) |> fun q => (h.turnPair_symm _).symm.trans q)
  refine ⟨?_, ?_⟩
  · rw [← h.symm.matForm_symm u.2]
    exact (congrArg (matForm _) h1).trans (matForm_zero_right _)
  · rw [covDeriv_matForm e e']
    exact (congrArg (matForm _) h2).trans (matForm_zero_right _)

/-- The linearised flow operator in the rotated frame. -/
theorem linearizedOperator_rotated {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))
    {u : PairPath M} (hu : IsSmoothPairPath u) (hre : ∀ t, IsSmoothPair (u t)) :
    linearizedOperator (h.rotatedFamily P) (h.rotatedElement π)
        (fun t => matForm (e.transition e') (A t)) (fun t => turnPair (e.transition e') (u t)) =
      fun t => turnPair (e.transition e') (linearizedOperator P π A u t) := by
  funext t
  simp only [linearizedOperator, turnPair_sub, h.hessian_rotated π (hA t) (hre t)]
  exact congrArg (· - _) (congrFun (timeDeriv_iterate_turnPair (e.transition e') hu 1) t)

/-- **Trajectories in the rotated frame.** -/
theorem isFlowLine_rotated {α β : Form M} {A : ℝ → Form M} (hα : IsConnection α)
    (hβ : IsConnection β) (hf : IsFlowLine P π α β A) :
    IsFlowLine (h.rotatedFamily P) (h.rotatedElement π) (matForm (e.transition e') α)
      (matForm (e.transition e') β) fun t => matForm (e.transition e') (A t) := by
  have := P.compactSpace
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  have hsm : ∀ a, IsSmoothFamily fun t => A t a := h2
  refine ⟨fun t => isConnection_matForm e e' (h1 t), fun a => contMDiff_finsetSum fun k _ =>
    ((contMDiff_transition e e' a k).comp contMDiff_snd).smul (h2 k), fun t a x => ?_, ?_, ?_⟩
  · rw [h.vectorField_rotated π (h1 t)]
    show deriv (fun s => ∑ k, e.transition e' x a k • A s k x) t = _
    have hd : ∀ k, DifferentiableAt ℝ (fun s => A s k x) t := fun k =>
      (contDiff_time (hsm k) x).differentiable (by simp) t
    rw [deriv_fun_sum (A := fun k s => e.transition e' x a k • A s k x)
      fun k _ => (hd k).fun_const_smul _]
    exact Finset.sum_congr rfl fun k _ => by rw [deriv_fun_const_smul _ (hd k), h3]
  all_goals
    first
    | have hx := isExpSmall_turnPair (e' := e') (contMDiff_transition e e')
        (isSmoothPairPath_sub h2 hα) h4
      simpa [turnPair, matForm_sub] using hx
    | have hx := isExpSmall_turnPair (e' := e') (contMDiff_transition e e')
        (isSmoothPairPath_sub h2 hβ) h5
      simpa [turnPair, matForm_sub] using hx

/-- Rotating the family back gives the family. -/
theorem gradient_rotated_symm {A : Form M} (hA : IsConnection A) :
    (h.symm.rotatedFamily (h.rotatedFamily P)).gradient
        (h.symm.rotatedElement (h.rotatedElement π)) A = P.gradient π A := by
  conv_lhs => rw [← h.matForm_symm A]
  rw [h.symm.gradient_rotated _ (isConnection_matForm e e' hA), h.gradient_rotated π hA,
    h.matForm_symm]

/-- **Trajectories in the two frames correspond.** -/
theorem isFlowLine_rotated_iff {α β : Form M} {A : ℝ → Form M} (hα : IsConnection α)
    (hβ : IsConnection β) :
    IsFlowLine (h.rotatedFamily P) (h.rotatedElement π) (matForm (e.transition e') α)
        (matForm (e.transition e') β) (fun t => matForm (e.transition e') (A t)) ↔
      IsFlowLine P π α β A := by
  refine ⟨fun hf => ?_, h.isFlowLine_rotated π hα hβ⟩
  have hf' := h.symm.isFlowLine_rotated (h.rotatedElement π) (isConnection_matForm e e' hα)
    (isConnection_matForm e e' hβ) hf
  simp only [h.matForm_symm] at hf'
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf'
  refine ⟨h1, h2, fun t a x => ?_, h4, h5⟩
  rw [h3 t a x, vectorField, h.gradient_rotated_symm π (h1 t)]
  rfl

/-- **Regular trajectories stay regular.** -/
theorem isRegular_rotated {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))
    (hr : IsRegular P π A) :
    IsRegular (h.rotatedFamily P) (h.rotatedElement π)
      fun t => matForm (e.transition e') (A t) := by
  have := P.compactSpace
  intro w hw
  obtain ⟨u, hu, hu'⟩ := hr _ (turnPair_mem_sections e' e hw)
  refine ⟨_, turnPair_mem_sections e e' hu, fun t => ?_⟩
  rw [h.linearizedOperator_rotated π hA ⟨hu.1, hu.2.1⟩ fun t =>
    ⟨contMDiff_slice (F := fun t => (u t).1) hu.1 t, fun x => (hu.2.2.1 t x).1, fun a =>
      ⟨contMDiff_slice (F := fun t => (u t).2 a) (hu.2.1 a) t, fun x => (hu.2.2.1 t x).2 a⟩⟩]
  show matForm _ _ = _
  rw [hu' t]
  exact h.symm.matForm_symm (w t).2

/-- The rotated perturbation keeps the trivial connection the only reducible. -/
theorem hasOnlyTrivialReducible_rotated (ht : HasOnlyTrivialReducible P π) :
    HasOnlyTrivialReducible (h.rotatedFamily P) (h.rotatedElement π) := by
  obtain ⟨h0, hn, hr⟩ := ht
  refine ⟨?_, ?_, fun B hB hi => ?_⟩
  · have := (h.mem_criticalSet_rotated_iff π 0).2 h0
    rwa [matForm_zero_right] at this
  · have := h.isNondegenerate_rotated π h0.1 hn
    rwa [matForm_zero_right] at this
  · rw [h.criticalSet_rotated] at hB
    obtain ⟨A, hA, rfl⟩ := hB
    obtain ⟨g, hg, hgA⟩ := hr A hA (mt (h.isIrreducible_matForm A).2 hi)
    refine ⟨g, hg, ?_⟩
    rw [hgA, ← gaugeTransform_matForm e e', matForm_zero_right]

/-- **Smallness in the rotated frame.** -/
theorem isSmall_rotated (hs : IsSmall P π) :
    IsSmall (h.rotatedFamily P) (h.rotatedElement π) := by
  obtain ⟨r, hr, hball⟩ := hs
  exact ⟨r, hr, fun π' hπ' => h.hasOnlyTrivialReducible_rotated
    (⟨π'.1, π'.2⟩ : P.Element) (hball ⟨π'.1, π'.2⟩ hπ')⟩

/-- **Generic perturbations stay generic in a rotated frame.** -/
theorem isGeneric_rotated (hg : IsGeneric P π) :
    IsGeneric (h.rotatedFamily P) (h.rotatedElement π) := by
  refine ⟨?_, ?_⟩
  · rw [h.criticalSet_rotated]
    rintro _ ⟨A, hA, rfl⟩
    exact h.isNondegenerate_rotated π hA.1 (hg.1 A hA)
  · rw [h.criticalSet_rotated]
    rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ B hB
    have hB' : B = fun t => matForm (e.transition e') (matForm (e'.transition e) (B t)) :=
      funext fun t => (h.symm.matForm_symm (B t)).symm
    rw [hB'] at hB ⊢
    rw [h.isFlowLine_rotated_iff π hα.1 hβ.1] at hB
    exact h.isRegular_rotated π hB.1 (hg.2 α hα β hβ _ hB)

/-- **Admissible perturbations stay admissible in a rotated frame.** -/
theorem isAdmissible_rotated (ha : IsAdmissible P π) :
    IsAdmissible (h.rotatedFamily P) (h.rotatedElement π) :=
  ⟨h.isSmall_rotated π ha.1, h.isGeneric_rotated π ha.2⟩

end IsRotation

end FarTopology.InstantonClosed
