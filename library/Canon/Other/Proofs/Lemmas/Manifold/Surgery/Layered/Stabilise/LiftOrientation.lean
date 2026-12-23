import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.Outside

/-!
# The lift of the outside preserves orientations

Positive collars of the two sides, agreeing at level zero over the outside, orient the bent
surface so that the lift preserves orientations, and then so does every collar of the bent level
which is the product over the outside.

## Main results

* `IsLevelMap.preservesOrientationAt_lift`;
* `IsLevelMap.isOrientationPreserving_collar`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {F' : Type} [TopologicalSpace F']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F'] [IsManifold (𝓡 2) ∞ F'] [Nonempty F']
  {o : ManifoldOrientation (𝓡 2) F} {o' : ManifoldOrientation (𝓡 2) F'}
  {π : EuclideanSpace ℝ (Fin 2) → F} {h : PlaneLine → ℝ} {B : ℝ} {k : F' → F × ℝ}

namespace IsLevelMap

/-- The lift preserves orientations if positive collars of the two sides agree over the
outside. -/
theorem preservesOrientationAt_lift {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    {oX : ManifoldOrientation (𝓡 3) X} {C : F × ℝ → X} {C' : F' × ℝ → X} {U V : Set X}
    {e : PlaneLine → X} (K : IsLevelMap π h B k) (H : IsBentOver C U V π e h B)
    (hC : IsSideCollar C U) (hC' : IsSideCollar C' V)
    (hCo : IsOrientationPreserving (o.prod ManifoldOrientation.real) oX C)
    (hC'o : IsOrientationPreserving (o'.prod ManifoldOrientation.real) oX C')
    (hrel : ∀ p ∈ bentOutside π B, C' (outsideLift k p, 0) = C (p, 0)) {p : F}
    (hp : p ∈ bentOutside π B) : PreservesOrientationAt o o' (outsideLift k) p := by
  set f : F × ℝ → F' × ℝ := invFun C' ∘ C with hf
  have hO : IsOpen (bentOutside π B) :=
    IsLevelMap.isOpen_bentOutside K.isLocalDiffeomorph_plane.contMDiff.continuous B
  have hval : f (p, 0) = (outsideLift k p, 0) := by
    show invFun C' (C (p, 0)) = _
    rw [← hrel p hp, leftInverse_invFun hC'.injective (outsideLift k p, (0 : ℝ))]
  have hev : ∀ᶠ z in 𝓝 (p, (0 : ℝ)), C' (f z) = C z := by
    filter_upwards [hC.isLocalDiffeomorph.contMDiff.continuous.continuousAt.eventually_mem
      (hC'.isLocalDiffeomorph.isOpen_range.mem_nhds ⟨_, hrel p hp⟩)] with z hz
    exact invFun_eq hz
  have hfc : ContinuousAt f (p, 0) :=
    (((hC'.isLocalDiffeomorph.toPartialDiffeomorphOfInjective
      hC'.injective).contMDiffOn_invFun.continuousOn).continuousAt
        (hC'.isLocalDiffeomorph.isOpen_range.mem_nhds ⟨_, hrel p hp⟩)).comp
          hC.isLocalDiffeomorph.contMDiff.continuous.continuousAt
  have hloc : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ f (p, 0) :=
    (hC'.isLocalDiffeomorph (f (p, 0))).of_comp hfc
      ((hC.isLocalDiffeomorph (p, 0)).congr_of_eventuallyEq hev)
  have hpres : PreservesOrientationAt (o.prod ManifoldOrientation.real)
      (o'.prod ManifoldOrientation.real) f (p, 0) :=
    PreservesOrientationAt.of_comp_left (hC'o _)
      ((show PreservesOrientationAt (o.prod ManifoldOrientation.real) oX C (p, 0) from hCo _).congr
        hev)
      (hC'.isLocalDiffeomorph.mdifferentiable (by simp) _) (hloc.mdifferentiableAt (by simp))
  refine (preservesOrientationAt_prod_line_iff o' o (f := f)
    (ι := outsideLift k) hloc ?_ ?_).1 hpres
  · filter_upwards [hO.mem_nhds hp] with p' hp'
    show invFun C' (C (p', 0)) = _
    rw [← hrel p' hp', leftInverse_invFun hC'.injective (outsideLift k p', (0 : ℝ))]
  · have hline : Tendsto (fun t : ℝ => ((p, t) : F × ℝ)) (𝓝[>] 0) (𝓝 (p, 0)) :=
      ((continuous_const.prodMk continuous_id).tendsto' 0 _ rfl).mono_left nhdsWithin_le_nhds
    have hoff : ∀ᶠ z in 𝓝 (p, (0 : ℝ)), (C z ∈ V ↔ C z ∈ U) :=
      (hC.isLocalDiffeomorph.contMDiff.continuous.continuousAt.eventually
        (H.eventually_eqOff (H.ne_of_mem_bentOutside hC hp))).mono fun z hz => hz.2
    filter_upwards [hline.eventually (hev.and hoff), self_mem_nhdsWithin] with t ht ht0
    by_contra! hneg
    have hV : C' (f (p, t)) ∈ V := (hC'.mem_iff (f (p, t)).1 (f (p, t)).2).2 hneg
    rw [ht.1, ht.2] at hV
    exact lt_asymm (show (0 : ℝ) < t from ht0) ((hC.mem_iff p t).1 hV)

variable [ConnectedSpace F']

/-- A collar of the bent level which is the product over the outside preserves orientations, if
the lift does. -/
theorem isOrientationPreserving_collar (K : IsLevelMap π h B k)
    (hι : ∀ p ∈ bentOutside π B, PreservesOrientationAt o o' (outsideLift k) p)
    {J : F' × ℝ → F × ℝ} (hJ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ J)
    (hout : ∀ q, (k q).1 ∈ bentOutside π B → ∀ t, J (q, t) = ((k q).1, t))
    {p : F} (hp : p ∈ bentOutside π B) :
    IsOrientationPreserving (o'.prod ManifoldOrientation.real)
      (o.prod ManifoldOrientation.real) J := by
  set q := outsideLift k p
  have hO : IsOpen (bentOutside π B) :=
    IsLevelMap.isOpen_bentOutside K.isLocalDiffeomorph_plane.contMDiff.continuous B
  have hkq : k q = (p, 0) := K.apply_lift hp
  have hfst : PreservesOrientationAt o' o (fun q => (k q).1) q := by
    refine PreservesOrientationAt.of_comp_right (f := outsideLift k) (x := p) (hι p hp)
      ((preservesOrientationAt_id p).congr ?_)
      ((contMDiff_fst.comp K.contMDiff).mdifferentiableAt (by simp))
      ((K.isLocalDiffeomorphAt_lift hp).mdifferentiableAt (by simp))
    filter_upwards [hO.mem_nhds hp] with p' hp'
    simp [K.apply_lift hp']
  have h0 : PreservesOrientationAt (o'.prod ManifoldOrientation.real)
      (o.prod ManifoldOrientation.real) J (q, 0) := by
    refine (preservesOrientationAt_prod_line_iff o o' (hJ (q, 0)) ?_ ?_).2 hfst
    · filter_upwards [(hO.preimage (continuous_fst.comp K.contMDiff.continuous)).mem_nhds
        (show (k q).1 ∈ bentOutside π B by rw [hkq]; exact hp)] with q' hq'
      exact hout q' hq' 0
    · refine eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => ?_
      rw [hout q (by rw [hkq]; exact hp)]
      exact ht.le
  exact fun z => h0.of_isPreconnected isPreconnected_univ
    (fun y _ => (hJ.contMDiff y).of_le (by simp))
    (fun y _ => bijective_differential (hJ y) (by simp)) (mem_univ (q, (0 : ℝ))) (mem_univ z)

end IsLevelMap

end Canon
