import Canon.Other.Proofs.Lemmas.Manifold.InjectiveLocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Sides
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.Orientation

/-!
# The surfaces of two collars of one side

Two collars of one side meet at level zero in the same surface, so their surfaces differ by a
diffeomorphism, preserving orientations when the collars do.

## Main results

* `IsSideCollar.exists_levelDiffeomorph`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X]
  {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]
  {F' : Type} [TopologicalSpace F'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F']
  [IsManifold (𝓡 2) ∞ F']
  {C : F × ℝ → X} {C' : F' × ℝ → X} {U : Set X}

namespace IsSideCollar

omit [IsManifold (𝓡 3) ∞ X] [IsManifold (𝓡 2) ∞ F] [IsManifold (𝓡 2) ∞ F'] in
/-- The second collar read in the first at a point of level zero. -/
private theorem invFun_apply_zero [Nonempty F'] (hC : IsSideCollar C U)
    (hC' : IsSideCollar C' U) (p : F) :
    (invFun C' (C (p, 0))).2 = 0 ∧ C' ((invFun C' (C (p, 0))).1, 0) = C (p, 0) := by
  have hfr : C (p, 0) ∈ C' '' (univ ×ˢ {(0 : ℝ)}) :=
    hC'.frontier_eq ▸ hC.frontier_eq.symm ▸ mem_image_of_mem C ⟨mem_univ p, rfl⟩
  obtain ⟨⟨q, t⟩, ⟨-, rfl : t = 0⟩, hq⟩ := hfr
  rw [← hq, leftInverse_invFun hC'.injective]
  exact ⟨rfl, rfl⟩

omit [IsManifold (𝓡 3) ∞ X] [IsManifold (𝓡 2) ∞ F] [IsManifold (𝓡 2) ∞ F'] in
/-- The second collar read in the first is smooth at level zero. -/
private theorem contMDiff_invFun_zero [Nonempty F'] (hC : IsSideCollar C U)
    (hC' : IsSideCollar C' U) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ fun p => (invFun C' (C (p, 0))).1 := by
  have : Nonempty (F' × ℝ) := inferInstance
  intro p
  have hmem : C (p, 0) ∈ range C' :=
    ⟨_, (invFun_apply_zero hC hC' p).2⟩
  exact contMDiffAt_fst.comp p
    (((hC'.isLocalDiffeomorph.toPartialDiffeomorphOfInjective
      hC'.injective).contMDiffOn_invFun.contMDiffAt
        (hC'.isLocalDiffeomorph.isOpen_range.mem_nhds hmem)).comp p
      (hC.isLocalDiffeomorph.contMDiff.contMDiffAt.comp p
        (contMDiffAt_id.prodMk contMDiffAt_const)))

/-- The diffeomorphism between the surfaces of two collars of one side. -/
theorem exists_levelDiffeomorph [Nonempty F] [Nonempty F'] (hC : IsSideCollar C U)
    (hC' : IsSideCollar C' U) {o : ManifoldOrientation (𝓡 2) F}
    {o' : ManifoldOrientation (𝓡 2) F'} {oX : ManifoldOrientation (𝓡 3) X}
    (ho : IsOrientationPreserving (o.prod ManifoldOrientation.real) oX C)
    (ho' : IsOrientationPreserving (o'.prod ManifoldOrientation.real) oX C') :
    ∃ f : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F', IsOrientationPreserving o o' f ∧
      ∀ p, C' (f p, 0) = C (p, 0) := by
  let f : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F' :=
    { toFun := fun p => (invFun C' (C (p, 0))).1
      invFun := fun q => (invFun C (C' (q, 0))).1
      left_inv := fun p => by
        dsimp only
        rw [(invFun_apply_zero hC hC' p).2, leftInverse_invFun hC.injective]
      right_inv := fun q => by
        dsimp only
        rw [(invFun_apply_zero hC' hC q).2, leftInverse_invFun hC'.injective]
      contMDiff_toFun := contMDiff_invFun_zero hC hC'
      contMDiff_invFun := contMDiff_invFun_zero hC' hC }
  refine ⟨f, fun p => ?_, fun p => (invFun_apply_zero hC hC' p).2⟩
  have : Nonempty (F' × ℝ) := inferInstance
  set Φ := hC'.isLocalDiffeomorph.toPartialDiffeomorphOfInjective hC'.injective
  set G : F × ℝ → F' × ℝ := fun z => invFun C' (C z)
  have hopen := hC'.isLocalDiffeomorph.isOpen_range.mem_nhds
    (show C (p, 0) ∈ range C' from ⟨_, (invFun_apply_zero hC hC' p).2⟩)
  have hG : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ G (p, 0) :=
    (hC.isLocalDiffeomorph (p, 0)).comp _ _
      ⟨Φ.symm, mem_of_mem_nhds hopen, fun _ _ => rfl⟩
  have hev : C' ∘ G =ᶠ[𝓝 (p, 0)] C :=
    (hC.isLocalDiffeomorph.contMDiff.continuous.continuousAt.eventually_mem hopen).mono
      fun z hz => invFun_eq hz
  have hGo : PreservesOrientationAt (o.prod ManifoldOrientation.real)
      (o'.prod ManifoldOrientation.real) G (p, 0) := by
    have : IsManifold ((𝓡 2).prod 𝓘(ℝ)) 1 (F × ℝ) := IsManifold.of_le (n := ∞) (by simp)
    have : IsManifold ((𝓡 2).prod 𝓘(ℝ)) 1 (F' × ℝ) := IsManifold.of_le (n := ∞) (by simp)
    have : IsManifold (𝓡 3) 1 X := IsManifold.of_le (n := ∞) (by simp)
    exact PreservesOrientationAt.of_comp_left (g := C') (ho' _)
      (PreservesOrientationAt.congr (f := C) (ho _) hev)
      (hC'.isLocalDiffeomorph.mdifferentiable (by simp) _) (hG.mdifferentiableAt (by simp))
  refine (preservesOrientationAt_prod_line_iff o' o hG (Eventually.of_forall fun q => ?_) ?_).1 hGo
  · exact Prod.ext rfl (invFun_apply_zero hC hC' q).1
  · have hcont : ContinuousAt (fun t : ℝ => C (p, t)) 0 :=
      (hC.isLocalDiffeomorph.contMDiff.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousAt
    filter_upwards [(hcont.eventually_mem hopen).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht ht0
    by_contra hneg
    obtain ⟨y, hy⟩ := ht
    have e : G (p, t) = y := by
      change invFun C' (C (p, t)) = y
      rw [← hy, leftInverse_invFun hC'.injective]
    rw [e] at hneg
    have := (hC'.mem_iff y.1 y.2).2 (not_le.1 hneg)
    rw [Prod.mk.eta, hy] at this
    exact (hC.mem_iff p t).1 this |>.asymm ht0

end IsSideCollar

end Canon
