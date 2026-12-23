import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.SurfaceTypes
import Canon.Other.Proofs.Lemmas.Manifold.Surface.ComponentShapes
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SimplyConnectedClassification
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Type

/-!
# Recognition of the disc

A surface with connected boundary has one boundary circle. A surface of type `(0, 1)` is a disc, as
its fundamental group is free on no generators. A disc in a space is the image of a map of the
plane whose rim is the boundary of the disc.

## Main results

* `Canon.IsSurfaceOfType.eq_one_of_isPreconnected`
* `Canon.IsSurfaceOfType.nonempty_homeomorph_disc`
* `Canon.exists_map_of_homeomorph_disc`
-/

noncomputable section

open Set Metric

namespace Canon

/-- A surface whose boundary is connected and not empty has one boundary circle. -/
theorem IsSurfaceOfType.eq_one_of_isPreconnected {S : Type*} [TopologicalSpace S] {g b : ℕ}
    (h : IsSurfaceOfType g b S) (hne : (manifoldBoundary 2 S).Nonempty)
    (hpre : IsPreconnected (manifoldBoundary 2 S)) : b = 1 := by
  obtain ⟨σ⟩ := h.boundaryComponents
  obtain ⟨y, hy⟩ := hne
  have := isPreconnected_iff_preconnectedSpace.1 hpre
  have : Subsingleton (ConnectedComponents (manifoldBoundary 2 S)) := ⟨fun a c => by
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
    exact ConnectedComponents.coe_eq_coe'.2
      ((PreconnectedSpace.connectedComponent_eq_univ q).ge (mem_univ p))⟩
  exact le_antisymm (Fin.subsingleton_iff_le_one.1 σ.symm.subsingleton)
    (Fin.pos (σ (ConnectedComponents.mk ⟨y, hy⟩)))

/-- A surface of type `(0, 1)` is a closed disc. -/
theorem IsSurfaceOfType.nonempty_homeomorph_disc {S : Type} [TopologicalSpace S]
    (h : IsSurfaceOfType 0 1 S) : Nonempty (S ≃ₜ closedBall (0 : ℂ) 1) := by
  have := h.compactSpace
  have := h.connectedSpace
  obtain ⟨x⟩ := h.connectedSpace.toNonempty
  obtain ⟨g, b, hT, -, hfree⟩ := h.orientable.exists_isSurfaceOfType x
  obtain ⟨rfl, rfl⟩ := h.unique hT
  obtain ⟨d⟩ := hfree one_pos
  have : IsEmpty (Fin (2 * 0 + 1 - 1)) := Fin.isEmpty
  exact h.nonempty_homeomorph_closedBall one_pos d.toEquiv.subsingleton

/-- A disc in a space is parametrised by a map of the plane, its boundary by the unit circle. -/
theorem exists_map_of_homeomorph_disc {X : Type} [TopologicalSpace X] {A : Set X}
    (d : A ≃ₜ closedBall (0 : ℂ) 1) :
    ∃ f : ℂ → X, ContinuousOn f (closedBall 0 1) ∧ InjOn f (closedBall 0 1) ∧
      f '' closedBall 0 1 = A ∧ f '' sphere 0 1 = Subtype.val '' manifoldBoundary 2 A := by
  classical
  let f : ℂ → X := fun w =>
    if h : w ∈ closedBall (0 : ℂ) 1 then d.symm ⟨w, h⟩ else d.symm ⟨0, by simp⟩
  have hf : ∀ w (h : w ∈ closedBall (0 : ℂ) 1), f w = d.symm ⟨w, h⟩ := fun w h => dif_pos h
  let L : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun w => by simp
  have hbd : ∀ y : A, y ∈ manifoldBoundary 2 A ↔ ‖((d y : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 :=
    fun y => by
      rw [← (d.trans L).injective.mem_set_image, image_manifoldBoundary,
        mem_manifoldBoundary_closedBall_iff]
      exact Iff.of_eq (congrArg (· = 1)
        (Complex.orthonormalBasisOneI.repr.norm_map ((d y : closedBall (0 : ℂ) 1) : ℂ)))
  refine ⟨f, continuousOn_iff_continuous_domRestrict.2 ?_, fun v hv w hw h => ?_,
    Subset.antisymm ?_ ?_, Subset.antisymm ?_ ?_⟩
  · rw [show (closedBall (0 : ℂ) 1).domRestrict f = fun w => (d.symm w : X) from
      funext fun w => hf w w.2]
    exact continuous_subtype_val.comp d.symm.continuous
  · rw [hf v hv, hf w hw] at h
    exact congrArg Subtype.val (d.symm.injective (Subtype.ext h))
  · rintro _ ⟨w, hw, rfl⟩
    rw [hf w hw]
    exact (d.symm _).2
  · intro y hy
    exact ⟨_, (d ⟨y, hy⟩).2, by rw [hf _ (d ⟨y, hy⟩).2, Subtype.coe_eta, d.symm_apply_apply]⟩
  · rintro _ ⟨w, hw, rfl⟩
    refine ⟨_, (hbd (d.symm ⟨w, sphere_subset_closedBall hw⟩)).2 ?_,
      (hf w (sphere_subset_closedBall hw)).symm⟩
    rw [d.apply_symm_apply]
    exact mem_sphere_zero_iff_norm.1 hw
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, mem_sphere_zero_iff_norm.2 ((hbd y).1 hy),
      by rw [hf _ (d y).2, Subtype.coe_eta, d.symm_apply_apply]⟩

end Canon

end
