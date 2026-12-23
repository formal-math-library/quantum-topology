/-
Positive frames of manifolds with torus ends.
-/
import Canon.Lemmas.InstantonFloer.Closed.Proofs.FrameExists
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Capping
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.OutwardShift

/-!
# Positive frames

A manifold with torus ends is the drilling of a closed one, which has a positive frame by
Stiefel's theorem; the frame pulls back along the inclusion.  In particular every manifold with
torus ends has outward fields.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.exists_positiveFrame`: the frame.
* `SeibergWitten.TorsionSide.TorusManifold.exists_outwardField_le`: the outward fields.
-/

open scoped Manifold ContDiff
open Set Module Manifold

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

/-- **A manifold with torus ends has a positive frame.** -/
theorem exists_positiveFrame (E : TorusManifold) :
    ∃ (e : Fin 3 → (x : E.carrier) → TangentSpace (𝓡 3) x)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ),
      ∀ x, ((he.toBasisAt (mem_univ x)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation = E.orientation.toFun x := by
  obtain ⟨Y, T, ⟨D⟩, hY, -⟩ := E.exists_drilling_closed
  have hYc : CompactSpace Y.carrier := Y.compactSpace_of_numEnds_eq_zero hY
  obtain ⟨⟨e, he, hpos⟩⟩ :=
    InstantonFloer.Closed.nonempty_orientedFrame_of_compactSpace Y.orientation
  have hd : ∀ x, (mfderiv (𝓡 3) (𝓡 3) D.incl x).IsInvertible := fun x =>
    ⟨(D.isLocalDiffeomorph_incl x).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  let e' : Fin 3 → (x : E.carrier) → TangentSpace (𝓡 3) x := fun i =>
    VectorField.mpullback (𝓡 3) (𝓡 3) D.incl (e i)
  have happly : ∀ x i, mfderiv (𝓡 3) (𝓡 3) D.incl x (e' i x) = e i (D.incl x) := fun x i => by
    simp only [e', VectorField.mpullback_apply]
    exact (hd x).self_apply_inverse _
  have he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ := by
    refine ⟨fun {x} _ => ?_, fun {x} _ => ?_, fun i => ?_⟩
    · refine LinearIndependent.of_comp (mfderiv (𝓡 3) (𝓡 3) D.incl x).toLinearMap ?_
      convert he.linearIndependent (mem_univ (D.incl x)) using 1
      exact funext (happly x)
    · rintro v -
      obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1
        (he.generating (mem_univ (D.incl x))
          (Submodule.mem_top (x := mfderiv (𝓡 3) (𝓡 3) D.incl x v)))
      refine Submodule.mem_span_range_iff_exists_fun ℝ |>.2 ⟨c, ?_⟩
      refine (hd x).injective ?_
      rw [map_sum, ← hc]
      simp [map_smul, happly]
    · rw [contMDiffOn_univ]
      exact ContMDiff.mpullback_vectorField (contMDiffOn_univ.1 (he.contMDiffOn i))
        D.isLocalDiffeomorph_incl.contMDiff hd le_rfl
  refine ⟨e', he', fun x => ?_⟩
  obtain ⟨A, hA, hAo⟩ := D.preserves_incl x
  let A₀ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := A
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (he'.toBasisAt (mem_univ x)).reindex (finCongr finrank_euclideanSpace_fin.symm)
  let c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (he.toBasisAt (mem_univ (D.incl x))).reindex (finCongr finrank_euclideanSpace_fin.symm)
  have hbc : (b.map A₀).reindex (finCongr A₀.finrank_eq) = c := by
    refine Basis.eq_of_apply_eq fun i => ?_
    have hb : ∀ j, b j = e' (Fin.cast finrank_euclideanSpace_fin j) x := fun j =>
      (Basis.reindex_apply (he'.toBasisAt (mem_univ x)) _ j).trans
        (IsLocalFrameOn.toBasisAt_coe he' (mem_univ x) _)
    have hc : c i = e (Fin.cast finrank_euclideanSpace_fin i) (D.incl x) :=
      (Basis.reindex_apply (he.toBasisAt (mem_univ (D.incl x))) _ i).trans
        (IsLocalFrameOn.toBasisAt_coe he (mem_univ _) _)
    rw [hc, Basis.reindex_apply, Basis.map_apply, hb]
    exact (hA _).trans (happly x _)
  have key : _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) (finCongr A₀.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) A₀ b.orientation) =
        c.orientation := by
    rw [← Basis.orientation_map, ← Basis.orientation_reindex, hbc]
  refine (_root_.Orientation.map _ A₀).injective ((_root_.Orientation.reindex ℝ
    (EuclideanSpace ℝ (Fin 3)) (finCongr A₀.finrank_eq)).injective (key.trans ?_))
  exact (hpos (D.incl x)).trans hAo.symm

/-- **Every manifold with torus ends has outward fields from any height on.** -/
theorem exists_outwardField_le (E : TorusManifold) (c : ℝ) :
    ∃ Q : E.OutwardField, Q.bound ≤ c := by
  obtain ⟨e, he, -⟩ := E.exists_positiveFrame
  exact exists_outwardField_bound_le he c

end SeibergWitten.TorsionSide.TorusManifold

end
