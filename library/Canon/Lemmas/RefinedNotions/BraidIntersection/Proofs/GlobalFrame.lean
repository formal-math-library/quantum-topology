/-
Smooth frames of closed oriented three-manifolds.
-/
import Canon.Bridge.Proofs.Manifold.Parallelisable
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.Orientation.HomeomorphPullback
import Canon.Lemmas.FurtherProofs.SurgeryFrame.OrientedFrame
import Canon.Lemmas.FurtherProofs.SurgeryFrame.Pushforward
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Frames of closed oriented three-manifolds

A closed oriented three-manifold, connected or not, has a smooth frame of its tangent bundle.

## Main results

* `RefinedNotions.exists_isLocalFrameOn_univ`
-/

open Function Set TopologicalSpace Topology
open scoped ContDiff Manifold

noncomputable section

namespace RefinedNotions

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A component of a closed oriented three-manifold has a coframe. -/
theorem exists_coframe_connectedComponent (o : Manifold.Orientation (𝓡 3) M) (x₀ : M) :
    ∃ A : M → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ x ∈ connectedComponent x₀, Injective (A x)) ∧
      ∀ u : TangentBundle (𝓡 3) M, u.proj ∈ connectedComponent x₀ →
        ContinuousAt (fun u : TangentBundle (𝓡 3) M => A u.proj u.2) u := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  let V : Opens M := ⟨connectedComponent x₀, isOpen_connectedComponent⟩
  have : CompactSpace V := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace V := Subtype.connectedSpace isConnected_connectedComponent
  have hV := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 3) (n := ∞) V
  obtain ⟨n, e, -, he, -⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := V)
  let h : range e ≃ₜ V := he.isEmbedding.toHomeomorph.symm
  obtain ⟨_, _, o', Φ, -, -⟩ := h.exists_orientation_pullback
    (o.comap (I := 𝓡 3) (fun x : V => (x : M)) (hV.contMDiff.of_le (by simp))
      fun x => (hV x).bijective_mfderiv (by simp))
  have : CompactSpace (range e) := h.symm.compactSpace
  have : ConnectedSpace (range e) := h.symm.surjective.connectedSpace h.symm.continuous
  let N : BordismB.ClosedOrientedManifold 3 := { carrier := range e, orientation := o' }
  have : ConnectedSpace N.carrier := ‹ConnectedSpace (range e)›
  obtain ⟨A, hA, hAc⟩ := N.exists_coframe
  let f : N.carrier → M := fun x => (Φ x : M)
  have hf (p : N.carrier) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f p :=
    IsLocalDiffeomorphAt.comp _ _ (Φ.isLocalDiffeomorph p) (hV _)
  have hfi : Injective f := Subtype.val_injective.comp Φ.injective
  obtain ⟨B, hB, hBc⟩ := FurtherProofs.SurgeryFrame.exists_pushforward (I := 𝓡 3) (I' := 𝓡 3)
    (f := f) (O := univ) (B := fun x => LinearMap.toContinuousLinearMap (A x)) (fun p _ => hf p)
    (by simp) isOpen_univ (fun u _ => hAc.continuousAt) fun p _ q _ hpq v w hvw => by
      obtain rfl := hfi hpq
      exact congrArg (A p) (((hf p).bijective_mfderiv (by simp)).1 hvw)
  have hrange {x : M} (hx : x ∈ connectedComponent x₀) : ∃ p, f p = x :=
    ⟨Φ.symm ⟨x, hx⟩, congrArg Subtype.val (Φ.apply_symm_apply _)⟩
  refine ⟨B, fun x hx => ?_, fun u hu => hBc u ?_⟩
  · obtain ⟨p, rfl⟩ := hrange hx
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    obtain ⟨v, rfl⟩ := ((hf p).bijective_mfderiv (by simp)).2 w
    obtain rfl := (hA p).1 (((hB p (mem_univ p) v).symm.trans hw).trans (map_zero (A p)).symm)
    exact map_zero _
  · obtain ⟨p, hp⟩ := hrange hu
    exact ⟨p, mem_univ p, hp⟩

/-- **Frames exist**: a closed oriented three-manifold has a smooth frame. -/
theorem exists_isLocalFrameOn_univ (o : Manifold.Orientation (𝓡 3) M) :
    ∃ e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x,
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  choose A hA hAc using exists_coframe_connectedComponent o
  let r (x : M) : M := Quotient.out (x : ConnectedComponents M)
  have hr (x : M) : connectedComponent (r x) = connectedComponent x :=
    ConnectedComponents.coe_eq_coe.1 (Quotient.out_eq _)
  have hb (x : M) : Bijective (A (r x) x) :=
    have h := hA _ x (hr x ▸ mem_connectedComponent)
    ⟨h, (LinearMap.injective_iff_surjective (f := (A (r x) x).toLinearMap)).1 h⟩
  refine FurtherProofs.SurgeryFrame.exists_isLocalFrameOn (M := M)
    (fun x => (A (r x) x).toLinearMap) hb (continuous_iff_continuousAt.2 fun u => ?_)
  refine (hAc (r u.proj) u (hr u.proj ▸ mem_connectedComponent)).congr ?_
  filter_upwards [(isOpen_connectedComponent.preimage (FiberBundle.continuous_proj
    (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)))).mem_nhds
      (mem_connectedComponent (x := u.proj))] with w hw
  have h : r w.proj = r u.proj :=
    congrArg Quotient.out (ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq hw).symm)
  exact congrArg (fun x => A x w.proj w.2) h.symm

end RefinedNotions
