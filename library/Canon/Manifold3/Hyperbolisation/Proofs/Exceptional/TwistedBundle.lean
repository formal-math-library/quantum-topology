/-
Pieces with a connected boundary of index two are interval bundles.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Exceptional.BoundaryIndex
import Canon.Other.Proofs.Lemmas.Manifold.IntervalBundle.Transport
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ModelTransport
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SideModel
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle

/-!
# Pieces with a boundary group of index two

A toral piece whose boundary is connected with a group of index two at each point is an interval
bundle over a surface.

* `NormalSurfaces.TorusUniqueness.IsToralPiece.isIntervalBundleOverSurface`.

This file contains auxiliary lemmas only.
-/

open Set Function Topology
open scoped unitInterval Manifold ContDiff

namespace NormalSurfaces.TorusUniqueness

variable {X : Type} [TopologicalSpace X]

/-- **A piece with a connected boundary whose group has index two is an interval bundle over a
surface.** -/
theorem IsToralPiece.isIntervalBundleOverSurface (hX : IsToralPiece X)
    (hconn : IsConnected (Canon.manifoldBoundary 3 X))
    (hidx : ∀ a, (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
      C(Canon.manifoldBoundary 3 X, X)) a).range.index = 2) :
    Canon.IsIntervalBundleOverSurface X := by
  have := hX.compactSpace
  have := hX.connectedSpace
  set Bd := Canon.manifoldBoundary 3 X
  let ι : C(Bd, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have : ConnectedSpace Bd := isConnected_iff_connectedSpace.1 hconn
  have hsph : IsEmpty (Bd ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    obtain ⟨x, hx⟩ := hX.boundary_nonempty
    obtain ⟨e⟩ := hX.nonempty_torus x hx
    refine ⟨fun s => Canon.isEmpty_sphere_homeomorph_torus.false
      (((Homeomorph.setCongr
        (hconn.isPreconnected.connectedComponentIn hx).symm).trans e).symm.trans s)⟩
  obtain ⟨P, _, _, _, _, _, _, o, g, hg, hb, -, -, -, e, he⟩ :=
    hX.isIrreducible.exists_sideModel hX.isOrientableManifold hX.boundary_nonempty
  have : ConnectedSpace {x // 0 ≤ g x} := e.surjective.connectedSpace e.continuous
  let r : Bd ≃ₜ {z // g z = 0} :=
    { toFun := fun q => ⟨(e q).1, (he q).2 q.2⟩
      invFun := fun z => ⟨e.symm ⟨z.1, z.2.ge⟩, (he _).1 (by rw [e.apply_symm_apply]; exact z.2)⟩
      left_inv := fun q => Subtype.ext (e.symm_apply_apply q)
      right_inv := fun z => Subtype.ext
        (congrArg (fun w : {x // 0 ≤ g x} => (w : P)) (e.apply_symm_apply ⟨z.1, z.2.ge⟩))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have : ConnectedSpace {z // g z = 0} := r.surjective.connectedSpace r.continuous
  refine Canon.IsIntervalBundleOverSurface.of_homeomorph e
    (hg.isIntervalBundleOverSurface o hb (fun x hx => ⟨fun s => hsph.false ?_⟩) ?_ fun z => ?_)
  · exact (r.trans (Homeomorph.setCongr ((isConnected_iff_connectedSpace.2
      ‹ConnectedSpace {z // g z = 0}›).isPreconnected.connectedComponentIn hx).symm)).trans s
  · have hbd : Canon.manifoldBoundary 3 {x // 0 ≤ g x} = {x | g x.1 = 0} :=
      Canon.manifoldBoundary_eq_of_homeomorph e he
    have h₁ := hX.isPi1Injective.image e
    rw [Canon.image_manifoldBoundary e] at h₁
    exact hbd ▸ h₁
  · obtain ⟨q, rfl⟩ := r.surjective z
    let E := MulEquiv.ofBijective _
      (Canon.fundamentalGroup_map_bijective_of_homeomorph e (q : X))
    let R := MulEquiv.ofBijective _ (Canon.fundamentalGroup_map_bijective_of_homeomorph r q)
    rw [show (FundamentalGroup.map (Canon.Chartwise.edgeIncl g) (r q)).range =
      (FundamentalGroup.map ι q).range.map E.toMonoidHom from ?_]
    · exact (Subgroup.index_map_equiv _ E).trans (hidx q)
    ext u
    simp only [MonoidHom.mem_range]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨_, ⟨R.symm v, rfl⟩, ?_⟩
      obtain ⟨w, rfl⟩ := R.surjective v
      rw [R.symm_apply_apply]
      induction w using Path.Homotopic.Quotient.ind with | mk l => rfl
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      refine ⟨R w, ?_⟩
      induction w using Path.Homotopic.Quotient.ind with | mk l => rfl

end NormalSurfaces.TorusUniqueness
