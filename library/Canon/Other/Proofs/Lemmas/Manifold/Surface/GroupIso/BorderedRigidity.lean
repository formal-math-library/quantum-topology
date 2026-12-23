import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Polygon
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceMarkings
import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.RimTransfer

/-!
# Bordered surfaces are rigid rel boundary

A correspondence of the boundary path classes of two connected oriented surfaces with boundary,
along a homeomorphism of their boundaries, is induced by a homeomorphism of the surfaces.

## Main results

* `Canon.MarkedSurface.exists_homeomorph_of_boundaryPathIso`
-/

noncomputable section

open Set Topology

namespace Canon.MarkedSurface

variable {P Q : MarkedSurface} {A A' : Type*} [TopologicalSpace A] [TopologicalSpace A']
  {i : C(A, P.carrier)} {i' : C(A', Q.carrier)}

theorem exists_homeomorph_of_boundaryPathIso [ConnectedSpace P.carrier] [ConnectedSpace Q.carrier]
    [Nonempty A] (hi : IsEmbedding i) (hi' : IsEmbedding i') (hr : range i = P.boundary)
    (hr' : range i' = Q.boundary) {b : A ≃ₜ A'} (Θ : BoundaryPathIso i i' (b : C(A, A'))) :
    ∃ (g : P.carrier ≃ₜ Q.carrier) (hg : ∀ x, g (i x) = i' (b x)),
      ∀ x y γ, Θ.toEquiv x y γ = quotientHomeomorphEquiv g (hg x) (hg y) γ := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨α, _, S, Φ, hS, hsep⟩ :=
    P.exists_polygon ⟨i a₀, hr.le ⟨a₀, rfl⟩⟩ (finite_empty (α := P.carrier))
  let f : (S.unshift : PolygonScheme Unit α PUnit.{1}).Realisation ≃ₜ P.carrier := Φ
  let e : α × Bool → P.carrier := fun c => f (S.unshift.sidePt 1 c 0)
  let sel : Set Q.carrier := (i' ∘ b) '' (i ⁻¹' range e)
  have hsel : sel.Finite := ((finite_range e).preimage hi.injective.injOn).image _
  obtain ⟨α', _, T, Ψ, hT, hsep'⟩ := Q.exists_polygon ⟨i' (b a₀), hr'.le ⟨_, rfl⟩⟩ hsel
  refine PolygonScheme.exists_homeomorph_of_polygons hsep hsep' hi hi' f Ψ (fun x => ?_)
    (fun x => ?_) (fun x a c _ _ hc hc' hxa hxc => ?_) Θ
  · rw [hr]
    exact (hS.boundary x).trans (hsep.isFreePoint_iff x)
  · rw [hr']
    exact (hT.boundary x).trans (hsep'.isFreePoint_iff x)
  · refine hT.avoid c 0 (T.unshift.sidePt 1 c 0) ⟨⟨(), hc⟩, (), hc'⟩ (Or.inl rfl)
      ⟨(), (T.word ()).idxOf c, List.getElem?_idxOf hc, rfl⟩ ?_
    exact ⟨x, ⟨a, hxa.symm⟩, hxc⟩

end Canon.MarkedSurface
