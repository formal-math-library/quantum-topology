/-
Closed oriented surfaces as bordisms between empty manifolds.
-/
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.SurfaceTypeStep
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Surface.TypeGenus

/-!
# Closed oriented surfaces as bordisms

A closed oriented smooth surface of genus `g`, charted over the plane and in any universe, is
carried by an orientation-preserving diffeomorphism onto the underlying manifold of a connected
two-dimensional bordism of genus `g` from the empty manifold to itself.  This turns statements
about the classes of the bordism category into statements about abstract surfaces.

Three changes are made on the way: the surface is replaced by a copy in `Type` (`Shrink`) with
the charts carried along; the charts over the plane are replaced by charts over the half-plane
(`Manifold.OverHalfSpace`); and the topological genus of `Surface.IsOfType` is compared with the
genus `BordismB.genus` of the bordism, through `BordismB.isTyped`.

## Main results

* `Surface.exists_closedBordism_of_isOfType`: the bordism and the diffeomorphism.
-/

open scoped Manifold ContDiff

noncomputable section

universe u

namespace Surface

/-- A closed oriented surface of genus `g` in `Type`, charted over the plane, is diffeomorphic,
by an orientation-preserving diffeomorphism, to the underlying manifold of a connected bordism
of genus `g` from the empty manifold to itself: the same space charted over the half-plane. -/
theorem exists_closedBordism_of_isOfType_of_type {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (o : Manifold.Orientation (𝓡 2) S) {g : ℕ} (h : IsOfType S g 0 0) :
    ∃ (W : BordismB (BordismB.ClosedOrientedManifold.empty 1)
        (BordismB.ClosedOrientedManifold.empty 1))
      (e : S ≃ₘ^∞⟮𝓡 2, 𝓡∂ 2⟯ W.carrier),
      ConnectedSpace W.carrier ∧ (∀ c, BordismB.genus W c = g) ∧
        o.Preserves W.orientation e := by
  have := h.compactSpace
  have := h.t2Space
  have := h.connectedSpace
  let W : BordismB (BordismB.ClosedOrientedManifold.empty 1)
      (BordismB.ClosedOrientedManifold.empty 1) :=
    BordismB.ofClosed (Manifold.OverHalfSpace 2 S) (Manifold.OverHalfSpace.orientation 2 o)
  have hW : ConnectedSpace W.carrier :=
    inferInstanceAs (ConnectedSpace (Manifold.OverHalfSpace 2 S))
  refine ⟨W, Manifold.OverHalfSpace.diffeomorph 2 S ∞, hW, fun c => ?_, ?_⟩
  · have huniv : (ConnectedComponents.mk ⁻¹' {c} : Set W.carrier) = Set.univ :=
      Set.eq_univ_of_forall fun x => Subsingleton.elim _ _
    have e1 : ↥(ConnectedComponents.mk ⁻¹' {c} : Set W.carrier) ≃ₜ S :=
      (Homeomorph.setCongr huniv).trans ((Homeomorph.Set.univ W.carrier).trans
        (Manifold.OverHalfSpace.diffeomorph 2 S ∞).toHomeomorph.symm)
    exact IsOfType.genus_unique ((BordismB.isTyped W c).of_homeomorph e1) h
  · exact Manifold.ModelChange.preserves_equiv _ _ o

/-- **Closed oriented surfaces are closed bordisms.**  A closed oriented smooth surface of genus
`g`, charted over the plane, is diffeomorphic, by an orientation-preserving diffeomorphism, to
the underlying manifold of a connected two-dimensional bordism of genus `g` from the empty
manifold to itself. -/
theorem exists_closedBordism_of_isOfType {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (o : Manifold.Orientation (𝓡 2) S) {g : ℕ} (h : IsOfType S g 0 0) :
    ∃ (W : BordismB (BordismB.ClosedOrientedManifold.empty 1)
        (BordismB.ClosedOrientedManifold.empty 1))
      (e : S ≃ₘ^∞⟮𝓡 2, 𝓡∂ 2⟯ W.carrier),
      ConnectedSpace W.carrier ∧ (∀ c, BordismB.genus W c = g) ∧
        o.Preserves W.orientation e := by
  obtain ⟨D, P, -, -, -, -, ⟨e⟩⟩ := id h
  have : Small.{0} S := small_of_injective e.injective
  let ψ : Shrink.{0} S ≃ₜ S := (Shrink.homeomorph S).symm
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Shrink.{0} S) := ψ.chartedSpacePullback
  have : IsManifold (𝓡 2) ∞ (Shrink.{0} S) := ψ.isManifold_pullback (𝓡 2) ∞
  let d : Shrink.{0} S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S := ψ.diffeomorphPullback (𝓡 2) ∞
  let o₀ : Manifold.Orientation (𝓡 2) (Shrink.{0} S) :=
    o.comap d (d.contMDiff.of_le (mod_cast le_top))
      fun x => (d.isLocalDiffeomorph x).bijective_mfderiv (by simp)
  have ho₀ : o₀.Preserves o d := Manifold.Orientation.preserves_comap o _ _ _
  obtain ⟨W, e₀, hc, hg, he₀⟩ :=
    exists_closedBordism_of_isOfType_of_type o₀ (h.of_homeomorph ψ.symm)
  exact ⟨W, d.symm.trans e₀, hc, hg, ho₀.diffeomorph_symm.diffeomorph_trans he₀⟩

end Surface
