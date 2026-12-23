/-
Reduced skein algebras of compact surfaces from small connected models.
-/
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Skein.MarkedClosedComponent
import Canon.Lemmas.Skein.MarkedComponents

/-!
# From small connected models to compact marked surfaces

A compact surface is diffeomorphic to a surface in the smallest universe, and is made of finitely
many components.  Hence the reduced skein algebra of a compact marked surface is an Ore factor
when those of small compact connected marked surfaces with boundary are.

## Main statements

* `Skein.ReducedSkeinAlgebra.isOreFactor_of_models`.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace

noncomputable section

universe u

namespace Skein

namespace ReducedSkeinAlgebra

/-- **The reduction to small connected surfaces with boundary.** -/
theorem isOreFactor_of_models {R K : Type u} [CommRing R] [Field K] [IsAlgClosed K] [Algebra R K]
    (A : Rˣ)
    (hmodel : ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) ∞ X]
      (oX : Manifold.Orientation (𝓡∂ 2) X) (BX : Set X), BX.Finite →
      BX ⊆ (𝓡∂ 2).boundary X → ((𝓡∂ 2).boundary X).Nonempty →
      Algebra.IsOreFactor R K (ReducedSkeinAlgebra oX BX R A))
    {F : Type*} [TopologicalSpace F] [T2Space F] [CompactSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    (o : Manifold.Orientation (𝓡∂ 2) F) {B : Set F} (hB : B.Finite)
    (hsub : B ⊆ (𝓡∂ 2).boundary F) :
    Algebra.IsOreFactor R K (ReducedSkeinAlgebra o B R A) := by
  have : LocallyConnectedSpace (EuclideanHalfSpace 2) := by
    have hc : Convex ℝ {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0} :=
      convex_halfSpace_ge (f := fun v : EuclideanSpace ℝ (Fin 2) => v 0)
        ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
    have := hc.locallyPathConnectedSpace
    exact inferInstanceAs (LocallyConnectedSpace {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0})
  have : LocallyConnectedSpace F :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) F
  refine isOreFactor_of_components o B R A fun U hU hUc => ?_
  have : CompactSpace U := isCompact_iff_compactSpace.1 hU.isClosed.isCompact
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1 hUc
  have hfin : (Subtype.val ⁻¹' B : Set U).Finite := hB.preimage Subtype.val_injective.injOn
  have hsubU : (Subtype.val ⁻¹' B : Set U) ⊆ (𝓡∂ 2).boundary U := fun x hx => hsub hx
  rcases ((𝓡∂ 2).boundary U).eq_empty_or_nonempty with hb | hb
  · exact isOreFactor_of_boundary_eq_empty _ hb hsubU A
  -- a copy of the component in the smallest universe
  have : Small.{0} U := Manifold.small_of_compactSpace_chartedSpace (EuclideanHalfSpace 2) U
  let ψ : Shrink.{0} U ≃ₜ U := (Shrink.homeomorph U).symm
  let _ : ChartedSpace (EuclideanHalfSpace 2) (Shrink.{0} U) := ψ.chartedSpacePullback
  have : IsManifold (𝓡∂ 2) ∞ (Shrink.{0} U) := ψ.isManifold_pullback (𝓡∂ 2) ∞
  let d : Shrink.{0} U ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ U := ψ.diffeomorphPullback (𝓡∂ 2) ∞
  have : CompactSpace (Shrink.{0} U) := ψ.symm.compactSpace
  have : T2Space (Shrink.{0} U) := ψ.symm.t2Space
  have : ConnectedSpace (Shrink.{0} U) := ψ.symm.surjective.connectedSpace ψ.symm.continuous
  let o₀ : Manifold.Orientation (𝓡∂ 2) (Shrink.{0} U) :=
    (o.restrictOpens U).comap d (d.contMDiff.of_le (mod_cast le_top))
      fun x => (d.isLocalDiffeomorph x).bijective_mfderiv (by simp)
  have hbd : d ⁻¹' (𝓡∂ 2).boundary U = (𝓡∂ 2).boundary (Shrink.{0} U) :=
    d.isLocalDiffeomorph.preimage_boundary (by simp)
  have hpres : o₀.Preserves (o.restrictOpens U) d := Manifold.Orientation.preserves_comap _ _ _ _
  have h : IsSummand o₀ (o.restrictOpens U) d d.symm :=
    ⟨d.contMDiff, d.symm.contMDiff, d.symm_apply_apply, by
      rw [show range d = univ from
        eq_univ_of_forall fun y => ⟨d.symm y, d.apply_symm_apply y⟩]
      exact isClopen_univ, hpres, fun x hx => hbd.ge hx⟩
  have h' : IsSummand (o.restrictOpens U) o₀ d.symm d :=
    ⟨d.symm.contMDiff, d.contMDiff, d.apply_symm_apply, by
      rw [show range d.symm = univ from
        eq_univ_of_forall fun y => ⟨d y, d.symm_apply_apply y⟩]
      exact isClopen_univ,
      hpres.of_inverse d.apply_symm_apply (d.contMDiff.mdifferentiable (by simp))
        (d.symm.contMDiff.mdifferentiable (by simp)),
      fun x hx => hbd.le (show d (d.symm x) ∈ (𝓡∂ 2).boundary U by rwa [d.apply_symm_apply])⟩
  obtain ⟨e⟩ := nonempty_algEquiv (B := (Subtype.val ⁻¹' B : Set U)) R A h h' rfl
  obtain ⟨x, hx⟩ := hb
  refine (hmodel _ o₀ _ (hfin.preimage d.injective.injOn) ?_
    ⟨d.symm x, h'.boundary x hx⟩).of_algEquiv e
  exact fun y hy => hbd.le (hsubU hy)

end ReducedSkeinAlgebra

end Skein
