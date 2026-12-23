import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Containing.BirthBend
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.SplittingNode
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Assembly

/-!
# An edge of splittings as a move and a standard stabilisation

Along an edge of middle surfaces the lower side is moved by a positive homeomorphism onto the next
one, or a standard stabilisation of it is.

## Main results

* `SplittingNode.IsEdge.exists_move`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon

/-- The complement of the closed lower side has the complement of the open one as closure. -/
theorem HeegaardFlow.MiddleSurface.closure_compl_closure_lowSide {M : ClosedOrientedManifold 3}
    {H : HeegaardFlow M} (m : H.MiddleSurface) :
    closure (closure m.lowSide)ᶜ = m.lowSideᶜ := by
  refine Subset.antisymm (closure_minimal (compl_subset_compl.2 subset_closure)
    m.isOpen_lowSide.isClosed_compl) fun x hx => ?_
  rw [m.compl_lowSide] at hx
  rw [m.closure_lowSide.2]
  rcases hx with hx | hx
  · obtain ⟨⟨p, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩ := hx
    have h : Filter.Tendsto (fun s => m.collar (p, s)) (𝓝[>] (0 : ℝ)) (𝓝 (m.collar (p, 0))) :=
      ((m.isLocalDiffeomorph.contMDiff.continuous.comp
        (continuous_const.prodMk continuous_id)).tendsto 0).mono_left nhdsWithin_le_nhds
    exact mem_closure_of_tendsto h (eventually_nhdsWithin_of_forall fun s hs =>
      .inr ⟨(p, s), ⟨mem_univ _, hs⟩, rfl⟩)
  · exact subset_closure hx

/-- Along an edge a positive homeomorphism carries the closed sides, or those of a standard
stabilisation, onto the next ones. -/
theorem SplittingNode.IsEdge.exists_move {M : ClosedOrientedManifold 3}
    [ConnectedSpace M.carrier] {N N' : SplittingNode M} (h : N.IsEdge N') :
    ∃ φ : M.carrier ≃ₜ M.carrier,
      IsTopologicallyOrientationPreserving M.orientation M.orientation φ ∧
        ((N'.genus = N.genus ∧ φ '' closure N.middle.lowSide = closure N'.middle.lowSide ∧
            φ '' N.middle.lowSideᶜ = N'.middle.lowSideᶜ) ∨
          (N'.genus = N.genus + 1 ∧ ∃ U V,
            CassonHeegaard.IsStabilisation (closure N.middle.lowSide) N.middle.lowSideᶜ U V ∧
              φ '' U = closure N'.middle.lowSide ∧ φ '' V = N'.middle.lowSideᶜ)) := by
  have : IsManifold (𝓡 3) 1 M.carrier := IsManifold.of_le (n := ∞) (by simp)
  rcases h with ⟨hg, hm⟩ | ⟨hg, W, hst, hm⟩
  · obtain ⟨f, hf, hfW⟩ := hm.exists_diffeomorph
    refine ⟨f.toHomeomorph,
      isTopologicallyOrientationPreserving_of_mdifferentiable (f.mdifferentiable (by simp)) hf,
      .inl ⟨hg, ?_, ?_⟩⟩
    · rw [f.toHomeomorph.image_closure]
      exact congrArg closure hfW
    · rw [image_compl_eq f.toHomeomorph.bijective]
      exact congrArg compl hfW
  · obtain ⟨f, hf, hfW⟩ := hm.exists_diffeomorph
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hbend⟩ := hst
    obtain ⟨φ, hφ, U, V, hUV, hU, hV⟩ := hbend.exists_isStabilisation M.orientation
      N.middle.closure_compl_closure_lowSide
    refine ⟨φ.trans f.toHomeomorph, (isTopologicallyOrientationPreserving_of_mdifferentiable
      (f.mdifferentiable (by simp)) hf).homeomorph_trans (g := f.toHomeomorph) hφ,
      .inr ⟨hg, U, V, hUV, ?_, ?_⟩⟩
    · rw [show ⇑(φ.trans f.toHomeomorph) = f.toHomeomorph ∘ φ from rfl, image_comp, hU,
        f.toHomeomorph.image_closure]
      exact congrArg closure hfW
    · rw [show ⇑(φ.trans f.toHomeomorph) = f.toHomeomorph ∘ φ from rfl, image_comp, hV,
        f.toHomeomorph.image_closure,
        image_compl_eq f.toHomeomorph.bijective, f.toHomeomorph.image_closure,
        show f.toHomeomorph '' W = N'.middle.lowSide from hfW,
        N'.middle.closure_compl_closure_lowSide]

end Canon
