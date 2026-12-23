/-
Cycles with dual cocycles in the complement of a slice disc, from a solution off the disc.
-/
import Canon.Lemmas.TopologicalTheories.CG.PieceP.DiscComplement
import Canon.Lemmas.MixedLemmas.HalfSolvable.SolutionPart

/-!
# Cycles of a solution in the complement of a slice disc

Let `Q` be a compact connected 4-manifold without first homology with a slice disc `D`, and let a
solution of positive level lie in it off the disc, openly on its interior and bijectively on second
homology, as in `FarTopology.CG.exists_sliceFilling`.  Then on every infinite cyclic covering of the
interior of `Q` without `D` given by a map to the circle there are cycles with dual cocycles as in
`MixedLemmas.HalfSolvable.IsCoverLagrangian`.

## Main results

* `FarTopology.CG.exists_isCoverLagrangian_discComplement`
-/

open CategoryTheory AlgebraicTopology Set Function TopManifold MixedLemmas.HalfSolvable
open SingularHomology (integralH1)
open Topology (IsOpenEmbedding)

noncomputable section

namespace FarTopology.CG

attribute [local instance] LineCover.addAction

/-- **Cycles in the complement of a slice disc**, with dual cocycles, from a solution off the
disc. -/
theorem exists_isCoverLagrangian_discComplement {Q M W : Type} [TopologicalSpace Q] [CompactSpace Q]
    [TopologicalSpace M] [ConnectedSpace M] [TopologicalSpace W] {D K : Set Q}
    (hQ : IsTopologicalManifold 4 Q) (hD : IsSliceDisc D K) (h1 : Subsingleton (integralH1 Q))
    {m : ℕ} (hm : 0 < m) {i : C(M, W)} (hsol : IsSolution m i) (e : integralH1 M ≃+ ℤ) (ι : C(W, Q))
    (hι : IsOpenEmbedding fun x : ↥(boundary 4 W)ᶜ => ι x) (hdisj : Disjoint (range ι) D)
    (hH : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ι)))
    {O : singularChain ↥(boundary 4 Q ∪ D)ᶜ 4 → ↥(boundary 4 Q ∪ D)ᶜ → Prop}
    (hO : IsOrientation O) (f : C(↥(boundary 4 Q ∪ D)ᶜ, Circle)) :
    ∃ (k : ℕ) (α : Fin k → singularCochain (LineCover f) ℚ 2)
      (l : Fin k → singularChain (LineCover f) 2),
      IsCoverLagrangian (LineCover.isAddQuotientCoveringMap f) O univ α l := by
  revert O f
  rw [union_comm]
  intro O hO f
  have := hQ.t2Space
  obtain ⟨-, j, hj, -, d, g, hg, hd⟩ :=
    exists_discComplement_generators hQ hD h1 hsol ι hι hdisj hH
  refine exists_isCoverLagrangian_of_isSolution hm hsol e hj hO ?_ f
  let a := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).mapIso
    (ULift.moduleEquiv.toModuleIso : ModuleCat.of ℤ (ULift.{0} ℤ) ≅ ModuleCat.of ℤ ℤ)).app
      (TopCat.of ↥(D ∪ boundary 4 Q)ᶜ)).toLinearEquiv
  have h2 : Surjective (Fintype.linearCombination ℤ g) := fun x => by
    obtain ⟨c, rfl⟩ := hg x
    exact ⟨c, (Fintype.linearCombination_apply ..).trans
      (Finset.sum_congr rfl fun i _ => int_smul_eq_zsmul _ _ _)⟩
  refine a.rank_eq.trans_le ((LinearMap.rank_le_of_surjective _ h2).trans ?_)
  have := hsol.isH1Bordism.1.2.1
  have := finite_homology hsol.isH1Bordism.1.1 2
  rw [rank_fun', Fintype.card_fin, ← Module.finrank_eq_rank]
  exact Nat.cast_le.2 hd

end FarTopology.CG
