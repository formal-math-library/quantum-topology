import Canon.Lemmas.InfinityCat.Stable.FullInclusion
import Canon.Lemmas.InfinityCat.UnderObjectsOpposite
import Canon.Lemmas.StratifiedFactorization.RightExtension
import Canon.Lemmas.Topology.Conical.LiftBsc

/-!
# The basics over a singular manifold

The basics form a full subcategory of the singular manifolds, and the basics over `X` are the slice
over `X` restricted to it.

## Main results

* `Topology.isFullInclusion_bscNerveι`: the basics form a full simplicial subset.
* `BManifold.isPullback_ofVertex`: the basics over `X` are the restricted slice.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
  Limits InfinityCat

noncomputable section

namespace Topology

/-- The basics form a full simplicial subset of the singular manifolds. -/
theorem isFullInclusion_bscNerveι : IsFullInclusion bscNerveι where
  mono := by
    have := fun n => (mono_iff_injective (bscNerveι.app n)).2 (bscNerveι_injective n)
    exact NatTrans.mono_of_mono_app _
  exists_lift f hf := by
    refine ⟨liftBsc f fun x => ?_, ?_⟩
    · obtain ⟨s, hs⟩ := hf x
      rw [← hs]
      exact (s.obj ⟨⟨0⟩⟩).2
    · rfl

end Topology

namespace BManifold

open basicsOver

/-- The basics over a singular manifold are its slice restricted to the basics. -/
theorem isPullback_ofVertex (X : snglrNerve _⦋0⦌) :
    IsPullback (altSliceOver.ofCocone (homotopy (SSet.const X : Δ[0] ⟶ snglrNerve))
      (ι₁_homotopy_ofVertex X)) (toBsc _) (altSliceOver.forget (SSet.yonedaEquiv.symm X))
      bscNerveι := by
  let c : ofVertex X ⟶ altSliceOver (SSet.yonedaEquiv.symm X) :=
    altSliceOver.ofCocone (homotopy _) (ι₁_homotopy_ofVertex X)
  have hc : c ▷ Δ[1] ≫ altSliceOver.cocone X = homotopy _ := altSliceOver.ofCocone_cocone _ _
  refine IsPullback.mk' ?_ (fun K f g h h' => ?_) fun K s t h => ?_
  · refine Eq.trans ?_ (ι₀_homotopy _)
    refine Eq.trans ?_ (congrArg (ι₀ ≫ ·) hc)
    rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone]
  · refine hom_ext h' (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    rw [← hc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
    exact congrArg (fun k => k ▷ Δ[1] ≫ altSliceOver.cocone X) h
  · refine ⟨pack _ t (stdSimplex.isTerminalObj₀.from K) (s ▷ Δ[1] ≫ altSliceOver.cocone X)
      (by rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone, h])
      (by rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const, comp_const]),
      altSliceOver.hom_ext_cocone ?_, pack_toBsc _ _ _ _ _⟩
    rw [comp_whiskerRight_assoc, hc, whiskerRight_pack_homotopy]

end BManifold
