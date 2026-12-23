/-
Trivially fibrant simplicial sets in larger universes.
-/
import Canon.Lemmas.SSet.HomSpaceNerve

/-!
# Trivially fibrant simplicial sets in larger universes

## Main results

* `StatementNotions.OpenModuli.trivialFibrations_toUnit_uliftFunctor`
-/

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory

universe u

namespace StatementNotions.OpenModuli

/-- A trivially fibrant simplicial set is trivially fibrant in every larger universe. -/
theorem trivialFibrations_toUnit_uliftFunctor {X : SSet.{0}}
    (h : SSet.trivialFibrations (toUnit X)) :
    SSet.trivialFibrations (toUnit (SSet.uliftFunctor.{u, 0}.obj X)) := by
  rw [SSet.trivialFibrations_toUnit_iff_boundary] at h ⊢
  intro n s
  let t : (∂Δ[n] : SSet.{0}) ⟶ X :=
    { app d := ↾fun x => (s.app d ⟨SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x.1),
        x.2⟩).down
      naturality d d' θ := by
        ext x
        exact congrArg ULift.down (NatTrans.naturality_apply s θ
          ⟨SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x.1), x.2⟩) }
  obtain ⟨f, hf⟩ := h n t
  refine ⟨SSet.yonedaEquiv.symm ⟨SSet.yonedaEquiv f⟩, SSet.hom_ext fun d => ?_⟩
  ext x
  have h1 := congrArg (fun g => g.app d (⟨SSet.stdSimplex.objEquiv.symm
    (SSet.stdSimplex.objEquiv x.1), x.2⟩ : (∂Δ[n] : SSet.{0}).obj d)) hf
  refine ULift.ext _ _ (Eq.trans ?_ h1)
  refine (NatTrans.naturality_apply f (SSet.stdSimplex.objEquiv x.1).op
    (SSet.stdSimplex.objEquiv.symm (𝟙 _))).symm.trans ?_
  exact congrArg (fun θ => f.app d (SSet.stdSimplex.objEquiv.symm θ))
    (Category.comp_id (SSet.stdSimplex.objEquiv x.1))

end StatementNotions.OpenModuli
