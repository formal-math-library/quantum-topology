import Canon.Lemmas.StableMappingClass.HomSpaces.Proofs.StageHom
import Canon.Lemmas.StableMappingClass.Trace.Proofs.ConeEdge

/-!
# The vertices under a tower

When the times of a tower diverge and every vertex has a morphism with positive boundary to each
later vertex of the tower, every vertex lifts to the chains that end in the tower.  The empty
manifold at a time is such a vertex.

## Main definitions

* `StableMappingClass.UpperBound.emptyObj`: the empty manifold at a time.

## Main results

* `StableMappingClass.UpperBound.surjective_forget_zero`
* `StableMappingClass.UpperBound.exists_emptyPoint`
-/

open Bundle CategoryTheory Simplicial Opposite HigherBord CobordismProgram
open CobordismProgram.Bisimplicial
open StableMappingClass.TimeBounded StableMappingClass.GroupCompletion StableMappingClass.Trace
open StableMappingClass.PositiveBoundary (IsPositiveBordism Reaches slice)
open StableMappingClass.HomSpaces (pointObj positiveHom stageToHom bijective_stageToHom)

noncomputable section

namespace StableMappingClass.UpperBound

variable {X : Type} (F : Type) (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]

/-- The empty manifold at a time. -/
def emptyObj (d : ℕ) (t : ℝ) : CobObj F E d 0 where
  time _ := t
  isSmooth_time := ⟨fun _ => t, contDiff_const, fun _ => rfl⟩
  cylinder := ∅
  translate_mem _ _ h := h.elim
  isFamily := IsStructuredFamily.empty _

variable {F E} {d : ℕ} {T : Tower (boundedNerve F E d)}
  (hZ : HasExtensions (boundedNerve F E d))

/-- **Every vertex lifts to the chains that end in the tower.** -/
theorem surjective_forget_zero (hT' : IsDiverging T)
    (hE : ∀ (A : CobObj F E d 0) (i : ℕ), A.time (ExtSimplex.vertex 0) <
      (pointObj (T.vertex i)).time (ExtSimplex.vertex 0) →
        ∃ W : Bordism A (pointObj (T.vertex i)), IsPositiveBordism W) :
    Function.Surjective (((T.forget hZ).app (op ⦋0⦌)).app (op ⦋0⦌)) := by
  intro x
  let a : Δ[0] ⟶ (boundedNerve F E d).obj (op ⦋0⦌) := SSet.yonedaEquiv.symm x
  obtain ⟨N, hN⟩ := hT' ((pointObj a).time (ExtSimplex.vertex 0) + 1)
  have h : (pointObj a).time (ExtSimplex.vertex 0) <
      (pointObj (T.vertex N)).time (ExtSimplex.vertex 0) :=
    lt_of_lt_of_le (lt_add_one _) (hN 0 (op ⦋0⦌) (ExtSimplex.vertex 0))
  obtain ⟨W, hW⟩ := hE _ N h
  obtain ⟨W', hW'⟩ := Classifying.exists_bordism_graph_eq
    (HomSpaces.objAt_eq_constObj a (op ⦋0⦌) (point _))
    (HomSpaces.objAt_eq_constObj (T.vertex N) (op ⦋0⦌) (point _)) W
  have hG (s : ExtSimplex 0) : Reaches (slice W'.graph s) Prod.snd
      ((pointObj a).time (ExtSimplex.vertex 0))
      ((pointObj (T.vertex N)).time (ExtSimplex.vertex 0)) := by
    rw [hW', ← Subsingleton.elim s (ExtSimplex.vertex 0)]
    exact hW s
  obtain ⟨z, -⟩ := (bijective_stageToHom hZ a h (op ⦋0⦌)).2 ⟨⟨W'.graph, W', rfl⟩, hG⟩
  refine ⟨(((T.fibreCocone hZ (op ⦋0⦌) a).ι.app N).app (op ⦋0⦌) z).1.1,
    ((((T.fibreCocone hZ (op ⦋0⦌) a).ι.app N).app (op ⦋0⦌) z).2).trans ?_⟩
  refine (congrArg (a.app (op ⦋0⦌))
    (SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _) :
      _ = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))).trans ?_
  exact SSet.yonedaEquiv.apply_symm_apply x

/-- **A point of the chains that end in the tower over the empty manifold.** -/
theorem exists_emptyPoint (t : ℝ)
    (hsurj : Function.Surjective (((T.forget hZ).app (op ⦋0⦌)).app (op ⦋0⦌))) :
    ∃ e : Δ[0] ⟶ (T.total hZ).obj (op ⦋0⦌),
      pointObj (e ≫ (T.forget hZ).app (op ⦋0⦌)) = emptyObj F E d t := by
  let B : BoundedObj F E d 0 := boundedObj (emptyObj F E d t) ⟨|t|, fun _ => le_rfl⟩
  obtain ⟨x, hx⟩ := hsurj (ComposableArrows.mk₀ B :)
  refine ⟨SSet.yonedaEquiv.symm x, ?_⟩
  have h : SSet.yonedaEquiv.symm x ≫ (T.forget hZ).app (op ⦋0⦌) = familyOf B := by
    rw [SSet.yonedaEquiv_symm_comp]
    exact congrArg SSet.yonedaEquiv.symm hx
  rw [h]
  show chainObj ((familyOf B).app (op ⦋0⦌) (point _) : BoundedChain F E d 0 0) 0 = _
  rw [show (point (op ⦋0⦌) : (Δ[0] : SSet.{0}).obj (op ⦋0⦌)) =
    SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) from
      SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)]
  show chainObj (((boundedNerve F E d).obj (op ⦋0⦌)).map (𝟙 ⦋0⦌).op
    (ComposableArrows.mk₀ B :) : BoundedChain F E d 0 0) 0 = _
  refine (congrArg (fun c : BoundedChain F E d 0 0 => chainObj c 0)
    (Functor.map_id_apply ((boundedNerve F E d).obj (op ⦋0⦌)) (op ⦋0⦌)
      (ComposableArrows.mk₀ B :))).trans ?_
  rfl

end StableMappingClass.UpperBound
