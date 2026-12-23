import Canon.Lemmas.StableMappingClass.GroupCompletion.Proofs.Precomposition
import Canon.Lemmas.StableMappingClass.GroupCompletion.Proofs.TowerCriterion
import Canon.Lemmas.StableMappingClass.HomSpaces.SequentialColimit

/-!
# Precomposition on a tower, stage by stage

The fibres of the colimit over a tower are exhausted by those of the stages, and precomposition by
an edge is the colimit of the precompositions on the stages. So if the latter are eventually
isomorphisms in homology, the edge satisfies the hypothesis of group completion.

## Main results

* `StableMappingClass.GroupCompletion.Tower.isExhausting_fibreCocone`
* `StableMappingClass.GroupCompletion.Tower.isHomologyIso_atSource_of_eventually`
-/

universe u

open CategoryTheory Simplicial Opposite Limits
open SSet (baseChange.complex baseChange.map)
open CobordismProgram.Descent CobordismProgram.Bisimplicial StableMappingClass.HomSpaces

noncomputable section

namespace StableMappingClass.GroupCompletion.Tower

variable {Z : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (T : Tower Z) (hZ : HasExtensions Z)

/-- The fibres of the stages exhaust that of the colimit. -/
theorem isExhausting_fibreCocone (n : SimplexCategoryᵒᵖ) {A : SSet.{u}} (a : A ⟶ Z.obj n) :
    IsExhausting (T.fibreCocone hZ n a) := by
  refine ⟨fun l x => T.exists_fibreCocone_eq hZ n a x, fun l i y y' h => ?_⟩
  obtain ⟨r, u, v, huv⟩ := T.exists_fibreSequence_map_eq hZ n a y y' h
  obtain rfl : u = v := Subsingleton.elim _ _
  exact ⟨r, leOfHom u, huv⟩

/-- The maps between stages commute with forgetting the last vertex. -/
theorem sequence_map_stageForget {i j : ℕ} (u : i ⟶ j) :
    (T.sequence hZ).map u ≫ T.stageForget j = T.stageForget i := by
  rw [← T.toTotal_forget hZ j, ← T.toTotal_forget hZ i]
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ T.forget hZ) (colimit.w (T.sequence hZ) u))

/-- Precomposition by an edge, as a map of the sequences of fibres. -/
def precompSequence (f : Δ[0] ⟶ Z.obj (op ⦋1⦌)) :
    T.fibreSequence hZ (op ⦋0⦌) (f ≫ Z.map (SimplexCategory.δ 0).op) ⟶
      T.fibreSequence hZ (op ⦋0⦌) (f ≫ Z.map (SimplexCategory.δ 1).op) where
  app i := precompEdge (T.liftsUniquely_stageForget hZ i) f
  naturality i j u :=
    (precompEdge_map (T.liftsUniquely_stageForget hZ i) (T.liftsUniquely_stageForget hZ j)
      ((T.sequence hZ).map u) (T.sequence_map_stageForget hZ u) f).symm

/-- Precomposition on the stages converges to precomposition on the colimit. -/
theorem fibreCocone_precompEdge (f : Δ[0] ⟶ Z.obj (op ⦋1⦌)) (i : ℕ) :
    (T.fibreCocone hZ (op ⦋0⦌) (f ≫ Z.map (SimplexCategory.δ 0).op)).ι.app i ≫
        precompEdge (T.liftsUniquely_forget hZ) f =
      (T.precompSequence hZ f).app i ≫
        (T.fibreCocone hZ (op ⦋0⦌) (f ≫ Z.map (SimplexCategory.δ 1).op)).ι.app i :=
  (precompEdge_map (T.liftsUniquely_stageForget hZ i) (T.liftsUniquely_forget hZ)
    (T.toTotal hZ i) (T.toTotal_forget hZ i) f).symm

/-- **Edges, stage by stage.** If precomposition by an edge is eventually an isomorphism in
homology on the stages, then the lifts of the edge map to the fibre over its source by an
isomorphism in homology. -/
theorem isHomologyIso_atSource_of_eventually {k : Type u} [CommRing k]
    (f : Δ[0] ⟶ Z.obj (op ⦋1⦌))
    (hsurj : ∀ n i (z : Chains k
        ((T.fibreSequence hZ (op ⦋0⦌) (f ≫ Z.map (SimplexCategory.δ 1).op)).obj i) n),
      IsCycle z → ∃ (j : ℕ) (h : i ≤ j), ∃ w, IsCycle w ∧ ∃ e,
        chainMap ((T.fibreSequence hZ _ _).map (homOfLE h)) n z -
          chainMap ((T.precompSequence hZ f).app j) n w = chainBoundary n e)
    (hinj : ∀ n i (w : Chains k
        ((T.fibreSequence hZ (op ⦋0⦌) (f ≫ Z.map (SimplexCategory.δ 0).op)).obj i) n),
      IsCycle w → ∀ e, chainMap ((T.precompSequence hZ f).app i) n w = chainBoundary n e →
        ∃ (j : ℕ) (h : i ≤ j) (e' : Chains k _ (n + 1)),
          chainMap ((T.fibreSequence hZ _ _).map (homOfLE h)) n w = chainBoundary n e') :
    IsHomologyIso k (atSource (T.forget hZ) f) := by
  have h := isHomologyIso_of_eventually (T.isExhausting_fibreCocone hZ (op ⦋0⦌) _)
    (T.isExhausting_fibreCocone hZ (op ⦋0⦌) _) (T.precompSequence hZ f)
    (precompEdge (T.liftsUniquely_forget hZ) f) (T.fibreCocone_precompEdge hZ f) hsurj hinj
  have e : atTarget (T.forget hZ) f ≫ precompEdge (T.liftsUniquely_forget hZ) f =
      atSource (T.forget hZ) f := by
    ext l y
    exact precompEdge_app (T.liftsUniquely_forget hZ) f y
  exact e ▸ (IsHomologyIso.of_bijective
    ((T.liftsUniquely_forget hZ).bijective_atTarget f)).comp h

end StableMappingClass.GroupCompletion.Tower
