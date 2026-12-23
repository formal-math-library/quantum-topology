import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.ClassifiedEnds
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.DirectionComplete

/-!
# Later directions of a classification in the first direction

An `n`-fold Segal space weakly equivalent to a classification in the first direction has the
morphisms of the classified space. So it is complete in a later direction wherever that space is.

See more: Calaque, Scheimbauer, *A note on the (∞,n)-category of cobordisms*, Sections 1.2-1.3.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Canon.MultiSimplicialSpace

variable {m : ℕ} {B W : MultiSimplicialSpace.{u} (m + 1)}
  (hB : IsInjectivelyFibrant B) (hB₀ : IsSegalAlong 0 B) (hW : IsInjectivelyFibrant W)
  [∀ k, SSet.Quasicategory ((directionVertices 0 B).obj k)]
  {θ : classify 0 B ⟶ W} (hθ : IsLevelwiseWeakEquivalence θ)

include hB hW hB₀ hθ in
/-- The spaces of morphisms between images of objects compare with those of the classified space. -/
theorem exists_homComparison (x y : B.Object) :
    ∃ F : Hom x y ⟶ Hom ((classifyObject 0 x).map θ) ((classifyObject 0 y).map θ),
      IsLevelwiseWeakEquivalence F :=
  ⟨homToClassify x y hB ≫ mapHom θ _ _, fun k ↦
    (isLevelwiseWeakEquivalence_homToClassify x y hB hB₀.isSegalSpace_slice k).comp
      (isLevelwiseWeakEquivalence_mapHom hθ (kanComplex_classify hB₀) hW.kanComplex_obj
        (hasFibrantEnds_classify hB₀) (fun l ↦ fibration_source_target hW l.unop) _ _ k)⟩

include hθ in
/-- The images of the classified objects meet every component. -/
theorem exists_π₀_mk_classifyObject_map (z : W.Object) :
    ∃ x ∈ Set.range fun x : B.Object ↦ (classifyObject 0 x).map θ,
      SSet.π₀.mk x = SSet.π₀.mk z := by
  obtain ⟨z₀, hz⟩ := exists_π₀_mk_map hθ z
  obtain ⟨x, rfl⟩ := exists_classifyObject z₀
  exact ⟨_, ⟨x, rfl⟩, hz⟩

omit [∀ k, SSet.Quasicategory ((directionVertices 0 B).obj k)] in
include hB hW hB₀ in
/-- An `n`-fold Segal space weakly equivalent to a classification in the first direction is
complete in a later one, where the indices above it vanish, if the classified space is. -/
theorem isCompleteSegalSpace_direction_of_classify_first (hN : W.IsNFoldSegalSpace)
    {θ : classify 0 B ⟶ W} (hθ : IsLevelwiseWeakEquivalence θ) {j : Fin m}
    (hc : ∀ k : MultiSimplex (m + 1), (∀ l, j.succ < l → k l = ⦋0⦌) →
      (B.direction j.succ k).IsCompleteSegalSpace)
    (k : MultiSimplex (m + 1)) (hk : ∀ l, j.succ < l → k l = ⦋0⦌) :
    (W.direction j.succ k).IsCompleteSegalSpace := by
  have := quasicategory_directionVertices hB₀
  have hj : (0 : Fin (m + 1)) < j.succ := Fin.succ_pos j
  refine isCompleteSegalSpace_direction_of_segal hN.toIsNUpleSegalSpace hW hj.ne' k fun a ha ↦ ?_
  interval_cases a
  · exact isCompleteSegalSpace_direction_of_zero hN hj _ (Function.update_self ..)
  let k' : MultiSimplex m := fun l ↦ k l.succ
  have hk' : ∀ (a : SimplexCategory) (l : Fin (m + 1)), j.succ < l →
      (MultiSimplex.cons m).obj (a, k') l = ⦋0⦌ := fun a l ↦ by
    refine Fin.cases (fun h ↦ absurd h (Fin.not_lt_zero _)) (fun l h ↦ ?_) l
    exact hk _ h
  rw [direction_congr W j.succ (k' := (MultiSimplex.cons m).obj (⦋1⦌, k')) fun l hl ↦ by
    revert hl
    refine Fin.cases (fun _ ↦ Function.update_self ..) (fun l _ ↦ ?_) l
    exact Function.update_of_ne (Fin.succ_ne_zero l) ..]
  refine isCompleteSegalSpace_direction_of_hom (j := j) (k := k') hW
    (isCompleteSegalSpace_direction_of_zero hN hj _ rfl) (hN.isSegal _ _)
    (Set.range fun x : B.Object ↦ (classifyObject 0 x).map θ)
    (exists_π₀_mk_objectPoint
      (isWeakEquivalence_map_toZero hN ((directionFunctor_obj_of_ne hj.ne _).trans rfl))
      (exists_π₀_mk_classifyObject_map hθ)) ?_
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  obtain ⟨F, hF⟩ := exists_homComparison hB hB₀ hW hθ x y
  exact (isCompleteSegalSpace_direction_hom (j := j) (k := k') hB
      (hc _ (hk' _)) (hc _ (hk' _)) x y).of_levelwise
    (isLevelwiseWeakEquivalence_direction hF j _)
    fun _ ↦ (isInjectivelyFibrant_hom _ _ hW).kanComplex_obj _

end Canon.MultiSimplicialSpace
