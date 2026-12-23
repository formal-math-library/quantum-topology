import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.ClassifiedEnds

/-!
# A pair of vertices of a classification

Along a direction a classification maps by a Kan fibration to the values at two distinct vertices
of the entry of an index in that direction.

## Main results

* `Canon.MultiSimplicialSpace.fibration_classify_pair`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

universe u

namespace Canon.MultiSimplicialSpace

variable {n : ℕ} {i : Fin n} {H : MultiSimplicialSpace.{u} n} {k k₀ : MultiSimplex n}

/-- A classification maps by a Kan fibration to the values at two distinct vertices in its
direction. -/
theorem fibration_classify_pair (hH : IsSegalAlong i H) (hk₀ : k₀ i = ⦋0⦌)
    (q q' : k₀ ⟶ k) (hq : ∀ l, l ≠ i → IsIso (q l)) (hq' : ∀ l, l ≠ i → IsIso (q' l))
    (hne : ∀ v : (⦋0⦌ : SimplexCategory) ⟶ k₀ i, v ≫ q i ≠ v ≫ q' i) :
    Fibration (lift ((classify i H).map q.op) ((classify i H).map q'.op)) := by
  let E := directionVertices i H
  let T := directionObjects i H (op k)
  let T₀ := directionObjects i H (op k₀)
  have := quasicategory_directionVertices hH (op k)
  have := kanComplex_directionObjects hH (op k)
  let v : (⦋0⦌ : SimplexCategory) ⟶ k₀ i := eqToHom hk₀.symm
  let pt₀ : (SSet.stdSimplex.{u}.obj (k₀ i)) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm v
  have hr : ∀ r : k₀ ⟶ k, (∀ l, l ≠ i → IsIso (r l)) →
      IsIso (SSet.restrictMap (E.map r.op) (directionObjects_le_preimage i H r.op)) := fun r hr ↦ by
    let s : k ⟶ k₀ := fun l ↦
      if h : l = i then SimplexCategory.const (k l) ⦋0⦌ 0 ≫ eqToHom (by rw [h, hk₀])
      else @inv _ _ _ _ (r l) (hr l h)
    have : IsIso (E.map r.op) := isIso_directionVertices_map i H r.op hr
    have hinv : inv (E.map r.op) = E.map s.op := by
      refine IsIso.inv_eq_of_inv_hom_id ?_
      rw [← E.map_comp, ← E.map_id, ← op_comp]
      exact directionVertices_map_congr (r ≫ s) (𝟙 k₀) fun l hl ↦ by
        change r l ≫ s l = 𝟙 _
        simp only [s, dif_neg hl]
        exact @IsIso.hom_inv_id _ _ _ _ (r l) (hr l hl)
    refine isIso_restrictMap_of_isIso _ _ ?_
    rw [hinv]
    exact directionObjects_le_preimage i H _
  have hev : IsIso (evalPinned T₀ pt₀) := by
    revert pt₀ v
    generalize hk : k₀ i = a at hk₀
    subst hk₀
    intro v pt₀
    rw [show pt₀ = SSet.stdSimplex.obj₀Equiv.symm 0 from SSet.stdSimplex.objEquiv.injective
      (Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _)]
    exact isIso_evalPinned_point _
  have e : ∀ r : k₀ ⟶ k,
      (classify i H).map r.op ≫ evalPinned T₀ pt₀ =
        evalPinned T (SSet.stdSimplex.objEquiv.symm (v ≫ r i)) ≫
          SSet.restrictMap _ (directionObjects_le_preimage i H r.op) := fun r ↦ by
    have hpt : (SSet.stdSimplex.{u}.map (r i)).app _ pt₀ =
        SSet.stdSimplex.objEquiv.symm (v ≫ r i) :=
      SSet.stdSimplex.objEquiv.injective rfl
    refine (cancel_mono T₀.ι).1 ?_
    rw [← hpt]
    change ((pinnedMaps T _).ι ≫ (ihom _).map (E.map r.op) ≫
      (MonoidalClosed.pre (SSet.stdSimplex.map (r i))).app _) ≫ evalVertex _ _ =
        ((pinnedMaps T _).ι ≫ evalVertex _ _) ≫ E.map r.op
    simp only [Category.assoc, pre_evalVertex, ihom_map_evalVertex]
  let φ := fun r : k₀ ⟶ k ↦
    SSet.restrictMap _ (directionObjects_le_preimage i H r.op) ≫ @inv _ _ _ _ _ hev
  have hφ : IsIso (φ q ⊗ₘ φ q') := by
    have := hr q hq
    have := hr q' hq'
    exact inferInstance
  have key : ∀ r : k₀ ⟶ k, (classify i H).map r.op =
      evalPinned T (SSet.stdSimplex.objEquiv.symm (v ≫ r i)) ≫ φ r := fun r ↦
    ((@IsIso.eq_comp_inv _ _ _ _ _ _ hev _ _).2 (e r)).trans (Category.assoc _ _ _)
  have hp := fibration_evalPinned_pair (T := T) (P := SSet.stdSimplex.{u}.obj (k i))
    (hasEquivalenceHornFillers_directionVertices hH (op k)) (directionObjects_le_core (op k))
    (p := SSet.stdSimplex.objEquiv.symm (v ≫ q i)) (q := SSet.stdSimplex.objEquiv.symm (v ≫ q' i))
    fun h ↦ hne v (SSet.stdSimplex.objEquiv.symm.injective h)
  have el : lift ((classify i H).map q.op) ((classify i H).map q'.op) =
      lift (evalPinned T (SSet.stdSimplex.objEquiv.symm (v ≫ q i)))
        (evalPinned T (SSet.stdSimplex.objEquiv.symm (v ≫ q' i))) ≫ (φ q ⊗ₘ φ q') := by
    rw [CartesianMonoidalCategory.lift_map]
    exact congrArg₂ lift (key q) (key q')
  rw [SSet.modelCategoryQuillen.fibration_iff] at hp ⊢
  rw [el]
  exact (MorphismProperty.cancel_right_of_respectsIso _ _ _).2 hp

end Canon.MultiSimplicialSpace
