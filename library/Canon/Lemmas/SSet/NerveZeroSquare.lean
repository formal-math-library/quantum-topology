import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.AlgebraicTopology.SimplicialSet.UnitSquare
import Canon.Lemmas.SSet.ColimitCoconeNerveCat
import Canon.Lemmas.SSet.NerveZeroVertex

/-!
# Squares of zero objects in a nerve

In the nerve of a category a square whose corners other than the first are zero objects is a
pushout: any family of maps out of its span factors uniquely through a zero object.

## Main definitions and results

* `SSet.spanCylinderToSquare`: the square as a cocone on its span.
* `SSet.isPushoutSquare_nerve_of_isZero`: such squares are pushouts.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits

noncomputable section

namespace SSet

/-- The map of the product of the span shape and the interval to the square: the span goes to
the corners `(0, 0)`, `(1, 0)` and `(0, 1)`, and the apex to `(1, 1)`. -/
def spanCylinderToSquare : (Λ[2, 0] : SSet.{u}) ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] where
  app m := ↾fun x ↦
    (stdSimplex.objEquiv.symm (SimplexCategory.mkHom
      { toFun i := if stdSimplex.asOrderHom x.2 i = 1 ∨ stdSimplex.asOrderHom x.1.1 i = 1
          then 1 else 0
        monotone' i j hij := by
          have h₁ := (stdSimplex.asOrderHom x.1.1).monotone hij
          have h₂ := (stdSimplex.asOrderHom x.2).monotone hij
          dsimp only
          split_ifs with hi hj hj
          · exact le_rfl
          · exfalso
            obtain hi | hi := hi
            · exact hj (Or.inl (le_antisymm (Fin.le_last _) (hi ▸ h₂)))
            · refine x.1.2 (Set.eq_univ_iff_forall.2 fun z ↦ ?_)
              have hj' : stdSimplex.asOrderHom x.1.1 j = 2 :=
                (by decide : ∀ a b : Fin 3, a ≤ b → a = 1 → b ≠ 1 → b = 2) _ _ h₁ hi
                  fun e ↦ hj (Or.inr e)
              fin_cases z
              exacts [Or.inr rfl, Or.inl ⟨i, hi⟩, Or.inl ⟨j, hj'⟩]
          · exact Fin.zero_le _
          · exact le_rfl }),
    stdSimplex.objEquiv.symm (SimplexCategory.mkHom
      { toFun i := if stdSimplex.asOrderHom x.2 i = 1 ∨ stdSimplex.asOrderHom x.1.1 i = 2
          then 1 else 0
        monotone' i j hij := by
          have h₁ := (stdSimplex.asOrderHom x.1.1).monotone hij
          have h₂ := (stdSimplex.asOrderHom x.2).monotone hij
          dsimp only
          split_ifs with hi hj hj
          · exact le_rfl
          · exfalso
            obtain hi | hi := hi
            · exact hj (Or.inl (le_antisymm (Fin.le_last _) (hi ▸ h₂)))
            · exact hj (Or.inr (le_antisymm (Fin.le_last _) (hi ▸ h₁)))
          · exact Fin.zero_le _
          · exact le_rfl }))
  naturality _ _ _ := rfl

/-- The squares of a cocone are those of its cylinder, with the two factors exchanged. -/
theorem coconeSquare_eq_coconeCylinder {K X : SSet.{u}} {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌)
    (e : Δ[1] ⟶ K) : coconeSquare c e = lift (snd _ _ ≫ e) (fst _ _) ≫ coconeCylinder c := by
  have hl : yonedaEquiv.symm (coconeLegs c) = yonedaEquiv.symm c ≫ pullback.fst _ _ :=
    yonedaEquiv.injective (by
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl)
  unfold coconeSquare
  refine ((congrArg (fun t ↦ uncurry (lift e _ ≫ uncurry t)) hl).trans
    (uncurry_natural_left _ _)).trans ?_
  ext k x
  exact congrArg (fun z ↦ (uncurry (uncurry (yonedaEquiv.symm c ≫ pullback.fst _ _))).app k
    (x.1, (e.app k x.2, z))) (stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)

/-- **A square of a nerve whose corners other than the first are zero is a pushout.** -/
theorem isPushoutSquare_nerve_of_isZero {D : Type u} [SmallCategory D]
    (s : Δ[1] ⊗ Δ[1] ⟶ nerve D) (hU : IsZeroVertex (nerve D) (s.app _ (unitSquareVertex 1 0)))
    (hV : IsZeroVertex (nerve D) (s.app _ (unitSquareVertex 0 1)))
    (hY : IsZeroVertex (nerve D) (s.app _ (unitSquareVertex 1 1))) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s) := by
  have h₀ : ι₀ ≫ spanCylinderToSquare ≫ s =
      hornSpan ((unitSquareEdge 0 0 1 0).map s) ((unitSquareEdge 0 0 0 1).map s) := by
    apply horn₂₀.isPushout.hom_ext
    · rw [hornSpan, IsPushout.inl_desc]
      apply yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, yonedaEquiv_comp]
      exact congrArg (s.app _) (Prod.ext (stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl)
        (stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl))
    · rw [hornSpan, IsPushout.inr_desc]
      apply yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, yonedaEquiv_comp]
      exact congrArg (s.app _) (Prod.ext (stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl)
        (stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl))
  have h₁ : ι₁ ≫ spanCylinderToSquare ≫ s = const (s.app _ (unitSquareVertex 1 1)) := by
    rw [← const_comp, ← Category.assoc]
    congr 1
  obtain ⟨c, hc, hca⟩ := exists_coconeCylinder_eq _ _ h₀ h₁
  refine ⟨c, ?_, ?_, ?_, ?_, (isColimitCocone_nerve_iff_infinityCat c).2 ?_⟩
  rotate_right
  · rw [hc, hca]
    obtain ⟨a, α, ha, hα, hcomp⟩ := InfinityCat.exists_legs_of_cocone _ h₀ _ h₁
    rw [ha] at h₁ hY ⊢
    refine (InfinityCat.isColimitCocone_nerve_iff_of_legs _ h₀ h₁ hα).2 fun b β hβ ↦ ?_
    have hz := (isZeroVertex_nerve_iff_isZero a).1 hY
    refine ⟨hz.to_ b, fun k ↦ ?_, fun f _ ↦ hz.eq_of_src _ _⟩
    -- the legs at the two ends of the span start at zero objects, that at its start factors
    have hsrc : ∀ {q : (nerve D) _⦋0⦌}, IsZeroVertex (nerve D) q → IsZero (nerveEquiv q) :=
      fun {q} hq ↦ (isZeroVertex_nerve_iff_isZero _).1
        ((congrArg (IsZeroVertex (nerve D)) (Equiv.symm_apply_apply nerveEquiv q)).mpr hq)
    let v₀ : (Λ[2, 0] : SSet.{u}) _⦋0⦌ := horn₂₀.ι₀₁.app _ (stdSimplex.obj₀Equiv.symm 0)
    let v₁ : (Λ[2, 0] : SSet.{u}) _⦋0⦌ := horn₂₀.ι₀₁.app _ (stdSimplex.obj₀Equiv.symm 1)
    let v₂ : (Λ[2, 0] : SSet.{u}) _⦋0⦌ := horn₂₀.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 1)
    let p := hornSpan ((unitSquareEdge 0 0 1 0).map s) ((unitSquareEdge 0 0 0 1).map s)
    have hp₁ : p.app _ v₁ = s.app _ (unitSquareVertex 1 0) := by
      refine (congrArg (fun φ ↦ φ.app _ v₁) h₀).symm.trans ?_
      exact congrArg (s.app _) (Prod.ext (stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl)
        (stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl))
    have hp₂ : p.app _ v₂ = s.app _ (unitSquareVertex 0 1) := by
      refine (congrArg (fun φ ↦ φ.app _ v₂) h₀).symm.trans ?_
      exact congrArg (s.app _) (Prod.ext (stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl)
        (stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl))
    have hne : ∀ q : (Λ[2, 0] : SSet.{u}) _⦋0⦌, q = v₀ ∨ q = v₁ ∨ q = v₂ := fun q ↦ by
      obtain hq | hq | hq : stdSimplex.asOrderHom q.1 0 = 0 ∨ stdSimplex.asOrderHom q.1 0 = 1 ∨
          stdSimplex.asOrderHom q.1 0 = 2 :=
        (by decide : ∀ r : Fin 3, r = 0 ∨ r = 1 ∨ r = 2) _
      · exact Or.inl (Subtype.ext (stdSimplex.ext _ _ fun i ↦ by fin_cases i; exact hq))
      · exact Or.inr (Or.inl (Subtype.ext (stdSimplex.ext _ _ fun i ↦ by fin_cases i; exact hq)))
      · exact Or.inr (Or.inr (Subtype.ext (stdSimplex.ext _ _ fun i ↦ by fin_cases i; exact hq)))
    have h₁' : α v₁ ≫ hz.to_ b = β v₁ := (hsrc (hp₁.symm ▸ hU)).eq_of_src _ _
    rcases hne k with rfl | rfl | rfl
    · let e : Edge v₀ v₁ := Edge.mk (horn₂₀.ι₀₁.app _ (yonedaEquiv (𝟙 Δ[1])))
        (Subtype.ext (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl))
        (Subtype.ext (stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl))
      rw [← hcomp e, Category.assoc, h₁', hβ e]
    · exact h₁'
    · exact (hsrc (hp₂.symm ▸ hV)).eq_of_src _ _
  all_goals
    rw [coconeSquare_eq_coconeCylinder, hc, squareTriangle, yonedaEquiv_comp]
    first
      | exact congrArg (s.app _) (Prod.ext (stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl)
          (stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl))
      | (refine Eq.trans ?_ (NatTrans.naturality_apply s (SimplexCategory.σ (1 : Fin 2)).op _)
         exact congrArg (s.app _) (Prod.ext (stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl)
          (stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl)))

end SSet
