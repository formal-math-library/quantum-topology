import Canon.Models.NerveFiberLimit

universe u

noncomputable section

namespace NerveFiberLegs

open CategoryTheory Limits Simplicial SSet MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed Opposite SimplicialCategory NervePushout

variable {C : Type u} [SmallCategory C] {x y'' y : C} {f : x ⟶ y} {g : y'' ⟶ y}

/-- `τ₁ : snd ≫ g = h`. -/
def pbτ₁ (s : PullbackCone f g) :
    Edge.CompStruct (edgeOf s.snd) (edgeOf g) (edgeOf (s.π.app WalkingCospan.one)) :=
  Edge.CompStruct.mk (ComposableArrows.mk₂ s.snd g) (nerve.δ₂_mk₂_eq _ _)
    (nerve.δ₀_mk₂_eq _ _)
    ((nerve.δ₁_mk₂_eq _ _).trans (congrArg ComposableArrows.mk₁
      (by rw [PullbackCone.condition_one, s.condition])))

/-- `τ₂ : fst ≫ f = h`. -/
def pbτ₂ (s : PullbackCone f g) :
    Edge.CompStruct (edgeOf s.fst) (edgeOf f) (edgeOf (s.π.app WalkingCospan.one)) :=
  Edge.CompStruct.mk (ComposableArrows.mk₂ s.fst f) (nerve.δ₂_mk₂_eq _ _)
    (nerve.δ₀_mk₂_eq _ _)
    ((nerve.δ₁_mk₂_eq _ _).trans (congrArg ComposableArrows.mk₁
      (PullbackCone.condition_one s).symm))

/-- The legs of `coneVertex s` are `coneLegsVertex s`. -/
theorem coneLegs_coneVertex (s : PullbackCone f g) :
    coneLegs (coneVertex s) = coneLegsVertex s := by
  rw [coneLegs, coneVertex, ← SSet.yonedaEquiv_comp, pullback.lift_fst]
  exact SSet.yonedaEquiv.apply_symm_apply _

/-- The square of `coneVertex s` over an edge of the horn. -/
theorem coneSquare_coneVertex (s : PullbackCone f g) (e : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]) :
    coneSquare (coneVertex s) e =
      (Δ[1] : SSet.{u}) ◁ lift e (stdSimplex.isTerminalObj₀.from _) ≫
        coneLegsMap (coneFunctor s) := by
  unfold coneSquare
  rw [coneLegs_coneVertex]
  show (expSHom Δ[1] (nerve C)).Φ (_ ≫ (expIhom _ _).Φ _) = _
  rw [(expSHom _ _).nat]
  exact congrArg (_ ≫ ·) (expSHom_coneLegs s)

/-- The triangles of the square of `coneVertex s`. -/
theorem squareTriangle_coneVertex (s : PullbackCone f g)
    (e : (Δ[1] : SSet.{u}) ⟶ Λ[2, 2]) (i : Fin 2) :
    squareTriangle (coneSquare (coneVertex s) e) i =
      (coneLegsMap (coneFunctor s)).app _ (SSet.yonedaEquiv (lift
        (SSet.yonedaEquiv.symm (stdSimplex.triangle 0 (1 - i) 1 (Fin.zero_le _) (Fin.le_last _)))
        (SSet.yonedaEquiv.symm (stdSimplex.triangle 0 i 1 (Fin.zero_le _) (Fin.le_last _))) ≫
          (Δ[1] : SSet.{u}) ◁ lift e (stdSimplex.isTerminalObj₀.from _))) := by
  unfold squareTriangle
  rw [coneSquare_coneVertex, ← Category.assoc, SSet.yonedaEquiv_comp]

/-- A simplicial identity on `1`-simplices. -/
theorem δ_σ₀_zero {X : SSet.{u}} (y : X _⦋1⦌) : X.δ 0 (X.σ 0 y) = y :=
  map_map_id _ _ sδσ₀₀ y

/-- A pullback square of `C` is an `SSet.IsPullbackSquare` of `nerve C`. -/
theorem isPullbackSquare_nerve (s : PullbackCone f g) (hs : IsLimit s) :
    IsPullbackSquare (pbτ₁ s) (pbτ₂ s) := by
  refine ⟨coneVertex s, ?_, ?_, ?_, ?_, isLimitCone_coneVertex s hs⟩
  · rw [squareTriangle_coneVertex]
    apply nerve_eq_of_δ
    · rw [δ_app, coneLegsMap_app_one, (pbτ₂ s).d₂]
      exact congrArg ComposableArrows.mk₁ (coneFunctor_leg s _ _)
    · rw [δ_app, coneLegsMap_app_one, (pbτ₂ s).d₀]
      exact congrArg ComposableArrows.mk₁ (coneFunctor_inl s _)
  · rw [squareTriangle_coneVertex]
    apply nerve_eq_of_δ
    · rw [δ_app, coneLegsMap_app_one, sδσ₂₀']
      refine (congrArg ComposableArrows.mk₁ (coneFunctor_apex s _ _ _)).trans ?_
      exact ((congrArg _ (edgeOf (s.π.app WalkingCospan.one)).src_eq).trans
        (nerve.σ_zero_nerveEquiv_symm _)).symm
    · rw [δ_app, coneLegsMap_app_one, δ_σ₀_zero]
      exact congrArg ComposableArrows.mk₁ (coneFunctor_leg s _ _)
  · rw [squareTriangle_coneVertex]
    apply nerve_eq_of_δ
    · rw [δ_app, coneLegsMap_app_one, (pbτ₁ s).d₂]
      exact congrArg ComposableArrows.mk₁ (coneFunctor_leg s _ _)
    · rw [δ_app, coneLegsMap_app_one, (pbτ₁ s).d₀]
      exact congrArg ComposableArrows.mk₁ (coneFunctor_inr s _)
  · rw [squareTriangle_coneVertex]
    apply nerve_eq_of_δ
    · rw [δ_app, coneLegsMap_app_one, sδσ₂₀']
      refine (congrArg ComposableArrows.mk₁ (coneFunctor_apex s _ _ _)).trans ?_
      exact ((congrArg _ (edgeOf (s.π.app WalkingCospan.one)).src_eq).trans
        (nerve.σ_zero_nerveEquiv_symm _)).symm
    · rw [δ_app, coneLegsMap_app_one, δ_σ₀_zero]
      exact congrArg ComposableArrows.mk₁ (coneFunctor_leg s _ _)

end NerveFiberLegs
