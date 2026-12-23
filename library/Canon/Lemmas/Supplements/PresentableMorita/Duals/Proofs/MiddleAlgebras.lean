import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.AlgebraValues
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.CornerAlgebras

/-!
# Bimodules and their middle parts

An algebra `N` of the shape `([1], [k])` has a middle part, an algebra of the shape `[k]`.  This
gives back an algebra with trivial ends, which maps to `N`.

## Main definitions and results

* `Supplements.wideFamily`, `Supplements.endFamily`, `Supplements.baseFamily`: the algebras of
  the shapes `([1], [k])`, `([0], [k])` and `[k]`.
* `Supplements.exists_middle`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat HigherCat.Bridge InfinityCat Checks.MoritaMapping

noncomputable section

namespace Supplements

variable {C D : SSet.{u}} {p : C ⟶ NDelta.{u} 2} {r : D ⟶ NDelta.{u} 1} {t : D ⟶ C}
  (hP : PredStable p (DeltaAlg.IsComposite p)) (hR : PredStable r (DeltaAlg.IsComposite r))

/-- The algebras of the shapes `([1], [k])`. -/
abbrev wideFamily : SimplicialObject SSet.{u} :=
  (lastShape 1).op ⋙ (wideShape 1).op ⋙ restrAlgFunctor hP

/-- The algebras of the shapes `([0], [k])`. -/
abbrev endFamily : SimplicialObject SSet.{u} :=
  (lastShape 1).op ⋙ (pointShape 1).op ⋙ restrAlgFunctor hP

/-- The algebras of the shapes `[k]`. -/
abbrev baseFamily : SimplicialObject SSet.{u} :=
  (lastShape 1).op ⋙ restrAlgFunctor hR

/-- Restriction to an end of the interval. -/
def restrictToEnd (v : Fin 2) : wideFamily hP ⟶ endFamily hP :=
  Functor.whiskerLeft (lastShape 1).op
    (Functor.whiskerRight (NatTrans.op (endShape 1 v)) (restrAlgFunctor hP))

/-- Restriction along the collapse of the interval. -/
def ofEnd : endFamily hP ⟶ wideFamily hP :=
  Functor.whiskerLeft (lastShape 1).op
    (Functor.whiskerRight (NatTrans.op (collapseShape 1)) (restrAlgFunctor hP))

/-- A map of algebras of the base change is invertible if all its values have invertible images. -/
theorem isInvertibleEdge_of_values (hp : IsCoCartesianFibration p) (hr : IsDeltaMonoidal 1 r)
    (sq : IsPullback t r p (middleBase.{u} 1)) {I : Fin 1 → SimplexCategory}
    (y : (predAlg r (DeltaAlg.IsComposite r) I : SSet.{u}) _⦋1⦌)
    (h : ∀ z, C.IsInvertibleEdge
      (t.app _ ((valueAtObject r (DeltaAlg.IsComposite r) z).app _ y))) :
    IsInvertibleEdge (Edge.mk' y) := by
  refine isInvertibleEdge_of_letters hr _ fun c => ?_
  exact isInvertibleEdge_valueAtObject hp sq (ComparisonTheorems.CompositeAlgebra.corollaVertex c).1 y
    (h _)

/-- The map to an algebra from the one with trivial ends and the same middle part. -/
theorem exists_edge_to_algebra (hp : IsDeltaMonoidal 2 p) (hr : IsDeltaMonoidal 1 r)
    (sq : IsPullback t r p (middleBase.{u} 1)) {W : interval.{u} ⊗ D ⟶ C} (hW : IsPushed p r t W)
    {J : Fin 1 → SimplexCategory}
    {τ : (predAlg r (DeltaAlg.IsComposite r) J : SSet.{u}) ⟶
      (predAlg p (DeltaAlg.IsComposite p) ((wideShape 1).obj J) : SSet.{u})}
    (hτ : intervalPair.{u} J ▷ _ ≫ MonoidalClosed.uncurry (τ ≫ (predAlg p _ _).ι) =
      (α_ _ _ _).hom ≫ interval.{u} ◁ MonoidalClosed.uncurry (predAlg r _ J).ι ≫ W)
    {μ : (predAlg p (DeltaAlg.IsComposite p) ((wideShape 1).obj J) : SSet.{u}) ⟶
      (predAlg r (DeltaAlg.IsComposite r) J : SSet.{u})}
    (hμ : MonoidalClosed.uncurry (μ ≫ (predAlg r _ J).ι) ≫ t =
      middleOver.{u} J ▷ _ ≫ MonoidalClosed.uncurry (predAlg p _ _).ι)
    (N : (predAlg p (DeltaAlg.IsComposite p) ((wideShape 1).obj J) : SSet.{u}) _⦋0⦌) :
    ∃ ψ : (predAlg p (DeltaAlg.IsComposite p) ((wideShape 1).obj J) : SSet.{u}) _⦋1⦌,
      (predAlg p (DeltaAlg.IsComposite p) ((wideShape 1).obj J) : SSet.{u}).δ 1 ψ =
        τ.app _ (μ.app _ N) ∧
      (predAlg p (DeltaAlg.IsComposite p) ((wideShape 1).obj J) : SSet.{u}).δ 0 ψ = N ∧
      IsInvertibleEdge (Edge.mk' (μ.app _ ψ)) := by
  have hL := intervalPair_comp_symm hτ (μ.app _ N)
  obtain ⟨ψ, h₁, h₀, hv⟩ := exists_edge_of_middle hp.isCoCartesianFibration.1
    (τ.app _ (μ.app _ N)) N ((hW.middleOver_comp hL).trans (symm_middle_comp hμ N)) (fun e y => by
      rw [hL]
      refine (congrArg (fun d => IsCoCartesianEdge p (W.app _ (e, d))) ?_).mp
        (hW.coCartesian e (((homVertexEquiv _ D).symm (μ.app _ N).1).app _ y))
      exact (σ_naturality_apply _ 0 y).symm)
  refine ⟨ψ, h₁, h₀, isInvertibleEdge_of_values hp.isCoCartesianFibration hr sq _ fun z => ?_⟩
  have e := ConcreteCategory.congr_hom
    (NatTrans.congr_app (middle_valueAtObject hμ z) (op ⦋1⦌)) ψ
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at e
  rw [e]
  exact hv z

/-- **Bimodules and their middle parts.**  The middle part `M` of algebras of the shapes
`([1], [k])` has a map `T` back, to the algebras with trivial ends. There is a map from `T (M N)` to
`N` that is invertible in the middle. -/
theorem exists_middle (hp : IsDeltaMonoidal 2 p)
    (hg : ∀ (k : Fin 2) (E : SSet.{u}) (s : E ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k s → HasGoodRelativeTensorProducts s) (hr : IsDeltaMonoidal 1 r)
    (hgr : ∀ (k : Fin 1) (E : SSet.{u}) (s : E ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal r k s → HasGoodRelativeTensorProducts s)
    (sq : IsPullback t r p (middleBase.{u} 1)) :
    ∃ (M : wideFamily hP ⟶ baseFamily hR) (T : baseFamily hR ⟶ wideFamily hP),
      (∀ (k : SimplexCategoryᵒᵖ) (z : (NDelta.over.{u} ((lastShape 1).obj k.unop)) _⦋0⦌),
        M.app k ≫ valueAtObject r (DeltaAlg.IsComposite r) z ≫ t =
          valueAtObject p (DeltaAlg.IsComposite p) ((middleOver.{u} _).app _ z)) ∧
      (∀ (k : SimplexCategory) (x : (predAlg p (DeltaAlg.IsComposite p)
          ((wideShape 1).obj ((lastShape 1).obj k)) : SSet.{u}) _⦋0⦌)
        (y : (predAlg r (DeltaAlg.IsComposite r) ((lastShape 1).obj k) : SSet.{u}) _⦋0⦌),
          y = (M.app (op k)).app _ x → (homVertexEquiv _ D).symm y.1 ≫ t =
            middleOver.{u} _ ≫ (homVertexEquiv _ C).symm x.1) ∧
      (∀ (v : Fin 2) (k : SimplexCategoryᵒᵖ) (x : ((baseFamily hR).obj k) _⦋0⦌),
        IsStronglyInitial (((restrictToEnd hP v).app k).app _ ((T.app k).app _ x))) ∧
      ∀ (k : SimplexCategoryᵒᵖ) (N : ((wideFamily hP).obj k) _⦋0⦌),
        ∃ ψ : ((wideFamily hP).obj k) _⦋1⦌,
          ((wideFamily hP).obj k).δ 1 ψ = (T.app k).app _ ((M.app k).app _ N) ∧
          ((wideFamily hP).obj k).δ 0 ψ = N ∧
          IsInvertibleEdge (Edge.mk' ((M.app k).app _ ψ)) := by
  have ht : t ≫ p = r ≫ middleBase.{u} 1 := sq.w
  obtain ⟨W, hW⟩ := exists_isPushed hp.isCoCartesianFibration ht
  obtain ⟨μ, hμ⟩ := exists_middleMap hr hgr sq hP hR
  obtain ⟨τ, hτ, hτn⟩ := hW.exists_map hp hg hr hgr sq hP hR
  let M : wideFamily hP ⟶ baseFamily hR := Functor.whiskerLeft (lastShape 1).op μ
  let T : baseFamily hR ⟶ wideFamily hP :=
    { app := fun k => τ ((lastShape 1).obj k.unop)
      naturality := fun _ _ f => hτn ((lastShape 1).map f.unop) }
  have hM (J : Fin 1 → SimplexCategory) (z : (NDelta.over.{u} J) _⦋0⦌) := middle_valueAtObject
    (q := p) (s := r) (P := DeltaAlg.IsComposite p) (Q := DeltaAlg.IsComposite r) (hμ (op J)) z
  refine ⟨M, T, fun k z => hM _ z, fun k x y hy => ?_, fun v k x => ?_, fun k N => ?_⟩
  · subst hy
    exact symm_middle_comp (hμ (op ((lastShape 1).obj k))) x
  · exact hW.isStronglyInitial_end hp (intervalPair_comp_symm (hτ _) x) (symm_comp _) v
      (symm_restrAlg hP ((endShape 1 v).app ((lastShape 1).obj k.unop)) _)
  · exact exists_edge_to_algebra hp hr sq hW (hτ ((lastShape 1).obj k.unop))
      (hμ (op ((lastShape 1).obj k.unop))) N

end Supplements

end
