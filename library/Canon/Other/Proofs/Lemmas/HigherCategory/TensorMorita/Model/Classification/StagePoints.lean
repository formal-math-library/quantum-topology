import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.CompleteVertices
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Stage
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.StagesVertices
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalGamma.UnitTranslation

/-!
# Points of the stage of a direction

A point with degenerate vertices goes to its classified vertex, and every vertex of the
classification is of this kind.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

attribute [local instance] Functor.functorCategoryMonoidalClosed

namespace SimplicialSpace

/-- The vertices of a map out of a product with a shape into a power, read as maps out of the
shape, are given by its values. -/
theorem powerVertices_curry_app {P S : SSet.{u}} {R : SimplicialSpace.{u}}
    (F : discreteSpace P ⊗ (Functor.const SimplexCategoryᵒᵖ).obj S ⟶ R) (x : S _⦋0⦌)
    (φ : P ⟶ R.levelVertices)
    (hφ : ∀ p a, φ.app p a = (F.app p).app (op ⦋0⦌) (show P.obj p × S _⦋0⦌ from (a, x))) :
    (powerVertices P R).app (op ⦋0⦌) (((curry F).app (op ⦋0⦌)).app (op ⦋0⦌) x) = ihomVertex φ := by
  let g : (Δ[0] : SSet.{u}) ⟶ levelVertices ((Functor.const SimplexCategoryᵒᵖ).obj S) :=
    SSet.yonedaEquiv.symm x
  have h : g ≫ levelVerticesMap (curry F) ≫ powerVertices P R = curry (fst P Δ[0] ≫ φ) := by
    refine uncurry_injective ?_
    rw [uncurry_curry, uncurry_natural_left, uncurry_natural_left, powerVertices, uncurry_curry]
    refine SSet.hom_ext fun p ↦ ConcreteCategory.hom_ext _ _
      fun z : P.obj p × (Δ[0] : SSet.{u}).obj p ↦ ?_
    refine Eq.trans ?_ (hφ p z.1).symm
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (uncurry_curry F) p)
      (op ⦋0⦌)) (show P.obj p × S _⦋0⦌ from (z.1, x))
  rw [ihomVertex, ← h, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

end SimplicialSpace

namespace MultiSimplicialSpace

open SimplicialSpace

variable {n : ℕ} {i : Fin n} {X : MultiSimplicialSpace.{u} n}

/-- The pinned families of a point with degenerate vertices are its classified vertex. -/
theorem classifyVertex_pinnedSelf {e : classify i X ≅ pinnedPower i X ⋙ verticesFunctor}
    (he : ∀ k, e.inv.app k ≫ (pinnedMaps (directionObjects i X k)
        ((directionShape.{u} i).obj k.unop)).ι =
      levelVerticesMap (pinnedPowerToPower i X k) ≫
        powerVertices _ (((directions i).obj X).obj k))
    (k : (MultiSimplex n)ᵒᵖ) (x : ((pinnedEnds i X).obj k) _⦋0⦌) :
    ((e.inv.app k).app (op ⦋0⦌) ((((pinnedSelf i X).app k).app (op ⦋0⦌)).app (op ⦋0⦌) x)).1 =
      ihomVertex (selfSimplex i (X := X) (k := k.unop) x.1) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (he k) (op ⦋0⦌)) _).trans ?_
  refine (congrArg ((powerVertices _ _).app (op ⦋0⦌)) (ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app (pinnedSelfApp_toPower i X k) (op ⦋0⦌)) (op ⦋0⦌))
      x)).trans ?_
  refine powerVertices_curry_app (selfFamily i X k) x.1 _ fun p a ↦ ?_
  change (X.map ((directionFunctor i k.unop).map (SSet.stdSimplex.objEquiv a)).op).app (op ⦋0⦌)
    ((X.map (GammaSpace.directionSelf i k.unop).op).app (op ⦋0⦌) x.1) = _
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ _) (op ⦋0⦌)) x.1).symm

/-- A point whose simplex is classified has degenerate vertices. -/
theorem mem_pinnedLevel_of_selfSimplex (k : (MultiSimplex n)ᵒᵖ) (x : (X.obj k) _⦋0⦌)
    (z : (pinnedMaps (directionObjects i X k) (SSet.stdSimplex.{u}.obj (k.unop i)) : SSet) _⦋0⦌)
    (hz : z.1 = ihomVertex (selfSimplex i (X := X) (k := k.unop) x)) :
    x ∈ (pinnedLevel i X k).obj (op ⦋0⦌) := by
  refine (mem_pinnedLevel_iff i X x).2 fun v ↦ ?_
  let w : (SSet.stdSimplex.{u}.obj (k.unop i)) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm v
  obtain ⟨y, -, hy⟩ := (mem_pinnedMaps_iff _ _ _).1 z.2 w
  rw [hz] at hy
  have h : (selfSimplex i (X := X) (k := k.unop) x).app (op ⦋0⦌) w =
      (X.map (directionVertex i k.unop v).op).app (op ⦋0⦌) x :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ _) (op ⦋0⦌)) x).symm
  exact ⟨y, hy.trans ((evalVertex_ihomVertex _ w).trans h)⟩

/-- Every component of the stage contains the image of a point with degenerate vertices. -/
theorem surjective_π₀_toStage (hX : IsInjectivelyFibrant X) (hS : IsSegalAlong i X)
    (k : (MultiSimplex n)ᵒᵖ) : Function.Surjective (SSet.mapπ₀ ((toStage i X).app k)) := by
  intro w
  obtain ⟨e, he⟩ := exists_classifyNatIso hS
  obtain ⟨c, rfl⟩ := (isLevelwiseWeakEquivalence_pinnedVerticesToStage hX hS k).bijective_mapπ₀.2 w
  obtain ⟨z, rfl⟩ := c.mk_surjective
  let z' := (e.inv.app k).app (op ⦋0⦌) z
  obtain ⟨φ, hφ⟩ := ihomVertex_surjective (X := SSet.stdSimplex.{u}.obj (k.unop i))
    (Z := (directionVertices i X).obj k) z'.1
  have : IsIso (GammaSpace.directionSelf i k.unop) := (isIso_pi_iff _).2 fun j ↦ by
    change IsIso (dite _ _ _)
    split_ifs <;> infer_instance
  let s : (X.obj (op ((directionFunctor i k.unop).obj (k.unop i)))) _⦋0⦌ :=
    SSet.yonedaEquiv (X := (directionVertices i X).obj k) (n := k.unop i) φ
  let x : (X.obj k) _⦋0⦌ := (X.map (inv (GammaSpace.directionSelf i k.unop)).op).app (op ⦋0⦌) s
  have hxs : (X.map (GammaSpace.directionSelf i k.unop).op).app (op ⦋0⦌) x = s := by
    refine ((ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ _) (op ⦋0⦌)) s).symm.trans
      ?_)
    rw [← op_comp, IsIso.hom_inv_id, op_id, X.map_id]
    rfl
  have hxφ : selfSimplex i (X := X) (k := k.unop) x = φ :=
    (congrArg (SSet.yonedaEquiv (X := (directionVertices i X).obj k) (n := k.unop i)).symm
      hxs).trans
      (Equiv.symm_apply_apply
        (SSet.yonedaEquiv (X := (directionVertices i X).obj k) (n := k.unop i)) φ)
  have hx : x ∈ (pinnedLevel i X k).obj (op ⦋0⦌) :=
    mem_pinnedLevel_of_selfSimplex k x z' (hφ.symm.trans (congrArg ihomVertex hxφ.symm))
  refine ⟨SSet.π₀.mk (⟨x, hx⟩ : ((pinnedEnds i X).obj k) _⦋0⦌), ?_⟩
  refine (SSet.mapπ₀_mk _ _).trans ((congrArg SSet.π₀.mk ?_).trans (SSet.mapπ₀_mk _ _).symm)
  refine (toStage_app_zero k _).trans (congrArg
    (((pinnedVerticesToStage i X).app k).app (op ⦋0⦌)) ?_)
  refine (((e.app k).symm.app (op ⦋0⦌)).toEquiv).injective ?_
  refine Subtype.ext ((classifyVertex_pinnedSelf he k _).trans ?_)
  exact (congrArg ihomVertex hxφ).trans hφ

/-- In a complete space points with degenerate vertices that go to one component of the stage lie
in one component. -/
theorem π₀_mk_eq_of_toStage (hX : IsInjectivelyFibrant X) (hC : X.IsCompleteNFoldSegalSpace)
    (k : (MultiSimplex n)ᵒᵖ) (x y : ((pinnedEnds i X).obj k) _⦋0⦌)
    (h : SSet.π₀.mk (((toStage i X).app k).app (op ⦋0⦌) x) =
      SSet.π₀.mk (((toStage i X).app k).app (op ⦋0⦌) y)) :
    SSet.π₀.mk (X := X.obj k) x.1 = SSet.π₀.mk y.1 := by
  have hS : IsSegalAlong i X :=
    ⟨isDiscretelyFibrant_direction hX i, fun j ↦ hC.isSegal i j⟩
  obtain ⟨e, he⟩ := exists_classifyNatIso hS
  rw [toStage_app_zero, toStage_app_zero, ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk] at h
  have h' := congrArg (SSet.mapπ₀ (e.inv.app k))
    ((isLevelwiseWeakEquivalence_pinnedVerticesToStage hX hS k).bijective_mapπ₀.1 h)
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
  exact π₀_mk_eq_of_selfSimplex i hX hC (k := k.unop) x.1 y.1 _ _
    (classifyVertex_pinnedSelf he k x) (classifyVertex_pinnedSelf he k y) h'

end MultiSimplicialSpace

end Canon
