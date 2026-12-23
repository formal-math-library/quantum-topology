import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.JointPullback
import Canon.TangleGeneral.Local.Proofs.Extension

/-!
# Theories read along shapes

Let `T` be a diagram of spaces, with a subdiagram `P`.  Shapes with values in `T`, whose part `O`
has values in `P`, may generate `T` over `P`: then maps out of `T` are those out of `P` with an
extension of their values on each of the parts to the whole shape.  The indices of the shapes need
not be those of `T`.

## Main definitions

* `Supplements.readAlong η x`: the values of maps out of `T` on a shape.
* `Supplements.IsGeneratedAlong η i j x p`: a family of shapes generates `T` over `P`.

## Main results

* `Supplements.isGeneratedAlong_iff_of_isPushout`: shapes with a cell attached.
* `Supplements.isGeneratedAlong_iff_of_extendsOver`: shapes to which the values extend uniquely.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (mapSpace IsInjectivelyFibrant)
open TangleGeneral.Local (ExtendsOver classesOver)

noncomputable section

namespace Supplements

variable {I J : Type} [SmallCategory I] [SmallCategory J] {φ : I ⥤ J} {M P T : J ⥤ SSet.{0}}
  {Y O X : I ⥤ SSet.{0}} (η : φ ⋙ M ⟶ Y)

/-- The values of the maps from `T` to `M` on a shape in `T`. -/
def readAlong (x : X ⟶ φ ⋙ T) : mapSpace T M ⟶ mapSpace X Y where
  app _ := ↾fun f => Functor.whiskerRight x _ ≫ Functor.whiskerLeft φ f ≫ η
  naturality l l' a := by
    ext f
    refine NatTrans.ext (funext fun i => ?_)
    have h := MonoidalCategory.whisker_exchange_assoc (x.app i) (SSet.stdSimplex.map a.unop)
      (f.app (φ.obj i) ≫ η.app i)
    exact (congrArg (x.app i ▷ _ ≫ ·) (Category.assoc _ _ _)).trans h.symm

/-- Restriction to a part of the shape. -/
theorem readAlong_precomp (j : O ⟶ X) (x : X ⟶ φ ⋙ T) :
    readAlong η x ≫ mapSpace.precomp j Y = readAlong η (j ≫ x) := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun f => ?_
  change Functor.whiskerRight j _ ≫ Functor.whiskerRight x _ ≫ _ = Functor.whiskerRight _ _ ≫ _
  rw [Functor.whiskerRight_comp, Category.assoc]

/-- Restriction to a diagram with a shape in it. -/
theorem precomp_readAlong (i : P ⟶ T) (p : O ⟶ φ ⋙ P) :
    mapSpace.precomp i M ≫ readAlong η p = readAlong η (p ≫ Functor.whiskerLeft φ i) := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun f => ?_
  refine NatTrans.ext (funext fun k => ?_)
  have h := MonoidalCategory.comp_whiskerRight_assoc (p.app k) (i.app (φ.obj k))
    (SSet.stdSimplex.obj l.unop) (f.app (φ.obj k) ≫ η.app k)
  exact (congrArg (p.app k ▷ _ ≫ ·) (Category.assoc _ _ _)).trans h.symm

/-- Values in another diagram. -/
theorem readAlong_postcomp {Y' : I ⥤ SSet.{0}} (x : X ⟶ φ ⋙ T) (g : Y ⟶ Y') :
    readAlong η x ≫ mapSpace.postcomp X g = readAlong (η ≫ g) x := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun f => ?_
  exact NatTrans.ext (funext fun i => by
    change (_ ≫ _ ≫ _) ≫ _ = _ ≫ _ ≫ _ ≫ _
    simp only [Category.assoc])

/-- The values on a shape, read along another one. -/
theorem readAlong_comp {I' : Type} [SmallCategory I'] {ψ : I' ⥤ I} {Y' X' : I' ⥤ SSet.{0}}
    {η' : ψ ⋙ Y ⟶ Y'} (x : X ⟶ φ ⋙ T) (x' : X' ⟶ ψ ⋙ X) : readAlong η x ≫ readAlong η' x' =
      readAlong (φ := ψ ⋙ φ) (Functor.whiskerLeft ψ η ≫ η') (x' ≫ Functor.whiskerLeft ψ x) := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun f => ?_
  refine NatTrans.ext (funext fun i => ?_)
  change x'.app i ▷ _ ≫ (x.app (ψ.obj i) ▷ _ ≫ f.app _ ≫ η.app _) ≫ η'.app i =
    (x'.app i ≫ x.app _) ▷ _ ≫ f.app _ ≫ η.app _ ≫ η'.app i
  rw [comp_whiskerRight]
  simp only [Category.assoc]

/-- A change of the indices. -/
theorem readAlong_whiskerRight {φ' : I ⥤ J} (θ : φ' ⟶ φ) (x : X ⟶ φ' ⋙ T) :
    readAlong (φ := φ') (Functor.whiskerRight θ M ≫ η) x =
      readAlong η (x ≫ Functor.whiskerRight θ T) := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun f => ?_
  refine NatTrans.ext (funext fun i => ?_)
  change x.app i ▷ _ ≫ f.app _ ≫ M.map (θ.app i) ≫ η.app i =
    (x.app i ≫ T.map (θ.app i)) ▷ _ ≫ f.app _ ≫ η.app i
  rw [comp_whiskerRight, Category.assoc]
  have h := f.naturality (θ.app i)
  change T.map (θ.app i) ▷ _ ≫ f.app _ = _ at h
  rw [reassoc_of% h]

variable {K : Type}

/-- The shapes `x k` in `T`, with their parts in `P`, generate `T` over `P`. -/
def IsGeneratedAlong (i : P ⟶ T) (j : O ⟶ X) (x : K → (X ⟶ φ ⋙ T)) (p : K → (O ⟶ φ ⋙ P)) : Prop :=
  IsJointPullback (mapSpace.precomp i M) (fun k => readAlong η (x k)) (fun k => readAlong η (p k))
    fun _ => mapSpace.precomp j Y

variable {η} {i : P ⟶ T} {j : O ⟶ X} {p : K → (O ⟶ φ ⋙ P)}

/-- The square of a shape with a part in `P` commutes. -/
theorem readAlong_comm {x : X ⟶ φ ⋙ T} {p : O ⟶ φ ⋙ P} (w : j ≫ x = p ≫ Functor.whiskerLeft φ i) :
    readAlong η x ≫ mapSpace.precomp j Y = mapSpace.precomp i M ≫ readAlong η p := by
  rw [readAlong_precomp, precomp_readAlong, w]

/-- **Cells attached to shapes.** -/
theorem isGeneratedAlong_iff_of_isPushout (hY : IsInjectivelyFibrant Y)
    {A B : I ⥤ SSet.{0}} {a : A ⟶ O} {b : A ⟶ B} {c : B ⟶ X} (sq : IsPushout a b j c) [Mono b]
    {x : K → (X ⟶ φ ⋙ T)} (w : ∀ k, j ≫ x k = p k ≫ Functor.whiskerLeft φ i) :
    IsGeneratedAlong η i b (fun k => c ≫ x k) (fun k => a ≫ p k) ↔ IsGeneratedAlong η i j x p := by
  have := Canon.mapSpace.fibration_precomp b hY
  have := Canon.mapSpace.kanComplex (X := A) hY
  have := Canon.mapSpace.kanComplex (X := B) hY
  have := Canon.mapSpace.kanComplex (X := O) hY
  have := Canon.mapSpace.kanComplex (X := X) hY
  have h := CobordismSingularities.Pullback.isHomotopyPullback_of_isPullback_of_fibration_left
    (Canon.mapSpace.isPullback_precomp sq Y).flip
  simp only [IsGeneratedAlong, ← readAlong_precomp]
  exact (isJointPullback_comp_iff (fun _ => h) fun k => readAlong_comm (w k)).symm

/-- **Shapes to which the values extend uniquely.**  The values of maps out of `P` on the parts of
the shapes have classes `S`, and over these maps out of the shape extend uniquely to a larger one.
Then the shapes generate when the larger ones do. -/
theorem isGeneratedAlong_iff_of_extendsOver (hM : IsInjectivelyFibrant M)
    (hY : IsInjectivelyFibrant Y) {X' : I ⥤ SSet.{0}} {α : X ⟶ X'} [Mono j] [Mono α]
    {x : K → (X' ⟶ φ ⋙ T)} {S : Set (SSet.π₀ (mapSpace O Y))}
    (h : ExtendsOver Y (classesOver Y j S) α)
    (hS : ∀ k (z : (mapSpace P M) _⦋0⦌), SSet.π₀.mk ((readAlong η (p k)).app _ z) ∈ S)
    (w : ∀ k, j ≫ α ≫ x k = p k ≫ Functor.whiskerLeft φ i) :
    IsGeneratedAlong η i j (fun k => α ≫ x k) p ↔ IsGeneratedAlong η i (j ≫ α) x p := by
  have := Canon.mapSpace.fibration_precomp j hY
  have := Canon.mapSpace.fibration_precomp α hY
  have := Canon.mapSpace.kanComplex (X := X) hY
  have := Canon.mapSpace.kanComplex (X := X') hY
  have := Canon.mapSpace.kanComplex (X := O) hY
  have := Canon.mapSpace.kanComplex (X := P) hM
  simp only [IsGeneratedAlong, ← readAlong_precomp η α, Canon.mapSpace.precomp_comp]
  refine isJointPullback_iff_of_lifts (fun k A C m _ u v e hv => h m u v e fun c => ?_)
    fun k => ?_
  · obtain ⟨z, hz⟩ := hv c
    exact TangleGeneral.Local.mk_mem_classesOver.2 (hz ▸ hS k z)
  · rw [← Canon.mapSpace.precomp_comp]
    exact readAlong_comm ((Category.assoc _ _ _).trans (w k))

end Supplements
