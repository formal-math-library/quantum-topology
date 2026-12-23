import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.IsoInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Assembly
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Completeness
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Square

/-!
# Classification in its own direction

When a multi-simplicial space is a discretely fibrant Segal space along a direction at every
index, its classification in that direction has Kan values, is a Segal space in that direction and
is complete there over indices vanishing above it.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Canon.MultiSimplicialSpace

variable {n : ℕ} (i : Fin n) (X : MultiSimplicialSpace.{u} n)

/-- A multi-simplicial space is a discretely fibrant Segal space along a direction at every
index. -/
structure IsSegalAlong : Prop where
  isDiscretelyFibrant : ∀ k, (X.direction i k).IsDiscretelyFibrant
  isSegalSpace : ∀ k, (X.direction i k).IsSegalSpace

variable {i X}

/-- Maps of indices agreeing away from a direction give the same maps of vertices along it. -/
theorem directionVertices_map_congr {k k' : MultiSimplex n} (u v : k ⟶ k')
    (h : ∀ l, l ≠ i → u l = v l) :
    (directionVertices i X).map u.op = (directionVertices i X).map v.op := by
  have e : (directionFunctors i).map u = (directionFunctors i).map v := by
    refine NatTrans.ext (funext fun a ↦ funext fun l ↦ ?_)
    show (directionMap i u).app a l = (directionMap i v).app a l
    simp only [directionMap]
    split_ifs with hl
    · rfl
    · rw [h l hl]
  exact congrArg
    (fun f ↦ SimplicialSpace.levelVerticesMap (Functor.whiskerRight (NatTrans.op f) X)) e

/-- Maps of indices agreeing away from a direction give the same maps of classifications along
it. -/
theorem classifyFamily_map_congr {k k' : MultiSimplex n} (u v : k ⟶ k')
    (h : ∀ l, l ≠ i → u l = v l) :
    (classifyFamily i X).map u.op = (classifyFamily i X).map v.op :=
  pinnedDiagramMap_congr (directionVertices_map_congr u v h)
    (directionObjects_le_preimage i X u.op) (directionObjects_le_preimage i X v.op)

/-- The objects along a direction are included by a monomorphism. -/
instance mono_degeneracy (k : (MultiSimplex n)ᵒᵖ) :
    Mono ((directionVertices i X).map (toZeroAbove i k.unop).op) :=
  have : IsSplitMono ((directionVertices i X).map (toZeroAbove i k.unop).op) :=
    IsSplitMono.mk' ⟨(directionVertices i X).map (fromZeroAbove i k.unop).op, by
      rw [← Functor.map_comp, ← op_comp, fromZeroAbove_toZeroAbove, op_id,
        CategoryTheory.Functor.map_id]⟩
  inferInstance

/-- The objects along a direction are equivalences. -/
theorem directionObjects_le_core (k : (MultiSimplex n)ᵒᵖ) :
    directionObjects i X k ≤ ((directionVertices i X).obj k).core := by
  rintro l _ ⟨x, hx, rfl⟩
  exact SSet.core_le_preimage _ l hx

/-- Over indices vanishing above the direction the objects are all equivalences. -/
theorem directionObjects_eq_core (k : MultiSimplex n) (h : ∀ l, i < l → k l = ⦋0⦌) :
    directionObjects i X (op k) = ((directionVertices i X).obj (op k)).core := by
    refine le_antisymm (directionObjects_le_core _) fun m x hx ↦ ?_
    refine ⟨((directionVertices i X).map (fromZeroAbove i k).op).app m x,
      SSet.core_le_preimage _ m hx, ?_⟩
    have : toZeroAbove i k ≫ fromZeroAbove i k = 𝟙 k := funext fun l ↦ by
      change toZeroAbove i k l ≫ fromZeroAbove i k l = 𝟙 _
      by_cases hl : i < l
      · have : Subsingleton (k l ⟶ k l) := by rw [h l hl]; infer_instance
        exact Subsingleton.elim _ _
      · rw [toZeroAbove, fromZeroAbove, dif_neg hl, dif_neg hl]
        exact eqToHom_trans _ _
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← Functor.map_comp, ← op_comp, this,
      op_id, CategoryTheory.Functor.map_id]
    rfl

variable (hX : IsSegalAlong i X)

include hX

/-- The vertices along the direction form a quasicategory. -/
theorem quasicategory_directionVertices (k : (MultiSimplex n)ᵒᵖ) :
    SSet.Quasicategory ((directionVertices i X).obj k) :=
  (hX.isDiscretelyFibrant k.unop).quasicategory_levelVertices (hX.isSegalSpace k.unop)

/-- The vertices along the direction fill horns of index `0` with invertible first edge. -/
theorem hasEquivalenceHornFillers_directionVertices (k : (MultiSimplex n)ᵒᵖ) :
    SSet.HasEquivalenceHornFillers ((directionVertices i X).obj k) :=
  (hX.isDiscretelyFibrant k.unop).hasEquivalenceHornFillers_levelVertices (hX.isSegalSpace k.unop)

/-- The objects along the direction form a Kan complex. -/
theorem kanComplex_directionObjects (k : (MultiSimplex n)ᵒᵖ) :
    SSet.KanComplex (directionObjects i X k : SSet.{u}) := by
  let k₀ := op (zeroAbove i k.unop)
  have := quasicategory_directionVertices hX k₀
  have := SSet.kanComplex_core (hasEquivalenceHornFillers_directionVertices hX k₀)
  let U := ((directionVertices i X).obj k₀).core
  let d := (directionVertices i X).map (toZeroAbove i k.unop).op
  have h : U ≤ (U.image d).preimage d := fun l x hx ↦ ⟨x, hx, rfl⟩
  exact kanComplex_of_iso (@asIso _ _ _ _ _ (isIso_restrictMap_image d U h))

/-- The classifications along the direction have Kan values. -/
theorem kanComplex_classifyFamily (k : (MultiSimplex n)ᵒᵖ) (b : SimplexCategoryᵒᵖ) :
    SSet.KanComplex (((classifyFamily i X).obj k).obj b) := by
  have := quasicategory_directionVertices hX k
  have := kanComplex_directionObjects hX k
  exact kanComplex_pinnedMaps (hasEquivalenceHornFillers_directionVertices hX k)
    (directionObjects_le_core k) _

/-- The classification has Kan values. -/
theorem kanComplex_classify (k : (MultiSimplex n)ᵒᵖ) : SSet.KanComplex ((classify i X).obj k) :=
  kanComplex_classifyFamily hX _ _

omit hX

/-- A map from an index to one with another value in the direction. -/
def forgetDirection (i : Fin n) (k : MultiSimplex n) (b : SimplexCategory) :
    (directionFunctor i k).obj b ⟶ k :=
  fun l ↦ if h : l = i then SimplexCategory.const _ _ 0
    else eqToHom (directionFunctor_obj_of_ne h b)

/-- A map back to an index with another value in the direction. -/
def setDirection (i : Fin n) (k : MultiSimplex n) (b : SimplexCategory) :
    k ⟶ (directionFunctor i k).obj b :=
  fun l ↦ if h : l = i then SimplexCategory.const _ _ 0
    else eqToHom (directionFunctor_obj_of_ne h b).symm

/-- Squares of the values of a family of diagrams. -/
theorem family_square {C J : Type} [Category C] [Category J] (F : C ⥤ J ⥤ SSet.{u}) {k p q : C}
    (u : k ⟶ p) (v : k ⟶ q) (D : p ⟶ q) {b c a a' : J} (f : b ⟶ c) (e : b ⟶ a) (e' : c ⟶ a')
    (g : a ⟶ a') (h₁ : F.map v = F.map (u ≫ D)) (h₂ : f ≫ e' = e ≫ g) :
    (F.obj k).map f ≫ (F.map v).app c ≫ (F.obj q).map e' =
      ((F.map u).app b ≫ (F.obj p).map e) ≫ (F.map D).app a ≫ (F.obj q).map g := by
  rw [h₁, F.map_comp, ← Category.assoc, ((F.map u) ≫ F.map D).naturality f]
  simp only [NatTrans.comp_app, Category.assoc, ← (F.obj q).map_comp, h₂]
  rw [(F.obj q).map_comp, NatTrans.naturality_assoc]

variable (X) in
/-- The classifications along a direction, compared with the classification in it. -/
noncomputable def toOwnDirection (k : MultiSimplex n) :
    (classifyFamily i X).obj (op k) ⟶ (classify i X).direction i k where
  app b := ((classifyFamily i X).map (forgetDirection i k b.unop).op).app b ≫
    ((classifyFamily i X).obj (op ((directionFunctor i k).obj b.unop))).map
      (eqToHom (directionFunctor_obj_self b.unop)).op
  naturality b c f :=
    family_square (classifyFamily i X) (forgetDirection i k b.unop).op
      (forgetDirection i k c.unop).op ((directionFunctor i k).map f.unop).op f
      (eqToHom (directionFunctor_obj_self b.unop)).op
          (eqToHom (directionFunctor_obj_self c.unop)).op
      ((directionFunctor i k).map f.unop i).op
      (classifyFamily_map_congr (forgetDirection i k c.unop)
        ((directionFunctor i k).map f.unop ≫ forgetDirection i k b.unop) fun l hl ↦ by
          change forgetDirection i k c.unop l =
            (directionFunctor i k).map f.unop l ≫ forgetDirection i k b.unop l
          rw [forgetDirection, forgetDirection, dif_neg hl, dif_neg hl,
            directionFunctor_map_of_ne hl]
          simp)
      (Quiver.Hom.unop_inj (by
        change eqToHom (directionFunctor_obj_self c.unop) ≫ f.unop =
          (directionFunctor i k).map f.unop i ≫ eqToHom (directionFunctor_obj_self b.unop)
        rw [directionFunctor_map_self]
        simp))

/-- The comparison with the classification in the direction is a levelwise isomorphism. -/
theorem isLevelwiseWeakEquivalence_toOwnDirection (k : MultiSimplex n) :
    IsLevelwiseWeakEquivalence (toOwnDirection (i := i) X k) := fun b ↦ by
  let F := classifyFamily i X
  have h₁ : F.map (forgetDirection i k b.unop).op ≫ F.map (setDirection i k b.unop).op = 𝟙 _ := by
    rw [← F.map_comp, ← op_comp, classifyFamily_map_congr _ (𝟙 k) fun l hl ↦ ?_, op_id, F.map_id]
    change setDirection i k _ l ≫ forgetDirection i k _ l = 𝟙 _
    rw [setDirection, forgetDirection, dif_neg hl, dif_neg hl, eqToHom_trans]
    rfl
  have h₂ : F.map (setDirection i k b.unop).op ≫ F.map (forgetDirection i k b.unop).op = 𝟙 _ := by
    rw [← F.map_comp, ← op_comp, classifyFamily_map_congr _ (𝟙 _) fun l hl ↦ ?_, op_id, F.map_id]
    change forgetDirection i k _ l ≫ setDirection i k _ l = 𝟙 _
    rw [setDirection, forgetDirection, dif_neg hl, dif_neg hl, eqToHom_trans]
    rfl
  have : IsIso (F.map (forgetDirection i k b.unop).op) := ⟨_, h₁, h₂⟩
  exact (IsWeakEquivalence.of_isIso ((F.map (forgetDirection i k b.unop).op).app b)).comp
    (@IsWeakEquivalence.of_isIso _ _ _ (Functor.map_isIso (F.obj _)
      (eqToHom (directionFunctor_obj_self (i := i) (k := k) b.unop)).op))

include hX

/-- The classification is a Segal space in its direction. -/
theorem isSegalSpace_direction_classify_self (k : MultiSimplex n) :
    ((classify i X).direction i k).IsSegalSpace := by
  have := quasicategory_directionVertices hX (op k)
  have := kanComplex_directionObjects hX (op k)
  exact (isSegalSpace_pinnedDiagram (hasEquivalenceHornFillers_directionVertices hX (op k))
    (directionObjects_le_core (op k))).of_levelwise (isLevelwiseWeakEquivalence_toOwnDirection k)
      fun _ ↦ kanComplex_classify hX _

/-- The classification is complete in its direction over indices vanishing above it. -/
theorem isCompleteSegalSpace_direction_classify_self (k : MultiSimplex n)
    (h : ∀ l, i < l → k l = ⦋0⦌) : ((classify i X).direction i k).IsCompleteSegalSpace := by
  have := quasicategory_directionVertices hX (op k)
  have e := directionObjects_eq_core (X := X) k h
  have hc := isCompleteSegalSpace_pinnedDiagram_core
    (hasEquivalenceHornFillers_directionVertices hX (op k))
  rw [← e] at hc
  exact hc.of_levelwise (isLevelwiseWeakEquivalence_toOwnDirection k)
    fun _ ↦ kanComplex_classify hX _

end Canon.MultiSimplicialSpace
