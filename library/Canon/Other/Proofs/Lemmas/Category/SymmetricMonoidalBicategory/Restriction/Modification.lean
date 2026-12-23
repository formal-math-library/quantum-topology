import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EvaluationInverse.Pseudofunctor
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EvaluationPrecomposition
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.SquareFamily

/-!
# Restriction along evaluation is fully faithful on modifications

When evaluation in a model is a biequivalence, a modification between restricted transformations
has exactly one extension: its value at an object is forced by naturality at the chosen
1-morphism from the value of a word.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod

universe u t v w t' v' w'

namespace SymmetricMonoidalPresentation.Free

open SymmetricMonoidalComputad SymmetricMonoidalBicategoryData SymmetricMonoidalTransformation

variable {P : SymmetricMonoidalPresentation.{u}} {M : Type t} [Bicategory.{w, v} M]
  [SymmetricMonoidalBicategory M] {I : P.Model M}
  (hI : IsBiequivalence (evalPseudofunctor I)) {C : Type t'} [Bicategory.{w', v'} C]
  [SymmetricMonoidalBicategory C] {Z Z' : SymmetricMonoidalHomomorphism M C}
  {θ θ' : SymmetricMonoidalTransformation Z Z'}

/-- The images of the chosen 1-morphism cancel. -/
noncomputable abbrev baseCounit (a : M) :
    Z.map (liftEquivalence hI a).inv ≫ Z.map (liftBase hI a) ≅ 𝟙 _ :=
  ((liftBaseInverse hI a).map Z.toPseudofunctor).counit

include hI in
/-- A modification is determined by its restriction. -/
theorem restrictModification_injective {m m' : SymmetricMonoidalModification θ θ'}
    (h : restrictModification I m = restrictModification I m') : m = m' := by
  refine SymmetricMonoidalModification.ext (funext fun a ↦ ?_)
  have e : m.app (I.evalObj (liftObj hI a).word) = m'.app (I.evalObj (liftObj hI a).word) :=
    congrFun (congrArg (fun k ↦ k.app) h) (liftObj hI a)
  have h₁ := (isNaturalAt_iff (m := m.app) (liftBase hI a)).2 (m.naturality _)
  have h₂ := (isNaturalAt_iff (m := m'.app) (liftBase hI a)).2 (m'.naturality _)
  simp only [IsNaturalAt, BicatSquare.IsNatural, e] at h₁ h₂
  exact whiskerLeft_injective_of_iso (baseCounit hI a) ((cancel_epi _).1 (h₁.symm.trans h₂))

variable (n : SymmetricMonoidalModification (restrictTransformation I θ)
  (restrictTransformation I θ'))

/-- A restricted modification extends to one 2-cell natural at each chosen 1-morphism. -/
theorem exists_extendCell (a : M) :
    ∃ z : θ.app a ⟶ θ'.app a, BicatSquare.IsNatural (θ.square (liftBase hI a))
      (θ'.square (liftBase hI a)) (n.app (liftObj hI a)) z := by
  obtain ⟨z, hz⟩ := ((liftBaseInverse hI a).map Z.toPseudofunctor).exists_whiskerLeft_eq
    ((θ.square (liftBase hI a)).inv ≫ n.app (liftObj hI a) ▷ Z'.map (liftBase hI a) ≫
      (θ'.square (liftBase hI a)).hom)
  exact ⟨z, by simp [BicatSquare.IsNatural, hz]⟩

/-- The extension of a restricted modification. -/
noncomputable def extendCellAt (a : M) : θ.app a ⟶ θ'.app a :=
  (exists_extendCell hI n a).choose

/-- The extension is natural at the chosen 1-morphisms. -/
theorem isNatural_extendCellAt (a : M) :
    BicatSquare.IsNatural (θ.square (liftBase hI a)) (θ'.square (liftBase hI a))
      (n.app (liftObj hI a)) (extendCellAt hI n a) :=
  (exists_extendCell hI n a).choose_spec

/-- A restricted modification is natural at values of sentences. -/
theorem isNatural_square_evalHom {x y : P.Free} (k : x ⟶ y) :
    BicatSquare.IsNatural (θ.square (I.evalHom k)) (θ'.square (I.evalHom k)) (n.app x)
      (n.app y) :=
  BicatSquare.isNatural_symm_iff.2 (n.naturality k)

/-- At values of words the extension is the modification. -/
theorem extendCellAt_evalObj (x : P.Free) :
    extendCellAt hI n (I.evalObj x.word) = n.app x := by
  let a := I.evalObj x.word
  have := hI.isEquivalence_mapFunctor (liftObj hI a) x
  let k := ((evalPseudofunctor I).mapFunctor (liftObj hI a) x).objPreimage (liftBase hI a)
  let i : I.evalHom k ≅ liftBase hI a :=
    ((evalPseudofunctor I).mapFunctor (liftObj hI a) x).objObjPreimageIso (liftBase hI a)
  have h : BicatSquare.IsNatural (θ.square (liftBase hI a)) (θ'.square (liftBase hI a))
      (n.app (liftObj hI a)) (n.app x) :=
    (isNatural_square_evalHom n k).congr (θ.isCompatible_square_map₂ i)
      (θ'.isCompatible_square_map₂ i)
  exact whiskerLeft_injective_of_iso (baseCounit hI a)
    ((cancel_epi _).1 ((isNatural_extendCellAt hI n a).symm.trans h))

/-- The extension is natural at every 1-morphism. -/
theorem isNaturalAt_extendCellAt {a b : M} (f : a ⟶ b) :
    IsNaturalAt θ θ' (extendCellAt hI n) f := by
  have h₁ := ((isNatural_square_evalHom n (inverseMap hI f)).paste
    (isNatural_extendCellAt hI n b)).congr (θ.isCompatible_square_comp _ _).symm
      (θ'.isCompatible_square_comp _ _).symm
  have h₂ := (h₁.congr (θ.isCompatible_square_map₂ (inverseSquare hI f).symm)
    (θ'.isCompatible_square_map₂ (inverseSquare hI f).symm)).congr
      (θ.isCompatible_square_comp _ _) (θ'.isCompatible_square_comp _ _)
  exact BicatSquare.IsNatural.of_paste_left (baseCounit hI a) (isNatural_extendCellAt hI n a) h₂

/-- The extension is compatible with `Π` and `M`. -/
theorem isStructureCompatible_extendCellAt :
    IsStructureCompatible θ θ' (extendCellAt hI n) where
  tensor a b := by
    have hx : BicatSquare.IsNatural
        (θ.tensorCell (I.evalObj (liftObj hI a).word) (I.evalObj (liftObj hI b).word))
        (θ'.tensorCell (I.evalObj (liftObj hI a).word) (I.evalObj (liftObj hI b).word))
        (tensorHom₂ (n.app (liftObj hI a)) (n.app (liftObj hI b)))
        (extendCellAt hI n
          (tensorObj (I.evalObj (liftObj hI a).word) (I.evalObj (liftObj hI b).word))) := by
      rw [show extendCellAt hI n (tensorObj (I.evalObj (liftObj hI a).word)
          (I.evalObj (liftObj hI b).word)) = n.app (tensorObj (liftObj hI a) (liftObj hI b)) from
        extendCellAt_evalObj hI n (tensorObj (liftObj hI a) (liftObj hI b))]
      exact (n.tensorCell_compatible (liftObj hI a) (liftObj hI b)).symm
    have h := hx.paste (isNaturalAt_extendCellAt hI n (tensorHom (liftBase hI a) (liftBase hI b)))
    have c : BicatSquare.IsCompatible _ _ _ _ :=
      (θ.isCompatibleData_squareFamily.tensorComparisonNat (liftBase hI a)
        (liftBase hI b)).commutes
    have c' : BicatSquare.IsCompatible _ _ _ _ :=
      (θ'.isCompatibleData_squareFamily.tensorComparisonNat (liftBase hI a)
        (liftBase hI b)).commutes
    exact BicatSquare.IsNatural.of_paste_left
      (tensorComp _ _ _ _ ≪≫ tensorIso (baseCounit hI a) (baseCounit hI b) ≪≫ tensorId _ _)
      ((isNatural_extendCellAt hI n a).tensor (isNatural_extendCellAt hI n b))
      (h.congr c.symm c'.symm)
  unit := by
    have hu : extendCellAt hI n unit = n.app (unit : P.Free) := extendCellAt_evalObj hI n unit
    have h := n.unitCell_compatible
    rw [BicatSquare.IsNatural, hu]
    simp only [Iso.trans_hom, Iso.symm_hom, id_whiskerRight, Category.id_comp, Category.assoc]
    rw [cancel_epi, Iso.eq_inv_comp]
    rw [show θ.unitCell.hom = _ from h]
    simp

include hI in
/-- Every restricted modification is the restriction of one. -/
theorem exists_restrictModification_eq :
    ∃ m : SymmetricMonoidalModification θ θ', restrictModification I m = n := by
  have hm := isStructureCompatible_extendCellAt hI n
  refine ⟨{ app := extendCellAt hI n
            naturality := fun f ↦ (isNaturalAt_iff f).1 (isNaturalAt_extendCellAt hI n f)
            tensorCell_compatible := fun a b ↦ (hm.tensor a b).symm
            unitCell_compatible := ?_ },
    SymmetricMonoidalModification.ext (funext fun x ↦ extendCellAt_evalObj hI n x)⟩
  have hu : extendCellAt hI n unit = n.app (unit : P.Free) := extendCellAt_evalObj hI n unit
  rw [hu]
  exact n.unitCell_compatible

end SymmetricMonoidalPresentation.Free

end Canon
