import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelledDisc
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.ColourLifts

/-!
# The discs of chains over the identity of a colour with several labels

A chain over the identity of a colour beside a module is one on discs.  This is natural.

## Main results

* `SatakeTheory.MainEquivalence.natOver_labelsDiscChain`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat SSet LanglandsStatement
  LanglandsTheory LanglandsTheory.Hecke LanglandsStatement.HeckeActionOperad

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) {n s : ℕ}

/-- The chain on the disc, over the identity of the colour. -/
def ofLabelsDiscPoint (c : (labelsFibre hG n s).obj) : (labelsDiscPoint hG n s).obj c ⟶
    (⟨labelsColour.{u} n s, ((labelsDiscPoint hG n s).obj c).point,
      labelsDiscPoint_operation hG c⟩ : RootedColourChain.{u, u + 1} k H X) :=
  ⟨eqToHom (labelsDiscPoint_obj_operation hG c), 𝟙 _, by
    refine Eq.trans ?_ (eqToHom_map ColourOperation.toFactorisation _).symm
    exact (congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)⟩

/-- It lies over the identities of the colour and of the algebra. -/
theorem isMapOver_ofLabelsDiscPoint (c : (labelsFibre hG n s).obj) :
    IsMapOver (HeckeChain.toBase χ hχ) (𝟙 (labelsColour.{u} n s).whole)
      (eqToHom (colourChainInclusion_obj_labelsDiscPoint hG c).symm ≫
        (colourChainInclusion χ hχ).map (ofLabelsDiscPoint hG c)) := by
  refine ⟨c.2, rfl, (congrArg (fun d => ((HeckeChain.toBase χ hχ).obj d).2)
    (colourChainInclusion_obj_labelsDiscPoint hG c).symm :), ?_⟩
  rw [Functor.map_comp, eqToHom_map]
  refine Prod.ext ?_ ?_
  · refine (congrArg₂ (· ≫ ·) (eqToHom_fst _) (show _ = eqToHom _ from eqToHom_map
      (KeptOperation.toWhole algebraEmbedding) (labelsDiscPoint_obj_operation hG c))).trans ?_
    exact (eqToHom_trans _ _).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (Category.comp_id _)).trans (eqToHom_trans _ _))).symm
  · exact (congrArg (· ≫ _) (eqToHom_snd _)).trans (Category.comp_id _)

variable (n s) in
/-- **The disc of a chain over the identity of a colour** is the given chain. -/
theorem natOver_labelsDiscChain : NatOver (hfac := existsUnique_factor_of_leftFibrations hG)
    (𝟙 (labelsColour.{u} n s).whole) (BasedFunctor.id _) ((labelsDiscChain hL hG n s).comp
      (Hecke.colourChains χ hχ (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG) (exists_isHomLift_of_leftFibrations hL)
        (existsUnique_factor_of_leftFibrations hL) (labelsColour.{u} n s))) := by
  refine ⟨fun c => eqToHom (colourChainInclusion_obj_labelsDiscPoint hG c).symm ≫
    (colourChainInclusion χ hχ).map (ofLabelsDiscPoint hG c), isMapOver_ofLabelsDiscPoint hG,
    fun c d φ => ?_⟩
  let D := labelsDiscChain hL hG n s
  let ψ := colourHom (τ := labelsColour.{u} n s) (a := D.obj c) (b := D.obj d) (D.map φ)
  have h : (labelsDiscPoint hG n s).map φ ≫ ofLabelsDiscPoint hG d = ofLabelsDiscPoint hG c ≫ ψ :=
    RootedColourChain.Hom.ext' ((congrArg (· ≫ eqToHom (labelsDiscPoint_obj_operation hG d))
      (labelsDiscPoint_map_operation hG φ)).trans ((eqToHom_trans _ _).trans
        (Category.comp_id (eqToHom (labelsDiscPoint_obj_operation hG c))).symm))
      ((Category.comp_id ((labelsDiscPoint hG n s).map φ).point).trans (Category.id_comp _).symm)
  have key : ∀ {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] (F : D ⥤ C) {A B A' B' : D}
      {x y : C} (hx : F.obj A = x) (hy : F.obj B = y) {f : x ⟶ y} {g : A ⟶ B}
      (_ : F.map g = eqToHom hx ≫ f ≫ eqToHom hy.symm) {a : A ⟶ A'} {b : B ⟶ B'} {ψ : A' ⟶ B'}
      (_ : g ≫ b = a ≫ ψ), f ≫ eqToHom hy.symm ≫ F.map b =
        (eqToHom hx.symm ≫ F.map a) ≫ F.map ψ := by
    rintro C D _ _ F A B A' B' _ _ rfl rfl f g hg a b ψ h
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hg ⊢
    rw [← hg, ← F.map_comp, ← F.map_comp, h]
  exact key (colourChainInclusion χ hχ) (colourChainInclusion_obj_labelsDiscPoint hG c)
    (colourChainInclusion_obj_labelsDiscPoint hG d)
    (colourChainInclusion_map_labelsDiscPoint hG φ) h

end SatakeTheory.MainEquivalence

end
