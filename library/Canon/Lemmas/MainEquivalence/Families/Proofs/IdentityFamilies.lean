import Canon.Lemmas.MainEquivalence.Families.Proofs.IdentityReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.PositionFibres
import Canon.Lemmas.SatakeTheory.TupleFibre.OnePosition

/-!
# Readings of families of tuples at one position

The sections over a tuple are families of sections at its positions. Read at points over the
identity of one position, they are the inverse images of the sections at this position. This is an
equation of maps, so it holds for families of tuples as well as for single ones.

## Main results

* `SatakeTheory.MainEquivalence.toFamily_rootReading`: for points over the identity of a position.
* `SatakeTheory.MainEquivalence.toFamily_imagedReading`: for sheaves and objects with chosen images.
-/

noncomputable section

universe w u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsSpectral SatakeTheory.CoarseFunctor LanglandsTheory.Sections

namespace SatakeTheory.MainEquivalence

section Root

open InfinityCat.MarkedPair (restriction restriction_family sectionsAt_hom_ext
  whiskerLeft_comp_sectionFamily)

variable {B E Z L W K : SSet.{w}} {b : Z ⟶ B} {c : K ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}

/-- **Values of restricted sections** at a position are inverse images of the values at the position
to which its points go. -/
theorem restriction_valueAt {O O' : Type w} [Category.{0} O] [Category.{0} O'] {π : O ⥤ FinPtd.{w}}
    {π' : O' ⥤ FinPtd.{w}} {W' : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
    {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B} {σ : ComposableArrows O 0}
    {σ' : ComposableArrows O' 0} {r : Fin (π.obj (σ.obj 0)).card}
    {t : Fin (π'.obj (σ'.obj 0)).card}
    {s : partPoints ω' (constantChain σ' 0) ⟶ partPoints ω (constantChain σ 0)}
    (hs : s ≫ vertexBase ω β σ = vertexBase ω' β' σ') {q : positionPoints ω' σ' t ⟶ Z}
    (hq : q ≫ b = pullback.snd _ _ ≫ β') {y : Z ⟶ positionPoints ω σ r}
    (hy : toParts ω' σ' t ≫ s = (q ≫ y) ≫ toParts ω σ r) {j : positionPoints ω σ r ⟶ K}
    (hj : j ≫ c = pullback.snd _ _ ≫ β) {f : Z ⟶ K} (hf : f ≫ c = b) (hP : y ≫ j = f)
    {v : L ⟶ vertexSections ω β p σ}
    {N : L ⟶ (underlying (coCartesianSectionsProj p (c ▷ NFin.{w})) : SSet.{w})}
    (hN : v ≫ valueAt ω β p σ r = N ≫ positionSections p j hj) :
    (v ≫ restriction p s hs) ≫ valueAt ω' β' p σ' t =
      (N ≫ underlyingMap (sectionsPullback p f hf) (sectionsPullback_proj p f hf)) ≫
        positionSections p q hq := by
  have e : (q ≫ y) ≫ positionBase ω β σ r = positionBase ω' β' σ' t := by
    rw [positionBase, ← Category.assoc, ← hy, Category.assoc, hs]
  have h₁ : restriction p s hs ≫ valueAt _ _ p _ t =
      valueAt ω β p σ r ≫ restriction p (q ≫ y) e :=
    sectionsAt_hom_ext ((whiskerLeft_comp_sectionFamily (restriction_family _ _)
      (valueAt_family t)).trans ((congrArg (· ▷ _ ≫ vertexFamily ω β p _) hy).trans
        (whiskerLeft_comp_sectionFamily (valueAt_family r) (restriction_family _ e)).symm))
  have hR : underlyingMap (sectionsPullback p f hf) (sectionsPullback_proj p f hf) ≫
      (underlying (coCartesianSectionsProj p (b ▷ NFin.{w}))).ι ≫
        (coCartesianSections p (b ▷ NFin.{w})).ι ≫ fst _ _ =
      (underlying (coCartesianSectionsProj p (c ▷ NFin.{w}))).ι ≫
        (coCartesianSections p (c ▷ NFin.{w})).ι ≫ fst _ _ ≫ (MonoidalClosed.pre f).app E := by
    rw [underlyingMap_ι_assoc, reassoc_of% sectionsPullback_ι p f hf, whiskerRight_fst]
  have h₂ : positionSections p j hj ≫ restriction p (q ≫ y) e =
      underlyingMap (sectionsPullback p f hf) (sectionsPullback_proj p f hf) ≫
        positionSections p q hq :=
    sectionsAt_hom_ext ((whiskerLeft_comp_sectionFamily (positionSections_family p j hj)
      (restriction_family _ e)).trans ((congrArg (· ▷ _ ≫ MarkedPair.sectionFamily p _ _)
        ((Category.assoc _ _ _).trans (congrArg (q ≫ ·) hP))).trans
          (whiskerLeft_comp_sectionFamily (sectionsEvaluation_restrict p _ hR)
            (positionSections_family p q hq)).symm))
  rw [Category.assoc, h₁, reassoc_of% hN, h₂, Category.assoc]

/-- **Sections over a tuple with one position**, for tuples of sections along one space, are these
sections. -/
theorem toFamily_eq_ofSections {σ : ComposableArrows FinPtd.{w} 0}
    (h : σ = ComposableArrows.mk₀ (FinPtd.of 1)) {t : Fin ((𝟭 FinPtd.{w}).obj (σ.obj 0)).card}
    {G : L ⟶ vertexSections (constantOperations Z) (snd _ _ ≫ b) p σ}
    {N : L ⟶ (underlying (coCartesianSectionsProj p (b ▷ NFin.{w})) : SSet.{w})}
    (hG : G ≫ valueAt _ _ p σ t = N ≫ positionSections p (r := t) (pullback.snd _ _ ≫ snd _ _)
      (Category.assoc _ _ _)) :
    G ≫ toFamily _ _ p σ = N ≫ constantFamily.ofSections b p := by
  subst h
  obtain rfl : t = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨R, h₁, h₂⟩ := exists_vertexSections_of_one (π := 𝟭 FinPtd.{w}) (X := FinPtd.of 1)
    (r := (0 : Fin 1)) (fun _ => Subsingleton.elim (α := Fin 1) _ _) (constantOperations Z)
    (snd _ _ ≫ b) p b (pullback.snd _ _ ≫ snd _ _) (Category.assoc _ _ _)
    (j' := pullback.snd _ _ ≫ snd _ _) (Category.assoc _ _ _)
    ((congrArg (_ ≫ ·) (pullback.lift_snd_assoc _ _ _ _)).trans (pullback.lift_snd_assoc _ _ _ _))
  have e : G = N ≫ R := vertexSections_hom_ext fun r => by
    obtain rfl : r = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact hG.trans ((congrArg (N ≫ ·) h₂).symm.trans (Category.assoc _ _ _).symm)
  rw [e, Category.assoc]
  exact congrArg (N ≫ · ≫ (fibre _ _).ι) h₁

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {X : O} {r : Fin (π.obj X).card}
  (P : UnderFamily ω β b (Operation.identity X r))

/-- The points at the only position of the output of an identity. -/
theorem toParts_spanPoints (t : Fin (RootTuple.output (Operation.identity X r)).tuple.part.card) :
    toParts (constantOperations Z)
        (ComposableArrows.mk₀ (RootTuple.output (Operation.identity X r)) ⋙ RootTuple.part _) t ≫
      spanPoints (RootTuple.positions _) (rootTuplePoints P) (rootTuplePoints_operation P)
        (ComposableArrows.mk₀ (RootTuple.output (Operation.identity X r))) =
    ((pullback.snd _ _ ≫ snd _ _) ≫ underPoint P (Under.mk (𝟙 _))) ≫
      toParts ω (ComposableArrows.mk₀ X) r := by
  let q : positionPoints (constantOperations Z) (ComposableArrows.mk₀ (RootTuple.output
    (Operation.identity X r)) ⋙ RootTuple.part _) t ⟶ Z := pullback.snd _ _ ≫ snd _ _
  have : IsIso q := isIso_constantPoints _
  have e : inv q = constantPartPoint Z (σ := ComposableArrows.mk₀ (RootTuple.output _) ⋙
      RootTuple.part _) ⟨0, 0, 0, le_rfl, le_rfl, t⟩ :=
    IsIso.inv_eq_of_inv_hom_id (constantPartPoint_snd _ _)
  refine ((IsIso.inv_comp_eq q).1 ((congrArg (· ≫ _) e).trans (constantPartPoint_span P t
    (f := underPoint P (Under.mk (𝟙 _))) (pullback.lift_snd _ _ _).symm))).trans
      (Category.assoc _ _ _).symm

theorem toFamily_condition (v : L ⟶ vertexSections ω β p (ComposableArrows.mk₀ X)) :
    (SSet.const (ComposableArrows.mk₀ (RootTuple.output (Operation.identity X r)) :
        (nerve (RootTuple (Operation.identity X r))) _⦋0⦌) : L ⟶ _) ≫
          nerveMap (RootTuple.operator (Operation.identity X r)) =
      (v ≫ toFamily ω β p _) ≫ correspondenceFamily.proj ω β p := by
  ext ⟨⟨n⟩⟩ x
  rfl

/-- **Sections over a tuple, read at the points over the identity of a position**, are the inverse
images of their values at this position. -/
theorem toFamily_rootReading {j : positionPoints ω (ComposableArrows.mk₀ X) r ⟶ K}
    (hj : j ≫ c = pullback.snd _ _ ≫ β) {f : Z ⟶ K} (hf : f ≫ c = b)
    (hP : underPoint P (Under.mk (𝟙 _)) ≫ j = f)
    {v : L ⟶ vertexSections ω β p (ComposableArrows.mk₀ X)}
    {N : L ⟶ (underlying (coCartesianSectionsProj p (c ▷ NFin.{w})) : SSet.{w})}
    (hN : v ≫ valueAt ω β p _ r = N ≫ positionSections p j hj) :
    pullback.lift _ _ (toFamily_condition v) ≫ rootReading p P =
      (N ≫ underlyingMap (sectionsPullback p f hf) (sectionsPullback_proj p f hf)) ≫
        constantFamily.ofSections b p := by
  let ρ := Operation.identity X r
  let σ₀ := ComposableArrows.mk₀ (RootTuple.output ρ)
  let t : Fin (RootTuple.output ρ).tuple.part.card :=
    Fin.cast (PartTuple.card_ofSet_singleton (F := π) r).symm 0
  have w : (SSet.const (σ₀ : (nerve (RootTuple ρ)) _⦋0⦌) :
      vertexSections ω β p (σ₀ ⋙ RootTuple.operator ρ) ⟶ _) ≫ nerveMap (RootTuple.operator ρ) =
        toFamily ω β p (σ₀ ⋙ RootTuple.operator ρ) ≫ correspondenceFamily.proj ω β p :=
    toFamily_condition (𝟙 _)
  have hv : pullback.lift _ _ (toFamily_condition v) = v ≫ pullback.lift _ _ w := pullback.hom_ext
    ((pullback.lift_fst _ _ _).trans ((Category.assoc _ _ _).trans ((congrArg (v ≫ ·)
      (pullback.lift_fst _ _ _)).trans (SSet.comp_const _ _))).symm)
    ((pullback.lift_snd _ _ _).trans ((Category.assoc _ _ _).trans (congrArg (v ≫ ·)
      (pullback.lift_snd _ _ _))).symm)
  refine (congrArg (· ≫ _) hv).trans ((Category.assoc _ _ _).trans ((congrArg (v ≫ ·)
    (restriction_toFamily (RootTuple.positions ρ) p (rootTuplePoints P)
      (rootTuplePoints_operation P) (rootTuplePoints_base P) σ₀ w).symm).trans
    ((Category.assoc _ _ _).symm.trans (toFamily_eq_ofSections (σ := σ₀ ⋙ RootTuple.part ρ) (t := t)
      (ComposableArrows.ext₀ (congrArg FinPtd.of (PartTuple.card_ofSet_singleton r))) ?_))))
  exact restriction_valueAt _ _ (toParts_spanPoints P t) hj hf hP hN

end Root

section Imaged

open DerivedGeometry LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (deRhamMap)

variable {k : Type u} [Field k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {C : Type (u + 1)} [Category.{u} C]
  {p : C ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
  {hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k} {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a))

/-- The points over the identity of a position lie over the algebras. -/
theorem fibreSpaceIso_inv_algebra (Y : O) (r : Fin (π.obj Y).card) :
    (fibreSpaceIso hlift hfac hc hW (Operation.identity Y r)).inv ≫ Prestack.dgPoints.algebra _ =
      operationPoints.base (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd _ _)
        (Operation.identity Y r) :=
  (Iso.inv_comp_eq _).2 (fibreSpaceIso_hom_base hlift hfac hc hW _).symm

variable [CharZero k]

/-- **Families of tuples of sheaves, read at one position**: the inverse images of the sheaves
there. -/
theorem toFamily_imagedReading {K : SSet.{u + 1}} {Y : O} {r : Fin (π.obj Y).card}
    (v : K ⟶ vertexSections (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd _ _)
      (moduleFamilyProj k) (ComposableArrows.mk₀ Y))
    {N : K ⟶ (Prestack.QCoh (operationFibre p hlift hfac (Operation.identity Y r)).deRham :
      SSet.{u + 1})}
    (hN : v ≫ valueAt _ _ _ _ r = N ≫ positionSections (ω := pullback.fst a (toAnimated k) ≫ ω)
      (β := pullback.snd _ _) (σ₀ := ComposableArrows.mk₀ Y) (r := r) (moduleFamilyProj k)
      (fibreSpaceIso hlift hfac hc hW (Operation.identity Y r)).inv
        (fibreSpaceIso_inv_algebra hc hW Y r)) :
    Limits.pullback.lift _ _ (toFamily_condition (r := r) v) ≫
        imagedReading (hlift := hlift) (hfac := hfac) (F := 𝟭 C) hc rfl (Operation.identity Y r) =
      N ≫ Prestack.underlyingPullback (deRhamMap
        ((imagedAlong (𝟙 _)).comp (forgetImages p hlift hfac _))) ≫
          constantFamily.ofSections _ _ := by
  let g := (imagedAlong (𝟙 (Operation.identity Y r))).comp (forgetImages p hlift hfac _)
  refine (toFamily_rootReading (imagedFamily (hlift := hlift) (hfac := hfac) (F := 𝟭 C) hc rfl _)
    (fibreSpaceIso_inv_algebra hc hW Y r) (f := Prestack.dgPointsMap (deRhamMap g))
    (Prestack.dgPointsMap_algebra _) ((Iso.comp_inv_eq _).2 ?_) hN).trans (Category.assoc _ _ _)
  refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  exact (pullback.lift_snd _ _ _).trans ((const_imagedFamily hc hW (𝟙 _)).trans
    (Category.assoc _ _ _).symm)

end Imaged

end SatakeTheory.MainEquivalence

end
