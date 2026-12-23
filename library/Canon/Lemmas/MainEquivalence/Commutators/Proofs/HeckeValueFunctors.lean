import Canon.Lemmas.MainEquivalence.Commutators.ModuleFamilies
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.HeckeCommutators
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.HeckeModules
import Canon.Lemmas.MainEquivalence.Commutators.ValueFunctors
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColourProducts

/-!
# Values of Hecke colours as functors

Hecke colours act on a half-twisted crystal on the stack of bundles.  On homotopy categories the
values are a functor of the colours, and they are values of colours on a module.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.MainEquivalence.exists_heckeActions`: natural values of Hecke colours.
* `SatakeTheory.MainEquivalence.IsHeckeValue.exists_valueFunctor`: **the values on a half-twisted
  crystal** are a functor of the Hecke colours.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Simplicial SSet DerivedGeometry ClassicalLanglands
  InfinityCat LanglandsStatement LanglandsTheory LanglandsSpectral SatakeTheory.ModuleFibre
  MonoidalCategory CartesianMonoidalCategory SatakeTheory.CoarseFunctor
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open LanglandsTheory.RanTuples (wholeObj Labels)
open LanglandsStatement.HeckeActionOperad (moduleObject)

noncomputable section

namespace SatakeTheory.MainEquivalence

section

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- Modules over the sources of a Satake map, as modules. -/
theorem mapHo_plainSource {K : SSet.{u + 1}} {B : PlainOperator.{u + 1}} (f : K ⟶ (fibre
      (plainProj (satakeFamily.proj hχ S)) (nerveEquiv.symm B) : SSet.{u + 1})) :
    mapHo (((f ≫ (plainFibreIso (satakeFamily.proj hχ S) B).hom ≫ forgetSource hχ S B.operator) ≫
        (plainFibreIso (globalAutomorphicFamily.proj χ hχ) B).inv) ≫ (fibre _ _).ι) =
      mapHo (f ≫ (fibre _ _).ι) ⋙ mapHo (plainSource hχ S) := by
  have e₂ : (plainFibreIso (globalAutomorphicFamily.proj χ hχ) B).inv ≫ (fibre _ _).ι ≫
      pullback.fst _ _ = (fibre _ _).ι := by
    rw [← plainFibreIso_hom_ι, Iso.inv_hom_id_assoc]
  rw [← mapHo_comp]
  refine congrArg mapHo (pullback.hom_ext ?_ ?_)
  · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      Category.assoc, e₂, plainSource, pullback.lift_fst, forgetSource_ι, plainFibreIso_hom_ι_assoc]
  · have h₁ : (fibre (plainProj (satakeFamily.proj hχ S)) (nerveEquiv.symm B)).ι ≫
        plainProj (satakeFamily.proj hχ S) = SSet.const (nerveEquiv.symm B) := fibre_ι_comp _ _
    have h₂ : (fibre (plainProj (globalAutomorphicFamily.proj χ hχ)) (nerveEquiv.symm B)).ι ≫
        plainProj (globalAutomorphicFamily.proj χ hχ) = SSet.const (nerveEquiv.symm B) :=
      fibre_ι_comp _ _
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      Category.assoc, plainSource, pullback.lift_snd, h₁, h₂]
    rfl

variable (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))

include hG hL hA

/-- **Values of Hecke colours on modules without labels**, on homotopy categories. -/
theorem exists_heckeActions {K : SSet.{u + 1}} [Quasicategory K] {n : ℕ}
    {c : K ⟶ (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (wholeObj.{u} n)) :
      SSet.{u + 1})}
    {m : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (moduleObject (n + 1))) : SSet)}
    {m₀ : K ⟶ (fibre (plainProj (satakeFamily.proj hχ S))
      (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{u + 1})}
    {a : K ⟶ (fibre (plainProj (satakeFamily.proj hχ S))
      (nerveEquiv.symm (PlainOperator.moduleObject (n + 1))) : SSet.{u + 1})}
    (h : ModuleFibre.IsAction χ hχ id c m (a ≫ (plainFibreIso _ _).hom ≫ forgetSource hχ S _))
    (hm : Carries (globalAutomorphicFamily.proj χ hχ) (relabelModule _ Fin.elim0)
      (m₀ ≫ (plainFibreIso _ (PlainOperator.moduleObject 0)).hom ≫ forgetSource hχ S _) m)
    {C N M} (hC : mapHo (c ≫ (fibre _ _).ι) = C) (hN : mapHo (m₀ ≫ (fibre _ _).ι) = N)
    (hM : mapHo (a ≫ (fibre _ _).ι) = M) :
    ∃ E : ∀ x, ModuleAction (indexFunctor (automorphicFamily.proj k H X))
        (indexFunctor (plainProj (globalAutomorphicFamily.proj χ hχ)))
        (mapHo (pullback.fst _ _ ≫ globalAutomorphicFamily.keepColours χ hχ))
        (id : Fin (n + 1) → Fin (n + 1)) Fin.elim0 (C.obj x)
          ((mapHo (plainSource hχ S)).obj (N.obj x)) ((mapHo (plainSource hχ S)).obj (M.obj x)),
      ∀ {x y} (f : x ⟶ y), (E x).IsMap (E y) (C.map f) ((mapHo (plainSource hχ S)).map (N.map f))
        ((mapHo (plainSource hχ S)).map (M.map f)) := by
  subst hC hN hM
  obtain ⟨g, hg⟩ := exists_isColoured hG hL hA c
    (m₀ ≫ (plainFibreIso _ (PlainOperator.moduleObject 0)).hom ≫ forgetSource hχ S _)
  have hq : IsCoCartesianFibration (plainProj (globalAutomorphicFamily.proj χ hχ)) :=
    .of_isPullback (.of_hasPullback _ _) hA
  have hr := isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA
  let B : PlainOperator.{u + 1} := ⟨wholeObj.{u} n, 0⟩
  have h₁ := exists_moduleActions (g := g ≫ (plainFibreIso _ B).inv) hq.1 hr.1
    (c' := (plainFibreIso _ B).hom ≫ coloursAt (globalAutomorphicFamily.keepColours_proj χ hχ) _)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (coloursAt_ι _ _)).trans
      (plainFibreIso_hom_ι_assoc _ _ _)))
    ((congrArg (AreNaturallyEquivalent · _) ((Category.assoc _ _ _).trans
      (congrArg (g ≫ ·) (Iso.inv_hom_id_assoc _ _)))).mpr hg.1)
    (Carries.comp_plainFibreIso_inv hA (f := PlainOperator.toModule B) hg.2)
    (Carries.comp_plainFibreIso_inv hA (f := actAt id Fin.elim0) (by
      have := h.carries_heckeMap hG hL hA hg hm
      rw [← relabelModule_comp_colourAction] at this
      exact this))
  have key {𝒜 𝒳 𝒴 : Type (u + 1)} [Category.{u + 1} 𝒜] [Category.{u + 1} 𝒳] [Category.{u + 1} 𝒴]
      {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {P' : 𝒴 ⥤ PlainOperator.{u + 1}} {c : 𝒴 ⥤ 𝒳} {C : 𝒜 ⥤ 𝒳}
      {N N' M M' : 𝒜 ⥤ 𝒴} (hN : N = N') (hM : M = M')
      (h : ∃ E : ∀ x, ModuleAction P P' c (id : Fin (n + 1) → Fin (n + 1)) Fin.elim0 (C.obj x)
        (N.obj x) (M.obj x), ∀ {x y} (f : x ⟶ y), (E x).IsMap (E y) (C.map f) (N.map f) (M.map f)) :
      ∃ E : ∀ x, ModuleAction P P' c (id : Fin (n + 1) → Fin (n + 1)) Fin.elim0 (C.obj x)
        (N'.obj x) (M'.obj x), ∀ {x y} (f : x ⟶ y), (E x).IsMap (E y) (C.map f) (N'.map f)
          (M'.map f) := by
    subst hN hM
    exact h
  exact key (mapHo_plainSource m₀) (mapHo_plainSource a) h₁

end

private theorem carries_comp {E K A M N : SSet.{u + 1}} {q : E ⟶ nerve HeckeActionOperad.{u + 1}}
    {s t : HeckeActionOperad.{u + 1}} {f : s ⟶ t} {i : A ⟶ M} {j : A ⟶ N}
    {a : M ⟶ (fibre q (nerveEquiv.symm s) : SSet)} {b : N ⟶ (fibre q (nerveEquiv.symm t) : SSet)}
    (h : Carries q f (i ≫ a) (j ≫ b)) {p : K ⟶ A} {p' : K ⟶ M} (hp : p ≫ i = p') :
    Carries q f (p' ≫ a) ((p ≫ j) ≫ b) := by
  subst hp
  exact (congrArg₂ (Carries q f) (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm).mp
    (h.precomp p)

/-- The functor of a constant map followed by another one. -/
theorem mapHo_const_comp {K A B : SSet.{u}} (y : A _⦋0⦌) (f : A ⟶ B) :
    mapHo (SSet.const (X := K) y ≫ f) =
      (Functor.const _).obj ((mapHo f).obj (Truncated.HomotopyCategory.mk y)) :=
  (mapHo_comp _ _).trans ((congrArg (· ⋙ mapHo f) (mapHomotopyCategory_const y)).trans
    (const_obj_comp _ _))

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ χ' : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {hχ' : IsDetRatio χ'}
  {hC : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hG : HopfAlgebra.IsReductive k H)
  (hC' : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ' hχ'))

include hC' hL hA

/-- The values of Hecke colours on one module as a functor. -/
theorem exists_valueFunctor {n : ℕ} {m : heckeColours k H X n ⟶ (fibre
      (globalAutomorphicFamily.proj χ' hχ') (nerveEquiv.symm (moduleObject (n + 1))) : SSet)}
    {y : (fibre (plainProj (satakeFamily.proj hχ' S))
      (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{u + 1}) _⦋0⦌}
    {a : heckeColours k H X n ⟶ (fibre (plainProj (satakeFamily.proj hχ' S))
      (nerveEquiv.symm (PlainOperator.moduleObject (n + 1))) : SSet.{u + 1})}
    (h : ModuleFibre.IsAction χ' hχ' id (𝟙 (heckeColours k H X n)) m
      (a ≫ (plainFibreIso _ _).hom ≫ forgetSource hχ' S _))
    (hm : Carries (globalAutomorphicFamily.proj χ' hχ') (relabelModule _ Fin.elim0)
      (SSet.const (X := heckeColours k H X n) y ≫
        (plainFibreIso _ (PlainOperator.moduleObject 0)).hom ≫ forgetSource hχ' S _) m) :
    ∃ Y : ValueFunctor (indexFunctor (plainProj (satakeFamily.proj hχ' S)))
      (indexFunctor (automorphicFamily.proj k H X))
      (indexFunctor (plainProj (globalAutomorphicFamily.proj χ' hχ')))
      (mapHo (pullback.fst _ _ ≫ globalAutomorphicFamily.keepColours χ' hχ'))
      (mapHo (plainSource hχ' S)) ((mapHo (fibre _ _).ι).obj (Truncated.HomotopyCategory.mk y))
      (hoToFiber X hG n), Y.value = mapHo (a ≫ (fibre _ _).ι) := by
  have := (isCoCartesianFibration_automorphicFamily X hG).1
  have : Quasicategory (heckeColours k H X n) :=
    quasicategory_fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (wholeObj.{u} n))
  obtain ⟨E, hE⟩ := exists_heckeActions hC' hL hA h hm
    (congrArg mapHo (Category.id_comp _)) (mapHo_const_comp y (fibre _ _).ι) rfl
  refine ⟨⟨mapHo (a ≫ (fibre _ _).ι), fun f => ?_, E, fun {B B'} f => ?_⟩, rfl⟩
  · have key {G} (hG : mapHo a ⋙ mapHo (fibre _ _).ι = G) :
        (indexFunctor (plainProj (satakeFamily.proj hχ' S))).IsHomLift
          (𝟙 (PlainOperator.moduleObject (n + 1))) (G.map f) := by
      subst hG
      exact ((fibreToFiber (plainProj (satakeFamily.proj hχ' S)) (nerveEquiv.symm
        (PlainOperator.moduleObject (n + 1)))).map ((mapHo a).map f)).2
    exact key (mapHo_comp _ _).symm
  · exact (congrArg ((E B).IsMap (E B') _ · _)
      ((mapHo (plainSource hχ' S)).map_id _)).mp (hE f)

/-- **The values of Hecke colours on a half-twisted crystal** as a functor. -/
theorem IsHeckeValue.exists_valueFunctor {n : ℕ}
    {a : heckeColours k H X n ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} n))} (ha : IsHeckeValue hC a)
    {D : (halfTwistedProd L (pointsStack X (Labels.{u} n)) : SSet.{u + 1}) ⟶
      fibre (plainProj (satakeFamily.proj hχ' S))
        (nerveEquiv.symm (PlainOperator.moduleObject (n + 1)))}
    (hD : ∀ {K : SSet.{u + 1}} {V : K ⟶ _} {N N' : K ⟶ _},
      ModuleFibre.IsAction χ hχ id V (N ≫ crystalsToFibre hC (n + 1))
          (N' ≫ crystalsToFibre hC (n + 1)) →
        ModuleFibre.IsAction χ' hχ' id V
          (N ≫ D ≫ (plainFibreIso _ (PlainOperator.moduleObject (n + 1))).hom ≫
            forgetSource hχ' S _)
          (N' ≫ D ≫ (plainFibreIso _ (PlainOperator.moduleObject (n + 1))).hom ≫
            forgetSource hχ' S _))
    {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ' S))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    (hi : Carries (globalAutomorphicFamily.proj χ' hχ') (relabelModule _ Fin.elim0)
      (i ≫ (plainFibreIso _ (PlainOperator.moduleObject 0)).hom ≫ forgetSource hχ' S _)
      (halfTwistedFst L _ ≫ D ≫ (plainFibreIso _ (PlainOperator.moduleObject (n + 1))).hom ≫
        forgetSource hχ' S _))
    (F : HoHalfTwisted L) :
    ∃ Y : ValueFunctor (indexFunctor (plainProj (satakeFamily.proj hχ' S)))
      (indexFunctor (automorphicFamily.proj k H X))
      (indexFunctor (plainProj (globalAutomorphicFamily.proj χ' hχ')))
      (mapHo (pullback.fst _ _ ≫ globalAutomorphicFamily.keepColours χ' hχ'))
      (mapHo (plainSource hχ' S)) ((mapHo (i ≫ (fibre _ _).ι)).obj F) (hoToFiber X hG n),
      Y.value = (hoHeckeValue hG a).flip.obj F ⋙ mapHo (D ≫ (fibre _ _).ι) := by
  obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective F
  have h₁ := (congrArg (ModuleFibre.IsAction χ' hχ' id _ _) (Category.assoc _ D
    ((plainFibreIso _ (PlainOperator.moduleObject (n + 1))).hom ≫ forgetSource hχ' S _)).symm).mp
      (hD (ha.isAction (lift (𝟙 _) (SSet.const y)) (lift_fst _ _) (lift_snd _ _)))
  obtain ⟨Y, hY⟩ := MainEquivalence.exists_valueFunctor hG hC' hL hA h₁
    (carries_comp hi (const_comp (X := heckeColours k H X n) y i))
  exact ⟨Y, hY.trans ((congrArg mapHo (Category.assoc _ D _)).trans ((mapHo_comp _ _).trans
    (congrArg (· ⋙ mapHo (D ≫ (fibre _ _).ι)) (StableHomotopy.map₂_flip_obj a y).symm)))⟩

end SatakeTheory.MainEquivalence

end
