import Canon.Lemmas.MainEquivalence.Families.Proofs.ImagedLifts
import Canon.Lemmas.MainEquivalence.Families.Proofs.ImagedPullbacks
import Canon.Lemmas.MainEquivalence.Families.Proofs.MappedReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.SinglePositions
import Canon.Lemmas.MainEquivalence.Families.Proofs.UniversalTuples

/-!
# Families of tuples, read at one position of an operation

A family of tuples of sheaves is read at the objects over an operation that maps to the identity of
one position, with images under a functor.  If it is read at this identity as the inverse images of
a family of sheaves, then it is read at the operation as their inverse images along transport.

## Main definitions and results

* `SatakeTheory.MainEquivalence.mapHo_underlyingPullback_sheafValues`: inverse images of families of
  sheaves, by their values.
* `SatakeTheory.MainEquivalence.imagedTransport`: transport of the images of objects.
* `SatakeTheory.MainEquivalence.exists_read_iso_single`: readings at one position.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open InfinityCat.SegalFibration (mapHo mapHo_comp)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Values

variable {k : Type u} [Field k] [CharZero k] {T X Y Z : Prestack k}

/-- Single sheaves by their values. -/
theorem toSheafColours_sheafValues (Y : Prestack k) : toSheafColours Y ⋙ sheafValues Y =
    mapHo (constantFamily.ofSections (Prestack.dgPoints.algebra Y) (moduleFamilyProj k)) := by
  have h₁ : toSheafColours Y ⋙ sheafValues Y =
    mapHo (underlying (sheafTensor Y).proj).ι ⋙ mapHo (toValues Y) := rfl
  have h₂ := (mapHo_comp (underlying (sheafTensor Y).proj).ι (toValues Y)).symm
  exact h₁.trans (h₂.trans (congrArg mapHo (underlying_ι_toValues Y)))

/-- The values of inverse images of single sheaves. -/
theorem toSheafColours_colourPullback_sheafValues (f : X ⟶ Y) :
    toSheafColours Y ⋙ colourPullback f ⋙ sheafValues X =
      mapHo (constantFamily.ofSections (Prestack.dgPoints.algebra Y) (moduleFamilyProj k) ≫
        pullValues f) :=
  (congrArg (toSheafColours Y ⋙ ·) (sheafValues_pull f)).trans
    ((congrArg (· ⋙ mapHo (pullValues f)) (toSheafColours_sheafValues Y)).trans
      (mapHo_comp _ _).symm)

variable {K : SSet.{u + 1}} (N : K ⟶ (Prestack.QCoh Z : SSet.{u + 1}))

/-- The values of families of sheaves, along maps in turn. -/
theorem underlyingPullback_ofSections_pullValues (f : T ⟶ X) (g : X ⟶ Y) {h : Y ⟶ Z} {e : T ⟶ Z}
    (w : f ≫ g ≫ h = e) : ((N ≫ Prestack.underlyingPullback h ≫ constantFamily.ofSections
        (Prestack.dgPoints.algebra Y) (moduleFamilyProj k)) ≫ pullValues g) ≫ pullValues f =
      N ≫ constantFamily.ofSections (Prestack.dgPoints.algebra Z) (moduleFamilyProj k) ≫
        pullValues e := by
  have key {𝒞 : Type (u + 2)} [Category.{u + 1} 𝒞] {K Z V V₁ V₂ V₃ : 𝒞} {N : K ⟶ Z} {x : Z ⟶ V₁}
      {o : Z ⟶ V} {p₁ : V ⟶ V₁} {p₂ : V₁ ⟶ V₂} {p₃ : V₂ ⟶ V₃} {p : V ⟶ V₃} (hx : o ≫ p₁ = x)
      (hp : (p₁ ≫ p₂) ≫ p₃ = p) : ((N ≫ x) ≫ p₂) ≫ p₃ = N ≫ o ≫ p := by
    subst hx hp
    simp only [Category.assoc]
  exact key (ofSections_pullValues h) ((congrArg (· ≫ pullValues f)
    (pullValues_comp_pullValues g h)).trans ((pullValues_comp_pullValues f _).trans
      (congrArg pullValues w)))

/-- **Inverse images of families of sheaves**, in turn and by their values. -/
theorem mapHo_underlyingPullback_sheafValues (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z}
    (w : f ≫ g = h) : mapHo (N ≫ Prestack.underlyingPullback g) ⋙ toSheafColours Y ⋙
        colourPullback f ⋙ sheafValues X =
      mapHo N ⋙ toSheafColours Z ⋙ colourPullback h ⋙ sheafValues X := by
  subst w
  have key {𝒞 : Type (u + 2)} [Category.{u + 1} 𝒞] {K Z Y V V₁ V₂ : 𝒞} {N : K ⟶ Z} {i : Z ⟶ Y}
      {o : Z ⟶ V} {o' : Y ⟶ V₁} {p₁ : V ⟶ V₁} {p₂ : V₁ ⟶ V₂} {p : V ⟶ V₂} (h : o ≫ p₁ = i ≫ o')
      (h' : p₁ ≫ p₂ = p) : (N ≫ i) ≫ o' ≫ p₂ = N ≫ o ≫ p := by
    subst h'
    rw [Category.assoc, ← reassoc_of% h]
  refine (congrArg (mapHo _ ⋙ ·) (toSheafColours_colourPullback_sheafValues f)).trans
    (Eq.trans ?_ (congrArg (mapHo _ ⋙ ·) (toSheafColours_colourPullback_sheafValues _)).symm)
  exact (mapHo_comp _ _).symm.trans ((congrArg mapHo (key (ofSections_pullValues g)
    (pullValues_comp_pullValues f g))).trans (mapHo_comp _ _))

end Values

variable {k : Type u} {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {C Q : Type (u + 1)} [Category.{u} C] [Category.{u} Q]

section Readings

variable [CommRing k] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  {q : Q ⥤ Operation π × CommAlgCat.{u} k} {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {a : W ⟶ animatedAlgebras k} {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {F : Q ⥤ C} (hF : F ⋙ p = q) {ρ σ : Operation π} {K : SSet.{u + 1}}

/-- Families over one tuple, read at an operation. -/
theorem lift_homotopyReading {A : SSet.{u + 1}} {α : A ⟶ nerve O} (hα : IsCoCartesianFibration α)
    (m : A ⟶ correspondenceFamily (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd _ _)
      (moduleFamilyProj k)) (hm : m ≫ correspondenceFamily.proj _ _ _ = α) {g : K ⟶ A}
    {Y : RootTuple ρ} (h : ∀ {x y} (f : x ⟶ y), (indexFunctor α).IsHomLift
      ((RootTuple.operator ρ).map (𝟙 Y)) ((mapHo g).map f))
    (w : (SSet.const (ComposableArrows.mk₀ Y : (nerve (RootTuple ρ)) _⦋0⦌) : K ⟶ _) ≫
      nerveMap (RootTuple.operator ρ) = g ≫ α) :
    BaseChange.lift (RootTuple.operator ρ) _ ((Functor.const _).obj Y) (mapHo g) h ⋙
        homotopyReading (hlift := hlift) (hfac := hfac) hc hF hα m hm ρ =
      mapHo (pullback.lift (SSet.const (ComposableArrows.mk₀ Y)) (g ≫ m)
        (w.trans ((congrArg (g ≫ ·) hm.symm).trans (Category.assoc _ _ _).symm)) ≫
          imagedReading hc hF ρ) := by
  refine (congrArg (· ⋙ mapHo _) (comp_baseChangeHo (F' := mapHo (pullback.lift _ _ w)) _ hα ?_
    ?_)).trans ?_
  · exact ((SegalFibration.mapHo_comp_indexFunctor _ _).trans ((congrArg indexFunctor
      (pullback.lift_fst _ _ w)).trans (indexFunctor_const _))).symm
  · exact ((mapHo_comp _ _).symm.trans (congrArg mapHo (pullback.lift_snd _ _ w))).symm
  · refine (mapHo_comp _ _).symm.trans (congrArg mapHo ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (pullback.hom_ext ?_ ?_))))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((pullback.lift_fst _ _ w).trans (pullback.lift_fst _ _ _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((pullback.lift_snd_assoc _ _ w _).trans (pullback.lift_snd _ _ _).symm))

/-- Families over one tuple, read at an operation that maps to another one. -/
theorem lift_imagedReading_along (u : ρ ⟶ σ) {Y : RootTuple σ} {Y' : RootTuple ρ}
    (e : (RootTuple.along u).obj Y = Y') {x : K ⟶ correspondenceFamily
      (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd _ _) (moduleFamilyProj k)} (w) (w') :
    pullback.lift (SSet.const (ComposableArrows.mk₀ Y' : (nerve (RootTuple ρ)) _⦋0⦌)) x w ≫
        imagedReading (hlift := hlift) (hfac := hfac) hc hF ρ =
      (pullback.lift (SSet.const (ComposableArrows.mk₀ Y : (nerve (RootTuple σ)) _⦋0⦌)) x w' ≫
        imagedReading (hlift := hlift) (hfac := hfac) hc hF σ) ≫ constantFamily.pullback _ _
          (Prestack.dgPointsMap (deRhamMap (imagedAlong u))) (Prestack.dgPointsMap_algebra _) := by
  subst e
  refine Eq.trans ?_ ((congrArg (pullback.lift _ _ w' ≫ ·) (imagedReading_along hc hF u)).trans
    (Category.assoc _ _ _).symm)
  refine (congrArg (· ≫ _) (pullback.hom_ext ?_ ?_)).trans (Category.assoc _ _ _)
  · refine (pullback.lift_fst _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        (pullback.lift_fst_assoc _ _ _ _))).symm)
    exact ((SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))).symm
  · exact (pullback.lift_snd _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (pullback.lift_snd _ _ _))).symm

end Readings

variable [Field k] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {hlift' : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
  {hfac' : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g}
  {F : Q ⥤ C} (hF : F ⋙ p = q) {ρ σ : Operation π}

variable (hlift hfac hlift' hfac') in
/-- **Transport of the images** of objects under a functor. -/
@[reducible] def imagedTransport (u : ρ ⟶ σ) : (imagedPrestack q hlift hfac ρ).toBasedCategory ⥤ᵇ
    (operationFibre p hlift' hfac' σ).toBasedCategory :=
  (imagedMap (hlift := hlift) (hfac := hfac) (hlift' := hlift') (hfac' := hfac') hF ρ).comp
    ((forgetImages p hlift' hfac' ρ).comp (operationTransport p hlift' hfac' u))

/-- These are the images of the chosen images. -/
theorem nonempty_imagedTransport_hom (u : ρ ⟶ σ) :
    Nonempty (imagedTransport hlift hfac hlift' hfac' hF u ⟶ (imagedAlong u).comp
      ((imagedMap hF σ).comp ((imagedAlong (𝟙 σ)).comp (forgetImages p hlift' hfac' σ)))) := by
  let A := imagedMap (hlift := hlift) (hfac := hfac) (hlift' := hlift') (hfac' := hfac') hF ρ
  let B := (imagedAlong (hlift := hlift) (hfac := hfac) u).comp
    (imagedMap (hlift' := hlift') (hfac' := hfac') hF σ)
  have e : B = A.comp (imagedAlong u) := imagedAlong_imagedMap hF ρ u
  have h₁ := BasedCategory.whiskerLeft A (_root_.MainEquivalence.imagedArrows (p := p)
    (hlift := hlift') (hfac := hfac') u).toTransport
  have h₂ := BasedCategory.whiskerLeft B (BasedCategory.whiskerRight
    (toImagedAlong (hlift := hlift') (hfac := hfac') σ) (forgetImages p hlift' hfac' σ))
  exact ⟨h₁ ≫ eqToHom (congrArg (BasedFunctor.comp · (forgetImages p hlift' hfac' σ)) e.symm) ≫ h₂⟩

variable [CharZero k] {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  {A : SSet.{u + 1}} {α : A ⟶ nerve O} (hα : IsCoCartesianFibration α)
  (m : A ⟶ correspondenceFamily (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd _ _)
    (moduleFamilyProj k)) (hm : m ≫ correspondenceFamily.proj _ _ _ = α)

/-- **Families of tuples of sheaves, read at one position** of an operation. -/
theorem exists_read_iso_single {Y : O} {r : Fin (π.obj Y).card} (u : ρ ⟶ Operation.identity Y r)
    {K : SSet.{u + 1}} {g : K ⟶ A} {x : K ⟶ correspondenceFamily
      (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd _ _) (moduleFamilyProj k)} (hg : g ≫ m = x)
    {N : K ⟶ (Prestack.QCoh (operationFibre p hlift' hfac' (Operation.identity Y r)).deRham :
      SSet.{u + 1})}
    {w : (SSet.const (ComposableArrows.mk₀ (RootTuple.output (Operation.identity Y r)) :
        (nerve (RootTuple (Operation.identity Y r))) _⦋0⦌) : K ⟶ _) ≫
          nerveMap (RootTuple.operator (Operation.identity Y r)) =
      x ≫ correspondenceFamily.proj (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd _ _)
        (moduleFamilyProj k)}
    (hN : pullback.lift _ _ w ≫ imagedReading (hlift := hlift') (hfac := hfac') (F := 𝟭 C) hc rfl
        (Operation.identity Y r) =
      N ≫ Prestack.underlyingPullback (deRhamMap ((imagedAlong (𝟙 _)).comp
        (forgetImages p hlift' hfac' _))) ≫ constantFamily.ofSections _ _)
    (h : ∀ {x y} (f : x ⟶ y), (indexFunctor α).IsHomLift
      ((RootTuple.operator ρ).map (𝟙 (RootTuple.single u))) ((mapHo g).map f)) :
    ∃ η : BaseChange.lift (RootTuple.operator ρ) _ ((Functor.const _).obj (RootTuple.single u))
          (mapHo g) h ⋙
        (ImagedReadings.ofFamily (hlift := hlift) (hfac := hfac) hc hF hα m hm).read ρ ≅
        mapHo N ⋙ toSheafColours _ ⋙
          colourPullback (deRhamMap (imagedTransport hlift hfac hlift' hfac' hF u)) ⋙ sheafValues _,
      ∀ A, (imagedIndex hlift hfac ρ).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) (η.hom.app A) := by
  subst hg
  have w' : (SSet.const (ComposableArrows.mk₀ (RootTuple.single u) : (nerve (RootTuple ρ)) _⦋0⦌) :
      K ⟶ _) ≫ nerveMap (RootTuple.operator ρ) = g ≫ α :=
    ((SSet.const_comp _ _).trans ((congrArg SSet.const (ComposableArrows.ext₀ rfl)).trans
      (SSet.const_comp _ _).symm)).trans (w.trans ((Category.assoc _ _ _).trans
        (congrArg (g ≫ ·) hm)))
  have e₁ := lift_homotopyReading (hlift := hlift) (hfac := hfac) hc hF hα m hm h w'
  have e₀ : (RootTuple.along u).obj (RootTuple.output (Operation.identity Y r)) =
    RootTuple.single u := congrArg RootTuple.single (Category.comp_id u)
  have e₂ := lift_imagedReading_along (hlift := hlift) (hfac := hfac) hc hF u (x := g ≫ m) e₀
    (w'.trans ((congrArg (g ≫ ·) hm.symm).trans (Category.assoc _ _ _).symm)) w
  have e₃ := (congrArg (pullback.lift _ _ w ≫ ·) (imagedReading_imagedMap (hlift := hlift)
    (hfac := hfac) (hlift' := hlift') (hfac' := hfac') hc hF (Operation.identity Y r)).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hN))
  have e₄ := (e₂.trans (congrArg (· ≫ _) e₃)).trans (underlyingPullback_ofSections_pullValues N _ _
    ((congrArg (_ ≫ ·) (deRhamMap_comp_eq _ _)).trans (deRhamMap_comp_eq _ _)))
  have e₅ := (e₁.trans (congrArg mapHo e₄)).trans ((mapHo_comp N _).trans
    (congrArg (mapHo N ⋙ ·) (toSheafColours_colourPullback_sheafValues _).symm))
  obtain ⟨t⟩ := nonempty_imagedTransport_hom (hlift := hlift) (hfac := hfac) (hlift' := hlift')
    (hfac' := hfac') hF u
  obtain ⟨j⟩ := nonempty_colourPullback_iso t
  refine ⟨eqToIso e₅ ≪≫ Functor.isoWhiskerLeft (mapHo N ⋙ toSheafColours _)
    (Functor.isoWhiskerRight j.symm (sheafValues _)), fun A => ?_⟩
  let f := j.symm.hom.app ((toSheafColours _).obj ((mapHo N).obj A))
  have e₆ := (IsHomLift.comp_eqToHom_lift_iff (valuePositions _) (𝟙 (FinPtd.of.{u + 1} 1))
    ((valueColours _).map f).1 (Functor.congr_obj e₅ A)).2 ((valueColours _).map f).2
  exact (congrArg (fun t => (imagedIndex hlift hfac ρ).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1))
    (t ≫ (sheafValues _).map f)) (eqToHom_app e₅ A)).mpr e₆

end SatakeTheory.MainEquivalence

end
