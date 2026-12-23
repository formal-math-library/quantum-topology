import Canon.Lemmas.MainEquivalence.Families.Proofs.AlongReadings
import Canon.Lemmas.MainEquivalence.Families.Proofs.ComposedImages
import Canon.Lemmas.MainEquivalence.Families.Proofs.FamilyParts
import Canon.Lemmas.MainEquivalence.Families.Proofs.ImagedEquivalences
import Canon.Lemmas.MainEquivalence.Families.Proofs.ImagedPushes
import Canon.Lemmas.MainEquivalence.Families.Proofs.ImagedSquares
import Canon.Lemmas.MainEquivalence.Families.Proofs.SinglePositions
import Canon.Lemmas.SatakeTheory.GivenTransport.PullbackEquivalence

/-!
# Universal readings and squares of operations

An arrow with a universal reading at an operation is also read at the operations that map to it.
Such a reading is universal along the opposite side of a square of operations over which the objects
that are read are a fibre product.  The same holds at objects that a functor carries to these, if
the objects over the two corners correspond.

## Main results

* `SatakeTheory.MainEquivalence.ImagedReadings.ReadsUniversally.along`
* `SatakeTheory.MainEquivalence.ImagedReadings.ReadsUniversallyAlong.map`
* `SatakeTheory.MainEquivalence.readsUniversallyAlong_ofFamily`: readings of families.
-/

universe u w

open CategoryTheory Limits SSet InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory
  SatakeTheory.CoarseFunctor LanglandsTheory.Sections _root_.MainEquivalence
open CategoryTheory.Functor (BaseChange)
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberInclusion_comp_eq
  isWeakEquivalence_fibre_deRhamMap)
open InfinityCat.Operators (isOperatorCategory_homotopyIndex ofSymMon)

noncomputable section

namespace SatakeTheory.MainEquivalence

namespace RootTuple

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {ρ : Operation π}

theorem mk_eq {t : PartTuple π} {f f' : ρ.src ⟶ t.whole} {g g' : t.whole ⟶ ρ.tgt} (hf : f = f')
    (hg : g = g') (h₁ h₂ h₁' h₂') : (⟨t, f, g, h₁, h₂⟩ : RootTuple ρ) = ⟨t, f', g', h₁', h₂'⟩ := by
  subst hf hg
  rfl

end RootTuple

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {ρ σ κ : Operation π} {u : ρ ⟶ σ} {x : ρ ⟶ κ} {y : σ ⟶ Operation.identity κ.tgt κ.root}

/-- **Universal readings restrict along squares of operations** over which the objects are a fibre
product. -/
theorem ImagedReadings.ReadsUniversally.along {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ O}
    {R : ImagedReadings hlift hfac P} (hsq : x ≫ toOutput κ.hom κ.root = u ≫ y)
    (hx : Hecke.IsObjectPullback q u x (toOutput κ.hom κ.root) y)
    (hb : Prestack.IsUniversallyLeftAdjointable
      (deRhamMap (operationTransport q hlift hfac (toOutput κ.hom κ.root))))
    {v w : 𝒴} {φ : v ⟶ w} (hφ : P.IsHomLift κ.hom φ) (hu : R.ReadsUniversally κ φ)
    (f : (RootTuple.along x).obj (RootTuple.inputs κ) ⟶ (RootTuple.along u).obj (.single y)) :
    R.ReadsUniversallyAlong u f φ := by
  intro hv hw h
  have hsq' : (imagedAlong (p := q) (hlift := hlift) (hfac := hfac) x).comp
      (imagedAlong (toOutput κ.hom κ.root)) = (imagedAlong u).comp (imagedAlong y) :=
    (imagedAlong_comp x _).symm.trans ((congrArg imagedAlong hsq).trans (imagedAlong_comp u y))
  let f₀ : (⟨RootTuple.inputs κ, v, hv⟩ : BaseChange (RootTuple.operator κ) P) ⟶
    ⟨RootTuple.output κ, w, hw⟩ := ⟨RootTuple.operation κ, φ, hφ⟩
  let t₀ := (R.read κ).map f₀ ≫ eqToHom (R.read_output κ hw)
  have hx' : (R.read ρ).obj ⟨(RootTuple.along x).obj (RootTuple.inputs κ), v, hv⟩ =
      (pullImaged x).obj ((R.read κ).obj ⟨RootTuple.inputs κ, v, hv⟩) :=
    Functor.congr_obj (R.moveBase_read x) ⟨RootTuple.inputs κ, v, hv⟩
  have hy' : (R.read σ).obj ⟨RootTuple.single y, w, hw⟩ = (pullImaged y).obj
      ((R.read (Operation.identity κ.tgt κ.root)).obj ⟨RootTuple.output _, w, hw⟩) := by
    have key : ∀ {Y Y' : RootTuple σ} (_ : Y = Y') (h : P.obj w = Y.tuple.whole)
        (h' : P.obj w = Y'.tuple.whole),
        (R.read σ).obj ⟨Y, w, h⟩ = (R.read σ).obj ⟨Y', w, h'⟩ := by
      rintro _ _ rfl _ _
      rfl
    have hy : RootTuple.single y = (RootTuple.along y).obj (RootTuple.output _) :=
      RootTuple.mk_eq (Category.comp_id y.pre).symm (Category.id_comp y.post).symm _ _ _ _
    exact (key hy hw hw).trans
      (Functor.congr_obj (R.moveBase_read y) ⟨RootTuple.output _, w, hw⟩)
  have hf : (RootTuple.part ρ).map f = (RootTuple.part κ).map (RootTuple.operation κ) :=
    congrArg PartTuple.Hom.part (PartTuple.hom_ext
      ((@IsHomLift.fac _ _ _ _ P _ _ _ _ _ _ h).trans (IsHomLift.fac P κ.hom φ).symm))
  have ht' : (R.read ρ).map (⟨f, φ, h⟩ : (⟨_, v, hv⟩ : BaseChange _ P) ⟶ ⟨_, w, hw⟩) ≫
      eqToHom (Functor.congr_obj (R.moveBase_read u) ⟨RootTuple.single y, w, hw⟩) ≍
        (pullImaged x).map t₀ := by
    have key : ∀ {Y : RootTuple ρ} (_ : (RootTuple.along x).obj (RootTuple.output κ) = Y)
        (f' : (RootTuple.along x).obj (RootTuple.inputs κ) ⟶ Y) (hw' : P.obj w = Y.tuple.whole)
        (h' : P.IsHomLift ((RootTuple.operator ρ).map f') φ),
        (R.read ρ).map (⟨f', φ, h'⟩ : (⟨_, v, hv⟩ : BaseChange _ P) ⟶ ⟨Y, w, hw'⟩) ≍
          (pullImaged x).map ((R.read κ).map f₀) := by
      rintro _ rfl f' hw' h'
      obtain rfl : f' = (RootTuple.along x).map (RootTuple.operation κ) :=
        RootTuple.hom_ext ((IsHomLift.fac P _ φ).trans (IsHomLift.fac P κ.hom φ).symm)
      exact Functor.hcongr_hom (R.moveBase_read x) f₀
    have hy : (RootTuple.along x).obj (RootTuple.output κ) = (RootTuple.along u).obj (.single y) :=
      RootTuple.mk_eq (congrArg Operation.Hom.pre hsq) (congrArg Operation.Hom.post hsq) _ _ _ _
    refine (CategoryTheory.comp_eqToHom_heq _ _).trans ((key hy f hw h).trans ?_)
    rw [Functor.map_comp, eqToHom_map]
    exact (CategoryTheory.comp_eqToHom_heq _ _).symm
  have hφ' : (valuePositions _).IsHomLift ((RootTuple.part κ).map (RootTuple.operation κ)) t₀ :=
    (IsHomLift.eqToHom_comp_lift_iff _ _ _ _).2 (isHomLift_of_comp_eq (R.read_index κ) f₀)
  have e := RootTuple.part_output κ
  have key := Hecke.isUniversalOver_comp_eqToHom e.symm (isUniversalOver_of_strictEquivalence hsq'
    (isEquivalence_fibre_imagedSquare hsq hx hsq') (isUniversallyLeftAdjointable_imagedAlong _ hb)
    (φ := (RootTuple.part κ).map (RootTuple.operation κ) ≫ eqToHom e)
    (Hecke.isHomLift_comp_eqToHom hφ' e) (Hecke.isUniversalOver_comp_eqToHom e (hu hv hw hφ)) hx'
    hy' ht')
  rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, ← hf] at key
  exact key

variable {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  {hlift' : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
  {hfac' : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g} {F : Q ⥤ C}

/-- **Inverse images to objects that a functor carries to others** are an equivalence if these
correspond over the reduced algebras. -/
theorem isEquivalence_restrictImaged_imagedMap (hF : F ⋙ p = q)
    (hρ : ∀ R : CommAlgCat.{u} k, IsReduced R → (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (Hecke.fibreFunctor F (𝟭 _) hF hlift hfac hlift' hfac' ρ)
        R)).IsEquivalence) :
    (restrictImaged (imagedMap (hlift := hlift) (hfac := hfac) (hlift' := hlift') (hfac' := hfac')
      hF ρ)).IsEquivalence :=
  isEquivalence_hoFunctor_map (isEquivalence_pullValues (isWeakEquivalence_fibre_deRhamMap _
    fun R hR => (isPointEquivalence_forgetImages p hlift' hfac' ρ).isEquivalence_fibre_of_comp_hom
      (imagedMapForget hF ρ) (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _
        ((isPointEquivalence_forgetImages q hlift hfac ρ).isEquivalence_fibre R) (hρ R hR))))

variable {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (CartesianMonoidalCategory.lift ω a)
    (CartesianMonoidalCategory.lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (MonoidalCategory.whiskerLeft (nerve (Operation π)) (animatedAlgebras.reducedPiZero k)))
  (hF : F ⋙ p = q) {A : SSet.{u + 1}} {α : A ⟶ nerve O} (hα : IsCoCartesianFibration α)
  (m : A ⟶ correspondenceFamily (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd _ _)
    (moduleFamilyProj k)) (hm : m ≫ correspondenceFamily.proj _ _ _ = α)
  {v w : ((truncation 2).obj A).HomotopyCategory} {φ : v ⟶ w}

/-- **Universal readings along a map of operations** of a family, at objects that a functor carries
to others. -/
theorem ImagedReadings.ReadsUniversallyAlong.map {Y : RootTuple ρ} {Y' : RootTuple σ}
    {f : Y ⟶ (RootTuple.along u).obj Y'}
    (hu : (ImagedReadings.ofFamily (hlift := hlift') (hfac := hfac') (F := 𝟭 C) hc rfl hα m
      hm).ReadsUniversallyAlong u f φ)
    (hρ : ∀ R : CommAlgCat.{u} k, IsReduced R → (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (Hecke.fibreFunctor F (𝟭 _) hF hlift hfac hlift' hfac' ρ)
        R)).IsEquivalence)
    (hσ : ∀ R : CommAlgCat.{u} k, IsReduced R → (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (Hecke.fibreFunctor F (𝟭 _) hF hlift hfac hlift' hfac' σ)
        R)).IsEquivalence) :
    (ImagedReadings.ofFamily (hlift := hlift) (hfac := hfac) hc hF hα m hm).ReadsUniversallyAlong u
      f φ := by
  intro hv hw h
  let R₀ : ImagedReadings hlift' hfac' (indexFunctor α) := .ofFamily (F := 𝟭 C) hc rfl hα m hm
  let R : ImagedReadings hlift hfac (indexFunctor α) := .ofFamily hc hF hα m hm
  let J (σ : Operation π) := restrictImaged (imagedMap (hlift := hlift) (hfac := hfac)
    (hlift' := hlift') (hfac' := hfac') hF σ)
  have e (σ : Operation π) : R₀.read σ ⋙ J σ = R.read σ :=
    homotopyReading_imagedMap (hlift := hlift) (hfac := hfac) (hlift' := hlift') (hfac' := hfac')
      hc hF σ hα m hm
  have h₁ : (J ρ).IsEquivalence := isEquivalence_restrictImaged_imagedMap hF hρ
  have h₂ : (J σ).IsEquivalence := isEquivalence_restrictImaged_imagedMap hF hσ
  have hJ : pullImaged u ⋙ J ρ = J σ ⋙ pullImaged u :=
    pullImaged_restrictImaged (imagedAlong_imagedMap hF ρ u).symm
  let g : (⟨Y, v, hv⟩ : BaseChange (RootTuple.operator ρ) (indexFunctor α)) ⟶
    ⟨(RootTuple.along u).obj Y', w, hw⟩ := ⟨f, φ, h⟩
  let θ := (R₀.read ρ).map g ≫ eqToHom (Functor.congr_obj (R₀.moveBase_read u) ⟨Y', w, hw⟩)
  have hx := (Functor.congr_obj (e ρ) ⟨Y, v, hv⟩).symm
  have key : ∀ {a b b'} (f : a ⟶ b) (h : b = b'), (J ρ).map (f ≫ eqToHom h) ≍ (J ρ).map f := by
    rintro _ _ _ _ rfl
    rw [eqToHom_refl, Category.comp_id]
  have hθ : (R.read ρ).map g ≫ eqToHom (Functor.congr_obj (R.moveBase_read u) ⟨Y', w, hw⟩) ≍
      (J ρ).map θ :=
    (CategoryTheory.comp_eqToHom_heq _ _).trans ((Functor.hcongr_hom (e ρ) g).symm.trans
      (key _ _).symm)
  exact isUniversalOver_of_iso_square
    (isOperatorCategory_homotopyIndex (valueTensor (imagedPrestack p hlift' hfac' σ).deRham))
    (J := J ρ) (F := J σ) (θ := θ) (θ₁ := eqToHom hx ≫ (J ρ).map θ)
    (ofSymMon (isSymmetricMonoidalFunctor_pullValues _)).over_eq
    (ofSymMon (isSymmetricMonoidalFunctor_pullValues _)).over_eq
    (ofSymMon (isSymmetricMonoidalFunctor_pullValues _)).over_eq rfl hJ.symm (Iso.refl _)
    (fun Z => ⟨rfl, CategoryTheory.Functor.map_id _ _⟩) (hu hv hw h) hx
    (Functor.congr_obj (e σ) ⟨Y', w, hw⟩).symm (CategoryTheory.eqToHom_comp_heq _ _)
    (hθ.trans ((CategoryTheory.eqToHom_comp_heq _ _).symm.trans
      (heq_of_eq (Category.comp_id _).symm)))

/-- **Universal readings of a family restrict along squares of operations** over which the objects
that are read are a fibre product. -/
theorem readsUniversallyAlong_ofFamily (hsq : x ≫ toOutput κ.hom κ.root = u ≫ y)
    (hx : Hecke.IsObjectPullback p u x (toOutput κ.hom κ.root) y)
    (hρ : ∀ R : CommAlgCat.{u} k, IsReduced R → (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (Hecke.fibreFunctor F (𝟭 _) hF hlift hfac hlift' hfac' ρ)
        R)).IsEquivalence)
    (hσ : ∀ R : CommAlgCat.{u} k, IsReduced R → (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (Hecke.fibreFunctor F (𝟭 _) hF hlift hfac hlift' hfac' σ)
        R)).IsEquivalence)
    (hb : Prestack.IsUniversallyLeftAdjointable
      (deRhamMap (operationTransport p hlift' hfac' (toOutput κ.hom κ.root))))
    (hφ : (indexFunctor α).IsHomLift κ.hom φ)
    (hu : (ImagedReadings.ofFamily (hlift := hlift') (hfac := hfac') (F := 𝟭 C) hc rfl hα m
      hm).ReadsUniversally κ φ)
    (f : (RootTuple.along x).obj (RootTuple.inputs κ) ⟶ (RootTuple.along u).obj (.single y)) :
    (ImagedReadings.ofFamily (hlift := hlift) (hfac := hfac) hc hF hα m hm).ReadsUniversallyAlong u
      f φ :=
  (hu.along hsq hx hb hφ f).map hc hF hα m hm hρ hσ

end SatakeTheory.MainEquivalence

end
