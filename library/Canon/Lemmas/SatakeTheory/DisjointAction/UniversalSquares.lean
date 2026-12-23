import Canon.Lemmas.LanglandsTheory.Hecke.UniversalStep
import Canon.Lemmas.LanglandsSpectral.SL.ColourUniversal
import Canon.Lemmas.SatakeTheory.HeckeAssembly.UniversalRestrict

/-!
# Universal arrows out of tuples in squares

Let an arrow from a tuple to a value of a map of categories of operators be universal over the
identity of one point.  A commutative square of symmetric monoidal functors carries it to an arrow
that is universal over every map that hits every point, if the square does so for arrows of the
underlying infinity-categories.  This property of a square passes along isomorphisms.

## Main results

* `SatakeTheory.isUniversalOver_of_isomorphic`, `SatakeTheory.isUniversalOver_of_isomorphic_square`:
  transfer along isomorphisms.
* `SatakeTheory.isUniversalOver_of_colour_square`: squares of maps of categories of operators.
* `SatakeTheory.isUniversalOver_of_underlying_square`: squares of symmetric monoidal functors.
-/

universe w

open CategoryTheory SSet Simplicial InfinityCat InfinityCat.Operators LanglandsSpectral

namespace SatakeTheory

section Isomorphic

variable {S C D C₁ D₁ : Type*} [Category* S] [Category* C] [Category* D] [Category* C₁]
  [Category* D₁] {P : C ⥤ S} {Q : D ⥤ S} {P₁ : C₁ ⥤ S} {Q₁ : D₁ ⥤ S} {R : D ⥤ C} {R₁ : D₁ ⥤ C₁}
  {I : C ⥤ C₁} {J : D ⥤ D₁} {J' : D₁ ⥤ D} [I.Full] [I.Faithful] [J'.Full] [J'.Faithful]

/-- **Universality passes to isomorphic functors** over the base. -/
theorem isUniversalOver_of_isomorphic (hI : I ⋙ P₁ = P) (hJ' : J' ⋙ Q = Q₁) (hJ : J ⋙ J' = 𝟭 D)
    (hJ₁ : J' ⋙ J = 𝟭 D₁) (hR : R ⋙ I = J ⋙ R₁) {a b c : S} {φ : a ⟶ b} {ψ : b ⟶ c} {x : C}
    {y : D} {θ : x ⟶ R.obj y} (hθ : IsUniversalOver P Q R φ ψ θ) {x₁ : C₁} {y₁ : D₁}
    (hx : x₁ = I.obj x) (hy : y₁ = J.obj y) {θ₁ : x₁ ⟶ R₁.obj y₁} (hθ₁ : θ₁ ≍ I.map θ) :
    IsUniversalOver P₁ Q₁ R₁ φ ψ θ₁ := by
  obtain rfl : J' ⋙ R ⋙ I = R₁ := by
    rw [hR, ← Functor.assoc, hJ₁, Functor.id_comp]
  subst hI hJ' hx hy
  have key : ∀ {z : D} (_ : z = y) (η : I.obj x ⟶ (R ⋙ I).obj z), η ≍ I.map θ →
      IsUniversalOver P₁ Q (R ⋙ I) φ ψ η := by
    rintro _ rfl η hη
    rw [eq_of_heq hη]
    exact (IsUniversalOver.map_iff rfl).2 hθ
  exact LanglandsTheory.isUniversalOver_precomp J' rfl (key (Functor.congr_obj hJ y) _ hθ₁)

variable {C' D' C₁' D₁' : Type*} [Category* C'] [Category* D'] [Category* C₁'] [Category* D₁']
  {P' : C' ⥤ S} {Q' : D' ⥤ S} {P₁' : C₁' ⥤ S} {Q₁' : D₁' ⥤ S} {R' : D' ⥤ C'} {R₁' : D₁' ⥤ C₁'}
  {K : C' ⥤ C₁'} {K' : C₁' ⥤ C'} {L : D' ⥤ D₁'} {L' : D₁' ⥤ D'} [K'.Full] [K'.Faithful] [L.Full]
  [L.Faithful] {A : C ⥤ C'} {B : D ⥤ D'} {A₁ : C₁ ⥤ C₁'} {B₁ : D₁ ⥤ D₁'}

/-- **A square keeps universal arrows if an isomorphic one does.** -/
theorem isUniversalOver_of_isomorphic_square (hI : I ⋙ P₁ = P) (hJ' : J' ⋙ Q = Q₁)
    (hJ : J ⋙ J' = 𝟭 D) (hJ₁ : J' ⋙ J = 𝟭 D₁) (hK' : K' ⋙ P' = P₁') (hK : K ⋙ K' = 𝟭 C')
    (hL : L ⋙ Q₁' = Q') (hL' : L ⋙ L' = 𝟭 D') (hL₁ : L' ⋙ L = 𝟭 D₁') (hR : R ⋙ I = J ⋙ R₁)
    (hR' : R' ⋙ K = L ⋙ R₁') (hA : A ⋙ K = I ⋙ A₁) (hB : B ⋙ L = J ⋙ B₁)
    (h₁ : R₁ ⋙ A₁ = B₁ ⋙ R₁') {a b c : S} {φ : a ⟶ b} {χ : b ⟶ b} {ψ : b ⟶ c}
    (H : ∀ {x : C₁} {y : D₁} {θ : x ⟶ R₁.obj y}, P₁.IsHomLift φ θ →
      IsUniversalOver P₁ Q₁ R₁ φ χ θ → ∀ {θ' : A₁.obj x ⟶ R₁'.obj (B₁.obj y)}, θ' ≍ A₁.map θ →
        IsUniversalOver P₁' Q₁' R₁' φ ψ θ')
    {x : C} {y : D} {θ : x ⟶ R.obj y} (hθ : P.IsHomLift φ θ) (hu : IsUniversalOver P Q R φ χ θ)
    {x' : C'} {y' : D'} (hx : x' = A.obj x) (hy : y' = B.obj y) {θ' : x' ⟶ R'.obj y'}
    (hθ' : θ' ≍ A.map θ) : IsUniversalOver P' Q' R' φ ψ θ' := by
  let θ₁ := I.map θ ≫ eqToHom (Functor.congr_obj hR y)
  let θ₂ := A₁.map θ₁ ≫ eqToHom (Functor.congr_obj h₁ _)
  have hθ₁ : P₁.IsHomLift φ θ₁ := by
    have := LanglandsTheory.Hecke.isHomLift_map hI hθ
    infer_instance
  have hu₂ := H hθ₁ (isUniversalOver_of_isomorphic hI hJ' hJ hJ₁ hR hu rfl rfl (θ₁ := θ₁)
    (comp_eqToHom_heq _ _)) (θ' := θ₂) (comp_eqToHom_heq _ _)
  have hA' : A = I ⋙ A₁ ⋙ K' := by
    rw [← Functor.assoc, ← hA, Functor.assoc, hK, Functor.comp_id]
  have hB' : B = J ⋙ B₁ ⋙ L' := by
    rw [← Functor.assoc, ← hB, Functor.assoc, hL', Functor.comp_id]
  have hR₁ : R₁' ⋙ K' = L' ⋙ R' := by
    rw [← Functor.comp_id R', ← hK, ← Functor.assoc R', hR', Functor.assoc, ← Functor.assoc L',
      hL₁, Functor.id_comp]
  refine isUniversalOver_of_isomorphic hK' hL hL₁ hL' hR₁ hu₂
    (hx.trans (Functor.congr_obj hA' x)) (hy.trans (Functor.congr_obj hB' y))
    (hθ'.trans ((Functor.hcongr_hom hA' θ).trans ?_))
  simp only [θ₂, θ₁, Functor.comp_map, Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans]
  exact (comp_eqToHom_heq _ _).symm

end Isomorphic

section Operators

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  {P : C ⥤ FinPtd.{w}} {Q : D ⥤ FinPtd.{w}} {P' : C' ⥤ FinPtd.{w}} {Q' : D' ⥤ FinPtd.{w}}
  (hP : IsOperatorCategory P) (hQ : IsOperatorCategory Q) (hP' : IsOperatorCategory P')
  (hQ' : IsOperatorCategory Q') (R : OperatorMap Q P) (R' : OperatorMap Q' P')
  (A : OperatorMap P P') (B : OperatorMap Q Q')

/-- **A square of maps of categories of operators keeps universal arrows out of tuples** if it
keeps those out of objects over one point. -/
theorem isUniversalOver_of_colour_square
    (h : ∀ {X : Colour P} {Y : Colour Q} (Θ : X ⟶ R.colour Y),
      (colourFunctor hQ hP R).IsUniversalArrowTo (N := Y) Θ →
        ∃ (Θ' : A.colour X ⟶ R'.colour (B.colour Y)) (e : _),
          (colourFunctor hQ' hP' R').IsUniversalArrowTo (N := B.colour Y) Θ' ∧
            Θ'.1 = A.functor.map Θ.1 ≫ eqToHom e)
    {a b : FinPtd.{w}} (hb : b = FinPtd.of 1) {φ : a ⟶ b} {x : C} {y : D}
    {θ : x ⟶ R.functor.obj y} (hθ : P.IsHomLift φ θ)
    (hu : IsUniversalOver P Q R.functor φ (𝟙 b) θ) {x' : C'} {y' : D'}
    (hx : x' = A.functor.obj x) (hy : y' = B.functor.obj y) {θ' : x' ⟶ R'.functor.obj y'}
    (hθ' : θ' ≍ A.functor.map θ) ⦃m : FinPtd.{w}⦄ (ψ : b ⟶ m) (hψ : ∀ i, ∃ j, ψ j = some i) :
    IsUniversalOver P' Q' R'.functor φ ψ θ' := by
  subst hb hx hy
  obtain rfl := IsHomLift.domain_eq P φ θ
  obtain ⟨X, t, ht⟩ := hP.exists_lift x φ
  obtain ⟨Θ, ⟨hΘ, rfl⟩, -⟩ :=
    Functor.IsStronglyCocartesian.universal_property P φ t (𝟙 _) φ (Category.comp_id φ).symm θ
  have ht' := isUniversalArrow_of_isStronglyCocartesian ht
  have := ht.toIsHomLift
  let X' : Colour P := ⟨X, IsHomLift.codomain_eq P φ t⟩
  let Y : Colour Q := ⟨y, (R.obj_eq y).symm.trans (IsHomLift.codomain_eq P φ (t ≫ Θ))⟩
  obtain ⟨Θ', e, hΘ', he⟩ := h (X := X') (Y := Y) ⟨Θ, hΘ⟩
    (LanglandsTheory.Hecke.isUniversalArrowTo_of_isUniversalOver hP hQ R ht' inferInstance _ hu)
  have key := isUniversalOver_of_isUniversalArrowTo hP' hQ' R' (X := A.colour X')
    (A.preservesUniversal t ht')
    (LanglandsTheory.Hecke.isHomLift_map A.over_eq (φ := φ) inferInstance) hΘ' ψ hψ
  rw [eq_of_heq (hθ'.trans (?_ : _ ≍ A.functor.map t ≫ Θ'.1))]
  · exact key
  · rw [he, A.functor.map_comp, ← Category.assoc]
    exact (comp_eqToHom_heq _ _).symm

end Operators

section SymmetricMonoidal

open SymmetricMonoidalInfinityCategory

variable {C D C' D' : SymmetricMonoidalInfinityCategory.{w}} {f : C.total ⟶ D.total}
  (hf : IsSymmetricMonoidalFunctor C D f) {p : C.total ⟶ C'.total}
  (hp : IsSymmetricMonoidalFunctor C C' p) {p' : D.total ⟶ D'.total}
  (hp' : IsSymmetricMonoidalFunctor D D' p') {f' : C'.total ⟶ D'.total}
  (hf' : IsSymmetricMonoidalFunctor C' D' f')

include hf hp hp' hf' in
/-- **A square of symmetric monoidal functors keeps universal arrows out of tuples** if the
underlying functors keep universal arrows. -/
theorem isUniversalOver_of_underlying_square (hsq : p ≫ f' = f ≫ p')
    (hpush : ∀ (M : ((truncation 2).obj (underlyingQCat D).obj).HomotopyCategory)
      (N : ((truncation 2).obj (underlyingQCat C).obj).HomotopyCategory)
      (η : M ⟶ (HoCat.functor (underlyingFunctor hf)).obj N),
      (HoCat.functor (underlyingFunctor hf)).IsUniversalArrowTo η →
      ∀ h : (HoCat.functor (underlyingFunctor hp')).obj
          ((HoCat.functor (underlyingFunctor hf)).obj N) =
        (HoCat.functor (underlyingFunctor hf')).obj
          ((HoCat.functor (underlyingFunctor hp)).obj N),
      (HoCat.functor (underlyingFunctor hf')).IsUniversalArrowTo
        ((HoCat.functor (underlyingFunctor hp')).map η ≫ eqToHom h))
    {a b : FinPtd.{w}} (hb : b = FinPtd.of 1) {φ : a ⟶ b}
    {x : ((truncation 2).obj D.total).HomotopyCategory}
    {y : ((truncation 2).obj C.total).HomotopyCategory}
    {θ : x ⟶ (Truncated.mapHomotopyCategory ((truncation 2).map f)).obj y}
    (hθ : (homotopyIndex D.proj).IsHomLift φ θ)
    (hu : IsUniversalOver (homotopyIndex D.proj) (homotopyIndex C.proj)
      (Truncated.mapHomotopyCategory ((truncation 2).map f)) φ (𝟙 b) θ)
    {x' : ((truncation 2).obj D'.total).HomotopyCategory}
    {y' : ((truncation 2).obj C'.total).HomotopyCategory}
    (hx : x' = (Truncated.mapHomotopyCategory ((truncation 2).map p')).obj x)
    (hy : y' = (Truncated.mapHomotopyCategory ((truncation 2).map p)).obj y)
    {θ' : x' ⟶ (Truncated.mapHomotopyCategory ((truncation 2).map f')).obj y'}
    (hθ' : θ' ≍ (Truncated.mapHomotopyCategory ((truncation 2).map p')).map θ)
    ⦃m : FinPtd.{w}⦄ (ψ : b ⟶ m) (hψ : ∀ i, ∃ j, ψ j = some i) :
    IsUniversalOver (homotopyIndex D'.proj) (homotopyIndex C'.proj)
      (Truncated.mapHomotopyCategory ((truncation 2).map f')) φ ψ θ' := by
  refine isUniversalOver_of_colour_square (isOperatorCategory_homotopyIndex D)
    (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D')
    (isOperatorCategory_homotopyIndex C') (ofSymMon hf) (ofSymMon hf') (ofSymMon hp')
    (ofSymMon hp) (fun {X Y} Θ hΘ => ?_) hb hθ hu hx hy hθ' ψ hψ
  have e : ∀ x, (colourMap hf ⋙ colourMap hp').obj x = (colourMap hp ⋙ colourMap hf').obj x :=
    fun x => Subtype.ext (congrArg (fun r : C.total ⟶ D'.total =>
      (Truncated.mapHomotopyCategory ((truncation 2).map r)).obj x.1) hsq.symm)
  have he : ∀ {Z Z' : Colours (isOperatorCategory_homotopyIndex D')} (q : Z = Z'),
      (eqToHom q).1 = eqToHom (congrArg Subtype.val q) := by
    rintro Z _ rfl
    rfl
  refine ⟨_, congrArg Subtype.val (e Y), isUniversalArrowTo_colourMap_square hf hp hp' hf' hsq
    (colourStrictSquare hf hp' hp hf' hsq.symm)
    (fun x => ⟨e x, colourStrictSquare_app _ _ _ _ _ _ _⟩) hpush hΘ, ?_⟩
  exact congrArg ((ofSymMon hp').functor.map Θ.1 ≫ ·)
    ((congrArg Subtype.val (colourStrictSquare_app _ _ _ _ _ _ (e Y))).trans (he _))

end SymmetricMonoidal

end SatakeTheory
