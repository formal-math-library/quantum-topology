import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.ColourParts
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.ConstantTuples
import Canon.Lemmas.MainEquivalence.Kernels.ProductImages
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ActedSheaves
import Canon.Lemmas.MainEquivalence.Reducible.MateVectors
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.FunctionProducts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.NamedCounits

/-!
# Products with the value of a vector, in terms of the functions

A part of the functions along `Z ⟶ BG × BL` gives, as the mate of an isomorphism onto its product
with a line, a vector with values in the inverse image of an exterior product.  On the local systems
products with the value of this vector at a point are bijective as soon as products with the value
of the isomorphism are.

## Main results

* `MainEquivalence.bijective_imageVector_value`: the statement for monoidal functors.
* `MainEquivalence.bijective_imageVector_of_isProductImage`: the case of local systems.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.Tori ClassicalLanglands InfinityCat AlgebraicGeometry
open SatakeTheory.MainEquivalence
open Functor.OplaxMonoidal (δ)

namespace MainEquivalence

section Abstract

open Functor.LaxMonoidal Functor.OplaxMonoidal ProperPushforward

/-- Arrows from a dual as vectors. -/
theorem bijective_coevaluation_comp {C : Type*} [Category* C] [MonoidalCategory C] {R V : C}
    [ExactPairing R V] (X : C) : Function.Bijective fun f : V ⟶ X => η_ R V ≫ R ◁ f := by
  refine (congrArg Function.Bijective (funext fun f => ?_)).mp
    ((tensorLeftHomEquiv (𝟙_ C) R V X).bijective.comp (ρ_ V).symm.homFromEquiv.bijective)
  simp [tensorLeftHomEquiv, ← unitors_equal]

section

variable {𝒲 𝒲' ℒ ℒ' 𝒟 𝒟' 𝒯 𝒯' : Type*} [Category* 𝒲] [MonoidalCategory 𝒲] [BraidedCategory 𝒲]
  [Category* 𝒲'] [MonoidalCategory 𝒲'] [BraidedCategory 𝒲'] [Category* ℒ] [MonoidalCategory ℒ]
  [BraidedCategory ℒ] [Category* ℒ'] [MonoidalCategory ℒ'] [BraidedCategory ℒ'] [Category* 𝒟]
  [MonoidalCategory 𝒟] [Category* 𝒟'] [MonoidalCategory 𝒟'] [Category* 𝒯] [Category* 𝒯']
  {P : 𝒲 ⥤ 𝒲'} [P.Monoidal] {Q : ℒ ⥤ ℒ'} [Q.Monoidal] {E : 𝒲 ⥤ ℒ} [E.Braided] {E' : 𝒲' ⥤ ℒ'}
  [E'.Braided] (e : P ⋙ E' ≅ E ⋙ Q) [NatTrans.IsMonoidal e.hom] {F : 𝒟 ⥤ 𝒲} [F.Monoidal]
  {F' : 𝒟' ⥤ ℒ} [F'.Monoidal] {G : 𝒯 ⥤ 𝒲} {G' : 𝒯' ⥤ ℒ} {d : 𝒟 ⥤ 𝒟'} [d.Monoidal] {t : 𝒯 ⥤ 𝒯'}
  (ω : F ⋙ E ≅ d ⋙ F') [NatTrans.IsMonoidal ω.hom] (θ : G ⋙ E ≅ t ⋙ G') {Γ : ℒ ⥤ 𝒟'} (adj : F' ⊣ Γ)
  [∀ Y X, IsIso (adj.projectionMapRight Y X)]

/-- **Products with the value of a vector** are bijective, if products with the value of the arrow
are whose mate it is. -/
theorem bijective_imageVector_value {R V : 𝒟} [ExactPairing R V] {K : 𝒯} {A : 𝒲}
    {w : F.obj R ⟶ A ⊗ G.obj K} {u : P.obj A ⟶ 𝟙_ 𝒲'}
    {v : 𝟙_ 𝒲' ⟶ P.obj (G.obj K ⊗ F.obj V)}
    (hv : P.map (mateVector F (η_ R V) w) ≫ δ P _ _ ≫ u ▷ _ ≫ (λ_ _).hom = η P ≫ v)
    {N M : ℒ} (i : N ≅ M) {α : Q.obj M ⟶ 𝟙_ ℒ'} {s : E.obj A ⟶ N}
    (hs : Q.map (s ≫ i.hom) ≫ α = e.inv.app A ≫ E'.map u ≫ η E')
    (hα : Function.Injective fun j : 𝟙_ ℒ ⟶ M ⊗ E.obj (G.obj K ⊗ F.obj V) =>
      Q.map j ≫ δ Q _ _ ≫ α ▷ _ ≫ (λ_ _).hom)
    {j : 𝟙_ ℒ ⟶ M ⊗ E.obj (G.obj K ⊗ F.obj V)}
    (hj : Q.map j ≫ δ Q _ _ ≫ α ▷ _ ≫ (λ_ _).hom = η Q ≫ ε E' ≫ E'.map v ≫ e.hom.app _) {X : 𝒟'}
    (h : Function.Bijective fun g : 𝟙_ 𝒟' ⟶ d.obj R ⊗ X => F'.map g ≫ δ F' _ _ ≫
      ((ω.inv.app R ≫ E.map w ≫ δ E _ _ ≫ _ ◁ θ.hom.app K) ≫ s ▷ _) ▷ F'.obj X) :
    Function.Bijective fun g : d.obj V ⟶ X =>
      imageVector G' adj (j ≫ M ◁ (exteriorIso ω θ K V).hom) ≫ _ ◁ g := by
  obtain rfl : (ε E ≫ E.map (mateVector F (η_ R V) w) ≫ δ E _ _) ≫ (s ≫ i.hom) ▷ _ = j :=
    hα ((map_vector_whiskerRight e hv hs).trans hj.symm)
  have h₁ : ((ε E ≫ E.map (mateVector F (η_ R V) w) ≫ δ E _ _) ≫ (s ≫ i.hom) ▷ _) ≫
      M ◁ (exteriorIso ω θ K V).hom = mateVector F' (ε d ≫ d.map (η_ R V) ≫ δ d R V)
        ((ω.inv.app R ≫ E.map w ≫ δ E _ _ ≫ _ ◁ θ.hom.app K) ≫ (s ≫ i.hom) ▷ _) := by
    rw [Category.assoc, ← whisker_exchange, ← Category.assoc, map_mateVector]
    simpa using (mateVector_comp F' (ε d ≫ d.map (η_ R V) ≫ δ d R V)
      (ω.inv.app R ≫ E.map w ≫ δ E _ _ ≫ _ ◁ θ.hom.app K) (s ≫ i.hom) (𝟙 _)).symm
  rw [h₁]
  let _ := Functor.Monoidal.mapExactPairing d R V
  refine bijective_imageVector_mateVector G' adj (bijective_coevaluation_comp X) ?_
  refine (congrArg Function.Bijective (funext fun g => ?_)).mp
    ((whiskerRightIso (whiskerRightIso i _) (F'.obj X)).homToEquiv.bijective.comp h)
  simp

end

section Images

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  {F : C ⥤ D} [F.Monoidal]

/-- Images of arrows to products, up to equalities of objects. -/
theorem isProductImage_of_eqToHom {M A B : C} {φ : M ⟶ A ⊗ B} {M' A' B' : D} {x : M' ⟶ F.obj M}
    (hx : ∃ e, x = eqToHom e) {a : F.obj A ⟶ A'} (ha : ∃ e, a = eqToHom e) {b : F.obj B ⟶ B'}
    (hb : ∃ e, b = eqToHom e) :
    IsProductImage F φ ((x ≫ F.map φ ≫ δ F A B ≫ _ ◁ b) ≫ a ▷ _) := by
  obtain ⟨e₁, rfl⟩ := hx
  obtain ⟨e₂, rfl⟩ := ha
  obtain ⟨e₃, rfl⟩ := hb
  exact ⟨e₁, e₂, e₃, by simp [tensorHom_def']⟩

/-- Bijective products with a composite. -/
theorem bijective_comp_whiskerRight_assoc {R X : C} {A A' N B : D} {w : F.obj R ⟶ A ⊗ B}
    {a : A ⟶ A'} {s : A' ⟶ N} (h : Function.Bijective fun g : 𝟙_ C ⟶ R ⊗ X =>
      F.map g ≫ δ F _ _ ≫ ((w ≫ a ▷ _) ≫ s ▷ _) ▷ F.obj X) :
    Function.Bijective fun g : 𝟙_ C ⟶ R ⊗ X =>
      F.map g ≫ δ F _ _ ≫ (w ≫ (a ≫ s) ▷ _) ▷ F.obj X := by
  simpa using h

end Images

section Squares

variable {B B₁ B₂ B₃ C C₁ C₂ C₃ : Type*} [Category* B] [Category* B₁] [Category* B₂] [Category* B₃]
  [Category* C] [Category* C₁] [Category* C₂] [Category* C₃] {p : B ⥤ B₁} {q : B₂ ⥤ B₃} {v : B ⥤ B₂}
  {v' : B₁ ⥤ B₃} {P : C ⥤ C₁} {Q : C₂ ⥤ C₃} {E : C ⥤ C₂} {E' : C₁ ⥤ C₃} {T : B ⥤ C} {T₁ : B₁ ⥤ C₁}
  {T₂ : B₂ ⥤ C₂} {T₃ : B₃ ⥤ C₃} (τp : p ⋙ T₁ ≅ T ⋙ P) (τq : q ⋙ T₃ ≅ T₂ ⋙ Q)
  (τv : v ⋙ T₂ ≅ T ⋙ E) (τv' : v' ⋙ T₃ ≅ T₁ ⋙ E') (ω : P ⋙ E' ≅ E ⋙ Q)
  (h : p ⋙ v' = v ⋙ q)

/-- Arrows to the unit in two squares, where the comparisons are equalities on objects. -/
theorem map_comp_unit_eq {A : B} {N : B₂} {O₁ : B₁} {O₃ : B₃} {I₁ : C₁} {I₃ : C₃}
    (hp : ∃ e, τp.hom.app A = eqToHom e) (hq : ∃ e, τq.hom.app (v.obj A) = eqToHom e)
    (hv : ∃ e, τv.hom.app A = eqToHom e) (hv' : ∃ e, τv'.hom.app (p.obj A) = eqToHom e)
    (hω : ∃ e, ω.hom.app (T.obj A) = eqToHom e) (o : v'.obj O₁ = O₃) {w : p.obj A ⟶ O₁}
    {s : v.obj A ⟶ N} {α : q.obj N ⟶ O₃}
    (hs : q.map s ≫ α = eqToHom (Functor.congr_obj h A).symm ≫ v'.map w ≫ eqToHom o)
    {u₁ : T₁.obj O₁ ⟶ I₁} {u₃ : T₃.obj O₃ ⟶ I₃} {η : E'.obj I₁ ⟶ I₃}
    (hu : T₃.map (eqToHom o.symm) ≫ τv'.hom.app O₁ ≫ E'.map u₁ ≫ η = u₃) :
    Q.map (τv.inv.app A ≫ T₂.map s) ≫ τq.inv.app N ≫ T₃.map α ≫ u₃ =
      ω.inv.app (T.obj A) ≫ E'.map (τp.inv.app A ≫ T₁.map w ≫ u₁) ≫ η := by
  obtain ⟨e₁, h₁⟩ := exists_inv_app_eq hp
  obtain ⟨e₂, h₂⟩ := exists_inv_app_eq hq
  obtain ⟨e₃, h₃⟩ := exists_inv_app_eq hv
  obtain ⟨e₄, h₄⟩ := hv'
  obtain ⟨e₅, h₅⟩ := exists_inv_app_eq hω
  have n₁ := τq.inv.naturality s
  have n₂ := τv'.hom.naturality w
  simp only [Functor.comp_map] at n₁ n₂
  rw [← hu, Functor.map_comp, Category.assoc, reassoc_of% n₁, ← T₃.map_comp_assoc, hs]
  simp only [Functor.map_comp, Category.assoc, eqToHom_map, eqToHom_trans_assoc, h₁, h₂, h₃, h₅,
    eqToHom_refl, Category.id_comp]
  rw [reassoc_of% n₂, h₄]
  simp

end Squares

end Abstract

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {BG BL Z : Prestack k}
  {X : Over (Spec (CommRingCat.of k))} {κ : Type u} [Unique κ] (x : point k ⟶ tuplesDeRham X κ)
  {f : Z ⟶ prod BG BL} (hf : Tori.HasPerfectFibres (localSystemsMap X f))
  {𝓜 : ColoursQCoh hm (localSystems X (prod BG BL))}
  {α : (pullbackColourMap hm (localSystemsMap X f)).obj 𝓜 ⟶ 𝟙_ _}
  (hα : ∀ N, Function.Bijective fun φ : N ⟶ 𝓜 =>
    (pullbackColourMap hm (localSystemsMap X f)).map φ ≫ α)
  {Γ : ColoursQCoh hm (localSystems X (prod BG BL)) ⥤ ColoursQCoh hm (localSystems X BG)}
  (aΓ : pullbackColourMap hm (localSystemsMap X (prod.fst BG BL)) ⊣ Γ)
  [∀ M N, IsIso (aΓ.projectionMapRight M N)]

/-- Functions along a map in the two homotopy categories. -/
theorem exists_iso_functions {Y' Y : Prestack k} {g : Y' ⟶ Y} {𝓜 : ColoursQCoh hm Y}
    {α : (pullbackColourMap hm g).obj 𝓜 ⟶ 𝟙_ _}
    (hα : ∀ N, Function.Bijective fun φ : N ⟶ 𝓜 => (pullbackColourMap hm g).map φ ≫ α)
    {N : qcohHo.obj (op Y)} {α₀ : (sheafPullback g).obj N ⟶ Tori.unitSheaf Y'}
    (hα₀ : ∀ M, Function.Bijective fun φ : M ⟶ N => (sheafPullback g).map φ ≫ α₀) :
    ∃ i : (SatakeTheory.CoarseFunctor.toColours hm Y).obj N ≅ 𝓜,
      (pullbackColourMap hm g).map i.hom ≫ α = (toColoursPull hm g).inv.app N ≫
        (SatakeTheory.CoarseFunctor.toColours hm Y').map α₀ ≫ (unitColour hm Y').hom := by
  have h : IsDirectImage g ((toColoursPull hm g).inv.app N ≫
      (SatakeTheory.CoarseFunctor.toColours hm Y').map α₀) :=
    (bijective_map_comp_equivalence_iff (F := sheafPullback g) (toColoursPull hm g) α₀).2 hα₀
  obtain ⟨i, hi⟩ := (h.comp_iso (unitColour hm Y')).exists_iso hα
  exact ⟨i, hi.trans (Category.assoc _ _ _)⟩

/-- The value at a point of a part of the functions, read in the monoidal homotopy categories. -/
theorem map_toColours_comp_eq {A : qcohHo.obj (op (prod BG BL))}
    {w : (sheafPullback f).obj A ⟶ Tori.unitSheaf Z}
    {N : qcohHo.obj (op (localSystems X (prod BG BL)))}
    {α₀ : (sheafPullback (localSystemsMap X f)).obj N ⟶ Tori.unitSheaf (localSystems X Z)}
    {s : (sheafPullback (evaluationAt (x ≫ entryPoint X default) (prod BG BL))).obj A ⟶ N}
    (hs : (sheafPullback (localSystemsMap X f)).map s ≫ α₀ =
      pullFunctions (evaluationAt_comp X x default f) w)
    {i : (SatakeTheory.CoarseFunctor.toColours hm _).obj N ⟶ 𝓜}
    (hi : (pullbackColourMap hm (localSystemsMap X f)).map i ≫ α =
      (toColoursPull hm (localSystemsMap X f)).inv.app N ≫
        (SatakeTheory.CoarseFunctor.toColours hm _).map α₀ ≫ (unitColour hm _).hom) :
    (pullbackColourMap hm (localSystemsMap X f)).map
        (((toColoursPull hm (evaluationAt (x ≫ entryPoint X default) (prod BG BL))).inv.app A ≫
          (SatakeTheory.CoarseFunctor.toColours hm _).map s) ≫ i) ≫ α =
      (evaluationIso (x ≫ entryPoint X default) f).inv.app
          ((SatakeTheory.CoarseFunctor.toColours hm _).obj A) ≫
        (pullbackColourMap hm (evaluationAt (x ≫ entryPoint X default) Z)).map
          ((toColoursPull hm f).inv.app A ≫ (SatakeTheory.CoarseFunctor.toColours hm Z).map w ≫
            (unitColour hm Z).hom) ≫ Functor.OplaxMonoidal.η (pullbackColourMap hm _) := by
  have h := map_comp_unit_eq (toColoursPull hm f) (toColoursPull hm (localSystemsMap X f))
    (toColoursPull hm (evaluationAt (x ≫ entryPoint X default) (prod BG BL)))
    (toColoursPull hm (evaluationAt (x ≫ entryPoint X default) Z))
    (evaluationIso (x ≫ entryPoint X default) f)
    (sheafPullback_square (evaluationAt_comp X x default f)) (exists_toColoursPull_app hm _ A)
    (exists_toColoursPull_app hm _ _) (exists_toColoursPull_app hm _ _)
    (exists_toColoursPull_app hm _ _) (exists_evaluationIso_app _ _ _)
    (sheafPullback_unitSheaf _) hs (map_unitColour hm _)
  rwa [← hi, ← Category.assoc, ← Functor.map_comp] at h

include hf hα in
/-- Products with the value of a vector in the direct image of an exterior product, in terms of the
arrow to a product whose mate the vector is. -/
theorem bijective_imageVector_of_value (y : point k ⟶ schemeDeRham X) {𝒱 𝒱' : ColoursQCoh hm BG}
    [ExactPairing 𝒱' 𝒱] {χ : ColoursQCoh hm BL} {v : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj
      ((pullbackColourMap hm (prod.snd BG BL)).obj χ ⊗
        (pullbackColourMap hm (prod.fst BG BL)).obj 𝒱)} {A : ColoursQCoh hm (prod BG BL)}
    {ψ : (pullbackColourMap hm (prod.fst BG BL)).obj 𝒱' ⟶
      A ⊗ (pullbackColourMap hm (prod.snd BG BL)).obj χ}
    {w : (pullbackColourMap hm f).obj A ⟶ 𝟙_ _}
    (hv : (pullbackColourMap hm f).map (mateVector (pullbackColourMap hm (prod.fst BG BL))
        (η_ 𝒱' 𝒱) ψ) ≫ functionsMap w _ =
            Functor.OplaxMonoidal.η (pullbackColourMap hm f) ≫ v)
    {j : 𝟙_ _ ⟶ 𝓜 ⊗ (pullbackColourMap hm (evaluationAt y _)).obj _}
    (hj : (pullbackColourMap hm (localSystemsMap X f)).map j ≫ functionsMap α _ =
      Functor.OplaxMonoidal.η (pullbackColourMap hm (localSystemsMap X f)) ≫ valueVector y v)
    {N : ColoursQCoh hm (localSystems X (prod BG BL))} (i : N ≅ 𝓜)
    {s : (pullbackColourMap hm (evaluationAt y _)).obj A ⟶ N}
    (hs : (pullbackColourMap hm (localSystemsMap X f)).map (s ≫ i.hom) ≫ α =
      (evaluationIso y f).inv.app A ≫ (pullbackColourMap hm (evaluationAt y Z)).map w ≫
        Functor.OplaxMonoidal.η (pullbackColourMap hm _))
    {E : ColoursQCoh hm (localSystems X BG)}
    (h : Function.Bijective fun g : 𝟙_ _ ⟶ (pullbackColourMap hm (evaluationAt y BG)).obj 𝒱' ⊗ E =>
      (pullbackColourMap hm (localSystemsMap X (prod.fst BG BL))).map g ≫ δ _ _ _ ≫
        (((evaluationIso y (prod.fst BG BL)).inv.app 𝒱' ≫
          (pullbackColourMap hm (evaluationAt y _)).map ψ ≫ δ _ _ _ ≫
            _ ◁ (evaluationIso y (prod.snd BG BL)).hom.app χ) ≫ s ▷ _) ▷
              (pullbackColourMap hm (localSystemsMap X (prod.fst BG BL))).obj E) :
    Function.Bijective fun g : (pullbackColourMap hm (evaluationAt y BG)).obj 𝒱 ⟶ E =>
      imageVector (pullbackColourMap hm (localSystemsMap X (prod.snd BG BL))) aΓ
        (j ≫ 𝓜 ◁ (exteriorIso (evaluationIso y (prod.fst BG BL))
          (evaluationIso y (prod.snd BG BL)) χ 𝒱).hom) ≫ _ ◁ g := by
  have happ {O O' : ColoursQCoh hm (prod BG BL)} (h : O = O') :
      HEq ((evaluationIso y f).hom.app O) ((evaluationIso y f).hom.app O') := by
    subst h
    rfl
  rw [functionsMap, valueVector] at hj
  refine bijective_imageVector_value (evaluationIso y f) (evaluationIso y (prod.fst BG BL))
    (evaluationIso y (prod.snd BG BL)) aΓ hv i hs (bijective_functionsMap hf hα _ _).1 ?_ h
  refine Eq.trans ?_ (hj.trans ?_)
  · congr 1
  · exact congrArg (fun z => Functor.OplaxMonoidal.η (pullbackColourMap hm (localSystemsMap X f)) ≫
      Functor.LaxMonoidal.ε (pullbackColourMap hm (evaluationAt y Z)) ≫
        (pullbackColourMap hm (evaluationAt y Z)).map v ≫ z) (eq_of_heq (happ rfl))

include hf hα in
/-- **Products with the value of a vector** in the direct image of an exterior product, in terms of
the part of the functions whose mate the vector is. -/
theorem bijective_imageVector_of_isProductImage {𝒱 𝒱' : ColoursQCoh hm BG} [ExactPairing 𝒱' 𝒱]
    {χ : ColoursQCoh hm BL} {v : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj
      ((pullbackColourMap hm (prod.snd BG BL)).obj χ ⊗
        (pullbackColourMap hm (prod.fst BG BL)).obj 𝒱)} {A : qcohHo.obj (op (prod BG BL))}
    {ψ : (pullbackColourMap hm (prod.fst BG BL)).obj 𝒱' ≅
      (SatakeTheory.CoarseFunctor.toColours hm _).obj A ⊗
        (pullbackColourMap hm (prod.snd BG BL)).obj χ}
    {w : (sheafPullback f).obj A ⟶ Tori.unitSheaf Z}
    (hv : (pullbackColourMap hm f).map (mateVector (pullbackColourMap hm (prod.fst BG BL))
        (η_ 𝒱' 𝒱) ψ.hom) ≫ functionsMap ((toColoursPull hm f).inv.app A ≫
          (SatakeTheory.CoarseFunctor.toColours hm Z).map w ≫ (unitColour hm Z).hom) _ =
            Functor.OplaxMonoidal.η (pullbackColourMap hm f) ≫ v)
    {j : 𝟙_ _ ⟶ 𝓜 ⊗ (pullbackColourMap hm (evaluationAt (x ≫ entryPoint X default) _)).obj _}
    (hj : (pullbackColourMap hm (localSystemsMap X f)).map j ≫ functionsMap α _ =
      Functor.OplaxMonoidal.η (pullbackColourMap hm (localSystemsMap X f)) ≫
        valueVector (x ≫ entryPoint X default) v)
    -- the functions on the local systems
    {N : qcohHo.obj (op (localSystems X (prod BG BL)))}
    {α₀ : (sheafPullback (localSystemsMap X f)).obj N ⟶ Tori.unitSheaf (localSystems X Z)}
    (hα₀ : ∀ M, Function.Bijective fun φ : M ⟶ N =>
      (sheafPullback (localSystemsMap X f)).map φ ≫ α₀)
    {E : ColoursQCoh hm (localSystems X BG)}
    (h : ∀ {s : (sheafPullback (evaluationAt (x ≫ entryPoint X default) (prod BG BL))).obj A ⟶ N}
      (_ : (sheafPullback (localSystemsMap X f)).map s ≫ α₀ =
        pullFunctions (evaluationAt_comp X x default f) w)
      {ψ' : (colourPullback (localSystemsMap X (prod.fst BG BL))).obj
          ((colourPullback (evaluationAt (x ≫ entryPoint X default) BG)).obj 𝒱') ⟶
        (toSheafColours _).obj ((sheafPullback (evaluationAt (x ≫ entryPoint X default)
          (prod BG BL))).obj A) ⊗ (colourPullback (localSystemsMap X (prod.snd BG BL))).obj
            ((colourPullback (evaluationAt (x ≫ entryPoint X default) BL)).obj χ)}
      (_ : IsProductImage (colourPullback (evaluationAt (x ≫ entryPoint X default) (prod BG BL)))
        (M := (colourPullback (prod.fst BG BL)).obj 𝒱') (A := (toSheafColours _).obj A)
        (B := (colourPullback (prod.snd BG BL)).obj χ) ψ.hom ψ'),
      Function.Bijective fun g : 𝟙_ (sheafColours (localSystems X BG)) ⟶
          (colourPullback (evaluationAt (x ≫ entryPoint X default) BG)).obj 𝒱' ⊗ E =>
        (colourPullback (localSystemsMap X (prod.fst BG BL))).map g ≫ δ _ _ _ ≫
          (ψ' ≫ (toSheafColours _).map s ▷ _) ▷
            (colourPullback (localSystemsMap X (prod.fst BG BL))).obj E) :
    Function.Bijective fun g : (pullbackColourMap hm
        (evaluationAt (x ≫ entryPoint X default) BG)).obj 𝒱 ⟶ E =>
      imageVector (pullbackColourMap hm (localSystemsMap X (prod.snd BG BL))) aΓ
        (j ≫ 𝓜 ◁ (exteriorIso (evaluationIso (x ≫ entryPoint X default) (prod.fst BG BL))
          (evaluationIso (x ≫ entryPoint X default) (prod.snd BG BL)) χ 𝒱).hom) ≫ _ ◁ g := by
  obtain ⟨s, hs⟩ := (hα₀ _).2 (pullFunctions (evaluationAt_comp X x default f) w)
  obtain ⟨i, hi⟩ := exists_iso_functions hα hα₀
  refine bijective_imageVector_of_value hf hα aΓ (x ≫ entryPoint X default) hv hj i
    (map_toColours_comp_eq x hs hi) (bijective_comp_whiskerRight_assoc ?_)
  refine h hs ?_
  obtain ⟨e₁, h₁⟩ := exists_inv_app_eq
    (exists_evaluationIso_app (hm := hm) (x ≫ entryPoint X default) (prod.fst BG BL) 𝒱')
  obtain ⟨e₂, h₂⟩ := exists_inv_app_eq (exists_toColoursPull_app hm
    (evaluationAt (x ≫ entryPoint X default) (prod BG BL)) A)
  obtain ⟨e₃, h₃⟩ :=
    exists_evaluationIso_app (hm := hm) (x ≫ entryPoint X default) (prod.snd BG BL) χ
  rw [h₁, h₂, h₃]
  exact isProductImage_of_eqToHom ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩

end MainEquivalence
