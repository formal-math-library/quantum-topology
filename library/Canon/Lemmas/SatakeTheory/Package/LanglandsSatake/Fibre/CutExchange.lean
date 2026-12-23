import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.Exact
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.LocalisationPullback
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TensorMiddleSwap

/-!
# External products commute with cuts

For a function `s` on `X` and its inverse image on `X × Y` the external product exchanges the
targets of the cuts, naturally in both factors: the inverse image of the target of a cut is that of
the inverse image, and the last two of three factors of a tensor product over the functions may be
exchanged. The external products carry the cut of a module to the cut of its product.

## Main definitions

* `LanglandsSatake.productExchange`: an exchange with a product from one with each of its steps.
* `LanglandsSatake.swapTransOf`: a swap of middle factors as a transformation.
* `LanglandsSatake.tensorMiddleSwapTrans`: `(A ⊗ Q) ⊗ B ⟶ (A ⊗ B) ⊗ Q`, natural in `A` and `B`.

## Main results
-/

noncomputable section

universe w w' v₁ v₂ v₃ u u₁ u₂ u₃

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry ClassicalLanglands
  LanglandsStatement Abelian

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Formal

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {C : Type u₃}
  [Category.{v₃} C] {P : A ⥤ C} {R : B ⥤ C} {T : C ⥤ C ⥤ C} {H : A ⥤ B ⥤ C}

/-- A bifunctor with functors in front of both arguments, one by one. -/
theorem curryProd_eq (P : A ⥤ C) (R : B ⥤ C) (F : C × C ⥤ C) :
    Functor.curry.obj (P.prod R ⋙ F) =
      P ⋙ Functor.curry.obj F ⋙ (Functor.whiskeringLeft B C C).obj R := by
  refine CategoryTheory.Functor.ext (fun M => CategoryTheory.Functor.ext (fun N => rfl)
    fun N N' ψ => ?_) fun M M' φ => ?_
  · simp
  · ext N
    simp

variable {F F₁ F₂ : A ⥤ A} {F' F₁' F₂' : C ⥤ C}
  (e : H = P ⋙ T ⋙ (Functor.whiskeringLeft B C C).obj R) (τ : F ⋙ P ⟶ P ⋙ F')
  (σ : F' ⋙ T ⟶ T ⋙ (Functor.whiskeringRight C C C).obj F')

/-- The exchange for the composed bifunctor. -/
def productExchangeAux :
    F ⋙ P ⋙ T ⋙ (Functor.whiskeringLeft B C C).obj R ⟶
      (P ⋙ T ⋙ (Functor.whiskeringLeft B C C).obj R) ⋙
        (Functor.whiskeringRight B C C).obj F' where
  app M := Functor.whiskerLeft R (T.map (τ.app M) ≫ σ.app (P.obj M))
  naturality M M' φ := by
    ext N
    have h₁ := congrArg (fun f => (T.map f).app (R.obj N)) (τ.naturality φ)
    have h₂ := congrArg (fun f => f.app (R.obj N)) (σ.naturality (P.map φ))
    simp only [Functor.comp_map, Functor.map_comp, NatTrans.comp_app,
      Functor.whiskeringRight_obj_map, Functor.whiskerRight_app] at h₁ h₂
    simp [reassoc_of% h₁, h₂]

/-- **An exchange with a product of inverse images**, from one with inverse images and one with
the product. -/
def productExchange : F ⋙ H ⟶ H ⋙ (Functor.whiskeringRight B C C).obj F' :=
  eqToHom (by rw [e]) ≫ productExchangeAux (R := R) τ σ ≫ eqToHom (by rw [e])

/-- It is invertible if both are. -/
theorem isIso_productExchange [IsIso τ] [IsIso σ] : IsIso (productExchange e τ σ) := by
  subst e
  have : ∀ M N, IsIso (((productExchangeAux (R := R) τ σ).app M).app N) := fun M N =>
    inferInstanceAs (IsIso ((T.map (τ.app M)).app (R.obj N) ≫ (σ.app (P.obj M)).app (R.obj N)))
  have : ∀ M, IsIso ((productExchangeAux (R := R) τ σ).app M) := fun M =>
    NatIso.isIso_of_isIso_app _
  have : IsIso (productExchangeAux (R := R) τ σ) := NatIso.isIso_of_isIso_app _
  simpa [productExchange] using this

/-- The exchanges commute with maps between the functors. -/
theorem productExchange_comp {τ₁ : F₁ ⋙ P ⟶ P ⋙ F₁'} {τ₂ : F₂ ⋙ P ⟶ P ⋙ F₂'}
    {σ₁ : F₁' ⋙ T ⟶ T ⋙ (Functor.whiskeringRight C C C).obj F₁'}
    {σ₂ : F₂' ⋙ T ⟶ T ⋙ (Functor.whiskeringRight C C C).obj F₂'} {ψ : F₁ ⟶ F₂} {ψ' : F₁' ⟶ F₂'}
    (M : A) (hτ : P.map (ψ.app M) ≫ τ₂.app M = τ₁.app M ≫ ψ'.app (P.obj M))
    (hσ : ∀ a b, (T.map (ψ'.app a)).app b ≫ (σ₂.app a).app b =
      (σ₁.app a).app b ≫ ψ'.app ((T.obj a).obj b)) (N : B) :
    (H.map (ψ.app M)).app N ≫ ((productExchange e τ₂ σ₂).app M).app N =
      ((productExchange e τ₁ σ₁).app M).app N ≫ ψ'.app ((H.obj M).obj N) := by
  subst e
  have h := congrArg (fun f => (T.map f).app (R.obj N)) hτ
  simp only [Functor.map_comp, NatTrans.comp_app] at h
  simp [productExchange, productExchangeAux, reassoc_of% h, hσ]

/-- The exchange commutes with maps to the identity. -/
theorem productExchange_comp_id {p : F ⟶ 𝟭 A} {p' : F' ⟶ 𝟭 C} (M : A)
    (hτ : τ.app M ≫ p'.app (P.obj M) = P.map (p.app M))
    (hσ : ∀ a b, (σ.app a).app b ≫ p'.app ((T.obj a).obj b) = (T.map (p'.app a)).app b) (N : B) :
    ((productExchange e τ σ).app M).app N ≫ p'.app ((H.obj M).obj N) =
      (H.map (p.app M)).app N := by
  subst e
  have h := congrArg (fun f => (T.map f).app (R.obj N)) hτ
  simp only [Functor.map_comp, NatTrans.comp_app] at h
  simp [productExchange, productExchangeAux, hσ, h]

/-- An isomorphism taken to another by a map takes its inverse to that of the other. -/
theorem comp_inv_eq_of_hom_comp {a b c : C} (f : a ≅ b) (g : a ≅ c) {σ : b ⟶ c}
    (h : f.hom ≫ σ = g.hom) : σ ≫ g.inv = f.inv := by
  rw [← cancel_epi f.hom, ← Category.assoc, h, g.hom_inv_id, f.hom_inv_id]

section Class

variable [Abelian A] [Abelian C] [HasExt.{w} A] [HasExt.{w'} C] {P₁ P₂ P₃ : A ⥤ A}
  {i : P₁ ⟶ P₂} {p : P₂ ⟶ 𝟭 A} {z : ∀ K, i.app K ≫ p.app K = 0}
  (hP : ∀ K, (ShortComplex.mk (i.app K) (p.app K) (z K)).ShortExact) (q : P₁ ⟶ P₃)
  {Q₁ Q₂ Q₃ : C ⥤ C} {i' : Q₁ ⟶ Q₂} {p' : Q₂ ⟶ 𝟭 C} {z' : ∀ K, i'.app K ≫ p'.app K = 0}
  (hQ : ∀ K, (ShortComplex.mk (i'.app K) (p'.app K) (z' K)).ShortExact) (q' : Q₁ ⟶ Q₃)
  {τ₁ : P₁ ⋙ P ⟶ P ⋙ Q₁} {τ₂ : P₂ ⋙ P ⟶ P ⋙ Q₂} (τ₃ : P₃ ⋙ P ⟶ P ⋙ Q₃)
  {σ₁ : Q₁ ⋙ T ⟶ T ⋙ (Functor.whiskeringRight C C C).obj Q₁}
  {σ₂ : Q₂ ⋙ T ⟶ T ⋙ (Functor.whiskeringRight C C C).obj Q₂}
  (σ₃ : Q₃ ⋙ T ⟶ T ⋙ (Functor.whiskeringRight C C C).obj Q₃)

/-- **Products carry cuts to cuts** when inverse images and their products do. -/
theorem mapExactFunctor_cutClass_productExchange (M : A) (N : B)
    [(H.flip.obj N).Additive] [PreservesFiniteLimits (H.flip.obj N)]
    [PreservesFiniteColimits (H.flip.obj N)]
    (hi : P.map (i.app M) ≫ τ₂.app M = τ₁.app M ≫ i'.app (P.obj M))
    (hp : τ₂.app M ≫ p'.app (P.obj M) = P.map (p.app M))
    (hq : P.map (q.app M) ≫ τ₃.app M = τ₁.app M ≫ q'.app (P.obj M))
    (hi' : ∀ a b, (T.map (i'.app a)).app b ≫ (σ₂.app a).app b =
      (σ₁.app a).app b ≫ i'.app ((T.obj a).obj b))
    (hp' : ∀ a b, (σ₂.app a).app b ≫ p'.app ((T.obj a).obj b) = (T.map (p'.app a)).app b)
    (hq' : ∀ a b, (T.map (q'.app a)).app b ≫ (σ₃.app a).app b =
      (σ₁.app a).app b ≫ q'.app ((T.obj a).obj b)) :
    ((cutClass hP q M).mapExactFunctor (H.flip.obj N)).comp
        (Ext.mk₀ (((productExchange e τ₃ σ₃).app M).app N)) (add_zero 1) =
      cutClass hQ q' ((H.obj M).obj N) :=
  mapExactFunctor_cutClass hP q hQ q' (H.flip.obj N) M
    (((productExchange e τ₁ σ₁).app M).app N) (((productExchange e τ₂ σ₂).app M).app N) _
    (productExchange_comp e M hi hi' N) (productExchange_comp_id e τ₂ σ₂ M hp hp' N)
    (productExchange_comp e M hq hq' N)

/-- Products carry cuts to cuts where a functor equal to the first does. -/
theorem mapExactFunctor_cutClass_productExchange_of_eq (M : A) (N : B)
    [(H.flip.obj N).Additive] [PreservesFiniteLimits (H.flip.obj N)]
    [PreservesFiniteColimits (H.flip.obj N)] {P' : A ⥤ C} (hP' : P' = P)
    {t₁ : P₁ ⋙ P' ⟶ P' ⋙ Q₁} {t₂ : P₂ ⋙ P' ⟶ P' ⋙ Q₂} {t₃ : P₃ ⋙ P' ⟶ P' ⋙ Q₃}
    (h₁ : t₁ ≍ τ₁) (h₂ : t₂ ≍ τ₂) (h₃ : t₃ ≍ τ₃)
    (hi : P'.map (i.app M) ≫ t₂.app M = t₁.app M ≫ i'.app (P'.obj M))
    (hp : t₂.app M ≫ p'.app (P'.obj M) = P'.map (p.app M))
    (hq : P'.map (q.app M) ≫ t₃.app M = t₁.app M ≫ q'.app (P'.obj M))
    (hi' : ∀ a b, (T.map (i'.app a)).app b ≫ (σ₂.app a).app b =
      (σ₁.app a).app b ≫ i'.app ((T.obj a).obj b))
    (hp' : ∀ a b, (σ₂.app a).app b ≫ p'.app ((T.obj a).obj b) = (T.map (p'.app a)).app b)
    (hq' : ∀ a b, (T.map (q'.app a)).app b ≫ (σ₃.app a).app b =
      (σ₁.app a).app b ≫ q'.app ((T.obj a).obj b)) :
    ((cutClass hP q M).mapExactFunctor (H.flip.obj N)).comp
        (Ext.mk₀ (((productExchange e τ₃ σ₃).app M).app N)) (add_zero 1) =
      cutClass hQ q' ((H.obj M).obj N) := by
  subst hP'
  cases h₁
  cases h₂
  cases h₃
  exact mapExactFunctor_cutClass_productExchange e hP q hQ q' t₃ σ₃ M N hi hp hq hi' hp' hq'

end Class

section Swap

variable {Q₁ Q₂ Q₀ : C}

/-- **`(A ⊗ Q) ⊗ B ⟶ (A ⊗ B) ⊗ Q` as a transformation of bifunctors**, from maps natural in the
outer factors. -/
def swapTransOf {Q : C}
    (σ : ∀ a b, (T.obj ((T.obj a).obj Q)).obj b ⟶ (T.obj ((T.obj a).obj b)).obj Q)
    (h₁ : ∀ a {b b'} (γ : b ⟶ b'), (T.obj ((T.obj a).obj Q)).map γ ≫ σ a b' =
      σ a b ≫ (T.map ((T.obj a).map γ)).app Q)
    (h₂ : ∀ {a a'} (α : a ⟶ a') b, (T.map ((T.map α).app Q)).app b ≫ σ a' b =
      σ a b ≫ (T.map ((T.map α).app b)).app Q) :
    T.flip.obj Q ⋙ T ⟶ T ⋙ (Functor.whiskeringRight C C C).obj (T.flip.obj Q) where
  app a := { app := σ a, naturality := fun _ _ γ => h₁ a γ }
  naturality _ _ α := NatTrans.ext <| funext fun b => h₂ α b

/-- Such transformations are invertible where the maps are. -/
theorem isIso_swapTransOf {Q : C} (σ) [∀ a b, IsIso (σ a b)] (h₁) (h₂) :
    IsIso (swapTransOf (T := T) (Q := Q) σ h₁ h₂) :=
  have : ∀ a b, IsIso (((swapTransOf σ h₁ h₂).app a).app b) := fun a b =>
    inferInstanceAs (IsIso (σ a b))
  have : ∀ a, IsIso ((swapTransOf σ h₁ h₂).app a) := fun _ => NatIso.isIso_of_isIso_app _
  NatIso.isIso_of_isIso_app _

/-- They commute with maps of the middle factor where the maps do. -/
theorem swapTransOf_comp (σ₁) (h₁₁) (h₁₂) (σ₂) (h₂₁) (h₂₂) (ψ : Q₁ ⟶ Q₂) (a b : C)
    (h : (T.map ((T.obj a).map ψ)).app b ≫ σ₂ a b =
      σ₁ a b ≫ (T.obj ((T.obj a).obj b)).map ψ) :
    (T.map ((T.flip.map ψ).app a)).app b ≫ ((swapTransOf σ₂ h₂₁ h₂₂).app a).app b =
      ((swapTransOf σ₁ h₁₁ h₁₂).app a).app b ≫ (T.flip.map ψ).app ((T.obj a).obj b) :=
  h

/-- They commute with evaluations to a unit where the maps do. -/
theorem swapTransOf_evaluation (η : 𝟭 C ≅ T.flip.obj Q₀) (σ₁) (h₁₁) (h₁₂)
    (σ₀ : ∀ a b, (T.obj ((T.obj a).obj Q₀)).obj b ⟶ (T.obj ((T.obj a).obj b)).obj Q₀)
    (ψ : Q₁ ⟶ Q₀) (a b : C)
    (h : (T.map ((T.obj a).map ψ)).app b ≫ σ₀ a b =
      σ₁ a b ≫ (T.obj ((T.obj a).obj b)).map ψ)
    (hη : (T.map (η.hom.app a)).app b ≫ σ₀ a b = η.hom.app ((T.obj a).obj b)) :
    ((swapTransOf σ₁ h₁₁ h₁₂).app a).app b ≫
        (T.flip.map ψ ≫ η.inv).app ((T.obj a).obj b) =
      (T.map ((T.flip.map ψ ≫ η.inv).app a)).app b := by
  change σ₁ a b ≫ (T.obj ((T.obj a).obj b)).map ψ ≫ η.inv.app _ =
    (T.map ((T.obj a).map ψ ≫ η.inv.app a)).app b
  rw [← Category.assoc, ← h, Category.assoc, Functor.map_comp, NatTrans.comp_app]
  exact congrArg (_ ≫ ·) (comp_inv_eq_of_hom_comp ((T.mapIso (η.app a)).app b)
    (η.app ((T.obj a).obj b)) hη)

/-- The same for a unit given by maps. -/
theorem swapTransOf_evaluation_of_eq (η : 𝟭 C ≅ T.flip.obj Q₀) {u : ∀ a : C, a ⟶ (T.obj a).obj Q₀}
    (hu : ∀ a, η.hom.app a = u a) (σ₁) (h₁₁) (h₁₂)
    (σ₀ : ∀ a b, (T.obj ((T.obj a).obj Q₀)).obj b ⟶ (T.obj ((T.obj a).obj b)).obj Q₀)
    (ψ : Q₁ ⟶ Q₀) (a b : C)
    (h : (T.map ((T.obj a).map ψ)).app b ≫ σ₀ a b =
      σ₁ a b ≫ (T.obj ((T.obj a).obj b)).map ψ)
    (hη : (T.map (u a)).app b ≫ σ₀ a b = u ((T.obj a).obj b)) :
    ((swapTransOf σ₁ h₁₁ h₁₂).app a).app b ≫
        (T.flip.map ψ ≫ η.inv).app ((T.obj a).obj b) =
      (T.map ((T.flip.map ψ ≫ η.inv).app a)).app b :=
  swapTransOf_evaluation η σ₁ h₁₁ h₁₂ σ₀ ψ a b h (by rw [hu, hu]; exact hη)

end Swap

end Formal

attribute [local instance] sectionsAlgebra

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] [CharZero k]

section Swap

variable {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {Q Q₁ Q₂ A A' : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- The exchange is natural in the last factor. -/
theorem tensorMiddleSwap_naturality_right {B B' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (γ : B ⟶ B') :
    ((tensorFunctor X).obj (((tensorFunctor X).obj A).obj Q)).map γ ≫ tensorMiddleSwap A Q B' =
      tensorMiddleSwap A Q B ≫
        ((tensorFunctor X).map (((tensorFunctor X).obj A).map γ)).app Q := by
  have h := tensorMiddleSwap_naturality (𝟙 A) (𝟙 Q) γ
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
    Category.comp_id] at h
  exact h

/-- The exchange is natural in the first factor. -/
theorem tensorMiddleSwap_naturality_left (α : A ⟶ A')
    (B : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    ((tensorFunctor X).map (((tensorFunctor X).map α).app Q)).app B ≫ tensorMiddleSwap A' Q B =
      tensorMiddleSwap A Q B ≫
        ((tensorFunctor X).map (((tensorFunctor X).map α).app B)).app Q := by
  have h := tensorMiddleSwap_naturality α (𝟙 Q) (𝟙 B)
  simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h

/-- The exchange is natural in the middle factor. -/
theorem tensorMiddleSwap_naturality_middle (ψ : Q₁ ⟶ Q₂)
    (A B : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    ((tensorFunctor X).map (((tensorFunctor X).obj A).map ψ)).app B ≫ tensorMiddleSwap A Q₂ B =
      tensorMiddleSwap A Q₁ B ≫
        ((tensorFunctor X).obj (((tensorFunctor X).obj A).obj B)).map ψ := by
  have h := tensorMiddleSwap_naturality (𝟙 A) ψ (𝟙 B)
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
    Category.comp_id] at h
  exact h

variable (Q) in
/-- **`(A ⊗ Q) ⊗ B ⟶ (A ⊗ B) ⊗ Q`, natural in `A` and `B`.** -/
def tensorMiddleSwapTrans :
    (tensorFunctor X).flip.obj Q ⋙ tensorFunctor X ⟶ tensorFunctor X ⋙
      (Functor.whiskeringRight _ _ _).obj ((tensorFunctor X).flip.obj Q) :=
  swapTransOf (fun A B => tensorMiddleSwap A Q B)
    (fun _ _ _ γ => tensorMiddleSwap_naturality_right γ)
    (fun α B => tensorMiddleSwap_naturality_left α B)

instance isIso_tensorMiddleSwapTrans : IsIso (tensorMiddleSwapTrans Q) :=
  isIso_swapTransOf _ _ _

/-- The swaps commute with maps of the middle factors. -/
theorem tensorMiddleSwapTrans_comp (ψ : Q₁ ⟶ Q₂)
    (A B : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    ((tensorFunctor X).map (((tensorFunctor X).flip.map ψ).app A)).app B ≫
        ((tensorMiddleSwapTrans Q₂).app A).app B =
      ((tensorMiddleSwapTrans Q₁).app A).app B ≫
        ((tensorFunctor X).flip.map ψ).app (((tensorFunctor X).obj A).obj B) :=
  swapTransOf_comp _ _ _ _ _ _ ψ A B (tensorMiddleSwap_naturality_middle ψ A B)

/-- The swaps commute with transformations equal to maps of the middle factors. -/
theorem tensorMiddleSwapTrans_comp_of_eq {R₁ R₂ : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf X)}
    (h₁ : R₁ = (tensorFunctor X).flip.obj Q₁) (h₂ : R₂ = (tensorFunctor X).flip.obj Q₂)
    {η : R₁ ⟶ R₂} {ψ : Q₁ ⟶ Q₂} (hη : η ≍ (tensorFunctor X).flip.map ψ)
    {σ₁ : R₁ ⋙ tensorFunctor X ⟶ tensorFunctor X ⋙ (Functor.whiskeringRight _ _ _).obj R₁}
    {σ₂ : R₂ ⋙ tensorFunctor X ⟶ tensorFunctor X ⋙ (Functor.whiskeringRight _ _ _).obj R₂}
    (hσ₁ : σ₁ ≍ tensorMiddleSwapTrans Q₁) (hσ₂ : σ₂ ≍ tensorMiddleSwapTrans Q₂)
    (A B : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    ((tensorFunctor X).map (η.app A)).app B ≫ (σ₂.app A).app B =
      (σ₁.app A).app B ≫ η.app (((tensorFunctor X).obj A).obj B) := by
  subst h₁ h₂
  cases hη
  cases hσ₁
  cases hσ₂
  exact tensorMiddleSwapTrans_comp ψ A B

/-- The swaps commute with the inclusions in the extensions. -/
theorem tensorMiddleSwapTrans_inclusion (s : Γ(X.left, ⊤))
    (A B : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    ((tensorFunctor X).map ((localisationInclusion s).app A)).app B ≫
        ((tensorMiddleSwapTrans (localExtension s)).app A).app B =
      ((tensorMiddleSwapTrans (localFunctions s)).app A).app B ≫
        (localisationInclusion s).app (((tensorFunctor X).obj A).obj B) :=
  tensorMiddleSwapTrans_comp_of_eq (R₁ := localisation s) (R₂ := localisationExtension s)
    (η := localisationInclusion s) (σ₁ := tensorMiddleSwapTrans (localFunctions s))
    (σ₂ := tensorMiddleSwapTrans (localExtension s)) rfl rfl (ψ := localExtensionInclusion s)
    HEq.rfl HEq.rfl HEq.rfl A B

/-- The swaps commute with the projections to the targets of the cuts. -/
theorem tensorMiddleSwapTrans_projection (s : Γ(X.left, ⊤))
    (A B : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    ((tensorFunctor X).map ((cutProjection s).app A)).app B ≫
        ((tensorMiddleSwapTrans (localQuotient s)).app A).app B =
      ((tensorMiddleSwapTrans (localFunctions s)).app A).app B ≫
        (cutProjection s).app (((tensorFunctor X).obj A).obj B) :=
  tensorMiddleSwapTrans_comp_of_eq (R₁ := localisation s) (R₂ := cutTarget s)
    (η := cutProjection s) (σ₁ := tensorMiddleSwapTrans (localFunctions s))
    (σ₂ := tensorMiddleSwapTrans (localQuotient s)) rfl rfl (ψ := cutQuotient s)
    HEq.rfl HEq.rfl HEq.rfl A B

/-- The swap commutes with transformations equal to maps of the middle factor to the unit. -/
theorem tensorMiddleSwapTrans_evaluation_of_eq
    {R₁ : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf X)}
    (h₁ : R₁ = (tensorFunctor X).flip.obj Q₁) {ε : R₁ ⟶ 𝟭 _} {ψ : Q₁ ⟶ structureModule X}
    (hε : ε ≍ (tensorFunctor X).flip.map ψ ≫ (tensorFunctorUnit (X := X)).inv)
    {σ : R₁ ⋙ tensorFunctor X ⟶ tensorFunctor X ⋙ (Functor.whiskeringRight _ _ _).obj R₁}
    (hσ : σ ≍ tensorMiddleSwapTrans Q₁) (A B : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    (σ.app A).app B ≫ ε.app (((tensorFunctor X).obj A).obj B) =
      ((tensorFunctor X).map (ε.app A)).app B := by
  subst h₁
  cases hε
  cases hσ
  exact swapTransOf_evaluation_of_eq tensorFunctorUnit (u := fun A => tensorFunctorUnitHom A)
    (fun _ => rfl) _ _ _ (fun A B => tensorMiddleSwap A (structureModule X) B) ψ A B
    (tensorMiddleSwap_naturality_middle ψ A B) tensorFunctorUnit_middleSwap

/-- The swap commutes with the evaluations. -/
theorem tensorMiddleSwapTrans_evaluation (s : Γ(X.left, ⊤))
    (A B : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    ((tensorMiddleSwapTrans (localExtension s)).app A).app B ≫
        (localisationEvaluation s).app (((tensorFunctor X).obj A).obj B) =
      ((tensorFunctor X).map ((localisationEvaluation s).app A)).app B :=
  tensorMiddleSwapTrans_evaluation_of_eq (R₁ := localisationExtension s)
    (ε := localisationEvaluation s) (σ := tensorMiddleSwapTrans (localExtension s)) rfl
    (ψ := localExtensionEvaluation s) HEq.rfl HEq.rfl A B

end Swap

section General

variable {X Y W : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth W.hom] {g : W ⟶ X}
  {h : W ⟶ Y}
  {H : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf W)}
  (e : H = (transferBimodule g).sheafTensorOnSheaves ⋙
    tensorFunctor W ⋙ (Functor.whiskeringLeft _ _ _).obj
      (transferBimodule h).sheafTensorOnSheaves)
  (s : Γ(X.left, ⊤))

/-- A product of inverse images commutes with the targets of the cuts. -/
def cutTargetExchangeOf :
    cutTarget s ⋙ H ≅
      H ⋙ (Functor.whiskeringRight _ _ _).obj (cutTarget (g.left.appTop s)) :=
  haveI := isIso_cutTargetPullback g s
  haveI := isIso_tensorMiddleSwapTrans (X := W) (Q := localQuotient (g.left.appTop s))
  haveI := isIso_productExchange e (cutTargetPullback g s)
    (tensorMiddleSwapTrans (localQuotient (g.left.appTop s)))
  asIso (productExchange e (cutTargetPullback g s)
    (tensorMiddleSwapTrans (localQuotient (g.left.appTop s))))

variable [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasExt.{w'} (SheafOfModules.{u} (differentialOperatorSheaf W))]

/-- A product of inverse images carries the cut of a module to the cut of its product. -/
theorem mapExactFunctor_cut_of_eq
    {E : cutTarget s ⋙ H ≅ H ⋙ (Functor.whiskeringRight _ _ _).obj (cutTarget (g.left.appTop s))}
    (hE : E = cutTargetExchangeOf e s) (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) [(H.flip.obj N).Additive]
    [PreservesFiniteLimits (H.flip.obj N)] [PreservesFiniteColimits (H.flip.obj N)] :
    ((cut s M).mapExactFunctor (H.flip.obj N)).comp
        (Ext.mk₀ ((E.hom.app M).app N)) (add_zero 1) =
      cut (g.left.appTop s) ((H.obj M).obj N) := by
  subst hE
  exact mapExactFunctor_cutClass_productExchange_of_eq e (P' := modulePullback g)
    (σ₁ := tensorMiddleSwapTrans (localFunctions (g.left.appTop s)))
    (σ₂ := tensorMiddleSwapTrans (localExtension (g.left.appTop s)))
    (shortExact_localisationSequence s) (cutProjection s)
    (shortExact_localisationSequence (g.left.appTop s)) (cutProjection (g.left.appTop s))
    (τ₁ := localisationPullback g s) (τ₂ := localisationExtensionPullback g s)
    (cutTargetPullback g s) (tensorMiddleSwapTrans (localQuotient (g.left.appTop s))) M N
    rfl (t₁ := localisationPullback g s) (t₂ := localisationExtensionPullback g s)
    (t₃ := cutTargetPullback g s) HEq.rfl HEq.rfl HEq.rfl
    (localisationExtensionPullback_inclusion g s M)
    (localisationExtensionPullback_evaluation g s M)
    (cutTargetPullback_projection g s M)
    (tensorMiddleSwapTrans_inclusion (g.left.appTop s))
    (tensorMiddleSwapTrans_evaluation (g.left.appTop s))
    (tensorMiddleSwapTrans_projection (g.left.appTop s))

end General

variable {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  (Y : Over (Spec (CommRingCat.of k))) [Smooth (X ⨯ Y).hom]

omit [CharZero k] [Smooth X.hom] [Smooth (X ⨯ Y).hom] in
/-- The external product through the tensor product over the functions. -/
theorem externalProduct_eq_comp :
    externalProduct X Y = (transferBimodule (prod.fst : X ⨯ Y ⟶ X)).sheafTensorOnSheaves ⋙
      tensorFunctor (X ⨯ Y) ⋙ (Functor.whiskeringLeft _ _ _).obj
        (transferBimodule (prod.snd : X ⨯ Y ⟶ Y)).sheafTensorOnSheaves :=
  externalProduct_eq.trans (curryProd_eq _ _ _)

end SatakePackage.LanglandsSatake

end
