/-
The balancing of the product of two categories of bimodule endofunctors.
-/
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.BalancedTransform
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndHom
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndProduct
import Canon.TensorCat.BimoduleEndBimodule
import Canon.TensorCat.CentralBimoduleProduct

/-!
# The balancing of the product of endofunctor categories

* `TensorCat.FinBimodCat.Composite.endBalancing`: for a central object `b` of the middle
  category, the isomorphism `(x ⊙ᵣ b) ⊠ y ≅ x ⊠ (b ⊙ₗ y)` of induced endofunctors.
-/

noncomputable section

namespace TensorCat.FinBimodCat.Composite

open CategoryTheory MonoidalCategory BalancedFunctor

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, v, v} k} {M : FinBimodCat k A B}
  {N : FinBimodCat k B C} {P : FinBimodCat k A C} (c : Composite M N P)

/-- The endofunctor `m ↦ (𝟙 ⊙ₗ m) ⊙ᵣ b` of `M` of a central object `b` of `B`. -/
def rightFactor (M : FinBimodCat k A B) (b : Center B.carrier) : M ⟶ M :=
  M.actCenterObj (𝟙_ _) ≫ M.actCenterRightObj b

/-- The endofunctor `n ↦ (b ⊙ₗ n) ⊙ᵣ 𝟙` of `N` of a central object `b` of `B`. -/
def leftFactor (N : FinBimodCat k B C) (b : Center B.carrier) : N ⟶ N :=
  N.actCenterObj b ≫ N.actCenterRightObj (𝟙_ _)

variable (x : M ⟶ M) (b : Center B.carrier) (y : N ⟶ N)

/-- `x ⊙ᵣ b ⟶ x ≫ (- ⊙ᵣ b)`. -/
def leftTranslate : rightFactor M b ≫ x ⟶ x ≫ M.actCenterRightObj b :=
  Bicategory.whiskerRight (Bicategory.whiskerRight M.actCenterUnitIso.inv (M.actCenterRightObj b) ≫
      (Bicategory.leftUnitor (M.actCenterRightObj b)).hom) x ≫
    (M.actCenterRightBraidIso b x).hom

/-- `y ≫ (b ⊙ₗ -) ⟶ b ⊙ₗ y`. -/
def rightTranslate : y ≫ N.actCenterObj b ⟶ y ≫ leftFactor N b :=
  Bicategory.whiskerLeft y ((Bicategory.rightUnitor (N.actCenterObj b)).inv ≫
    Bicategory.whiskerLeft (N.actCenterObj b) N.actCenterRightUnitIso.hom)

variable {x b} in
/-- Naturality of `leftTranslate`, in components. -/
theorem leftTranslate_square {x' : M ⟶ M} (f : x ⟶ x') {b' : Center B.carrier} (g : b ⟶ b')
    (m : M.carrier) :
    (f.1.app ((𝟙_ A.carrier ⊙ₗ m) ⊙ᵣ b.1) ≫ x'.toFunctor.map ((𝟙_ A.carrier ⊙ₗ m) ⊴ᵣ g.f)) ≫
        x'.toFunctor.map ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ b'.1) ≫
          δᵣ x'.toFunctor m b'.1 =
      (x.toFunctor.map ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ b.1) ≫
        δᵣ x.toFunctor m b.1) ≫ (f.1.app m ⊙ᵣₘ g.f) := by
  simp only [Category.assoc, MonoidalRightAction.actionHom_def]
  rw [reassoc_of% (f.2.2 m b.1), f.1.naturality_assoc, ← Functor.map_comp_assoc,
    ← δᵣ_naturality_right x'.toFunctor m g.f, ← Functor.map_comp_assoc,
    MonoidalRightAction.action_exchange]

/-- The balancing as a morphism. -/
def endBalancingHom : c.endProd (rightFactor M b ≫ x) y ⟶ c.endProd x (y ≫ leftFactor N b) :=
  ((c.isInducedIso_endProdIso _ _).existsUnique_hom
    (c.isInducedIso_endProdIso x (y ≫ leftFactor N b))
    (c.functor.isBalancedFamily_transform (isModuleFamily_app (leftTranslate x b))
      (isActionFamily_app (rightTranslate b y)))
    (c.functor.isOuterCompatible_transform c.isBimoduleBalanced
      (isLeftCompatible_app (leftTranslate x b))
      (isRightCompatible_app (rightTranslate b y)))).choose

/-- The balancing morphism at a universal object, in terms of the balancing and the lineators. -/
@[reassoc]
theorem endBalancingHom_app (m : M.carrier) (n : N.carrier) :
    (c.endBalancingHom x b y).1.app ((c.functor.functor.obj m).obj n) =
      (c.endProdIso (rightFactor M b ≫ x) y m n).hom ≫
        (c.functor.functor.map (x.toFunctor.map ((λₗ m).hom ⊵ᵣ b.1) ≫
          δᵣ x.toFunctor m b.1)).app (y.toFunctor.obj n) ≫
          (c.functor.balancing (x.toFunctor.obj m) b.1 (y.toFunctor.obj n)).hom ≫
            (c.functor.functor.obj (x.toFunctor.obj m)).map
              (ρᵣ (b.1 ⊙ₗ y.toFunctor.obj n)).inv ≫
              (c.endProdIso x (y ≫ leftFactor N b) m n).inv := by
  have h := ((c.isInducedIso_endProdIso _ _).existsUnique_hom
    (c.isInducedIso_endProdIso x (y ≫ leftFactor N b))
    (c.functor.isBalancedFamily_transform (isModuleFamily_app (leftTranslate x b))
      (isActionFamily_app (rightTranslate b y)))
    (c.functor.isOuterCompatible_transform c.isBimoduleBalanced
      (isLeftCompatible_app (leftTranslate x b))
      (isRightCompatible_app (rightTranslate b y)))).choose_spec.1 m n
  rw [Iso.inv_comp_eq, ← Iso.eq_comp_inv] at h
  refine h.trans ?_
  have h1 : (leftTranslate x b).1.app m =
      x.toFunctor.map ((λₗ m).hom ⊵ᵣ b.1) ≫ δᵣ x.toFunctor m b.1 :=
    congrArg (fun t => x.toFunctor.map t ≫ δᵣ x.toFunctor m b.1) (Category.comp_id _)
  have h2 : (rightTranslate b y).1.app n = (ρᵣ (b.1 ⊙ₗ y.toFunctor.obj n)).inv :=
    Category.id_comp _
  simp only [transform, h1, h2, Category.assoc]
  rfl

/-- The balancing morphism is an isomorphism. -/
instance isIso_endBalancingHom : IsIso (c.endBalancingHom x b y) :=
  c.endHom_isIso _ fun m n => by
    rw [endBalancingHom_app]
    have : IsIso ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ b.1) :=
      (((MonoidalRightAction.curriedAction B.carrier M.carrier).obj b.1).mapIso
        (λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m)).isIso_hom
    have : IsIso (δᵣ x.toFunctor m b.1) := ⟨μᵣ x.toFunctor m b.1,
      Functor.RightLinear.δᵣ_comp_μᵣ _ _ _, Functor.RightLinear.μᵣ_comp_δᵣ _ _ _⟩
    have : IsIso ((c.functor.functor.map (x.toFunctor.map
        ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ b.1) ≫
        δᵣ x.toFunctor m b.1)).app (y.toFunctor.obj n)) := inferInstance
    exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' this (IsIso.comp_isIso' inferInstance
      (IsIso.comp_isIso' inferInstance (Iso.isIso_inv _))))

/-- The balancing `(x ⊙ᵣ b) ⊠ y ≅ x ⊠ (b ⊙ₗ y)`. -/
def endBalancing : c.endProd (rightFactor M b ≫ x) y ≅ c.endProd x (y ≫ leftFactor N b) :=
  asIso (c.endBalancingHom x b y)

/-- The balancing is natural, in the form used below: for squares `φ ≫ p' = p ≫ (f ⊙ g)` and
`(g ⊙ h) ≫ r' = r ≫ ψ`. -/
theorem balancing_square {a a' X X' : M.carrier} {d d' : B.carrier} {z z' W W' : N.carrier}
    {φ : X ⟶ X'} {p : X ⟶ a ⊙ᵣ d} {p' : X' ⟶ a' ⊙ᵣ d'} {f : a ⟶ a'} {g : d ⟶ d'}
    {h : z ⟶ z'} {r : d ⊙ₗ z ⟶ W} {r' : d' ⊙ₗ z' ⟶ W'} {ψ : W ⟶ W'}
    (hp : φ ≫ p' = p ≫ (f ⊙ᵣₘ g)) (hr : (g ⊙ₗₘ h) ≫ r' = r ≫ ψ) :
    (c.functor.functor.map φ).app z ≫ (c.functor.functor.obj X').map h ≫
        (c.functor.functor.map p').app z' ≫ (c.functor.balancing a' d' z').hom ≫
          (c.functor.functor.obj a').map r' =
      ((c.functor.functor.map p).app z ≫ (c.functor.balancing a d z).hom ≫
        (c.functor.functor.obj a).map r) ≫
          (c.functor.functor.map f).app W ≫ (c.functor.functor.obj a').map ψ := by
  simp only [Category.assoc]
  rw [NatTrans.naturality_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp, hp,
    Functor.map_comp, NatTrans.comp_app_assoc,
    reassoc_of% (c.functor.balancing_naturality f g h), NatTrans.naturality_assoc,
    ← Functor.map_comp, hr, Functor.map_comp]

/-- Two paths that agree still agree after cancelling an isomorphism in the second. -/
private theorem comp_cancel {D : Type*} [Category D] {X₀ X₁ X₂ X₃ X₄ X₅ Y₁ Y₂ Y₃ Y₄ E Z : D}
    {p₁ : X₀ ⟶ X₁} {p₂ : X₁ ⟶ X₂} {p₃ : X₂ ⟶ X₃} {p₄ : X₃ ⟶ X₄} {p₅ : X₄ ⟶ X₅}
    {q₁ : X₀ ⟶ Y₁} {q₂ : Y₁ ⟶ Y₂} {q₃ : Y₂ ⟶ Y₃} {q₄ : Y₃ ⟶ Y₄} {q₅ : Y₄ ⟶ X₅}
    (e : E ≅ Y₃) (z : X₅ ⟶ Z)
    (h : p₁ ≫ p₂ ≫ p₃ ≫ p₄ ≫ p₅ = (q₁ ≫ q₂ ≫ q₃) ≫ q₄ ≫ q₅) :
    p₁ ≫ p₂ ≫ p₃ ≫ p₄ ≫ p₅ ≫ z = (q₁ ≫ q₂ ≫ q₃ ≫ e.inv) ≫ e.hom ≫ q₄ ≫ q₅ ≫ z := by
  simp [reassoc_of% h]

/-- Cancelling an isomorphism in a path. -/
private theorem triangle_cancel {D : Type*} [Category D] {X₀ X₁ X₂ X₃ Y E Z Z' : D} {p₁ : X₀ ⟶ X₁}
    {p₂ : X₁ ⟶ X₂} {p₃ : X₂ ⟶ X₃} {q : X₀ ⟶ Y} {r : X₃ ⟶ Y} (s : Z ⟶ X₀)
    (e : E ≅ X₃) (z : Y ⟶ Z') (h : p₁ ≫ p₂ ≫ p₃ ≫ r = q) :
    (s ≫ p₁ ≫ p₂ ≫ p₃ ≫ e.inv) ≫ e.hom ≫ r ≫ z = s ≫ q ≫ z := by
  simp [← h]

/-- The unitors and the balancing. -/
theorem unit_square {x : M ⟶ M} {m : M.carrier} {z : N.carrier}
    {φ : x.toFunctor.obj ((𝟙_ A.carrier ⊙ₗ m) ⊙ᵣ 𝟙_ B.carrier) ⟶ x.toFunctor.obj m}
    {ψ : (𝟙_ B.carrier ⊙ₗ z) ⊙ᵣ 𝟙_ C.carrier ⟶ z}
    (hψ : ψ = (ρᵣ (𝟙_ B.carrier ⊙ₗ z)).hom ≫ (λₗ z).hom)
    (hφ : φ = x.toFunctor.map
      ((ρᵣ (𝟙_ A.carrier ⊙ₗ m)).hom ≫ (λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom)) :
    (c.functor.functor.map (x.toFunctor.map
        ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ 𝟙_ B.carrier) ≫
          δᵣ x.toFunctor m (𝟙_ B.carrier))).app z ≫
      (c.functor.balancing (x.toFunctor.obj m) (𝟙_ B.carrier) z).hom ≫
        (c.functor.functor.obj (x.toFunctor.obj m)).map (ρᵣ (𝟙_ B.carrier ⊙ₗ z)).inv ≫
          (c.functor.functor.obj (x.toFunctor.obj m)).map ψ =
      (c.functor.functor.map φ).app z := by
  subst hψ hφ
  rw [← Functor.map_comp, Iso.inv_hom_id_assoc, c.functor.triangle, ← NatTrans.comp_app,
    ← Functor.map_comp]
  congr 2
  simp

/-- The balancing is natural, stated for morphisms `φ`, `ψ` with the components of `f ⊙ᵣₘ g`
and `g ⊙ₗₘ h`. -/
theorem endBalancing_naturality {x x' : M ⟶ M} (f : x ⟶ x') {b b' : Center B.carrier}
    (g : b ⟶ b') {y y' : N ⟶ N} (h : y ⟶ y') (φ : rightFactor M b ≫ x ⟶ rightFactor M b' ≫ x')
    (hφ : ∀ m, φ.1.app m = f.1.app ((𝟙_ A.carrier ⊙ₗ m) ⊙ᵣ b.1) ≫
      x'.toFunctor.map ((𝟙_ A.carrier ⊙ₗ m) ⊴ᵣ g.f))
    (ψ : y ≫ leftFactor N b ⟶ y' ≫ leftFactor N b')
    (hψ : ∀ n, ψ.1.app n = (g.f ⊙ₗₘ h.1.app n) ⊵ᵣ 𝟙_ C.carrier) :
    c.endProdMap φ (𝟙 y) ≫ c.endProdMap (𝟙 _) h ≫ (c.endBalancing x' b' y').hom =
      (c.endBalancing x b y).hom ≫ c.endProdMap f (𝟙 _) ≫ c.endProdMap (𝟙 x') ψ :=
  c.endHom_ext fun m n => by
    simp only [comp₂_val_app, endProdMap_app, endBalancing, asIso_hom, endBalancingHom_app,
      id₂_val_app, Category.assoc, Iso.inv_hom_id_assoc, CategoryTheory.Functor.map_id,
      NatTrans.id_app, Category.id_comp]
    congr 1
    have := c.balancing_square (h := h.1.app n) (f := f.1.app m) (g := g.f) (φ := φ.1.app m)
      (p := x.toFunctor.map ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ b.1) ≫ δᵣ x.toFunctor m b.1)
      (p' := x'.toFunctor.map ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ b'.1) ≫
        δᵣ x'.toFunctor m b'.1)
      (r := (ρᵣ (b.1 ⊙ₗ y.toFunctor.obj n)).inv) (r' := (ρᵣ (b'.1 ⊙ₗ y'.toFunctor.obj n)).inv)
      (ψ := ψ.1.app n)
      (by rw [hφ]; exact leftTranslate_square f g m)
      (by rw [hψ]; simp)
    exact comp_cancel (c.endProdIso x (y ≫ leftFactor N b) m n)
      (c.endProdIso x' (y' ≫ leftFactor N b') m n).inv this

/-- The triangle, stated for morphisms `φ`, `ψ` with the components of the unitors. -/
theorem endBalancing_triangle (x : M ⟶ M) (y : N ⟶ N) (φ : rightFactor M (𝟙_ _) ≫ x ⟶ x)
    (hφ : ∀ m, φ.1.app m = x.toFunctor.map
      ((ρᵣ (𝟙_ A.carrier ⊙ₗ m)).hom ≫ (λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom))
    (ψ : y ≫ leftFactor N (𝟙_ _) ⟶ y)
    (hψ : ∀ n, ψ.1.app n =
      (ρᵣ (𝟙_ B.carrier ⊙ₗ y.toFunctor.obj n)).hom ≫ (λₗ (y.toFunctor.obj n)).hom) :
    (c.endBalancing x (𝟙_ _) y).hom ≫ c.endProdMap (𝟙 x) ψ = c.endProdMap φ (𝟙 y) :=
  c.endHom_ext fun m n => by
    simp only [comp₂_val_app, endProdMap_app, endBalancing, asIso_hom, endBalancingHom_app,
      id₂_val_app, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
    exact triangle_cancel _ (c.endProdIso x (y ≫ leftFactor N (𝟙_ _)) m n) _
      (c.unit_square (x := x) (hψ n) (hφ m))

/-- The two ways from `m ⊙ᵣ (d ⊗ d')` to `(m ⊙ᵣ d) ⊙ᵣ d'` through an isomorphism `σ`. -/
private theorem translate_assoc_aux {m : M.carrier} {d d' : B.carrier} (σ : d ⊗ d' ≅ d' ⊗ d)
    {ρ : (𝟙_ A.carrier ⊙ₗ m) ⊙ᵣ (d ⊗ d') ⟶
      (𝟙_ A.carrier ⊙ₗ ((𝟙_ A.carrier ⊙ₗ m) ⊙ᵣ d')) ⊙ᵣ d}
    (hρ : ρ ≫ (λₗ ((𝟙_ A.carrier ⊙ₗ m) ⊙ᵣ d')).hom ⊵ᵣ d ≫
        ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ d') ⊵ᵣ d =
      (λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ (d ⊗ d') ≫ m ⊴ᵣ σ.hom ≫ (αᵣ m d' d).hom) :
    ρ ≫ ((𝟙_ A.carrier ⊴ₗ ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ d') ≫
          (BimoduleCategory.middleAssocIso (𝟙_ A.carrier) m d').inv) ⊵ᵣ d) ≫
        (αᵣ (𝟙_ A.carrier ⊙ₗ m) d' d).inv ≫ (𝟙_ A.carrier ⊙ₗ m) ⊴ᵣ σ.inv ≫
          (αᵣ (𝟙_ A.carrier ⊙ₗ m) d d').hom =
      (αᵣ (𝟙_ A.carrier ⊙ₗ m) d d').hom := by
  rw [← cancel_mono (((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ d) ⊵ᵣ d')]
  have e1 : (𝟙_ A.carrier ⊴ₗ ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ d') ≫
        (BimoduleCategory.middleAssocIso (𝟙_ A.carrier) m d').inv) ≫
          ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ d') =
      (λₗ ((𝟙_ A.carrier ⊙ₗ m) ⊙ᵣ d')).hom ≫
        ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ d') := by
    simp [← BimoduleCategory.triangle_left]
  have e2 : (αᵣ (𝟙_ A.carrier ⊙ₗ m) d' d).inv ≫
        (𝟙_ A.carrier ⊙ₗ m) ⊴ᵣ σ.inv ≫
          (αᵣ (𝟙_ A.carrier ⊙ₗ m) d d').hom ≫
            ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ d) ⊵ᵣ d' =
      ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ d') ⊵ᵣ d ≫
        (αᵣ m d' d).inv ≫ m ⊴ᵣ σ.inv ≫ (αᵣ m d d').hom := by
    have a1 : (αᵣ (𝟙_ A.carrier ⊙ₗ m) d d').hom ≫
          ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ d) ⊵ᵣ d' =
        (λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ (d ⊗ d') ≫ (αᵣ m d d').hom := by simp
    have a2 : (αᵣ (𝟙_ A.carrier ⊙ₗ m) d' d).inv ≫
          (λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ (d' ⊗ d) =
        ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ d') ⊵ᵣ d ≫ (αᵣ m d' d).inv := by simp
    rw [a1, MonoidalRightAction.action_exchange_assoc, reassoc_of% a2]
  simp only [Category.assoc]
  rw [e2, ← MonoidalRightAction.comp_actionHomLeft_assoc, e1]
  simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
  rw [reassoc_of% hρ]
  simp

/-- Associativity of the lineator, precomposed with unitors. -/
private theorem δᵣ_assoc_aux (x : M ⟶ M) (m : M.carrier) (d d' : B.carrier) :
    x.toFunctor.map (αᵣ (𝟙_ A.carrier ⊙ₗ m) d d').hom ≫
        x.toFunctor.map (((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ d) ⊵ᵣ d') ≫
          δᵣ x.toFunctor (m ⊙ᵣ d) d' ≫ δᵣ x.toFunctor m d ⊵ᵣ d' =
      x.toFunctor.map ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ (d ⊗ d')) ≫
        δᵣ x.toFunctor m (d ⊗ d') ≫ (αᵣ (x.toFunctor.obj m) d d').hom := by
  have a1 : (αᵣ (𝟙_ A.carrier ⊙ₗ m) d d').hom ≫
        ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ d) ⊵ᵣ d' =
      (λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ (d ⊗ d') ≫ (αᵣ m d d').hom := by simp
  rw [← Functor.map_comp_assoc, a1, Functor.map_comp_assoc, δᵣ_associativity]

/-- Two balancings after another, against the balancing of a tensor product. -/
theorem pentagon_square {a X X₁ Y : M.carrier} {d d' : B.carrier} {z W U U' : N.carrier}
    {φ : X ⟶ X₁} {p₁ : X₁ ⟶ Y ⊙ᵣ d'} {p₂ : Y ⟶ a ⊙ᵣ d} {p : X ⟶ a ⊙ᵣ (d ⊗ d')}
    {r₁ : d' ⊙ₗ z ⟶ W} {r₂ : d ⊙ₗ W ⟶ U} {r : (d ⊗ d') ⊙ₗ z ⟶ U'} {ψ : U' ⟶ U}
    (hp : φ ≫ p₁ ≫ p₂ ⊵ᵣ d' = p ≫ (αᵣ a d d').hom)
    (hr : r ≫ ψ = (αₗ d d' z).hom ≫ d ⊴ₗ r₁ ≫ r₂) :
    (c.functor.functor.map φ).app z ≫ (c.functor.functor.map p₁).app z ≫
        (c.functor.balancing Y d' z).hom ≫ (c.functor.functor.obj Y).map r₁ ≫
          (c.functor.functor.map p₂).app W ≫ (c.functor.balancing a d W).hom ≫
            (c.functor.functor.obj a).map r₂ =
      (c.functor.functor.map p).app z ≫ (c.functor.balancing a (d ⊗ d') z).hom ≫
        (c.functor.functor.obj a).map r ≫ (c.functor.functor.obj a).map ψ := by
  rw [NatTrans.naturality_assoc, ← reassoc_of% (c.functor.balancing_naturality_left p₂ d' z),
    ← Category.assoc ((c.functor.functor.obj (a ⊙ᵣ d)).map r₁),
    c.functor.balancing_naturality_right,
    Category.assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp, ← NatTrans.comp_app_assoc,
    ← Functor.map_comp, Category.assoc, hp, Functor.map_comp, NatTrans.comp_app, Category.assoc,
    reassoc_of% (c.functor.pentagon a d d' z), ← Functor.map_comp, ← Functor.map_comp,
    ← Functor.map_comp, hr]

/-- Cancelling isomorphisms in a path. -/
private theorem pentagon_cancel {D : Type*} [Category D] 
    {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ Y₁ Y₂ Y₃ E E' E'' Z Z' : D}
    {p₁ : X₀ ⟶ X₁} {p₂ : X₁ ⟶ X₂} {p₃ : X₂ ⟶ X₃} {p₄ : X₃ ⟶ X₄} {p₅ : X₄ ⟶ X₅} {p₆ : X₅ ⟶ X₆}
    {p₇ : X₆ ⟶ X₇} {q₁ : X₀ ⟶ Y₁} {q₂ : Y₁ ⟶ Y₂} {q₃ : Y₂ ⟶ Y₃} {q₄ : Y₃ ⟶ X₇}
    (s : Z ⟶ X₀) (e : E ≅ X₁) (e' : E' ≅ X₄) (e'' : E'' ≅ Y₃) (z : X₇ ⟶ Z')
    (h : p₁ ≫ p₂ ≫ p₃ ≫ p₄ ≫ p₅ ≫ p₆ ≫ p₇ = q₁ ≫ q₂ ≫ q₃ ≫ q₄) :
    (s ≫ p₁ ≫ e.inv) ≫ (e.hom ≫ p₂ ≫ p₃ ≫ p₄ ≫ e'.inv) ≫ e'.hom ≫ p₅ ≫ p₆ ≫ p₇ ≫ z =
      (s ≫ q₁ ≫ q₂ ≫ q₃ ≫ e''.inv) ≫ e''.hom ≫ q₄ ≫ z := by
  simp [reassoc_of% h]

/-- The left translations of a pentagon. -/
theorem leftTranslate_assoc {x : M ⟶ M} {m : M.carrier} (b b' : Center B.carrier)
    {ρ : (𝟙_ A.carrier ⊙ₗ m) ⊙ᵣ (b.1 ⊗ b'.1) ⟶
      (𝟙_ A.carrier ⊙ₗ ((𝟙_ A.carrier ⊙ₗ m) ⊙ᵣ b'.1)) ⊙ᵣ b.1}
    (hρ : ρ ≫ (λₗ ((𝟙_ A.carrier ⊙ₗ m) ⊙ᵣ b'.1)).hom ⊵ᵣ b.1 ≫
        ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ b'.1) ⊵ᵣ b.1 =
      (λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ (b.1 ⊗ b'.1) ≫ m ⊴ᵣ (b.2.β b'.1).hom ≫
        (αᵣ m b'.1 b.1).hom) :
    x.toFunctor.map ρ ≫
        ((rightFactor M b ≫ x).toFunctor.map ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ b'.1) ≫
          δᵣ (rightFactor M b ≫ x).toFunctor m b'.1) ≫
        (x.toFunctor.map ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ b.1) ≫
          δᵣ x.toFunctor m b.1) ⊵ᵣ b'.1 =
      (x.toFunctor.map ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ (b.1 ⊗ b'.1)) ≫
        δᵣ x.toFunctor m (b.1 ⊗ b'.1)) ≫ (αᵣ (x.toFunctor.obj m) b.1 b'.1).hom := by
  change x.toFunctor.map ρ ≫
        (x.toFunctor.map ((𝟙_ A.carrier ⊴ₗ ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ b'.1)) ⊵ᵣ b.1) ≫
          x.toFunctor.map ((BimoduleCategory.middleAssocIso (𝟙_ A.carrier) m b'.1).inv ⊵ᵣ b.1 ≫
            (αᵣ (𝟙_ A.carrier ⊙ₗ m) b'.1 b.1).inv ≫ (𝟙_ A.carrier ⊙ₗ m) ⊴ᵣ (b.2.β b'.1).inv ≫
              (αᵣ (𝟙_ A.carrier ⊙ₗ m) b.1 b'.1).hom) ≫
            δᵣ x.toFunctor ((𝟙_ A.carrier ⊙ₗ m) ⊙ᵣ b.1) b'.1) ≫
        (x.toFunctor.map ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ b.1) ≫
          δᵣ x.toFunctor m b.1) ⊵ᵣ b'.1 = _
  have h := congrArg x.toFunctor.map (translate_assoc_aux (b.2.β b'.1) hρ)
  simp only [Functor.map_comp, MonoidalRightAction.comp_actionHomLeft, Category.assoc] at h ⊢
  rw [reassoc_of% h, ← δᵣ_naturality_left_assoc]
  exact δᵣ_assoc_aux x m b.1 b'.1

/-- The pentagon, stated for morphisms `φ`, `ψ` with the components of the associators. The
half-braiding of `b` enters with the sign that makes `m ↦ m ⊙ᵣ b` monoidal in `b`. -/
theorem endBalancing_pentagon (x : M ⟶ M) (y : N ⟶ N) (b b' : Center B.carrier)
    (ρ : ∀ m : M.carrier, (𝟙_ A.carrier ⊙ₗ m) ⊙ᵣ (b.1 ⊗ b'.1) ⟶
      (𝟙_ A.carrier ⊙ₗ ((𝟙_ A.carrier ⊙ₗ m) ⊙ᵣ b'.1)) ⊙ᵣ b.1)
    (hρ : ∀ m : M.carrier, ρ m ≫ (λₗ ((𝟙_ A.carrier ⊙ₗ m) ⊙ᵣ b'.1)).hom ⊵ᵣ b.1 ≫
        ((λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ b'.1) ⊵ᵣ b.1 =
      (λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom ⊵ᵣ (b.1 ⊗ b'.1) ≫ m ⊴ᵣ (b.2.β b'.1).hom ≫
        (αᵣ m b'.1 b.1).hom)
    (φ : rightFactor M (b ⊗ b') ≫ x ⟶ rightFactor M b' ≫ rightFactor M b ≫ x)
    (hφ : ∀ m, φ.1.app m = x.toFunctor.map (ρ m))
    (ψ : y ≫ leftFactor N (b ⊗ b') ⟶ (y ≫ leftFactor N b') ≫ leftFactor N b)
    (hψ : ∀ n, (ρᵣ ((b.1 ⊗ b'.1) ⊙ₗ y.toFunctor.obj n)).inv ≫ ψ.1.app n =
      (αₗ b.1 b'.1 (y.toFunctor.obj n)).hom ≫ b.1 ⊴ₗ (ρᵣ (b'.1 ⊙ₗ y.toFunctor.obj n)).inv ≫
        (ρᵣ (b.1 ⊙ₗ ((b'.1 ⊙ₗ y.toFunctor.obj n) ⊙ᵣ 𝟙_ C.carrier))).inv) :
    c.endProdMap φ (𝟙 y) ≫ (c.endBalancing (rightFactor M b ≫ x) b' y).hom ≫
        (c.endBalancing x b (y ≫ leftFactor N b')).hom =
      (c.endBalancing x (b ⊗ b') y).hom ≫ c.endProdMap (𝟙 x) ψ :=
  c.endHom_ext fun m n => by
    simp only [comp₂_val_app, endProdMap_app, endBalancing, asIso_hom, endBalancingHom_app,
      id₂_val_app, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
    exact pentagon_cancel _ (c.endProdIso (rightFactor M b' ≫ rightFactor M b ≫ x) y m n)
      (c.endProdIso (rightFactor M b ≫ x) (y ≫ leftFactor N b') m n)
      (c.endProdIso x (y ≫ leftFactor N (b ⊗ b')) m n) _
      (c.pentagon_square (by rw [hφ]; exact leftTranslate_assoc b b' (hρ m)) (hψ n))

end TensorCat.FinBimodCat.Composite
