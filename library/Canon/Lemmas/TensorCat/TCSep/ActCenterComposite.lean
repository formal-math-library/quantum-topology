/-
The action of a central object on a composite of bimodule categories is induced by the
action on the second factor of a central object of the middle category.
-/
import Canon.Lemmas.TensorCat.DeligneGenerators
import Canon.Lemmas.TensorCat.Dual.CompositeExtension
import Canon.Lemmas.TensorCat.InducedTransformationExistence
import Canon.Lemmas.TensorCat.TCSep.ActCenter
import Canon.TensorCat.TC.Composite
import Canon.TensorCat.TC.Subcategory

/-!
# Central objects acting on a composite of bimodule categories

Let `c` present `P` as the composite of the bimodule categories `M`, from `A` to `B`, and
`N`, from `B` to `C`. An object `X` of the Drinfeld centre of `A` acts on `P` by the
2-morphism `X ⊙ₗ -` (`TensorCat.FinBimodCat.actCenter`). When an object `Y` of the Drinfeld
centre of `B` acts on `M` from the right as `X` does from the left, the 2-morphism `X ⊙ₗ -`
of `P` is the composite along `B` of the identity of `M` and the 2-morphism `Y ⊙ₗ -` of `N`:
on the generators `m ⊠ n` of `P`,
`X ⊙ₗ (m ⊠ n) ≅ (X ⊙ₗ m) ⊠ n ≅ (m ⊙ᵣ Y) ⊠ n ≅ m ⊠ (Y ⊙ₗ n)`.

* `TensorCat.FinBimodCat.Composite.lδ`, `TensorCat.FinBimodCat.Composite.lμ`: the left
  lineator `(a ⊙ₗ m) ⊠ n ⟶ a ⊙ₗ (m ⊠ n)` of a composite and its inverse, with their
  naturality and their compatibility with the associators, the right lineators and the
  balancing;
* `TensorCat.FinBimodCat.Composite.centralComp`: the morphism
  `x ⊙ₗ (m ⊠ n) ⟶ m ⊠ (y ⊙ₗ n)` given by a family of morphisms `x ⊙ₗ m ⟶ m ⊙ᵣ y`, and its
  naturality (`Composite.centralComp_naturality`), its compatibility with the left lineators
  (`Composite.centralComp_leftLineator`), with the right lineators
  (`Composite.centralComp_rightLineator`) and with the balancing
  (`Composite.centralComp_balancing`), and its dependence on the family
  (`Composite.centralComp_comm`);
* `TensorCat.FinBimodCat.Composite.actCenterIso`: the isomorphisms
  `X ⊙ₗ (m ⊠ n) ≅ m ⊠ (Y ⊙ₗ n)` of an isomorphism `κ` between the 2-morphisms `X ⊙ₗ -` and
  `- ⊙ᵣ Y` of `M`;
* `TensorCat.FinBimodCat.Composite.isInducedIso_actCenterIso`: through them, the 2-morphism
  `X ⊙ₗ -` of `P` is induced by the identity of `M` and the 2-morphism `Y ⊙ₗ -` of `N`;
* `TensorCat.FinBimodCat.Composite.isInducedTransformation_actCenter_map`: for morphisms
  `f : X ⟶ X'` and `g : Y ⟶ Y'` of the centres that the isomorphisms intertwine, the
  3-morphism `f ⊙ₗ -` of `P` is induced by the identity and the 3-morphism `g ⊙ₗ -` of `N`;
* `TensorCat.FinBimodCat.Composite.exists_comp_comp_eq_actCenter`: in that situation, if the
  3-morphism `g ⊙ₗ -` of `N` has a quasi-inverse `ξ`, with `g ≫ ξ ≫ g = g`, then so has the
  3-morphism `f ⊙ₗ -` of `P`: the 3-morphism induced by the identity and `ξ`
  (`TensorCat.FinBimodCat.Composite.IsInducedIso.exists_hom`), the equation holding at the
  generators `m ⊠ n` (`TensorCat.IsRelativeDeligneProduct.natTrans_ext`).
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

/-- A morphism `a` with `a ≫ e' = e ≫ F ω` has a quasi-inverse `z` as soon as
`z ≫ e = e' ≫ F ξ` for a quasi-inverse `ξ` of `ω`, the morphism `e'` being a monomorphism.
The morphisms `i₁` and `i₂` are identities, written as they appear in induced
transformations. -/
theorem comp_comp_eq_of_conj {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] (F : 𝒞 ⥤ 𝒟) {p q : 𝒟}
    {r s : 𝒞} {a : p ⟶ q} {z : q ⟶ p} {e : p ⟶ F.obj r} {e' : q ⟶ F.obj s} (he' : Mono e')
    {ω : r ⟶ s} {ξ : s ⟶ r} {i₁ : F.obj r ⟶ F.obj r} {i₂ : F.obj s ⟶ F.obj s}
    (hi₁ : i₁ = 𝟙 _) (hi₂ : i₂ = 𝟙 _)
    (ha : a ≫ e' = e ≫ i₁ ≫ F.map ω) (hz : z ≫ e = e' ≫ i₂ ≫ F.map ξ)
    (hξ : ω ≫ ξ ≫ ω = ω) : a ≫ z ≫ a = a := by
  subst hi₁ hi₂
  rw [Category.id_comp] at ha hz
  rw [← cancel_mono e']
  simp only [Category.assoc]
  rw [ha, reassoc_of% hz, reassoc_of% ha, ← Functor.map_comp, ← Functor.map_comp, hξ]

namespace FinBimodCat

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, v, u} k}

variable {M : FinBimodCat k A B} {N : FinBimodCat k B C} {P : FinBimodCat k A C}
  (c : Composite M N P)

/-- The left lineator `(a ⊙ₗ m) ⊠ n ⟶ a ⊙ₗ (m ⊠ n)` of a composite of bimodule categories. -/
def Composite.lδ (a : A.carrier) (m : M.carrier) (n : N.carrier) :
    (c.functor.functor.obj (a ⊙ₗ m)).obj n ⟶ a ⊙ₗ (c.functor.functor.obj m).obj n :=
  δₗ (c.functor.functor.flip.obj n) a m

/-- The inverse `a ⊙ₗ (m ⊠ n) ⟶ (a ⊙ₗ m) ⊠ n` of the left lineator of a composite of bimodule
categories. -/
def Composite.lμ (a : A.carrier) (m : M.carrier) (n : N.carrier) :
    a ⊙ₗ (c.functor.functor.obj m).obj n ⟶ (c.functor.functor.obj (a ⊙ₗ m)).obj n :=
  μₗ (c.functor.functor.flip.obj n) a m

/-- The left lineator of a composite followed by its inverse is the identity. -/
@[reassoc (attr := simp)]
theorem Composite.lδ_lμ (a : A.carrier) (m : M.carrier) (n : N.carrier) :
    c.lδ a m n ≫ c.lμ a m n = 𝟙 _ :=
  Functor.LeftLinear.δₗ_comp_μₗ (c.functor.functor.flip.obj n) a m

/-- The inverse of the left lineator of a composite followed by the lineator is the identity. -/
@[reassoc (attr := simp)]
theorem Composite.lμ_lδ (a : A.carrier) (m : M.carrier) (n : N.carrier) :
    c.lμ a m n ≫ c.lδ a m n = 𝟙 _ :=
  Functor.LeftLinear.μₗ_comp_δₗ (c.functor.functor.flip.obj n) a m

/-- The left lineator of a composite is natural in the acting object. -/
@[reassoc]
theorem Composite.lδ_naturality_left {a a' : A.carrier} (f : a ⟶ a') (m : M.carrier)
    (n : N.carrier) :
    (c.functor.functor.map (f ⊵ₗ m)).app n ≫ c.lδ a' m n =
      c.lδ a m n ≫ f ⊵ₗ (c.functor.functor.obj m).obj n :=
  δₗ_naturality_left (c.functor.functor.flip.obj n) f m

/-- The left lineator of a composite is natural in the first factor. -/
@[reassoc]
theorem Composite.lδ_naturality_middle (a : A.carrier) {m m' : M.carrier} (f : m ⟶ m')
    (n : N.carrier) :
    (c.functor.functor.map (a ⊴ₗ f)).app n ≫ c.lδ a m' n =
      c.lδ a m n ≫ a ⊴ₗ (c.functor.functor.map f).app n :=
  δₗ_naturality_right (c.functor.functor.flip.obj n) a f

/-- The inverse left lineator of a composite is natural in the acting object. -/
@[reassoc]
theorem Composite.lμ_naturality_left {a a' : A.carrier} (f : a ⟶ a') (m : M.carrier)
    (n : N.carrier) :
    f ⊵ₗ (c.functor.functor.obj m).obj n ≫ c.lμ a' m n =
      c.lμ a m n ≫ (c.functor.functor.map (f ⊵ₗ m)).app n :=
  μₗ_naturality_left (c.functor.functor.flip.obj n) f m

/-- The inverse left lineator of a composite is natural in the first factor. -/
@[reassoc]
theorem Composite.lμ_naturality_middle (a : A.carrier) {m m' : M.carrier} (f : m ⟶ m')
    (n : N.carrier) :
    a ⊴ₗ (c.functor.functor.map f).app n ≫ c.lμ a m' n =
      c.lμ a m n ≫ (c.functor.functor.map (a ⊴ₗ f)).app n :=
  μₗ_naturality_right (c.functor.functor.flip.obj n) a f

/-- The inverse left lineator of a composite is natural in the second factor. -/
@[reassoc]
theorem Composite.lμ_naturality_right (a : A.carrier) (m : M.carrier) {n n' : N.carrier}
    (g : n ⟶ n') :
    a ⊴ₗ (c.functor.functor.obj m).map g ≫ c.lμ a m n' =
      c.lμ a m n ≫ (c.functor.functor.obj (a ⊙ₗ m)).map g := by
  have h : (c.functor.functor.obj (a ⊙ₗ m)).map g ≫ c.lδ a m n' =
      c.lδ a m n ≫ a ⊴ₗ (c.functor.functor.obj m).map g := c.isBimoduleBalanced.1 a m g
  calc a ⊴ₗ (c.functor.functor.obj m).map g ≫ c.lμ a m n'
      = c.lμ a m n ≫ (c.lδ a m n ≫ a ⊴ₗ (c.functor.functor.obj m).map g) ≫ c.lμ a m n' := by
        simp
    _ = c.lμ a m n ≫ (c.functor.functor.obj (a ⊙ₗ m)).map g := by
        rw [← h]
        simp

/-- The left lineator of a composite at a tensor product. -/
@[reassoc]
theorem Composite.lδ_associativity (a a' : A.carrier) (m : M.carrier) (n : N.carrier) :
    c.lδ (a ⊗ a') m n ≫ (αₗ a a' ((c.functor.functor.obj m).obj n)).hom =
      (c.functor.functor.map (αₗ a a' m).hom).app n ≫ c.lδ a (a' ⊙ₗ m) n ≫
        a ⊴ₗ c.lδ a' m n :=
  δₗ_associativity (c.functor.functor.flip.obj n) a a' m

/-- The left and the right lineators of a composite commute, up to the middle associator. -/
theorem Composite.lδ_δᵣ (a : A.carrier) (m : M.carrier) (n : N.carrier) (γ : C.carrier) :
    c.lδ a m (n ⊙ᵣ γ) ≫ a ⊴ₗ δᵣ (c.functor.functor.obj m) n γ =
      δᵣ (c.functor.functor.obj (a ⊙ₗ m)) n γ ≫ c.lδ a m n ⊵ᵣ γ ≫
        (BimoduleCategory.middleAssocIso a ((c.functor.functor.obj m).obj n) γ).hom :=
  c.isBimoduleBalanced.2.2.1 a m n γ

/-- The left lineator of a composite commutes with the balancing, up to the middle
associator. -/
theorem Composite.balancing_lδ (a : A.carrier) (m : M.carrier) (β : B.carrier)
    (n : N.carrier) :
    (c.functor.balancing (a ⊙ₗ m) β n).hom ≫ c.lδ a m (β ⊙ₗ n) =
      (c.functor.functor.map (BimoduleCategory.middleAssocIso a m β).hom).app n ≫
        c.lδ a (m ⊙ᵣ β) n ≫ a ⊴ₗ (c.functor.balancing m β n).hom :=
  c.isBimoduleBalanced.2.2.2.1 a m β n

section Comparison

variable {x : A.carrier} {y : B.carrier} (kap : ∀ m : M.carrier, x ⊙ₗ m ⟶ m ⊙ᵣ y)

/-- The morphism `x ⊙ₗ (m ⊠ n) ⟶ (x ⊙ₗ m) ⊠ n ⟶ (m ⊙ᵣ y) ⊠ n ⟶ m ⊠ (y ⊙ₗ n)` on a composite of
bimodule categories given by a family of morphisms `x ⊙ₗ m ⟶ m ⊙ᵣ y` of the first factor:
the inverse left lineator of the composite, the family and the balancing. -/
def Composite.centralComp (m : M.carrier) (n : N.carrier) :
    x ⊙ₗ (c.functor.functor.obj m).obj n ⟶ (c.functor.functor.obj m).obj (y ⊙ₗ n) :=
  c.lμ x m n ≫ (c.functor.functor.map (kap m)).app n ≫ (c.functor.balancing m y n).hom

variable {kap}

/-- The morphisms `Composite.centralComp` of a natural family are natural in the two
factors. -/
theorem Composite.centralComp_naturality
    (hnat : ∀ {m m' : M.carrier} (f : m ⟶ m'), x ⊴ₗ f ≫ kap m' = kap m ≫ f ⊵ᵣ y)
    {m m' : M.carrier} {n n' : N.carrier} (f : m ⟶ m') (g : n ⟶ n') :
    x ⊴ₗ ((c.functor.functor.map f).app n ≫ (c.functor.functor.obj m').map g) ≫
        c.centralComp kap m' n' =
      c.centralComp kap m n ≫ (c.functor.functor.map f).app (y ⊙ₗ n) ≫
        (c.functor.functor.obj m').map (y ⊴ₗ g) := by
  have h₃ := (c.functor.functor.map (kap m')).naturality g
  have h₄ : (c.functor.functor.map (x ⊴ₗ f)).app n ≫ (c.functor.functor.map (kap m')).app n =
      (c.functor.functor.map (kap m)).app n ≫ (c.functor.functor.map (f ⊵ᵣ y)).app n := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, hnat, Functor.map_comp, NatTrans.comp_app]
  rw [centralComp, centralComp, MonoidalLeftAction.actionHomRight_comp]
  simp only [Category.assoc]
  rw [c.lμ_naturality_right_assoc, c.lμ_naturality_middle_assoc, reassoc_of% h₃,
    c.functor.balancing_naturality_right, reassoc_of% h₄,
    c.functor.balancing_naturality_left_assoc]

/-- The morphisms `Composite.centralComp` are compatible with the left lineators, when the
family is compatible with the left action through morphisms `bX a : x ⊗ a ⟶ a ⊗ x`. -/
theorem Composite.centralComp_leftLineator (bX : ∀ a : A.carrier, x ⊗ a ⟶ a ⊗ x)
    (hL : ∀ (a : A.carrier) (m : M.carrier),
      ((αₗ x a m).inv ≫ bX a ⊵ₗ m ≫ (αₗ a x m).hom) ≫ a ⊴ₗ kap m =
        kap (a ⊙ₗ m) ≫ (BimoduleCategory.middleAssocIso a m y).hom)
    (a : A.carrier) (m : M.carrier) (n : N.carrier) :
    x ⊴ₗ c.lδ a m n ≫
        ((αₗ x a ((c.functor.functor.obj m).obj n)).inv ≫
          bX a ⊵ₗ (c.functor.functor.obj m).obj n ≫
            (αₗ a x ((c.functor.functor.obj m).obj n)).hom) ≫
          a ⊴ₗ c.centralComp kap m n =
      c.centralComp kap (a ⊙ₗ m) n ≫ (c.functor.functor.map (𝟙 (a ⊙ₗ m))).app (y ⊙ₗ n) ≫
        c.lδ a m (y ⊙ₗ n) := by
  have e₁ : (c.functor.functor.map (αₗ a x m).hom).app n ≫ c.lδ a (x ⊙ₗ m) n =
      c.lδ (a ⊗ x) m n ≫ (αₗ a x ((c.functor.functor.obj m).obj n)).hom ≫
        a ⊴ₗ c.lμ x m n := by
    rw [c.lδ_associativity_assoc, ← MonoidalLeftAction.actionHomRight_comp, c.lδ_lμ,
      MonoidalLeftAction.actionHomRight_id, Category.comp_id]
  have e₂ : (c.functor.functor.map (αₗ x a m).inv).app n ≫ c.lδ (x ⊗ a) m n =
      c.lδ x (a ⊙ₗ m) n ≫ x ⊴ₗ c.lδ a m n ≫
        (αₗ x a ((c.functor.functor.obj m).obj n)).inv := by
    have h := c.lδ_associativity x a m n
    rw [← cancel_mono (αₗ x a ((c.functor.functor.obj m).obj n)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [h, ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, centralComp,
    centralComp]
  simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp]
  rw [c.balancing_lδ, ← NatTrans.comp_app_assoc, ← Functor.map_comp, ← hL]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [c.lδ_naturality_middle_assoc, reassoc_of% e₁, c.lδ_naturality_left_assoc,
    reassoc_of% e₂, c.lμ_lδ_assoc]

/-- The morphisms `Composite.centralComp` are compatible with the right lineators. -/
theorem Composite.centralComp_rightLineator (m : M.carrier) (n : N.carrier) (γ : C.carrier) :
    x ⊴ₗ δᵣ (c.functor.functor.obj m) n γ ≫
        (BimoduleCategory.middleAssocIso x ((c.functor.functor.obj m).obj n) γ).inv ≫
          c.centralComp kap m n ⊵ᵣ γ =
      c.centralComp kap m (n ⊙ᵣ γ) ≫
        (c.functor.functor.obj m).map (BimoduleCategory.middleAssocIso y n γ).inv ≫
          δᵣ (c.functor.functor.obj m) (y ⊙ₗ n) γ := by
  have bb5 := c.isBimoduleBalanced.2.2.2.2 m y n γ
  have bb2 := c.isBimoduleBalanced.2.1 (kap m) n γ
  have e₃ : c.lμ x m (n ⊙ᵣ γ) ≫ δᵣ (c.functor.functor.obj (x ⊙ₗ m)) n γ =
      x ⊴ₗ δᵣ (c.functor.functor.obj m) n γ ≫
        (BimoduleCategory.middleAssocIso x ((c.functor.functor.obj m).obj n) γ).inv ≫
          c.lμ x m n ⊵ᵣ γ := by
    have h := c.lδ_δᵣ x m n γ
    have h' : δᵣ (c.functor.functor.obj (x ⊙ₗ m)) n γ =
        c.lδ x m (n ⊙ᵣ γ) ≫ x ⊴ₗ δᵣ (c.functor.functor.obj m) n γ ≫
          (BimoduleCategory.middleAssocIso x ((c.functor.functor.obj m).obj n) γ).inv ≫
            c.lμ x m n ⊵ᵣ γ := by
      rw [reassoc_of% h, Iso.hom_inv_id_assoc, ← MonoidalRightAction.comp_actionHomLeft,
        c.lδ_lμ, MonoidalRightAction.id_actionHomLeft, Category.comp_id]
    rw [h', c.lμ_lδ_assoc]
  rw [centralComp, centralComp]
  simp only [Category.assoc, MonoidalRightAction.comp_actionHomLeft]
  rw [bb5, reassoc_of% bb2, reassoc_of% e₃]

/-- The morphisms `Composite.centralComp` are compatible with the balancing, when the family
is compatible with the right action through isomorphisms `bY β : y ⊗ β ≅ β ⊗ y`. -/
theorem Composite.centralComp_balancing (bY : ∀ β : B.carrier, y ⊗ β ≅ β ⊗ y)
    (hR : ∀ (m : M.carrier) (β : B.carrier),
      (BimoduleCategory.middleAssocIso x m β).inv ≫ kap m ⊵ᵣ β =
        kap (m ⊙ᵣ β) ≫ (αᵣ m β y).inv ≫ m ⊴ᵣ (bY β).inv ≫ (αᵣ m y β).hom)
    (m : M.carrier) (β : B.carrier) (n : N.carrier) :
    x ⊴ₗ (c.functor.balancing m β n).hom ≫ c.centralComp kap m (β ⊙ₗ n) ≫
        (c.functor.functor.obj m).map ((αₗ y β n).inv ≫ (bY β).hom ⊵ₗ n ≫ (αₗ β y n).hom) =
      c.centralComp kap (m ⊙ᵣ β) n ≫ (c.functor.functor.map (𝟙 (m ⊙ᵣ β))).app (y ⊙ₗ n) ≫
        (c.functor.balancing m β (y ⊙ₗ n)).hom := by
  have hR' : kap (m ⊙ᵣ β) = (BimoduleCategory.middleAssocIso x m β).inv ≫ kap m ⊵ᵣ β ≫
      (αᵣ m y β).inv ≫ m ⊴ᵣ (bY β).hom ≫ (αᵣ m β y).hom := by
    rw [reassoc_of% hR m β]
    simp
  have e₄ : (c.functor.functor.map (αᵣ m y β).inv).app n ≫
      (c.functor.balancing m (y ⊗ β) n).hom =
        (c.functor.balancing (m ⊙ᵣ y) β n).hom ≫ (c.functor.balancing m y (β ⊙ₗ n)).hom ≫
          (c.functor.functor.obj m).map (αₗ y β n).inv := by
    rw [c.functor.balancing_comp_balancing_assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have e₅ : c.lμ x (m ⊙ᵣ β) n ≫
      (c.functor.functor.map (BimoduleCategory.middleAssocIso x m β).inv).app n ≫
        (c.functor.balancing (x ⊙ₗ m) β n).hom =
      x ⊴ₗ (c.functor.balancing m β n).hom ≫ c.lμ x m (β ⊙ₗ n) := by
    have h := c.balancing_lδ x m β n
    have h' : (c.functor.balancing (x ⊙ₗ m) β n).hom =
        (c.functor.functor.map (BimoduleCategory.middleAssocIso x m β).hom).app n ≫
          c.lδ x (m ⊙ᵣ β) n ≫ x ⊴ₗ (c.functor.balancing m β n).hom ≫ c.lμ x m (β ⊙ₗ n) := by
      rw [← reassoc_of% h, c.lδ_lμ, Category.comp_id]
    rw [h', ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, c.lμ_lδ_assoc]
  have e₆ : (c.functor.functor.map (αᵣ m β y).hom).app n ≫
      (c.functor.functor.map (αᵣ m β y).inv).app n = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, NatTrans.id_app]
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, centralComp,
    centralComp]
  simp only [Category.assoc, Functor.map_comp]
  rw [c.functor.balancing_comp_balancing, hR']
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [reassoc_of% e₆, c.functor.balancing_naturality_middle_assoc, reassoc_of% e₄,
    c.functor.balancing_naturality_left_assoc, reassoc_of% e₅]

/-- The morphisms `Composite.centralComp` of two families are compatible with morphisms
`f : x ⟶ x'` and `g : y ⟶ y'` that the families intertwine. -/
theorem Composite.centralComp_comm {x' : A.carrier} {y' : B.carrier}
    {kap' : ∀ m : M.carrier, x' ⊙ₗ m ⟶ m ⊙ᵣ y'} (f : x ⟶ x') (g : y ⟶ y')
    (h : ∀ m : M.carrier, f ⊵ₗ m ≫ kap' m = kap m ≫ m ⊴ᵣ g) (m : M.carrier) (n : N.carrier) :
    f ⊵ₗ (c.functor.functor.obj m).obj n ≫ c.centralComp kap' m n =
      c.centralComp kap m n ≫ (c.functor.functor.map (𝟙 m)).app (y ⊙ₗ n) ≫
        (c.functor.functor.obj m).map (g ⊵ₗ n) := by
  have h₁ : (c.functor.functor.map (f ⊵ₗ m)).app n ≫ (c.functor.functor.map (kap' m)).app n =
      (c.functor.functor.map (kap m)).app n ≫ (c.functor.functor.map (m ⊴ᵣ g)).app n := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, h, Functor.map_comp, NatTrans.comp_app]
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, centralComp,
    centralComp, c.lμ_naturality_left_assoc, reassoc_of% h₁]
  simp only [Category.assoc]
  rw [c.functor.balancing_naturality_middle]

/-- A left inverse of the morphism `Composite.centralComp`, from a left inverse of the
family. -/
theorem Composite.centralComp_comp_inv (kapInv : ∀ m : M.carrier, m ⊙ᵣ y ⟶ x ⊙ₗ m)
    (h : ∀ m : M.carrier, kap m ≫ kapInv m = 𝟙 _) (m : M.carrier) (n : N.carrier) :
    c.centralComp kap m n ≫ (c.functor.balancing m y n).inv ≫
        (c.functor.functor.map (kapInv m)).app n ≫ c.lδ x m n = 𝟙 _ := by
  have h₁ : (c.functor.functor.map (kap m)).app n ≫ (c.functor.functor.map (kapInv m)).app n =
      𝟙 _ := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, h, CategoryTheory.Functor.map_id,
      NatTrans.id_app]
  rw [centralComp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% h₁, c.lμ_lδ]

/-- A right inverse of the morphism `Composite.centralComp`, from a right inverse of the
family. -/
theorem Composite.inv_comp_centralComp (kapInv : ∀ m : M.carrier, m ⊙ᵣ y ⟶ x ⊙ₗ m)
    (h : ∀ m : M.carrier, kapInv m ≫ kap m = 𝟙 _) (m : M.carrier) (n : N.carrier) :
    ((c.functor.balancing m y n).inv ≫ (c.functor.functor.map (kapInv m)).app n ≫
        c.lδ x m n) ≫ c.centralComp kap m n = 𝟙 _ := by
  have h₁ : (c.functor.functor.map (kapInv m)).app n ≫ (c.functor.functor.map (kap m)).app n =
      𝟙 _ := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, h, CategoryTheory.Functor.map_id,
      NatTrans.id_app]
  rw [centralComp]
  simp only [Category.assoc]
  rw [c.lδ_lμ_assoc, reassoc_of% h₁, Iso.inv_hom_id]

end Comparison

section ActCenter

variable {X X' : DrinfeldCenter A.carrier} {Y Y' : DrinfeldCenter B.carrier}
  (κ : M.actCenter.obj X ≅ M.actCenterRight.obj Y)
  (κ' : M.actCenter.obj X' ≅ M.actCenterRight.obj Y')

/-- The isomorphism `X ⊙ₗ (m ⊠ n) ≅ (X ⊙ₗ m) ⊠ n ≅ (m ⊙ᵣ Y) ⊠ n ≅ m ⊠ (Y ⊙ₗ n)` on a composite
of bimodule categories, for central objects `X` and `Y` and an isomorphism `κ` between the
2-morphisms `X ⊙ₗ -` and `- ⊙ᵣ Y` of the first factor: the inverse left lineator of the
composite, `κ` and the balancing. -/
def Composite.actCenterIso (m : M.carrier) (n : N.carrier) :
    (P.actCenter.obj X).toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
      (c.functor.functor.obj ((𝟙 M : M ⟶ M).toFunctor.obj m)).obj
        ((N.actCenter.obj Y).toFunctor.obj n) where
  hom := c.centralComp (fun m => κ.hom.1.app m) m n
  inv := (c.functor.balancing m ((DrinfeldCenter.forget B.carrier).obj Y) n).inv ≫
    (c.functor.functor.map (κ.inv.1.app m)).app n ≫
      c.lδ ((DrinfeldCenter.forget A.carrier).obj X) m n
  hom_inv_id := c.centralComp_comp_inv (fun m => κ.inv.1.app m)
    (fun m => congrArg (fun t => t.1.app m) κ.hom_inv_id) m n
  inv_hom_id := c.inv_comp_centralComp (fun m => κ.inv.1.app m)
    (fun m => congrArg (fun t => t.1.app m) κ.inv_hom_id) m n

/-- **A central object acts on a composite through the second factor.** Let `c` present `P`
as the composite of the bimodule categories `M`, from `A` to `B`, and `N`, from `B` to `C`,
let `X` be an object of the Drinfeld centre of `A` and `Y` one of the Drinfeld centre of `B`,
and let `κ` be an isomorphism between the 2-morphisms `X ⊙ₗ -` and `- ⊙ᵣ Y` of `M`. Then the
2-morphism `X ⊙ₗ -` of `P` is induced on the composite by the identity of `M` and the
2-morphism `Y ⊙ₗ -` of `N`, through the isomorphisms `Composite.actCenterIso`. -/
theorem Composite.isInducedIso_actCenterIso :
    c.IsInducedIso c (𝟙 M) (N.actCenter.obj Y) (P.actCenter.obj X) (c.actCenterIso κ) :=
  ⟨fun f g => c.centralComp_naturality (fun f => κ.hom.1.naturality f) f g,
    fun m β n => c.centralComp_balancing (fun β => DrinfeldCenter.halfBraiding Y β)
      (fun m β => κ.hom.2.2 m β) m β n,
    fun a m n => c.centralComp_leftLineator (fun a => (DrinfeldCenter.halfBraiding X a).hom)
      (fun a m => κ.hom.2.1 a m) a m n,
    fun m n γ => c.centralComp_rightLineator m n γ⟩

/-- **Morphisms of central objects act on a composite through the second factor.** In the
situation of `Composite.isInducedIso_actCenterIso`, let `f : X ⟶ X'` and `g : Y ⟶ Y'` be
morphisms of the Drinfeld centres of `A` and of `B` that the isomorphisms `κ` and `κ'`
intertwine. Then the 3-morphism `f ⊙ₗ -` of `P` is induced on the composite by the identity
3-morphism of the identity of `M` and the 3-morphism `g ⊙ₗ -` of `N`. -/
theorem Composite.isInducedTransformation_actCenter_map (f : X ⟶ X') (g : Y ⟶ Y')
    (h : M.actCenter.map f ≫ κ'.hom = κ.hom ≫ M.actCenterRight.map g) :
    SubThreeCat.IsInducedTransformation c c (c.actCenterIso κ) (c.actCenterIso κ')
      (𝟙 (𝟙 M)) (N.actCenter.map g) (P.actCenter.map f) :=
  ⟨c.isInducedIso_actCenterIso κ, c.isInducedIso_actCenterIso κ', fun m n =>
    c.centralComp_comm ((DrinfeldCenter.forget A.carrier).map f)
      ((DrinfeldCenter.forget B.carrier).map g) (fun m => congrArg (fun t => t.1.app m) h) m n⟩

end ActCenter

/-- **Regularity passes from the second factor to a composite.** Let `c` present `Z` as the
composite of the bimodule categories `I`, from `A` to `W`, and `J`, from `W` to `B`, let
`φ : x ⟶ y` be a morphism of the Drinfeld centre of `A` and `ω : w₁ ⟶ w₂` one of the
Drinfeld centre of `W`, and let `τ` and `τ'` be isomorphisms between the 2-morphisms
`x ⊙ₗ -` and `- ⊙ᵣ w₁`, and `y ⊙ₗ -` and `- ⊙ᵣ w₂`, of `I` that intertwine `φ` and `ω`. If
the 3-morphism `ω ⊙ₗ -` of `J` has a quasi-inverse, so has the 3-morphism `φ ⊙ₗ -` of `Z`. -/
theorem Composite.exists_comp_comp_eq_actCenter {A W B : FinTensorCat.{w, v, u} k}
    {I : FinBimodCat k A W} {J : FinBimodCat k W B} {Z : FinBimodCat k A B}
    (c : Composite I J Z) {x y : DrinfeldCenter A.carrier} {w₁ w₂ : DrinfeldCenter W.carrier}
    {φ : x ⟶ y} {ω : w₁ ⟶ w₂} (τ : I.actCenter.obj x ≅ I.actCenterRight.obj w₁)
    (τ' : I.actCenter.obj y ≅ I.actCenterRight.obj w₂)
    (hτ : I.actCenter.map φ ≫ τ'.hom = τ.hom ≫ I.actCenterRight.map ω)
    (h : ∃ ξ : J.actCenter.obj w₂ ⟶ J.actCenter.obj w₁,
      J.actCenter.map ω ≫ ξ ≫ J.actCenter.map ω = J.actCenter.map ω) :
    ∃ ξ : Z.actCenter.obj y ⟶ Z.actCenter.obj x,
      Z.actCenter.map φ ≫ ξ ≫ Z.actCenter.map φ = Z.actCenter.map φ := by
  obtain ⟨ξ, hξ⟩ := h
  obtain ⟨ζ, hζ⟩ := (c.isInducedIso_actCenterIso τ').exists_hom (c.isInducedIso_actCenterIso τ)
    (𝟙 (𝟙 I)) ξ
  have hφ := (c.isInducedTransformation_actCenter_map τ τ' φ ω hτ).2.2
  refine ⟨ζ, Subtype.ext ?_⟩
  refine c.isRelativeDeligneProduct.natTrans_ext Z.isFiniteAbelian.abelian
    (Z.actCenter.obj x).isRightExactLinear (Z.actCenter.obj y).isRightExactLinear
    (fun m n => ?_)
  have hid : ∀ n' : J.carrier,
      (c.functor.functor.map ((𝟙 (𝟙 I) : (𝟙 I : I ⟶ I) ⟶ 𝟙 I).1.app m)).app n' = 𝟙 _ :=
    fun n' => congrArg (fun t => t.app n') (c.functor.functor.map_id m)
  exact comp_comp_eq_of_conj (c.functor.functor.obj m)
    (inferInstanceAs (Mono (c.actCenterIso τ' m n).hom)) (hid _) (hid _) (hφ m n) (hζ m n)
    (congrArg (fun t => t.1.app n) hξ)

end FinBimodCat

end TensorCat
