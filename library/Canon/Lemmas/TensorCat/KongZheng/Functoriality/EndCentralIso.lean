/-
The product of the two outer centre functors into the endofunctors of a composite.
-/
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndBalancing
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndCentralFactors
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndCentreComponents
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndProductMonoidal

/-!
# The outer centres and the product of endofunctor categories

For a composite `c` presenting `P` as `M ⊠_B N`, a central object `a` of `A` and a central object
`z` of `C`, the endofunctor induced by `m ↦ (a ⊙ₗ m) ⊙ᵣ 𝟙` and `n ↦ (𝟙 ⊙ₗ n) ⊙ᵣ z` is
`p ↦ (a ⊙ₗ p) ⊙ᵣ z`.

* `TensorCat.FinBimodCat.Composite.endCentralIso`: this isomorphism, natural in `a` and `z`.
* `TensorCat.FinBimodCat.Composite.endCentralHom_app`: its components at `m ⊠ n`.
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

/-- Two morphisms in each variable of a bifunctor, composed. -/
private theorem bimap_square {X X' X'' : M.carrier} {Y Y' Y'' : N.carrier} {p : X ⟶ X'}
    {q : Y ⟶ Y'} {r : X' ⟶ X''} {s : Y' ⟶ Y''} :
    (c.functor.functor.map p).app Y ≫ (c.functor.functor.obj X').map q ≫
        (c.functor.functor.map r).app Y' ≫ (c.functor.functor.obj X'').map s =
      (c.functor.functor.map (p ≫ r)).app Y ≫ (c.functor.functor.obj X'').map (q ≫ s) := by
  simp

/-- Whiskering by an identity. -/
private theorem id_whisker_comp' {x : B.carrier} (n : N.carrier) (y : C.carrier) {r : N.carrier}
    (g : (x ⊙ₗ n : N.carrier) ⊙ᵣ y ⟶ r) : (𝟙 x ⊵ₗ n) ⊵ᵣ y ≫ g = g := by
  simp

variable (a : Center A.carrier) (z : Center C.carrier)

/-- The unit isomorphisms, as a morphism of endofunctors of `M`. -/
def leftFactorHom (M : FinBimodCat k A B) (a : Center A.carrier) :
    leftFactor M a ⟶ M.actCenterObj a ≫ 𝟙 M :=
  Bicategory.whiskerLeft (M.actCenterObj a) M.actCenterRightUnitIso.inv

/-- The unit isomorphisms, as a morphism of endofunctors of `N`. -/
def rightFactorHom (N : FinBimodCat k B C) (z : Center C.carrier) :
    rightFactor N z ⟶ 𝟙 N ≫ N.actCenterRightObj z :=
  Bicategory.whiskerRight N.actCenterUnitIso.inv (N.actCenterRightObj z)

/-- The comparison as a morphism. -/
def endCentralHom :
    c.endProd (leftFactor M a) (rightFactor N z) ⟶
      P.actCenterObj a ≫ P.actCenterRightObj z :=
  ((c.isInducedIso_endProdIso _ _).existsUnique_hom (c.isInducedIso_outerCentre a z)
    (c.isBalancedFamily_pairFamily (leftFactorHom M a) (rightFactorHom N z))
    (c.isOuterCompatible_pairFamily (leftFactorHom M a) (rightFactorHom N z))).choose

/-- The comparison at `m ⊠ n`. -/
theorem endCentralHom_app (m : M.carrier) (n : N.carrier) :
    (c.endCentralHom a z).1.app ((c.functor.functor.obj m).obj n) =
      (c.endProdIso (leftFactor M a) (rightFactor N z) m n).hom ≫
        (c.functor.functor.map (ρᵣ (a.1 ⊙ₗ m : M.carrier)).hom).app
            ((rightFactor N z).toFunctor.obj n) ≫
          (c.functor.functor.obj (a.1 ⊙ₗ m)).map
              ((λₗ n : 𝟙_ B.carrier ⊙ₗ n ≅ n).hom ⊵ᵣ z.1) ≫
            δᵣ (c.functor.functor.obj (a.1 ⊙ₗ m)) n z.1 ≫
              δₗ (c.functor.functor.flip.obj n) a.1 m ⊵ᵣ z.1 := by
  have h := ((c.isInducedIso_endProdIso _ _).existsUnique_hom (c.isInducedIso_outerCentre a z)
    (c.isBalancedFamily_pairFamily (leftFactorHom M a) (rightFactorHom N z))
    (c.isOuterCompatible_pairFamily (leftFactorHom M a) (rightFactorHom N z))).choose_spec.1 m n
  rw [Iso.inv_comp_eq, ← Iso.eq_comp_inv] at h
  refine h.trans ?_
  simp only [pairFamily, Category.assoc]
  rfl

/-- The comparison is invertible. -/
instance isIso_endCentralHom : IsIso (c.endCentralHom a z) :=
  c.endHom_isIso _ fun m n => by
    have h₁ : IsIso ((λₗ n : 𝟙_ B.carrier ⊙ₗ n ≅ n).hom ⊵ᵣ z.1) :=
      (((MonoidalRightAction.curriedAction C.carrier N.carrier).obj z.1).mapIso
        (λₗ n : 𝟙_ B.carrier ⊙ₗ n ≅ n)).isIso_hom
    have h₂ : IsIso (δᵣ (c.functor.functor.obj (a.1 ⊙ₗ m)) n z.1) :=
      ⟨μᵣ _ n z.1, Functor.RightLinear.δᵣ_comp_μᵣ _ _ _, Functor.RightLinear.μᵣ_comp_δᵣ _ _ _⟩
    have h₃ : IsIso (δₗ (c.functor.functor.flip.obj n) a.1 m ⊵ᵣ z.1) :=
      (((MonoidalRightAction.curriedAction C.carrier P.carrier).obj z.1).mapIso
        (Functor.LeftLinear.μₗIso (c.functor.functor.flip.obj n) a.1 m).symm).isIso_hom
    have h₄ : IsIso ((c.functor.functor.map
        (ρᵣ (a.1 ⊙ₗ m : M.carrier) : _ ⊙ᵣ 𝟙_ B.carrier ≅ _).hom).app
        ((rightFactor N z).toFunctor.obj n)) :=
      (((c.functor.functor.mapIso (ρᵣ (a.1 ⊙ₗ m : M.carrier) : _ ⊙ᵣ 𝟙_ B.carrier ≅ _)).app
        ((rightFactor N z).toFunctor.obj n))).isIso_hom
    rw [endCentralHom_app]
    exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' h₄
      (IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _ _ _ h₁) (IsIso.comp_isIso' h₂ h₃)))

omit a z in
/-- The comparison is natural, in components. -/
private theorem natural_square {x x' : A.carrier} {y y' : C.carrier} (f : x ⟶ x') (g : y ⟶ y')
    (m : M.carrier) (n : N.carrier) :
    δᵣ (c.functor.functor.obj (x ⊙ₗ m)) n y ≫ δₗ (c.functor.functor.flip.obj n) x m ⊵ᵣ y ≫
        (f ⊵ₗ (c.functor.functor.obj m).obj n) ⊵ᵣ y ≫
          (x' ⊙ₗ (c.functor.functor.obj m).obj n) ⊴ᵣ g =
      (c.functor.functor.map (f ⊵ₗ m)).app (n ⊙ᵣ y) ≫
        (c.functor.functor.obj (x' ⊙ₗ m)).map (n ⊴ᵣ g) ≫
          δᵣ (c.functor.functor.obj (x' ⊙ₗ m)) n y' ≫
            δₗ (c.functor.functor.flip.obj n) x' m ⊵ᵣ y' := by
  obtain ⟨-, h2, -, -, -⟩ := c.isBimoduleBalanced
  have e : δₗ (c.functor.functor.flip.obj n) x m ≫ f ⊵ₗ (c.functor.functor.obj m).obj n =
      (c.functor.functor.map (f ⊵ₗ m)).app n ≫ δₗ (c.functor.functor.flip.obj n) x' m :=
    (δₗ_naturality_left (c.functor.functor.flip.obj n) f m).symm
  rw [δᵣ_naturality_right_assoc, reassoc_of% h2,
    ← MonoidalRightAction.comp_actionHomLeft_assoc, e,
    MonoidalRightAction.comp_actionHomLeft_assoc]
  exact congrArg (fun t => δᵣ (c.functor.functor.obj (x ⊙ₗ m)) n y ≫
      (c.functor.functor.map (f ⊵ₗ m)).app n ⊵ᵣ y ≫ t)
    (MonoidalRightAction.action_exchange (δₗ (c.functor.functor.flip.obj n) x' m) g).symm

omit a z in
/-- A square of unit isomorphisms, followed by `natural_square`. -/
private theorem natural_family {x x' : A.carrier} {y y' : C.carrier} (f : x ⟶ x') (g : y ⟶ y')
    (m : M.carrier) (n : N.carrier) {X X' : M.carrier} {Z Z' : N.carrier} {Q Q' : P.carrier}
    (e : Q ≅ (c.functor.functor.obj X).obj Z) (e' : Q' ≅ (c.functor.functor.obj X').obj Z')
    {φ : X ⟶ X'} {ψ : Z ⟶ Z'} {r : X ⟶ x ⊙ₗ m} {r' : X' ⟶ x' ⊙ₗ m} {s : Z ⟶ n ⊙ᵣ y}
    {s' : Z' ⟶ n ⊙ᵣ y'} (hm : φ ≫ r' = r ≫ f ⊵ₗ m) (hn : ψ ≫ s' = s ≫ n ⊴ᵣ g) :
    (e.hom ≫ (c.functor.functor.map φ).app Z ≫ (c.functor.functor.obj X').map ψ ≫ e'.inv) ≫
        (e'.hom ≫ (c.functor.functor.map r').app Z' ≫
          (c.functor.functor.obj (x' ⊙ₗ m)).map s' ≫
            δᵣ (c.functor.functor.obj (x' ⊙ₗ m)) n y' ≫
              δₗ (c.functor.functor.flip.obj n) x' m ⊵ᵣ y') =
      (e.hom ≫ (c.functor.functor.map r).app Z ≫ (c.functor.functor.obj (x ⊙ₗ m)).map s ≫
          δᵣ (c.functor.functor.obj (x ⊙ₗ m)) n y ≫
            δₗ (c.functor.functor.flip.obj n) x m ⊵ᵣ y) ≫
        (f ⊵ₗ (c.functor.functor.obj m).obj n) ⊵ᵣ y ≫
          (x' ⊙ₗ (c.functor.functor.obj m).obj n) ⊴ᵣ g := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [c.natural_square f g m n, reassoc_of% (c.bimap_square (p := φ) (q := ψ) (r := r') (s := s')),
    reassoc_of% (c.bimap_square (p := r) (q := s) (r := f ⊵ₗ m) (s := n ⊴ᵣ g)), hm, hn]

omit a z in
/-- The right unitor is natural for the action of a morphism of the left category. -/
private theorem unit_square_left {x x' : A.carrier} (f : x ⟶ x') (m : M.carrier) :
    (f ⊵ₗ m) ⊵ᵣ 𝟙_ B.carrier ≫ (ρᵣ (x' ⊙ₗ m : M.carrier)).hom =
      (ρᵣ (x ⊙ₗ m : M.carrier)).hom ≫ f ⊵ₗ m := by
  simp

omit a z in
/-- The two whiskerings of the right action commute. -/
private theorem unit_square_right {p q : N.carrier} (l : p ⟶ q) {y y' : C.carrier}
    (g : y ⟶ y') : p ⊴ᵣ g ≫ l ⊵ᵣ y' = l ⊵ᵣ y ≫ q ⊴ᵣ g :=
  MonoidalRightAction.action_exchange _ _

variable {a z} {a' : Center A.carrier} {z' : Center C.carrier}

/-- The comparison is natural. -/
theorem endCentralHom_natural (f : a ⟶ a') (g : z ⟶ z')
    (φ : leftFactor M a ⟶ leftFactor M a')
    (hφ : ∀ m, φ.1.app m = (f.f ⊵ₗ m) ⊵ᵣ 𝟙_ B.carrier)
    (ψ : rightFactor N z ⟶ rightFactor N z')
    (hψ : ∀ n, ψ.1.app n = (𝟙_ B.carrier ⊙ₗ n : N.carrier) ⊴ᵣ g.f)
    (θ : P.actCenterObj a ≫ P.actCenterRightObj z ⟶ P.actCenterObj a' ≫ P.actCenterRightObj z')
    (hθ : ∀ p, θ.1.app p = (f.f ⊵ₗ p) ⊵ᵣ z.1 ≫ (a'.1 ⊙ₗ p) ⊴ᵣ g.f) :
    c.endProdMap φ ψ ≫ c.endCentralHom a' z' = c.endCentralHom a z ≫ θ :=
  c.endHom_ext fun m n => by
    rw [comp₂_val_app, comp₂_val_app, endProdMap_app, endCentralHom_app, endCentralHom_app, hθ,
      hφ, hψ]
    exact c.natural_family f.f g.f m n _ _ (unit_square_left f.f m) (unit_square_right _ g.f)

variable (a z)

/-- The product of the outer centre functors of `M` and `N` is the centre functor of `P`. -/
def endCentralIso :
    ((Prod.sectL (DrinfeldCenter A.carrier) (𝟙_ (DrinfeldCenter B.carrier)) ⋙
        M.endCentreFunctor) ⋙ DrinfeldCenter.forget M.endCat).prod
      ((Prod.sectR (𝟙_ (DrinfeldCenter B.carrier)) (DrinfeldCenter C.carrier) ⋙
        N.endCentreFunctor) ⋙ DrinfeldCenter.forget N.endCat) ⋙
          Functor.uncurry.obj c.endProdFunctor ≅
      P.endCentreFunctor ⋙ DrinfeldCenter.forget P.endCat :=
  NatIso.ofComponents
    (fun p => (mopFunctor (EndMonoidal P)).mapIso
      (@asIso _ _ _ _ (c.endCentralHom p.1 p.2) (c.isIso_endCentralHom p.1 p.2)))
    fun {p q} h => by
      refine (congrArg (· ≫ _) (c.uncurry_endProdFunctor_map _)).trans ?_
      refine congrArg (mopFunctor (EndMonoidal P)).map
        (c.endCentralHom_natural h.1 h.2 _ (fun m => ?_) _ (fun n => ?_) _ (fun x => ?_))
      · exact (endCentreFunctor_map_app M h.1 (𝟙 _) m).trans
          ((congrArg (_ ≫ ·) (MonoidalRightAction.actionHomRight_id _ _)).trans
            (Category.comp_id _))
      · exact (endCentreFunctor_map_app N (𝟙 _) h.2 n).trans (id_whisker_comp' n _ _)
      · exact endCentreFunctor_map_app P h.1 h.2 x

end TensorCat.FinBimodCat.Composite
