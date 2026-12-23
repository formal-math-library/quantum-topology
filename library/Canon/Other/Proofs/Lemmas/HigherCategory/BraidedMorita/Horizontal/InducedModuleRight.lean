import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.InducedModule.Left
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.AlgebraComposite.InducedFirst
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleActions
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.ActionIso
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Induced.Componentwise

/-!
# Horizontal composites with an identity on the left as induced modules

For a centred bimodule `N` from `C₂` to `D₂`, a horizontal composite of the identity bimodule of
`C₁` with `N` is, as a left module category over a composite of `C₁` and `C₂`, induced from `N`
along the inclusion of `C₂`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6 and Section 4.2.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

attribute [local instance] CenteredBimodule.outerRightAction CenteredBimodule.outerLeftAction

variable {k : Type w} [CommRing k] {A₁ A₂ A₃ : BraidedTensorCat.{w, v, u} k}

/-- Moving an image of the middle category past the unit is the right unitor. -/
theorem CentralAlgebra.rightUnit_crossing (C : CentralAlgebra A₁ A₂) (c : C.carrier)
    (b : A₂.carrier) :
    ((α_ c (C.central.right.obj b).1 (𝟙_ C.carrier)).hom ≫
        c ◁ ((C.central.right.obj b).2.β (𝟙_ C.carrier)).hom ≫
          (α_ c (𝟙_ C.carrier) (C.central.right.obj b).1).inv) ≫
        (ρ_ c).hom ▷ (C.central.right.obj b).1 =
      (ρ_ (c ⊗ (C.central.right.obj b).1)).hom := by
  simp [DrinfeldCenter.halfBraiding_unit]

namespace ComponentwiseBalancedFunctor

variable {C₁ D₁ : CentralAlgebra A₁ A₂} {C₂ D₂ : CentralAlgebra A₂ A₃} {X Y : CentralAlgebra A₁ A₃}
  {γ : CentralAlgebraComposition C₁ C₂ X} {γ' : CentralAlgebraComposition D₁ D₂ Y}
  {M : CenteredBimodule C₁ D₁} {N : CenteredBimodule C₂ D₂} {Z : CenteredBimodule X Y}
  (R : ComponentwiseBalancedFunctor γ γ' M N Z)

theorem objLeftLinear_assoc (m : M.carrier) (d d' : C₂.carrier) (x : N.carrier) :
    ((R.leftIso (𝟙_ C₁.carrier, d ⊗ d') m x).hom ≫
        (R.toFunctor.map (λₗ m).hom).app ((d ⊗ d') ⊙ₗ x)) ≫
        (R.toFunctor.obj m).map (αₗ d d' x).hom =
      ((γ.proj.map (((λ_ (𝟙_ C₁.carrier)).inv ×ₘ 𝟙 (d ⊗ d')) :
          (𝟙_ C₁.carrier, d ⊗ d') ⟶ (𝟙_ C₁.carrier, d) ⊗ (𝟙_ C₁.carrier, d')) ≫
          δ γ.proj (𝟙_ C₁.carrier, d) (𝟙_ C₁.carrier, d')) ⊵ₗ (R.toFunctor.obj m).obj x ≫
          (αₗ _ _ _).hom) ≫
        γ.proj.obj (𝟙_ C₁.carrier, d) ⊴ₗ ((R.leftIso (𝟙_ C₁.carrier, d') m x).hom ≫
          (R.toFunctor.map (λₗ m).hom).app (d' ⊙ₗ x)) ≫
        (R.leftIso (𝟙_ C₁.carrier, d) m (d' ⊙ₗ x)).hom ≫
          (R.toFunctor.map (λₗ m).hom).app (d ⊙ₗ d' ⊙ₗ x) := by
  have hn := R.leftIso_naturality (((λ_ (𝟙_ C₁.carrier)).inv ×ₘ 𝟙 (d ⊗ d')) :
    (𝟙_ C₁.carrier, d ⊗ d') ⟶ (𝟙_ C₁.carrier, d) ⊗ (𝟙_ C₁.carrier, d')) (𝟙 m) (𝟙 x)
  simp at hn
  simp only [MonoidalLeftAction.actionHomRight_comp, MonoidalLeftAction.comp_actionHomLeft,
    Category.assoc]
  rw [R.leftIso_naturality_fst_assoc,
    ← reassoc_of% (R.leftIso_assoc (𝟙_ C₁.carrier, d) (𝟙_ C₁.carrier, d') m x)]
  erw [reassoc_of% hn]
  have key : ∀ {F₀ F₁ F₂ F₃ F₄ : N.carrier ⥤ Z.carrier} (t₁ : F₀ ⟶ F₁) (t₂ : F₁ ⟶ F₂)
      (t₃ : F₂ ⟶ F₃) (t₄ : F₃ ⟶ F₄) {t : F₀ ⟶ F₄} {a c : N.carrier} (f : a ⟶ c),
      t₁ ≫ t₂ ≫ t₃ ≫ t₄ = t →
      t.app a ≫ F₄.map f = t₁.app a ≫ t₂.app a ≫ F₂.map f ≫ t₃.app c ≫ t₄.app c := by
    intro F₀ F₁ F₂ F₃ F₄ t₁ t₂ t₃ t₄ t a c f h
    subst h
    simp
  refine congrArg (_ ≫ ·) (key _ _ _ _ _ ?_)
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  refine congrArg R.toFunctor.map ?_
  change _ ≫ (αₗ (𝟙_ C₁.carrier) (𝟙_ C₁.carrier) m).hom ≫ 𝟙_ C₁.carrier ⊴ₗ (λₗ m).hom ≫ _ = _
  rw [← MonoidalLeftAction.actionUnitIso_hom_naturality,
    ← MonoidalLeftAction.leftUnitor_actionHom_assoc,
    ← MonoidalLeftAction.comp_actionHomLeft_assoc, Iso.inv_hom_id,
    MonoidalLeftAction.id_actionHomLeft, Category.id_comp]

/-- Fixing an object of the first factor is linear over the second algebra. -/
@[instance_reducible]
noncomputable def objLeftLinear (m : M.carrier) :
    letI := restrictLeftAction (inclRight C₁.carrier C₂.carrier ⋙ γ.proj) Z.carrier
    (R.toFunctor.obj m).LeftLinear C₂.carrier :=
  letI := restrictLeftAction (inclRight C₁.carrier C₂.carrier ⋙ γ.proj) Z.carrier
  leftLinearOfIso (fun d x ↦ R.leftIso (𝟙_ C₁.carrier, d) m x ≪≫
      (R.toFunctor.mapIso (λₗ m)).app _)
    (fun {d d'} f x ↦ (R.inclRightActionIso m x).hom.naturality f)
    (fun d {x x'} g ↦ by
      change γ.proj.obj (𝟙_ C₁.carrier, d) ⊴ₗ (R.toFunctor.obj m).map g ≫
          (R.leftIso (𝟙_ C₁.carrier, d) m x').hom ≫ (R.toFunctor.map (λₗ m).hom).app _ =
        ((R.leftIso (𝟙_ C₁.carrier, d) m x).hom ≫ (R.toFunctor.map (λₗ m).hom).app _) ≫
          (R.toFunctor.obj m).map (d ⊴ₗ g)
      rw [R.leftIso_naturality_snd_assoc, Category.assoc, NatTrans.naturality])
    (fun d d' x ↦ by
      change ((R.leftIso (𝟙_ C₁.carrier, d ⊗ d') m x).hom ≫
            (R.toFunctor.map (λₗ m).hom).app ((d ⊗ d') ⊙ₗ x)) ≫
          (R.toFunctor.obj m).map (αₗ d d' x).hom =
        (δ (inclRight C₁.carrier C₂.carrier ⋙ γ.proj) d d' ⊵ₗ (R.toFunctor.obj m).obj x ≫
            (αₗ _ _ _).hom) ≫
          γ.proj.obj (𝟙_ C₁.carrier, d) ⊴ₗ ((R.leftIso (𝟙_ C₁.carrier, d') m x).hom ≫
            (R.toFunctor.map (λₗ m).hom).app (d' ⊙ₗ x)) ≫
          (R.leftIso (𝟙_ C₁.carrier, d) m (d' ⊙ₗ x)).hom ≫
            (R.toFunctor.map (λₗ m).hom).app (d ⊙ₗ d' ⊙ₗ x)
      have hδ : δ (inclRight C₁.carrier C₂.carrier) d d' =
          ((λ_ (𝟙_ C₁.carrier)).inv ×ₘ 𝟙 (d ⊗ d')) := Prod.ext (by simp; rfl) (by simp)
      rw [comp_δ, hδ]
      exact R.objLeftLinear_assoc m d d' x)
    (fun x ↦ by
      change η (inclRight C₁.carrier C₂.carrier ⋙ γ.proj) ⊵ₗ _ ≫ (λₗ _).hom =
        ((R.leftIso (𝟙_ C₁.carrier, 𝟙_ C₂.carrier) m x).hom ≫
          (R.toFunctor.map (λₗ m).hom).app (𝟙_ C₂.carrier ⊙ₗ x)) ≫
            (R.toFunctor.obj m).map (λₗ x).hom
      have hη : η (inclRight C₁.carrier C₂.carrier) = 𝟙 _ := Prod.ext (by simp; rfl) (by simp)
      rw [comp_η, hη]
      erw [CategoryTheory.Functor.map_id]
      erw [Category.id_comp, ← R.leftIso_unit m x]
      rw [Category.assoc]
      rfl)

end ComponentwiseBalancedFunctor

namespace HorizontalComposition

section

variable {C₁ D₁ : CentralAlgebra A₁ A₂} {C₂ D₂ : CentralAlgebra A₂ A₃} {X Y : CentralAlgebra A₁ A₃}
  {γ : CentralAlgebraComposition C₁ C₂ X} {γ' : CentralAlgebraComposition D₁ D₂ Y}
  {M : CenteredBimodule C₁ D₁} {N : CenteredBimodule C₂ D₂} {Z : CenteredBimodule X Y}

/-- Acting by the images of the first algebra agrees with the balancing, read along the centred
structures. -/
theorem inducedRight_balance (n : HorizontalComposition γ γ' M N Z) (c : C₁.carrier)
    (b : A₂.carrier) (m : M.carrier) (x : N.carrier) :
    ((δ (inclLeft C₁.carrier C₂.carrier ⋙ γ.proj) c (C₁.rightFunctor.obj b) ≫
          γ.proj.obj (c, 𝟙_ C₂.carrier) ◁ γ.middle.hom.app b) ⊵ₗ
            (n.toFunctor.obj m).obj x) ≫
        (αₗ _ _ _).hom ≫
        γ.proj.obj (c, 𝟙_ C₂.carrier) ⊴ₗ
          ((n.leftIso (𝟙_ C₁.carrier, (C₂.central.left.obj b).1) m x).hom ≫
            (n.toFunctor.map (λₗ m).hom).app _) ≫
        (n.leftIso (c, 𝟙_ C₂.carrier) m ((C₂.central.left.obj b).1 ⊙ₗ x)).hom ≫
          (n.toFunctor.obj (c ⊙ₗ m)).map (λₗ _).hom =
      (n.leftIso (c ⊗ (C₁.central.right.obj b).1, 𝟙_ C₂.carrier) m x).hom ≫
        (n.toFunctor.obj _).map (λₗ x).hom ≫
        (n.toFunctor.map ((αₗ c _ m).hom ≫ c ⊴ₗ (M.centeredRight.iso b m).hom ≫
          (BimoduleCategory.middle k c m (D₁.central.right.obj b).1).inv)).app x ≫
        (n.balance (c ⊙ₗ m) b x).hom := by
  let p : C₁.carrier × C₂.carrier := (c, 𝟙_ C₂.carrier)
  let L := (C₂.central.left.obj b).1
  let R := (C₁.central.right.obj b).1
  let S := (D₁.central.right.obj b).1
  let q : C₁.carrier × C₂.carrier := (R, 𝟙_ C₂.carrier)
  let q' : C₁.carrier × C₂.carrier := (𝟙_ C₁.carrier, L)
  let z := (n.toFunctor.obj m).obj x
  let σ : R ⊙ₗ m ⟶ m ⊙ᵣ S := (M.centeredRight.iso b m).hom
  let mid : γ.proj.obj q ⟶ γ.proj.obj q' := γ.middle.hom.app b
  let bal (m' : M.carrier) (y : N.carrier) :
      (n.toFunctor.obj (m' ⊙ᵣ S)).obj y ≅ (n.toFunctor.obj m').obj (L ⊙ₗ y) := n.balance m' b y
  -- the middle isomorphism acts by the centred structure and the balancing
  have h₁ : mid ⊵ₗ z ≫ (n.leftIso q' m x).hom ≫ (n.toFunctor.map (λₗ m).hom).app (L ⊙ₗ x) =
      (n.leftIso q m x).hom ≫ (n.toFunctor.map σ).app _ ≫
        (n.toFunctor.obj (m ⊙ᵣ S)).map (λₗ x).hom ≫ (bal m x).hom :=
    (n.leftIso_middle b m x).symm
  -- the monoidal structure of the projection
  let e₀ : ((c ⊗ R, 𝟙_ C₂.carrier) : C₁.carrier × C₂.carrier) ⟶ p ⊗ q :=
    𝟙 _ ×ₘ (λ_ (𝟙_ C₂.carrier)).inv
  have hδ : δ (inclLeft C₁.carrier C₂.carrier ⋙ γ.proj) c R =
      γ.proj.map e₀ ≫ δ γ.proj p q := by
    rw [comp_δ]
    refine congrArg (γ.proj.map · ≫ _) (Prod.ext (by simp [e₀]) (by simp [e₀]; rfl))
  have hn := n.leftIso_naturality e₀ (𝟙 m) (𝟙 x)
  simp [e₀] at hn
  change ((δ (inclLeft C₁.carrier C₂.carrier ⋙ γ.proj) c R :
      γ.proj.obj (c ⊗ R, 𝟙_ C₂.carrier) ⟶ γ.proj.obj p ⊗ γ.proj.obj q) ≫
      γ.proj.obj p ◁ mid) ⊵ₗ z ≫ (αₗ (γ.proj.obj p) (γ.proj.obj q') _).hom ≫
    γ.proj.obj p ⊴ₗ ((n.leftIso q' m x).hom ≫ (n.toFunctor.map (λₗ m).hom).app (L ⊙ₗ x)) ≫
    (n.leftIso p m (L ⊙ₗ x)).hom ≫ (n.toFunctor.obj (c ⊙ₗ m)).map (λₗ (L ⊙ₗ x)).hom =
    (n.leftIso (c ⊗ R, 𝟙_ C₂.carrier) m x).hom ≫
        (n.toFunctor.obj ((c ⊗ R) ⊙ₗ m)).map (λₗ x).hom ≫
      (n.toFunctor.map ((αₗ c R m).hom ≫ c ⊴ₗ σ ≫
        (BimoduleCategory.middle k c m S).inv)).app x ≫ (bal (c ⊙ₗ m) x).hom
  rw [hδ]
  change ((γ.proj.map e₀ ≫ δ γ.proj p q) ≫ γ.proj.obj p ◁ mid) ⊵ₗ z ≫
    (αₗ (γ.proj.obj p) (γ.proj.obj q') _).hom ≫
    γ.proj.obj p ⊴ₗ ((n.leftIso q' m x).hom ≫ (n.toFunctor.map (λₗ m).hom).app (L ⊙ₗ x)) ≫
    (n.leftIso p m (L ⊙ₗ x)).hom ≫ (n.toFunctor.obj (c ⊙ₗ m)).map (λₗ (L ⊙ₗ x)).hom = _
  simp only [MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.whiskerLeft_actionHomLeft,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalLeftAction.actionHomRight_comp_assoc]
  erw [h₁]
  simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  -- acting on the balancing
  have hκ : ((αₗ (𝟙_ C₂.carrier) L x).inv ≫
      ((C₂.central.left.obj b).2.β (𝟙_ C₂.carrier)).inv ⊵ₗ x ≫
        (αₗ L (𝟙_ C₂.carrier) x).hom) ≫ L ⊴ₗ (λₗ x).hom = (λₗ (L ⊙ₗ x)).hom := by
    have hβ : ((C₂.central.left.obj b).2.β (𝟙_ C₂.carrier)).inv =
        (λ_ L).hom ≫ (ρ_ L).inv := by
      rw [← cancel_epi ((C₂.central.left.obj b).2.β (𝟙_ C₂.carrier)).hom, Iso.hom_inv_id,
        DrinfeldCenter.halfBraiding_unit]
      simp [L]
    rw [hβ]
    simp [← MonoidalLeftAction.rightUnitor_actionHom]
  have h₂ : γ.proj.obj p ⊴ₗ (bal m x).hom ≫ (n.leftIso p m (L ⊙ₗ x)).hom ≫
      (n.toFunctor.obj (c ⊙ₗ m)).map (λₗ (L ⊙ₗ x)).hom =
      (n.leftIso p (m ⊙ᵣ S) x).hom ≫
        (n.toFunctor.map (BimoduleCategory.middle k c m S).inv).app _ ≫
          (n.toFunctor.obj ((c ⊙ₗ m) ⊙ᵣ S)).map (λₗ x).hom ≫ (bal (c ⊙ₗ m) x).hom := by
    rw [show (n.toFunctor.obj ((c ⊙ₗ m) ⊙ᵣ S)).map (λₗ x).hom ≫ (bal (c ⊙ₗ m) x).hom =
        (bal (c ⊙ₗ m) (𝟙_ C₂.carrier ⊙ₗ x)).hom ≫ (n.toFunctor.obj (c ⊙ₗ m)).map (L ⊴ₗ (λₗ x).hom)
      from n.balance_naturality_right (c ⊙ₗ m) b (λₗ x).hom, ← hκ, Functor.map_comp]
    exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (n.leftIso_balance p m b x)).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))))
  erw [h₂]
  erw [n.leftIso_naturality_snd_assoc p (m ⊙ᵣ S) (λₗ x).hom, n.leftIso_naturality_fst_assoc p σ,
    ← reassoc_of% (n.leftIso_assoc p q m x)]
  erw [reassoc_of% hn]
  have aux : ∀ {F₀ F₁ F₂ F₃ : N.carrier ⥤ Z.carrier} (t₁ : F₀ ⟶ F₁) (t₂ : F₁ ⟶ F₂)
      (t₃ : F₂ ⟶ F₃) {t : F₀ ⟶ F₃} {a b c d e : N.carrier} {f : a ⟶ b} {g : b ⟶ c}
      {h : c ⟶ d} {i : d ⟶ e} {j : a ⟶ e} {W : Z.carrier} (out : F₃.obj e ⟶ W),
      t₁ ≫ t₂ ≫ t₃ = t → f ≫ g ≫ h ≫ i = j →
      F₀.map f ≫ t₁.app b ≫ F₁.map g ≫ t₂.app c ≫ F₂.map h ≫ t₃.app d ≫ F₃.map i ≫ out =
        F₀.map j ≫ t.app e ≫ out := by
    intro F₀ F₁ F₂ F₃ t₁ t₂ t₃ t a b c d e f g h i j W out ht hj
    subst ht hj
    simp
  refine congrArg (_ ≫ ·) (aux _ _ _ _ ?_ ?_)
  · rw [← Functor.map_comp, ← Functor.map_comp]
  · change _ ≫ (αₗ (𝟙_ C₂.carrier) (𝟙_ C₂.carrier) x).hom ≫ 𝟙_ C₂.carrier ⊴ₗ (λₗ x).hom ≫ _ = _
    rw [← MonoidalLeftAction.actionUnitIso_hom_naturality,
      ← MonoidalLeftAction.leftUnitor_actionHom_assoc,
      ← MonoidalLeftAction.comp_actionHomLeft_assoc, Iso.inv_hom_id,
      MonoidalLeftAction.id_actionHomLeft, Category.id_comp]

end

variable {C₁ : CentralAlgebra A₁ A₂} {C₂ D₂ : CentralAlgebra A₂ A₃} {X Y : CentralAlgebra A₁ A₃}
  {γ : CentralAlgebraComposition C₁ C₂ X} {γ' : CentralAlgebraComposition C₁ D₂ Y}
  {N : CenteredBimodule C₂ D₂} {Z : CenteredBimodule X Y}
  (n : HorizontalComposition γ γ' C₁.identityBimodule N Z)

private theorem unit_square {V : Type*} [Category V] {x₀ a₁ a₂ a₃ y₀ s₁ w₀ w₁ z z' : V}
    {P : x₀ ⟶ a₁} {Q : a₁ ⟶ a₂} {U : a₂ ⟶ a₃} {l : a₃ ⟶ y₀} {lam : y₀ ⟶ z} {ρ₂ : z ⟶ z'}
    {l' : x₀ ⟶ s₁} {lam' : s₁ ⟶ w₀} {J : w₀ ⟶ w₁} {B : w₁ ⟶ z} {u : V} {t : w₁ ⟶ u}
    {ρ₁ : w₀ ⟶ u} {B' : u ⟶ z'} (h : P ≫ Q ≫ U ≫ l ≫ lam = l' ≫ lam' ≫ J ≫ B)
    (hB : t ≫ B' = B ≫ ρ₂) (hρ : J ≫ t = ρ₁) :
    (P ≫ Q ≫ U) ≫ (l ≫ lam) ≫ ρ₂ = ((l' ≫ lam') ≫ ρ₁) ≫ B' := by
  simp only [Category.assoc]
  rw [reassoc_of% h, ← hB, ← hρ, Category.assoc]

/-- Acting by the images of `C₁` on the pairings of its unit is the pairing. -/
noncomputable def inclLeftUnitIso (x : N.carrier) :
    inclLeft C₁.carrier C₂.carrier ⋙ γ.proj ⋙
        (MonoidalLeftAction.curriedAction X.carrier Z.carrier).flip.obj
          ((n.toFunctor.obj (𝟙_ C₁.carrier)).obj x) ≅
      n.toFunctor.flip.obj x :=
  n.toComponentwiseBalancedFunctor.inclLeftActionIso (𝟙_ C₁.carrier) x ≪≫
    Functor.isoWhiskerRight (rightUnitorNatIso C₁.carrier) (n.toFunctor.flip.obj x)

/-- The identification is natural in the object paired with the unit. -/
theorem inclLeftUnitIso_naturality (c : C₁.carrier) {x x' : N.carrier} (f : x ⟶ x') :
    γ.proj.obj (c, 𝟙_ C₂.carrier) ⊴ₗ (n.toFunctor.obj (𝟙_ C₁.carrier)).map f ≫
        ((n.inclLeftUnitIso x').app c).hom =
      ((n.inclLeftUnitIso x).app c).hom ≫ (n.toFunctor.obj c).map f := by
  have key : ∀ {m : C₁.identityBimodule.carrier}
      (r : c ⊙ₗ m ⟶ (c : C₁.identityBimodule.carrier)),
      γ.proj.obj (c, 𝟙_ C₂.carrier) ⊴ₗ (n.toFunctor.obj m).map f ≫
          ((n.leftIso (c, 𝟙_ C₂.carrier) m x').hom ≫
            (n.toFunctor.obj (c ⊙ₗ m)).map (λₗ x').hom) ≫ (n.toFunctor.map r).app x' =
        (((n.leftIso (c, 𝟙_ C₂.carrier) m x).hom ≫
            (n.toFunctor.obj (c ⊙ₗ m)).map (λₗ x).hom) ≫ (n.toFunctor.map r).app x) ≫
          (n.toFunctor.obj _).map f := fun r ↦ by
    simp only [Category.assoc]
    rw [n.leftIso_naturality_snd_assoc, ← Functor.map_comp_assoc,
      ← MonoidalLeftAction.actionUnitIso_hom_naturality, Functor.map_comp_assoc,
      NatTrans.naturality]
  exact key _

/-- A horizontal composite with an identity bimodule on the left is induced from the other
bimodule. -/
theorem isBalancedDeligneKellyProduct_inducedRight :
    letI := MonoidalCategory.selRightfAction X.carrier
    letI := restrictRightAction (inclRight C₁.carrier C₂.carrier ⋙ γ.proj) X.carrier
    ((BalancedFunctor.ofLeftAction
        (fun x ↦ (Z.toTensorCatBimodule.isCocontinuousLinear_left x).isRightExactLinear)
        fun z ↦ (Z.toTensorCatBimodule.isCocontinuousLinear_left' z).isRightExactLinear
      ).restrictAlongRight (inclRight C₁.carrier C₂.carrier ⋙ γ.proj)
        (n.toFunctor.obj (𝟙_ C₁.carrier))
        (n.toComponentwiseBalancedFunctor.objLeftLinear (𝟙_ C₁.carrier))
        (n.rightExactLinear_left (𝟙_ C₁.carrier))).IsBalancedDeligneKellyProduct := by
  let := MonoidalCategory.selRightfAction X.carrier
  let := MonoidalCategory.selRightfAction C₁.carrier
  let := MonoidalCategory.selfLeftAction C₂.carrier
  let g := inclRight C₁.carrier C₂.carrier ⋙ γ.proj
  let := restrictRightAction g X.carrier
  let := restrictRightAction C₁.rightFunctor C₁.carrier
  let := restrictLeftAction C₂.leftFunctor C₂.carrier
  let := restrictLeftAction C₂.leftFunctor N.carrier
  let XX := X.toTensorCat.regularBimodule
  have := X.toPresentableLinearCategory.isLocallyPresentable
  have := n.universal.isLocallyPresentable
  have hj := n.universal.isCocontinuousBilinear.cocontinuousLinear_left (𝟙_ C₁.carrier)
  have h₁ : ∀ d : C₂.carrier,
      IsCocontinuousLinear k (MonoidalRightAction.actionRight X.carrier d) :=
    fun d ↦ XX.isCocontinuousLinear_right (g.obj d)
  have h₂ : ∀ x : X.carrier, IsCocontinuousLinear k
      (MonoidalRightAction.actionLeft C₂.carrier x : C₂.carrier ⥤ X.carrier) :=
    fun x ↦ γ.isCocontinuousLinear_inclRight.comp (XX.isCocontinuousLinear_right' x)
  let B := (BalancedFunctor.ofLeftAction
        (fun x ↦ (Z.toTensorCatBimodule.isCocontinuousLinear_left x).isRightExactLinear)
        fun z ↦ (Z.toTensorCatBimodule.isCocontinuousLinear_left' z).isRightExactLinear
      ).restrictAlongRight g (n.toFunctor.obj (𝟙_ C₁.carrier))
        (n.toComponentwiseBalancedFunctor.objLeftLinear (𝟙_ C₁.carrier))
        (n.rightExactLinear_left (𝟙_ C₁.carrier))
  let B' : CocontinuousBalancedFunctor k C₂.carrier X.carrier N.carrier Z.carrier :=
    ⟨B, fun x ↦ hj.comp (Z.toTensorCatBimodule.isCocontinuousLinear_left x),
      fun y ↦ Z.toTensorCatBimodule.isCocontinuousLinear_left'
        ((n.toFunctor.obj (𝟙_ C₁.carrier)).obj y)⟩
  refine (BalancedFunctor.isBalancedDeligneKellyProduct_restrictAlong_iff
    (g := C₂.leftFunctor) (j := inclLeft C₁.carrier C₂.carrier ⋙ γ.proj)
    (hj' := γ.isCocontinuousLinear_inclLeft)
    (γ.isBalancedDeligneKellyProduct_inducedLeft (fun d ↦ (h₁ d).isRightExactLinear)
      fun x ↦ (h₂ x).isRightExactLinear) h₁
    (fun y ↦ N.toTensorCatBimodule.isCocontinuousLinear_left' y)
    (fun d ↦ N.toTensorCatBimodule.isCocontinuousLinear_left d) B').1 ?_
  let T : BalancedFunctor k A₂.carrier C₁.identityBimodule.carrier N.carrier Z.carrier :=
    n.toBalancedFunctor
  have hT : T.IsBalancedDeligneKellyProduct := n.universal
  let R := ((BalancedFunctor.restrictAlongFunctor C₂.leftFunctor
    (inclLeft C₁.carrier C₂.carrier ⋙ γ.proj) γ.firstLinear
    γ.isCocontinuousLinear_inclLeft).obj B').obj
  let ψ : R.toFunctor ≅ T.toFunctor := NatIso.ofComponents
    (fun c ↦ NatIso.ofComponents (fun x ↦ (n.inclLeftUnitIso x).app c) fun {x x'} f ↦
      n.inclLeftUnitIso_naturality c f)
    fun {c c'} f ↦ NatTrans.ext (funext fun x ↦ (n.inclLeftUnitIso x).hom.naturality f)
  have key : ∀ c b x, (R.balance c b x).hom ≫ (ψ.hom.app c).app (b ⊙ₗ x) =
      (ψ.hom.app (c ⊙ᵣ b)).app x ≫ (T.balance c b x).hom := fun c b x ↦
    unit_square (inducedRight_balance n c b (𝟙_ C₁.carrier) x)
      (n.balance_naturality_left (M := C₁.identityBimodule.carrier) (ρ_ c).hom b x)
      ((congr_app (n.toFunctor.map_comp _ _) x).symm.trans
        (congrArg (fun t ↦ (n.toFunctor.map t).app x) (C₁.rightUnit_crossing c b)))
  refine hT.of_iso
    { hom := { toNatTrans := ψ.inv
               comm := fun c b x ↦ (CommSq.horiz_inv (f := (ψ.app (c ⊙ᵣ b)).app x)
                 (i := (ψ.app c).app (b ⊙ₗ x)) ⟨(key c b x).symm⟩).w.symm }
      inv := { toNatTrans := ψ.hom, comm := key }
      hom_inv_id := BalancedFunctor.hom_ext ψ.inv_hom_id
      inv_hom_id := BalancedFunctor.hom_ext ψ.hom_inv_id }
    ((BalancedFunctor.restrictAlongFunctor C₂.leftFunctor
      (inclLeft C₁.carrier C₂.carrier ⋙ γ.proj) γ.firstLinear
      γ.isCocontinuousLinear_inclLeft).obj B').property

end HorizontalComposition

end Canon
