/-
Extension data from their core.
-/
import Canon.Lemmas.Published5.ExtensionCore
import Canon.Lemmas.Published5.UnitIso
import Canon.Published5.ExtensionData

/-!
# Extension data from their core

* `Published5.ExtensionCore.actL`, `actR`: the isomorphisms `u b ⊠ x ≅ b ⊙ x` and `x ⊠ u b ≅ x ⊙ b`.
* `Published5.ExtensionData.ofCore`: the extension data with these as unit isomorphisms.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]

namespace ExtensionCore

variable (D : ExtensionCore C G)

/-- The value at `b` acts on the left by multiplication with `b`. -/
def actL {g : G} (b : C.carrier) (x : (D.component g).carrier) :
    ((D.mul (one_mul g)).obj (D.emb.obj b)).obj x ≅ b ⊙ₗ x :=
  ((D.mul (one_mul g)).mapIso (D.multL b)).app x ≪≫
    (Functor.LeftLinear.μₗIso ((D.mul (one_mul g)).flip.obj x) b D.one).symm ≪≫
      (MonoidalLeftAction.actionLeft _ b).mapIso (D.lUnit x)

/-- The value at `b` acts on the right by multiplication with `b`. -/
def actR {g : G} (x : (D.component g).carrier) (b : C.carrier) :
    ((D.mul (mul_one g)).obj x).obj (D.emb.obj b) ≅ x ⊙ᵣ b :=
  ((D.mul (mul_one g)).obj x).mapIso (D.multR b) ≪≫
    (Functor.RightLinear.μᵣIso ((D.mul (mul_one g)).obj x) D.one b).symm ≪≫
      (MonoidalRightAction.actionRight _ b).mapIso (D.rUnit x)

theorem actL_hom {g : G} (b : C.carrier) (x : (D.component g).carrier) :
    (D.actL b x).hom = ((D.mul (one_mul g)).map (D.multL b).hom).app x ≫
      δₗ ((D.mul (one_mul g)).flip.obj x) b D.one ≫ b ⊴ₗ (D.lUnit x).hom :=
  rfl

theorem actR_hom {g : G} (x : (D.component g).carrier) (b : C.carrier) :
    (D.actR x b).hom = ((D.mul (mul_one g)).obj x).map (D.multR b).hom ≫
      δᵣ ((D.mul (mul_one g)).obj x) D.one b ≫ (D.rUnit x).hom ⊵ᵣ b :=
  rfl

@[reassoc]
theorem bal_natural_left {g h m : G} (p : g * h = m) {x x' : (D.component g).carrier} (f : x ⟶ x')
    (b : C.carrier) (y : (D.component h).carrier) :
    ((D.mul p).map (f ⊵ᵣ b)).app y ≫ ((D.product p).functor.balancing x' b y).hom =
      ((D.product p).functor.balancing x b y).hom ≫ ((D.mul p).map f).app (b ⊙ₗ y) := by
  simpa using (D.product p).functor.balancing_naturality f (𝟙 b) (𝟙 y)

@[reassoc]
theorem bal_natural_right {g h m : G} (p : g * h = m) (x : (D.component g).carrier)
    (b : C.carrier) {y y' : (D.component h).carrier} (f : y ⟶ y') :
    ((D.mul p).obj (x ⊙ᵣ b)).map f ≫ ((D.product p).functor.balancing x b y').hom =
      ((D.product p).functor.balancing x b y).hom ≫ ((D.mul p).obj x).map (b ⊴ₗ f) := by
  simpa using (D.product p).functor.balancing_naturality (𝟙 x) (𝟙 b) f

theorem actL_hom_eq {g : G} (b : C.carrier) (x : (D.component g).carrier) :
    (D.actL b x).hom = ((D.mul (one_mul g)).map (D.multR b).hom).app x ≫
      ((D.product (one_mul g)).functor.balancing D.one b x).hom ≫ (D.lUnit (b ⊙ₗ x)).hom := by
  let A := D.assoc (one_mul 1) (one_mul g) (one_mul g) (one_mul g)
  let P := D.mul (one_mul g)
  let β := (D.product (one_mul g)).functor.balancing
  let β' := (D.product (one_mul 1)).functor.balancing
  have hA {y y' : (D.component 1).carrier} (f : y ⟶ y') :
      (P.map (((D.mul (one_mul 1)).obj D.one).map f)).app x ≫ (A.iso D.one y' x).hom =
        (A.iso D.one y x).hom ≫ (P.obj D.one).map ((P.map f).app x) :=
    D.familyTensor.assoc_middle (one_mul 1) (one_mul g) (one_mul g) (one_mul g) D.one f x
  have h₁ : (A.iso D.one (D.emb.obj b) x).hom ≫ (P.obj D.one).map (D.actL b x).hom =
      (P.map (((D.mul (one_mul 1)).obj D.one).map (D.multL b).hom ≫ (β' D.one b D.one).inv ≫
        (D.rUnit (D.one ⊙ᵣ b)).hom)).app x ≫ (β D.one b x).hom := by
    have h : (A.iso D.one (b ⊙ₗ D.one) x).hom ≫ (P.obj D.one).map (δₗ (P.flip.obj x) b D.one) =
        (P.map (β' D.one b D.one).inv).app x ≫ (A.iso (D.one ⊙ᵣ b) D.one x).hom ≫
          (β D.one b ((P.obj D.one).obj x)).hom := by
      rw [← A.iso_balancing_left, ← NatTrans.comp_app_assoc, ← P.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
    have h' : (β D.one b ((P.obj D.one).obj x)).hom ≫ (P.obj D.one).map (b ⊴ₗ (D.lUnit x).hom) =
        (P.obj (D.one ⊙ᵣ b)).map (D.lUnit x).hom ≫ (β D.one b x).hom :=
      (D.bal_natural_right (one_mul g) D.one b (D.lUnit x).hom).symm
    have h'' : (A.iso (D.one ⊙ᵣ b) D.one x).hom ≫ (P.obj (D.one ⊙ᵣ b)).map (D.lUnit x).hom =
        (P.map (D.rUnit (D.one ⊙ᵣ b)).hom).app x := D.familyUnit.triangle (one_mul g) (D.one ⊙ᵣ b) x
    rw [actL_hom, Functor.map_comp, Functor.map_comp, ← reassoc_of% hA, reassoc_of% h, h',
      reassoc_of% h'']
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  have h₂ : (A.iso D.one (D.emb.obj b) x).hom ≫ (P.obj D.one).map ((P.map (D.multR b).hom).app x ≫
        (β D.one b x).hom ≫ (D.lUnit (b ⊙ₗ x)).hom) =
      (P.map (((D.mul (one_mul 1)).obj D.one).map (D.multR b).hom ≫
        δᵣ ((D.mul (one_mul 1)).obj D.one) D.one b ≫ D.familyUnit.iso.hom ⊵ᵣ b)).app x ≫
          (β D.one b x).hom := by
    have h := A.iso_balancing_right D.one D.one b x
    have h' : (A.iso D.one D.one (b ⊙ₗ x)).hom ≫ (P.obj D.one).map (D.lUnit (b ⊙ₗ x)).hom =
        (P.map D.familyUnit.iso.hom).app (b ⊙ₗ x) := by
      rw [D.familyUnit.map_leftUnitor]
      exact Iso.hom_inv_id_assoc _ _
    have h'' := D.bal_natural_left (one_mul g) D.familyUnit.iso.hom b x
    rw [Functor.map_comp, Functor.map_comp, ← reassoc_of% hA, ← reassoc_of% h, h']
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
    exact congrArg (fun t => _ ≫ _ ≫ t) h''.symm
  apply (D.familyUnit.left g).map_injective
  rw [← cancel_epi (A.iso D.one (D.emb.obj b) x).hom]
  exact h₁.trans ((congrArg (fun t => (P.map t).app x ≫ (β D.one b x).hom)
    (D.multL_unit b).symm).trans h₂.symm)

/-- The triangle. -/
theorem triangle {g h m : G} (p : g * h = m) (x : (D.component g).carrier) (b : C.carrier)
    (y : (D.component h).carrier) :
    ((D.assoc (mul_one g) p (one_mul h) p).iso x (D.emb.obj b) y).hom ≫
        ((D.mul p).obj x).map (D.actL b y).hom =
      ((D.mul p).map (D.actR x b).hom).app y ≫ ((D.product p).functor.balancing x b y).hom := by
  let A := D.assoc (mul_one g) p (one_mul h) p
  have hA : ((D.mul p).map (((D.mul (mul_one g)).obj x).map (D.multR b).hom)).app y ≫
      (A.iso x (D.one ⊙ᵣ b) y).hom = (A.iso x (D.emb.obj b) y).hom ≫
        ((D.mul p).obj x).map (((D.mul (one_mul h)).map (D.multR b).hom).app y) :=
    D.familyTensor.assoc_middle (mul_one g) p (one_mul h) p x (D.multR b).hom y
  have h₁ := A.iso_balancing_right x D.one b y
  have h₂ : (A.iso x D.one (b ⊙ₗ y)).hom ≫ ((D.mul p).obj x).map (D.lUnit (b ⊙ₗ y)).hom =
      ((D.mul p).map (D.rUnit x).hom).app (b ⊙ₗ y) := D.familyUnit.triangle p x (b ⊙ₗ y)
  rw [actL_hom_eq, Functor.map_comp, Functor.map_comp, ← reassoc_of% hA, ← reassoc_of% h₁, h₂,
    ← D.bal_natural_left p (D.rUnit x).hom b y, actR_hom]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]

theorem actR_hom_eq {g : G} (x : (D.component g).carrier) (b : C.carrier) :
    (D.actR x b).hom = ((D.mul (mul_one g)).obj x).map (D.multL b).hom ≫
      ((D.product (mul_one g)).functor.balancing x b D.one).inv ≫ (D.rUnit (x ⊙ᵣ b)).hom := by
  let A := D.assoc (mul_one g) (mul_one g) (one_mul 1) (mul_one g)
  let P := D.mul (mul_one g)
  let β := (D.product (mul_one g)).functor.balancing
  apply (D.familyUnit.right g).map_injective
  rw [← cancel_mono (β x b D.one).hom]
  refine (D.triangle (mul_one g) x b D.one).symm.trans ?_
  have hA : (P.map ((P.obj x).map (D.multL b).hom)).app D.one ≫ (A.iso x (b ⊙ₗ D.one) D.one).hom =
      (A.iso x (D.emb.obj b) D.one).hom ≫
        (P.obj x).map (((D.mul (one_mul 1)).map (D.multL b).hom).app D.one) :=
    D.familyTensor.assoc_middle (mul_one g) (mul_one g) (one_mul 1) (mul_one g) x (D.multL b).hom
      D.one
  have h₁ : (A.iso x (b ⊙ₗ D.one) D.one).hom ≫
      (P.obj x).map (δₗ ((D.mul (one_mul 1)).flip.obj D.one) b D.one) =
        (P.map (β x b D.one).inv).app D.one ≫ (A.iso (x ⊙ᵣ b) D.one D.one).hom ≫
          (β x b (((D.mul (one_mul 1)).obj D.one).obj D.one)).hom := by
    rw [← A.iso_balancing_left, ← NatTrans.comp_app_assoc, ← P.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  have h₂ : (β x b (((D.mul (one_mul 1)).obj D.one).obj D.one)).hom ≫
      (P.obj x).map (b ⊴ₗ (D.lUnit D.one).hom) =
        (P.obj (x ⊙ᵣ b)).map (D.lUnit D.one).hom ≫ (β x b D.one).hom :=
    (D.bal_natural_right (mul_one g) x b (D.lUnit D.one).hom).symm
  have h₃ : (A.iso (x ⊙ᵣ b) D.one D.one).hom ≫ (P.obj (x ⊙ᵣ b)).map (D.lUnit D.one).hom =
      (P.map (D.rUnit (x ⊙ᵣ b)).hom).app D.one := D.familyUnit.triangle (mul_one g) (x ⊙ᵣ b) D.one
  rw [actL_hom, Functor.map_comp, Functor.map_comp, ← reassoc_of% hA, reassoc_of% h₁, h₂,
    reassoc_of% h₃]
  change _ = (P.map ((P.obj x).map (D.multL b).hom ≫ (β x b D.one).inv ≫
    (D.rUnit (x ⊙ᵣ b)).hom)).app D.one ≫ _
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]

theorem actL_natural {g : G} {c c' : C.carrier} {x x' : (D.component g).carrier} (f : c ⟶ c')
    (u : x ⟶ x') :
    ((D.mul (one_mul g)).map (D.emb.map f)).app x ≫ ((D.mul (one_mul g)).obj (D.emb.obj c')).map u ≫
        (D.actL c' x').hom = (D.actL c x).hom ≫ f ⊵ₗ x ≫ c' ⊴ₗ u := by
  have h₁ : ((D.mul (one_mul g)).obj (c ⊙ₗ D.one)).map u ≫
      δₗ ((D.mul (one_mul g)).flip.obj x') c D.one = δₗ ((D.mul (one_mul g)).flip.obj x) c D.one ≫
        c ⊴ₗ ((D.mul (one_mul g)).obj D.one).map u :=
    (D.product (one_mul g)).isBimoduleBalanced.1 c D.one u
  have h₂ : ((D.mul (one_mul g)).map (f ⊵ₗ D.one)).app x' ≫
      δₗ ((D.mul (one_mul g)).flip.obj x') c' D.one = δₗ ((D.mul (one_mul g)).flip.obj x') c D.one ≫
        f ⊵ₗ ((D.mul (one_mul g)).obj D.one).obj x' :=
    δₗ_naturality_left ((D.mul (one_mul g)).flip.obj x') f D.one
  have h₃ : c ⊴ₗ ((D.mul (one_mul g)).obj D.one).map u ≫
      f ⊵ₗ ((D.mul (one_mul g)).obj D.one).obj x' ≫ c' ⊴ₗ (D.lUnit x').hom =
        c ⊴ₗ (D.lUnit x).hom ≫ f ⊵ₗ x ≫ c' ⊴ₗ u := by
    rw [← MonoidalLeftAction.action_exchange, ← MonoidalLeftAction.action_exchange,
      ← MonoidalLeftAction.actionHomRight_comp_assoc,
      ← MonoidalLeftAction.actionHomRight_comp_assoc, D.familyUnit.leftUnitor_naturality u]
  rw [actL_hom, actL_hom, ← NatTrans.naturality_assoc, ← NatTrans.comp_app_assoc,
    ← Functor.map_comp, multL_natural, Functor.map_comp, NatTrans.comp_app, Category.assoc,
    reassoc_of% h₂,
    NatTrans.naturality_assoc, reassoc_of% h₁, h₃, Category.assoc, Category.assoc]

theorem actL_tensor {g : G} (c b : C.carrier) (x : (D.component g).carrier) :
    (D.actL (c ⊗ b) x).hom ≫ (αₗ c b x).hom = ((D.mul (one_mul g)).map (D.embLeft c b).hom).app x ≫
      δₗ ((D.mul (one_mul g)).flip.obj x) c (D.emb.obj b) ≫ c ⊴ₗ (D.actL b x).hom := by
  have h₁ : δₗ ((D.mul (one_mul g)).flip.obj x) (c ⊗ b) D.one ≫
      (αₗ c b (((D.mul (one_mul g)).obj D.one).obj x)).hom =
        ((D.mul (one_mul g)).map (αₗ c b D.one).hom).app x ≫
          δₗ ((D.mul (one_mul g)).flip.obj x) c (b ⊙ₗ D.one) ≫
            c ⊴ₗ δₗ ((D.mul (one_mul g)).flip.obj x) b D.one :=
    δₗ_associativity ((D.mul (one_mul g)).flip.obj x) c b D.one
  have h₂ : ((D.mul (one_mul g)).map (c ⊴ₗ (D.multL b).hom)).app x ≫
      δₗ ((D.mul (one_mul g)).flip.obj x) c (b ⊙ₗ D.one) =
        δₗ ((D.mul (one_mul g)).flip.obj x) c (D.emb.obj b) ≫
          c ⊴ₗ ((D.mul (one_mul g)).map (D.multL b).hom).app x :=
    δₗ_naturality_right ((D.mul (one_mul g)).flip.obj x) c (D.multL b).hom
  have h₃ : (c ⊗ b) ⊴ₗ (D.lUnit x).hom ≫ (αₗ c b x).hom =
      (αₗ c b (((D.mul (one_mul g)).obj D.one).obj x)).hom ≫ c ⊴ₗ b ⊴ₗ (D.lUnit x).hom := by
    simp
  rw [actL_hom, actL_hom]
  simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp]
  rw [← reassoc_of% h₂, h₃, reassoc_of% h₁, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
    multL_tensor, Functor.map_comp, NatTrans.comp_app_assoc]

theorem actL_balancing {g : G} (c b : C.carrier) (x : (D.component g).carrier) :
    (D.actL (c ⊗ b) x).hom ≫ (αₗ c b x).hom = ((D.mul (one_mul g)).map (D.embRight c b).hom).app x ≫
      ((D.product (one_mul g)).functor.balancing (D.emb.obj c) b x).hom ≫
        (D.actL c (b ⊙ₗ x)).hom := by
  have h₁ : ((D.product (one_mul g)).functor.balancing (c ⊙ₗ D.one) b x).hom ≫
      δₗ ((D.mul (one_mul g)).flip.obj (b ⊙ₗ x)) c D.one =
        ((D.mul (one_mul g)).map (BimoduleCategory.middleAssocIso c D.one b).hom).app x ≫
          δₗ ((D.mul (one_mul g)).flip.obj x) c (D.one ⊙ᵣ b) ≫
            c ⊴ₗ ((D.product (one_mul g)).functor.balancing D.one b x).hom :=
    (D.product (one_mul g)).isBimoduleBalanced.2.2.2.1 c D.one b x
  have h₂ : ((D.mul (one_mul g)).map (c ⊴ₗ (D.multR b).hom)).app x ≫
      δₗ ((D.mul (one_mul g)).flip.obj x) c (D.one ⊙ᵣ b) =
        δₗ ((D.mul (one_mul g)).flip.obj x) c (D.emb.obj b) ≫
          c ⊴ₗ ((D.mul (one_mul g)).map (D.multR b).hom).app x :=
    δₗ_naturality_right ((D.mul (one_mul g)).flip.obj x) c (D.multR b).hom
  have h₃ := congrArg (fun t => ((D.mul (one_mul g)).map t).app x) (D.multL_middle c b)
  simp only [Functor.map_comp, NatTrans.comp_app] at h₃
  rw [actL_tensor, actL_hom_eq, actL_hom, ← bal_natural_left_assoc, reassoc_of% h₁, reassoc_of% h₃,
    reassoc_of% h₂]
  simp only [MonoidalLeftAction.actionHomRight_comp]

theorem actL_right {g : G} (c : C.carrier) (x : (D.component g).carrier) (b : C.carrier) :
    δᵣ ((D.mul (one_mul g)).obj (D.emb.obj c)) x b ≫ (D.actL c x).hom ⊵ᵣ b =
      (D.actL c (x ⊙ᵣ b)).hom ≫ (BimoduleCategory.middleAssocIso c x b).inv := by
  have h₁ : δₗ ((D.mul (one_mul g)).flip.obj (x ⊙ᵣ b)) c D.one ≫
      c ⊴ₗ δᵣ ((D.mul (one_mul g)).obj D.one) x b = δᵣ ((D.mul (one_mul g)).obj (c ⊙ₗ D.one)) x b ≫
        δₗ ((D.mul (one_mul g)).flip.obj x) c D.one ⊵ᵣ b ≫
          (BimoduleCategory.middleAssocIso c (((D.mul (one_mul g)).obj D.one).obj x) b).hom :=
    (D.product (one_mul g)).isBimoduleBalanced.2.2.1 c D.one x b
  have h₂ : ((D.mul (one_mul g)).map (D.multL c).hom).app (x ⊙ᵣ b) ≫
      δᵣ ((D.mul (one_mul g)).obj (c ⊙ₗ D.one)) x b =
        δᵣ ((D.mul (one_mul g)).obj (D.emb.obj c)) x b ≫
          ((D.mul (one_mul g)).map (D.multL c).hom).app x ⊵ᵣ b :=
    (D.product (one_mul g)).isBimoduleBalanced.2.1 (D.multL c).hom x b
  have h₃ : (BimoduleCategory.middleAssocIso c (((D.mul (one_mul g)).obj D.one).obj x) b).hom ≫
      c ⊴ₗ (D.lUnit x).hom ⊵ᵣ b = (c ⊴ₗ (D.lUnit x).hom) ⊵ᵣ b ≫
        (BimoduleCategory.middleAssocIso c x b).hom := by
    simpa using (BimoduleCategory.middleAssocIso_hom_naturality (𝟙 c) (D.lUnit x).hom (𝟙 b)).symm
  rw [Iso.eq_comp_inv, actL_hom, actL_hom, leftUnitor_right, MonoidalLeftAction.actionHomRight_comp,
    reassoc_of% h₁, h₃, reassoc_of% h₂]
  simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]

theorem actR_natural {g : G} {x x' : (D.component g).carrier} {c c' : C.carrier} (u : x ⟶ x')
    (f : c ⟶ c') :
    ((D.mul (mul_one g)).map u).app (D.emb.obj c) ≫ ((D.mul (mul_one g)).obj x').map (D.emb.map f) ≫
        (D.actR x' c').hom = (D.actR x c).hom ≫ u ⊵ᵣ c ≫ x' ⊴ᵣ f := by
  have h₁ : ((D.mul (mul_one g)).map u).app (D.one ⊙ᵣ c) ≫
      δᵣ ((D.mul (mul_one g)).obj x') D.one c = δᵣ ((D.mul (mul_one g)).obj x) D.one c ≫
        ((D.mul (mul_one g)).map u).app D.one ⊵ᵣ c :=
    (D.product (mul_one g)).isBimoduleBalanced.2.1 u D.one c
  have h₂ : ((D.mul (mul_one g)).obj x').map (D.one ⊴ᵣ f) ≫
      δᵣ ((D.mul (mul_one g)).obj x') D.one c' = δᵣ ((D.mul (mul_one g)).obj x') D.one c ≫
        ((D.mul (mul_one g)).obj x').obj D.one ⊴ᵣ f :=
    δᵣ_naturality_right ((D.mul (mul_one g)).obj x') D.one f
  have h₃ : ((D.mul (mul_one g)).map u).app D.one ⊵ᵣ c ≫
      ((D.mul (mul_one g)).obj x').obj D.one ⊴ᵣ f ≫ (D.rUnit x').hom ⊵ᵣ c' =
        (D.rUnit x).hom ⊵ᵣ c ≫ u ⊵ᵣ c ≫ x' ⊴ᵣ f := by
    rw [MonoidalRightAction.action_exchange, ← MonoidalRightAction.comp_actionHomLeft_assoc,
      ← MonoidalRightAction.comp_actionHomLeft_assoc, D.familyUnit.rightUnitor_naturality u]
  rw [actR_hom, actR_hom, ← Functor.map_comp_assoc, multR_natural, Functor.map_comp_assoc,
    reassoc_of% h₂, ← NatTrans.naturality_assoc, reassoc_of% h₁, h₃, Category.assoc, Category.assoc]

theorem actR_tensor {g : G} (x : (D.component g).carrier) (c b : C.carrier) :
    (D.actR x (c ⊗ b)).hom ≫ (αᵣ x c b).hom = ((D.mul (mul_one g)).obj x).map (D.embRight c b).hom ≫
      δᵣ ((D.mul (mul_one g)).obj x) (D.emb.obj c) b ≫ (D.actR x c).hom ⊵ᵣ b := by
  have h₁ : δᵣ ((D.mul (mul_one g)).obj x) D.one (c ⊗ b) ≫
      (αᵣ (((D.mul (mul_one g)).obj x).obj D.one) c b).hom =
        ((D.mul (mul_one g)).obj x).map (αᵣ D.one c b).hom ≫
          δᵣ ((D.mul (mul_one g)).obj x) (D.one ⊙ᵣ c) b ≫
            δᵣ ((D.mul (mul_one g)).obj x) D.one c ⊵ᵣ b :=
    δᵣ_associativity ((D.mul (mul_one g)).obj x) D.one c b
  have h₂ : ((D.mul (mul_one g)).obj x).map ((D.multR c).hom ⊵ᵣ b) ≫
      δᵣ ((D.mul (mul_one g)).obj x) (D.one ⊙ᵣ c) b =
        δᵣ ((D.mul (mul_one g)).obj x) (D.emb.obj c) b ≫
          ((D.mul (mul_one g)).obj x).map (D.multR c).hom ⊵ᵣ b :=
    δᵣ_naturality_left ((D.mul (mul_one g)).obj x) (D.multR c).hom b
  have h₃ : (D.rUnit x).hom ⊵ᵣ (c ⊗ b) ≫ (αᵣ x c b).hom =
      (αᵣ (((D.mul (mul_one g)).obj x).obj D.one) c b).hom ≫ ((D.rUnit x).hom ⊵ᵣ c) ⊵ᵣ b := by
    simp
  rw [actR_hom, actR_hom]
  simp only [Category.assoc, MonoidalRightAction.comp_actionHomLeft]
  rw [← reassoc_of% h₂, h₃, reassoc_of% h₁, ← Functor.map_comp_assoc, multR_tensor,
    Functor.map_comp_assoc]

theorem actR_left {g : G} (a : C.carrier) (x : (D.component g).carrier) (c : C.carrier) :
    (D.actR (a ⊙ₗ x) c).hom ≫ (BimoduleCategory.middleAssocIso a x c).hom =
      δₗ ((D.mul (mul_one g)).flip.obj (D.emb.obj c)) a x ≫ a ⊴ₗ (D.actR x c).hom := by
  have h₁ : δₗ ((D.mul (mul_one g)).flip.obj (D.one ⊙ᵣ c)) a x ≫
      a ⊴ₗ δᵣ ((D.mul (mul_one g)).obj x) D.one c = δᵣ ((D.mul (mul_one g)).obj (a ⊙ₗ x)) D.one c ≫
        δₗ ((D.mul (mul_one g)).flip.obj D.one) a x ⊵ᵣ c ≫
          (BimoduleCategory.middleAssocIso a (((D.mul (mul_one g)).obj x).obj D.one) c).hom :=
    (D.product (mul_one g)).isBimoduleBalanced.2.2.1 a x D.one c
  have h₂ : ((D.mul (mul_one g)).obj (a ⊙ₗ x)).map (D.multR c).hom ≫
      δₗ ((D.mul (mul_one g)).flip.obj (D.one ⊙ᵣ c)) a x =
        δₗ ((D.mul (mul_one g)).flip.obj (D.emb.obj c)) a x ≫
          a ⊴ₗ ((D.mul (mul_one g)).obj x).map (D.multR c).hom :=
    (D.product (mul_one g)).isBimoduleBalanced.1 a x (D.multR c).hom
  have h₃ : (a ⊴ₗ (D.rUnit x).hom) ⊵ᵣ c ≫ (BimoduleCategory.middleAssocIso a x c).hom =
      (BimoduleCategory.middleAssocIso a (((D.mul (mul_one g)).obj x).obj D.one) c).hom ≫
        a ⊴ₗ (D.rUnit x).hom ⊵ᵣ c := by
    simpa using BimoduleCategory.middleAssocIso_hom_naturality (𝟙 a) (D.rUnit x).hom (𝟙 c)
  rw [actR_hom, actR_hom, rightUnitor_left]
  simp only [MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
    Category.assoc]
  rw [h₃, ← reassoc_of% h₁, reassoc_of% h₂]

theorem actR_balancing {g : G} (x : (D.component g).carrier) (b c : C.carrier) :
    (αᵣ x b c).inv ≫ (D.actR x (b ⊗ c)).inv ≫
        ((D.mul (mul_one g)).obj x).map (D.embLeft b c).hom =
      (D.actR (x ⊙ᵣ b) c).inv ≫
        ((D.product (mul_one g)).functor.balancing x b (D.emb.obj c)).hom := by
  let P := D.mul (mul_one g)
  let β := (D.product (mul_one g)).functor.balancing
  have h₁ : (β x b (D.emb.obj c)).inv ≫ (P.obj (x ⊙ᵣ b)).map (D.multL c).hom =
      (P.obj x).map (b ⊴ₗ (D.multL c).hom) ≫ (β x b (c ⊙ₗ D.one)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact D.bal_natural_right (mul_one g) x b (D.multL c).hom
  have h₂ : (P.obj x).map (αₗ b c D.one).hom ≫ (β x b (c ⊙ₗ D.one)).inv ≫ (β (x ⊙ᵣ b) c D.one).inv =
      (β x (b ⊗ c) D.one).inv ≫ (P.map (αᵣ x b c).hom).app D.one := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← Category.assoc, Iso.comp_inv_eq, Iso.comp_inv_eq,
      Category.assoc]
    exact ((D.product (mul_one g)).functor.pentagon x b c D.one).symm
  have h₃ : (P.map (αᵣ x b c).hom).app D.one ≫ (D.rUnit ((x ⊙ᵣ b) ⊙ᵣ c)).hom =
      (D.rUnit (x ⊙ᵣ (b ⊗ c))).hom ≫ (αᵣ x b c).hom := D.familyUnit.rightUnitor_naturality _
  have h₄ : (P.obj x).map (D.embLeft b c).hom ≫ (β x b (D.emb.obj c)).inv ≫
      (D.actR (x ⊙ᵣ b) c).hom = (D.actR x (b ⊗ c)).hom ≫ (αᵣ x b c).hom := by
    rw [actR_hom_eq, actR_hom_eq, reassoc_of% h₁, ← Functor.map_comp_assoc, ← multL_tensor,
      Functor.map_comp_assoc, reassoc_of% h₂, h₃, Category.assoc, Category.assoc]
  rw [Iso.inv_comp_eq, Iso.inv_comp_eq, ← reassoc_of% h₄, Iso.hom_inv_id_assoc, Iso.inv_hom_id,
    Category.comp_id]

end ExtensionCore

/-- Extension data from their core. -/
def ExtensionData.ofCore (D : ExtensionCore C G) : ExtensionData C G where
  component := D.component
  product := D.product
  assoc := D.assoc
  pentagon := D.pentagon
  unit := D.unit
  unit_isEquivalence := D.unit_isEquivalence
  leftUnit c x := (D.actL c x).symm
  isInducedIso_leftUnit g := by
    refine (isInducedIso_leftUnit_iff _).2 ⟨fun {c c'} {x x'} f u => ?_, fun c b x => ?_,
      fun a c x => ?_, fun c x b => ?_⟩
    · exact (CommSq.vert_inv (g := D.actL c x) (h := D.actL c' x')
        ⟨(Category.assoc _ _ _).trans (D.actL_natural f u)⟩).w
    · exact (CommSq.vert_inv (g := D.actL (c ⊗ b) x) (h := D.actL c (b ⊙ₗ x))
        ⟨(Category.assoc _ _ _).trans (D.actL_balancing c b x).symm⟩).w
    · exact (CommSq.vert_inv (g := D.actL (a ⊗ c) x)
        (h := (MonoidalLeftAction.actionLeft _ a).mapIso (D.actL c x))
          ⟨(Category.assoc _ _ _).trans (D.actL_tensor a c x).symm⟩).w
    · exact (CommSq.vert_inv (g := D.actL c (x ⊙ᵣ b))
        (h := (MonoidalRightAction.actionRight _ b).mapIso (D.actL c x)) ⟨D.actL_right c x b⟩).w
  rightUnit x c := (D.actR x c).symm
  isInducedIso_rightUnit g := by
    refine (isInducedIso_rightUnit_iff _).2 ⟨fun {x x'} {c c'} u f => ?_, fun x b c => ?_,
      fun a x c => ?_, fun x c b => ?_⟩
    · exact (CommSq.vert_inv (g := D.actR x c) (h := D.actR x' c')
        ⟨(Category.assoc _ _ _).trans (D.actR_natural u f)⟩).w
    · exact D.actR_balancing x b c
    · exact (CommSq.vert_inv (g := D.actR (a ⊙ₗ x) c)
        (h := (MonoidalLeftAction.actionLeft _ a).mapIso (D.actR x c)) ⟨(D.actR_left a x c).symm⟩).w
    · exact (CommSq.vert_inv (g := D.actR x (c ⊗ b))
        (h := (MonoidalRightAction.actionRight _ b).mapIso (D.actR x c))
          ⟨(Category.assoc _ _ _).trans (D.actR_tensor x c b).symm⟩).w
  triangle p x c y := (CommSq.vert_inv (g := ((D.mul p).mapIso (D.actR x c)).app y)
    (h := ((D.mul p).obj x).mapIso (D.actL c y)) ⟨D.triangle p x c y⟩).w.symm

end Published5

end
