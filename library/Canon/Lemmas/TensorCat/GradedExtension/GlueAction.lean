/-
The actions of `C` on glued bimodule categories are the products with degree one.
-/
import Canon.Lemmas.TensorCat.GradedExtension.GlueMonoidal

/-!
# The actions as products with degree one

With `e` the idempotent, the lineators and the balancing of the products give isomorphisms
`(c ⊙ e) ⊠ x ≅ c ⊙ x` and `x ⊠ (c ⊙ e) ≅ x ⊙ c`, coherent for the associativity isomorphisms,
the products and the actions.

* `TensorCat.GluingData.leftAct`, `TensorCat.GluingData.rightAct`: the isomorphisms.
* `TensorCat.GluingData.leftAct_assoc`, `TensorCat.GluingData.rightAct_assoc`,
  `TensorCat.GluingData.leftAct_rightAct`: their coherence with the actions.
* `TensorCat.GluingData.leftAct_box`, `TensorCat.GluingData.rightAct_box`,
  `TensorCat.GluingData.rightAct_leftAct_box`: their coherence with the products.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
  {M : G → FinBimodCat k C C}

namespace GluingData

variable (Γ : GluingData M)

/-- The left lineator of a product. -/
def leftLine {g h m : G} (p : g * h = m) (c : C.carrier) (x : (M g).carrier) (y : (M h).carrier) :
    Γ.box p (c ⊙ₗ x) y ≅ c ⊙ₗ Γ.box p x y where
  hom := δₗ ((Γ.prod p).functor.functor.flip.obj y) c x
  inv := μₗ ((Γ.prod p).functor.functor.flip.obj y) c x
  hom_inv_id := Functor.LeftLinear.δₗ_comp_μₗ _ _ _
  inv_hom_id := Functor.LeftLinear.μₗ_comp_δₗ _ _ _

/-- The right lineator of a product. -/
def rightLine {g h m : G} (p : g * h = m) (x : (M g).carrier) (y : (M h).carrier) (d : C.carrier) :
    Γ.box p x (y ⊙ᵣ d) ≅ Γ.box p x y ⊙ᵣ d where
  hom := δᵣ ((Γ.prod p).functor.functor.obj x) y d
  inv := μᵣ ((Γ.prod p).functor.functor.obj x) y d
  hom_inv_id := Functor.RightLinear.δᵣ_comp_μᵣ _ _ _
  inv_hom_id := Functor.RightLinear.μᵣ_comp_δᵣ _ _ _

/-- The balancing of a product. -/
def bal {g h m : G} (p : g * h = m) (x : (M g).carrier) (c : C.carrier) (y : (M h).carrier) :
    Γ.box p (x ⊙ᵣ c) y ≅ Γ.box p x (c ⊙ₗ y) :=
  (Γ.prod p).functor.balancing x c y

section Laws

variable {Γ}

instance {g h m : G} (p : g * h = m) {x x' : (M g).carrier} {y y' : (M h).carrier}
    (f : x ⟶ x') (f' : y ⟶ y') [IsIso f] [IsIso f'] : IsIso (Γ.boxMap p f f') :=
  ⟨Γ.boxMap p (inv f) (inv f'), by simp, by simp⟩

@[reassoc]
theorem leftLine_naturality {g h m : G} (p : g * h = m) {c c' : C.carrier} (f : c ⟶ c')
    (x : (M g).carrier) (y : (M h).carrier) :
    Γ.boxMap p (f ⊵ₗ x) (𝟙 y) ≫ (Γ.leftLine p c' x y).hom =
      (Γ.leftLine p c x y).hom ≫ f ⊵ₗ Γ.box p x y := by
  rw [boxMap_id_right]
  exact δₗ_naturality_left ((Γ.prod p).functor.functor.flip.obj y) f x

@[reassoc]
theorem leftLine_naturality_right {g h m : G} (p : g * h = m) (c : C.carrier)
    {x x' : (M g).carrier} (f : x ⟶ x') {y y' : (M h).carrier} (f' : y ⟶ y') :
    Γ.boxMap p (c ⊴ₗ f) f' ≫ (Γ.leftLine p c x' y').hom =
      (Γ.leftLine p c x y).hom ≫ c ⊴ₗ Γ.boxMap p f f' := by
  have h₁ : Γ.boxMap p (c ⊴ₗ f) (𝟙 y) ≫ (Γ.leftLine p c x' y).hom =
      (Γ.leftLine p c x y).hom ≫ c ⊴ₗ Γ.boxMap p f (𝟙 y) := by
    rw [boxMap_id_right, boxMap_id_right]
    exact δₗ_naturality_right ((Γ.prod p).functor.functor.flip.obj y) c f
  have h₂ : Γ.boxMap p (𝟙 (c ⊙ₗ x')) f' ≫ (Γ.leftLine p c x' y').hom =
      (Γ.leftLine p c x' y).hom ≫ c ⊴ₗ Γ.boxMap p (𝟙 x') f' := by
    rw [boxMap_id_left, boxMap_id_left]
    exact (Γ.prod p).isBimoduleBalanced.1 c x' f'
  calc _ = Γ.boxMap p (c ⊴ₗ f) (𝟙 y) ≫ Γ.boxMap p (𝟙 (c ⊙ₗ x')) f' ≫
        (Γ.leftLine p c x' y').hom := by simp
    _ = _ := by rw [h₂, reassoc_of% h₁, ← MonoidalLeftAction.actionHomRight_comp]; simp

@[reassoc]
theorem bal_naturality {g h m : G} (p : g * h = m) {x x' : (M g).carrier} (f : x ⟶ x')
    {c c' : C.carrier} (f' : c ⟶ c') {y y' : (M h).carrier} (f'' : y ⟶ y') :
    Γ.boxMap p (f ⊙ᵣₘ f') f'' ≫ (Γ.bal p x' c' y').hom =
      (Γ.bal p x c y).hom ≫ Γ.boxMap p f (f' ⊙ₗₘ f'') :=
  (Category.assoc _ _ _).trans ((Γ.prod p).functor.balancing_naturality f f' f'')

theorem assoc_leftLine {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
    (q' : g * hl = m) (c : C.carrier) (u : (M g).carrier) (v : (M h).carrier)
    (x : (M l).carrier) :
    Γ.boxMap p' (Γ.leftLine p c u v).hom (𝟙 x) ≫ (Γ.leftLine p' c (Γ.box p u v) x).hom ≫
        c ⊴ₗ ((Γ.assoc p q p' q').iso u v x).hom =
      ((Γ.assoc p q p' q').iso (c ⊙ₗ u) v x).hom ≫ (Γ.leftLine q' c u (Γ.box q v x)).hom := by
  rw [boxMap_id_right]
  exact (Γ.assoc p q p' q').iso_left c u v x

theorem assoc_bal_left {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
    (q' : g * hl = m) (u : (M g).carrier) (c : C.carrier) (v : (M h).carrier)
    (x : (M l).carrier) :
    Γ.boxMap p' (Γ.bal p u c v).hom (𝟙 x) ≫ ((Γ.assoc p q p' q').iso u (c ⊙ₗ v) x).hom ≫
        Γ.boxMap q' (𝟙 u) (Γ.leftLine q c v x).hom =
      ((Γ.assoc p q p' q').iso (u ⊙ᵣ c) v x).hom ≫ (Γ.bal q' u c (Γ.box q v x)).hom := by
  rw [boxMap_id_right, boxMap_id_left]
  exact (Γ.assoc p q p' q').iso_balancing_left u c v x

theorem assoc_bal_right {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
    (q' : g * hl = m) (u : (M g).carrier) (v : (M h).carrier) (c : C.carrier)
    (x : (M l).carrier) :
    Γ.boxMap p' (Γ.rightLine p u v c).hom (𝟙 x) ≫ (Γ.bal p' (Γ.box p u v) c x).hom ≫
        ((Γ.assoc p q p' q').iso u v (c ⊙ₗ x)).hom =
      ((Γ.assoc p q p' q').iso u (v ⊙ᵣ c) x).hom ≫ Γ.boxMap q' (𝟙 u) (Γ.bal q v c x).hom := by
  rw [boxMap_id_right, boxMap_id_left]
  exact (Γ.assoc p q p' q').iso_balancing_right u v c x

theorem bal_leftLine {g h m : G} (p : g * h = m) (c : C.carrier) (x : (M g).carrier)
    (d : C.carrier) (y : (M h).carrier) :
    (Γ.bal p (c ⊙ₗ x) d y).hom ≫ (Γ.leftLine p c x (d ⊙ₗ y)).hom =
      Γ.boxMap p (BimoduleCategory.middleAssocIso c x d).hom (𝟙 y) ≫
        (Γ.leftLine p c (x ⊙ᵣ d) y).hom ≫ c ⊴ₗ (Γ.bal p x d y).hom := by
  rw [boxMap_id_right]
  exact (Γ.prod p).isBimoduleBalanced.2.2.2.1 c x d y

theorem bal_assoc {g h m : G} (p : g * h = m) (x : (M g).carrier) (c d : C.carrier)
    (y : (M h).carrier) :
    Γ.boxMap p (αᵣ x c d).hom (𝟙 y) ≫ (Γ.bal p (x ⊙ᵣ c) d y).hom ≫
        (Γ.bal p x c (d ⊙ₗ y)).hom =
      (Γ.bal p x (c ⊗ d) y).hom ≫ Γ.boxMap p (𝟙 x) (αₗ c d y).hom := by
  rw [boxMap_id_right, boxMap_id_left]
  exact (Γ.prod p).functor.pentagon x c d y

theorem bal_unit {g h m : G} (p : g * h = m) (x : (M g).carrier) (y : (M h).carrier) :
    (Γ.bal p x (𝟙_ C.carrier) y).hom ≫ Γ.boxMap p (𝟙 x) (λₗ y).hom =
      Γ.boxMap p (ρᵣ x).hom (𝟙 y) := by
  rw [boxMap_id_right, boxMap_id_left]
  exact (Γ.prod p).functor.triangle x y

end Laws

theorem boxMap_idem_left_injective {g : G} {x y : (M g).carrier} {f f' : x ⟶ y}
    (h : Γ.boxMap (one_mul g) (𝟙 Γ.idem) f = Γ.boxMap (one_mul g) (𝟙 Γ.idem) f') : f = f' := by
  rw [boxMap_id_left, boxMap_id_left] at h
  exact (Γ.mulLeftOne Γ.idem g).map_injective h

theorem boxMap_idem_right_injective {g : G} {x y : (M g).carrier} {f f' : x ⟶ y}
    (h : Γ.boxMap (mul_one g) f (𝟙 Γ.idem) = Γ.boxMap (mul_one g) f' (𝟙 Γ.idem)) : f = f' := by
  rw [boxMap_id_right, boxMap_id_right] at h
  exact (Γ.mulRightOne Γ.idem g).map_injective h

variable [Finite G]

theorem leftUnitApp_idem : Γ.leftUnitApp 1 Γ.idem = Γ.rightUnitApp 1 Γ.idem := by
  have h : Γ.leftUnitorFamily Γ.unitFamily = Γ.rightUnitorFamily Γ.unitFamily :=
    Iso.ext MonoidalCategory.unitors_equal
  exact congrArg (fun i => Γ.singleTensorApp (one_mul 1) Γ.idem Γ.idem ≪≫ appIso i 1 ≪≫
    Γ.singleSelfIso 1 Γ.idem) h

/-- The left unitor on a product. -/
theorem leftUnitApp_box {g h m : G} (p : g * h = m) (x : (M g).carrier) (y : (M h).carrier) :
    ((Γ.assoc (one_mul g) p p (one_mul m)).iso Γ.idem x y).hom ≫
        (Γ.leftUnitApp m (Γ.box p x y)).hom =
      Γ.boxMap p (Γ.leftUnitApp g x).hom (𝟙 y) := by
  apply Γ.boxMap_idem_left_injective
  have hp := Γ.pentagon (one_mul 1) (one_mul g) p (one_mul g) (one_mul g) p (one_mul m) p
    (one_mul m) (one_mul m) Γ.idem Γ.idem x y
  rw [← boxMap_id_right, ← boxMap_id_left] at hp
  rw [← cancel_epi ((Γ.assoc (one_mul g) p p (one_mul m)).iso Γ.idem
      (Γ.box (one_mul g) Γ.idem x) y).hom,
    ← cancel_epi (Γ.boxMap p ((Γ.assoc (one_mul 1) (one_mul g) (one_mul g) (one_mul g)).iso
      Γ.idem Γ.idem x).hom (𝟙 y))]
  calc _ = (Γ.boxMap p ((Γ.assoc (one_mul 1) (one_mul g) (one_mul g) (one_mul g)).iso
          Γ.idem Γ.idem x).hom (𝟙 y) ≫
        ((Γ.assoc (one_mul g) p p (one_mul m)).iso Γ.idem (Γ.box (one_mul g) Γ.idem x) y).hom ≫
          Γ.boxMap (one_mul m) (𝟙 Γ.idem)
            ((Γ.assoc (one_mul g) p p (one_mul m)).iso Γ.idem x y).hom) ≫
        Γ.boxMap (one_mul m) (𝟙 Γ.idem) (Γ.leftUnitApp m (Γ.box p x y)).hom := by simp
    _ = ((Γ.assoc (one_mul g) p p (one_mul m)).iso (Γ.box (one_mul 1) Γ.idem Γ.idem) x y).hom ≫
        Γ.boxMap (one_mul m) (Γ.rightUnitApp 1 Γ.idem).hom (𝟙 _) := by
      rw [← hp, Category.assoc, triangle_app]
    _ = Γ.boxMap p (Γ.boxMap (one_mul g) (Γ.rightUnitApp 1 Γ.idem).hom (𝟙 x)) (𝟙 y) ≫
        ((Γ.assoc (one_mul g) p p (one_mul m)).iso Γ.idem x y).hom := by
      rw [boxMap_assoc (one_mul g) p p (one_mul m), boxMap_id]
    _ = _ := by
      rw [← boxMap_assoc (one_mul g) p p (one_mul m), ← triangle_app, boxMap_comp_assoc,
        Category.comp_id]

/-- The right unitor on a product. -/
theorem rightUnitApp_box {g h m : G} (p : g * h = m) (x : (M g).carrier) (y : (M h).carrier) :
    ((Γ.assoc p (mul_one h) (mul_one m) p).iso x y Γ.idem).hom ≫
        Γ.boxMap p (𝟙 x) (Γ.rightUnitApp h y).hom =
      (Γ.rightUnitApp m (Γ.box p x y)).hom := by
  apply Γ.boxMap_idem_right_injective
  have hp := Γ.pentagon p (mul_one h) (one_mul 1) (mul_one m) p (mul_one h) (mul_one h)
    (mul_one m) (mul_one m) p x y Γ.idem Γ.idem
  rw [← boxMap_id_right, ← boxMap_id_left] at hp
  rw [← cancel_mono ((Γ.assoc p (mul_one h) (mul_one m) p).iso x y Γ.idem).hom]
  calc _ = Γ.boxMap (mul_one m) ((Γ.assoc p (mul_one h) (mul_one m) p).iso x y Γ.idem).hom
          (𝟙 Γ.idem) ≫
        Γ.boxMap (mul_one m) (Γ.boxMap p (𝟙 x) (Γ.rightUnitApp h y).hom) (𝟙 Γ.idem) ≫
          ((Γ.assoc p (mul_one h) (mul_one m) p).iso x y Γ.idem).hom := by simp
    _ = (Γ.boxMap (mul_one m) ((Γ.assoc p (mul_one h) (mul_one m) p).iso x y Γ.idem).hom
          (𝟙 Γ.idem) ≫
        ((Γ.assoc p (mul_one h) (mul_one m) p).iso x (Γ.box (mul_one h) y Γ.idem) Γ.idem).hom ≫
          Γ.boxMap p (𝟙 x)
            ((Γ.assoc (mul_one h) (one_mul 1) (mul_one h) (mul_one h)).iso y Γ.idem Γ.idem).hom) ≫
        Γ.boxMap p (𝟙 x) (Γ.boxMap (mul_one h) (𝟙 y) (Γ.leftUnitApp 1 Γ.idem).hom) := by
      rw [boxMap_assoc (mul_one h |> fun _ => p) (mul_one h) (mul_one m) p]
      simp [triangle_app]
    _ = _ := by
      rw [← hp, Category.assoc, ← boxMap_assoc p (mul_one h) (mul_one m) p, boxMap_id,
        ← triangle_app, Category.assoc]

/-- The right unitor commutes with the left action. -/
theorem rightUnitApp_leftLine (g : G) (c : C.carrier) (x : (M g).carrier) :
    (Γ.leftLine (mul_one g) c x Γ.idem).hom ≫ c ⊴ₗ (Γ.rightUnitApp g x).hom =
      (Γ.rightUnitApp g (c ⊙ₗ x)).hom := by
  apply Γ.boxMap_idem_right_injective
  have h₁ : Γ.boxMap (mul_one g) (𝟙 (c ⊙ₗ x)) (Γ.leftUnitApp 1 Γ.idem).hom ≫
      (Γ.leftLine (mul_one g) c x Γ.idem).hom =
      (Γ.leftLine (mul_one g) c x (Γ.box (one_mul 1) Γ.idem Γ.idem)).hom ≫
        c ⊴ₗ Γ.boxMap (mul_one g) (𝟙 x) (Γ.leftUnitApp 1 Γ.idem).hom := by
    simpa using leftLine_naturality_right (mul_one g) c (𝟙 x) (Γ.leftUnitApp 1 Γ.idem).hom
  rw [← triangle_app, ← cancel_mono (Γ.leftLine (mul_one g) c x Γ.idem).hom, Category.assoc, h₁,
    ← reassoc_of% assoc_leftLine, ← MonoidalLeftAction.actionHomRight_comp, triangle_app,
    ← leftLine_naturality_right, boxMap_comp_assoc, Category.comp_id]

/-- The product of `c ⊙ e` with `x` is `c ⊙ x`. -/
def leftAct (g : G) (c : C.carrier) (x : (M g).carrier) :
    Γ.box (one_mul g) (c ⊙ₗ Γ.idem) x ≅ c ⊙ₗ x :=
  Γ.leftLine (one_mul g) c Γ.idem x ≪≫
    ((MonoidalLeftAction.curriedAction C.carrier (M g).carrier).obj c).mapIso (Γ.leftUnitApp g x)

/-- The product of `x` with `c ⊙ e` is `x ⊙ c`. -/
def rightAct (g : G) (x : (M g).carrier) (c : C.carrier) :
    Γ.box (mul_one g) x (c ⊙ₗ Γ.idem) ≅ x ⊙ᵣ c :=
  (Γ.bal (mul_one g) x c Γ.idem).symm ≪≫ Γ.rightUnitApp g (x ⊙ᵣ c)

theorem leftAct_hom (g : G) (c : C.carrier) (x : (M g).carrier) :
    (Γ.leftAct g c x).hom =
      (Γ.leftLine (one_mul g) c Γ.idem x).hom ≫ c ⊴ₗ (Γ.leftUnitApp g x).hom :=
  rfl

theorem rightAct_hom (g : G) (x : (M g).carrier) (c : C.carrier) :
    (Γ.rightAct g x c).hom =
      (Γ.bal (mul_one g) x c Γ.idem).inv ≫ (Γ.rightUnitApp g (x ⊙ᵣ c)).hom :=
  rfl

@[reassoc]
theorem leftAct_naturality (g : G) {c c' : C.carrier} (f : c ⟶ c') {x x' : (M g).carrier}
    (f' : x ⟶ x') :
    Γ.boxMap (one_mul g) (f ⊵ₗ Γ.idem) f' ≫ (Γ.leftAct g c' x').hom =
      (Γ.leftAct g c x).hom ≫ (f ⊙ₗₘ f') := by
  have h : Γ.boxMap (one_mul g) (f ⊵ₗ Γ.idem) f' =
      Γ.boxMap (one_mul g) (f ⊵ₗ Γ.idem) (𝟙 x) ≫
        Γ.boxMap (one_mul g) (c' ⊴ₗ 𝟙 Γ.idem) f' := by simp
  simp only [leftAct_hom]
  rw [h, Category.assoc, leftLine_naturality_right_assoc, leftLine_naturality_assoc,
    ← MonoidalLeftAction.actionHomRight_comp, leftUnitApp_naturality,
    MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.action_exchange_assoc,
    MonoidalLeftAction.actionHom_def, Category.assoc]

@[reassoc]
theorem rightAct_naturality (g : G) {x x' : (M g).carrier} (f : x ⟶ x') {c c' : C.carrier}
    (f' : c ⟶ c') :
    Γ.boxMap (mul_one g) f (f' ⊵ₗ Γ.idem) ≫ (Γ.rightAct g x' c').hom =
      (Γ.rightAct g x c).hom ≫ (f ⊙ᵣₘ f') := by
  simp only [rightAct_hom, Category.assoc]
  rw [← cancel_epi (Γ.bal (mul_one g) x c Γ.idem).hom, Iso.hom_inv_id_assoc,
    ← rightUnitApp_naturality]
  rw [← MonoidalLeftAction.actionHom_id, ← bal_naturality_assoc, Iso.hom_inv_id_assoc]

/-- The left action on the idempotent, from the left and from the right. -/
theorem leftAct_idem (c : C.carrier) :
    (Γ.leftAct 1 c Γ.idem).hom = (Γ.rightUnitApp 1 (c ⊙ₗ Γ.idem)).hom := by
  simp only [leftAct_hom, leftUnitApp_idem]
  exact Γ.rightUnitApp_leftLine 1 c Γ.idem

/-- The left action on a product. -/
theorem leftAct_box {g h m : G} (p : g * h = m) (c : C.carrier) (x : (M g).carrier)
    (y : (M h).carrier) :
    ((Γ.assoc (one_mul g) p p (one_mul m)).iso (c ⊙ₗ Γ.idem) x y).hom ≫
        (Γ.leftAct m c (Γ.box p x y)).hom =
      Γ.boxMap p (Γ.leftAct g c x).hom (𝟙 y) ≫ (Γ.leftLine p c x y).hom := by
  simp only [leftAct_hom]
  rw [← reassoc_of% assoc_leftLine, ← MonoidalLeftAction.actionHomRight_comp, leftUnitApp_box,
    ← leftLine_naturality_right, boxMap_comp_assoc, Category.comp_id]

/-- The right action on a product. -/
theorem rightAct_box {g h m : G} (p : g * h = m) (x : (M g).carrier) (y : (M h).carrier)
    (d : C.carrier) :
    ((Γ.assoc p (mul_one h) (mul_one m) p).iso x y (d ⊙ₗ Γ.idem)).hom ≫
        Γ.boxMap p (𝟙 x) (Γ.rightAct h y d).hom ≫ (Γ.rightLine p x y d).hom =
      (Γ.rightAct m (Γ.box p x y) d).hom := by
  rw [← cancel_epi (Γ.bal (mul_one m) (Γ.box p x y) d Γ.idem).hom,
    ← cancel_epi (Γ.boxMap (mul_one m) (Γ.rightLine p x y d).hom (𝟙 Γ.idem)),
    reassoc_of% assoc_bal_right]
  simp only [rightAct_hom, Iso.hom_inv_id_assoc]
  rw [boxMap_comp_assoc, Category.comp_id, Iso.hom_inv_id_assoc, reassoc_of% rightUnitApp_box,
    rightUnitApp_naturality]

/-- The balancing of a product through the two actions. -/
theorem rightAct_leftAct_box {g h m : G} (p : g * h = m) (x : (M g).carrier) (c : C.carrier)
    (y : (M h).carrier) :
    Γ.boxMap p (Γ.rightAct g x c).hom (𝟙 y) ≫ (Γ.bal p x c y).hom =
      ((Γ.assoc (mul_one g) (one_mul h) p p).iso x (c ⊙ₗ Γ.idem) y).hom ≫
        Γ.boxMap p (𝟙 x) (Γ.leftAct h c y).hom := by
  rw [← cancel_epi (Γ.boxMap p (Γ.bal (mul_one g) x c Γ.idem).hom (𝟙 y))]
  simp only [rightAct_hom, leftAct_hom, boxMap_comp_assoc, Iso.hom_inv_id_assoc,
    Category.comp_id]
  have h1 := assoc_bal_left (Γ := Γ) (mul_one g) (one_mul h) p p x c Γ.idem y
  have h2 : (Γ.bal p x c (Γ.box (one_mul h) Γ.idem y)).hom ≫
      Γ.boxMap p (𝟙 x) (c ⊴ₗ (Γ.leftUnitApp h y).hom) =
      Γ.boxMap p (𝟙 (x ⊙ᵣ c)) (Γ.leftUnitApp h y).hom ≫ (Γ.bal p x c y).hom := by
    simpa using (bal_naturality p (𝟙 x) (𝟙 c) (Γ.leftUnitApp h y).hom).symm
  have h3 : Γ.boxMap p (𝟙 x)
      ((Γ.leftLine (one_mul h) c Γ.idem y).hom ≫ c ⊴ₗ (Γ.leftUnitApp h y).hom) =
      Γ.boxMap p (𝟙 x) (Γ.leftLine (one_mul h) c Γ.idem y).hom ≫
        Γ.boxMap p (𝟙 x) (c ⊴ₗ (Γ.leftUnitApp h y).hom) := by simp
  rw [h3, reassoc_of% h1, h2, reassoc_of% triangle_app]

/-- The two actions commute. -/
theorem leftAct_rightAct (g : G) (c : C.carrier) (x : (M g).carrier) (d : C.carrier) :
    ((Γ.assoc (one_mul g) (mul_one g) (mul_one g) (one_mul g)).iso
        (c ⊙ₗ Γ.idem) x (d ⊙ₗ Γ.idem)).hom ≫
      Γ.boxMap (one_mul g) (𝟙 _) (Γ.rightAct g x d).hom ≫ (Γ.leftAct g c (x ⊙ᵣ d)).hom =
    Γ.boxMap (mul_one g) (Γ.leftAct g c x).hom (𝟙 _) ≫ (Γ.rightAct g (c ⊙ₗ x) d).hom ≫
      (BimoduleCategory.middleAssocIso c x d).hom := by
  rw [← MonoidalLeftAction.id_actionHomLeft, leftAct_naturality, ← Category.assoc, leftAct_box,
    Category.assoc]
  congr 1
  simp only [rightAct_hom, MonoidalLeftAction.id_actionHom, Category.assoc]
  rw [← cancel_epi (Γ.bal (mul_one g) (c ⊙ₗ x) d Γ.idem).hom, Iso.hom_inv_id_assoc,
    reassoc_of% bal_leftLine, ← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id_assoc,
    rightUnitApp_leftLine, rightUnitApp_naturality]

/-- The left action is associative. -/
theorem leftAct_assoc (g : G) (c d : C.carrier) (x : (M g).carrier) :
    ((Γ.assoc (one_mul 1) (one_mul g) (one_mul g) (one_mul g)).iso
        (c ⊙ₗ Γ.idem) (d ⊙ₗ Γ.idem) x).hom ≫
      Γ.boxMap (one_mul g) (𝟙 _) (Γ.leftAct g d x).hom ≫ (Γ.leftAct g c (d ⊙ₗ x)).hom =
    Γ.boxMap (one_mul g) ((Γ.leftAct 1 c (d ⊙ₗ Γ.idem)).hom ≫ (αₗ c d Γ.idem).inv) (𝟙 x) ≫
      (Γ.leftAct g (c ⊗ d) x).hom ≫ (αₗ c d x).hom := by
  rw [← MonoidalLeftAction.id_actionHomLeft, leftAct_naturality, ← Category.assoc, leftAct_box,
    Category.assoc, ← Category.id_comp (𝟙 x), ← boxMap_comp, Category.assoc]
  simp only [Category.id_comp]
  congr 1
  have h : (Γ.leftLine (one_mul g) (c ⊗ d) Γ.idem x).hom ≫ (αₗ c d _).hom =
      Γ.boxMap (one_mul g) (αₗ c d Γ.idem).hom (𝟙 x) ≫
        (Γ.leftLine (one_mul g) c (d ⊙ₗ Γ.idem) x).hom ≫
          c ⊴ₗ (Γ.leftLine (one_mul g) d Γ.idem x).hom := by
    rw [boxMap_id_right]
    exact δₗ_associativity ((Γ.prod (one_mul g)).functor.functor.flip.obj x) c d Γ.idem
  simp only [leftAct_hom,
    MonoidalLeftAction.id_actionHom, MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  simp only [MonoidalLeftAction.tensor_actionHomRight, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rw [reassoc_of% h]
  simp

/-- The left action of the unit. -/
theorem leftAct_unit (g : G) (x : (M g).carrier) :
    Γ.boxMap (one_mul g) (λₗ Γ.idem).inv (𝟙 x) ≫ (Γ.leftAct g (𝟙_ C.carrier) x).hom ≫
        (λₗ x).hom = (Γ.leftUnitApp g x).hom := by
  have h : (Γ.leftLine (one_mul g) (𝟙_ C.carrier) Γ.idem x).hom ≫ (λₗ _).hom =
      Γ.boxMap (one_mul g) (λₗ Γ.idem).hom (𝟙 x) := by
    rw [boxMap_id_right]
    exact δₗ_unitality_hom ((Γ.prod (one_mul g)).functor.functor.flip.obj x) Γ.idem
  simp only [leftAct_hom, Category.assoc]
  simp only [MonoidalLeftAction.unit_actionHomRight, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rw [reassoc_of% h]
  simp

/-- The right action is associative. -/
theorem rightAct_assoc (g : G) (x : (M g).carrier) (c d : C.carrier) :
    ((Γ.assoc (mul_one g) (one_mul 1) (mul_one g) (mul_one g)).iso
        x (c ⊙ₗ Γ.idem) (d ⊙ₗ Γ.idem)).hom ≫
      Γ.boxMap (mul_one g) (𝟙 x) ((Γ.leftAct 1 c (d ⊙ₗ Γ.idem)).hom ≫ (αₗ c d Γ.idem).inv) ≫
        (Γ.rightAct g x (c ⊗ d)).hom ≫ (αᵣ x c d).hom =
    Γ.boxMap (mul_one g) (Γ.rightAct g x c).hom (𝟙 _) ≫ (Γ.rightAct g (x ⊙ᵣ c) d).hom := by
  rw [← Category.id_comp (𝟙 x), ← boxMap_comp, Category.assoc]
  rw [← reassoc_of% rightAct_leftAct_box]
  congr 1
  simp only [rightAct_hom, Category.assoc]
  have h : (Γ.bal (mul_one g) x c (d ⊙ₗ Γ.idem)).hom ≫
        Γ.boxMap (mul_one g) (𝟙 x) (αₗ c d Γ.idem).inv ≫
          (Γ.bal (mul_one g) x (c ⊗ d) Γ.idem).inv =
      (Γ.bal (mul_one g) (x ⊙ᵣ c) d Γ.idem).inv ≫
        Γ.boxMap (mul_one g) (αᵣ x c d).inv (𝟙 _) := by
    rw [← cancel_epi (Γ.bal (mul_one g) (x ⊙ᵣ c) d Γ.idem).hom,
      ← cancel_epi (Γ.boxMap (mul_one g) (αᵣ x c d).hom (𝟙 Γ.idem)), reassoc_of% bal_assoc]
    simp
  rw [reassoc_of% h, rightUnitApp_naturality_assoc]
  simp

/-- The right action of the unit. -/
theorem rightAct_unit (g : G) (x : (M g).carrier) :
    Γ.boxMap (mul_one g) (𝟙 x) (λₗ Γ.idem).inv ≫ (Γ.rightAct g x (𝟙_ C.carrier)).hom ≫
        (ρᵣ x).hom = (Γ.rightUnitApp g x).hom := by
  simp only [rightAct_hom, Category.assoc]
  rw [← rightUnitApp_naturality, ← bal_unit, Category.assoc, Iso.inv_hom_id_assoc,
    boxMap_comp_assoc]
  simp

end GluingData

end TensorCat

end
