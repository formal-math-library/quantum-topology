import Canon.RepresentationTheory.QuantumGroup.LusztigForm.FrobeniusBialgebra
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric


noncomputable section

universe w u v u₁ v₁

namespace RelativeDeligneRatModel

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.MonoidalCategory.MonoidalLeftAction
  CategoryTheory.MonoidalCategory.MonoidalRightAction
  CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal CategoryTheory.Pr

attribute [local instance] BialgebraRep.moduleCat_isLocallyPresentable in
abbrev vectQ : Pr.{0, 0, 1} ℚ := ⟨ModuleCat.{0} ℚ⟩

instance vectQ_isTensorCategory : IsTensorCategory ℚ vectQ where
  isBilinearCocontinuous_tensor :=
    ⟨fun _ => ⟨inferInstance, inferInstance, inferInstance⟩,
      fun Y => ⟨inferInstance, inferInstance,
        preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Y)⟩⟩

abbrev plane : vectQ := ModuleCat.of ℚ (Fin 2 → ℚ)

theorem unit_not_isZero : ¬ IsZero (𝟙_ (ModuleCat.{0} ℚ)) := fun h => by
  have h1 := congrArg (fun f : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ (ModuleCat.{0} ℚ) => f.hom (1 : ℚ))
    (h.eq_of_src (𝟙 _) 0)
  exact (one_ne_zero : (1 : ℚ) ≠ 0) h1

section Symmetric

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]

theorem tensorμ_balancing_left (c₁ a d₁ c₂ d₂ : C) :
    (α_ c₁ a d₁).hom ▷ (c₂ ⊗ d₂) ≫ tensorμ c₁ (a ⊗ d₁) c₂ d₂ =
      tensorμ (c₁ ⊗ a) d₁ c₂ d₂ ≫
        ((α_ c₁ a c₂).hom ≫ c₁ ◁ (β_ a c₂).hom ≫ (α_ c₁ c₂ a).inv) ▷ (d₁ ⊗ d₂) ≫
        (α_ (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).hom ≫ (c₁ ⊗ c₂) ◁ (α_ a d₁ d₂).inv := by
  simp only [tensorμ, BraidedCategory.braiding_tensor_left_hom]
  monoidal

theorem tensorμ_balancing_right (c₁ d₁ c₂ a d₂ : C) :
    (c₁ ⊗ d₁) ◁ (α_ c₂ a d₂).hom ≫ tensorμ c₁ d₁ c₂ (a ⊗ d₂) =
      tensorμ c₁ d₁ (c₂ ⊗ a) d₂ ≫ (α_ c₁ c₂ a).inv ▷ (d₁ ⊗ d₂) ≫
        (α_ (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).hom ≫
        (c₁ ⊗ c₂) ◁ ((α_ a d₁ d₂).inv ≫ (β_ a d₁).hom ▷ d₂ ≫ (α_ d₁ a d₂).hom) := by
  simp only [tensorμ, BraidedCategory.braiding_tensor_right_hom]
  calc _ = 𝟙 _ ⊗≫ c₁ ◁ (β_ d₁ c₂).hom ▷ a ▷ d₂ ⊗≫
        c₁ ◁ c₂ ◁ ((β_ d₁ a).hom ≫ (β_ a d₁).hom) ▷ d₂ ⊗≫ 𝟙 _ := by
          simp only [SymmetricCategory.symmetry, MonoidalCategory.whiskerLeft_id,
            MonoidalCategory.id_whiskerRight]
          monoidal
    _ = _ := by monoidal

end Symmetric

section Ladders

variable {E : Type u₁} [Category.{v₁} E]

theorem ladder3 {A₀ A₁ A₂ A₃ B₀ B₁ B₂ B₃ : E} {x : A₀ ⟶ B₀} {y₁ : B₀ ⟶ B₁} {y₂ : B₁ ⟶ B₂}
    {y₃ : B₂ ⟶ B₃} {z₁ : A₀ ⟶ A₁} {z₂ : A₁ ⟶ A₂} {z₃ : A₂ ⟶ A₃} {w : A₃ ⟶ B₃} {u : A₁ ⟶ B₁}
    {v : A₂ ⟶ B₂} (h₁ : x ≫ y₁ = z₁ ≫ u) (h₂ : u ≫ y₂ = z₂ ≫ v) (h₃ : v ≫ y₃ = z₃ ≫ w) :
    x ≫ y₁ ≫ y₂ ≫ y₃ = (z₁ ≫ z₂ ≫ z₃) ≫ w := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃, Category.assoc, Category.assoc]

theorem descent_fac {P Q R S T U : E} {p : P ⟶ Q} {q : Q ⟶ R} {r : R ⟶ S} {t : P ⟶ S}
    {a : R ⟶ T} {b : T ⟶ S} {c : Q ⟶ U} {d : U ⟶ T} {e : U ⟶ P}
    (hr : r = a ≫ b) (hq : q ≫ a = c ≫ d) (ht : e ≫ t = d ≫ b) (hp : p ≫ c ≫ e = 𝟙 P) :
    p ≫ q ≫ r = t := by
  rw [hr, reassoc_of% hq, ← ht, reassoc_of% hp]

theorem descent_unique {P Q R S : E} {t : P ⟶ S} {p : P ⟶ Q} {q : Q ⟶ R} {r : R ⟶ S}
    {a : Q ⟶ P} (h : a ≫ t = q ≫ r) (hp : p ≫ a = 𝟙 P) : t = p ≫ q ≫ r := by
  rw [← h, reassoc_of% hp]

theorem map_square {D : Type u} [Category.{v} D] (G : D ⥤ E) {W X Y Z : D} {f : W ⟶ X}
    {g : X ⟶ Z} {h : W ⟶ Y} {k : Y ⟶ Z} (w : f ≫ g = h ≫ k) :
    G.map f ≫ G.map g = G.map h ≫ G.map k := by
  rw [← G.map_comp, w, G.map_comp]

theorem map_factor {D : Type u} [Category.{v} D] (G : D ⥤ E) {X Y Z : D} {f : X ⟶ Z}
    {g : X ⟶ Y} {h : Y ⟶ Z} (w : f = g ≫ h) : G.map f = G.map g ≫ G.map h := by
  rw [w, G.map_comp]

theorem map_comp₃_eq_id {D : Type u} [Category.{v} D] (G : D ⥤ E) {W X Y : D} {f : W ⟶ X}
    {g : X ⟶ Y} {h : Y ⟶ W} (w : f ≫ g ≫ h = 𝟙 W) :
    G.map f ≫ G.map g ≫ G.map h = 𝟙 (G.obj W) := by
  rw [← G.map_comp, ← G.map_comp, w, G.map_id]

theorem map_comp₂_eq_id {D : Type u} [Category.{v} D] (G : D ⥤ E) {W X : D} {f : W ⟶ X}
    {g : X ⟶ W} (w : f ≫ g = 𝟙 W) : G.map f ≫ G.map g = 𝟙 (G.obj W) := by
  rw [← G.map_comp, w, G.map_id]

theorem balancing_ladder {X₀ X₁ Y Y' Z W V : E} {A₁ : X₀ ⟶ X₁} {A₁' : X₁ ⟶ X₀} {B : X₁ ⟶ Y}
    {L : Y ⟶ Y'} {R : Y' ⟶ Z} {M : Y ⟶ Z} {C₁ : X₀ ⟶ W} {D : W ⟶ Y'} {K : W ⟶ V} {Bm : V ⟶ Z}
    (hM : M = L ≫ R) (hA : A₁ ≫ A₁' = 𝟙 X₀) (hassoc : B ≫ L = A₁' ≫ C₁ ≫ D)
    (hright : K ≫ Bm = D ≫ R) : A₁ ≫ B ≫ M = (C₁ ≫ K) ≫ Bm := by
  rw [hM, reassoc_of% hassoc, reassoc_of% hA, Category.assoc, hright]

theorem ladder2 {A₀ A₁ A₂ B₀ B₁ B₂ : E} {x : A₀ ⟶ B₀} {y₁ : B₀ ⟶ B₁} {y₂ : B₁ ⟶ B₂}
    {z₁ : A₀ ⟶ A₁} {z₂ : A₁ ⟶ A₂} {w : A₂ ⟶ B₂} {u : A₁ ⟶ B₁}
    (h₁ : x ≫ y₁ = z₁ ≫ u) (h₂ : u ≫ y₂ = z₂ ≫ w) : x ≫ y₁ ≫ y₂ = (z₁ ≫ z₂) ≫ w := by
  rw [reassoc_of% h₁, h₂, Category.assoc]

theorem app_map_inv_cancel {D D' : Type u} [Category.{v} D] [Category.{v} D'] (G : D ⥤ D' ⥤ E)
    {X Y : D} (i : X ≅ Y) (g : Y ⟶ X) (hg : g = i.inv) (u : D') :
    (G.map i.hom).app u ≫ (G.map g).app u = 𝟙 _ := by
  rw [hg, ← NatTrans.comp_app, ← G.map_comp, Iso.hom_inv_id, G.map_id, NatTrans.id_app]

end Ladders

theorem ratBalancing_assoc (m a a' n : ModuleCat.{0} ℚ) (x : m ⊗ (a ⊗ a') ⟶ (m ⊗ a) ⊗ a')
    (y : (a ⊗ a') ⊗ n ⟶ a ⊗ (a' ⊗ n)) (hx : x = (α_ m a a').inv) (hy : y = (α_ a a' n).hom) :
    (α_ m (a ⊗ a') n).hom ≫ m ◁ y = x ▷ n ≫ (α_ (m ⊗ a) a' n).hom ≫ (α_ m a (a' ⊗ n)).hom := by
  subst hx hy
  monoidal

theorem ratBalancing_unit (m n : ModuleCat.{0} ℚ) (x : m ⊗ 𝟙_ (ModuleCat.{0} ℚ) ⟶ m)
    (y : 𝟙_ (ModuleCat.{0} ℚ) ⊗ n ⟶ n) (hx : x = (ρ_ m).hom) (hy : y = (λ_ n).hom) :
    (α_ m (𝟙_ _) n).hom ≫ m ◁ y = x ▷ n := by
  subst hx hy
  monoidal

section CentralModuleActions

variable {k : Type w} [CommRing k] {A C : Pr.{w, v, u} k} [MonoidalCategory A]
  [IsTensorCategory k A] [MonoidalCategory C] [IsTensorCategory k C]

abbrev rightActionOfCentral (F : A ⥤ Center C) [F.Monoidal] :
    MonoidalRightAction A (centralModule C F) :=
  inferInstance

abbrev leftActionOfCentral (F : A ⥤ Center C) [F.Monoidal] :
    MonoidalLeftAction A (centralModule C F) :=
  inferInstance

end CentralModuleActions

section RatModel

attribute [local instance] endofunctorMonoidalCategory

abbrev ratId : vectQ ⥤ vectQ := 𝟭 (ModuleCat.{0} ℚ)

abbrev ratCentral : CentralAlgebraStructure vectQ vectQ :=
  CentralAlgebraStructure.ofBraided (k := ℚ) (A := vectQ) (C := vectQ) ratId

abbrev ratF : vectQ ⥤ Center vectQ := ratCentral.functor

instance ratF_monoidal : ratF.Monoidal :=
  CentralAlgebraStructure.monoidal ratCentral

abbrev ratModule : Pr.{0, 0, 1} ℚ := centralModule vectQ ratF

instance ratModule_rightAction : MonoidalRightAction vectQ ratModule :=
  rightActionOfCentral ratF

instance ratModule_leftAction : MonoidalLeftAction vectQ ratModule :=
  leftActionOfCentral ratF

theorem ratModule_rightUnitor (m : ratModule) :
    (MonoidalRightAction.actionUnitIso (C := vectQ) m).hom = (ρ_ (m : ModuleCat.{0} ℚ)).hom :=
  ModuleCat.MonoidalCategory.tensor_ext (fun _ _ => rfl)

theorem ratModule_leftUnitor (m : ratModule) :
    (MonoidalLeftAction.actionUnitIso (C := vectQ) m).hom = (λ_ (m : ModuleCat.{0} ℚ)).hom :=
  ModuleCat.MonoidalCategory.tensor_ext (fun _ _ => rfl)

theorem ratModule_rightAssoc (m a a' : ratModule) :
    (MonoidalRightAction.actionAssocIso (C := vectQ) m a a').hom =
      (α_ (m : ModuleCat.{0} ℚ) a a').inv :=
  ModuleCat.MonoidalCategory.tensor_ext₃ (fun _ _ _ => rfl)

theorem ratModule_leftAssoc (a a' m : ratModule) :
    (MonoidalLeftAction.actionAssocIso (C := vectQ) a a' m).hom =
      (α_ (a : ModuleCat.{0} ℚ) a' m).hom :=
  ModuleCat.MonoidalCategory.tensor_ext₃' (fun _ _ _ => rfl)

instance ratModule_isRightModuleCategory : IsRightModuleCategory ℚ vectQ ratModule :=
  ⟨vectQ_isTensorCategory.isBilinearCocontinuous_tensor⟩

instance ratModule_isLeftModuleCategory : IsLeftModuleCategory ℚ vectQ ratModule :=
  ⟨vectQ_isTensorCategory.isBilinearCocontinuous_tensor⟩

def ratBalanced : BalancedFunctor vectQ ratModule ratModule vectQ where
  functor := curriedTensor (ModuleCat.{0} ℚ)
  isBilinearCocontinuous := vectQ_isTensorCategory.isBilinearCocontinuous_tensor
  balancing m a n :=
    α_ (show ModuleCat.{0} ℚ from m) (show ModuleCat.{0} ℚ from a) (show ModuleCat.{0} ℚ from n)
  naturality_left f a n := associator_naturality_left (C := ModuleCat.{0} ℚ) f a n
  naturality_mid m _ _ g n := associator_naturality_middle (C := ModuleCat.{0} ℚ) m g n
  naturality_right m a _ _ h := associator_naturality_right (C := ModuleCat.{0} ℚ) m a h
  balancing_assoc m a a' n :=
    ratBalancing_assoc m a a' n _ _ (ratModule_rightAssoc m a a') (ratModule_leftAssoc a a' n)
  balancing_unit m n :=
    ratBalancing_unit m n _ _ (ratModule_rightUnitor m) (ratModule_leftUnitor n)

section Universal

variable {E : Pr.{0, 0, 1} ℚ} {F F' : vectQ ⟶ E}

abbrev ratPrecomp (E : Pr.{0, 0, 1} ℚ) : (vectQ ⟶ E) ⥤ (vectQ ⥤ vectQ ⥤ E) :=
  precomp (C := vectQ) (D := vectQ) (T := vectQ) (curriedTensor (ModuleCat.{0} ℚ)) E

def ratDesc (η : (ratPrecomp E).obj F ⟶ (ratPrecomp E).obj F') : F ⟶ F' where
  app X := F.functor.map (ρ_ (X : ModuleCat.{0} ℚ)).inv ≫ (η.app X).app (𝟙_ (ModuleCat.{0} ℚ)) ≫
    F'.functor.map (ρ_ X).hom
  naturality X Y f := by
    refine ladder3 (u := F.functor.map (f ▷ 𝟙_ (ModuleCat.{0} ℚ)))
      (v := F'.functor.map (f ▷ 𝟙_ (ModuleCat.{0} ℚ))) ?_
      (congr_app (η.naturality f) (𝟙_ (ModuleCat.{0} ℚ))) ?_
    · exact map_square F.functor (rightUnitor_inv_naturality (C := ModuleCat.{0} ℚ) f)
    · exact map_square F'.functor (rightUnitor_naturality (C := ModuleCat.{0} ℚ) f)

theorem ratDesc_fac (η : (ratPrecomp E).obj F ⟶ (ratPrecomp E).obj F')
    (hη : ∀ m a n : ModuleCat.{0} ℚ, F.functor.map (α_ m a n).hom ≫ (η.app m).app (a ⊗ n) =
      (η.app (m ⊗ a)).app n ≫ F'.functor.map (α_ m a n).hom)
    (m n : ModuleCat.{0} ℚ) : (ratDesc η).app (m ⊗ n) = (η.app m).app n := by
  refine descent_fac (a := F'.functor.map (α_ m n (𝟙_ _)).hom)
    (b := F'.functor.map (m ◁ (ρ_ n).hom)) (c := F.functor.map (α_ m n (𝟙_ _)).hom)
    (d := (η.app m).app (n ⊗ 𝟙_ _)) (e := F.functor.map (m ◁ (ρ_ n).hom)) ?_
    (hη m n (𝟙_ _)).symm ((η.app m).naturality (ρ_ n).hom) ?_
  · exact map_factor F'.functor (rightUnitor_tensor_hom (C := ModuleCat.{0} ℚ) m n)
  · refine map_comp₃_eq_id F.functor ?_
    rw [← rightUnitor_tensor_hom (C := ModuleCat.{0} ℚ) m n]
    exact Iso.inv_hom_id _

theorem ratDesc_unique (η : (ratPrecomp E).obj F ⟶ (ratPrecomp E).obj F') (θ : F ⟶ F')
    (hθ : (ratPrecomp E).map θ = η) : θ = ratDesc η := by
  subst hθ
  refine NatTrans.ext (funext fun X => ?_)
  refine descent_unique (a := F.functor.map (ρ_ (X : ModuleCat.{0} ℚ)).hom)
    (θ.naturality (ρ_ (X : ModuleCat.{0} ℚ)).hom) ?_
  exact map_comp₂_eq_id F.functor (Iso.inv_hom_id _)

end Universal

section Exists

variable {E : Pr.{0, 0, 1} ℚ} (G : BalancedFunctor vectQ ratModule ratModule E)

abbrev ratUnit : ratModule := 𝟙_ (ModuleCat.{0} ℚ)

def ratRho (n : ModuleCat.{0} ℚ) : n ⊗ 𝟙_ (ModuleCat.{0} ℚ) ≅ n := ρ_ n

def ratAlpha (m a n : ModuleCat.{0} ℚ) : (m ⊗ a) ⊗ n ≅ m ⊗ (a ⊗ n) := α_ m a n

def ratLift : vectQ ⟶ E :=
  @Hom.mk _ _ vectQ E (G.functor.flip.obj ratUnit) (G.isBilinearCocontinuous.2 ratUnit).fst
    (G.isBilinearCocontinuous.2 ratUnit).snd.1 (G.isBilinearCocontinuous.2 ratUnit).snd.2

def ratLiftIso : (precomp ratBalanced.functor E).obj (ratLift G) ≅ G.functor :=
  NatIso.ofComponents
    (fun m => NatIso.ofComponents
      (fun n => G.balancing m n ratUnit ≪≫
        (G.functor.obj m).mapIso (ratRho n))
      (fun h => ladder2 (G.naturality_mid m h ratUnit)
        (map_square (G.functor.obj m) (rightUnitor_naturality (C := ModuleCat.{0} ℚ) h))))
    (fun f => NatTrans.ext (funext fun n => ladder2 (G.naturality_left f n ratUnit)
      ((G.functor.map f).naturality (ratRho n).hom).symm))

theorem ratLiftIso_balanced :
    IsBalancedNatTrans vectQ (ratLiftIso G).hom
      (fun m a n => (ratLift G).functor.mapIso (ratBalanced.balancing m a n)) G.balancing :=
  fun m a n => balancing_ladder
    (map_factor (G.functor.obj m)
      ((rightUnitor_tensor_hom (C := ModuleCat.{0} ℚ) a n).trans
        (eq_whisker (ratModule_leftAssoc a n ratUnit).symm _)))
    (app_map_inv_cancel G.functor (ratAlpha m a n) _ (ratModule_rightAssoc m a n) ratUnit)
    (G.balancing_assoc m a n ratUnit)
    (G.naturality_right m a (ratRho n).hom)

end Exists

def ratRelTensor : RelativeDeligneKellyTensor vectQ ratModule ratModule where
  pt := vectQ
  ι := ratBalanced
  existsUnique_hom _ _ _ η hη :=
    ⟨ratDesc η, NatTrans.ext (funext fun m => NatTrans.ext (funext fun n =>
        ratDesc_fac η (fun m a n => hη m a n) m n)),
      fun θ hθ => ratDesc_unique η θ hθ⟩
  exists_iso _ G := ⟨ratLift G, ratLiftIso G, ratLiftIso_balanced G⟩

def ratUncurryIso :
    tensor (ModuleCat.{0} ℚ) ≅ Functor.uncurry.obj (curriedTensor (ModuleCat.{0} ℚ)) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
    simp [tensorHom_def])

instance ratUncurryMonoidal :
    (Functor.uncurry.obj (curriedTensor (ModuleCat.{0} ℚ))).Monoidal :=
  Functor.Monoidal.transport ratUncurryIso

theorem ratUncurry_μ (X Y : ModuleCat.{0} ℚ × ModuleCat.{0} ℚ) :
    μ (Functor.uncurry.obj (curriedTensor (ModuleCat.{0} ℚ))) X Y = tensorμ X.1 X.2 Y.1 Y.2 := by
  change (ratUncurryIso.inv.app X ⊗ₘ ratUncurryIso.inv.app Y) ≫ μ (tensor _) X Y ≫
    ratUncurryIso.hom.app (X ⊗ Y) = _
  simp [ratUncurryIso]

theorem ratμ_balancing_left (c₁ a d₁ c₂ d₂ : ModuleCat.{0} ℚ) (x y : _)
    (hx : x = tensorμ c₁ (a ⊗ d₁) c₂ d₂) (hy : y = tensorμ (c₁ ⊗ a) d₁ c₂ d₂) :
    (α_ c₁ a d₁).hom ▷ (c₂ ⊗ d₂) ≫ x =
      y ≫ ((α_ c₁ a c₂).hom ≫ c₁ ◁ (β_ a c₂).hom ≫ (α_ c₁ c₂ a).inv) ▷ (d₁ ⊗ d₂) ≫
        (α_ (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).hom ≫ (c₁ ⊗ c₂) ◁ (α_ a d₁ d₂).inv := by
  subst hx hy
  exact tensorμ_balancing_left c₁ a d₁ c₂ d₂

theorem ratμ_balancing_right (c₁ d₁ c₂ a d₂ : ModuleCat.{0} ℚ) (x y : _)
    (hx : x = tensorμ c₁ d₁ c₂ (a ⊗ d₂)) (hy : y = tensorμ c₁ d₁ (c₂ ⊗ a) d₂) :
    (c₁ ⊗ d₁) ◁ (α_ c₂ a d₂).hom ≫ x =
      y ≫ (α_ c₁ c₂ a).inv ▷ (d₁ ⊗ d₂) ≫ (α_ (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).hom ≫
        (c₁ ⊗ c₂) ◁ ((α_ a d₁ d₂).inv ≫ (β_ a d₁).hom ▷ d₂ ≫ (α_ d₁ a d₂).hom) := by
  subst hx hy
  exact tensorμ_balancing_right c₁ d₁ c₂ a d₂

def ratBalancedTensorStructure : BalancedTensorStructure ratF ratF where
  tensor := ratRelTensor
  monoidal := inferInstanceAs (MonoidalCategory (ModuleCat.{0} ℚ))
  isTensorCategory := vectQ_isTensorCategory
  ιMonoidal := ratUncurryMonoidal
  μ_balancing_left c₁ a d₁ c₂ d₂ :=
    ratμ_balancing_left c₁ a d₁ c₂ d₂ _ _ (ratUncurry_μ _ _) (ratUncurry_μ _ _)
  μ_balancing_right c₁ d₁ c₂ a d₂ :=
    ratμ_balancing_right c₁ d₁ c₂ a d₂ _ _ (ratUncurry_μ _ _) (ratUncurry_μ _ _)

end RatModel

end RelativeDeligneRatModel

end
