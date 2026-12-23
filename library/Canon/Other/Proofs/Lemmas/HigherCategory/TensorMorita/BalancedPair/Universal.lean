import Canon.Other.Proofs.Lemmas.Category.ModuleCategory.Basic
import Canon.Other.Proofs.Lemmas.Category.Rigidity.MopExactPairing
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.BalancedPair
import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-!
# The universal property of balanced pairs

The pairing into balanced pairs is bilinear and balanced, its balancing is invertible as soon as
the object of `C` has a dual, and every balanced functor into a linear category extends along it
to a linear functor.
-/

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction ExactPairing

namespace Canon

universe w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalRightAction C M]

/-- Acting from the right by an object with a dual is left adjoint to acting by its dual. -/
noncomputable def actionRightAdjunction (c d : C) [ExactPairing c d] :
    MonoidalRightAction.actionRight M c ⊣ MonoidalRightAction.actionRight M d :=
  letI : MonoidalLeftAction Cᴹᵒᵖ M := MonoidalLeftAction.monoidalOppositeLeftAction C M
  letI := mopExactPairing c d
  actionLeftAdjunction (M := M) (MonoidalOpposite.mop d) (MonoidalOpposite.mop c)

namespace BalancedPair

variable [Preadditive M] [Linear k M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {x y z : BalancedPair k C M N}

theorem pair_add_right (f : x.fst ⟶ y.fst) (g g' : x.snd ⟶ y.snd) :
    (pair f (g + g') : x ⟶ y) = pair f g + pair f g' := by
  rw [pair, pair, pair, Preadditive.comp_add, homMk_add_right]

theorem pair_smul_right (r : k) (f : x.fst ⟶ y.fst) (g : x.snd ⟶ y.snd) :
    (pair f (r • g) : x ⟶ y) = r • pair f g := by
  rw [pair, pair, Linear.comp_smul, homMk_smul_right]

theorem pair_add_left (f f' : x.fst ⟶ y.fst) (g : x.snd ⟶ y.snd) :
    (pair (f + f') g : x ⟶ y) = pair f g + pair f' g := by
  rw [pair, pair, pair, Preadditive.add_comp, homMk_add_left]

theorem pair_smul_left (r : k) (f : x.fst ⟶ y.fst) (g : x.snd ⟶ y.snd) :
    (pair (r • f) g : x ⟶ y) = r • pair f g := by
  rw [pair, pair, Linear.smul_comp, homMk_smul_left]

section Pairing

variable [∀ c : C, (MonoidalRightAction.actionRight M c).Additive]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Linear k]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Additive]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Linear k]

instance (m : M) : ((pairing k C M N).obj m).Additive where
  map_add {_ _ g g'} :=
    pair_add_right (x := (⟨m, _⟩ : BalancedPair k C M N)) (y := ⟨m, _⟩) (𝟙 m) g g'

instance (m : M) : ((pairing k C M N).obj m).Linear k where
  map_smul {_ _} g r :=
    pair_smul_right (x := (⟨m, _⟩ : BalancedPair k C M N)) (y := ⟨m, _⟩) r (𝟙 m) g

instance (n : N) : ((pairing k C M N).flip.obj n).Additive where
  map_add {_ _ f f'} :=
    pair_add_left (x := (⟨_, n⟩ : BalancedPair k C M N)) (y := ⟨_, n⟩) f f' (𝟙 n)

instance (n : N) : ((pairing k C M N).flip.obj n).Linear k where
  map_smul {_ _} f r :=
    pair_smul_left (x := (⟨_, n⟩ : BalancedPair k C M N)) (y := ⟨_, n⟩) r f (𝟙 n)

theorem balanceHom_naturality_left {m m' : M} (f : m ⟶ m') (c : C) (n : N) :
    (pair (f ⊵ᵣ c) (𝟙 n) : (⟨m ⊙ᵣ c, n⟩ : BalancedPair k C M N) ⟶ ⟨m' ⊙ᵣ c, n⟩) ≫
        balanceHom k m' c n =
      balanceHom k m c n ≫ (pair f (𝟙 (c ⊙ₗ n)) : _ ⟶ (⟨m', c ⊙ₗ n⟩ : BalancedPair k C M N)) := by
  simp [balanceHom, pair_comp_homMk, homMk_comp_pair]

theorem balanceHom_naturality_middle (m : M) {c c' : C} (φ : c ⟶ c') (n : N) :
    (pair (m ⊴ᵣ φ) (𝟙 n) : (⟨m ⊙ᵣ c, n⟩ : BalancedPair k C M N) ⟶ ⟨m ⊙ᵣ c', n⟩) ≫
        balanceHom k m c' n =
      balanceHom k m c n ≫
        (pair (𝟙 m) (φ ⊵ₗ n) : _ ⟶ (⟨m, c' ⊙ₗ n⟩ : BalancedPair k C M N)) := by
  simp only [balanceHom, pair_comp_homMk, homMk_comp_pair, Category.comp_id, Category.id_comp,
    MonoidalLeftAction.actionHomRight_id, MonoidalRightAction.id_actionHomLeft]
  have h := homMk_natural (x := (⟨m ⊙ᵣ c, n⟩ : BalancedPair k C M N)) (y := ⟨m, c' ⊙ₗ n⟩) φ
    (𝟙 (m ⊙ᵣ c)) (𝟙 (c' ⊙ₗ n))
  rwa [Category.id_comp, Category.comp_id] at h

theorem balanceHom_naturality_right (m : M) (c : C) {n n' : N} (g : n ⟶ n') :
    (pair (𝟙 _) g : (⟨m ⊙ᵣ c, n⟩ : BalancedPair k C M N) ⟶ ⟨m ⊙ᵣ c, n'⟩) ≫
        balanceHom k m c n' =
      balanceHom k m c n ≫
        (pair (𝟙 m) (c ⊴ₗ g) : _ ⟶ (⟨m, c ⊙ₗ n'⟩ : BalancedPair k C M N)) := by
  simp [balanceHom, pair_comp_homMk, homMk_comp_pair]

theorem balanceHom_pentagon (m : M) (c c' : C) (n : N) :
    balanceHom k m (c ⊗ c') n ≫
        (pair (𝟙 m) (αₗ c c' n).hom : _ ⟶ (⟨m, c ⊙ₗ c' ⊙ₗ n⟩ : BalancedPair k C M N)) =
      (pair (αᵣ m c c').hom (𝟙 n) : _ ⟶ (⟨(m ⊙ᵣ c) ⊙ᵣ c', n⟩ : BalancedPair k C M N)) ≫
        balanceHom k (m ⊙ᵣ c) c' n ≫ balanceHom k m c (c' ⊙ₗ n) := by
  simp only [balanceHom, homMk_comp_pair, homMk_comp_homMk, pair_comp_homMk,
    Category.comp_id, Category.id_comp, MonoidalLeftAction.actionHomRight_id,
    MonoidalRightAction.id_actionHomLeft, Iso.hom_inv_id]

theorem balanceHom_triangle (m : M) (n : N) :
    balanceHom k m (𝟙_ C) n ≫
        (pair (𝟙 m) (λₗ n).hom : _ ⟶ (⟨m, n⟩ : BalancedPair k C M N)) =
      (pair (ρᵣ m).hom (𝟙 n) : (⟨m ⊙ᵣ 𝟙_ C, n⟩ : BalancedPair k C M N) ⟶ ⟨m, n⟩) := by
  rw [balanceHom, homMk_comp_pair, pair]
  simp

/-- The inverse of the balancing, built from a dual. -/
noncomputable def balanceInv (m : M) (c d : C) [ExactPairing c d] (n : N) :
    (⟨m, c ⊙ₗ n⟩ : BalancedPair k C M N) ⟶ ⟨m ⊙ᵣ c, n⟩ :=
  homMk d ((ρᵣ m).inv ≫ m ⊴ᵣ η_ c d ≫ (αᵣ m c d).hom)
    ((αₗ d c n).inv ≫ ε_ c d ⊵ₗ n ≫ (λₗ n).hom)

theorem balanceHom_inv_id (m : M) (c d : C) [ExactPairing c d] (n : N) :
    balanceHom k m c n ≫ balanceInv m c d n = 𝟙 _ := by
  rw [balanceHom, balanceInv]
  erw [homMk_comp_homMk]
  rw [id_def, pair]
  have hg : (αₗ d c n).hom ≫ d ⊴ₗ 𝟙 (c ⊙ₗ n : N) ≫ (αₗ d c n).inv ≫ ε_ c d ⊵ₗ n ≫ (λₗ n).hom =
      ε_ c d ⊵ₗ n ≫ (λₗ n).hom := by
    rw [MonoidalLeftAction.actionHomRight_id, Category.id_comp, Iso.hom_inv_id_assoc]
  rw [hg, ← homMk_natural, Category.id_comp, Category.id_comp, Category.comp_id]
  congr 1
  rw [← cancel_mono (ρᵣ (m ⊙ᵣ c : M)).hom, Iso.inv_hom_id]
  exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
    ((actionRightAdjunction c d).left_triangle_components m))

theorem balanceInv_hom_id (m : M) (c d : C) [ExactPairing c d] (n : N) :
    balanceInv m c d n ≫ balanceHom k m c n = 𝟙 _ := by
  rw [balanceHom, balanceInv]
  erw [homMk_comp_homMk]
  rw [id_def, pair]
  have hf : ((ρᵣ m).inv ≫ m ⊴ᵣ η_ c d ≫ (αᵣ m c d).hom) ≫ 𝟙 (m ⊙ᵣ c) ⊵ᵣ d ≫ (αᵣ m c d).inv =
      (ρᵣ m).inv ≫ m ⊴ᵣ η_ c d := by
    rw [MonoidalRightAction.id_actionHomLeft, Category.id_comp, Category.assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  rw [hf, homMk_natural, Category.id_comp, Category.comp_id, Category.comp_id]
  congr 1
  rw [← cancel_epi (λₗ (c ⊙ₗ n : N)).inv, Iso.inv_hom_id]
  exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm.trans
    ((actionLeftAdjunction c d).right_triangle_components n)

variable (k) in
/-- The balancing as an isomorphism, for an object of `C` with a dual. -/
noncomputable def balanceIso (m : M) (c : C) [HasRightDual c] (n : N) :
    (⟨m ⊙ᵣ c, n⟩ : BalancedPair k C M N) ≅ ⟨m, c ⊙ₗ n⟩ where
  hom := balanceHom k m c n
  inv := balanceInv m c (cᘁ) n
  hom_inv_id := balanceHom_inv_id m c (cᘁ) n
  inv_hom_id := balanceInv_hom_id m c (cᘁ) n

end Pairing

section Extend

variable {L : Type u₄} [Category.{v₄} L] [Preadditive L] [Linear k L]
  (F : BalancedFunctor k C M N L)

/-- The value of a balanced functor on a representative. -/
noncomputable def extendRepr (x y : BalancedPair k C M N) (c : C) :
    (x.fst ⟶ y.fst ⊙ᵣ c) →ₗ[k] (c ⊙ₗ x.snd ⟶ y.snd) →ₗ[k]
      ((F.toFunctor.obj x.fst).obj x.snd ⟶ (F.toFunctor.obj y.fst).obj y.snd) :=
  LinearMap.mk₂ k
    (fun f g ↦ (F.toFunctor.map f).app x.snd ≫ (F.balance y.fst c x.snd).hom ≫
      (F.toFunctor.obj y.fst).map g)
    (fun f f' g ↦ by
      obtain ⟨_, _, _⟩ := F.rightExactLinear_right x.snd
      change (F.toFunctor.flip.obj x.snd).map (f + f') ≫ _ = _
      rw [Functor.map_add, Preadditive.add_comp]
      rfl)
    (fun r f g ↦ by
      obtain ⟨_, _, _⟩ := F.rightExactLinear_right x.snd
      change (F.toFunctor.flip.obj x.snd).map (r • f) ≫ _ = _
      rw [Functor.map_smul, Linear.smul_comp]
      rfl)
    (fun f g g' ↦ by
      obtain ⟨_, _, _⟩ := F.rightExactLinear_left y.fst
      simp [Preadditive.comp_add])
    (fun r f g ↦ by
      obtain ⟨_, _, _⟩ := F.rightExactLinear_left y.fst
      simp [Linear.comp_smul, Functor.map_smul])

/-- The value of a balanced functor on a morphism of balanced pairs. -/
noncomputable def extendMap (x y : BalancedPair k C M N) :
    (x ⟶ y) →ₗ[k] ((F.toFunctor.obj x.fst).obj x.snd ⟶ (F.toFunctor.obj y.fst).obj y.snd) :=
  lift (extendRepr F x y) fun c c' φ f g ↦ by
    simp only [extendRepr, LinearMap.mk₂_apply, Functor.map_comp, NatTrans.comp_app,
      Category.assoc]
    rw [reassoc_of% F.balance_naturality_middle]

@[simp]
theorem extendMap_homMk (c : C) (f : x.fst ⟶ y.fst ⊙ᵣ c) (g : c ⊙ₗ x.snd ⟶ y.snd) :
    extendMap F x y (homMk c f g) = (F.toFunctor.map f).app x.snd ≫
      (F.balance y.fst c x.snd).hom ≫ (F.toFunctor.obj y.fst).map g := by
  simp [extendMap, extendRepr]

theorem extendMap_pair (f : x.fst ⟶ y.fst) (g : x.snd ⟶ y.snd) :
    extendMap F x y (pair f g) =
      (F.toFunctor.map f).app x.snd ≫ (F.toFunctor.obj y.fst).map g := by
  rw [pair, extendMap_homMk, Functor.map_comp, Functor.map_comp, NatTrans.comp_app,
    Category.assoc, reassoc_of% F.triangle, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
    ← NatTrans.comp_app_assoc, ← Functor.map_comp, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

variable [∀ c : C, (MonoidalRightAction.actionRight M c).Additive]
  [∀ c : C, (MonoidalRightAction.actionRight M c).Linear k]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Additive]
  [∀ c : C, (MonoidalLeftAction.actionLeft N c).Linear k]

theorem extendMap_comp (a : x ⟶ y) (b : y ⟶ z) :
    extendMap F x z (a ≫ b) = extendMap F x y a ≫ extendMap F y z b := by
  rw [comp_def]
  induction a using induction with
  | zero => simp
  | add a a' h h' => simp [h, h']
  | mk c f g r =>
    induction b using induction with
    | zero => simp
    | add a a' h h' => simp only [map_add, h, h', Preadditive.comp_add]
    | mk c' f' g' r' =>
      simp only [map_smul, LinearMap.smul_apply, compHom_mk, extendMap_homMk, Linear.smul_comp,
        Linear.comp_smul]
      congr 2
      simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
      have p : (F.toFunctor.map (αᵣ z.fst c' c).inv).app x.snd ≫
          (F.balance z.fst (c' ⊗ c) x.snd).hom ≫
            (F.toFunctor.obj z.fst).map (αₗ c' c x.snd).hom =
          (F.balance (z.fst ⊙ᵣ c') c x.snd).hom ≫
            (F.balance z.fst c' (c ⊙ₗ x.snd)).hom := by
        rw [F.pentagon, ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id,
          CategoryTheory.Functor.map_id]
        exact Category.id_comp _
      rw [reassoc_of% p, reassoc_of% F.balance_naturality_left, NatTrans.naturality_assoc,
        reassoc_of% F.balance_naturality_right]

/-- The linear functor on balanced pairs that extends a balanced functor. -/
@[simps]
noncomputable def extend : BalancedPair k C M N ⥤ L where
  obj x := (F.toFunctor.obj x.fst).obj x.snd
  map {x y} a := extendMap F x y a
  map_id x := by
    refine (extendMap_pair F (𝟙 x.fst) (𝟙 x.snd)).trans ?_
    simp
  map_comp := extendMap_comp F

instance : (extend F).Additive where
  map_add {x y} a b := map_add (extendMap F x y) a b

instance : (extend F).Linear k where
  map_smul {x y} a r := map_smul (extendMap F x y) r a

end Extend

end BalancedPair

end Canon
