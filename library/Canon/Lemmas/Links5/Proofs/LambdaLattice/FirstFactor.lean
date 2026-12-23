import Canon.Lemmas.Links5.Proofs.LambdaLattice.LeftFactor

/-!
# The first factor of an alternating product
-/

universe v v' u u'

namespace Links5

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type u'} [Category.{v'} M]
  [MonoidalLeftAction C M] {N : Type u'} [Category.{v'} N] [MonoidalLeftAction C N]

/-- Let `conj` be a module functor from `M` to `C` with families `r m : m ⟶ conj m ⊙ y` and
`s m : conj m ⊙ y ⟶ m` of morphisms of module functors, `s` undoing `r`. An endomorphism of the
value at `y` of a module functor `T` that commutes with the action of `conj y` on that value
extends to a module endomorphism of `T`. -/
theorem exists_natTrans_app_eq (T : M ⥤ N) (δ : ∀ (c : C) (m : M), T.obj (c ⊙ₗ m) ⟶ c ⊙ₗ T.obj m)
    [∀ c m, IsIso (δ c m)]
    (hl : ∀ {c c' : C} (f : c ⟶ c') (m : M), T.map (f ⊵ₗ m) ≫ δ c' m = δ c m ≫ f ⊵ₗ T.obj m)
    (hr : ∀ (c : C) {m m' : M} (g : m ⟶ m'), T.map (c ⊴ₗ g) ≫ δ c m' = δ c m ≫ c ⊴ₗ T.map g)
    (ha : ∀ (c c' : C) (m : M), δ (c ⊗ c') m ≫ (αₗ c c' (T.obj m)).hom =
      T.map (αₗ c c' m).hom ≫ δ c (c' ⊙ₗ m) ≫ c ⊴ₗ δ c' m)
    (conj : M ⥤ C) (μ : ∀ (c : C) (m : M), c ⊗ conj.obj m ≅ conj.obj (c ⊙ₗ m)) {y : M}
    (r : ∀ m, m ⟶ conj.obj m ⊙ₗ y) (s : ∀ m, conj.obj m ⊙ₗ y ⟶ m) (hrs : ∀ m, r m ≫ s m = 𝟙 m)
    (r_nat : ∀ {m m' : M} (f : m ⟶ m'), f ≫ r m' = r m ≫ conj.map f ⊵ₗ y)
    (s_nat : ∀ {m m' : M} (f : m ⟶ m'), conj.map f ⊵ₗ y ≫ s m' = s m ≫ f)
    (r_mod : ∀ (c : C) (m : M), r (c ⊙ₗ m) =
      c ⊴ₗ r m ≫ (αₗ c (conj.obj m) y).inv ≫ (μ c m).hom ⊵ₗ y)
    (s_mod : ∀ (c : C) (m : M), s (c ⊙ₗ m) =
      (μ c m).inv ⊵ₗ y ≫ (αₗ c (conj.obj m) y).hom ≫ c ⊴ₗ s m)
    (g : T.obj y ⟶ T.obj y)
    (hg : conj.obj y ⊴ₗ g ≫ inv (δ (conj.obj y) y) ≫ T.map (s y) =
      inv (δ (conj.obj y) y) ≫ T.map (s y) ≫ g) :
    ∃ η : T ⟶ T, (∀ (c : C) (m : M), δ c m ≫ c ⊴ₗ η.app m = η.app (c ⊙ₗ m) ≫ δ c m) ∧
      η.app y = g := by
  -- the two comparison maps `T m ⟶ conj m ⊙ T y` and `conj m ⊙ T y ⟶ T m`
  obtain ⟨p, hp⟩ : ∃ p : ∀ m : M, T.obj m ⟶ conj.obj m ⊙ₗ T.obj y, ∀ m, p m =
    T.map (r m) ≫ δ (conj.obj m) y := ⟨_, fun _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ∀ m : M, conj.obj m ⊙ₗ T.obj y ⟶ T.obj m, ∀ m, q m =
    inv (δ (conj.obj m) y) ≫ T.map (s m) := ⟨_, fun _ => rfl⟩
  have hpq : ∀ m, p m ≫ q m = 𝟙 _ := by
    intro m
    rw [hp, hq, Category.assoc, IsIso.hom_inv_id_assoc, ← T.map_comp, hrs, T.map_id]
  have hp_nat : ∀ {m m' : M} (f : m ⟶ m'), T.map f ≫ p m' = p m ≫ conj.map f ⊵ₗ T.obj y := by
    intro m m' f
    rw [hp, hp, Category.assoc, ← hl, ← T.map_comp_assoc, ← T.map_comp_assoc, r_nat]
  have hq_nat : ∀ {m m' : M} (f : m ⟶ m'), conj.map f ⊵ₗ T.obj y ≫ q m' = q m ≫ T.map f := by
    intro m m' f
    rw [hq, hq, ← cancel_epi (δ (conj.obj m) y), ← reassoc_of% (hl (conj.map f) y),
      IsIso.hom_inv_id_assoc, Category.assoc, IsIso.hom_inv_id_assoc, ← T.map_comp, ← T.map_comp,
      s_nat]
  have ha' : ∀ (c c' : C) (m : M), T.map (αₗ c c' m).inv ≫ δ (c ⊗ c') m =
      δ c (c' ⊙ₗ m) ≫ c ⊴ₗ δ c' m ≫ (αₗ c c' (T.obj m)).inv := by
    intro c c' m
    rw [← cancel_mono (αₗ c c' (T.obj m)).hom, Category.assoc, ha, ← T.map_comp_assoc,
      Iso.inv_hom_id, T.map_id, Category.id_comp, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  have hp_mod : ∀ (c : C) (m : M), p (c ⊙ₗ m) = δ c m ≫ c ⊴ₗ p m ≫
      (αₗ c (conj.obj m) (T.obj y)).inv ≫ (μ c m).hom ⊵ₗ T.obj y := by
    intro c m
    rw [hp, hp, r_mod, T.map_comp, T.map_comp, Category.assoc, Category.assoc, hl,
      reassoc_of% (ha' c (conj.obj m) y), reassoc_of% (hr c (r m)), actionHomRight_comp,
      Category.assoc]
  have hq_mod : ∀ (c : C) (m : M), q (c ⊙ₗ m) ≫ δ c m = (μ c m).inv ⊵ₗ T.obj y ≫
      (αₗ c (conj.obj m) (T.obj y)).hom ≫ c ⊴ₗ q m := by
    intro c m
    rw [hq, hq, s_mod, T.map_comp, T.map_comp, Category.assoc, Category.assoc, Category.assoc, hr,
      ← cancel_epi (δ (conj.obj (c ⊙ₗ m)) y), IsIso.hom_inv_id_assoc,
      ← reassoc_of% (hl (μ c m).inv y), reassoc_of% (ha c (conj.obj m) y),
      ← actionHomRight_comp, IsIso.hom_inv_id_assoc]
  refine ⟨{ app := fun m => p m ≫ conj.obj m ⊴ₗ g ≫ q m, naturality := ?_ }, ?_, ?_⟩
  · intro m m' f
    rw [reassoc_of% (hp_nat f), ← action_exchange_assoc, hq_nat, Category.assoc, Category.assoc]
  · intro c m
    dsimp only
    rw [Category.assoc, Category.assoc, hq_mod, hp_mod, Category.assoc, Category.assoc,
      Category.assoc, action_exchange_assoc, ← comp_actionHomLeft_assoc, Iso.hom_inv_id,
      actionHomRight_comp, id_actionHomLeft, Category.id_comp, tensor_actionHomRight]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, actionHomRight_comp]
  · dsimp only
    have hg' : conj.obj y ⊴ₗ g ≫ q y = q y ≫ g := by
      rw [hq, hg, Category.assoc]
    rw [hg', reassoc_of% (hpq y)]

/-- Two families `r m : m ⟶ conj m ⊙ X` and `s m : conj m ⊙ X ⟶ m` of morphisms of module
functors, the second undoing the first. -/
structure IsSplitPair (X : M) (conj : M ⥤ C) [conj.LeftLinear C] (r : ∀ m, m ⟶ conj.obj m ⊙ₗ X)
    (s : ∀ m, conj.obj m ⊙ₗ X ⟶ m) : Prop where
  comp (m : M) : r m ≫ s m = 𝟙 m
  naturality_left {m m' : M} (f : m ⟶ m') : f ≫ r m' = r m ≫ conj.map f ⊵ₗ X
  naturality_right {m m' : M} (f : m ⟶ m') : conj.map f ⊵ₗ X ≫ s m' = s m ≫ f
  linear_left (c : C) (m : M) : r (c ⊙ₗ m) =
    c ⊴ₗ r m ≫ (αₗ c (conj.obj m) X).inv ≫ μₗ conj c m ⊵ₗ X
  linear_right (c : C) (m : M) : s (c ⊙ₗ m) =
    δₗ conj c m ⊵ₗ X ≫ (αₗ c (conj.obj m) X).hom ≫ c ⊴ₗ s m

/-- Let `r` and `s` be families for a dual `conj` of an object `X`, and `Z` the value at `𝟙 ⊙ X` of
a module functor `T`. An endomorphism of `Z` that commutes with the action `a` of `conj.obj X`
given by `s` extends to a module endomorphism of `T`. -/
theorem exists_eq_conj_app (T : M ⥤ N) (δ : ∀ (c : C) (m : M), T.obj (c ⊙ₗ m) ⟶ c ⊙ₗ T.obj m)
    [∀ c m, IsIso (δ c m)]
    (hl : ∀ {c c' : C} (f : c ⟶ c') (m : M), T.map (f ⊵ₗ m) ≫ δ c' m = δ c m ≫ f ⊵ₗ T.obj m)
    (hr : ∀ (c : C) {m m' : M} (g : m ⟶ m'), T.map (c ⊴ₗ g) ≫ δ c m' = δ c m ≫ c ⊴ₗ T.map g)
    (ha : ∀ (c c' : C) (m : M), δ (c ⊗ c') m ≫ (αₗ c c' (T.obj m)).hom =
      T.map (αₗ c c' m).hom ≫ δ c (c' ⊙ₗ m) ≫ c ⊴ₗ δ c' m)
    {X : M} {conj : M ⥤ C} [conj.LeftLinear C] {r : ∀ m, m ⟶ conj.obj m ⊙ₗ X}
    {s : ∀ m, conj.obj m ⊙ₗ X ⟶ m} (h : IsSplitPair X conj r s) {Z : N}
    (e : T.obj (𝟙_ C ⊙ₗ X) ≅ Z) (a : conj.obj X ⊙ₗ Z ⟶ Z)
    (he : δ (conj.obj X) (𝟙_ C ⊙ₗ X) ≫ conj.obj X ⊴ₗ e.hom ≫ a =
      T.map (conj.obj X ⊴ₗ (λₗ X).hom ≫ s X ≫ (λₗ X).inv) ≫ e.hom)
    (g : Z ⟶ Z) (hg : conj.obj X ⊴ₗ g ≫ a = a ≫ g) :
    ∃ η : T ⟶ T, (∀ (c : C) (m : M), δ c m ≫ c ⊴ₗ η.app m = η.app (c ⊙ₗ m) ≫ δ c m) ∧
      g = e.inv ≫ η.app (𝟙_ C ⊙ₗ X) ≫ e.hom := by
  have hs : conj.obj (𝟙_ C ⊙ₗ X) ⊴ₗ (λₗ X).hom ≫ s (𝟙_ C ⊙ₗ X) =
      conj.map (λₗ X).hom ⊵ₗ (𝟙_ C ⊙ₗ X) ≫ conj.obj X ⊴ₗ (λₗ X).hom ≫ s X ≫ (λₗ X).inv := by
    rw [← action_exchange_assoc, reassoc_of% (h.naturality_right (λₗ X).hom),
      Iso.hom_inv_id, Category.comp_id]
  have q : inv (δ (conj.obj (𝟙_ C ⊙ₗ X)) (𝟙_ C ⊙ₗ X)) ≫
      T.map (conj.obj (𝟙_ C ⊙ₗ X) ⊴ₗ (λₗ X).hom ≫ s (𝟙_ C ⊙ₗ X)) =
        conj.map (λₗ X).hom ⊵ₗ T.obj (𝟙_ C ⊙ₗ X) ≫ conj.obj X ⊴ₗ e.hom ≫ a ≫ e.inv := by
    rw [hs, Functor.map_comp, IsIso.inv_comp_eq, ← reassoc_of% (hl (conj.map (λₗ X).hom)),
      reassoc_of% he, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨η, hη, h1⟩ := exists_natTrans_app_eq T δ hl hr ha conj
    (fun c m => Functor.LeftLinear.μₗIso conj c m) (y := 𝟙_ C ⊙ₗ X)
    (fun m => r m ≫ conj.obj m ⊴ₗ (λₗ X).inv) (fun m => conj.obj m ⊴ₗ (λₗ X).hom ≫ s m)
    (fun m => by rw [Category.assoc, actionHomRight_inv_hom_assoc, h.comp])
    (fun {m m'} f => by
      rw [reassoc_of% (h.naturality_left f), Category.assoc, action_exchange])
    (fun {m m'} f => by rw [← action_exchange_assoc, h.naturality_right, Category.assoc])
    (fun c m => by
      have e : (αₗ c (conj.obj m) X).inv ≫ (c ⊗ conj.obj m) ⊴ₗ (λₗ X).inv =
          c ⊴ₗ conj.obj m ⊴ₗ (λₗ X).inv ≫ (αₗ c (conj.obj m) (𝟙_ C ⊙ₗ X)).inv := by
        rw [tensor_actionHomRight, Iso.inv_hom_id_assoc]
      rw [h.linear_left, Category.assoc, Category.assoc, ← action_exchange,
        actionHomRight_comp, Category.assoc]
      exact congrArg (c ⊴ₗ r m ≫ ·) ((reassoc_of% e) (μₗ conj c m ⊵ₗ (𝟙_ C ⊙ₗ X))))
    (fun c m => by
      have e : (αₗ c (conj.obj m) (𝟙_ C ⊙ₗ X)).hom ≫ c ⊴ₗ conj.obj m ⊴ₗ (λₗ X).hom =
          (c ⊗ conj.obj m) ⊴ₗ (λₗ X).hom ≫ (αₗ c (conj.obj m) X).hom := by
        rw [tensor_actionHomRight, Category.assoc, Category.assoc, Iso.inv_hom_id,
          Category.comp_id]
      rw [h.linear_right, action_exchange_assoc, actionHomRight_comp]
      exact congrArg (δₗ conj c m ⊵ₗ (𝟙_ C ⊙ₗ X) ≫ ·) ((reassoc_of% e) (c ⊴ₗ s m)).symm)
    (e.hom ≫ g ≫ e.inv) (by
      rw [reassoc_of% q, q, action_exchange_assoc, ← actionHomRight_comp_assoc, Category.assoc,
        Category.assoc, Iso.inv_hom_id, Category.comp_id, actionHomRight_comp_assoc,
        reassoc_of% hg, Iso.inv_hom_id_assoc])
  refine ⟨η, hη, ?_⟩
  rw [h1, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

/-- A module functor carries the action of `A` on an object `z ≅ A ⊙ y`, through a multiplication
`m` of `A`, to the like action on its value. -/
theorem inv_comp_map_action (F : M ⥤ N) (δ : ∀ (c : C) (z : M), F.obj (c ⊙ₗ z) ⟶ c ⊙ₗ F.obj z)
    [∀ c z, IsIso (δ c z)]
    (hl : ∀ {c c' : C} (f : c ⟶ c') (m : M), F.map (f ⊵ₗ m) ≫ δ c' m = δ c m ≫ f ⊵ₗ F.obj m)
    (hr : ∀ (c : C) {m m' : M} (g : m ⟶ m'), F.map (c ⊴ₗ g) ≫ δ c m' = δ c m ≫ c ⊴ₗ F.map g)
    (ha : ∀ (c c' : C) (m : M), δ (c ⊗ c') m ≫ (αₗ c c' (F.obj m)).hom =
      F.map (αₗ c c' m).hom ≫ δ c (c' ⊙ₗ m) ≫ c ⊴ₗ δ c' m)
    {A : C} (m : A ⊗ A ⟶ A) {y z : M} (e : z ≅ A ⊙ₗ y) :
    inv (δ A z) ≫ F.map (A ⊴ₗ e.hom ≫ (αₗ A A y).inv ≫ m ⊵ₗ y ≫ e.inv) =
      A ⊴ₗ (F.map e.hom ≫ δ A y) ≫ (αₗ A A (F.obj y)).inv ≫ m ⊵ₗ F.obj y ≫
        inv (δ A y) ≫ F.map e.inv := by
  have h : F.map (m ⊵ₗ y) = δ (A ⊗ A) y ≫ m ⊵ₗ F.obj y ≫ inv (δ A y) := by
    rw [← Category.assoc, ← hl, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have ha' : F.map (αₗ A A y).inv ≫ δ (A ⊗ A) y =
      δ A (A ⊙ₗ y) ≫ A ⊴ₗ δ A y ≫ (αₗ A A (F.obj y)).inv := by
    rw [← cancel_mono (αₗ A A (F.obj y)).hom, Category.assoc, ha, ← F.map_comp_assoc,
      Iso.inv_hom_id, F.map_id, Category.id_comp, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  rw [IsIso.inv_comp_eq, F.map_comp, F.map_comp, F.map_comp, h, actionHomRight_comp]
  simp only [Category.assoc]
  rw [reassoc_of% ha', reassoc_of% (hr A e.hom)]

end General

section ConjMul

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type u'} [Category.{v'} M]
  [MonoidalLeftAction C M] {conj : M ⥤ C} [conj.LeftLinear C]

variable (conj) in
/-- The module structure `c ⊗ conj m ≅ conj (c ⊙ m)` of `conj`. -/
def conjMul (c : C) (m : M) : c ⊗ conj.obj m ≅ conj.obj (c ⊙ₗ m) :=
  Functor.LeftLinear.μₗIso conj c m

theorem conjMul_naturality_left {c c' : C} (f : c ⟶ c') (m : M) :
    f ▷ conj.obj m ≫ (conjMul conj c' m).hom = (conjMul conj c m).hom ≫ conj.map (f ⊵ₗ m) :=
  μₗ_naturality_left conj f m

theorem conjMul_naturality_right (c : C) {m m' : M} (f : m ⟶ m') :
    c ◁ conj.map f ≫ (conjMul conj c m').hom = (conjMul conj c m).hom ≫ conj.map (c ⊴ₗ f) :=
  μₗ_naturality_right conj c f

theorem conjMul_associativity (c c' : C) (m : M) :
    (conjMul conj (c ⊗ c') m).hom ≫ conj.map (αₗ c c' m).hom =
      (α_ c c' (conj.obj m)).hom ≫ c ◁ (conjMul conj c' m).hom ≫
        (conjMul conj c (c' ⊙ₗ m)).hom :=
  μₗ_associativity conj c c' m

theorem conjMul_unitality (m : M) :
    (conjMul conj (𝟙_ C) m).hom ≫ conj.map (λₗ[C] m).hom = (λ_ (conj.obj m)).hom := by
  have h := μₗ_unitality conj (C := C) m
  exact h.symm

end ConjMul

section Action

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type u} [Category.{v} M]
  [MonoidalLeftAction C M] {X : M} {conj : M ⥤ C} [conj.LeftLinear C]

/-- The laws of the module structure of a functor out of the category of `X^(i)`. -/
structure Tail.IsLinear {i k : ℕ} {y : Side C M (altSide i)} (T : Tail C X conj i y k) : Prop where
  isIso (c : C) (z : Side C M (altSide i)) : IsIso (T.delta c z)
  naturality_left {c c' : C} (f : c ⟶ c') (z : Side C M (altSide i)) :
    T.functor.map (f ⊵ₗ z) ≫ T.delta c' z = T.delta c z ≫ f ⊵ₗ T.functor.obj z
  naturality_right (c : C) {z z' : Side C M (altSide i)} (g : z ⟶ z') :
    T.functor.map (c ⊴ₗ g) ≫ T.delta c z' = T.delta c z ≫ c ⊴ₗ T.functor.map g
  associativity (c c' : C) (z : Side C M (altSide i)) :
    T.delta (c ⊗ c') z ≫ (αₗ c c' (T.functor.obj z)).hom =
      T.functor.map (αₗ c c' z).hom ≫ T.delta c (c' ⊙ₗ z) ≫ c ⊴ₗ T.delta c' z

theorem Tail.IsLinear.next {i k : ℕ} {y : Side C M (altSide i)} {T : Tail C X conj i y k}
    (h : T.IsLinear) : T.next.IsLinear where
  isIso c z := by
    have := h.isIso c z
    change IsIso ((altFactor C X conj k).map (T.delta c z) ≫
      altFactorDelta C X conj k c (T.functor.obj z))
    infer_instance
  naturality_left {c c'} f z := by
    change (altFactor C X conj k).map (T.functor.map (f ⊵ₗ z)) ≫
        (altFactor C X conj k).map (T.delta c' z) ≫
          altFactorDelta C X conj k c' (T.functor.obj z) =
      ((altFactor C X conj k).map (T.delta c z) ≫
        altFactorDelta C X conj k c (T.functor.obj z)) ≫
          f ⊵ₗ (altFactor C X conj k).obj (T.functor.obj z)
    rw [← Functor.map_comp_assoc, h.naturality_left, Functor.map_comp_assoc,
      altFactorDelta_naturality_left, Category.assoc]
  naturality_right c {z z'} g := by
    change (altFactor C X conj k).map (T.functor.map (c ⊴ₗ g)) ≫
        (altFactor C X conj k).map (T.delta c z') ≫
          altFactorDelta C X conj k c (T.functor.obj z') =
      ((altFactor C X conj k).map (T.delta c z) ≫
        altFactorDelta C X conj k c (T.functor.obj z)) ≫
          c ⊴ₗ (altFactor C X conj k).map (T.functor.map g)
    rw [← Functor.map_comp_assoc, h.naturality_right, Functor.map_comp_assoc,
      altFactorDelta_naturality_right, Category.assoc]
  associativity c c' z := by
    change ((altFactor C X conj k).map (T.delta (c ⊗ c') z) ≫
          altFactorDelta C X conj k (c ⊗ c') (T.functor.obj z)) ≫
        (αₗ c c' ((altFactor C X conj k).obj (T.functor.obj z))).hom =
      (altFactor C X conj k).map (T.functor.map (αₗ c c' z).hom) ≫
        ((altFactor C X conj k).map (T.delta c (c' ⊙ₗ z)) ≫
          altFactorDelta C X conj k c (T.functor.obj (c' ⊙ₗ z))) ≫
        c ⊴ₗ ((altFactor C X conj k).map (T.delta c' z) ≫
          altFactorDelta C X conj k c' (T.functor.obj z))
    rw [Category.assoc, altFactorDelta_associativity, ← Functor.map_comp_assoc, h.associativity,
      Functor.map_comp_assoc, Functor.map_comp_assoc,
      reassoc_of% (altFactorDelta_naturality_right C X conj k c (T.delta c' z)),
      actionHomRight_comp]
    simp only [Category.assoc]

/-- The action of `conj.obj X = X ⊗ X̄` on the alternating product of `n + 1` factors: the
evaluation `ev` of `X̄ ⊗ X` on the first factor, and the identity of the others. -/
noncomputable def altAct (ev : conj.obj X ⊙ₗ X ⟶ X) (n : ℕ) :
    (conj.obj X ⊙ₗ altObj C X conj (n + 1) : Side C M (altSide (n + 1))) ⟶
      altObj C X conj (n + 1) :=
  Nat.rec (motive := fun n => (conj.obj X ⊙ₗ altObj C X conj (n + 1) :
      Side C M (altSide (n + 1))) ⟶ altObj C X conj (n + 1))
    (conj.obj X ⊴ₗ (λₗ X).hom ≫ ev ≫ (λₗ X).inv)
    (fun n a => (factorIso C X conj (n + 1) (conj.obj X) (altObj C X conj (n + 1))).inv ≫
      (altFactor C X conj (n + 1)).map a) n

variable (C X conj) in
/-- The alternating product of the factors in positions `2, …, n + 1`, with its value `X^(n + 1)`
at `X^(1)`. -/
noncomputable def firstTail (n : ℕ) : Tail C X conj 1 (altObj C X conj 1) (n + 1) :=
  Nat.rec (motive := fun n => Tail C X conj 1 (altObj C X conj 1) (n + 1))
    (altTail' C X conj 1 0) (fun _ T => T.next) n

theorem extends_firstTail (n : ℕ) :
    Tail.Extends (altTail' C X conj 1 0) n (n + 1) (firstTail C X conj n) := by
  induction n with
  | zero => exact .zero
  | succ n ih => exact ih.succ

theorem isLinear_firstTail (n : ℕ) : (firstTail C X conj n).IsLinear := by
  induction n with
  | zero =>
    exact {
      isIso := fun c z => inferInstanceAs (IsIso (𝟙 (c ⊙ₗ z)))
      naturality_left := fun {c c'} f z => altTailDelta_naturality_left C X conj 1 0 f z
      naturality_right := fun c {z z'} g => altTailDelta_naturality_right C X conj 1 0 c g
      associativity := fun c c' z => altTailDelta_associativity C X conj 1 0 c c' z }
  | succ n ih => exact ih.next

/-- The action of `conj.obj X` on `X^(n + 1)` is the value of the product of the last `n` factors
at its action on `X^(1)`. -/
theorem firstTail_comp_altAct (ev : conj.obj X ⊙ₗ X ⟶ X) (n : ℕ) :
    (firstTail C X conj n).delta (conj.obj X) (altObj C X conj 1) ≫
        conj.obj X ⊴ₗ (firstTail C X conj n).iso.hom ≫ altAct ev n =
      (firstTail C X conj n).functor.map (altAct ev 0) ≫ (firstTail C X conj n).iso.hom := by
  induction n with
  | zero =>
    change 𝟙 _ ≫ conj.obj X ⊴ₗ 𝟙 _ ≫ altAct ev 0 = altAct ev 0 ≫ 𝟙 _
    rw [actionHomRight_id, Category.id_comp, Category.id_comp, Category.comp_id]
  | succ n ih =>
    change ((altFactor C X conj (n + 1)).map ((firstTail C X conj n).delta (conj.obj X) _) ≫
          altFactorDelta C X conj (n + 1) (conj.obj X) ((firstTail C X conj n).functor.obj _)) ≫
        conj.obj X ⊴ₗ (altFactor C X conj (n + 1)).map (firstTail C X conj n).iso.hom ≫
          (factorIso C X conj (n + 1) (conj.obj X) (altObj C X conj (n + 1))).inv ≫
            (altFactor C X conj (n + 1)).map (altAct ev n) =
      (altFactor C X conj (n + 1)).map ((firstTail C X conj n).functor.map (altAct ev 0)) ≫
        (altFactor C X conj (n + 1)).map (firstTail C X conj n).iso.hom
    have h := altFactorDelta_naturality_right C X conj (n + 1) (conj.obj X)
      (firstTail C X conj n).iso.hom
    rw [Category.assoc, ← reassoc_of% h, ← Functor.map_comp, ← ih, Functor.map_comp,
      Functor.map_comp]
    congr 2
    exact IsIso.hom_inv_id_assoc _ _

/-- The endomorphisms `1 ⊗ f` of `X^(n + 1)`, for `f` an endomorphism of the last `n` factors, are
the endomorphisms that commute with the action of `conj.obj X = X ⊗ X̄` on the first factor. -/
theorem endSet_firstTail {r : ∀ m, m ⟶ conj.obj m ⊙ₗ X} {s : ∀ m, conj.obj m ⊙ₗ X ⟶ m}
    (h : IsSplitPair X conj r s) (n : ℕ) : (firstTail C X conj n).endSet =
      {g | conj.obj X ⊴ₗ (g : altObj C X conj (n + 1) ⟶ altObj C X conj (n + 1)) ≫
        altAct (s X) n = altAct (s X) n ≫ g} := by
  have hT := isLinear_firstTail (X := X) (conj := conj) (C := C) n
  have hiso : ∀ (c : C) (m : M), IsIso ((firstTail C X conj n).delta c m) := hT.isIso
  have hact := firstTail_comp_altAct (s X) n
  ext g
  constructor
  · rintro ⟨η, hη, rfl⟩
    have hη' := hη (conj.obj X) (altObj C X conj 1)
    have := hiso (conj.obj X) (altObj C X conj 1)
    change conj.obj X ⊴ₗ ((firstTail C X conj n).iso.inv ≫ η.app _ ≫
      (firstTail C X conj n).iso.hom) ≫ altAct (s X) n = altAct (s X) n ≫
        (firstTail C X conj n).iso.inv ≫ η.app _ ≫ (firstTail C X conj n).iso.hom
    rw [← cancel_epi (conj.obj X ⊴ₗ (firstTail C X conj n).iso.hom),
      ← cancel_epi ((firstTail C X conj n).delta (conj.obj X) (altObj C X conj 1)),
      reassoc_of% hact, Iso.hom_inv_id_assoc, ← actionHomRight_comp_assoc,
      Iso.hom_inv_id_assoc, actionHomRight_comp_assoc, reassoc_of% hη', hact]
    exact (η.naturality_assoc _ _).symm
  · intro hg
    exact exists_eq_conj_app (firstTail C X conj n).functor (firstTail C X conj n).delta
      hT.naturality_left hT.naturality_right hT.associativity h (firstTail C X conj n).iso
      (altAct (s X) n) hact g hg

/-- The multiplication of `conj.obj X = X ⊗ X̄` that evaluates the middle factors by `ev`. -/
def altMul (ev : conj.obj X ⊙ₗ X ⟶ X) : conj.obj X ⊗ conj.obj X ⟶ conj.obj X :=
  μₗ conj (conj.obj X) X ≫ conj.map ev

/-- The action of `conj.obj X` on `X^(2)` is the multiplication of `conj.obj X`. -/
theorem altAct_one (ev : conj.obj X ⊙ₗ X ⟶ X) :
    inv (δₗ conj (conj.obj X) (𝟙_ C ⊙ₗ X)) ≫
      conj.map (conj.obj X ⊴ₗ (λₗ[C] X).hom ≫ ev ≫ (λₗ[C] X).inv) =
    conj.obj X ◁ (conj.map (λₗ[C] X).hom ≫ (ρ_ (conj.obj X)).inv) ≫
      (α_ (conj.obj X) (conj.obj X) (𝟙_ C)).inv ≫ altMul ev ▷ 𝟙_ C ≫
        (ρ_ (conj.obj X)).hom ≫ conj.map (λₗ[C] X).inv := by
  have h := μₗ_naturality_right conj (conj.obj X) (λₗ[C] X).hom
  have h' : conj.obj X ◁ conj.map (λₗ[C] X).hom ≫ μₗ conj (conj.obj X) X =
    μₗ conj (conj.obj X) (𝟙_ C ⊙ₗ X) ≫ conj.map (conj.obj X ⊴ₗ (λₗ[C] X).hom) := h
  have h2 : inv (δₗ conj (conj.obj X) (𝟙_ C ⊙ₗ X)) = μₗ conj (conj.obj X) (𝟙_ C ⊙ₗ X) :=
    IsIso.inv_eq_of_hom_inv_id (Functor.LeftLinear.δₗ_comp_μₗ conj _ _)
  rw [h2, Functor.map_comp, Functor.map_comp, ← reassoc_of% h', altMul]
  simp

/-- The action of `conj.obj X` on the alternating product of `j + 2` factors is the multiplication
of `conj.obj X` on the first two. -/
theorem altAct_succ (ev : conj.obj X ⊙ₗ X ⟶ X) (j : ℕ) :
    altAct ev (j + 1) = conj.obj X ⊴ₗ (leftIso C X conj j).hom ≫
      (αₗ (conj.obj X) (conj.obj X) (altObj C X conj j)).inv ≫
        altMul ev ⊵ₗ altObj C X conj j ≫ (leftIso C X conj j).inv := by
  induction j with
  | zero => exact altAct_one ev
  | succ j ih =>
    have h := inv_comp_map_action (altFactor C X conj j) (altFactorDelta C X conj j)
      (fun f z => altFactorDelta_naturality_left C X conj j f z)
      (fun c _ _ g => altFactorDelta_naturality_right C X conj j c g)
      (altFactorDelta_associativity C X conj j) (altMul ev) (leftIso C X conj j)
    exact (congrArg (fun a => inv (altFactorDelta C X conj j (conj.obj X)
      (altObj C X conj (j + 2))) ≫ (altFactor C X conj j).map a) ih).trans h

end Action

end Links5
