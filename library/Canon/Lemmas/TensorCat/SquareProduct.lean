import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.ProductHomBijective
import Canon.Lemmas.TensorCat.KongZheng.General.Detection
import Canon.Lemmas.TensorCat.KongZheng.General.UniversalCriterion
import Canon.Lemmas.TensorCat.SemisimpleExact
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Retract
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Squares of multifusion categories that are relative Deligne products

Let monoidal functors `F : B ⥤ C`, `G : B ⥤ N`, `L : C ⥤ P` and `R : N ⥤ P` form a square with a
monoidal isomorphism `F ⋙ L ≅ G ⋙ R`.  Then `B` acts on `C` from the right and on `N` from the left,
and the functor `(c, n) ↦ L c ⊗ R n` is balanced.  For multifusion categories it is the relative
Deligne tensor product if and only if every object of `P` is a retract of some `L c ⊗ R n`, and the
morphisms from `L c` to `R n` are those from `c` to `F (S n)`, for the right adjoint `S` of `G`.

## Main definitions

* `TensorCat.rightActionThrough F`, `TensorCat.leftActionThrough G`: the actions of `B`.
* `TensorCat.squareBalanced θ`: the balanced functor `(c, n) ↦ L c ⊗ R n`.

## Main results

* `TensorCat.isRelativeDeligneProduct_squareBalanced_iff`: when it is the relative Deligne tensor
  product.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

section Auxiliary

variable {P : Type u} [Category.{v} P] [MonoidalCategory P]

private theorem naturality_aux {A X X' Y Y' Z Z' W W' V V' : P} (d : A ⟶ X ⊗ Y) {t : Y ⟶ Z}
    {t' : Y' ⟶ Z'} {y : Y ⟶ Y'} {z : Z ⟶ Z'} (h₁ : y ≫ t' = t ≫ z) {m : Z ⊗ W ⟶ V}
    {m' : Z' ⊗ W' ⟶ V'} {v : V ⟶ V'} {w : W ⟶ W'} (h₃ : m ≫ v = z ▷ W ≫ Z' ◁ w ≫ m')
    (x : X ⟶ X') :
    (d ≫ x ▷ Y ≫ X' ◁ y) ▷ W ≫ (X' ⊗ Y') ◁ w ≫ (α_ _ _ _).hom ≫ X' ◁ (t' ▷ W' ≫ m') =
      (d ▷ W ≫ (α_ _ _ _).hom ≫ X ◁ (t ▷ W ≫ m)) ≫ x ▷ V ≫ X' ◁ v := by
  have h : y ▷ W ≫ Y' ◁ w ≫ t' ▷ W' ≫ m' = t ▷ W ≫ m ≫ v := by
    rw [h₃, whisker_exchange_assoc, ← comp_whiskerRight_assoc, h₁, comp_whiskerRight_assoc]
  calc
    _ = d ▷ W ≫ (α_ _ _ _).hom ≫ x ▷ (Y ⊗ W) ≫ X' ◁ (y ▷ W ≫ Y' ◁ w ≫ t' ▷ W' ≫ m') := by monoidal
    _ = d ▷ W ≫ (α_ _ _ _).hom ≫ (x ▷ (Y ⊗ W) ≫ X' ◁ (t ▷ W ≫ m)) ≫ X' ◁ v := by
      rw [h]
      monoidal
    _ = _ := by
      rw [← whisker_exchange]
      simp only [Category.assoc]

private theorem pentagon_aux {A A' A'' X Y Y' Z Z' W V V' U U' : P} {e : A ⟶ A'}
    (d' : A' ⟶ A'' ⊗ Y') (d : A'' ⟶ X ⊗ Y) (t : Y ⟶ Z) (t' : Y' ⟶ Z') (m' : Z' ⊗ W ⟶ V')
    (m : Z ⊗ V' ⟶ V) (a : A ⟶ X ⊗ U) (s : U ⟶ U') (q : U' ⟶ Z ⊗ Z') (n : U' ⊗ W ⟶ V)
    (h₁ : e ≫ d' ≫ d ▷ Y' ≫ (α_ _ _ _).hom ≫ X ◁ (t ⊗ₘ t') = a ≫ X ◁ (s ≫ q))
    (h₂ : n = q ▷ W ≫ (α_ _ _ _).hom ≫ Z ◁ m' ≫ m) :
    e ▷ W ≫ (d' ▷ W ≫ (α_ _ _ _).hom ≫ A'' ◁ (t' ▷ W ≫ m')) ≫
        d ▷ V' ≫ (α_ _ _ _).hom ≫ X ◁ (t ▷ V' ≫ m) =
      a ▷ W ≫ (α_ _ _ _).hom ≫ X ◁ (s ▷ W ≫ n) := by
  subst h₂
  have h : _ ▷ W ≫ (α_ _ _ _).hom ≫ X ◁ ((α_ _ _ _).hom ≫ Z ◁ m' ≫ m) =
      _ ▷ W ≫ (α_ _ _ _).hom ≫ X ◁ ((α_ _ _ _).hom ≫ Z ◁ m' ≫ m) :=
    congrArg (fun r => r ▷ W ≫ (α_ _ _ _).hom ≫ X ◁ ((α_ _ _ _).hom ≫ Z ◁ m' ≫ m)) h₁
  calc
    _ = e ▷ W ≫ d' ▷ W ≫ (α_ _ _ _).hom ≫ (A'' ◁ (t' ▷ W ≫ m') ≫ d ▷ V') ≫ (α_ _ _ _).hom ≫
        X ◁ (t ▷ V' ≫ m) := by simp only [Category.assoc]
    _ = (e ≫ d' ≫ d ▷ Y' ≫ (α_ _ _ _).hom) ▷ W ≫ (α_ _ _ _).hom ≫ X ◁ ((α_ _ _ _).hom ≫
        (Y ◁ (t' ▷ W ≫ m') ≫ t ▷ V') ≫ m) := by
      rw [whisker_exchange]
      monoidal
    _ = (e ≫ d' ≫ d ▷ Y' ≫ (α_ _ _ _).hom ≫ X ◁ (t ⊗ₘ t')) ▷ W ≫ (α_ _ _ _).hom ≫
        X ◁ ((α_ _ _ _).hom ≫ Z ◁ m' ≫ m) := by
      rw [whisker_exchange, MonoidalCategory.tensorHom_def]
      monoidal
    _ = _ := h.trans (by monoidal)

private theorem unit_aux {X Y Z W A A' : P} (f : X ⟶ Y) (t : Y ⟶ Z) (r : Z ⟶ W) (u : A ⟶ 𝟙_ P)
    (v : 𝟙_ P ⟶ A') :
    (f ≫ (λ_ Y).inv ≫ v ▷ Y) ▷ A ≫ (α_ _ _ _).hom ≫ A' ◁ (t ▷ A ≫ (Z ◁ u ≫ (ρ_ Z).hom) ≫ r) =
      (X ◁ u ≫ (ρ_ X).hom) ≫ (f ≫ t ≫ r) ≫ (λ_ W).inv ≫ v ▷ W := by
  have h : f ▷ A ≫ t ▷ A ≫ (Z ◁ u ≫ (ρ_ Z).hom) ≫ r = (X ◁ u ≫ (ρ_ X).hom) ≫ f ≫ t ≫ r := by
    rw [← comp_whiskerRight_assoc, Category.assoc, ← whisker_exchange_assoc]
    simp
  calc
    _ = f ▷ A ≫ (λ_ _).inv ≫ v ▷ (Y ⊗ A) ≫ A' ◁ (t ▷ A ≫ (Z ◁ u ≫ (ρ_ Z).hom) ≫ r) := by
      monoidal
    _ = (f ▷ A ≫ t ▷ A ≫ (Z ◁ u ≫ (ρ_ Z).hom) ≫ r) ≫ (λ_ W).inv ≫ v ▷ W := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [h, Category.assoc]

end Auxiliary

section Balancing

variable {B C N P : Type u} [Category.{v} B] [Category.{v} C] [MonoidalCategory C] [Category.{v} N]
  [MonoidalCategory N] [Category.{v} P] [MonoidalCategory P]

/-- The functor `(c, n) ↦ L c ⊗ R n`. -/
abbrev squareFunctor (L : C ⥤ P) (R : N ⥤ P) : C ⥤ N ⥤ P :=
  L ⋙ curriedTensor P ⋙ (Functor.whiskeringLeft N P P).obj R

variable {F : B ⥤ C} {G : B ⥤ N} {L : C ⥤ P} [L.Monoidal] {R : N ⥤ P} [R.Monoidal]
  (θ : F ⋙ L ≅ G ⋙ R)

/-- The balancing `L (c ⊗ F b) ⊗ R n ≅ L c ⊗ R (G b ⊗ n)`. -/
def squareBalancing (c : C) (b : B) (n : N) :
    L.obj (c ⊗ F.obj b) ⊗ R.obj n ≅ L.obj c ⊗ R.obj (G.obj b ⊗ n) :=
  whiskerRightIso (Functor.Monoidal.μIso L c (F.obj b)).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (whiskerRightIso (θ.app b) _ ≪≫ Functor.Monoidal.μIso R (G.obj b) n)

theorem squareBalancing_hom (c : C) (b : B) (n : N) : (squareBalancing θ c b n).hom =
    δ L c (F.obj b) ▷ R.obj n ≫ (α_ _ _ _).hom ≫
      L.obj c ◁ (θ.hom.app b ▷ R.obj n ≫ μ R (G.obj b) n) := rfl

theorem squareBalancing_naturality {c c' : C} {b b' : B} {n n' : N} (f : c ⟶ c') (g : b ⟶ b')
    (h : n ⟶ n') :
    L.map (f ▷ F.obj b ≫ c' ◁ F.map g) ▷ R.obj n ≫ L.obj (c' ⊗ F.obj b') ◁ R.map h ≫
        (squareBalancing θ c' b' n').hom =
      (squareBalancing θ c b n).hom ≫ L.map f ▷ R.obj (G.obj b ⊗ n) ≫
        L.obj c' ◁ R.map (G.map g ▷ n ≫ G.obj b' ◁ h) := by
  have h₂ : L.map (f ▷ F.obj b ≫ c' ◁ F.map g) ≫ δ L c' (F.obj b') =
      δ L c (F.obj b) ≫ L.map f ▷ L.obj (F.obj b) ≫ L.obj c' ◁ L.map (F.map g) := by
    simp [δ_natural_left_assoc, δ_natural_right]
  simp only [squareBalancing_hom]
  rw [whisker_exchange_assoc (δ L c' (F.obj b')) (R.map h), ← comp_whiskerRight_assoc, h₂]
  have h₃ : μ R (G.obj b) n ≫ R.map (G.map g ▷ n ≫ G.obj b' ◁ h) =
      R.map (G.map g) ▷ R.obj n ≫ R.obj (G.obj b') ◁ R.map h ≫ μ R (G.obj b') n' := by
    simp [μ_natural_left_assoc, μ_natural_right]
  exact naturality_aux _ (θ.hom.naturality g) h₃ _

/-- The morphism `L c ⊗ R 𝟙 ⟶ L 𝟙 ⊗ R n` of `φ : c ⟶ F b` and `e : G b ⟶ n`. -/
theorem squareBalancing_unit {c : C} {b : B} {n : N} (φ : c ⟶ F.obj b) (e : G.obj b ⟶ n) :
    L.map (φ ≫ (λ_ _).inv) ▷ R.obj (𝟙_ N) ≫ (squareBalancing θ (𝟙_ C) b (𝟙_ N)).hom ≫
        L.obj (𝟙_ C) ◁ R.map ((ρ_ _).hom ≫ e) =
      (L.obj c ◁ η R ≫ (ρ_ _).hom) ≫ (L.map φ ≫ θ.hom.app b ≫ R.map e) ≫ (λ_ _).inv ≫
        ε L ▷ R.obj n := by
  have hL : L.map (φ ≫ (λ_ _).inv) ≫ δ L (𝟙_ C) (F.obj b) =
      L.map φ ≫ (λ_ _).inv ≫ ε L ▷ L.obj (F.obj b) := by
    simp
  have hR : μ R (G.obj b) (𝟙_ N) ≫ R.map ((ρ_ _).hom ≫ e) =
      (R.obj (G.obj b) ◁ η R ≫ (ρ_ _).hom) ≫ R.map e := by
    simp
  rw [squareBalancing_hom, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    Category.assoc, hR, ← comp_whiskerRight_assoc, hL]
  exact unit_aux _ _ _ _ _

attribute [local instance] Functor.Monoidal.mapExactPairing

/-- The morphism `L c ⊗ R n ⟶ L c' ⊗ R n'` of morphisms `d ⊗ c ⟶ F b` and `G b ⟶ n' ⊗ m`, for duals
`d` of `c'` and `m` of `n`. -/
theorem squareBalancing_dual {c c' d : C} [ExactPairing c' d] {b : B} {n m n' : N}
    [ExactPairing n m] (φ : d ⊗ c ⟶ F.obj b) (e : G.obj b ⟶ n' ⊗ m) :
    L.map (tensorLeftHomEquiv _ _ _ _ φ) ▷ R.obj n ≫ (squareBalancing θ c' b n).hom ≫
        L.obj c' ◁ R.map ((tensorRightHomEquiv _ _ _ _).symm e) =
      (tensorRightHomEquiv (L.obj c) (R.obj n) (R.obj m) (L.obj c' ⊗ R.obj n')).symm
        (tensorLeftHomEquiv (L.obj c) (L.obj c') (L.obj d) _
          (μ L d c ≫ L.map φ ≫ θ.hom.app b ≫ R.map e ≫ δ R n' m) ≫ (α_ _ _ _).inv) := by
  have hL : L.map (tensorLeftHomEquiv _ _ _ _ φ) ≫ δ L c' (F.obj b) =
      tensorLeftHomEquiv (L.obj c) (L.obj c') (L.obj d) _ (μ L d c ≫ L.map φ) := by
    simp only [tensorLeftHomEquiv, Equiv.coe_fn_mk]
    change _ = (λ_ (L.obj c)).inv ≫ (ε L ≫ L.map (η_ c' d) ≫ δ L c' d) ▷ L.obj c ≫ _
    simp
  have hR : μ R (G.obj b) n ≫ R.map ((tensorRightHomEquiv _ _ _ _).symm e) =
      (tensorRightHomEquiv _ _ (R.obj m) _).symm (R.map e ≫ δ R n' m) := by
    simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
    change _ = _ ≫ _ ≫ _ ◁ (μ R m n ≫ R.map (ε_ n m) ≫ η R) ≫ _
    simp only [Functor.map_comp, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      Functor.LaxMonoidal.right_unitality, Category.assoc, Functor.Monoidal.whiskerLeft_η_ε_assoc,
      μ_natural_right_assoc]
    rw [← μ_natural_left_assoc, ← Functor.LaxMonoidal.associativity_assoc,
      ← comp_whiskerRight_assoc (δ R n' m), Functor.Monoidal.δ_μ, id_whiskerRight,
      Category.id_comp]
  rw [squareBalancing_hom, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    Category.assoc, hR, ← comp_whiskerRight_assoc, hL]
  simp only [tensorRightHomEquiv, tensorLeftHomEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
  monoidal

variable [MonoidalCategory B] [F.Monoidal] [G.Monoidal] [NatTrans.IsMonoidal θ.hom]

theorem squareBalancing_pentagon (c : C) (b b' : B) (n : N) :
    L.map (c ◁ δ F b b' ≫ (α_ c (F.obj b) (F.obj b')).inv) ▷ R.obj n ≫
        (squareBalancing θ (c ⊗ F.obj b) b' n).hom ≫
          (squareBalancing θ c b (G.obj b' ⊗ n)).hom =
      (squareBalancing θ c (b ⊗ b') n).hom ≫
        L.obj c ◁ R.map (δ G b b' ▷ n ≫ (α_ (G.obj b) (G.obj b') n).hom) := by
  have hθ : L.map (δ F b b') ≫ δ L (F.obj b) (F.obj b') ≫ (θ.hom.app b ⊗ₘ θ.hom.app b') =
      θ.hom.app (b ⊗ b') ≫ R.map (δ G b b') ≫ δ R (G.obj b) (G.obj b') := by
    have h := NatTrans.IsMonoidal.tensor (τ := θ.hom) b b'
    rw [comp_μ, comp_μ] at h
    rw [← cancel_epi (L.map (μ F b b')), ← cancel_epi (μ L (F.obj b) (F.obj b')), ← Category.assoc,
      ← Category.assoc, reassoc_of% h]
    simp
  have h₁ : L.map (c ◁ δ F b b' ≫ (α_ c (F.obj b) (F.obj b')).inv) ≫ δ L (c ⊗ F.obj b) (F.obj b') ≫
      δ L c (F.obj b) ▷ L.obj (F.obj b') ≫ (α_ _ _ _).hom ≫
        L.obj c ◁ (θ.hom.app b ⊗ₘ θ.hom.app b') = δ L c (F.obj (b ⊗ b')) ≫
      L.obj c ◁ (θ.hom.app (b ⊗ b') ≫ R.map (δ G b b') ≫ δ R (G.obj b) (G.obj b')) := by
    rw [← hθ]
    simp
  have h₂ : μ R (G.obj (b ⊗ b')) n ≫ R.map (δ G b b' ▷ n ≫ (α_ (G.obj b) (G.obj b') n).hom) =
      (R.map (δ G b b') ≫ δ R (G.obj b) (G.obj b')) ▷ R.obj n ≫ (α_ _ _ _).hom ≫
        R.obj (G.obj b) ◁ μ R (G.obj b') n ≫ μ R (G.obj b) (G.obj b' ⊗ n) := by
    rw [← Functor.LaxMonoidal.associativity, comp_whiskerRight, Category.assoc,
      ← comp_whiskerRight_assoc (δ R _ _), Functor.Monoidal.δ_μ, id_whiskerRight, Category.id_comp,
      R.map_comp, μ_natural_left_assoc]
  have h := pentagon_aux _ _ _ _ _ _ _ _ _ _ h₁ h₂
  rw [MonoidalCategory.whiskerLeft_comp] at h
  rw [squareBalancing_hom, squareBalancing_hom, squareBalancing_hom]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at h ⊢
  exact h

theorem squareBalancing_triangle (c : C) (n : N) :
    (squareBalancing θ c (𝟙_ B) n).hom ≫ L.obj c ◁ R.map (η G ▷ n ≫ (λ_ n).hom) =
      L.map (c ◁ η F ≫ (ρ_ c).hom) ▷ R.obj n := by
  have hθ : θ.hom.app (𝟙_ B) ≫ R.map (η G) ≫ η R = L.map (η F) ≫ η L := by
    have h := NatTrans.IsMonoidal.unit (τ := θ.hom)
    rw [comp_ε, comp_ε] at h
    rw [← cancel_epi (L.map (ε F)), ← cancel_epi (ε L), ← Category.assoc, ← Category.assoc, h]
    simp
  have h₂ : μ R (G.obj (𝟙_ B)) n ≫ R.map (η G ▷ n ≫ (λ_ n).hom) =
      (R.map (η G) ≫ η R) ▷ R.obj n ≫ (λ_ _).hom := by
    simp
  have h₃ : L.map (c ◁ η F ≫ (ρ_ c).hom) =
      δ L c (F.obj (𝟙_ B)) ≫ L.obj c ◁ (θ.hom.app (𝟙_ B) ≫ R.map (η G) ≫ η R) ≫ (ρ_ _).hom := by
    rw [hθ]
    simp
  rw [h₃, squareBalancing_hom, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    Category.assoc, h₂]
  monoidal

attribute [local instance] endofunctorMonoidalCategory in
/-- The right action `c ⊙ᵣ b = c ⊗ F b` of `B` on `C` through a monoidal functor `F`. -/
@[instance_reducible]
def rightActionThrough (F : B ⥤ C) [F.Monoidal] : MonoidalRightAction B C :=
  MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
    (F ⋙ MonoidalRightAction.curriedAction C C)

attribute [local instance] endofunctorMonoidalCategory in
/-- The left action `b ⊙ₗ n = G b ⊗ n` of `B` on `N` through a monoidal functor `G`. -/
@[instance_reducible]
def leftActionThrough (G : B ⥤ N) [G.Monoidal] : MonoidalLeftAction B N :=
  MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
    (G ⋙ MonoidalLeftAction.curriedActionMop N N)

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [Preadditive N] [Linear k N]
  [Preadditive P] [Linear k P]

/-- The balanced functor `(c, n) ↦ L c ⊗ R n`. -/
def squareBalanced (h : IsRightExactBilinear k (squareFunctor L R)) :
    letI := rightActionThrough F; letI := leftActionThrough G; BalancedFunctor k B C N P :=
  letI := rightActionThrough F; letI := leftActionThrough G
  { functor := squareFunctor L R
    isRightExactBilinear := h
    balancing := squareBalancing θ
    balancing_naturality := squareBalancing_naturality θ
    pentagon := fun c b b' n => squareBalancing_pentagon θ c b b' n
    triangle := fun c n => squareBalancing_triangle θ c n }

end Balancing

section Universal

variable {k : Type w} [Field k] {B C N P : Type (max u v)}
  [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B] [IsMultifusion k B]
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsMultifusion k C]
  [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalCategory N] [IsMultifusion k N]
  [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P] [IsMultifusion k P]

variable (k) in
/-- A multifusion category has an object that detects zero objects. -/
theorem exists_detecting_isZero (C : Type (max u v)) [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [IsMultifusion k C] :
    ∃ m : C, ∀ c : C, (∀ g : m ⟶ c, g = 0) → IsZero c := by
  obtain ⟨aC, haC⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst haC
  have := IsFiniteAbelian.enoughProjectives (k := k) (C := C)
  obtain ⟨m, -, hm⟩ := exists_projective_detecting_isZero
    (IsLocallyFinite.hasFiniteLength (k := k) (C := C))
    (IsFiniteAbelian.finite_simples (k := k) (C := C))
  exact ⟨m, hm⟩

variable (k) in
include k in
/-- In a multifusion category with an object that detects zero objects, identities are sums of
composites through it. -/
theorem exists_sum_through {m : C} (hm : ∀ c : C, (∀ g : m ⟶ c, g = 0) → IsZero c) (c : C) :
    ∃ (n : ℕ) (a : Fin n → (c ⟶ m)) (b : Fin n → (m ⟶ c)), ∑ i, a i ≫ b i = 𝟙 c := by
  obtain ⟨aC, haC⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst haC
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  have : Projective m := projective_of_isSemisimple_of_isLocallyFinite k m
  have : Module.Finite k (m ⟶ c) := IsLocallyFinite.finite_hom (k := k) m c
  obtain ⟨n, q, hq⟩ := exists_epi_of_projective_detecting k hm c
  have : Projective c := projective_of_isSemisimple_of_isLocallyFinite k c
  refine ⟨n, fun i => Projective.factorThru (𝟙 c) q ≫ biproduct.π _ i,
    fun i => biproduct.ι (fun _ : Fin n => m) i ≫ q, ?_⟩
  simp only [Category.assoc]
  rw [← Preadditive.comp_sum]
  simp only [← Category.assoc]
  rw [← Preadditive.sum_comp, biproduct.total, Category.id_comp, Projective.factorThru_comp]

/-- Linear functors between multifusion categories are right exact. -/
theorem isRightExactLinear_of_isMultifusion (H : C ⥤ P) [H.Additive] [H.Linear k] :
    IsRightExactLinear k H :=
  ⟨‹_›, ‹_›, preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k H⟩

theorem isRightExactBilinear_squareFunctor (L : C ⥤ P) [L.Additive] [L.Linear k] (R : N ⥤ P)
    [R.Additive] [R.Linear k] : IsRightExactBilinear k (squareFunctor L R) := by
  have : MonoidalPreadditive P := IsMultitensor.monoidalPreadditiveB (k := k)
  have : MonoidalLinear k P := IsMultitensor.monoidalLinear
  exact ⟨fun c => isRightExactLinear_of_isMultifusion (R ⋙ tensorLeft (L.obj c)),
    fun n => isRightExactLinear_of_isMultifusion (L ⋙ tensorRight (R.obj n))⟩

theorem isRightExactBilinear_rightActionThrough (F : B ⥤ C) [F.Monoidal] [F.Additive]
    [F.Linear k] : letI := rightActionThrough F
      IsRightExactBilinear k (MonoidalRightAction.curriedAction B C) := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB (k := k)
  have : MonoidalLinear k C := IsMultitensor.monoidalLinear
  exact ⟨fun b => isRightExactLinear_of_isMultifusion (tensorRight (F.obj b)),
    fun c => isRightExactLinear_of_isMultifusion (F ⋙ tensorLeft c)⟩

theorem isRightExactBilinear_leftActionThrough (G : B ⥤ N) [G.Monoidal] [G.Additive]
    [G.Linear k] : letI := leftActionThrough G
      IsRightExactBilinear k (MonoidalLeftAction.curriedAction B N) := by
  have : MonoidalPreadditive N := IsMultitensor.monoidalPreadditiveB (k := k)
  have : MonoidalLinear k N := IsMultitensor.monoidalLinear
  exact ⟨fun b => isRightExactLinear_of_isMultifusion (tensorLeft (G.obj b)),
    fun c => isRightExactLinear_of_isMultifusion (G ⋙ tensorRight c)⟩

variable {F : B ⥤ C} [F.Monoidal] [F.Additive] [F.Linear k] {G : B ⥤ N} [G.Monoidal] [G.Additive]
  [G.Linear k] {L : C ⥤ P} [L.Monoidal] [L.Additive] [L.Linear k] {R : N ⥤ P} [R.Monoidal]
  [R.Additive] [R.Linear k]

attribute [local instance] Functor.Monoidal.mapExactPairing

private theorem isRelativeDeligneProduct_squareBalanced (θ : F ⋙ L ≅ G ⋙ R)
    [NatTrans.IsMonoidal θ.hom]
    (h₁ : ∀ p : P, ∃ (c : C) (n : N), Nonempty (Retract p (L.obj c ⊗ R.obj n)))
    (h₂ : ∀ {S : N ⥤ B} (A : G ⊣ S) (c : C) (n : N), Function.Bijective
      fun φ : c ⟶ F.obj (S.obj n) => L.map φ ≫ θ.hom.app (S.obj n) ≫ R.map (A.counit.app n)) :
    letI := rightActionThrough F; letI := leftActionThrough G
    IsRelativeDeligneProduct k (squareBalanced θ (isRightExactBilinear_squareFunctor L R)) := by
  let _ := rightActionThrough F
  let _ := leftActionThrough G
  have : MonoidalPreadditive P := IsMultitensor.monoidalPreadditiveB (k := k)
  obtain ⟨rC⟩ := IsMultitensor.rigid k (C := C)
  obtain ⟨rN⟩ := IsMultitensor.rigid k (C := N)
  obtain ⟨m, hm⟩ := exists_detecting_isZero k C
  obtain ⟨n, hn⟩ := exists_detecting_isZero k N
  have hP (p : P) (hp : ∀ g : L.obj m ⊗ R.obj n ⟶ p, g = 0) : IsZero p := by
    obtain ⟨c, d, ⟨r⟩⟩ := h₁ p
    obtain ⟨s, a, b, hab⟩ := exists_sum_through k hm c
    obtain ⟨t, a', b', hab'⟩ := exists_sum_through k hn d
    refine (IsZero.iff_id_eq_zero _).2 ?_
    have h : 𝟙 (L.obj c ⊗ R.obj d) = ∑ i, ∑ j, (L.map (a i) ⊗ₘ R.map (a' j)) ≫
        (L.map (b i) ⊗ₘ R.map (b' j)) := by
      simp only [tensorHom_comp_tensorHom, ← Functor.map_comp]
      simp only [← tensor_sum, ← sum_tensor, ← Functor.map_sum, hab, hab']
      simp
    rw [← r.retract, ← Category.id_comp r.r, h]
    simp only [Preadditive.sum_comp, Category.assoc, hp, comp_zero,
      Finset.sum_const_zero]
  have : HasFiniteColimits N := by
    obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := N)
    subst ha
    infer_instance
  have hG := (isRightExactLinear_of_isMultifusion G).isLeftAdjoint
    (IsLocallyFinite.finite_hom (k := k))
  let A := Adjunction.ofIsLeftAdjoint G
  let e : InternalHom B n n :=
    { obj := G.rightAdjoint.obj (n ⊗ nᘁ)
      homEquiv := fun b => (tensorRightHomEquiv (G.obj b) n nᘁ n).trans (A.homEquiv b (n ⊗ nᘁ))
      homEquiv_naturality := fun f g => by
        refine (congrArg (A.homEquiv _ _) ?_).trans (A.homEquiv_naturality_left f _)
        exact ((Equiv.symm_apply_eq _).1 ((tensorRightHomEquiv_symm_naturality (G.map f) _).trans
          (congrArg (_ ≫ ·) (Equiv.symm_apply_apply _ g)))).symm }
  have he : e.ev = (tensorRightHomEquiv _ n nᘁ n).symm (A.counit.app (n ⊗ nᘁ)) :=
    congrArg (tensorRightHomEquiv _ n nᘁ n).symm ((A.homEquiv_counit _ _ _).trans (by simp))
  refine isRelativeDeligneProduct_of_projective_generators (IsMultitensor.rigid k)
    (isRightExactBilinear_rightActionThrough F) (isRightExactBilinear_leftActionThrough G) _
    (projective_of_isSemisimple_of_isLocallyFinite k m) hm
    (projective_of_isSemisimple_of_isLocallyFinite k n) hn
    (projective_of_isSemisimple_of_isLocallyFinite k _) hP e ?_
  let E (y : L.obj (mᘁ ⊗ m) ⟶ R.obj (n ⊗ nᘁ)) : L.obj m ⊗ R.obj n ⟶ L.obj m ⊗ R.obj n :=
    (tensorRightHomEquiv _ _ (R.obj nᘁ) _).symm
      (tensorLeftHomEquiv _ _ (L.obj mᘁ) _ (μ L _ _ ≫ y ≫ δ R _ _) ≫ (α_ _ _ _).inv)
  have hE : Function.Bijective E := by
    refine (Equiv.bijective _).comp (.comp (g := (· ≫ (α_ _ _ _).inv))
      (α_ _ _ _).symm.homToEquiv.bijective ((Equiv.bijective _).comp ?_))
    exact (Iso.homCongr (Functor.Monoidal.μIso L _ _).symm
      (Functor.Monoidal.μIso R n nᘁ).symm).bijective
  refine (Function.Bijective.of_comp_iff _ (tensorLeftHomEquiv m m mᘁ (F.obj e.obj)).bijective).1 ?_
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mp (hE.comp (h₂ A (mᘁ ⊗ m) (n ⊗ nᘁ)))
  have h := squareBalancing_dual θ (c := m) (c' := m) (d := mᘁ) (n := n) (m := nᘁ) (n' := n) φ
    (A.counit.app (n ⊗ nᘁ))
  refine Eq.trans ?_ (h.symm.trans (congrArg (fun t => _ ≫ _ ≫ L.obj m ◁ R.map t) he.symm))
  exact congrArg (fun t => (tensorRightHomEquiv _ _ (R.obj nᘁ) _).symm
    (tensorLeftHomEquiv _ _ (L.obj mᘁ) _ t ≫ (α_ _ _ _).inv)) (by simp only [Category.assoc]; rfl)

/-- **When a square of multifusion categories is a relative Deligne product.**  The functor
`(c, n) ↦ L c ⊗ R n` is the relative Deligne tensor product over `B` if and only if every object is
a retract of some `L c ⊗ R n` and the morphisms from `L c` to `R n` are those from `c` to
`F (S n)`, for the right adjoint `S` of `G`. -/
theorem isRelativeDeligneProduct_squareBalanced_iff (θ : F ⋙ L ≅ G ⋙ R)
    [NatTrans.IsMonoidal θ.hom] :
    (letI := rightActionThrough F; letI := leftActionThrough G
      IsRelativeDeligneProduct k (squareBalanced θ (isRightExactBilinear_squareFunctor L R))) ↔
      (∀ p : P, ∃ (c : C) (n : N), Nonempty (Retract p (L.obj c ⊗ R.obj n))) ∧
      ∀ {S : N ⥤ B} (A : G ⊣ S) (c : C) (n : N), Function.Bijective
        fun φ : c ⟶ F.obj (S.obj n) => L.map φ ≫ θ.hom.app (S.obj n) ≫ R.map (A.counit.app n) := by
  refine ⟨fun h => ⟨fun p => ?_, fun {S} A c n => ?_⟩,
    fun h => isRelativeDeligneProduct_squareBalanced θ h.1 h.2⟩
  · let _ := rightActionThrough F
    let _ := leftActionThrough G
    obtain ⟨c, n, π, hπ⟩ := h.exists_epi_obj (IsMultitensor.rigid k)
      (isRightExactBilinear_rightActionThrough F) (isRightExactBilinear_leftActionThrough G) p
    have : Projective p := projective_of_isSemisimple_of_isLocallyFinite k p
    exact ⟨c, n, ⟨⟨_, π, this.factors (𝟙 p) π |>.choose_spec⟩⟩⟩
  · let _ := rightActionThrough F
    let _ := leftActionThrough G
    let e : InternalHom B (𝟙_ N) n :=
      { obj := S.obj n
        homEquiv := fun b => (ρ_ (G.obj b)).homFromEquiv.trans (A.homEquiv b n)
        homEquiv_naturality := fun f g => by
          refine (congrArg (A.homEquiv _ _) ?_).trans (A.homEquiv_naturality_left f _)
          exact (rightUnitor_inv_naturality_assoc (G.map f) g).symm }
    have he : e.ev = (ρ_ _).hom ≫ A.counit.app n :=
      congrArg ((ρ_ _).hom ≫ ·) ((A.homEquiv_counit _ _ _).trans (by simp))
    have hb := h.bijective_homMap (IsMultitensor.rigid k)
      (isRightExactBilinear_rightActionThrough F) (isRightExactBilinear_leftActionThrough G)
      c (𝟙_ C) e
    let a : L.obj c ⊗ R.obj (𝟙_ N) ≅ L.obj c :=
      whiskerLeftIso _ (Functor.Monoidal.εIso R).symm ≪≫ ρ_ _
    let a' : R.obj n ≅ L.obj (𝟙_ C) ⊗ R.obj n :=
      (λ_ _).symm ≪≫ whiskerRightIso (Functor.Monoidal.εIso L) _
    refine (Function.Bijective.of_comp_iff' (a.symm.homCongr a').bijective _).1 ?_
    refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
      (hb.comp (λ_ (F.obj (S.obj n))).symm.homToEquiv.bijective)
    refine (congrArg (fun t => _ ≫ _ ≫ L.obj (𝟙_ C) ◁ R.map t) he).trans
      ((squareBalancing_unit θ φ (A.counit.app n)).trans ?_)
    simp [a, a']

end Universal

end TensorCat
