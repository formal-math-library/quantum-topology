import Canon.Lemmas.CategoryTheory.Monoidal.TensorExchange
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.MainEquivalence.LinearFunctions.Detection

/-!
# Pairings as sums of products

A pairing of two objects `A` and `A'` of a symmetric monoidal category is a function on the pair
`(A, A')`, for the tensor product as a functor of pairs.  Products of perfect pairings are perfect.
So if the identity of an object `U` with a dual `U'` is a sum of maps through products of powers of
`A` and `B`, then the pairing of `U` is a sum of products of powers of the pairings of `A` and `B`.

## Main definitions

* `MainEquivalence.functionProduct`: products of two functions.
* `MainEquivalence.IsPerfectPairing`: perfect pairings.
* `MainEquivalence.pairComparison`: products of values, as values at a product.

## Main results

* `MainEquivalence.IsPerfectPairing.functionPower`: powers of perfect pairings.
* `MainEquivalence.app_comp_mem_closure`: pairings are sums of products.
-/

open CategoryTheory MonoidalCategory BraidRep
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace MainEquivalence

section Products

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [MonoidalCategory C]
  [MonoidalCategory D] [MonoidalCategory E] {F F' : C ⥤ D} [F.Monoidal] [F'.Monoidal] {M N : C}

/-- The product of two functions. -/
def functionProduct (F : C ⥤ D) [F.Monoidal] (α : F.obj M ⟶ 𝟙_ D) (β : F.obj N ⟶ 𝟙_ D) :
    F.obj (M ⊗ N) ⟶ 𝟙_ D :=
  δ F M N ≫ (α ⊗ₘ β) ≫ (λ_ _).hom

/-- Products of functions after a functor. -/
theorem functionProduct_comp (α : F.obj M ⟶ 𝟙_ D) (β : F.obj N ⟶ 𝟙_ D) (G : D ⥤ E) [G.Monoidal] :
    functionProduct (F ⋙ G) (G.map α ≫ η G) (G.map β ≫ η G) =
      G.map (functionProduct F α β) ≫ η G := by
  have h : G.map (λ_ (𝟙_ D)).hom ≫ η G = δ G _ _ ≫ (η G ⊗ₘ η G) ≫ (λ_ (𝟙_ E)).hom := by
    rw [← left_unitality_hom]
    simp [tensorHom_def]
  rw [functionProduct, functionProduct, ← tensorHom_comp_tensorHom]
  simp only [Functor.map_comp, Category.assoc, h, comp_δ]
  rw [δ_natural_assoc]

/-- Products of functions for isomorphic functors. -/
theorem app_comp_functionProduct (e : F' ⟶ F) [NatTrans.IsMonoidal e] (α : F.obj M ⟶ 𝟙_ D)
    (β : F.obj N ⟶ 𝟙_ D) :
    functionProduct F' (e.app M ≫ α) (e.app N ≫ β) = e.app _ ≫ functionProduct F α β := by
  rw [functionProduct, functionProduct, ← tensorHom_comp_tensorHom,
    reassoc_of% NatTrans.IsMonoidal.app_tensor_comp_δ e, Category.assoc]

end Products

section Pairs

variable {C : Type*} [Category* C] [MonoidalCategory C] {Z Z' : C × C}

/-- The pairing `q` is **perfect**: it is the evaluation of an exact pairing. -/
def IsPerfectPairing (q : Z.1 ⊗ Z.2 ⟶ 𝟙_ C) : Prop :=
  ∃ P : ExactPairing Z.2 Z.1, P.evaluation' = q

/-- All pairings with the first factor come from a perfect one. -/
theorem IsPerfectPairing.exists_whiskerLeft_comp {q : Z.1 ⊗ Z.2 ⟶ 𝟙_ C} (h : IsPerfectPairing q)
    {Y : C} (r : Z.1 ⊗ Y ⟶ 𝟙_ C) : ∃ a : Y ⟶ Z.2, Z.1 ◁ a ≫ q = r := by
  obtain ⟨P, rfl⟩ := h
  refine ⟨tensorLeftHomEquiv Y Z.2 Z.1 (𝟙_ C) r ≫ (ρ_ _).hom, ?_⟩
  refine Eq.trans ?_ ((tensorLeftHomEquiv Y Z.2 Z.1 (𝟙_ C)).symm_apply_apply r)
  generalize tensorLeftHomEquiv Y Z.2 Z.1 (𝟙_ C) r = s
  change _ = Z.1 ◁ s ≫ (α_ _ _ _).inv ≫ P.evaluation' ▷ _ ≫ (λ_ _).hom
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, unitors_equal, rightUnitor_naturality]
  simp

variable [SymmetricCategory C]

/-- **Products of perfect pairings** are perfect. -/
theorem IsPerfectPairing.functionProduct {q : (tensor C).obj Z ⟶ 𝟙_ C}
    {r : (tensor C).obj Z' ⟶ 𝟙_ C} (hq : IsPerfectPairing q) (hr : IsPerfectPairing r) :
    IsPerfectPairing (Z := Z ⊗ Z') (functionProduct (tensor C) q r) := by
  obtain ⟨P, rfl⟩ := hq
  obtain ⟨Q, rfl⟩ := hr
  let _ : ExactPairing (Z.2, Z'.2) (Z.1, Z'.1) :=
    { coevaluation' := (P.coevaluation', Q.coevaluation')
      evaluation' := (P.evaluation', Q.evaluation')
      coevaluation_evaluation' := Prod.ext P.coevaluation_evaluation' Q.coevaluation_evaluation'
      evaluation_coevaluation' := Prod.ext P.evaluation_coevaluation' Q.evaluation_coevaluation' }
  refine ⟨Functor.Monoidal.mapExactPairing (tensor C) (Z.2, Z'.2) (Z.1, Z'.1), ?_⟩
  change tensorμ _ _ _ _ ≫ _ = tensorδ _ _ _ _ ≫ _
  rw [← tensorδ_swap_eq_tensorμ]
  rfl

/-- **Powers of perfect pairings** are perfect. -/
theorem IsPerfectPairing.functionPower {q : (tensor C).obj Z ⟶ 𝟙_ C} (hq : IsPerfectPairing q) :
    ∀ j, IsPerfectPairing (Z := tensorPow Z j) (functionPower (tensor C) q j)
  | 0 => by
    refine ⟨exactPairingUnit, ?_⟩
    change (ρ_ (𝟙_ C)).hom = _
    simp [MainEquivalence.functionPower, tensorPowIso, tensorPowMap, tensorPowUnitIso,
      unitors_equal]
  | j + 1 => by
    rw [functionPower_succ]
    exact hq.functionProduct (hq.functionPower j)

end Pairs

/-- The first component of a power of a pair. -/
theorem tensorPow_fst {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] (Z : C × D) : ∀ j, (tensorPow Z j).1 = tensorPow Z.1 j
  | 0 => rfl
  | j + 1 => congrArg (Z.1 ⊗ ·) (tensorPow_fst Z j)

section Comparison

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [MonoidalCategory C]
  [MonoidalCategory D] [MonoidalCategory E] [BraidedCategory C] [BraidedCategory D]
  [BraidedCategory E] {A A' : C ⥤ D} {P : D ⥤ E} {G : C ⥤ E}

/-- Products of values of two functors, as values at a product. -/
def pairComparison [P.Monoidal] [G.Monoidal] (e : A ⋙ P ⟶ G) (e' : A' ⋙ P ⟶ G) :
    (A.prod A' ⋙ tensor D) ⋙ P ⟶ tensor C ⋙ G where
  app U := δ P (A.obj U.1) (A'.obj U.2) ≫ (e.app U.1 ⊗ₘ e'.app U.2) ≫ μ G U.1 U.2
  naturality U V f := by
    have h₁ := e.naturality f.1
    have h₂ := e'.naturality f.2
    dsimp at h₁ h₂ ⊢
    rw [← δ_natural_assoc, tensorHom_comp_tensorHom_assoc, h₁, h₂, ← tensorHom_comp_tensorHom_assoc]
    simp

instance [A.Monoidal] [A'.Monoidal] [P.Braided] [G.Braided] (e : A ⋙ P ⟶ G) (e' : A' ⋙ P ⟶ G)
    [NatTrans.IsMonoidal e] [NatTrans.IsMonoidal e'] :
    NatTrans.IsMonoidal (pairComparison e e') where
  unit := by
    have h₁ : (ε P ≫ P.map (ε A)) ≫ e.app _ = ε G := NatTrans.IsMonoidal.unit (τ := e)
    have h₂ : (ε P ≫ P.map (ε A')) ≫ e'.app _ = ε G := NatTrans.IsMonoidal.unit (τ := e')
    have h : ε P ≫ P.map (λ_ (𝟙_ D)).inv ≫ δ P _ _ = (λ_ (𝟙_ E)).inv ≫ (ε P ⊗ₘ ε P) := by
      rw [← left_unitality_inv, tensorHom_def']
      simp
    have h' : ε G ≫ G.map (λ_ (𝟙_ C)).inv = (λ_ (𝟙_ E)).inv ≫ (ε G ⊗ₘ ε G) ≫ μ G _ _ := by
      rw [← left_unitality_inv, tensorHom_def']
      simp
    change (ε P ≫ P.map ((λ_ (𝟙_ D)).inv ≫ (ε A ⊗ₘ ε A'))) ≫ δ P _ _ ≫ (e.app _ ⊗ₘ e'.app _) ≫
      μ G _ _ = ε G ≫ G.map (λ_ (𝟙_ C)).inv
    rw [P.map_comp, Category.assoc, Category.assoc, ← δ_natural_assoc, reassoc_of% h,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, h₁, h₂, h']
  tensor X Y := by
    have h₁ (X Y) : (μ P _ _ ≫ P.map (μ A X Y)) ≫ e.app _ = (e.app X ⊗ₘ e.app Y) ≫ μ G X Y :=
      NatTrans.IsMonoidal.tensor (τ := e) X Y
    have h₂ (X Y) : (μ P _ _ ≫ P.map (μ A' X Y)) ≫ e'.app _ = (e'.app X ⊗ₘ e'.app Y) ≫ μ G X Y :=
      NatTrans.IsMonoidal.tensor (τ := e') X Y
    change (μ P _ _ ≫ P.map (tensorμ _ _ _ _ ≫ (μ A X.1 Y.1 ⊗ₘ μ A' X.2 Y.2))) ≫ δ P _ _ ≫
      (e.app _ ⊗ₘ e'.app _) ≫ μ G _ _ = ((δ P _ _ ≫ (e.app _ ⊗ₘ e'.app _) ≫ μ G _ _) ⊗ₘ
        (δ P _ _ ≫ (e.app _ ⊗ₘ e'.app _) ≫ μ G _ _)) ≫ μ G _ _ ≫ G.map (tensorμ _ _ _ _)
    rw [← cancel_epi (μ P (A.obj X.1) (A'.obj X.2) ⊗ₘ μ P (A.obj Y.1) (A'.obj Y.2)), P.map_comp,
      Category.assoc, Category.assoc, ← tensorμ_comp_μ_tensorHom_μ_comp_μ_assoc,
      ← μ_natural_assoc, Functor.Monoidal.μ_δ_assoc, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, h₁, h₂, tensorHom_comp_tensorHom_assoc,
      Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ_assoc, ← tensorHom_comp_tensorHom_assoc,
      ← tensorHom_comp_tensorHom_assoc, ← tensorμ_natural_assoc, tensorμ_comp_μ_tensorHom_μ_comp_μ]

end Comparison

section Closure

variable {C D : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C]
  [Category* D] [MonoidalCategory D] [Preadditive D] {F : C × C ⥤ D} [F.Monoidal] {G : C ⥤ D}
  [G.Monoidal]

/-- **Pairings are sums of products** of powers of the pairings of `A` and `B`, if the object is a
summand of a sum of products of powers of `A` and `B`. -/
theorem app_comp_mem_closure (ξ : F ⟶ tensor C ⋙ G) [NatTrans.IsMonoidal ξ] {U U' A A' B B' : C}
    [ExactPairing U' U] [ExactPairing A' A] [ExactPairing B' B]
    (hF : ∀ f f' : U ⟶ U, F.map ((f + f', 𝟙 U') : (U, U') ⟶ (U, U')) =
      F.map (f, 𝟙 U') + F.map (f', 𝟙 U'))
    (hU : 𝟙 U ∈ AddSubgroup.closure {f | ∃ (j e : ℕ) (g : U ⟶ tensorPow A j ⊗ tensorPow B e)
      (h : tensorPow A j ⊗ tensorPow B e ⟶ U), f = g ≫ h}) :
    ξ.app (U, U') ≫ G.map (ε_ U' U) ≫ η G ∈ AddSubgroup.closure {f | ∃ (j e : ℕ)
      (κ : ((U, U') : C × C) ⟶ tensorPow ((A, A') : C × C) j ⊗ tensorPow ((B, B') : C × C) e),
        f = F.map κ ≫ functionProduct F
          (functionPower F (ξ.app (A, A') ≫ G.map (ε_ A' A) ≫ η G) j)
          (functionPower F (ξ.app (B, B') ≫ G.map (ε_ B' B) ≫ η G) e)} := by
  let Φ : (U ⟶ U) →+ (F.obj (U, U') ⟶ 𝟙_ D) := AddMonoidHom.mk'
    (fun f => F.map ((f, 𝟙 U') : (U, U') ⟶ (U, U')) ≫ ξ.app (U, U') ≫ G.map (ε_ U' U) ≫ η G)
      fun f f' => by rw [hF, Preadditive.add_comp]
  have hΦ : Φ (𝟙 U) = ξ.app (U, U') ≫ G.map (ε_ U' U) ≫ η G :=
    (congrArg (· ≫ _) (F.map_id (U, U'))).trans (Category.id_comp _)
  have := AddSubgroup.mem_map_of_mem Φ hU
  rw [AddMonoidHom.map_closure, hΦ] at this
  refine AddSubgroup.closure_mono ?_ this
  rintro _ ⟨_, ⟨j, e, g, h, rfl⟩, rfl⟩
  let qA := functionPower (N := ((A, A') : C × C)) (tensor C) (ε_ A' A) j
  let qB := functionPower (N := ((B, B') : C × C)) (tensor C) (ε_ B' B) e
  have hq : IsPerfectPairing (functionProduct (tensor C) qA qB) :=
    (IsPerfectPairing.functionPower (Z := (A, A')) ⟨_, rfl⟩ j).functionProduct
      (IsPerfectPairing.functionPower (Z := (B, B')) ⟨_, rfl⟩ e)
  have hZ : tensorPow A j ⊗ tensorPow B e =
      (tensorPow ((A, A') : C × C) j ⊗ tensorPow ((B, B') : C × C) e).1 :=
    (congrArg₂ (· ⊗ ·) (tensorPow_fst (A, A') j) (tensorPow_fst (B, B') e)).symm
  obtain ⟨a, ha : (tensorPow ((A, A') : C × C) j ⊗ tensorPow ((B, B') : C × C) e).1 ◁ a ≫
    functionProduct (tensor C) qA qB = _⟩ :=
      hq.exists_whiskerLeft_comp ((eqToHom hZ.symm ≫ h) ▷ U' ≫ ε_ U' U)
  refine ⟨j, e, (g ≫ eqToHom hZ, a), ?_⟩
  have hA : functionPower (tensor C ⋙ G) (G.map (ε_ A' A) ≫ η G) j = G.map qA ≫ η G :=
    functionPower_comp (F := tensor C) (N := (A, A')) (ε_ A' A) G j
  have hB : functionPower (tensor C ⋙ G) (G.map (ε_ B' B) ≫ η G) e = G.map qB ≫ η G :=
    functionPower_comp (F := tensor C) (N := (B, B')) (ε_ B' B) G e
  rw [app_comp_functionPower, app_comp_functionPower, app_comp_functionProduct, hA, hB,
    functionProduct_comp, ξ.naturality_assoc]
  refine (ξ.naturality_assoc _ _).trans (congrArg (_ ≫ ·) ?_)
  change G.map ((g ≫ h) ⊗ₘ 𝟙 U') ≫ _ = G.map ((g ≫ eqToHom hZ) ⊗ₘ a) ≫ _
  rw [← G.map_comp_assoc, ← G.map_comp_assoc, tensorHom_def (g ≫ eqToHom hZ), Category.assoc, ha,
    ← comp_whiskerRight_assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    tensorHom_id]

end Closure

end MainEquivalence

end
