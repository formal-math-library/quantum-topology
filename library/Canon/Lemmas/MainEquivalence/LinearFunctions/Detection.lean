import Canon.Lemmas.MainEquivalence.LinearFunctions.Polynomials

/-!
# Symmetric algebras are detected locally

Products of linear functions are compatible with monoidal functors.  So functions are the symmetric
algebra of an object when they are so after functors that detect isomorphisms, for example after
inverse images to the charts of a stack.

See more: Lurie, *Higher algebra*, Section 3.1.3.

## Main results

* `MainEquivalence.functionPower_comp`, `MainEquivalence.app_comp_functionPower`,
  `MainEquivalence.map_tensorPowIso_comp_functionPower`: products of linear functions and functors.
* `MainEquivalence.isSymmetricAlgebra_of_detect`: symmetric algebras are detected locally.
-/

open CategoryTheory MonoidalCategory Limits BraidRep SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace MainEquivalence

section Powers

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [MonoidalCategory C]
  [MonoidalCategory D] [MonoidalCategory E] {F F' : C ⥤ D} [F.Monoidal] [F'.Monoidal] {N : C}

/-- Products of linear functions after a functor. -/
theorem functionPower_comp (α : F.obj N ⟶ 𝟙_ D) (G : D ⥤ E) [G.Monoidal] (m : ℕ) :
    functionPower (F ⋙ G) (G.map α ≫ η G) m = G.map (functionPower F α m) ≫ η G := by
  have h : G.map (λ_ (𝟙_ D)).hom ≫ η G = δ G _ _ ≫ (η G ⊗ₘ η G) ≫ (λ_ (𝟙_ E)).hom := by
    rw [← left_unitality_hom]
    simp [tensorHom_def]
  have key {Z : C} (f : F.obj Z ⟶ 𝟙_ D) :
      δ (F ⋙ G) N Z ≫ (G.map α ≫ η G ⊗ₘ G.map f ≫ η G) ≫ (λ_ (𝟙_ E)).hom =
        G.map (δ F N Z ≫ (α ⊗ₘ f) ≫ (λ_ (𝟙_ D)).hom) ≫ η G := by
    rw [← tensorHom_comp_tensorHom]
    simp only [Functor.map_comp, Category.assoc, h, comp_δ]
    rw [δ_natural_assoc]
  induction m with
  | zero => simp [functionPower, tensorPowIso, tensorPowMap, tensorPowUnitIso]
  | succ m ih =>
    rw [functionPower_succ, ih, functionPower_succ]
    exact key _

/-- Products of linear functions for isomorphic functors. -/
theorem app_comp_functionPower (e : F' ⟶ F) [NatTrans.IsMonoidal e] (α : F.obj N ⟶ 𝟙_ D) (m : ℕ) :
    functionPower F' (e.app N ≫ α) m = e.app _ ≫ functionPower F α m := by
  have key {Z : C} (f : F.obj Z ⟶ 𝟙_ D) :
      δ F' N Z ≫ (e.app N ≫ α ⊗ₘ e.app Z ≫ f) ≫ (λ_ (𝟙_ D)).hom =
        e.app (N ⊗ Z) ≫ δ F N Z ≫ (α ⊗ₘ f) ≫ (λ_ (𝟙_ D)).hom := by
    have h : μ F' N Z ≫ e.app (N ⊗ Z) = (e.app N ⊗ₘ e.app Z) ≫ μ F N Z :=
      NatTrans.IsMonoidal.tensor N Z
    rw [← tensorHom_comp_tensorHom, ← cancel_epi (μ F' N Z), reassoc_of% h]
    simp
  induction m with
  | zero =>
    have h₁ : ε F' ≫ e.app _ = ε F := NatTrans.IsMonoidal.unit
    have h₂ : e.app _ ≫ η F = η F' := by
      rw [← cancel_epi (ε F'), reassoc_of% h₁]
      simp
    simpa [functionPower, tensorPowIso, tensorPowMap, tensorPowUnitIso] using h₂.symm
  | succ m ih =>
    rw [functionPower_succ, ih, functionPower_succ]
    exact key _

/-- Products of linear functions on the values of a functor. -/
theorem map_tensorPowIso_comp_functionPower {G : D ⥤ E} [G.Monoidal] (α : G.obj (F.obj N) ⟶ 𝟙_ E)
    (m : ℕ) : G.map (tensorPowIso F N m).hom ≫ functionPower (F ⋙ G) α m = functionPower G α m := by
  have key {Z : C} {Z' : D} (z : Z' ⟶ F.obj Z) (f : G.obj (F.obj Z) ⟶ 𝟙_ E) :
      G.map (F.obj N ◁ z ≫ μ F N Z) ≫ δ (F ⋙ G) N Z ≫ (α ⊗ₘ f) ≫ (λ_ (𝟙_ E)).hom =
        δ G (F.obj N) Z' ≫ (α ⊗ₘ G.map z ≫ f) ≫ (λ_ (𝟙_ E)).hom := by
    rw [← Category.id_comp α, ← tensorHom_comp_tensorHom, id_tensorHom, Category.id_comp]
    simp
  induction m with
  | zero => simp [functionPower, tensorPowIso, tensorPowMap, tensorPowUnitIso]
  | succ m ih =>
    rw [functionPower_succ, functionPower_succ, ← ih]
    exact key _ _

end Powers

universe v v' u u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C]
  [IsIdempotentComplete C] [HasColimitsOfShape (Discrete ℕ) C] {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D] [SymmetricCategory D] {F : C ⥤ D} [F.Braided] {N b : C} {α : F.obj N ⟶ 𝟙_ D}
  {β : F.obj b ⟶ 𝟙_ D}

/-- **Symmetric algebras are detected locally.** -/
theorem isSymmetricAlgebra_of_detect (hn : ∀ n : ℕ, n ≠ 0 → ∀ X : C, IsIso (n • 𝟙 X))
    (hβ : ∀ M, Function.Bijective fun φ : M ⟶ b => F.map φ ≫ β) {K : Type*} {U V : K → Type*}
    [∀ s, Category* (U s)] [∀ s, MonoidalCategory (U s)] [∀ s, SymmetricCategory (U s)]
    [∀ s, Category* (V s)] [∀ s, MonoidalCategory (V s)] [∀ s, SymmetricCategory (V s)]
    {J : ∀ s, C ⥤ U s} [∀ s, (J s).Braided] [∀ s, PreservesColimitsOfShape (Discrete ℕ) (J s)]
    {H : ∀ s, D ⥤ V s} [∀ s, (H s).Braided] {F' : ∀ s, U s ⥤ V s} [∀ s, (F' s).Braided]
    (e : ∀ s, F ⋙ H s ≅ J s ⋙ F' s) [∀ s, NatTrans.IsMonoidal (e s).hom]
    (hJ : ∀ {X Y : C} (f : X ⟶ Y), (∀ s, IsIso ((J s).map f)) → IsIso f)
    (hβ' : ∀ s M, Function.Bijective fun φ : M ⟶ (J s).obj b =>
      (F' s).map φ ≫ (e s).inv.app b ≫ (H s).map β ≫ η (H s))
    (h : ∀ s, IsSymmetricAlgebra (F' s) ((e s).inv.app N ≫ (H s).map α ≫ η (H s))
      ((e s).inv.app b ≫ (H s).map β ≫ η (H s))) : IsSymmetricAlgebra F α β := by
  obtain ⟨w, hw, hinv⟩ := exists_lift_functionPower α hβ
  refine ⟨w, hw, hinv, fun X f hf => ?_⟩
  let a (m : ℕ) : ArrowAction (𝟭 C) (tensorPow N m) (Equiv.Perm (Fin m)) :=
    precompAction (fun σ => (permPow N m σ⁻¹).hom) fun σ τ => by
      rw [mul_inv_rev, map_mul]
      rfl
  have hu (m : ℕ) : (𝟭 C).IsUniversalArrowTo (𝟙 (tensorPow N m)) := fun X =>
    ⟨fun φ ψ h => by simpa using h, fun φ => ⟨φ, by simp⟩⟩
  have hmove (m : ℕ) (σ) : (a m).move (hu m) σ = (permPow N m σ⁻¹).hom := by
    simpa [a, precompAction] using (a m).comp_move (hu m) σ
  refine existsUnique_of_strata a hu (fun m => hn _ Fintype.card_ne_zero _) (w := w)
    (fun m σ => hinv m σ⁻¹) J hJ (fun s Z ψ hψ => ?_) f fun m σ => hf m σ⁻¹
  obtain ⟨w', hw', -, h'⟩ := h s
  have hww' (m : ℕ) : w' m = (tensorPowIso (J s) N m).hom ≫ (J s).map (w m) := (hβ' s _).1 (by
    simp only
    rw [hw', ← map_tensorPowIso_comp_functionPower, Functor.map_comp, Category.assoc]
    refine congrArg ((F' s).map (tensorPowIso (J s) N m).hom ≫ ·) ?_
    refine (app_comp_functionPower (e s).inv ((H s).map α ≫ η (H s)) m).trans ?_
    rw [functionPower_comp, ← hw, Functor.map_comp, Category.assoc]
    exact ((e s).inv.naturality_assoc (w m) _).symm)
  obtain ⟨φ, hφ, hφ'⟩ := h' (fun m => (tensorPowIso (J s) N m).hom ≫ ψ m) fun m σ => by
    have h₁ := hψ m σ⁻¹
    rw [hmove, inv_inv] at h₁
    rw [← Category.assoc, permPow_comp_tensorPowIso, Category.assoc, h₁]
  refine ⟨φ, fun m ω hω => ?_, fun φ' h₁ => hφ' _ fun m => ?_⟩
  · have h₁ : ω = w m := by simpa using hω
    have h₂ := hφ m
    rw [hww', Category.assoc] at h₂
    rw [h₁]
    exact (cancel_epi _).1 h₂
  · rw [hww', Category.assoc, h₁ m (w m) (by simp)]

end MainEquivalence

end
