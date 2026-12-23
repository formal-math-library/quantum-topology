import Canon.Other.Proofs.Category.Semisimple
import Canon.Other.Proofs.Lemmas.Algebra.Separable.DivisionAlgebra
import Canon.Other.Proofs.Lemmas.Category.Semisimple
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Lifting natural transformations out of a semisimple category over a perfect field

Over a perfect field the endomorphisms of a simple object form a separable algebra, and averaging
over a separability tensor makes a chosen lift at each simple object natural. So natural
transformations of linear functors out of a semisimple category lift along pointwise epimorphisms
whenever the values of the source are projective.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.6.
-/

open CategoryTheory Limits
open scoped TensorProduct

namespace Canon

universe w v₁ v₂ u₁ u₂

variable {k : Type w} [Field k] [PerfectField k]
  {E : Type u₁} [Category.{v₁} E] [Abelian E] [Linear k E]
  [∀ X Y : E, Module.Finite k (X ⟶ Y)]
  {A : Type u₂} [Category.{v₂} A] [Abelian A] [Linear k A]
  {G H H' : E ⥤ A} [G.Additive] [G.Linear k] [H.Additive] [H.Linear k]

include k in
/-- Over a simple object a morphism lifts to one commuting with all endomorphisms. -/
theorem exists_equivariant_lift (τ : H ⟶ H') [∀ e, Epi (τ.app e)] (γ : G ⟶ H') (s : E) [Simple s]
    [Projective (G.obj s)] :
    ∃ Φ : G.obj s ⟶ H.obj s, (∀ w : s ⟶ s, G.map w ≫ Φ = Φ ≫ H.map w) ∧
      Φ ≫ τ.app s = γ.app s := by
  have : Module.Finite k (End s) := inferInstanceAs (Module.Finite k (s ⟶ s))
  obtain ⟨e, hec, hem⟩ := isSeparableAlgebra_of_divisionRing k (End s)
  let Φ₀ := Projective.factorThru (γ.app s) (τ.app s)
  let B : End s →ₗ[k] End s →ₗ[k] (G.obj s ⟶ H.obj s) :=
    LinearMap.mk₂ k (fun x y => G.map y ≫ Φ₀ ≫ H.map x)
      (fun _ _ _ => by simp [H.map_add])
      (fun _ _ _ => by simp [H.map_smul])
      (fun _ _ _ => by simp [G.map_add])
      (fun _ _ _ => by simp [G.map_smul])
  let T := TensorProduct.lift B
  have hT : ∀ x y, T (x ⊗ₜ[k] y) = G.map y ≫ Φ₀ ≫ H.map x := fun _ _ => rfl
  have hleft : ∀ (a : End s) t, T ((a ⊗ₜ[k] 1) * t) = T t ≫ H.map a := fun a t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [hT, End.mul_def]
    | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, Preadditive.add_comp]
  have hright : ∀ (a : End s) t, T (t * (1 ⊗ₜ[k] a)) = G.map a ≫ T t := fun a t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [hT, End.mul_def]
    | add p q hp hq => rw [add_mul, map_add, hp, hq, map_add, Preadditive.comp_add]
  have hτ : ∀ t, T t ≫ τ.app s = G.map (LinearMap.mul' k (End s) t) ≫ γ.app s := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      simp only [hT, Category.assoc, τ.naturality, LinearMap.mul'_apply, End.mul_def, G.map_comp]
      simp [Φ₀, γ.naturality]
    | add p q hp hq => simp [G.map_add, hp, hq]
  refine ⟨T e, fun w => by rw [← hright, ← hec, hleft], ?_⟩
  rw [hτ, hem]
  exact (congrArg (· ≫ γ.app s) (G.map_id s)).trans (Category.id_comp _)

include k in
/-- Natural transformations out of a functor on a semisimple category with projective values lift
along pointwise epimorphisms. -/
theorem exists_natTrans_lift [IsSemisimpleCategory E] (hG : ∀ e, Projective (G.obj e))
    (τ : H ⟶ H') [∀ e, Epi (τ.app e)] (γ : G ⟶ H') : ∃ δ : G ⟶ H, δ ≫ τ = γ := by
  classical
  have := hG
  choose Φ hΦ hΦτ using fun c : SimpleClass E => exists_equivariant_lift (k := k) τ γ c.rep
  have hw : ∀ (c c' : SimpleClass E) (w : c.rep ⟶ c'.rep),
      G.map w ≫ Φ c' = Φ c ≫ H.map w := fun c c' w => by
    by_cases h : w = 0
    · simp [h]
    · have := isIso_of_hom_simple h
      obtain rfl := SimpleClass.eq_of_iso (asIso w)
      exact hΦ c w
  have key : ∀ X : E, ∃ (n : ℕ) (c : Fin n → SimpleClass E) (p : ∀ i, X ⟶ (c i).rep)
      (s : ∀ i, (c i).rep ⟶ X), ∑ i, p i ≫ s i = 𝟙 X := fun X => by
    obtain ⟨n, f, p, s, hf, -, htot⟩ :=
      (IsSemisimpleCategory.isSemisimpleObject X).exists_total
    have a : ∀ i, Nonempty ((@SimpleClass.mk E _ _ (f i) (hf i)).rep ≅ f i) := fun i =>
      @SimpleClass.rep_mk E _ _ (f i) (hf i)
    refine ⟨n, _, fun i => p i ≫ (a i).some.inv, fun i => (a i).some.hom ≫ s i, ?_⟩
    simpa using htot
  choose n c p s htot using key
  let d X := ∑ i, G.map (p X i) ≫ Φ (c X i) ≫ H.map (s X i)
  refine ⟨{ app := d, naturality := fun X Y f => ?_ }, ?_⟩
  · calc G.map f ≫ d Y
        = ∑ i, ∑ j, G.map (p X i) ≫ (G.map (s X i ≫ f ≫ p Y j) ≫ Φ (c Y j)) ≫
            H.map (s Y j) := by
          simp only [d, Preadditive.comp_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [← Category.assoc, ← Preadditive.sum_comp, ← G.map_comp, ← G.map_sum, htot,
            Category.id_comp]
      _ = ∑ i, ∑ j, G.map (p X i) ≫ (Φ (c X i) ≫ H.map (s X i ≫ f ≫ p Y j)) ≫
            H.map (s Y j) := by simp only [hw]
      _ = d X ≫ H.map f := by
          simp only [d, Preadditive.sum_comp, Category.assoc, ← H.map_comp]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [← Preadditive.comp_sum, ← H.map_sum, htot, Category.comp_id]
  · ext X
    calc d X ≫ τ.app X = ∑ i, G.map (p X i ≫ s X i) ≫ γ.app X := by
          simp only [d, Preadditive.sum_comp, Category.assoc, τ.naturality]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [reassoc_of% hΦτ, G.map_comp, Category.assoc, γ.naturality]
      _ = γ.app X := by rw [← Preadditive.sum_comp, ← G.map_sum, htot, G.map_id, Category.id_comp]

end Canon
