import Canon.Other.Proofs.DiagramAlgebra.TemperleyLieb.Negligible
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Markov

/-!
# The negligible morphisms form a tensor ideal

Partial traces turn the trace of a composite with a juxtaposition into a trace of a composite, so
juxtapositions of negligible morphisms with arbitrary ones are negligible.
-/

noncomputable section

universe u

namespace Canon.TL

open CategoryTheory PlanarMatching

variable {R : Type u} [CommRing R] {δ : R} {n k n' k' : ℕ}

/-- Adding `r + 1` strands is adding `r` strands and then one more. -/
theorem tensorHom_id_succ (f : TLCat.of δ n ⟶ TLCat.of δ k) (r : ℕ) :
    tensorHom δ f (𝟙 (TLCat.of δ (r + 1))) =
      tensorHom δ (tensorHom δ f (𝟙 (TLCat.of δ r))) (𝟙 (TLCat.of δ 1)) := by
  rw [tensorHom_assoc, tensorHom_id_id]
  simp

/-- Adding two strands is adding one strand twice. -/
theorem tensorHom_id_two (f : TLCat.of δ n ⟶ TLCat.of δ k) :
    tensorHom δ f (𝟙 (TLCat.of δ 2)) =
      tensorHom δ (tensorHom δ f (𝟙 (TLCat.of δ 1))) (𝟙 (TLCat.of δ 1)) :=
  tensorHom_id_succ f 1

/-- Composites with identifications of objects do not affect negligibility. -/
theorem isNegligible_eqToHom_comp {X X' Y Y' : TLCat δ} (h : X = X') (h' : Y = Y') (f : X' ⟶ Y) :
    IsNegligible (eqToHom h ≫ f ≫ eqToHom h') ↔ IsNegligible f := by
  subst h h'
  simp

/-- A negligible morphism stays negligible with a strand added on the right. -/
theorem IsNegligible.tensorHom_id_one {f : TLCat.of δ n ⟶ TLCat.of δ k} (hf : IsNegligible f) :
    IsNegligible (tensorHom δ f (𝟙 (TLCat.of δ 1))) := by
  intro x
  have h₁ : tensorHom δ (𝟙 (TLCat.of δ n)) (diagram δ cap) ≫ tensorHom δ f (𝟙 (TLCat.of δ 0)) =
      tensorHom δ f (𝟙 (TLCat.of δ 2)) ≫ tensorHom δ (𝟙 (TLCat.of δ k)) (diagram δ cap) := by
    simp [tensorHom_comp, -tensorHom_diagram]
  have hxf := hf (tensorHom δ (𝟙 (TLCat.of δ k)) (diagram δ cup) ≫
    tensorHom δ (n := k + 1) (m := n + 1) x (𝟙 (TLCat.of δ 1)) ≫
      tensorHom δ (𝟙 (TLCat.of δ n)) (diagram δ cap))
  rw [Category.assoc, Category.assoc, ← tensorHom_id_zero f] at hxf
  rw [h₁, tensorHom_id_two, ← Category.assoc (tensorHom δ x _)] at hxf
  rw [closureTrace_comp_comm, Category.assoc, Category.assoc] at hxf
  rw [← closureTrace_markov_right (x ≫ tensorHom δ f (𝟙 (TLCat.of δ 1)))]
  refine Eq.trans ?_ hxf
  refine congrArg closureTrace ?_
  rw [← tensorHom_id_two]
  have h₂ : tensorHom δ x (𝟙 (TLCat.of δ 1)) ≫
      tensorHom δ (tensorHom δ f (𝟙 (TLCat.of δ 1))) (𝟙 (TLCat.of δ 1)) =
        tensorHom δ (x ≫ tensorHom δ f (𝟙 (TLCat.of δ 1))) (𝟙 (TLCat.of δ 1)) := by
    rw [tensorHom_comp, Category.comp_id]
  have h₃ : tensorHom δ (𝟙 (TLCat.of δ k)) (diagram δ cap) ≫
      tensorHom δ (𝟙 (TLCat.of δ k)) (diagram δ cup) =
        tensorHom δ (𝟙 (TLCat.of δ k)) (diagram δ cap ≫ diagram δ cup) := by
    rw [tensorHom_comp, Category.comp_id]
  rw [tensorHom_id_two, ← h₂, ← h₃]
  simp only [Category.assoc]

/-- The closure trace of a cycle of composites is invariant under rotation, equality morphisms at
the ends being dropped. -/
theorem closureTrace_rotate_conj {A B C D E F G : TLCat δ} (h : A = B) (a : B ⟶ C) (b : C ⟶ D)
    (c : D ⟶ E) (d : E ⟶ F) (g : F ⟶ G) (p : G ⟶ B) (h' : B = A) :
    closureTrace (eqToHom h ≫ a ≫ b ≫ c ≫ d ≫ g ≫ p ≫ eqToHom h') =
      closureTrace (d ≫ g ≫ p ≫ a ≫ b ≫ c) := by
  subst h
  have h₁ : a ≫ b ≫ c ≫ d ≫ g ≫ p = (a ≫ b ≫ c) ≫ d ≫ g ≫ p := by simp
  rw [eqToHom_refl, Category.id_comp, Category.comp_id, h₁, closureTrace_comp_comm]
  simp

/-- A negligible morphism stays negligible with a strand added on the left. -/
theorem IsNegligible.id_one_tensorHom {f : TLCat.of δ n ⟶ TLCat.of δ k} (hf : IsNegligible f) :
    IsNegligible (tensorHom δ (𝟙 (TLCat.of δ 1)) f) := by
  intro x
  have e₁ : ∀ l : ℕ, TLCat.of δ (1 + (1 + l)) = TLCat.of δ (2 + l) := fun l =>
    of_congr (by omega)
  have h₀ : eqToHom (of_congr (zero_add n)) ≫ f =
      tensorHom δ (𝟙 (TLCat.of δ 0)) f ≫ eqToHom (of_congr (zero_add k)) := by
    simp [id_zero_tensorHom]
  have h₁ : tensorHom δ (diagram δ cap) (𝟙 (TLCat.of δ n)) ≫ tensorHom δ (𝟙 (TLCat.of δ 0)) f =
      tensorHom δ (𝟙 (TLCat.of δ 2)) f ≫ tensorHom δ (diagram δ cap) (𝟙 (TLCat.of δ k)) := by
    simp [tensorHom_comp, -tensorHom_diagram]
  have h₂ : eqToHom (e₁ n) ≫ tensorHom δ (𝟙 (TLCat.of δ 2)) f =
      tensorHom δ (𝟙 (TLCat.of δ 1)) (tensorHom δ (𝟙 (TLCat.of δ 1)) f) ≫ eqToHom (e₁ k) := by
    rw [← tensorHom_id_id (δ := δ) (n := 1) (m := 1), tensorHom_assoc]
    simp
  have h₃ : tensorHom δ (diagram δ cap) (𝟙 (TLCat.of δ k)) ≫
      tensorHom δ (diagram δ cup) (𝟙 (TLCat.of δ k)) =
        tensorHom δ (diagram δ cap ≫ diagram δ cup) (𝟙 (TLCat.of δ k)) := by
    rw [tensorHom_comp, Category.comp_id]
  have hxf := hf (eqToHom (of_congr (zero_add k)).symm ≫
    tensorHom δ (diagram δ cup) (𝟙 (TLCat.of δ k)) ≫ eqToHom (e₁ k).symm ≫
      tensorHom δ (𝟙 (TLCat.of δ 1)) x ≫ eqToHom (e₁ n) ≫
        tensorHom δ (diagram δ cap) (𝟙 (TLCat.of δ n)) ≫ eqToHom (of_congr (zero_add n)))
  simp only [Category.assoc] at hxf
  rw [h₀, reassoc_of% h₁, reassoc_of% h₂] at hxf
  rw [← closureTrace_markov_left (x ≫ tensorHom δ (𝟙 (TLCat.of δ 1)) f)]
  refine Eq.trans ?_ hxf
  rw [← Category.id_comp (𝟙 (TLCat.of δ 1)), ← tensorHom_comp, Category.id_comp, ← h₃]
  simp only [Category.assoc]
  rw [closureTrace_comp_comm]
  simp only [Category.assoc]
  exact (closureTrace_rotate_conj _ _ _ _ _ _ _ _).symm

/-- A negligible morphism stays negligible with strands added on the right. -/
theorem IsNegligible.tensorHom_id {f : TLCat.of δ n ⟶ TLCat.of δ k} (hf : IsNegligible f) :
    ∀ r : ℕ, IsNegligible (tensorHom δ f (𝟙 (TLCat.of δ r)))
  | 0 => by rwa [tensorHom_id_zero]
  | r + 1 => by
    rw [tensorHom_id_succ]
    exact (IsNegligible.tensorHom_id hf r).tensorHom_id_one

/-- A negligible morphism stays negligible with strands added on the left. -/
theorem IsNegligible.id_tensorHom :
    ∀ (s : ℕ) {n k : ℕ} {f : TLCat.of δ n ⟶ TLCat.of δ k}, IsNegligible f →
      IsNegligible (tensorHom δ (𝟙 (TLCat.of δ s)) f)
  | 0, _, _, f, hf => by rwa [id_zero_tensorHom, isNegligible_eqToHom_comp]
  | s + 1, _, _, f, hf => by
    rw [← tensorHom_id_id (δ := δ) (n := s) (m := 1), tensorHom_assoc, isNegligible_eqToHom_comp]
    exact IsNegligible.id_tensorHom s hf.id_one_tensorHom

/-- Negligible morphisms form a tensor ideal. -/
theorem isTensorIdeal_negligible : IsTensorIdeal δ fun n m =>
    { carrier := {f : TLCat.of δ n ⟶ TLCat.of δ m | IsNegligible f}
      add_mem' := fun h h' => h.add h'
      zero_mem' := IsNegligible.zero
      smul_mem' := fun r _ h => h.smul r } where
  comp_left a _ h := h.comp_left a
  comp_right b h := h.comp_right b
  tensor_right g h := by
    show IsNegligible _
    rw [tensorHom_eq_comp]
    exact (IsNegligible.tensorHom_id h _).comp_right _
  tensor_left g _ h := by
    show IsNegligible _
    rw [tensorHom_eq_comp]
    exact (IsNegligible.id_tensorHom _ h).comp_left _

end Canon.TL
