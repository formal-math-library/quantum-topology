/-
The quotient by the tensor ideal of a cyclic trace: the trace passes to the quotient.
-/
import Canon.TensorCat.NegligibleIdeal
import Canon.TensorCat.QuotientMonoidal

/-!
# The quotient by the tensor ideal of a cyclic trace

Let `tr` be a cyclic family of linear forms on the endomorphism spaces of a linear monoidal
category and `TensorIdeal.ofTrace tr hcyc` its tensor ideal.  A member of the ideal has trace
zero against every morphism in the opposite direction, so the trace is well defined on the
classes of endomorphisms in the quotient, and isomorphic objects of the quotient have identities
of the same trace.
-/

universe w' w v u

namespace CategoryTheory

namespace TensorIdeal

open MonoidalCategory

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {M : Type w'} [AddCommGroup M] [Module k M]
  (tr : ∀ X : C, (X ⟶ X) →ₗ[k] M)
  (hcyc : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))

/-- A member of the tensor ideal of a cyclic trace has trace zero against every morphism in the
opposite direction. -/
theorem ofTrace_trace_comp_eq_zero {X Y : C} {f : X ⟶ Y}
    (hf : f ∈ (ofTrace tr hcyc).hom X Y) (g : Y ⟶ X) : tr X (f ≫ g) = 0 := by
  have h := hf (𝟙_ C) (𝟙_ C)
    ((ρ_ (𝟙_ C ⊗ Y)).hom ≫ (λ_ Y).hom ≫ g ≫ (λ_ X).inv ≫ (ρ_ (𝟙_ C ⊗ X)).inv)
  have e : (𝟙_ C ◁ f) ▷ 𝟙_ C ≫
        (ρ_ (𝟙_ C ⊗ Y)).hom ≫ (λ_ Y).hom ≫ g ≫ (λ_ X).inv ≫ (ρ_ (𝟙_ C ⊗ X)).inv =
      ((ρ_ (𝟙_ C ⊗ X)).hom ≫ (λ_ X).hom) ≫ ((f ≫ g) ≫ (λ_ X).inv ≫ (ρ_ (𝟙_ C ⊗ X)).inv) := by
    simp
  rw [e, hcyc] at h
  simpa using h

/-- An endomorphism that belongs to the tensor ideal of a cyclic trace has trace zero. -/
theorem ofTrace_trace_eq_zero {X : C} {f : X ⟶ X} (hf : f ∈ (ofTrace tr hcyc).hom X X) :
    tr X f = 0 := by
  simpa using ofTrace_trace_comp_eq_zero tr hcyc hf (𝟙 X)

/-- Two endomorphisms with the same class in the quotient by the tensor ideal of a cyclic trace
have the same trace. -/
theorem ofTrace_trace_eq_of_map_eq {X : C} {f g : X ⟶ X}
    (h : (ofTrace tr hcyc).quotientFunctor.map f = (ofTrace tr hcyc).quotientFunctor.map g) :
    tr X f = tr X g := by
  have h0 := ofTrace_trace_eq_zero tr hcyc (((ofTrace tr hcyc).quotientFunctor_map_eq_iff f g).1 h)
  rwa [map_sub, sub_eq_zero] at h0

/-- Objects whose classes are isomorphic in the quotient by the tensor ideal of a cyclic trace
have identities of the same trace. -/
theorem ofTrace_trace_id_eq_of_iso {X Y : C}
    (e : (ofTrace tr hcyc).quotientFunctor.obj X ≅ (ofTrace tr hcyc).quotientFunctor.obj Y) :
    tr X (𝟙 X) = tr Y (𝟙 Y) := by
  obtain ⟨a, ha⟩ := (ofTrace tr hcyc).quotientFunctor_map_surjective X Y e.hom
  obtain ⟨b, hb⟩ := (ofTrace tr hcyc).quotientFunctor_map_surjective Y X e.inv
  have h1 : (ofTrace tr hcyc).quotientFunctor.map (a ≫ b) =
      (ofTrace tr hcyc).quotientFunctor.map (𝟙 X) := by
    rw [Functor.map_comp, ha, hb, e.hom_inv_id, CategoryTheory.Functor.map_id]
  have h2 : (ofTrace tr hcyc).quotientFunctor.map (b ≫ a) =
      (ofTrace tr hcyc).quotientFunctor.map (𝟙 Y) := by
    rw [Functor.map_comp, ha, hb, e.inv_hom_id, CategoryTheory.Functor.map_id]
  rw [← ofTrace_trace_eq_of_map_eq tr hcyc h1, ← ofTrace_trace_eq_of_map_eq tr hcyc h2, hcyc]

end TensorIdeal

end CategoryTheory
