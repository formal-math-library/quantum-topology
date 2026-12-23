/-
Each of the two conditions on a morphism of Morita contexts implies the other.
-/
import Canon.Morita.ContextOps

/-!
# The two conditions on a morphism of Morita contexts

Let `(M, N, ε, η)` and `(M', N', ε', η')` be Morita contexts between `A` and `B`, and let
`f : M ⟶ M'` and `g : N ⟶ N'` be maps of bimodules. The condition `ε' ∘ (g ⊗ f) = ε` implies
the condition `(f ⊗ g) ∘ η = η'`, and conversely. In the first direction the element
`u = η'⁻¹ ((f ⊗ g) (η 1))` of `B` is central, acts as the identity on `f M`, hence on
`M' = M' · ε (N ⊗ M)`, hence on `B = η'⁻¹ (M' ⊗ N')`, so that `u = 1`.
-/

universe u

open CategoryTheory Bicategory MulOpposite

namespace Morita

namespace Context

open Bimodule

variable {k : Type u} [CommRing k] {A B : Alg2.{u} k}

/-- Maps of bimodules `f : M ⟶ M'` and `g : N ⟶ N'` between two Morita contexts with
`ε' ∘ (g ⊗ f) = ε` satisfy `(f ⊗ g) ∘ η = η'`. -/
theorem unit_comp_of_comp_counit {c c' : Context A B} (f : c.M ⟶ c'.M) (g : c.N ⟶ c'.N)
    (h : g ▷ c.M ≫ c'.N ◁ f ≫ c'.counit.hom = c.counit.hom) :
    c.unit.hom ≫ f ▷ c.N ≫ c'.M ◁ g = c'.unit.hom := by
  have hel : ∀ (n : c.N.carrier) (m : c.M.carrier),
      c'.counit.hom (tmul c'.N.str c'.M.str (g n) (f m)) =
        c.counit.hom (tmul c.N.str c.M.str n m) := fun n m => by
    simpa using congrArg (fun φ => φ (tmul c.N.str c.M.str n m)) h
  set φ : 𝟙 B ⟶ 𝟙 B := c.unit.hom ≫ f ▷ c.N ≫ c'.M ◁ g ≫ c'.unit.inv with hφ
  set u : B.carrier := φ (1 : B.carrier) with hu
  have hφb : ∀ b : B.carrier, (φ b : B.carrier) = b * u := fun b => by
    have h₁ := Alg2.map_lsmul φ b (1 : B.carrier)
    simpa using h₁
  have hbφ : ∀ b : B.carrier, (φ b : B.carrier) = u * b := fun b => by
    have h₁ := Alg2.map_rsmul φ (op b) (1 : B.carrier)
    simpa using h₁
  -- `u` acts as the identity on the image of `f`
  have hw : ∀ (w : (c.M ≫ c.N).carrier) (m₀ : c.M.carrier),
      c'.M.str.lsmul (c'.unit.inv ((f ▷ c.N ≫ c'.M ◁ g) w)) (f m₀) =
        f (c.M.str.lsmul (c.unit.inv w) m₀) := fun w m₀ => by
    induction w using Tensor.induction_on with
    | zero => simp
    | tmul m n =>
      simp only [Alg2.comp₂_apply, Alg2.whiskerRight_tmul, Alg2.whiskerLeft_tmul]
      rw [← c'.rsmul_counit, hel, ← Alg2.map_rsmul, c.rsmul_counit]
    | add w w' hw hw' => simp only [map_add, LinearMap.add_apply, hw, hw']
  have huf : ∀ m₀ : c.M.carrier, c'.M.str.lsmul u (f m₀) = f m₀ := fun m₀ => by
    have h₁ : c'.M.str.lsmul u (f m₀) =
        f (c.M.str.lsmul (c.unit.inv (c.unit.hom (1 : B.carrier))) m₀) :=
      hw (c.unit.hom (1 : B.carrier)) m₀
    rwa [Alg2.hom_inv_apply, map_one, Module.End.one_apply] at h₁
  -- hence on all of `M'`
  have hz : ∀ (z : (c.N ≫ c.M).carrier) (m' : c'.M.carrier),
      c'.M.str.lsmul u (c'.M.str.rsmul (op (c.counit.hom z)) m') =
        c'.M.str.rsmul (op (c.counit.hom z)) m' := fun z m' => by
    induction z using Tensor.induction_on with
    | zero => simp
    | tmul ν μ =>
      rw [← hel, c'.rsmul_counit, ← Module.End.mul_apply, ← map_mul, ← hbφ, hφb, map_mul,
        Module.End.mul_apply, huf]
    | add z z' hz hz' => simp only [map_add, op_add, LinearMap.add_apply, hz, hz']
  have hum : ∀ m' : c'.M.carrier, c'.M.str.lsmul u m' = m' := fun m' => by
    have h₁ := hz (c.counit.inv (1 : A.carrier)) m'
    simpa using h₁
  -- hence `u = 1`
  have hw' : ∀ w' : (c'.M ≫ c'.N).carrier,
      u * (c'.unit.inv w' : B.carrier) = c'.unit.inv w' := fun w' => by
    induction w' using Tensor.induction_on with
    | zero => simp
    | tmul m' n' =>
      have h₁ := Alg2.map_lsmul c'.unit.inv u (tmul c'.M.str c'.N.str m' n')
      rw [Alg2.comp_lsmul_tmul, hum] at h₁
      exact h₁.symm
    | add w w' hw hw' => simp only [map_add, mul_add, hw, hw']
  have hu1 : u = 1 := by
    have h₁ := hw' (c'.unit.hom (1 : B.carrier))
    simpa using h₁
  have hφ1 : φ = 𝟙 (𝟙 B) := Alg2.hom₂_ext_apply fun b => by
    refine (hφb b).trans ?_
    rw [hu1, mul_one]
    rfl
  have h₂ : c.unit.hom ≫ f ▷ c.N ≫ c'.M ◁ g = φ ≫ c'.unit.hom := by
    simp only [hφ, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [h₂, hφ1, Category.id_comp]

/-- Maps of bimodules `f : M ⟶ M'` and `g : N ⟶ N'` between two Morita contexts with
`(f ⊗ g) ∘ η = η'` satisfy `ε' ∘ (g ⊗ f) = ε`. -/
theorem comp_counit_of_unit_comp {c c' : Context A B} (f : c.M ⟶ c'.M) (g : c.N ⟶ c'.N)
    (h : c.unit.hom ≫ f ▷ c.N ≫ c'.M ◁ g = c'.unit.hom) :
    g ▷ c.M ≫ c'.N ◁ f ≫ c'.counit.hom = c.counit.hom := by
  have h₁ : f ▷ c.N ≫ c'.M ◁ g ≫ c'.unit.inv = c.unit.inv := by
    rw [← cancel_epi c.unit.hom, Iso.hom_inv_id, ← Category.assoc, ← Category.assoc,
      Category.assoc c.unit.hom, h, Iso.hom_inv_id]
  have h₂ : c.counit.inv ≫ g ▷ c.M ≫ c'.N ◁ f = c'.counit.inv :=
    unit_comp_of_comp_counit (c := c.symm) (c' := c'.symm) g f h₁
  rw [← cancel_epi c.counit.inv, Iso.inv_hom_id, ← Category.assoc, ← Category.assoc,
    Category.assoc c.counit.inv, h₂, Iso.inv_hom_id]

end Context

end Morita
