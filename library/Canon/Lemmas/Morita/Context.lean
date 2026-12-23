/-
The two pairings of a Morita context.
-/
import Canon.Morita.ContextCategory

/-!
# The pairings of a Morita context

For a Morita context `(M, N, ε, η)` between `A` and `B`, write `(n, m) = ε (n ⊗ m) ∈ A` and
`[m, n] = η⁻¹ (m ⊗ n) ∈ B`. The triangle conditions say that `m · (n, m') = [m, n] · m'` and
`(n, m) · n' = n · [m, n']`, and a morphism `(f, g)` of Morita contexts preserves both pairings.
-/

universe u

open CategoryTheory Bicategory MulOpposite

namespace Morita

namespace Context

open Bimodule

variable {k : Type u} [CommRing k] {A B : Alg2.{u} k}

theorem assoc_whiskerLeft_counit (c : Context A B) :
    (α_ c.M c.N c.M).hom ≫ c.M ◁ c.counit.hom ≫ (ρ_ c.M).hom =
      c.unit.inv ▷ c.M ≫ (λ_ c.M).hom := by
  rw [← c.left_triangle, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
    Category.id_comp]

theorem assoc_whiskerRight_counit (c : Context A B) :
    (α_ c.N c.M c.N).inv ≫ c.counit.hom ▷ c.N ≫ (λ_ c.N).hom =
      c.N ◁ c.unit.inv ≫ (ρ_ c.N).hom := by
  rw [← c.right_triangle, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id,
    Category.id_comp]

/-- The first triangle condition on elements: `m · (n, m') = [m, n] · m'`. -/
theorem rsmul_counit (c : Context A B) (m : c.M.carrier) (n : c.N.carrier) (m' : c.M.carrier) :
    c.M.str.rsmul (op (c.counit.hom (tmul c.N.str c.M.str n m'))) m =
      c.M.str.lsmul (c.unit.inv (tmul c.M.str c.N.str m n)) m' := by
  have h := congrArg (fun φ => φ (tmul (c.M ≫ c.N).str c.M.str (tmul c.M.str c.N.str m n) m'))
    c.assoc_whiskerLeft_counit
  simpa using h

/-- The second triangle condition on elements: `(n, m) · n' = n · [m, n']`. -/
theorem lsmul_counit (c : Context A B) (n : c.N.carrier) (m : c.M.carrier) (n' : c.N.carrier) :
    c.N.str.lsmul (c.counit.hom (tmul c.N.str c.M.str n m)) n' =
      c.N.str.rsmul (op (c.unit.inv (tmul c.M.str c.N.str m n'))) n := by
  have h := congrArg (fun φ => φ (tmul c.N.str (c.M ≫ c.N).str n (tmul c.M.str c.N.str m n')))
    c.assoc_whiskerRight_counit
  simpa using h

/-- A morphism of Morita contexts preserves the pairing `(n, m) = ε (n ⊗ m)`. -/
theorem Hom.counit_apply {c c' : Context A B} (p : c ⟶ c') (n : c.N.carrier) (m : c.M.carrier) :
    c'.counit.hom (tmul c'.N.str c'.M.str (p.g n) (p.f m)) =
      c.counit.hom (tmul c.N.str c.M.str n m) := by
  have h := congrArg (fun φ => φ (tmul c.N.str c.M.str n m)) p.comp_counit
  simpa using h

/-- A morphism of Morita contexts preserves the pairing `[m, n] = η⁻¹ (m ⊗ n)`. -/
theorem Hom.unit_inv_apply {c c' : Context A B} (p : c ⟶ c') (m : c.M.carrier)
    (n : c.N.carrier) :
    c'.unit.inv (tmul c'.M.str c'.N.str (p.f m) (p.g n)) =
      c.unit.inv (tmul c.M.str c.N.str m n) := by
  have h₁ : p.f ▷ c.N ≫ c'.M ◁ p.g ≫ c'.unit.inv = c.unit.inv := by
    rw [← cancel_epi c.unit.hom, Iso.hom_inv_id, ← Category.assoc, ← Category.assoc,
      Category.assoc c.unit.hom, p.unit_comp, Iso.hom_inv_id]
  have h := congrArg (fun φ => φ (tmul c.M.str c.N.str m n)) h₁
  simpa using h

end Context

end Morita
