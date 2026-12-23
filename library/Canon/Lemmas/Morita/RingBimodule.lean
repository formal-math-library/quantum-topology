/-
Bimodules over two rings are the bimodules over two algebras over the integers.
-/
import Canon.Algebra.Module.Bimodule
import Canon.Morita.Bimodule

/-!
# Bimodules over two rings

A bimodule over two algebras over a commutative ring `k` is a `k`-module on which both algebras
act.  For `k = ℤ` the algebras are rings, the `k`-module is an abelian group, and the notion is
that of a bimodule over two rings.

## Main results

* `Morita.Bimodule.exists_equiv_bimodule`: the two notions of a bimodule over two rings agree.
-/

open MulOpposite

namespace Morita.Bimodule

/-- The structures of a bimodule over two rings `A` and `B` on an abelian group `X` correspond to
the structures of a bimodule over `A` and `B` as algebras over the integers, with the same left and
right actions. -/
theorem exists_equiv_bimodule (A B X : Type*) [Ring A] [Ring B] [AddCommGroup X] :
    ∃ e : _root_.Bimodule A B X ≃ Bimodule ℤ A B X, ∀ s : _root_.Bimodule A B X,
      (∀ (a : A) (x : X), (e s).lsmul a x = s.module.smul a x) ∧
        ∀ (b : Bᵐᵒᵖ) (x : X), (e s).rsmul b x = s.opModule.smul b x := by
  let f : _root_.Bimodule A B X → Bimodule ℤ A B X := fun s =>
    letI := s.module
    letI := s.opModule
    ⟨Algebra.lsmul ℤ ℤ X, Algebra.lsmul ℤ ℤ X, fun a b x => (s.smul_assoc a b.unop x).symm⟩
  let g : Bimodule ℤ A B X → _root_.Bimodule A B X := fun s =>
    letI : Module A X := Module.compHom X s.lsmul.toRingHom
    letI : Module Bᵐᵒᵖ X := Module.compHom X s.rsmul.toRingHom
    ⟨fun a b x => (s.lsmul_rsmul a (op b) x).symm⟩
  refine ⟨⟨f, g, fun s => ?_, fun s => ?_⟩, fun s => ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  · obtain ⟨h⟩ := s
    rfl
  · obtain ⟨l, r, h⟩ := s
    rfl

end Morita.Bimodule
