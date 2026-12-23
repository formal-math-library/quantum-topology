/-
The dual principal graph of a subalgebra of a simple algebra exists.
-/
import Canon.Lemmas.Subfactor.PrincipalGraphUnique
import Canon.Lemmas.Subfactor.UnitBimodule
import Mathlib.RingTheory.SimpleRing.Congr

/-!
# Existence of the dual principal graph

For a subalgebra of a simple complex algebra `M` over which `M` is finitely generated projective the bimodule `M` is irreducible, and the classes
of all irreducible labels form a dual principal graph (`Subfactor.exists_dualGraph`).
-/

namespace Subfactor

universe u

open scoped TensorProduct
open MulOpposite

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}

/-- Every subalgebra of a simple algebra over which the algebra is finitely
generated projective has a dual
principal graph. -/
theorem exists_dualGraph [hM : IsSimpleRing M] (hfin : Module.Finite N M ∧ Module.Projective N M) :
    ∃ (V : Type u) (Γ : PointedGraph V), IsDualPrincipalGraph N Γ := by
  have hT : IsSimpleRing (⊤ : Subalgebra ℂ M) :=
    IsSimpleRing.of_ringEquiv (Subalgebra.topEquiv (R := ℂ) (A := M)).toRingEquiv.symm hM
  let L₀ : {L : Label N ⊤ // L.IsIrreducible} := ⟨Sum.inr (unitSubBimodule N ⊤ ⊤),
    TensorPowerSucc.isSimpleModule_span_of_isSimpleRing N ⊤ hT⟩
  let s : Setoid {L : Label N (⊤ : Subalgebra ℂ M) // L.IsIrreducible} :=
    ⟨fun L L' => L.1.Iso L'.1, fun L => Label.iso_refl L.1, fun h => Label.iso_symm h,
      fun h h' => Label.iso_trans h h'⟩
  refine ⟨Quotient s, ⟨fun v w => (Quotient.out v).1.edges (Quotient.out w).1,
      fun v w => Label.edges_comm _ _, Quotient.mk s L₀⟩, hfin, fun v => (Quotient.out v).1,
    ⟨fun v => (Quotient.out v).2, fun v w h => ?_, fun L hL => ?_, fun v w => rfl⟩,
    Quotient.mk_out L₀⟩
  · rw [← Quotient.out_eq v, ← Quotient.out_eq w]
    exact Quotient.sound h
  · exact ⟨Quotient.mk s ⟨L, hL⟩, Label.iso_symm (Quotient.mk_out (s := s) ⟨L, hL⟩)⟩

end Subfactor
