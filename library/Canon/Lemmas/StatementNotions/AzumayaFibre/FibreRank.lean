/-
Ranks of fibres of finite modules.
-/
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.RingTheory.Nakayama

/-!
# Ranks of fibres

The dimension of the fibre of a finite module does not grow when one passes from a closed point to a
more general one.

## Main result

* `StatementNotions.finrank_tensorProduct_le_of_ker_le`: the fibre over a field.
-/

open Module TensorProduct

namespace StatementNotions

/-- **Fibres of finite modules** at points that specialise to a closed one. -/
theorem finrank_tensorProduct_le_of_ker_le {k B M L : Type*} [Field k] [CommRing B] [Algebra k B]
    [AddCommGroup M] [Module k M] [Module B M] [IsScalarTower k B M] [Module.Finite B M]
    (χ : B →ₐ[k] k) [Field L] [Algebra B L]
    (hL : RingHom.ker (algebraMap B L) ≤ RingHom.ker χ) :
    finrank L (L ⊗[B] M) ≤ finrank k (M ⧸ (RingHom.ker χ • ⊤ : Submodule B M)) := by
  set N : Submodule B M := RingHom.ker χ • ⊤
  have hsmul (b : B) (x : M ⧸ N) : b • x = χ b • x := by
    obtain ⟨m, rfl⟩ := N.mkQ_surjective x
    rw [← sub_eq_zero, ← algebraMap_smul B (χ b), ← sub_smul, ← map_smul]
    exact (Submodule.Quotient.mk_eq_zero N).2
      (Submodule.smul_mem_smul (by simp [RingHom.mem_ker]) trivial)
  have : Module.Finite k (M ⧸ N) := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := B) (M := M ⧸ N)
    let P : Submodule B (M ⧸ N) := { Submodule.span k (s : Set (M ⧸ N)) with
      smul_mem' b x hx := hsmul b x ▸ Submodule.smul_mem _ _ hx }
    have hP : P = ⊤ := top_le_iff.1 (hs.ge.trans (Submodule.span_le.2 Submodule.subset_span))
    exact ⟨s, eq_top_iff.2 fun x _ => hP.ge (x := x) trivial⟩
  let b := finBasis k (M ⧸ N)
  choose x hx using fun i => N.mkQ_surjective (b i)
  have h1 : (⊤ : Submodule B M) ≤ Submodule.span B (Set.range x) ⊔ N := fun m _ => by
    have h : N.mkQ m = N.mkQ (∑ i, algebraMap k B (b.repr (N.mkQ m) i) • x i) := by
      simp_rw [map_sum, map_smul, hx, algebraMap_smul, b.sum_repr]
    rw [← add_sub_cancel (∑ i, algebraMap k B (b.repr (N.mkQ m) i) • x i) m]
    exact Submodule.add_mem_sup (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, rfl⟩)) ((Submodule.Quotient.eq N).1 h)
  -- near the closed point the lifts `x` of a basis generate `M`
  obtain ⟨r, hr, h2⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    Module.Finite.fg_top le_top h1
  have h3 : algebraMap B L r ≠ 0 := fun h => by
    have h4 : χ (r - 1) = 0 := hr
    simp [show χ r = 0 from hL h] at h4
  refine (finrank_le_of_span_eq_top (v := fun i => (1 : L) ⊗ₜ[B] x i) (top_le_iff.1 ?_)).trans_eq
    (Fintype.card_fin _)
  rw [← Submodule.baseChange_top, Submodule.baseChange_eq_span, Submodule.span_le]
  rintro _ ⟨m, -, rfl⟩
  have h4 : (1 : L) ⊗ₜ[B] (r • m) ∈ (Submodule.span B (Set.range x)).baseChange L :=
    Submodule.tmul_mem_baseChange_of_mem _ (h2 (Submodule.smul_mem_pointwise_smul m r _ trivial))
  rw [Submodule.baseChange_span, ← Set.range_comp, tmul_smul, ← algebraMap_smul L r] at h4
  exact (Submodule.smul_mem_iff _ h3).1 h4

end StatementNotions
