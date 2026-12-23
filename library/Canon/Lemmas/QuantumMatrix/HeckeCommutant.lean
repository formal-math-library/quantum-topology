/-
The double commutant of the Hecke algebra acting on words.
-/
import Canon.Lemmas.QuantumMatrix.FRTComodule
import Canon.Lemmas.Algebra.BlockUnitFamily
import Canon.Lemmas.Hecke.Seminormal.Matrix

/-!
# The double commutant of the Hecke algebra acting on words

Let `k` be a field, `q` a unit of `k` and `W_m` the free `k`-module on the words of length `m`
in `n` letters. The Hecke algebra with parameter `q ^ 2` acts on `W_m` by the exchange operators;
`QuantumGroup.FRT.heckeRange q n m` is the algebra of operators it gives.

When `q ^ 2` is admissible (no quantum integer `[j]` at `q ^ 2`, `j ≥ 1`, vanishes), the Hecke
algebra is a product of matrix algebras, by the seminormal matrices
`HeckeAlgebraB.ContentRep.seminormalRep`. The double commutant theorem for such algebras
(`IsBlockUnitFamily.mem_span_of_commute`) then gives

* `QuantumGroup.FRT.centralizer_centralizer_heckeRange`: an operator on `W_m` that commutes with
  every operator commuting with the Hecke algebra is the action of an element of the Hecke
  algebra.
-/

universe u

open HeckeAlgebraB.TensorRep (bas op posL posR)

namespace QuantumGroup

namespace FRT

variable {k : Type u} [Field k] {n : ℕ}

/-- For an admissible parameter `q ^ 2`, the operators of the Hecke algebra on the words of
length `m` are spanned by a family of block matrix units: the images of the matrix units of the
seminormal matrices, labelled by pairs of standard tableaux of the same shape. -/
theorem exists_isBlockUnitFamily_heckeRange (q : kˣ)
    (ht : HeckeAlgebraB.ContentRep.Admissible (q ^ 2)) (n m : ℕ) :
    ∃ (E : YoungDiagram.Std m → YoungDiagram.Std m → Module.End k ((Fin m → Fin n) →₀ k))
      (h : IsBlockUnitFamily YoungDiagram.Std.shape E), h.span k = heckeRange q n m := by
  obtain ⟨E, h, -, -, htop⟩ := IsBlockUnitFamily.exists_of_matrixRep
    (sh := YoungDiagram.Std.shape) (HeckeAlgebraB.ContentRep.seminormalRep ht m)
    (HeckeAlgebraB.ContentRep.seminormalRep_injective ht m)
    (HeckeAlgebraB.ContentRep.mem_range_seminormalRep ht)
  let τ : HeckeAlgebraB k (((q ^ 2 : kˣ) : k) - 1) ((q ^ 2 : kˣ) : k) m →ₐ[k]
      Module.End k ((Fin m → Fin n) →₀ k) :=
    HeckeAlgebraB.TensorRep.rep ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2)
      (sq q.1).symm (fun _ => Or.inl rfl) m
  have hspan := IsBlockUnitFamily.span_map (R := k)
    (A' := Module.End k ((Fin m → Fin n) →₀ k)) h τ
  rw [htop, Algebra.map_top] at hspan
  exact ⟨_, _, hspan⟩

/-- **Double commutant of the Hecke algebra on words.** For an admissible parameter `q ^ 2`, an
operator on the words of length `m` that commutes with every operator commuting with the action
of the Hecke algebra is itself the action of an element of the Hecke algebra. -/
theorem centralizer_centralizer_heckeRange (q : kˣ)
    (ht : HeckeAlgebraB.ContentRep.Admissible (q ^ 2)) (n m : ℕ) :
    Subalgebra.centralizer k
        (Subalgebra.centralizer k
          (heckeRange q n m : Set (Module.End k ((Fin m → Fin n) →₀ k))) :
            Set (Module.End k ((Fin m → Fin n) →₀ k))) = heckeRange q n m := by
  obtain ⟨E, h, hE⟩ := exists_isBlockUnitFamily_heckeRange q ht n m
  refine le_antisymm (fun f hf => ?_) (Subalgebra.le_centralizer_centralizer k)
  rw [← hE]
  refine h.mem_span_of_commute f fun g hg => ?_
  refine (hf g ?_).symm
  rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
  intro x hx
  rw [SetLike.mem_coe, ← hE] at hx
  exact (h.commute_of_mem_span hg hx).symm.eq

end FRT

end QuantumGroup
