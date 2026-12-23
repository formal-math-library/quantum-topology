/-
The cellular chains of a triangulated space in the bases of the simplices.
-/
import Canon.Lemmas.Triangulation.SimplexDifferential

/-!
# The cellular chain complex of a triangulated space in the bases of the simplices

For a triangulation `T` of a space `X`, with the CW structure whose cells are the simplices, and
a commutative ring `R`, the modules of the cellular chain complex of `X` over `R` have bases
indexed by the simplices of `T` in which the differential is the simplicial boundary: it sends
the basis vector of a simplex `q` to the alternating sum of the basis vectors of the faces of `q`
(`TriangulationB.exists_basis_cellularChainComplexB_d`).
-/

open Set Topology AlgebraicTopology Topology.RelCWComplex

universe v

namespace TriangulationB

variable (R : Type v) [CommRing R] {X : Type} [TopologicalSpace X] [T2Space X]

/-- **The cellular chain complex of a triangulated space is its simplicial chain complex.**  For
a triangulation `T` and a commutative ring `R`, the cellular chains of degrees `n + 1` and `n`
have bases indexed by the simplices of these dimensions, and the cellular differential sends the
basis vector of an `(n + 1)`-simplex `q` to the alternating sum `∑ᵢ (-1)ⁱ [q.face i]` of the
basis vectors of its faces. -/
theorem exists_basis_cellularChainComplexB_d (T : TriangulationB X) (n : ℕ) :
    letI := T.cwComplex
    ∃ (b₁ : Module.Basis (T.Simplex (n + 1)) R
          ((cellularChainComplexB R (id : X → X) (univ : Set X)).X (n + 1)))
      (b₀ : Module.Basis (T.Simplex n) R
          ((cellularChainComplexB R (id : X → X) (univ : Set X)).X n)),
      ∀ q : T.Simplex (n + 1),
        ((cellularChainComplexB R (id : X → X) (univ : Set X)).d (n + 1) n).hom (b₁ q) =
          ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • b₀ (q.face i) := by
  let _ := T.cwComplex
  obtain ⟨c₁, h₁⟩ := exists_basis_cellularChainComplex_id R (univ : Set X) (n + 1)
  obtain ⟨c₀, h₀⟩ := exists_basis_cellularChainComplex_id R (univ : Set X) n
  have hb₁ : ∀ s : T.Simplex (n + 1), c₁.reindex Equiv.ulift s =
      cellClass R (id : X → X) (univ : Set X) (n + 1) (ballLift s.toSingular) := fun s => by
    rw [Module.Basis.reindex_apply]
    exact h₁ _ _ fun x => (s.cellFun_coe x).symm
  have hb₀ : ∀ s : T.Simplex n, c₀.reindex Equiv.ulift s =
      cellClass R (id : X → X) (univ : Set X) n (ballLift s.toSingular) := fun s => by
    rw [Module.Basis.reindex_apply]
    exact h₀ _ _ fun x => (s.cellFun_coe x).symm
  refine ⟨c₁.reindex Equiv.ulift, c₀.reindex Equiv.ulift, fun q => ?_⟩
  rw [hb₁, T.cellularChainComplexB_d_cellClass_ballLift R (id : X → X) q q.toSingular
    fun _ => rfl]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hb₀]
  have hface : q.toSingular.comp (stdFace i) = (q.face i).toSingular :=
    ContinuousMap.ext fun x => q.toSingular_stdFace i x
  rw [hface]

end TriangulationB
