/-
The torsions of a space computed on triangulations: the sign and the choice of the lifts.
-/
import Canon.Triangulation.Torsion
import Canon.Lemmas.Triangulation.TwistedBoundary
import Canon.Lemmas.Torsion.MatrixComplex
import Canon.Lemmas.Torsion.TwoTerm

/-!
# The indeterminacy of the torsions computed on triangulations

The torsion of a space with twisted coefficients, computed from a finite triangulation with lifts
of its simplices to the universal covering and an order of the basis
(`TriangulationB.IsSimplicialTorsion`), is determined up to the sign and the determinant of
`ρ g`, for the loop classes `g`.  Here both changes are realized on a non-empty space: the
negative of a torsion is a torsion (exchange two vertices in the order of the basis), and so is
the product of a torsion with the determinant of `ρ g` (move the lift of one vertex by `g`).
-/

universe u

namespace TriangulationB.IsSimplicialTorsion

variable {X : Type*} [TopologicalSpace X] [Nonempty X] {x₀ : X} {F : Type u} [Field F]

/-- On a non-empty space, for a representation of positive rank, the negative of a torsion is a
torsion.  When the twisted chain complex is acyclic the triangulation has an edge, so two
vertices, and exchanging two vectors of the basis of the `0`-chains changes the sign; when it is
not acyclic the torsion is `0`. -/
theorem neg {k : ℕ} {ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin (k + 1)) F}
    {τ : F} (h : IsSimplicialTorsion x₀ ρ τ) : IsSimplicialTorsion x₀ ρ (-τ) := by
  obtain ⟨T, γ, N, e, rfl⟩ := h
  by_cases hC : (T.twistedChainComplex ρ γ).Acyclic
  · -- a vertex, and a `1`-chain whose boundary is a basis vector at it
    obtain ⟨v⟩ := T.nonempty_fin_numVertices
    let p₀ : T.Simplex 0 × Fin (k + 1) :=
      (⟨{v}, T.complex.singleton_mem v, Finset.card_singleton v⟩, 0)
    obtain ⟨y, hy⟩ := Torsion.exists_mulVec_eq_of_acyclic (fun n => T.twistedBoundary ρ γ n)
      (T.twistedBoundary_mul_twistedBoundary ρ γ) hC (Pi.single p₀ 1)
    -- so there is an edge
    have hedge : Nonempty (T.Simplex 1) := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      have h0 : (T.twistedBoundary ρ γ 0).mulVec y = 0 := by
        funext p
        rw [Matrix.mulVec, dotProduct]
        exact Finset.sum_eq_zero fun q _ => (hempty.false q.1).elim
      rw [h0] at hy
      have h1 := congrFun hy p₀
      rw [Pi.zero_apply, Pi.single_eq_same] at h1
      exact zero_ne_one h1
    obtain ⟨q⟩ := hedge
    obtain ⟨a, b, hab, -⟩ := Finset.card_eq_two.1 q.2.2
    have hne : ((⟨{a}, T.complex.singleton_mem a, Finset.card_singleton a⟩ : T.Simplex 0),
        (0 : Fin (k + 1))) ≠ (⟨{b}, T.complex.singleton_mem b, Finset.card_singleton b⟩, 0) :=
      fun h => hab (Finset.singleton_injective (congrArg (fun p => p.1.1) h))
    exact ⟨T, γ, N, _, Torsion.acyclicTorsion_matrixComplex_swap
      (fun n => T.twistedBoundary ρ γ n) (T.twistedBoundary_mul_twistedBoundary ρ γ) e _ _ hne
      T.numVertices (T.eq_zero_of_numVertices_lt e)⟩
  · refine ⟨T, γ, N, e, ?_⟩
    have h0 : T.twistedTorsion ρ γ e = 0 :=
      (Torsion.acyclicTorsion_eq_zero_iff (T.twistedBasis ρ γ e) T.numVertices
        (T.eq_zero_of_numVertices_lt e)).2 hC
    rw [h0, neg_zero]

/-- On a non-empty space, the product of a torsion with the determinant of `ρ g`, for any loop
class `g`, is a torsion: move the lift over the greatest vertex by `g`. -/
theorem det_mul {k : ℕ} {ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F}
    {τ : F} (h : IsSimplicialTorsion x₀ ρ τ) (g : FundamentalGroup X x₀) :
    IsSimplicialTorsion x₀ ρ ((ρ g : Matrix (Fin k) (Fin k) F).det * τ) := by
  obtain ⟨T, γ, N, e, rfl⟩ := h
  have := T.nonempty_fin_numVertices
  obtain ⟨v, hv⟩ := Finite.exists_max (id : Fin T.numVertices → Fin T.numVertices)
  refine ⟨T, moveLift γ (T.vertex v) g, N, e, ?_⟩
  rw [← T.prod_det_liftChangeMatrix_moveLift ρ γ v hv g T.numVertices]
  exact Torsion.acyclicTorsion_matrixComplex_conj (fun n => T.twistedBoundary ρ γ n)
    (T.twistedBoundary_mul_twistedBoundary ρ γ)
    (fun n => T.twistedBoundary ρ (moveLift γ (T.vertex v) g) n)
    (T.twistedBoundary_mul_twistedBoundary ρ (moveLift γ (T.vertex v) g))
    (fun n => T.liftChangeMatrix ρ γ (moveLift γ (T.vertex v) g) n)
    (fun n => T.isUnit_det_liftChangeMatrix ρ γ (moveLift γ (T.vertex v) g) n)
    (fun n => T.liftChangeMatrix_mul_twistedBoundary ρ γ (moveLift γ (T.vertex v) g) n) e
    T.numVertices (T.eq_zero_of_numVertices_lt e)

end TriangulationB.IsSimplicialTorsion
