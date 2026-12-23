/-
Bases of weight vectors with one lowest vector.
-/
import Canon.Lemmas.StatementNotions.GenusOne.LowestVectors

/-!
# Bases with one lowest vector

The dual of a Weyl module has a basis of weight vectors with one lowest vector
(`StatementNotions.GenusOne.exists_lowest_basis`): the dual of the weight basis of the Weyl module.
-/

open QuantumGroup

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- The duals of the Weyl modules have bases of weight vectors with one lowest vector. -/
theorem exists_lowest_basis (G : ReductiveDatum I Λ) (q : ℂˣ) {x : Λ} (hx : ∀ i, 0 ≤ G.coroot i x) :
    ∃ (V : FreeLusztigRep G ℂ q) (N : ℕ) (b : Module.Basis (Fin N) ℂ V.obj.V)
      (ν : Fin N → I →₀ ℕ) (j₀ : Fin N), (∀ j, ν j = 0 ↔ j = j₀) ∧
      ∀ j, b j ∈ V.obj.weight (-x + Finsupp.linearCombination ℕ G.root (ν j)) := by
  classical
  obtain ⟨w, hw⟩ := G.isFiniteType.exists_isLongestWord
  let n : I → ℕ := fun i => (G.coroot i x).toNat
  have hn : ∀ i, G.coroot i x = n i := fun i => (Int.toNat_of_nonneg (hx i)).symm
  obtain ⟨N, e, deg, top, -, he, hspan, htop, -⟩ :=
    FloerLinks.Webster.exists_weightBasis G.cartan n G.isFiniteType hw
  let M := FloerLinks.Webster.weylModule G n x hn e deg he hspan ℂ q
  have : Module.Finite ℂ M.V := inferInstanceAs (Module.Finite ℂ (Fin N → ℂ))
  let V : FreeLusztigRep G ℂ q := ⟨M.dual, inferInstanceAs (Module.Finite ℂ (Module.Dual ℂ M.V)),
    inferInstanceAs (Module.Free ℂ (Module.Dual ℂ M.V))⟩
  refine ⟨V, N, (Pi.basisFun ℂ (Fin N)).dualBasis, deg, top, fun j => ⟨fun hj => ?_, ?_⟩,
    fun j => ?_⟩
  · -- the highest weight space is a line
    have h1 : e j ∈ Submodule.span (RatFunc ℚ) {e top} :=
      htop ▸ (IntegrableModule.weightSpace_zero G.cartan n).le (hj ▸ he j)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
    by_contra h0
    have h2 := congrArg (e.repr · j) hc
    simp [Finsupp.single_eq_of_ne h0] at h2
  · rintro rfl
    by_contra h0
    have h1 : e.repr (e j) j = 0 := htop ▸ FloerLinks.Webster.repr_eq_zero_of_mem_weightSpace
      G n e deg he (IntegrableModule.vector_mem_weightSpace G.cartan n) h0
    rw [e.repr_self, Finsupp.single_eq_same] at h1
    exact one_ne_zero h1
  · intro z hz u hu
    refine ((Pi.basisFun ℂ (Fin N)).dualBasis_apply j u).trans (hu j fun h => hz ?_)
    rw [← h, neg_add, neg_neg, ← sub_eq_add_neg]
    rfl

end StatementNotions.GenusOne
