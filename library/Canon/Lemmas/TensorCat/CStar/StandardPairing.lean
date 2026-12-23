import Canon.Lemmas.TensorCat.CStar.Dimension
import Canon.Lemmas.TensorCat.CStar.NormalizedPairing
import Canon.Lemmas.TensorCat.CStar.PairingSum

/-!
# C*-fusion categories: standard solutions of the conjugate equations

Every object `a` of a unitary fusion category in the sense of C*-categories has an exact pairing
with an object `a'`, with coevaluation `η : 𝟙 ⟶ a ⊗ a'` and evaluation `ε : a' ⊗ a ⟶ 𝟙`, whose
right trace `x ↦ η ≫ (x ⊗ 𝟙) ≫ η†` and left trace `x ↦ ε† ≫ (𝟙 ⊗ x) ≫ ε` are both the trace
of the endomorphisms of `a` weighted by the Frobenius–Perron dimensions
(`TensorCat.exists_exactPairing_fpTrace`).  In the language of Longo and Roberts, `R̄ = η` and
`R = ε†` form a standard solution of the conjugate equations of `a`, and the dimension of `a` that
it defines is the Frobenius–Perron dimension.

The pairing is the orthogonal sum of normalised pairings of the simple summands of `a`
(`TensorCat.exists_exactPairing_trace_eq_wTrace`); the norms of the normalised pairings are the
Frobenius–Perron dimensions by `TensorCat.FPdim_out_eq_of_exactPairing`.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace TensorCat

open DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- Every object `a` of a unitary fusion category in the sense of C*-categories has an exact
pairing whose right and left traces (`TensorCat.rightTr`, `TensorCat.leftTr`) are the trace of
the endomorphisms of `a` weighted by the Frobenius–Perron dimensions. -/
theorem exists_exactPairing_trace_eq_fpTrace (a : C) :
    ∃ (a' : C) (p : ExactPairing a a'), rightTr p = fpTrace a ∧ leftTr p = fpTrace a := by
  choose dc P w _ hη hε using exists_simpleClass_exactPairing_normalized (C := C)
  have hw : w = fun i : SimpleClass C => FPdim i.out :=
    funext fun i => (FPdim_out_eq_of_exactPairing (fun i => (dc i).out) P w hη hε i).symm
  subst hw
  exact exists_exactPairing_trace_eq_wTrace dc P _ hη hε a

/-- **Standard solutions of the conjugate equations.** Every object `a` of a unitary fusion
category in the sense of C*-categories has an exact pairing with an object `a'`, with
coevaluation `η : 𝟙 ⟶ a ⊗ a'` and evaluation `ε : a' ⊗ a ⟶ 𝟙`, such that for every endomorphism
`x` of `a` both `η ≫ (x ⊗ 𝟙) ≫ η†` and `ε† ≫ (𝟙 ⊗ x) ≫ ε` are the multiple of the identity of
the unit object by the trace of `x` weighted by the Frobenius–Perron dimensions. -/
theorem exists_exactPairing_fpTrace (a : C) :
    ∃ (a' : C) (p : ExactPairing a a'),
      (∀ x : a ⟶ a,
        p.coevaluation' ≫ x ▷ a' ≫ dagger p.coevaluation' = fpTrace a x • 𝟙 (𝟙_ C)) ∧
      (∀ x : a ⟶ a,
        dagger p.evaluation' ≫ a' ◁ x ≫ p.evaluation' = fpTrace a x • 𝟙 (𝟙_ C)) := by
  obtain ⟨a', p, hr, hl⟩ := exists_exactPairing_trace_eq_fpTrace a
  exact ⟨a', p, fun x => by rw [← rightTr_smul_id, hr], fun x => by rw [← leftTr_smul_id, hl]⟩

end TensorCat
