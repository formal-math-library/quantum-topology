import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Orthonormal
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Strings
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.StringsModule

/-!
# The properties of the words of one degree

The statement that the induction on the degree proves: in degree `η` the word vectors of `f` and
of every `V(λ)` are orthonormal or zero modulo `q`, `P ↦ P v_λ` matches them, and `ẽ_i` sends each
to a word vector or to zero modulo `q`.

## Main definitions

* `Canon.QuantumGroup.IsCrystalDegree`
-/

noncomputable section

namespace Canon

namespace CrystalLattice.IsOrthonormalModQ

variable {ι M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
  {B : LinearMap.BilinForm (RatFunc ℚ) M} {L : Submodule regularAtZero M} {x : ι → M}

/-- Congruent lattice vectors have congruent norms. -/
lemma isSmall_sub_of_congr (h : IsOrthonormalModQ B L x) {y z : M} (hy : y ∈ L) (hz : z ∈ L)
    (hyz : y - z ∈ qMul L) : IsSmall (B y y - B z z) := by
  convert (h.bilin_isSmall_left hyz hy).add (h.bilin_isSmall_right hz hyz) using 1
  simp only [map_sub, LinearMap.sub_apply]
  ring

/-- The members of norm not divisible by `q` have norm congruent to one. -/
lemma isSmall_norm_sub_one (h : IsOrthonormalModQ B L x) {a : ι} (ha : x a ∉ qMul L) :
    IsSmall (B (x a) (x a) - 1) :=
  (h.zeroOrOne a a).resolve_left fun hs => ha (h.null a hs)

end CrystalLattice.IsOrthonormalModQ

namespace QuantumGroup

open CrystalLattice

variable {I : Type*} (D : CartanDatum I)

/-- In degree `η` the word vectors of `f` and of every `V(λ)` are orthonormal or zero
modulo `q`. -/
structure IsLatticeDegree (η : I →₀ ℕ) : Prop where
  orthonormal : IsOrthonormalModQ (NegativeHalf.form D) (NegativeHalf.latticePart D η)
    fun w : {w : List I // NegativeHalf.wordWeight w = η} => NegativeHalf.wordVector D w.1
  orthonormal_module : ∀ n : I → ℕ, IsOrthonormalModQ (polarisation D n) (latticePart D n η)
    fun w : {w : List I // NegativeHalf.wordWeight w = η} => wordVector D n w.1

/-- The properties of the words of weight `η` that the induction carries. -/
structure IsCrystalDegree (η : I →₀ ℕ) : Prop extends IsLatticeDegree D η where
  proj_sub : ∀ (n : I → ℕ) (w : List I), NegativeHalf.wordWeight w = η →
    projHighestWeight D n (NegativeHalf.wordVector D w) - wordVector D n w ∈
      qMul (latticePart D n η)
  kashiwaraE_mem : ∀ (i : I) (ν : I →₀ ℕ), Finsupp.single i 1 + ν = η →
    ∀ w, NegativeHalf.wordWeight w = η →
      NegativeHalf.kashiwaraE D i (NegativeHalf.wordVector D w) ∈
          qMul (NegativeHalf.latticePart D ν) ∨
        ∃ v, NegativeHalf.wordWeight v = ν ∧
          NegativeHalf.kashiwaraE D i (NegativeHalf.wordVector D w) -
            NegativeHalf.wordVector D v ∈ qMul (NegativeHalf.latticePart D ν)
  kashiwaraE_mem_module : ∀ (n : I → ℕ) (i : I) (ν : I →₀ ℕ), Finsupp.single i 1 + ν = η →
    ∀ w, NegativeHalf.wordWeight w = η →
      (highestWeightModule_isIntegrable D n).kashiwaraE i (wordVector D n w) ∈
          qMul (latticePart D n ν) ∨
        ∃ v, NegativeHalf.wordWeight v = ν ∧
          (highestWeightModule_isIntegrable D n).kashiwaraE i (wordVector D n w) -
            wordVector D n v ∈ qMul (latticePart D n ν)

variable {D}

instance finite_wordsOfWeight (η : I →₀ ℕ) :
    Finite {w : List I // NegativeHalf.wordWeight w = η} :=
  (NegativeHalf.finite_words η).to_subtype

lemma IsLatticeDegree.mem_span {η : I →₀ ℕ} (h : IsLatticeDegree D η) {v : NegativeHalf D}
    (hv : v ∈ NegativeHalf.weightSpace η) : v ∈ Submodule.span (RatFunc ℚ) (Set.range
      fun w : {w : List I // NegativeHalf.wordWeight w = η} =>
        NegativeHalf.wordVector D w.1) := by
  rw [← NegativeHalf.span_latticePart, ← h.orthonormal.span_eq,
    Submodule.span_span_of_tower] at hv
  exact hv

lemma IsLatticeDegree.mem_span_module {η : I →₀ ℕ} (h : IsLatticeDegree D η) {n : I → ℕ}
    {v : HighestWeightModule D n} (hv : v ∈ degreeSpace D n η) :
    v ∈ Submodule.span (RatFunc ℚ) (Set.range
      fun w : {w : List I // NegativeHalf.wordWeight w = η} => wordVector D n w.1) := by
  rw [← span_latticePart, ← (h.orthonormal_module n).span_eq, Submodule.span_span_of_tower] at hv
  exact hv

end QuantumGroup

end Canon

end
