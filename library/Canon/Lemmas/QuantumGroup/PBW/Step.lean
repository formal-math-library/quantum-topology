/-
The inductive step of the PBW theorem: derivation-stable subspaces and the maps
`(b_n) ↦ ∑ E_i ^ n * T_i b_n`, `(b_n) ↦ ∑ T_i b_n * E_i ^ n`.
-/
import Canon.Lemmas.QuantumGroup.PBW.Stability
import Canon.Lemmas.QuantumGroup.PBW.OrderedMonomials

/-!
# The inductive step of the PBW theorem

Let `U` be the quantum group of the root lattice datum of a Cartan datum, `q` not a root of
unity.  The subspaces of `U` underlying the derivation-stable subalgebras
(`Uq.IsDerStableSubmodule`) form a class that contains the line of `1`, consists of
multiplicatively closed subspaces of `U⁺`, and is stable under the step of the PBW induction:
if `B` is in the class and has no nonzero element of degree `α_i`, and `T_i` is a braid
operator, then the maps `(b_n) ↦ ∑ E_i ^ n * T_i b_n` and `(b_n) ↦ ∑ T_i b_n * E_i ^ n` on
finitely supported families in `B` are injective and have the same range, which is again in the
class.

## Main results

* `Uq.isDerStableSubmodule_span_one`, `Uq.IsDerStableSubmodule.le_posPart`,
  `Uq.IsDerStableSubmodule.mul_mem`: the class and its first properties.
* `Uq.IsDerStableSubmodule.step`: the inductive step.
-/

noncomputable section

namespace QuantumGroup

namespace Uq

open OrderedMonomial

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

variable (q C) in
/-- A subspace of the quantum group of the root lattice datum underlies a derivation-stable
subalgebra: it is a subalgebra of the positive part, graded and stable under the skew
derivations `derR j`. -/
def IsDerStableSubmodule (B : Submodule k (Uq k q (RootDatum.rootLattice C))) : Prop :=
  ∃ B' : Subalgebra k (Uq k q (RootDatum.rootLattice C)), IsDerStable q C B' ∧
      Subalgebra.toSubmodule B' = B

/-- The line of `1` underlies a derivation-stable subalgebra. -/
theorem isDerStableSubmodule_span_one (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hrad : ∀ x ∈ Words.radical q C,
      Words.eval (k := k) (E k q (RootDatum.rootLattice C)) x = 0) :
    IsDerStableSubmodule q C (Submodule.span k {(1 : Uq k q (RootDatum.rootLattice C))}) :=
  ⟨⊥, isDerStable_bot hq hrad, by rw [Algebra.toSubmodule_bot, Submodule.one_eq_span]⟩

namespace IsDerStableSubmodule

variable {B : Submodule k (Uq k q (RootDatum.rootLattice C))}

/-- A subspace underlying a derivation-stable subalgebra lies in the positive part. -/
theorem le_posPart (h : IsDerStableSubmodule q C B) :
    B ≤ Subalgebra.toSubmodule (posPart k q (RootDatum.rootLattice C)) := by
  obtain ⟨B', hB', rfl⟩ := h
  intro x hx
  exact mem_adjoin_E_of_mem_posSub (hB'.mem_posSub x hx)

/-- A subspace underlying a derivation-stable subalgebra is stable under multiplication. -/
theorem mul_mem (h : IsDerStableSubmodule q C B) {x y : Uq k q (RootDatum.rootLattice C)}
    (hx : x ∈ B) (hy : y ∈ B) :
    x * y ∈ B := by
  obtain ⟨B', _, rfl⟩ := h
  exact Subalgebra.mul_mem B' hx hy

/-- **The inductive step of the PBW theorem.**  Let `B` underlie a derivation-stable
subalgebra without nonzero elements of degree `α_i`, and let the algebra map `T i` be a braid
operator.  Then the maps `(b_n) ↦ ∑ E_i ^ n * T_i b_n` and `(b_n) ↦ ∑ T_i b_n * E_i ^ n` on the
finitely supported families in `B` are injective and have the same range, which again underlies
a derivation-stable subalgebra. -/
theorem step (h : IsDerStableSubmodule q C B) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hrad : ∀ x ∈ Words.radical q C,
      Words.eval (k := k) (E k q (RootDatum.rootLattice C)) x = 0)
    (T : I → Uq k q (RootDatum.rootLattice C) →ₐ[k] Uq k q (RootDatum.rootLattice C)) (i : I)
        (Te : Uq k q (RootDatum.rootLattice C) ≃ₐ[k] Uq k q (RootDatum.rootLattice C))
        (hTe : ∀ x, T i x = Te x)
    (hT : IsBraidOp q C Te i)
    (hi : ∀ x ∈ B, x ∈ gradedPart k q (RootDatum.rootLattice C) (Finsupp.single i 1) → x = 0) :
    IsDerStableSubmodule q C
        (LinearMap.range (stepL (E k q (RootDatum.rootLattice C)) T i B)) ∧
      LinearMap.range (stepL (E k q (RootDatum.rootLattice C)) T i B) =
        LinearMap.range (stepR (E k q (RootDatum.rootLattice C)) T i B) ∧
      Function.Injective (stepL (E k q (RootDatum.rootLattice C)) T i B) ∧
      Function.Injective (stepR (E k q (RootDatum.rootLattice C)) T i B) := by
  obtain ⟨B', hB', rfl⟩ := h
  have hker := eval_E_eq_zero_iff hq hrad
  have hBL : ∀ b ∈ B', b ∈ kerL q (RootDatum.rootLattice C) i := fun b hb =>
    hB'.le_kerL hq hrad i (fun u hu hdeg => hi u hu (by
      rwa [LatticeDatum.rootLattice_root] at hdeg)) hb
  have hL : LinearMap.range (stepL (E k q (RootDatum.rootLattice C)) T i
      (Subalgebra.toSubmodule B')) = Subalgebra.toSubmodule (braidClosure Te i B') := by
    rw [range_stepL, braidClosure_eq_span_left hT hq hrad hB' hBL]
    congr 1
    ext z
    simp only [Set.mem_ofPred_eq, hTe, Subalgebra.mem_toSubmodule]
  have hR : LinearMap.range (stepR (E k q (RootDatum.rootLattice C)) T i
      (Subalgebra.toSubmodule B')) = Subalgebra.toSubmodule (braidClosure Te i B') := by
    rw [range_stepR, braidClosure_eq_span_right hT hq hrad hB' hBL]
    congr 1
    ext z
    simp only [Set.mem_ofPred_eq, hTe, Subalgebra.mem_toSubmodule]
  refine ⟨⟨braidClosure Te i B', hB'.braidClosure hT hq hrad hBL, hL.symm⟩, hL.trans hR.symm,
    ?_, ?_⟩
  · refine injective_stepL i _ fun N y hy hsum n hn => ?_
    have h1 := eq_zero_of_sum_E_pow_mul hq hker i N (fun n => T i (y n))
      (fun n => by rw [hTe]; exact hT.map_mem_kerR (hBL _ (hy n))) hsum n hn
    rw [hTe] at h1
    exact (map_eq_zero_iff Te Te.injective).mp h1
  · refine injective_stepR i _ fun N y hy hsum n hn => ?_
    have h1 := eq_zero_of_sum_mul_E_pow hq hker i N (fun n => T i (y n))
      (fun n => by rw [hTe]; exact hT.map_mem_kerR (hBL _ (hy n))) hsum n hn
    rw [hTe] at h1
    exact (map_eq_zero_iff Te Te.injective).mp h1

end IsDerStableSubmodule

end Uq

end QuantumGroup
