/-
Closed observables with a given first coefficient.
-/
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.Triangular

/-!
# Closed observables with a given first coefficient

The differential of a local L∞ algebra does not lower the polynomial degree, and its part that keeps
this degree is the derivation of the linear bracket.  If every functional of cohomological degree
`d + 1` on which this derivation vanishes is the derivation of one of degree `d`, then every
functional of degree `d` on which it vanishes is the first coefficient of a closed observable: the
others are found one polynomial degree after another.

## Main results

* `BVTheory.LInfinityTheory.exists_ceDifferential_eq_zero`: the closed observable.
-/

open scoped Manifold ContDiff
open TopologicalSpace

noncomputable section

universe u

namespace BVTheory.LInfinityTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] (T : LInfinityTheory n M)

/-- **Closed observables with a given first coefficient.** -/
theorem exists_ceDifferential_eq_zero {U : Opens M} {d : ℤ}
    (hac : ∀ (m : ℕ), ∀ F ∈ observableTerms T.bundle m (U : Set M) (d + 1),
      opDerivationSmooth (T.bracket 1).toFieldOp F = 0 →
        ∃ G ∈ observableTerms T.bundle m (U : Set M) d,
          opDerivationSmooth (T.bracket 1).toFieldOp G = F)
    {k : ℕ} {G : Functional T.bundle k} (hG : G ∈ observableTerms T.bundle k (U : Set M) d)
    (hQ : opDerivationSmooth (T.bracket 1).toFieldOp G = 0) :
    ∃ O ∈ T.observables U d, (∀ j < k, O j = 0) ∧ O k = G ∧ T.ceDifferential O = 0 := by
  have hA := T.observables_isCommDGAlgebraOn U
  -- observables that are closed up to the polynomial degree `k + m`
  let Inv : ℕ → Jet T.bundle → Prop := fun m P => P ∈ T.observables U d ∧ (∀ j < k, P j = 0) ∧
    P k = G ∧ ∀ j ≤ k + m, T.ceDifferential P j = 0
  have hzero : Inv 0 (Pi.single k G) := by
    refine ⟨T.single_mem_observables hG, fun j hj => Pi.single_eq_of_ne hj.ne G,
      Pi.single_eq_same k G, fun j hj => ?_⟩
    rcases hj.lt_or_eq with hj | rfl
    · exact T.ceDifferential_eq_zero (T.single_mem_observables hG)
        (fun i hi => Pi.single_eq_of_ne hi.ne G) hj
    · rw [T.ceDifferential_single hG, hQ]
  have hstep : ∀ m P, Inv m P → ∃ g, Inv (m + 1) (P - Pi.single (k + m + 1) g) := by
    rintro m P ⟨hP, hlow, hk, hd⟩
    obtain ⟨g, hg, hge⟩ := hac (k + m + 1) (T.ceDifferential P (k + m + 1))
      (T.mem_observables_iff.1 (hA.d_mem d P hP) _) (by
        rw [← T.ceDifferential_leading (hA.d_mem d P hP) fun j hj => hd j (by omega),
          hA.d_d d P hP, Pi.zero_apply])
    refine ⟨g, T.mem_observables_iff.2 fun j => sub_mem (T.mem_observables_iff.1 hP j)
      (T.mem_observables_iff.1 (T.single_mem_observables hg) j), fun j hj => ?_, ?_, fun j hj => ?_⟩
    · rw [Pi.sub_apply, hlow j hj, Pi.single_eq_of_ne (by omega), sub_zero]
    · rw [Pi.sub_apply, hk, Pi.single_eq_of_ne (by omega), sub_zero]
    · rw [T.ceDifferential_sub, Pi.sub_apply]
      rcases (show j ≤ k + m + 1 from hj).lt_or_eq with hj | rfl
      · rw [hd j (by omega), T.ceDifferential_eq_zero (T.single_mem_observables hg)
          (fun i hi => Pi.single_eq_of_ne hi.ne g) hj, sub_zero]
      · rw [T.ceDifferential_single hg, hge, sub_self]
  choose g hg using hstep
  let seq : (m : ℕ) → {P // Inv m P} := fun m =>
    Nat.rec ⟨_, hzero⟩ (fun m P => ⟨_, hg m P.1 P.2⟩) m
  have hseq : ∀ m j, j ≤ k + m → (seq (m + 1)).1 j = (seq m).1 j := fun m j hj => by
    change ((seq m).1 - Pi.single (k + m + 1) (g m (seq m).1 (seq m).2) : Jet T.bundle) j = _
    rw [Pi.sub_apply, Pi.single_eq_of_ne (by omega), sub_zero]
  have hlim : ∀ m j, j ≤ m → (seq m).1 j = (seq j).1 j := fun m j hj => by
    induction m, hj using Nat.le_induction with
    | base => rfl
    | succ m hm ih => rw [hseq m j (by omega), ih]
  refine ⟨fun j => (seq j).1 j, T.mem_observables_iff.2 fun j =>
    T.mem_observables_iff.1 (seq j).2.1 j, fun j hj => (seq j).2.2.1 j hj, (seq k).2.2.2.1,
    funext fun m => ?_⟩
  rw [T.ceDifferential_congr (m := m) (B := (seq (m + 1)).1) fun j hj => (hlim _ j hj).symm]
  exact (seq (m + 1)).2.2.2.2 m (by omega)

end BVTheory.LInfinityTheory
