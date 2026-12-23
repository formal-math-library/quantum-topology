/-
Homotopies for the infinitesimal translations of classical observables.
-/
import Canon.Lemmas.FieldTheory.BV.CESquare
import Canon.Lemmas.FieldTheory.BV.Insertion.Leibniz
import Canon.Lemmas.RefinedNotions.LocalConstancy.ElementDerivation
import Canon.Lemmas.RefinedNotions.LocalConstancy.Partial
import Canon.Lemmas.RefinedNotions.LocalConstancy.ValueProbe

/-!
# Homotopies for the infinitesimal translations

Operators of degree `-1` act on classical observables by derivations of degree `-1`.  When the
operators graded commute these derivations do, and when the commutators of the operators with the
brackets are the derivatives along the axes they are homotopies for the infinitesimal translations.

## Main results

* `BVTheory.coderivation_anticomm`: derivations of degree `-1` that anticommute.
* `BVTheory.LInfinityTheory.ceDifferential_add_coderivation`: Cartan's formula.
* `BVTheory.LInfinityTheory.exists_trivialisingHomotopy`: the homotopies for the translations.
-/

open scoped Manifold ContDiff Topology
open TopologicalSpace

noncomputable section

universe u

namespace BVTheory

section

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {U : Set M} {d : ℤ}
  {P Q : (k : ℕ) → MultiOp E k}

/-- Operators of degree `-1` that graded commute act by derivations that anticommute. -/
theorem coderivation_anticomm (hP : ∀ k, IsInsertion (-1) (P k)) (hQ : ∀ k, IsInsertion (-1) (Q k))
    (hPU : ∀ k, ∃ C ⊆ U, IsCompact C ∧
      ∀ z c, distSupport (evalFunctional (P k) z c) ⊆ Set.univ.pi fun _ => insert z C)
    (hQU : ∀ k, ∃ C ⊆ U, IsCompact C ∧
      ∀ z c, distSupport (evalFunctional (Q k) z c) ⊆ Set.univ.pi fun _ => insert z C)
    (h : ∀ q s, IsSmoothKernel s → compositeFamily P Q q s + compositeFamily Q P q s = 0)
    {O : Jet E} (hO : IsClassicalObservable U d O) :
    coderivation (-1) Q (coderivation (-1) P O) = -coderivation (-1) P (coderivation (-1) Q O) := by
  have h := coderivation_commutator hP hQ hPU hQU (R := fun _ => 0)
    (fun k => isInsertion_zero _ k) (fun q s hs => by
      rw [show (-1 : ℤ) * -1 = 1 from rfl, zpow_one, neg_one_smul, ← neg_add', h q s hs, neg_zero]
      rfl) hO
  rw [coderivation_zero_family _ hO] at h
  simpa [← eq_neg_iff_add_eq_zero] using h

end

namespace LInfinityTheory

section

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] [T2Space M] [IsManifold (𝓡 n) ∞ M] (T : LInfinityTheory n M) {U : Set M}
  {d : ℤ} {P R : (k : ℕ) → MultiOp T.bundle k}

/-- **Cartan's formula**: the commutator of the Chevalley–Eilenberg differential and the derivation
of operators of degree `-1` is the derivation of their commutator with the brackets. -/
theorem ceDifferential_add_coderivation (hP : ∀ k, IsInsertion (-1) (P k))
    (hPU : ∀ k, ∃ C ⊆ U, IsCompact C ∧
      ∀ z c, distSupport (evalFunctional (P k) z c) ⊆ Set.univ.pi fun _ => insert z C)
    (hR : ∀ k, IsInsertion 0 (R k))
    (h : ∀ q s, IsSmoothKernel s →
      compositeFamily T.bracket P q s + compositeFamily P T.bracket q s = -R q s)
    {O : Jet T.bundle} (hO : IsClassicalObservable U d O) :
    T.ceDifferential (coderivation (-1) P O) + coderivation (-1) P (T.ceDifferential O) =
      coderivation 0 R O := by
  have h := coderivation_commutator T.isInsertion_bracket hP T.exists_compact_bracket hPU hR
    (fun q s hs => by
      rw [← neg_neg (R q s), ← h q s hs]
      simp [sub_eq_add_neg, add_comm]) hO
  rw [← T.ceDifferential_eq_coderivation, ← T.ceDifferential_eq_coderivation] at h
  simpa [add_comm] using h

end

variable {n : ℕ} {T : LInfinityTheory n (EuclideanSpace ℝ (Fin n))}
  {F : PrefactorizationAlgebra ℝ (EuclideanSpace ℝ (Fin n))}
  {e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle}

/-- **Homotopies for the translations.**  When operators `P i` of degree `-1` graded commute and
their commutators with the brackets are the derivatives along the axes, the derivations of
observables by the `P i` are homotopies for the infinitesimal translations. -/
theorem exists_trivialisingHomotopy (hF : T.IsObservablesAlgebra F e)
    (hE : ∀ x, T.bundle.proj x = 1) (τ : F.TranslationAction (valueProbe e))
    (hτ : ∀ i U p a, e U p ((τ.deriv i).app U (add_zero p) a) =
      coderivation 0 (partialFamily (EuclideanSpace.single i 1)) (e U p a))
    {P : Fin n → (k : ℕ) → MultiOp T.bundle k} (hP : ∀ i k, IsInsertion (-1) (P i k))
    (hPU : ∀ i (V : Set (EuclideanSpace ℝ (Fin n))) k, ∃ C ⊆ V, IsCompact C ∧
      ∀ z c, distSupport (evalFunctional (P i k) z c) ⊆ Set.univ.pi fun _ => insert z C)
    (hPP : ∀ i j q s, IsSmoothKernel s →
      compositeFamily (P i) (P j) q s + compositeFamily (P j) (P i) q s = 0)
    (hPT : ∀ i q s, IsSmoothKernel s →
      compositeFamily T.bracket (P i) q s + compositeFamily (P i) T.bracket q s =
        -partialFamily (EuclideanSpace.single i 1) q s) :
    ∃ H : τ.TrivialisingHomotopy, ∀ i U p q (h : p + -1 = q) a,
      e U q ((H.η i).app U h a) = coderivation (-1) (P i) (e U p a) := by
  let η : Fin n → F.Derivation (-1) := fun i =>
    hF.derivation (-1) (coderivationLinear (-1) (P i))
      (fun U p x hx => coderivation_mem (hP i) (hPU i U) hx)
      fun U p q x hx y hy => coderivation_observableMul (hP i) (hPU i U) hx hy
  have hη : ∀ i U p q (h : p + -1 = q) a,
      e U q ((η i).app U h a) = coderivation (-1) (P i) (e U p a) :=
    fun i U p q h a => hF.apply_derivation _ _ _ _ U h a
  refine ⟨⟨η, fun i U p q h => ?_, fun i j U p q r h h' a => ?_, fun i U p q r h h' a => ?_⟩, hη⟩
  · exact isScalarlyBoundedMap_valueProbe (S := {O | IsClassicalObservable (U : Set _) p O})
      (fun a => hF.apply_mem a) (hη i U p q h)
      (isScalarlyBoundedMap_coderivation U.isOpen (hP i) (hPU i))
  · refine hF.injective U r ?_
    rw [map_neg, hη, hη, hη, hη]
    exact coderivation_anticomm (hP j) (hP i) (hPU j U) (hPU i U) (hPP j i) (hF.apply_mem a)
  · obtain rfl : p = q + 1 := by omega
    obtain rfl : r = q + 1 + 1 := by omega
    refine hF.injective U (q + 1) ?_
    rw [map_add, hτ, hη, hF.map_d, hF.map_d, hη]
    exact T.ceDifferential_add_coderivation (hP i) (hPU i U) (isInsertion_partialFamily _ hE)
      (hPT i) (hF.apply_mem a)

end LInfinityTheory

end BVTheory
