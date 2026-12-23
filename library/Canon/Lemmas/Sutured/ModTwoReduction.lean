/-
Signed counts of disks reduced modulo two.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign
import Canon.Sutured.Floer

/-!
# Signed counts reduced modulo two

Where the classes with disks are finitely many, each has finitely many disks and every disk has a
sign, the signed number of disks is congruent to their number modulo two.  So the differential
over the field with two elements is then the reduction of the one over the integers.

## Main results

* `HeegaardFloer.CoherentOrientation.intCast_signedCount_eq_diskCount`: the congruence.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace HeegaardFloer.CoherentOrientation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {X : Type*}
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {q : (Fin d → S) → X} {a b : Fin d → Set S}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}

/-- The signed count of finitely many signed disks reduces modulo two to the count of disks. -/
theorem intCast_signedCount_eq_diskCount
    (o : CoherentOrientation 𝒥 (torus.model q a) (torus.model q b))
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (x y : ↥(torus.model q a ∩ torus.model q b))
    (P : WhitneyClass (torus.model q a) (torus.model q b) (x : X) y → Prop)
    (hμ : ∀ φ, P φ → HasClassMaslovIndex q a b φ 1)
    (hφ : {φ | P φ ∧ (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model q a) (torus.model q b)
      (x : X) y φ).Nonempty}.Finite)
    (hO : ∀ φ, P φ → (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model q a) (torus.model q b)
      (x : X) y φ).Finite)
    (hs : ∀ φ, P φ → ∀ O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model q a)
      (torus.model q b) (x : X) y φ, o.diskSign J φ O = 1 ∨ o.diskSign J φ O = -1) :
    ((o.signedCount J x y P : ℤ) : ZMod 2) = diskCount q a b J (x : X) (y : X) P := by
  classical
  set m := fun φ : WhitneyClass (torus.model q a) (torus.model q b) (x : X) y =>
    unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model q a) (torus.model q b) (x : X) y φ
  have key : ∀ φ, ((if P φ then ∑ᶠ O ∈ m φ, o.diskSign J φ O else 0 : ℤ) : ZMod 2) =
      if HasClassMaslovIndex q a b φ 1 ∧ P φ then ((m φ).ncard : ZMod 2) else 0 := by
    intro φ
    by_cases hP : P φ
    · rw [if_pos hP, if_pos ⟨hμ φ hP, hP⟩, finsum_mem_eq_finite_toFinset_sum _ (hO φ hP),
        Int.cast_sum, Finset.sum_congr rfl fun O hO' => ?_, Finset.sum_const,
        Set.ncard_eq_toFinset_card _ (hO φ hP), nsmul_one]
      rcases hs φ hP O ((hO φ hP).mem_toFinset.1 hO') with e | e <;> rw [e]
      · exact Int.cast_one
      · norm_num
        decide
    · simp [hP]
  have hfin : (Function.support fun φ => if P φ then ∑ᶠ O ∈ m φ, o.diskSign J φ O else 0).Finite :=
    hφ.subset fun φ h => by
      by_cases hP : P φ
      · refine ⟨hP, ?_⟩
        by_contra hne
        rw [Set.not_nonempty_iff_eq_empty] at hne
        exact h (by simp [m, hne])
      · exact absurd (if_neg hP) h
  unfold signedCount diskCount
  refine (AddMonoidHom.map_finsum (Int.castAddHom (ZMod 2)) hfin).trans ?_
  exact finsum_congr key

end HeegaardFloer.CoherentOrientation
