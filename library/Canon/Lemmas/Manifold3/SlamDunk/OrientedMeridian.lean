import Canon.Lemmas.Knot.MeridianPair
import Canon.Lemmas.Knot.SphereFramingLinking

/-!
# Tubes that preserve orientation

* `Knot.Tube.exists_preservesOrientation_eq`: reflecting the discs of the negative components of a
  tube gives a tube that preserves orientation.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Knot

variable {n : ℕ}

namespace Tube

variable {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- Reflecting the discs of the negative components of a tube gives a tube that preserves
orientation. -/
theorem exists_preservesOrientation_eq (T : Tube L) :
    ∃ T' : Tube L, T'.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      ∀ i, T' i = T i ∨ T' i = T.conj i := by
  classical
  let T' : Tube L :=
    { toFun := fun i => if (T.meridianPair i).sphereLinkingNumber 0 1 = 1 then T i else T.conj i
      contMDiff' := fun i => by split_ifs; exacts [T.contMDiff i, T.conj.contMDiff i]
      periodic' := fun i => by split_ifs; exacts [T.periodic i, T.conj.periodic i]
      mfderiv_injective' := fun i p => by
        by_cases hi : (T.meridianPair i).sphereLinkingNumber 0 1 = 1
        · rw [if_pos hi]; exact T.mfderiv_injective i p
        · rw [if_neg hi]; exact T.conj.mfderiv_injective i p
      injective' := fun i j s t w w' h => by
        have hij : i = j := by
          split_ifs at h <;> exact (T.injective h).1
        subst hij
        split_ifs at h
        exacts [T.injective h, T.conj.injective h]
      core' := fun i t => by split_ifs; exacts [T.core i t, T.conj.core i t] }
  refine ⟨T', ?_, fun i => (em _).imp (fun h => if_pos h) fun h => if_neg h⟩
  rw [preservesOrientation_sphere_iff_sphereLinkingNumber_meridianPair]
  intro i
  by_cases hi : (T.meridianPair i).sphereLinkingNumber 0 1 = 1
  · rw [show T'.meridianPair i = T.meridianPair i from Link.ext fun j t => by
      revert j
      refine Fin.forall_fin_two.2 ⟨rfl, ?_⟩
      exact congrFun (if_pos hi) _]
    exact hi
  · rw [show T'.meridianPair i = T.conj.meridianPair i from Link.ext fun j t => by
      revert j
      refine Fin.forall_fin_two.2 ⟨rfl, ?_⟩
      exact congrFun (if_neg hi) _,
      meridianPair_conj, Link.sphereLinkingNumber_reorient_of_ne _ (by simp)]
    obtain ⟨ε, hε, -, hm, -⟩ := T.exists_sign_frameDet_sphereLinkingNumber i
    rw [hm] at hi ⊢
    rcases hε with rfl | rfl
    · exact absurd rfl hi
    · norm_num

end Tube

end Knot

end
