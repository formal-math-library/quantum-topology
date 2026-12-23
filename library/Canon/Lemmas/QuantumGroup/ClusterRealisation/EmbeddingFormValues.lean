/-
The values of the form of the disc that make the images of the generators path sums.
-/
import Canon.Lemmas.QuantumGroup.ClusterRealisation.EmbeddingInjective
import Canon.Lemmas.QuantumGroup.ClusterRealisation.DiscPathValues

/-!
# Form values on the paths of the disc

The values of the form on initial segments of paths of one system give the vanishing between
distant paths and the values `±1` between neighbouring ones that injectivity needs.
-/

namespace QuantumGroup.ClusterRealisation

open Cluster TypeAStraightening

/-- The paths of the disc have the values needed for injectivity. -/
theorem hasPathFormValues (n : ℕ) [NeZero n] : HasPathFormValues n := by
  refine ⟨fun s l l' h1 h2 t ht r hr => ?_, fun s l hl t ht r hr => ?_⟩
  · simp only [pathRange, Finset.mem_Ico] at ht hr
    rw [discPartial_eq s (l := l) (by omega) (by omega),
      discPartial_eq s (l := l') h2 (by omega),
      show (t + l + 2).toNat = (t + l + 1).toNat + 1 by omega,
      show (r + l' + 2).toNat = (r + l' + 1).toNat + 1 by omega]
    exact form_pathExponent_far s _ _ (Or.inl h1) (by simp only; omega) (by simp only; omega)
  · simp only [pathRange, Finset.mem_Ico] at ht hr
    rw [discPartial_eq s (l := l + 1) hl (by omega), discPartial_eq s (l := l) (by omega) (by omega),
      show (r + (l + 1 : ℕ) + 2).toNat = (r + (l + 1 : ℕ) + 1).toNat + 1 by omega,
      show (t + l + 2).toNat = (t + l + 1).toNat + 1 by omega,
      form_pathExponent_succ s _ _ rfl (by simp only; omega) (by simp only; omega)]
    simp only
    unfold IsBelow
    split_ifs <;> omega

end QuantumGroup.ClusterRealisation
