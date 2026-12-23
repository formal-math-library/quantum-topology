/-
The singular Alexander theorem: the resolutions of a singular knot are the closures of the braid
words of one marked word.
-/
import Canon.Lemmas.Braid.HolonomyClosure
import Canon.Lemmas.Braid.MarkedFamily
import Canon.Lemmas.PLAlexander.LensFamily
import Canon.Lemmas.Vassiliev.LensFamily.Main
import Canon.Lemmas.Vassiliev.SingularNormalForm

/-!
# The singular Alexander theorem

Alexander's theorem says that every link is the closure of a braid. Its form for singular knots:
a singular knot with `k` double points is the closure of a singular braid. Here it is stated for
the resolutions: a singular knot `K` with `k` double points has a positive resolution `T` and a
braid word with `k` marked letters such that, for every choice `ε` of signs, the knot `T ε` is
the closure of the braid word in which the letter with the mark `l` has the sign `ε l`.

The proof puts the singular knot into a normal form at its double points
(`Vassiliev.exists_isWindowed_of_singularLink`), inscribes a polygonal knot with `k` lenses
whose corners are the resolutions (`Vassiliev.exists_isLensFamily`), braids all corners by the
same moves of Alexander, away from the lenses (`PolyLink.IsLensFamily.exists_isMarkedFamily`),
and reads the braids of the corners from their common projection
(`PolyLink.IsMarkedFamily.exists_markedWord`).

## Main result

* `Vassiliev.exists_markedWord_isPositiveResolution_of_knot`: the singular Alexander theorem
  for the positive resolution of a singular knot.
-/

open scoped Manifold ContDiff

namespace Vassiliev

open PolyLink Knot

variable {k : ℕ}

/-- **The singular Alexander theorem.** A singular knot `K` in `ℝ³` with `k` double points has
a positive resolution `T` and a braid word `w` with `k` marks, every mark on exactly one
letter, such that for every choice `ε` of signs the knot `T ε` is the closure of the braid of
the word in which the letter with the mark `l` is the generator if `ε l` is true and its
inverse otherwise. -/
theorem exists_markedWord_isPositiveResolution_of_knot
    (K : MarkedSingularLink 𝓘(ℝ, R3) R3 1 k) :
    ∃ (T : (Fin k → Bool) → Link 𝓘(ℝ, R3) R3 1) (n : ℕ) (w : Braid.MarkedWord n k),
      K.IsPositiveResolution T ∧ w.IsMarked ∧
        ∀ ε, Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk (w.resolve ε))) (T ε) := by
  obtain ⟨T, κ, ζ, up, η, μ, x, y, L, hT, hW, hζ, hL⟩ := exists_isWindowed_of_singularLink K
  obtain ⟨P, D, X, c, hP, hR, -⟩ := exists_isLensFamily hW hζ L (fun ε t => (hL ε).2 t)
  obtain ⟨P', hP', hmoves⟩ := hP.exists_isMarkedFamily
  obtain ⟨N, w, hw, hg⟩ := hP'.exists_markedWord Nat.one_pos
  refine ⟨T, N + 1, w, hT, hw, fun ε => ?_⟩
  obtain ⟨g, hbr, hconj⟩ := hg ε
  obtain ⟨B, γ, q, hq, hnear⟩ := hR ε
  have key : ∀ Q : PolyLink 1, Relation.ReflTransGen Move (P.mapVertices (lensShift D ε)) Q →
      Q.Embedded ∧ ∃ B' γ' q', Realises Q B' γ' q' ∧ NearIso q' (L ε) := by
    intro Q hQ
    induction hQ with
    | refl => exact ⟨hP.embedded ε, B, γ, q, hq, hnear⟩
    | tail _ hm ih =>
      obtain ⟨hEb, Bb, γb, qb, hRb, hNb⟩ := ih
      exact ⟨hm.embedded hEb, hRb.move hEb hm hNb⟩
  obtain ⟨hE', B', γ', q', hR', hN'⟩ := key _ (hmoves ε)
  have hcl := hR'.isClosure_of_nearIso hE' (hP'.pos_corner ε) hbr hN'
  obtain ⟨γc, hγc⟩ := isConj_iff.1 hconj
  have h2 := hcl.conj γc
  rw [hγc] at h2
  exact h2.of_isotopic (hL ε).1.symm

end Vassiliev
