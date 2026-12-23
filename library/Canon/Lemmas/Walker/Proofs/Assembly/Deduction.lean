/-
The corrected count is Walker's invariant, if both satisfy the triangle relation.
-/
import Canon.Lemmas.Walker.Assembly.Induction
import Canon.Lemmas.Walker.Assembly.Realised
import Canon.Lemmas.Walker.Perturbation.Proofs.Exists
import Canon.Lemmas.Walker.Proofs.Assembly.WordModel
import Canon.Lemmas.Walker.Proofs.Marking.Change
import Canon.Lemmas.Walker.Proofs.Marking.Standard
import Canon.Lemmas.Walker.Proofs.Marking.Words
import Canon.Manifold3.HomologySphere

/-!
# From the triangle relations to the invariant

Suppose that the corrected intersection number of the words of a Heegaard splitting does not depend
on the isotopy, that it satisfies the triangle relation for the slopes of a handle, and that it is
the invariant `lam` for integral homology spheres.  If `lam` satisfies the triangle relation for
suitable manifolds, the corrected count of every splitting of a rational homology sphere is `lam`.

## Main result

* `ComparisonTheorems.Walker.isCorrectedCount_iff_eq`
-/

open Function Manifold3
open scoped Manifold ContDiff

namespace ComparisonTheorems.Walker

variable {lam : ∀ M : BordismB.ClosedOrientedManifold 3,
  IsRationalHomologySphere (𝓡 3) M.carrier → ℚ} {g : ℕ}

/-- **The corrected count is the invariant.** -/
theorem isCorrectedCount_iff_eq
    (huniq : ∀ {W : WordPair g} {w w' : ℝ}, 0 < W.det → W.IsValue w → W.IsValue w' → w = w')
    (hV : ∀ (U : WordPair g) (s : Fin g → ℤ × ℤ) (j : Fin g) (a b : ℤ × ℤ) ha hb hc,
      a.1 * b.2 - a.2 * b.1 = 1 → 0 < (U.withSlopes (update s j a) ha).det →
      0 < (U.withSlopes (update s j b) hb).det →
      ∃ wa wb wc, (U.withSlopes (update s j a) ha).IsValue wa ∧
        (U.withSlopes (update s j b) hb).IsValue wb ∧
        (U.withSlopes (update s j (a + b)) hc).IsValue wc ∧
        wc = wa + wb + ((U.withSlopes (update s j a) ha).det -
          (U.withSlopes (update s j b) hb).det) / 6)
    (hL : ∀ (U : WordPair g) (s : Fin g → ℤ × ℤ) (j : Fin g) (a b : ℤ × ℤ) ha hb hc,
      a.1 * b.2 - a.2 * b.1 = 1 → 0 < (U.withSlopes (update s j a) ha).det →
      0 < (U.withSlopes (update s j b) hb).det →
      ∀ v, (U.withSlopes (update s j (a + b)) hc).IsRealised lam v →
      ∃ v' u u', (U.withSlopes (update s j a) ha).IsRealised lam v' ∧
        (U.withSlopes (update s j b) hb).IsRealised lam u ∧
        (U.withSlopes (update s j b) hb).IsRealised lam u' ∧
        2 * (U.withSlopes (update s j (a + b)) hc).det * v =
          2 * (U.withSlopes (update s j a) ha).det * v' +
            (U.withSlopes (update s j b) hb).det * u + (U.withSlopes (update s j b) hb).det * u' +
            ((U.withSlopes (update s j a) ha).det - (U.withSlopes (update s j b) hb).det) / 3)
    (hL' : ∀ (U : WordPair g) (s : Fin g → ℤ × ℤ) (j : Fin g) (a b : ℤ × ℤ) ha hb hc,
      a.1 * b.2 - a.2 * b.1 = 1 → 0 < (U.withSlopes (update s j a) ha).det →
      0 < (U.withSlopes (update s j b) hb).det →
      ∀ v', (U.withSlopes (update s j a) ha).IsRealised lam v' →
      ∃ v u u', (U.withSlopes (update s j (a + b)) hc).IsRealised lam v ∧
        (U.withSlopes (update s j b) hb).IsRealised lam u ∧
        (U.withSlopes (update s j b) hb).IsRealised lam u' ∧
        2 * (U.withSlopes (update s j (a + b)) hc).det * v =
          2 * (U.withSlopes (update s j a) ha).det * v' +
            (U.withSlopes (update s j b) hb).det * u + (U.withSlopes (update s j b) hb).det * u' +
            ((U.withSlopes (update s j a) ha).det - (U.withSlopes (update s j b) hb).det) / 3)
    (hone : ∀ (M : BordismB.ClosedOrientedManifold 3)
      (hM : IsRationalHomologySphere (𝓡 3) M.carrier) (W₁ W₂ : Set M.carrier),
      IsIntegralHomologySphere (𝓡 3) M.carrier → IsHeegaardSplitting g W₁ W₂ →
      ∀ W : WordPair g, HasWords M.orientation W₁ W₂ W.u W.v → ∀ w, W.IsValue w → w = lam M hM)
    (M : BordismB.ClosedOrientedManifold 3) (hM : IsRationalHomologySphere (𝓡 3) M.carrier)
    {W₁ W₂ : Set M.carrier} (hs : IsHeegaardSplitting g W₁ W₂) (v : ℝ) :
    IsCorrectedCount M.orientation hs v ↔ v = lam M hM := by
  have hn : 0 < firstHomologyOrder M.carrier := by
    have := hM.2.2.2.2.2
    exact Nat.card_pos
  obtain ⟨U, hU⟩ := exists_hasWords hM hs M.orientation
  set W := U.withSlopes (fun _ => (1, 0)) fun _ => isCoprime_one_left
  have hdet : W.det = firstHomologyOrder M.carrier := HasWords.det_eq hs hU
  have hpos : 0 < W.det := by
    rw [hdet]
    exact_mod_cast hn
  have key : ∀ w, W.IsValue w → w = firstHomologyOrder M.carrier * lam M hM := fun w hw => by
    have := WordPair.eq_det_mul_of_triangle (V := WordPair.IsValue)
      (L := WordPair.IsRealised lam) huniq (hV U) (hL U) (hL' U) ?_ (fun _ => (1, 0))
      (fun _ => isCoprime_one_left) hpos hw ⟨M, hM, W₁, W₂, hs, hU, rfl⟩
    · rw [this]
      change (W.det : ℝ) * _ = _
      rw [hdet]
      norm_cast
    · rintro W w v h1 hw ⟨N, hN, V₁, V₂, hs', hW, rfl⟩
      have e := HasWords.det_eq hs' hW
      rw [h1] at e
      have e' : firstHomologyOrder N.carrier = 1 := by exact_mod_cast e.symm
      exact hone N hN V₁ V₂ ⟨hN.1, hN.2.1, hN.2.2.1, hN.2.2.2.1, hN.2.2.2.2.1,
        (Nat.card_eq_one_iff_unique.1 e').1⟩ hs' W hW w hw
  rw [isCorrectedCount_iff]
  constructor
  · rintro ⟨W', hW', hv⟩
    exact mul_left_cancel₀ (by exact_mod_cast hn.ne') (key _ (hW'.isValue hs hU hv))
  · rintro rfl
    obtain ⟨w, hw⟩ := WordPair.exists_isValue hpos
    obtain rfl := key w hw
    exact ⟨W, hU, hw⟩

end ComparisonTheorems.Walker
