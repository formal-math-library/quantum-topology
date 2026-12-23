import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Surgery.Conjugation
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Surgery.Developing
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Surgery.HyperbolicFilling
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Surgery.Model
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Surgery.NotHyperbolic
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingUnique

/-!
# The classification of the surgeries on a figure-eight knot

A surgery on a figure-eight knot depends on the absolute values of its coefficient only, and is
hyperbolic exactly when these are none of the six exceptional pairs: the fillings of the
truncated core along mirror slopes agree, the exceptional ones are not hyperbolic, and the others
have developed ends.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.Surgery.mem_exceptional_iff`
* `Canon.UpperHalfSpace3.FigureEight.Surgery.nonempty_homeomorph_and_isHyperbolic_iff`
-/

noncomputable section

open Set Topology

namespace Canon.UpperHalfSpace3.FigureEight.Surgery

open EisensteinInt

/-- A coprime pair is one of the six exceptional ones when `|p| ≤ 4` and `|q| ≤ 1`. -/
theorem mem_exceptional_iff {p q : ℤ} (h : IsCoprime p q) :
    (|p|, |q|) ∈ ({(1, 0), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)} : Finset (ℤ × ℤ)) ↔
      p.natAbs ≤ 4 ∧ q.natAbs ≤ 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Int.abs_eq_natAbs]
  constructor
  · intro hm; omega
  · rintro ⟨hp, hq⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hq with h0 | h0
    · have : q = 0 := Int.natAbs_eq_zero.1 h0
      subst this
      have := Int.isUnit_iff.1 (isCoprime_zero_right.1 h)
      omega
    · omega

/-- A filling of the core is a filling along the slope with the same absolute values and the
given signs, as mirror slopes give the same fillings. -/
theorem isDehnFilling_of_abs_eq {N : Type} [TopologicalSpace N]
    {p q p' q' : ℤ} (hpq : IsCoprime p q) {h : IsCoprime p' q'} (hp : |p'| = |p|)
    (hq : |q'| = |q|)
    (hN : IsDehnFilling (fun _ : Unit => cuspTorus) (fun _ => Slope.ofCoprime p' q' h) N) :
    IsDehnFilling (fun _ : Unit => cuspTorus) (fun _ => Slope.ofCoprime p q hpq) N := by
  rcases abs_eq_abs.1 hp with e₁ | e₁ <;> rcases abs_eq_abs.1 hq with e₂ | e₂ <;> subst p' q'
  · exact hN
  · simpa only [neg_neg] using isDehnFilling_mirror N _ _ h (by simpa using hpq) hN
  · have e : Slope.ofCoprime (-p) q h = Slope.ofCoprime p (-q) (IsCoprime.neg_right hpq) :=
      (Slope.ofCoprime_eq_iff _ _).2 (Or.inr ⟨rfl, (neg_neg q).symm⟩)
    rw [e] at hN
    simpa only [neg_neg] using isDehnFilling_mirror N _ _ _ (by simpa using hpq) hN
  · have e : Slope.ofCoprime (-p) (-q) h = Slope.ofCoprime p q hpq :=
      (Slope.ofCoprime_eq_iff _ _).2 (Or.inr ⟨rfl, rfl⟩)
    rwa [e] at hN

/-- Surgeries on a figure-eight knot with coefficients of equal absolute values are homeomorphic,
and such a surgery is hyperbolic exactly for the pairs that are not exceptional. -/
theorem nonempty_homeomorph_and_isHyperbolic_iff
    {L : Link} (hL : L.IsFigureEight) {p q : ℤ} (hpq : IsCoprime p q) {N : Type}
    [TopologicalSpace N]
    (hN : IsRationalSurgery L.sphereImage
      (if q = 0 then OnePoint.infty else (((p : ℚ) / q : ℚ) : OnePoint ℚ)) N) :
    (∀ p' q' : ℤ, |p'| = |p| → |q'| = |q| → ∀ (N' : Type) [TopologicalSpace N'],
      IsRationalSurgery L.sphereImage
        (if q' = 0 then OnePoint.infty else (((p' : ℚ) / q' : ℚ) : OnePoint ℚ)) N' →
          Nonempty (N ≃ₜ N')) ∧
    (IsHyperbolicThreeManifold N ↔
      (|p|, |q|) ∉ ({(1, 0), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)} : Finset (ℤ × ℤ))) := by
  obtain ⟨hT2, p₁, q₁, h₁, hp₁, hq₁, hfill⟩ :=
    exists_isDehnFilling_truncatedCore hL hpq hN
  have hmain := isDehnFilling_of_abs_eq hpq hp₁ hq₁ hfill
  refine ⟨fun p' q' hp' hq' N' _ hN' => ?_, ?_⟩
  · have hpq' : IsCoprime p' q' := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_eq_natAbs_iff.2 (abs_eq_abs.1 hp'),
        Int.natAbs_eq_natAbs_iff.2 (abs_eq_abs.1 hq'), ← Int.gcd, ← Int.isCoprime_iff_gcd_eq_one]
      exact hpq
    obtain ⟨-, p₂, q₂, h₂, hp₂, hq₂, hfill'⟩ :=
      exists_isDehnFilling_truncatedCore hL hpq' hN'
    exact hmain.nonempty_homeomorph
      (isDehnFilling_of_abs_eq hpq (hp₂.trans hp') (hq₂.trans hq') hfill')
  · rw [mem_exceptional_iff hpq]
    refine ⟨fun hhyp hexc => ?_, fun hexc => ?_⟩
    · exact not_isHyperbolicThreeManifold_of_exceptional isHoroballTruncationBy_truncatedCore hpq
        hexc.1 hexc.2 hmain hhyp
    · have hq : q ≠ 0 := by
        rintro rfl
        rcases Int.isUnit_iff.1 (isCoprime_zero_right.1 hpq) with rfl | rfl <;> simp at hexc
      have h5 : |q| = 1 → 5 ≤ |p| := fun h1 => by
        rw [Int.abs_eq_natAbs] at h1 ⊢; omega
      have h4 : |p| ≠ 4 * |q| := fun h => by
        have hd : q.natAbs ∣ p.natAbs := by
          rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at h
          exact ⟨4, by omega⟩
        have h1 : q.natAbs = 1 := Nat.eq_one_of_dvd_coprimes
          (Int.isCoprime_iff_gcd_eq_one.1 hpq) hd dvd_rfl
        rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at h
        omega
      obtain ⟨D, H₀, k, T, u, hE, heq⟩ := exists_isDevelopedEnds hpq hq h4 h5
      exact isHyperbolicThreeManifold_of_isDevelopedEnds hpq hmain hE heq

end Canon.UpperHalfSpace3.FigureEight.Surgery

end
