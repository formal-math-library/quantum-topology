/-
The total linking integral of a family of bands under renumbering, exchange of edges and isotopy.
-/
import Canon.Lemmas.Skein.FramedSkein.CrossingJump
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The total linking integral of a directed family of bands in `ℝ³`

The total linking integral `Skein.totalLinkingIntegral b` of a family of bands of `ℝ³` is `4π`
times the sum of the framings of the bands and of the linking numbers of all ordered pairs of
different cores, each core run in the direction of the first variable of its band.  Hence

* it does not change when the bands are renumbered and the two edges of some bands are exchanged
  (`Skein.totalLinkingIntegral_reindex_flip`), as the set swept out does not
  (`Skein.bandSet_reindex_flip`);
* it is the same for two families joined by a smooth one-parameter family of families of bands,
  up to such a renumbering and exchange (`Skein.totalLinkingIntegral_eq_of_isotopy`);
* it grows by `8π` when a negative crossing is changed into a positive one
  (`Skein.totalLinkingIntegral_eq_add_of_crossing`).

The file also records that the monomials of the Laurent polynomial ring are distinct
(`Skein.laurent_T_injective`).
-/

open Set

open scoped Manifold ContDiff

noncomputable section

namespace Skein

open GaussLinking

open KauffmanSphere (E3)

variable {n n' : ℕ}

/-- The monomials `T z` of the ring of integer Laurent polynomials are pairwise distinct. -/
theorem laurent_T_injective :
    Function.Injective (LaurentPolynomial.T : ℤ → LaurentPolynomial ℤ) := by
  intro z z' h
  by_contra hne
  have h1 := congrArg (fun f : LaurentPolynomial ℤ => f.coeff z) h
  simp only [LaurentPolynomial.T_apply, if_true, if_neg (Ne.symm hne)] at h1
  exact one_ne_zero h1

/-- Renumbering the bands and exchanging the two edges of some of them does not change the set
swept out. -/
theorem bandSet_reindex_flip {M : Type*} (b' : Fin n' → ℝ × ℝ → M) (σ : Fin n ≃ Fin n')
    {e : Fin n → ℝ} (he : ∀ i, |e i| = 1) :
    bandSet (fun i (p : ℝ × ℝ) => b' (σ i) (p.1, e i * p.2)) = bandSet b' := by
  have hee : ∀ i, e i * e i = 1 := fun i => by
    rcases (abs_eq zero_le_one).1 (he i) with h | h <;> rw [h] <;> norm_num
  ext x
  simp only [bandSet, mem_ofPred_eq]
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨σ i, s, e i * t, by rw [abs_mul, he i, one_mul]; exact ht, rfl⟩
  · rintro ⟨j, s, t, ht, rfl⟩
    refine ⟨σ.symm j, s, e (σ.symm j) * t, by rw [abs_mul, he, one_mul]; exact ht, ?_⟩
    simp only [Equiv.apply_symm_apply, ← mul_assoc, hee, one_mul]

/-- The total linking integral does not change when the bands are renumbered and the two edges
of some of the bands are exchanged. -/
theorem totalLinkingIntegral_reindex_flip {b' : Fin n' → ℝ × ℝ → E3}
    (hb' : IsBandFamily 𝓘(ℝ, E3) b') (σ : Fin n ≃ Fin n') {e : Fin n → ℝ}
    (he : ∀ i, |e i| = 1) :
    totalLinkingIntegral (fun i (p : ℝ × ℝ) => b' (σ i) (p.1, e i * p.2)) =
      totalLinkingIntegral b' := by
  have hcurve : ∀ (i : Fin n) (τ : ℝ),
      edgeCurve (fun i (p : ℝ × ℝ) => b' (σ i) (p.1, e i * p.2)) i τ =
        edgeCurve b' (σ i) (e i * τ) := fun i τ => rfl
  have hpair : ∀ i j : Fin n,
      gaussLinking 1 (edgeCurve b' (σ i) (e i * 1)) (edgeCurve b' (σ j) (e j * (-1))) =
        gaussLinking 1 (edgeCurve b' (σ i) 1) (edgeCurve b' (σ j) (-1)) := by
    intro i j
    have hi : |e i * 1| ≤ 1 := by rw [mul_one, he i]
    have hj : |e j * (-1)| ≤ 1 := by rw [abs_mul, he j, abs_neg, abs_one, mul_one]
    by_cases hij : i = j
    · subst hij
      have h1 : e i = 1 ∨ e i = -1 := (abs_eq zero_le_one).1 (he i)
      rw [mul_one, mul_neg_one]
      exact hb'.gaussLinking_edgeCurve_sign (σ i) h1
    · have hne : σ i ≠ σ j := fun h => hij (σ.injective h)
      rw [hb'.gaussLinking_edgeCurve_eq hne hi hj,
        hb'.gaussLinking_edgeCurve_eq hne (t := 1) (t' := -1) (by norm_num) (by norm_num)]
  simp only [totalLinkingIntegral, hcurve, hpair]
  rw [← Equiv.sum_comp σ
    (fun i' => ∑ j', gaussLinking 1 (edgeCurve b' i' 1) (edgeCurve b' j' (-1)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Equiv.sum_comp σ (fun j' => gaussLinking 1 (edgeCurve b' (σ i) 1) (edgeCurve b' j' (-1)))

/-- The total linking integral is the same for two families of bands of `ℝ³` joined by a smooth
one-parameter family of families of bands, up to the numbering of the bands and the exchange of
the two edges of some bands at the end. -/
theorem totalLinkingIntegral_eq_of_isotopy {b : Fin n → ℝ × ℝ → E3}
    {b' : Fin n' → ℝ × ℝ → E3} (hb' : IsBandFamily 𝓘(ℝ, E3) b')
    {F : ℝ → Fin n → ℝ × ℝ → E3} (σ : Fin n ≃ Fin n') {e : Fin n → ℝ}
    (hF : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E3) ∞ fun p : ℝ × ℝ × ℝ => F p.1 i p.2)
    (hfam : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily 𝓘(ℝ, E3) (F u)) (he : ∀ i, |e i| = 1)
    (h0 : F 0 = b) (h1 : ∀ i s t, F 1 i (s, t) = b' (σ i) (s, e i * t)) :
    totalLinkingIntegral b = totalLinkingIntegral b' := by
  have h2 : F 1 = fun i (p : ℝ × ℝ) => b' (σ i) (p.1, e i * p.2) := by
    funext i p
    exact h1 i p.1 p.2
  rw [← h0, totalLinkingIntegral_eq_of_family hF hfam, h2,
    totalLinkingIntegral_reindex_flip hb' σ he]

/-- **The total linking integral under the change of a positive crossing.**  Let `bp` and `bm` be
two families of bands of `ℝ³` which agree outside an oriented coordinate ball, in which `bp`
runs as the standard crossing, both strands in the directions of their axes, and `bm` as the
opposite crossing of the same strands.  Then the total linking integral of `bp` is that of `bm`
plus `8π`. -/
theorem totalLinkingIntegral_eq_add_of_crossing {bp bm : Fin n → ℝ × ℝ → E3}
    (h : ∃ φ : E3 → E3, IsOrientedBall (Manifold.Orientation.euclidean 3) φ ∧
      IsBandFamily 𝓘(ℝ, E3) bp ∧ IsBandFamily 𝓘(ℝ, E3) bm ∧
      (∃ (i : Fin n) (t₀ c e : ℝ), 0 < c ∧ |e| = 1 ∧
        ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
          bp i (t₀ + c * t, e * s) = φ (overStrip (t, s)) ∧
            bm i (t₀ + c * t, e * s) = φ (oppositeUnderStrip (t, s))) ∧
      (∃ (j : Fin n) (t₀ c e : ℝ), 0 < c ∧ |e| = 1 ∧
        ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
          bp j (t₀ + c * t, e * s) = φ (underStrip (t, s)) ∧
            bm j (t₀ + c * t, e * s) = φ (oppositeOverStrip (t, s))) ∧
      bandSet bp ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) ∧
      ∀ i s t, |t| ≤ 1 → bp i (s, t) ∉ φ '' standardBall → bm i (s, t) = bp i (s, t)) :
    totalLinkingIntegral bp = totalLinkingIntegral bm + 8 * Real.pi := by
  obtain ⟨φ, hφ, hp, hm, ⟨i, t₀, c, e, hc, he, hwin⟩, ⟨j, t₀', c', e', hc', he', hwin'⟩, hinter,
    hout⟩ := h
  have hcr : CrossingJump.IsCrossing φ bp i j t₀ c e t₀' c' e' :=
    ⟨hφ, hp, hc.ne', hc'.ne', he, he', fun t ht s hs => (hwin t ht s hs).1,
      fun t ht s hs => (hwin' t ht s hs).1, hinter⟩
  have key := hcr.totalLinkingIntegral_eq hm.2.1 (fun t ht s hs => (hwin t ht s hs).2)
    (fun t ht s hs => (hwin' t ht s hs).2) hout
  rw [Real.sign_of_pos (mul_pos hc hc'), mul_one] at key
  exact key

end Skein
