/-
Cut structures of a shifted and of a reversed closed curve; renumbered and reversed curve systems.
-/
import Canon.Lemmas.Surface.NormalCurve
import Canon.Lemmas.Surface.CircleImmersion
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Shifted and reversed cut structures

The cut structure of a closed curve with respect to an ideal triangulation
(`Surface.IdealTriangulation.IsCutStructure`) numbers the cut times of the curve by the integers.
Two operations on such a numbering are needed to compare two normal curve systems piece by piece:

* `Surface.IdealTriangulation.IsCutStructure.shift`: the numbering may start at any cut time;
* `Surface.IdealTriangulation.IsCutStructure.reverse`: the reversed curve `s ↦ γ (-s)` has the
  cut structure whose piece `j` is the piece `-j - 1` of `γ`, run backwards;
* `Surface.IsCurveSystem.comp_equiv_mul`: renumbering the curves of a curve system and reversing
  some of them gives a curve system with the same union.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*}

namespace IdealTriangulation

variable {lam : IdealTriangulation S F E} {γ : ℝ → S} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F}
  {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- A cut structure may be renumbered from any of its cut times. -/
theorem IsCutStructure.shift (h : lam.IsCutStructure γ m t f a b y) (d : ℤ) :
    lam.IsCutStructure γ m (fun j => t (j + d)) (fun j => f (j + d)) (fun j => a (j + d))
      (fun j => b (j + d)) (fun j => y (j + d)) := by
  have e1 : ∀ j : ℤ, j + 1 + d = j + d + 1 := fun j => by ring
  have em : ∀ j : ℤ, j + (m : ℤ) + d = j + d + m := fun j => by ring
  refine
    { pos := h.pos
      strictMono := fun i j hij => h.strictMono (by omega)
      t_add := fun j => ?_
      f_add := fun j => ?_
      a_add := fun j => ?_
      b_add := fun j => ?_
      y_add := fun j s => ?_
      mem_edgeSet_iff := fun s => ?_
      contDiffOn := fun j => ?_
      lift := fun j s hs => ?_
      pos_of_mem_Ioo := fun j s hs i => ?_
      start := fun j => h.start (j + d)
      stop := fun j => ?_
      deriv_start := fun j => ?_
      deriv_stop := fun j => ?_
      side_eq := fun j => ?_
      side_ne := fun j => ?_ }
  · simpa only [em] using h.t_add (j + d)
  · simpa only [em] using h.f_add (j + d)
  · simpa only [em] using h.a_add (j + d)
  · simpa only [em] using h.b_add (j + d)
  · simpa only [em] using h.y_add (j + d) s
  · rw [h.mem_edgeSet_iff s]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j - d, by simp only [sub_add_cancel]⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j + d, rfl⟩
  · simpa only [e1] using h.contDiffOn (j + d)
  · simp only [e1] at hs
    exact h.lift (j + d) s hs
  · simp only [e1] at hs
    exact h.pos_of_mem_Ioo (j + d) s hs i
  · simpa only [e1] using h.stop (j + d)
  · simpa only [e1] using h.deriv_start (j + d)
  · simpa only [e1] using h.deriv_stop (j + d)
  · simpa only [e1] using h.side_eq (j + d)
  · simpa only [e1] using h.side_ne (j + d)

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The cut structure of the reversed curve: the piece `j` of the reversed curve is the piece
`-j - 1` of the curve, run backwards. -/
theorem IsCutStructure.reverse (h : lam.IsCutStructure γ m t f a b y) :
    lam.IsCutStructure (fun s => γ (-s)) m (fun j => -t (-j)) (fun j => f (-j - 1))
      (fun j => b (-j - 1)) (fun j => a (-j - 1)) (fun j s => y (-j - 1) (-s)) := by
  -- the piece `j` of the reversed curve is the piece `J j = -j - 1` of the curve
  have e1 : ∀ j : ℤ, -(j + 1) = -j - 1 := fun j => by ring
  have e2 : ∀ j : ℤ, -j - 1 + 1 = -j := fun j => by ring
  have e3 : ∀ j : ℤ, -(j + 1) - 1 + 1 = -j - 1 := fun j => by ring
  have em : ∀ j : ℤ, -(j + (m : ℤ)) - 1 + m = -j - 1 := fun j => by ring
  have em' : ∀ j : ℤ, -(j + (m : ℤ)) + m = -j := fun j => by ring
  -- membership in the reversed parameter interval
  have hIcc : ∀ (j : ℤ) (s : ℝ), s ∈ Icc (-t (-j)) (-t (-(j + 1))) →
      -s ∈ Icc (t (-j - 1)) (t (-j - 1 + 1)) := by
    intro j s hs
    rw [e1] at hs
    rw [e2]
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hIoo : ∀ (j : ℤ) (s : ℝ), s ∈ Ioo (-t (-j)) (-t (-(j + 1))) →
      -s ∈ Ioo (t (-j - 1)) (t (-j - 1 + 1)) := by
    intro j s hs
    rw [e1] at hs
    rw [e2]
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hneg : ∀ j : ℤ, -Icc (-t (-j)) (-t (-(j + 1))) = Icc (t (-j - 1)) (t (-j - 1 + 1)) := by
    intro j
    rw [neg_Icc, neg_neg, neg_neg, e1, e2]
  refine
    { pos := h.pos
      strictMono := fun i j hij => neg_lt_neg (h.strictMono (by omega))
      t_add := fun j => ?_
      f_add := fun j => ?_
      a_add := fun j => ?_
      b_add := fun j => ?_
      y_add := fun j s => ?_
      mem_edgeSet_iff := fun s => ?_
      contDiffOn := fun j => ?_
      lift := fun j s hs => h.lift (-j - 1) (-s) (hIcc j s hs)
      pos_of_mem_Ioo := fun j s hs i => h.pos_of_mem_Ioo (-j - 1) (-s) (hIoo j s hs) i
      start := fun j => ?_
      stop := fun j => ?_
      deriv_start := fun j => ?_
      deriv_stop := fun j => ?_
      side_eq := fun j => ?_
      side_ne := fun j => ?_ }
  · have := h.t_add (-(j + (m : ℤ)))
    rw [em'] at this
    show -t (-(j + (m : ℤ))) = -t (-j) + 1
    linarith
  · have := h.f_add (-(j + (m : ℤ)) - 1)
    rw [em] at this
    exact this.symm
  · have := h.b_add (-(j + (m : ℤ)) - 1)
    rw [em] at this
    exact this.symm
  · have := h.a_add (-(j + (m : ℤ)) - 1)
    rw [em] at this
    exact this.symm
  · have := h.y_add (-(j + (m : ℤ)) - 1) (-(s + 1))
    rw [em, show -(s + 1) + 1 = -s by ring] at this
    exact this.symm
  · rw [h.mem_edgeSet_iff (-s)]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨-j, by simp only [neg_neg, hj]⟩
    · rintro ⟨j, rfl⟩
      exact ⟨-j, by simp only [neg_neg]⟩
  · exact (h.contDiffOn (-j - 1)).comp contDiff_neg.contDiffOn fun s hs => hIcc j s hs
  · show y (-j - 1) (- -t (-j)) (b (-j - 1) + 2) = 0
    have := h.stop (-j - 1)
    rw [e2] at this
    rw [neg_neg]
    exact this
  · show y (-j - 1) (- -t (-(j + 1))) (a (-j - 1) + 2) = 0
    rw [neg_neg, e1]
    exact h.start (-j - 1)
  · show derivWithin (fun s => y (-j - 1) (-s) (b (-j - 1) + 2))
      (Icc (-t (-j)) (-t (-(j + 1)))) (-t (-j)) ≠ 0
    rw [derivWithin_comp_neg (fun s => y (-j - 1) s (b (-j - 1) + 2)), hneg, neg_neg, neg_ne_zero]
    have := h.deriv_stop (-j - 1)
    rw [e2] at this ⊢
    exact this
  · show derivWithin (fun s => y (-j - 1) (-s) (a (-j - 1) + 2))
      (Icc (-t (-j)) (-t (-(j + 1)))) (-t (-(j + 1))) ≠ 0
    rw [derivWithin_comp_neg (fun s => y (-j - 1) s (a (-j - 1) + 2)), hneg, neg_neg, neg_ne_zero,
      e1]
    exact h.deriv_start (-j - 1)
  · have := h.side_eq (-(j + 1) - 1)
    rw [e3] at this
    exact this.symm
  · have := h.side_ne (-(j + 1) - 1)
    rw [e3] at this
    exact this.symm

end IdealTriangulation

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Renumbering the curves of a curve system and reversing some of them gives a curve system
with the same union. -/
theorem IsCurveSystem.comp_equiv_mul {n n' : ℕ} {γ' : Fin n' → ℝ → S} (hγ' : IsCurveSystem γ')
    (σ : Fin n ≃ Fin n') {ε : Fin n → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    IsCurveSystem (fun i s => γ' (σ i) (ε i * s)) ∧
      (⋃ i, range fun s => γ' (σ i) (ε i * s)) = ⋃ i, range (γ' i) := by
  have hsq : ∀ i, ε i * ε i = 1 := fun i => by
    rcases hε i with h | h <;> rw [h] <;> norm_num
  have hmul : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun s : ℝ => ε i * s := fun i =>
    (contDiff_const.mul contDiff_id).contMDiff
  refine ⟨{ contMDiff := fun i => (hγ'.contMDiff (σ i)).comp (hmul i)
            periodic := fun i s => ?_
            mfderiv_ne_zero := fun i s h0 => ?_
            eq_imp := fun i j s s' h => ?_
            isInteriorPoint := fun i s => hγ'.isInteriorPoint (σ i) (ε i * s) }, ?_⟩
  · show γ' (σ i) (ε i * (s + 1)) = γ' (σ i) (ε i * s)
    rcases hε i with h | h
    · rw [h, one_mul, one_mul]
      exact hγ'.periodic (σ i) s
    · rw [h, show (-1 : ℝ) * (s + 1) = -1 * s - 1 by ring]
      exact (hγ'.periodic (σ i)).sub_eq (-1 * s)
  · have hne : ε i ≠ 0 := fun h => by simpa [h] using hsq i
    exact CircleImmersion.mfderiv_comp_mul_ne_zero (hγ'.contMDiff (σ i)) hne
      (hγ'.mfderiv_ne_zero (σ i) (ε i * s)) h0
  · obtain ⟨hij, k, hk⟩ := hγ'.eq_imp (σ i) (σ j) (ε i * s) (ε j * s') h
    have hij' : i = j := σ.injective hij
    subst hij'
    refine ⟨rfl, ?_⟩
    have hs' : s' = s + ε i * k := by
      have h2 : ε i * (ε i * s') = ε i * (ε i * s + k) := congrArg (fun x => ε i * x) hk
      rw [← mul_assoc, hsq i, one_mul, mul_add, ← mul_assoc, hsq i, one_mul] at h2
      exact h2
    rcases hε i with h1 | h1
    · exact ⟨k, by rw [hs', h1, one_mul]⟩
    · exact ⟨-k, by rw [hs', h1]; push_cast; ring⟩
  · have hr : ∀ i, (range fun s => γ' (σ i) (ε i * s)) = range (γ' (σ i)) := by
      intro i
      ext x
      constructor
      · rintro ⟨s, rfl⟩
        exact ⟨ε i * s, rfl⟩
      · rintro ⟨s, rfl⟩
        exact ⟨ε i * s, by simp only [← mul_assoc, hsq i, one_mul]⟩
    simp only [hr]
    exact σ.surjective.iUnion_comp fun i' => range (γ' i')

end Surface
