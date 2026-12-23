/-
The orientation of a symplectic form is that of its top power.
-/
import Canon.Lemmas.Casson.Sign.PairSumSkew
import Canon.Lemmas.SkeinCount.StandardBasis

/-!
# The orientation of the top power of a symplectic form

A basis of a tangent space is positively oriented for the orientation of a symplectic form exactly
if the top power of the form is positive on it.

## Main results

* `SymplecticForm.isPositiveOrientation_iff_topPower`
-/

open Matrix Module
open scoped Manifold ContDiff

namespace SymplecticForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X] (σ : SymplecticForm I X)

/-- **The orientation of a symplectic form `ω` is that of `ω ∧ ⋯ ∧ ω`.**  It is the orientation `o`
exactly if the bases of the tangent spaces that are positive for `o` are those on which the top power
of the form is positive.  The value of the top power on `v₁, …, vₙ` is, up to a positive factor, the
sum over the permutations of the signed products of the pairings of the first with the second
vector, of the third with the fourth, and so on. -/
theorem isPositiveOrientation_iff_topPower (o : Manifold.Orientation I X) :
    σ.IsPositiveOrientation o ↔
      ∀ (x : X) (c : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)), c.orientation = o.toFun x ↔
        0 < ∑ p : Equiv.Perm (Fin (finrank ℝ E)), ((Equiv.Perm.sign p : ℤ) : ℝ) *
          ∏ i : Fin (finrank ℝ E / 2),
            σ.toFun x ![c (p ⟨2 * i, by omega⟩), c (p ⟨2 * i + 1, by omega⟩)] := by
  have key : ∀ {x : X} {b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)},
      (∀ i j : Fin (finrank ℝ E), (i : ℕ) < (j : ℕ) →
        σ.toFun x ![b i, b j] = if Even (i : ℕ) ∧ (j : ℕ) = i + 1 then 1 else 0) →
      ∀ c : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x), c.orientation = b.orientation ↔
        0 < ∑ p : Equiv.Perm (Fin (finrank ℝ E)), ((Equiv.Perm.sign p : ℤ) : ℝ) *
          ∏ i : Fin (finrank ℝ E / 2),
            σ.toFun x ![c (p ⟨2 * i, by omega⟩), c (p ⟨2 * i + 1, by omega⟩)] := by
    intro x b hb c
    have hB := LinearMap.BilinForm.toMatrix_eq_symplecticMatrix
      (σ.toFun x).toAlternatingMap.isAlt_bilinForm hb
    have heven : Even (finrank ℝ E) := by
      by_contra h
      obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.1 h
      refine b.ne_zero ⟨2 * m, by omega⟩ (σ.nondegenerate x _ fun w => ?_)
      have h0 : (σ.toFun x).toAlternatingMap.bilinForm (b ⟨2 * m, by omega⟩) = 0 :=
        b.ext fun j => by
          rw [← LinearMap.BilinForm.toMatrix_apply, hB, LinearMap.zero_apply]
          simp only [Casson.IsCassonOrientation.symplecticMatrix, of_apply]
          rw [if_neg (by omega), if_neg (by omega)]
      exact LinearMap.congr_fun h0 w
    have h : pairSum (Matrix.of fun i j => σ.toFun x ![c i, c j]) =
        b.det c * (Casson.IsCassonOrientation.symplecticMatrix (finrank ℝ E)).pairSum := by
      have hc : LinearMap.BilinForm.toMatrix c (σ.toFun x).toAlternatingMap.bilinForm =
          Matrix.of fun i j => σ.toFun x ![c i, c j] := by
        ext i j
        rw [LinearMap.BilinForm.toMatrix_apply]
        rfl
      rw [← hc, ← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b c, hB,
        pairSum_transpose_mul_mul heven, Basis.det_apply]
    refine Iff.trans ?_ (congrArg (0 < ·) h).symm.to_iff
    rw [mul_pos_iff_of_pos_right (Casson.HeegaardSign.pairSum_symplecticMatrix_pos heven),
      ← Basis.orientation_eq_iff_det_pos, eq_comm]
  refine ⟨fun h x c => ?_, fun h x => ?_⟩
  · obtain ⟨b, hb, hbo⟩ := h x
    rw [← hbo]
    exact key hb c
  · obtain ⟨b, hb⟩ := σ.exists_standardBasis x
    exact ⟨b, hb, (h x b).2 ((key hb b).1 rfl)⟩

end SymplecticForm
