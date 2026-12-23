/-
Continuous families of invertible Hermitian matrices are constant up to a change of basis.
-/
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Topology.UniformSpace.Compact

/-!
# Frames of a family of Hermitian forms

Let `H` be a continuous family of invertible Hermitian matrices on a compact star-shaped set.  There
are continuous matrices `E p` with `E p * H p * (E p)ᴴ = H 0`: a basis in which the form at `0` has
a given matrix extends to a continuous family of bases in which all the forms have this matrix.

The squaring of matrices is a local homeomorphism at `1`.  The square root `R` near `1` of
`H p * (H q)⁻¹`, for `p` near `q`, satisfies `R * H q = H q * Rᴴ` by its uniqueness, hence
`R * H q * Rᴴ = H p`.  A finite product of such matrices along the segment from `0` to `p` is `E p`.

## Main results

* `ComparisonTheorems.Walker.exists_frame`: the frame.
-/

open Matrix Set Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ComparisonTheorems.Walker

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The squaring of matrices is a homeomorphism of a neighbourhood of `1` onto another one. -/
theorem exists_squaring : ∃ e : OpenPartialHomeomorph (Matrix n n ℂ) (Matrix n n ℂ),
    (∀ X, e X = X * X) ∧ 1 ∈ e.source := by
  have h : HasStrictFDerivAt (fun X : Matrix n n ℂ => X * X)
      (((ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero) :
        Matrix n n ℂ ≃L[ℝ] Matrix n n ℂ)) : Matrix n n ℂ →L[ℝ] Matrix n n ℂ) 1 := by
    refine ((hasStrictFDerivAt_id (𝕜 := ℝ) (1 : Matrix n n ℂ)).mul'
      (hasStrictFDerivAt_id (1 : Matrix n n ℂ))).congr_fderiv ?_
    ext1 X
    simp [two_smul, Units.smul_def]
  exact ⟨h.toOpenPartialHomeomorph _, fun _ => rfl, h.mem_toOpenPartialHomeomorph_source⟩

variable {P : Type*}

/-- Over a compact set, nearby members of a continuous family of invertible Hermitian matrices
differ by a change of basis which depends continuously on the two of them. -/
theorem exists_isometry [PseudoMetricSpace P] {K : Set P} (hK : IsCompact K)
    {H : P → Matrix n n ℂ} (hc : ContinuousOn H K) (hh : ∀ p ∈ K, (H p).IsHermitian)
    (hu : ∀ p ∈ K, IsUnit (H p)) :
    ∃ δ > 0, ∃ R : P × P → Matrix n n ℂ,
      ContinuousOn R {q | q.1 ∈ K ∧ q.2 ∈ K ∧ dist q.1 q.2 < δ} ∧
      ∀ p ∈ K, ∀ q ∈ K, dist p q < δ → R (p, q) * H q * (R (p, q))ᴴ = H p := by
  obtain ⟨e, he, h1⟩ := exists_squaring (n := n)
  have ht : (1 : Matrix n n ℂ) ∈ e.target := by simpa [he] using e.map_source h1
  have hs : e.symm 1 = 1 := by simpa [he] using e.left_inv h1
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hci : ContinuousOn (fun p => (H p)⁻¹) K := fun p hp => by
    simp only [nonsing_inv_eq_ringInverse]
    obtain ⟨u, hu'⟩ := hu p hp
    exact ContinuousAt.comp_continuousWithinAt (g := Ring.inverse)
      (hu' ▸ NormedRing.inverse_continuousAt u) (hc p hp)
  have hH : Continuous fun p : K => H p := continuousOn_iff_continuous_domRestrict.1 hc
  have hinv : Continuous fun p : K => (H p)⁻¹ := continuousOn_iff_continuous_domRestrict.1 hci
  have hcan : ∀ p ∈ K, H p * (H p)⁻¹ = 1 ∧ (H p)⁻¹ * H p = 1 := fun p hp =>
    ⟨mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (hu p hp)),
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (hu p hp))⟩
  let X : K × K → Matrix n n ℂ := fun q => H q.1 * (H q.2)⁻¹
  have hX : Continuous X := (hH.comp continuous_fst).mul (hinv.comp continuous_snd)
  have hgood : {q : K × K | X q ∈ e.target ∧
      H q.2 * (e.symm (X q))ᴴ * (H q.2)⁻¹ ∈ e.source} ∈ uniformity K := by
    rw [← nhdsSet_diagonal_eq_uniformity, mem_nhdsSet_iff_forall]
    rintro ⟨p, q⟩ (rfl : p = q)
    have hp : X (p, p) = 1 := (hcan p p.2).1
    have hsym : ContinuousAt (fun q => e.symm (X q)) (p, p) :=
      ContinuousAt.comp (f := X) (g := e.symm)
        (by rw [hp]; exact e.continuousAt_symm ht) hX.continuousAt
    refine (hX.continuousAt.eventually_mem (by rw [hp]; exact e.open_target.mem_nhds ht)).and ?_
    refine ContinuousAt.eventually_mem (f := fun q : K × K =>
      H q.2 * (e.symm (X q))ᴴ * (H q.2)⁻¹) ?_ ?_
    · exact ((hH.comp continuous_snd).continuousAt.mul hsym.star).mul
        (hinv.comp continuous_snd).continuousAt
    · simpa [hp, hs, (hcan p p.2).1] using e.open_source.mem_nhds h1
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_uniformity_dist.1 hgood
  refine ⟨δ, hδ, fun q => e.symm (H q.1 * (H q.2)⁻¹), ?_, fun p hp q hq hpq => ?_⟩
  · rintro ⟨p, q⟩ ⟨hp, hq, hpq⟩
    refine ContinuousAt.comp_continuousWithinAt (f := fun q : P × P => H q.1 * (H q.2)⁻¹)
      (e.continuousAt_symm (hball (a := ⟨p, hp⟩) (b := ⟨q, hq⟩) hpq).1) ?_
    exact ((hc p hp).comp continuousWithinAt_fst fun _ h => h.1).mul
      (ContinuousWithinAt.comp (g := fun q => (H q)⁻¹) (f := Prod.snd) (t := K) (x := (p, q))
        (hci q hq) continuousWithinAt_snd fun _ h => h.2.1)
  · obtain ⟨h₁, h₂⟩ := hball (a := ⟨p, hp⟩) (b := ⟨q, hq⟩) hpq
    set R := e.symm (H p * (H q)⁻¹) with hR
    have hsq : R * R = H p * (H q)⁻¹ := by rw [← he]; exact e.right_inv h₁
    have hflip : H q * Rᴴ * (H q)⁻¹ = R := by
      have h₃ : e (H q * Rᴴ * (H q)⁻¹) = H p * (H q)⁻¹ := by
        rw [he]
        calc H q * Rᴴ * (H q)⁻¹ * (H q * Rᴴ * (H q)⁻¹)
            = H q * (Rᴴ * ((H q)⁻¹ * H q) * Rᴴ) * (H q)⁻¹ := by simp only [Matrix.mul_assoc]
          _ = H q * (R * R)ᴴ * (H q)⁻¹ := by
              rw [(hcan q hq).2, Matrix.mul_one, conjTranspose_mul]
          _ = H q * ((H q)⁻¹ * H p) * (H q)⁻¹ := by
              rw [hsq, conjTranspose_mul, conjTranspose_nonsing_inv, (hh q hq).eq, (hh p hp).eq]
          _ = H p * (H q)⁻¹ := by rw [← Matrix.mul_assoc, (hcan q hq).1, Matrix.one_mul]
      rw [← e.left_inv h₂, h₃]
    calc R * H q * Rᴴ = R * (H q * Rᴴ * ((H q)⁻¹ * H q)) := by
          rw [(hcan q hq).2, Matrix.mul_one, Matrix.mul_assoc]
      _ = R * ((H q * Rᴴ * (H q)⁻¹) * H q) := by simp only [Matrix.mul_assoc]
      _ = R * R * H q := by rw [hflip, Matrix.mul_assoc]
      _ = H p := by rw [hsq, Matrix.mul_assoc, (hcan q hq).2, Matrix.mul_one]

/-- **Frames of a family of Hermitian forms.**  Over a compact set that is star-shaped about `0`,
the members of a continuous family of invertible Hermitian matrices differ from the one at `0` by a
continuous change of basis. -/
theorem exists_frame [SeminormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P} (hK : IsCompact K)
    (hs : StarConvex ℝ 0 K) {H : P → Matrix n n ℂ} (hc : ContinuousOn H K)
    (hh : ∀ p ∈ K, (H p).IsHermitian) (hu : ∀ p ∈ K, IsUnit (H p)) :
    ∃ E : P → Matrix n n ℂ, ContinuousOn E K ∧ ∀ p ∈ K, E p * H p * (E p)ᴴ = H 0 := by
  obtain ⟨δ, hδ, R, hRc, hR⟩ := exists_isometry hK hc hh hu
  obtain ⟨r, hr, hbound⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨N, hN⟩ := exists_nat_gt (r / δ)
  have hNpos : (0 : ℝ) < N := (div_pos hr hδ).trans hN
  have hmem : ∀ p ∈ K, ∀ k : ℕ, k ≤ N → ((k : ℝ) / N) • p ∈ K := fun p hp k hk =>
    hs.smul_mem hp (by positivity) ((div_le_one hNpos).2 (by exact_mod_cast hk))
  have hstep : ∀ k : ℕ, k ≤ N → ∃ E : P → Matrix n n ℂ, ContinuousOn E K ∧
      ∀ p ∈ K, E p * H (((k : ℝ) / N) • p) * (E p)ᴴ = H 0 := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨fun _ => 1, continuousOn_const, fun p _ => by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨E, hEc, hE⟩ := ih (by omega)
      have hdist : ∀ p ∈ K, dist (((k : ℝ) / N) • p) (((k + 1 : ℕ) / N : ℝ) • p) < δ := by
        intro p hp
        rw [dist_eq_norm, ← sub_smul, norm_smul]
        have : ‖(k : ℝ) / N - ((k + 1 : ℕ) : ℝ) / N‖ = 1 / N := by
          rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hNpos]
          simp
        rw [this, one_div, inv_mul_lt_iff₀ hNpos]
        exact (hbound p hp).trans_lt ((div_lt_iff₀ hδ).1 hN)
      refine ⟨fun p => E p * R (((k : ℝ) / N) • p, ((k + 1 : ℕ) / N : ℝ) • p), ?_, fun p hp => ?_⟩
      · refine hEc.mul (hRc.comp (by fun_prop) fun p hp => ?_)
        exact ⟨hmem p hp k (by omega), hmem p hp (k + 1) hk, hdist p hp⟩
      · rw [conjTranspose_mul, ← hE p hp,
          ← hR _ (hmem p hp k (by omega)) _ (hmem p hp (k + 1) hk) (hdist p hp)]
        simp only [Matrix.mul_assoc]
  obtain ⟨E, hEc, hE⟩ := hstep N le_rfl
  exact ⟨E, hEc, fun p hp => by simpa [div_self hNpos.ne'] using hE p hp⟩

end ComparisonTheorems.Walker

end
