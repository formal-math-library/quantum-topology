/-
The quotients of a stabilization of a symmetry type are spheres.
-/
import Canon.Lemmas.SymmetryType.OrthogonalGroup
import Canon.Lemmas.SymmetryType.Tower

/-!
# The groups of a stabilization and spheres

The group `H_{m+1}` of a stabilization acts on the unit sphere of `ℝ^{m+1}` through `ρ_{m+1}`.  The
action is transitive for `m ≥ 1`, and the stabilizer of the first basis vector is `H_m`, so that
`H_{m+1} / H_m` is the sphere.

## Main results

* `SymmetryType.Stabilization.exists_quotient_homeomorph_sphere`
-/

open Matrix Metric

universe u

namespace SymmetryType.Stabilization

variable {n : ℕ} {H : Type u} [Group H] [TopologicalSpace H] {S : SymmetryType n H}

/-- Every unit vector is the first column of a matrix in the image of `ρ_{m+1}`, for `m ≥ 1`. -/
theorem exists_ρ_apply_zero_eq (T : S.Stabilization) {k : ℕ} (hk : 0 < n + k)
    {v : Fin (n + k + 1) → ℝ} (hv : v ⬝ᵥ v = 1) :
    ∃ g, ∀ i, (T.ρ (k + 1) g : Matrix (Fin (n + k + 1)) (Fin (n + k + 1)) ℝ) i 0 = v i := by
  obtain ⟨A, hA, hc⟩ := exists_mem_orthogonalGroup_mulVec_eq_single v 0
  rw [hv, Real.sqrt_one] at hc
  have hdet : A.det * A.det = 1 := by
    have := congrArg det ((mem_orthogonalGroup_iff _ _).1 hA)
    rwa [det_mul, det_transpose, det_one] at this
  let j : Fin (n + k + 1) := ⟨1, by omega⟩
  have hj : (0 : Fin (n + k + 1)) ≠ j := fun h => by simpa [j] using congrArg Fin.val h
  let d : Fin (n + k + 1) → ℝ := Function.update 1 j A.det
  have hd : ∀ i, d i * d i = 1 := fun i => by
    obtain rfl | h := eq_or_ne i j
    · simpa [d] using hdet
    · simp [d, h]
  have hD : diagonal d ∈ orthogonalGroup (Fin (n + k + 1)) ℝ := by
    rw [mem_orthogonalGroup_iff, diagonal_transpose, diagonal_mul_diagonal]
    simp [hd]
  have hB := (mem_orthogonalGroup_iff' _ _).1 (mul_mem hD hA)
  have hBv : (diagonal d * A) *ᵥ v = Pi.single 0 1 := by
    rw [← mulVec_mulVec, hc]
    ext i
    obtain rfl | h := eq_or_ne i 0
    · simp [mulVec_diagonal, d, hj]
    · simp [mulVec_diagonal, h]
  have hBdet : (diagonal d * A)ᵀ.det = 1 := by
    rw [det_transpose, det_mul, det_diagonal, Finset.prod_eq_single j (by
      intro i _ hi
      simp [d, hi]) (by simp)]
    simpa [d] using hdet
  obtain ⟨g, hg⟩ := T.exists_ρ_eq_of_det_eq_one (k + 1) ⟨(diagonal d * A)ᵀ,
    (mem_orthogonalGroup_iff _ _).2 (by rw [transpose_transpose, hB])⟩ hBdet
  refine ⟨g, fun i => ?_⟩
  rw [hg]
  change (diagonal d * A)ᵀ i 0 = v i
  have := congrFun (congrArg ((diagonal d * A)ᵀ *ᵥ ·) hBv) i
  simp only [mulVec_mulVec, hB, one_mulVec, mulVec_single_one] at this
  exact this.symm

/-- **The quotients of a stabilization are spheres.**  For `m = n + k ≥ 1` the quotient
`H_{m+1} / H_m` is homeomorphic to the unit sphere of `ℝ^{m+1}`: the class of `g` goes to the first
column of the matrix `ρ_{m+1}(g)`. -/
theorem exists_quotient_homeomorph_sphere (T : S.Stabilization) {k : ℕ} (hk : 0 < n + k) :
    ∃ e : T.group (k + 1) ⧸ (T.incl k).range ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin (n + k + 1))) 1,
      ∀ (g : T.group (k + 1)) i, (e g).1 i =
        (T.ρ (k + 1) g : Matrix (Fin (n + k + 1)) (Fin (n + k + 1)) ℝ) i 0 := by
  let c (g : T.group (k + 1)) : EuclideanSpace ℝ (Fin (n + k + 1)) := WithLp.toLp 2 fun i =>
    (T.ρ (k + 1) g : Matrix (Fin (n + k + 1)) (Fin (n + k + 1)) ℝ) i 0
  have inner_c (g g' : T.group (k + 1)) : inner ℝ (c g) (c g') =
      (T.ρ (k + 1) (g⁻¹ * g') : Matrix (Fin (n + k + 1)) (Fin (n + k + 1)) ℝ) 0 0 := by
    rw [map_mul, map_inv]
    change _ = ∑ i, (T.ρ (k + 1) g : Matrix (Fin (n + k + 1)) (Fin (n + k + 1)) ℝ) i 0 *
      (T.ρ (k + 1) g' : Matrix (Fin (n + k + 1)) (Fin (n + k + 1)) ℝ) i 0
    simp only [c, PiLp.inner_apply, RCLike.inner_apply', conj_trivial]
    rfl
  have norm_c (g : T.group (k + 1)) : ‖c g‖ = 1 := by
    have h : inner ℝ (c g) (c g) = 1 := by
      rw [inner_c, inv_mul_cancel, map_one]
      exact one_apply_eq _
    rwa [real_inner_self_eq_norm_sq, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at h
  have hc (g g' : T.group (k + 1)) : c g = c g' ↔ g⁻¹ * g' ∈ (T.incl k).range := by
    rw [← inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) (norm_c g) (norm_c g'), inner_c]
    exact (T.mem_range_incl_iff k).symm
  have hcont : Continuous fun g => (⟨c g, by simpa using norm_c g⟩ :
      sphere (0 : EuclideanSpace ℝ (Fin (n + k + 1))) 1) := by
    have := continuous_subtype_val.comp (T.continuous_ρ (k + 1))
    exact .subtype_mk ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => this.matrix_elem i 0)) _
  have hquot := hcont.quotient_lift (s := QuotientGroup.leftRel (T.incl k).range) fun g g' h =>
    Subtype.ext ((hc g g').2 (QuotientGroup.leftRel_apply.1 h))
  have := T.compactSpace (k + 1)
  refine ⟨hquot.homeoOfEquivCompactToT2 (f := .ofBijective _ ⟨?_, ?_⟩), fun g i => rfl⟩
  · rintro ⟨g⟩ ⟨g'⟩ h
    exact Quotient.sound (QuotientGroup.leftRel_apply.2 ((hc g g').1 (congrArg Subtype.val h)))
  · rintro ⟨v, hv⟩
    obtain ⟨g, hg⟩ := T.exists_ρ_apply_zero_eq hk (v := v.ofLp) (by
      have h := real_inner_self_eq_norm_sq v
      rwa [mem_sphere_zero_iff_norm.1 hv, one_pow, PiLp.inner_apply] at h)
    exact ⟨g, Subtype.ext (WithLp.ofLp_injective 2 (funext hg))⟩

end SymmetryType.Stabilization
