import Canon.Lemmas.VonNeumann.TracialGNS
import Canon.Lemmas.VonNeumann.TracialAF.Density
import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# A factor criterion by mixing

If every element `a` of a `*`-algebra with a tracial state can be moved by a unitary of the
algebra to an element whose trace against `a⋆` factorises, the generated von Neumann algebra is a
factor: a central vector is fixed by these unitaries, so its norm is the size of its component
along the cyclic vector.

## Main results

* `TracialData.isFactor_subAlg_of_mixing`: the criterion.
-/

open scoped InnerProductSpace ComplexConjugate

open Filter Topology

namespace TracialData

universe u

variable {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
  {D : TracialData H₀}

/-- **Mixing gives a factor.** Let every `a` in `B` have a unitary `w` in `B` with
`tr (a⋆ (w a w⋆)) = conj (tr a) * tr a`. Then the von Neumann algebra of `B` is a factor. -/
theorem isFactor_subAlg_of_mixing (B : StarSubalgebra ℂ D.alg)
    (hmix : ∀ a ∈ B, ∃ w ∈ B, star w * w = 1 ∧ w * star w = 1 ∧
      D.tr (star a * (w * a * star w)) = conj (D.tr a) * D.tr a) :
    (D.subAlg B).IsFactorB := by
  refine isFactor_subAlg _ fun ζ hζ hcentral => ?_
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.1 hζ
  choose a ha hav using hv
  obtain rfl : v = fun n => D.vec (a n) := funext fun n => (hav n).symm
  choose w hw hw1 hw2 htrw using fun n => hmix (a n) (ha n)
  have hconj : ∀ n c, D.tr (w n * c * star (w n)) = D.tr c := fun n c => by
    rw [D.tr_mul_comm, ← mul_assoc, hw1, one_mul]
  have hnorm : ∀ n, ‖D.vec (w n * a n * star (w n))‖ = ‖D.vec (a n)‖ := fun n => by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [D.norm_vec_sq, D.norm_vec_sq, ← hconj n (star (a n) * a n)]
    congr 2
    simp only [star_mul, star_star, mul_assoc]
    rw [← mul_assoc (star (w n)) (w n), hw1, one_mul]
  have hfix : ∀ n, ⟪ζ, D.vec (w n * a n * star (w n))⟫_ℂ = ⟪ζ, D.vec (a n)⟫_ℂ := fun n => by
    rw [hcentral _ (mul_mem (hw n) (ha n)) _ (star_mem (hw n)), ← mul_assoc, hw1, one_mul]
  set κ := ⟪D.Ω, ζ⟫_ℂ with hκ
  have htr : Tendsto (fun n => D.tr (a n)) atTop (𝓝 κ) := by
    have h2 : Tendsto (fun n => ⟪D.Ω, D.vec (a n)⟫_ℂ) atTop (𝓝 κ) :=
      tendsto_const_nhds.inner hlim
    refine h2.congr fun n => ?_
    show ⟪D.Ω, D.vec (a n)⟫_ℂ = _
    rw [← D.rep_Ω, D.inner_Ω_rep]
  have h1 : Tendsto (fun n => ⟪ζ, D.vec (w n * a n * star (w n))⟫_ℂ) atTop (𝓝 ⟪ζ, ζ⟫_ℂ) := by
    simp only [hfix]
    exact tendsto_const_nhds.inner hlim
  have h2 : Tendsto (fun n => ⟪ζ - D.vec (a n), D.vec (w n * a n * star (w n))⟫_ℂ) atTop
      (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _)
      (fun n => (norm_inner_le_norm _ _).trans_eq (by rw [hnorm n])) ?_
    have h := (tendsto_const_nhds (x := ζ)).sub hlim
    rw [sub_self] at h
    simpa using h.norm.mul hlim.norm
  have h3 : Tendsto (fun n => conj (D.tr (a n)) * D.tr (a n)) atTop (𝓝 (conj κ * κ)) :=
    ((Complex.continuous_conj.tendsto κ).comp htr).mul htr
  have h4 : ⟪ζ, ζ⟫_ℂ = conj κ * κ := by
    refine tendsto_nhds_unique h1 ?_
    have h := h2.add h3
    rw [zero_add] at h
    refine h.congr fun n => ?_
    rw [← htrw n, ← D.inner_vec, ← inner_add_left, sub_add_cancel]
  refine ⟨κ, sub_eq_zero.1 ?_⟩
  rw [← inner_self_eq_zero (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, h4,
    ← inner_conj_symm ζ D.Ω, ← hκ, inner_self_eq_norm_sq_to_K, D.norm_Ω]
  push_cast
  ring

end TracialData
