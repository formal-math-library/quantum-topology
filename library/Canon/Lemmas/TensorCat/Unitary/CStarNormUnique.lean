import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Normed.Group.Seminorm
import Mathlib.Analysis.Seminorm

/-!
# A C*-norm is determined by the algebra

On a complex algebra with an involution, a norm for which it is a C*-algebra is determined by the
spectra: `N a ^ 2` is the spectral radius of `star a * a`.

* `TensorCat.cstarNorm_sq_spectrum`: the spectrum of `star a * a` lies in the disc of radius
  `N a ^ 2` and meets its boundary.
-/

universe u

open Filter Topology

namespace TensorCat

/-- For a complete submultiplicative norm `N` with the C*-identity on a `*`-algebra over `ℂ`, the
spectrum of `star a * a` lies in the disc of radius `N a ^ 2`, and for a non-trivial algebra it
meets the boundary circle. -/
theorem cstarNorm_sq_spectrum {A : Type u} [R : Ring A] [Algebra ℂ A] [StarRing A]
    [StarModule ℂ A] (N : Seminorm ℂ A) (hdef : ∀ a, N a = 0 → a = 0)
    (hcomplete : ∀ u : ℕ → A, (∀ ε > 0, ∃ n, ∀ p ≥ n, ∀ q ≥ n, N (u p - u q) < ε) →
      ∃ b, Tendsto (fun n => N (u n - b)) atTop (𝓝 0))
    (hmul : ∀ a b, N (a * b) ≤ N a * N b) (hstar : ∀ a, N (star a * a) = N a ^ 2)
    [Nontrivial A] (a : A) :
    (∀ z ∈ spectrum ℂ (star a * a), ‖z‖ ≤ N a ^ 2) ∧
      ∃ z ∈ spectrum ℂ (star a * a), ‖z‖ = N a ^ 2 := by
  let n : AddGroupNorm A :=
    { toFun := N
      map_zero' := map_zero N
      add_le' := map_add_le_add N
      neg' := map_neg_eq_map N
      eq_zero_of_map_eq_zero' := hdef }
  let G : NormedAddCommGroup A := AddGroupNorm.toNormedAddCommGroup n
  let _ : NormedRing A :=
    { toNorm := G.toNorm
      toRing := R
      toMetricSpace := G.toMetricSpace
      dist_eq := G.dist_eq
      norm_mul_le := hmul }
  let _ : NormedAlgebra ℂ A :=
    { ‹Algebra ℂ A› with norm_smul_le := fun r x => (map_smul_eq_mul N r x).le }
  have : CompleteSpace A := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
    obtain ⟨b, hb⟩ := hcomplete u fun ε hε => by
      obtain ⟨m, hm⟩ := Metric.cauchySeq_iff.1 hu ε hε
      exact ⟨m, fun p hp q hq => (dist_eq_norm (u p) (u q)).symm.trans_lt (hm p hp q hq)⟩
    exact ⟨b, tendsto_iff_norm_sub_tendsto_zero.2 hb⟩
  have : CStarRing A :=
    ⟨fun x => le_of_eq (show N x * N x = N (star x * x) by rw [hstar, sq])⟩
  let _ : CStarAlgebra A := {}
  have hr : spectralRadius ℂ (star a * a) = ‖star a * a‖₊ :=
    (IsSelfAdjoint.star_mul_self a).spectralRadius_eq_nnnorm
  have hN : ‖star a * a‖ = N a ^ 2 := hstar a
  refine ⟨fun z hz => ?_, ?_⟩
  · rw [← hN]
    have h : (‖z‖₊ : ENNReal) ≤ spectralRadius ℂ (star a * a) :=
      le_iSup₂ (f := fun (k : ℂ) (_ : k ∈ spectrum ℂ (star a * a)) => (‖k‖₊ : ENNReal)) z hz
    rw [hr] at h
    exact_mod_cast h
  · obtain ⟨z, hz, hzr⟩ := spectrum.exists_nnnorm_eq_spectralRadius (star a * a)
    refine ⟨z, hz, ?_⟩
    rw [hr] at hzr
    rw [← hN]
    exact congrArg NNReal.toReal (ENNReal.coe_inj.1 hzr)

end TensorCat
