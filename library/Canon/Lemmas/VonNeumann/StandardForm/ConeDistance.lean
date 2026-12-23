import Canon.Lemmas.VonNeumann.Bicommutant
import Canon.Lemmas.VonNeumann.StandardForm.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Distances in the cone of a standard form

Two vectors of the cone are close to each other when their functionals on the algebra are: the
square of the distance is at most the norm of the difference of the functionals.

## Main results

* `VonNeumannAlgebra.StandardForm.exists_norm_sub_sq_le`: Araki's inequality.
-/

universe u

open TomitaTakesaki
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

namespace StandardForm

variable (S : StandardForm M)

/-- The inner product of two vectors of the cone is nonnegative. -/
theorem inner_nonneg {a b : S.space} (ha : a ∈ S.cone) (hb : b ∈ S.cone) : 0 ≤ ⟪a, b⟫_ℂ := by
  rw [S.cone_eq] at ha
  exact ha b hb

attribute [local instance] InnerProductSpace.complexToReal

/-- A vector that the conjugation fixes is the difference of two orthogonal vectors of the cone. -/
theorem exists_sub_eq {v : S.space} (hv : S.J v = v) :
    ∃ a ∈ S.cone, ∃ b ∈ S.cone, v = a - b ∧ ⟪a, b⟫_ℂ = 0 := by
  have hc := convex_of_selfDual S.cone_eq
  obtain ⟨a, ha, hmin⟩ := exists_norm_eq_iInf_of_complete_convex ⟨0, S.zero_mem_cone⟩
    S.isClosed_cone.isComplete hc v
  have key := (norm_eq_iInf_iff_real_inner_le_zero hc ha).1 hmin
  have hJ : ∀ w ∈ S.cone, (⟪a - v, w⟫_ℂ).im = 0 := fun w hw => by
    have h := inner_map_map_antiunitary S.J (a - v) w
    rw [map_sub, S.J_of_mem_cone a ha, hv, S.J_of_mem_cone w hw, ← inner_conj_symm w] at h
    exact Complex.conj_eq_iff_im.1 h.symm
  have h₀ : ∀ w ∈ S.cone, 0 ≤ (⟪a - v, w⟫_ℂ).re := fun w hw => by
    have h := key (a + w) (S.add_mem_cone ha hw)
    rw [add_sub_cancel_left, real_inner_eq_re_inner ℂ, ← neg_sub a v, inner_neg_left] at h
    simpa using h
  refine ⟨a, ha, a - v, ?_, (sub_sub_cancel a v).symm, ?_⟩
  · rw [S.cone_eq]
    exact fun w hw => Complex.nonneg_iff.2 ⟨h₀ w hw, (hJ w hw).symm⟩
  · have h := key 0 S.zero_mem_cone
    rw [zero_sub, real_inner_eq_re_inner ℂ, ← neg_sub a v, inner_neg_neg] at h
    rw [← inner_conj_symm, show ⟪a - v, a⟫_ℂ = 0 from
      Complex.ext (le_antisymm h (h₀ a ha)) (hJ a ha), map_zero]

/-- Orthogonal vectors of the cone have orthogonal orbits. -/
theorem inner_rep_eq_zero {a b : S.space} (ha : a ∈ S.cone) (hb : b ∈ S.cone)
    (hab : ⟪a, b⟫_ℂ = 0) (x : M.toStarSubalgebra) : ⟪a, S.rep x b⟫_ℂ = 0 := by
  have key : ∀ y : M.toStarSubalgebra, (⟪a, S.rep y b⟫_ℂ).re = 0 := fun y => by
    have h : ∀ t : ℝ, 0 ≤ (⟪a, S.rep y (S.J (S.rep y b))⟫_ℂ).re * (t * t) +
        2 * (⟪a, S.rep y b⟫_ℂ).re * t + 0 := fun t => by
      have h := S.inner_nonneg ha (S.mul_right_mem_cone (1 + (t : ℂ) • y) b hb)
      have hJ := congrArg Complex.re (inner_map_map_antiunitary S.J (S.rep y b) a)
      rw [S.J_of_mem_cone a ha, ← Complex.conj_re, inner_conj_symm] at hJ
      simp only [S.right_apply, star_star, map_add, map_one, map_smul, add_apply, one_apply_eq_self,
        smul_apply, map_smulₛₗ, Complex.conj_ofReal, S.J_of_mem_cone b hb, inner_add_right,
        inner_smul_right, hab] at h
      have h' := (Complex.nonneg_iff.1 h).1
      simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.zero_re, hJ] at h'
      linarith
    have := discrim_le_zero h
    rw [discrim] at this
    nlinarith
  refine Complex.ext (key x) ?_
  have := key (Complex.I • x)
  rw [map_smul, smul_apply, inner_smul_right] at this
  simpa using this

/-- **Araki's inequality**: the square of the distance of two vectors of the cone is at most the
norm of the difference of their functionals. -/
theorem exists_norm_sub_sq_le {ξ η : S.space} (hξ : ξ ∈ S.cone) (hη : η ∈ S.cone) :
    ∃ x : M.toStarSubalgebra, ‖(x : H →L[ℂ] H)‖ ≤ 1 ∧
      ‖ξ - η‖ ^ 2 ≤ (⟪ξ, S.rep x ξ⟫_ℂ - ⟪η, S.rep x η⟫_ℂ).re := by
  obtain ⟨a, ha, b, hb, h, hab⟩ := S.exists_sub_eq (v := ξ - η)
    (by rw [map_sub, S.J_of_mem_cone ξ hξ, S.J_of_mem_cone η hη])
  set V := Bicommutant.orbitClosure S.algebra.commutant.toStarSubalgebra a
  have hP : V.starProjection ∈ S.algebra.commutant.commutant := mem_commutant_iff.2 fun g hg =>
    Bicommutant.starProjection_orbitClosure_mem_centralizer _ a g hg
  rw [commutant_commutant] at hP
  obtain ⟨e, he⟩ := IsNormalMap.mem_range.1 hP
  have hea : S.rep e a = a := by
    rw [he]
    exact Submodule.starProjection_eq_self_iff.2 (Bicommutant.self_mem_orbitClosure _ a)
  have heb : S.rep e b = 0 := by
    rw [he, Submodule.starProjection_apply_eq_zero_iff]
    refine (Submodule.orthogonal_closure _).ge ((Submodule.mem_orthogonal _ b).2 ?_)
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨y, rfl⟩ := S.mem_algebra_commutant.1 hc
    show ⟪(S.right y).unop a, b⟫_ℂ = 0
    rw [S.right_apply, S.J_of_mem_cone a ha, ← S.J_of_mem_cone b hb, inner_map_map_antiunitary]
    exact S.inner_rep_eq_zero hb ha (by rw [← inner_conj_symm, hab, map_zero]) _
  have hs : star e = e :=
    S.rep_injective (by rw [map_star, he, (isSelfAdjoint_starProjection V).star_eq])
  have hi : e * e = e :=
    S.rep_injective (by rw [map_mul, he]; exact V.isIdempotentElem_starProjection)
  have hx : star (e + e - 1) = e + e - 1 := by rw [star_sub, star_add, hs, star_one]
  have hx' : (e + e - 1) * (e + e - 1) = 1 := by
    simp only [sub_mul, mul_sub, add_mul, mul_add, hi, one_mul, mul_one]
    abel
  refine ⟨e + e - 1, (le_abs_self _).trans (abs_le_one_iff_mul_self_le_one.2 ?_), ?_⟩
  · have h₁ : star (e + e - 1 : M.toStarSubalgebra).1 * (e + e - 1 : M.toStarSubalgebra).1 = 1 :=
      congrArg Subtype.val ((congrArg (· * (e + e - 1)) hx).trans hx')
    rw [← CStarRing.norm_star_mul_self, h₁]
    exact ContinuousLinearMap.norm_id_le
  have hd : S.rep (e + e - 1) (ξ - η) = a + b := by
    have hv : ∀ v, S.rep (e + e - 1) v = S.rep e v + S.rep e v - v := fun v => by
      rw [map_sub, map_add, map_one]
      rfl
    rw [hv, h, map_sub, hea, heb]
    abel
  have hadj : ⟪ξ, S.rep (e + e - 1) η⟫_ℂ = ⟪S.rep (e + e - 1) ξ, η⟫_ℂ := by
    conv_lhs => rw [← hx, map_star, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  generalize S.rep (e + e - 1) = A at hd hadj ⊢
  have h₁ : (⟪ξ, A ξ⟫_ℂ - ⟪η, A η⟫_ℂ).re = (⟪ξ + η, a + b⟫_ℂ).re := by
    have h₀ : (⟪A ξ, η⟫_ℂ).re = (⟪η, A ξ⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
    rw [← hd, map_sub, inner_sub_right, inner_add_left, inner_add_left, hadj]
    simp only [Complex.add_re, Complex.sub_re, h₀]
    ring
  have h₂ : ‖ξ - η‖ ^ 2 = (⟪ξ - η, a - b⟫_ℂ).re := by
    rw [← h, inner_self_eq_norm_sq_to_K]
    norm_cast
  have h₃ := (Complex.nonneg_iff.1 (S.inner_nonneg hξ hb)).1
  have h₄ := (Complex.nonneg_iff.1 (S.inner_nonneg hη ha)).1
  rw [h₁, h₂]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, Complex.add_re,
    Complex.sub_re]
  linarith

end StandardForm

end VonNeumannAlgebra
