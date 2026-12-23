import Canon.Lemmas.Subfactor.StandardRep
import Canon.Lemmas.VonNeumann.CornerIdeal
import Canon.Lemmas.VonNeumann.TraceUnique
import Canon.Lemmas.VonNeumann.VectorSum
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Averaging over the unitaries of a subfactor and simple corners

Let `θ` be a star-homomorphism of a factor `N` with a trace into a corner `Q R Q` of a von Neumann
algebra `R` with a trace `t`, with `θ 1 = Q`, and suppose the corner has a trace-preserving
conditional expectation onto `θ N` that satisfies the Pimsner–Popa inequality. This file proves
that the corner splits as a finite sum of right ideals `p i * R * Q` that are simple as bimodules
over `N` and `R` (`VonNeumannAlgebra.exists_simple_decomposition`).

The analytic core is an averaging argument in the Hilbert space of the trace: the closed convex
hull of the conjugates `θ u * e * star (θ u)` of a projection `e` by the unitaries `u` of `N` has
a unique point of least norm, which is therefore fixed by every conjugation
(`VonNeumannAlgebra.exists_forall_unitary_comm_of_conjugates`). Under a minimal projection `p` of
the relative commutant this point is a nonzero multiple of `p`, so a sub-bimodule that holds `e`
comes arbitrarily close to `p` in the trace norm
(`VonNeumannAlgebra.exists_mem_trace_star_mul_self_lt`), and then holds `p` by the Pimsner–Popa
inequality.
-/

open ContinuousLinearMap
open scoped ComplexOrder InnerProductSpace

namespace VonNeumannAlgebra

section Hilbert

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- A nonempty complete convex subset of a complex inner product space has a point of least
norm. -/
theorem exists_forall_norm_le_of_convex {𝒦 : Set F} (hne : 𝒦.Nonempty) (hc : IsComplete 𝒦)
    (hconv : Convex ℝ 𝒦) : ∃ v ∈ 𝒦, ∀ w ∈ 𝒦, ‖v‖ ≤ ‖w‖ := by
  let : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
  obtain ⟨v, hv, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hc hconv 0
  refine ⟨v, hv, fun w hw => ?_⟩
  have h1 : ‖(0 : F) - v‖ ≤ ‖(0 : F) - w‖ := by
    rw [hmin]
    exact ciInf_le ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩ (⟨w, hw⟩ : 𝒦)
  simpa using h1

/-- The point of least norm of a convex set is unique. -/
theorem eq_of_forall_norm_le_of_convex {𝒦 : Set F} (hconv : Convex ℝ 𝒦) {v v' : F} (hv : v ∈ 𝒦)
    (hv' : v' ∈ 𝒦) (hmin : ∀ w ∈ 𝒦, ‖v‖ ≤ ‖w‖) (hle : ‖v'‖ ≤ ‖v‖) : v' = v := by
  have hm : (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • v' ∈ 𝒦 :=
    hconv hv hv' (by norm_num) (by norm_num) (by norm_num)
  have h1 := hmin _ hm
  have h2 : (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • v' = (1 / 2 : ℝ) • (v + v') := by
    rw [smul_add]
  rw [h2, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
  have h3 := parallelogram_law_with_norm ℂ v v'
  have h4 : ‖v - v'‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg v, norm_nonneg v', norm_nonneg (v + v')]
  have h5 : ‖v - v'‖ = 0 := by
    have := sq_nonneg ‖v - v'‖
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h4 this)
  exact (sub_eq_zero.1 (norm_eq_zero.1 h5)).symm

end Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

section TwoNorm

variable {ι : Type*} (Ξ : lp (fun _ : ι => K) 2)

omit [CompleteSpace K] in
/-- Left multiplication is bounded for the norm of `a ↦ (a Ξ_i)_i`. -/
theorem norm_ampApply_mul_left_le (x y : K →L[ℂ] K) :
    ‖ampApply Ξ (x * y)‖ ≤ ‖x‖ * ‖ampApply Ξ y‖ := by
  have h : ampApply Ξ (x * y) = ampApply (ampApply Ξ y) x := by
    ext i
    rfl
  rw [h]
  exact norm_ampApply_le _ x

end TwoNorm

section Unitary

/-- A self-adjoint element of norm at most one of a von Neumann algebra is the real part of a
unitary of the algebra. -/
theorem exists_unitary_add_star_eq (N : VonNeumannAlgebra H) {a : H →L[ℂ] H} (ha : a ∈ N)
    (hsa : IsSelfAdjoint a) (hnorm : ‖a‖ ≤ 1) :
    ∃ u ∈ N, star u * u = 1 ∧ u * star u = 1 ∧ u + star u = (2 : ℂ) • a := by
  have h0 : (0 : H →L[ℂ] H) ≤ 1 - a ^ 2 := by
    rwa [sub_nonneg, ← CStarAlgebra.norm_le_one_iff_of_nonneg (a ^ 2), sq, hsa.norm_mul_self,
      sq_le_one_iff₀ (norm_nonneg _)]
  have hs : CFC.sqrt (1 - a ^ 2) ∈ N := by
    rw [CFC.sqrt_eq_real_sqrt (1 - a ^ 2) h0, cfcₙ_eq_cfc]
    exact cfc_mem N (sub_mem (one_mem N) (pow_mem ha 2)) _
  have hu := hsa.self_add_I_smul_cfcSqrt_sub_sq_mem_unitary a hnorm
  have hss : star (CFC.sqrt (1 - a ^ 2)) = CFC.sqrt (1 - a ^ 2) :=
    (CFC.sqrt_nonneg (1 - a ^ 2)).isSelfAdjoint.star_eq
  refine ⟨a + Complex.I • CFC.sqrt (1 - a ^ 2), add_mem ha (N.smul_mem _ hs),
    (Unitary.mem_iff.1 hu).1, (Unitary.mem_iff.1 hu).2, ?_⟩
  rw [star_add, star_smul, hsa.star_eq, hss, Complex.star_def, Complex.conj_I, two_smul]
  module


variable {N : VonNeumannAlgebra H} {θ : (H →L[ℂ] H) → (K →L[ℂ] K)}

omit [CompleteSpace K] in
/-- An operator that commutes with the images under an additive homogeneous map `θ` of the
unitaries of a von Neumann algebra `N` commutes with the image of every element of `N`. -/
theorem mul_map_comm_of_forall_unitary
    (hθadd : ∀ a ∈ N, ∀ b ∈ N, θ (a + b) = θ a + θ b)
    (hθsmul : ∀ (c : ℂ), ∀ a ∈ N, θ (c • a) = c • θ a) {z : K →L[ℂ] K}
    (hz : ∀ u ∈ N, star u * u = 1 → u * star u = 1 → z * θ u = θ u * z) {a : H →L[ℂ] H}
    (ha : a ∈ N) : z * θ a = θ a * z := by
  -- self-adjoint contractions
  have h1 : ∀ b ∈ N, IsSelfAdjoint b → ‖b‖ ≤ 1 → z * θ b = θ b * z := by
    intro b hb hsb hnb
    obtain ⟨u, hu, hu1, hu2, hub⟩ := exists_unitary_add_star_eq N hb hsb hnb
    have hb' : b = (1 / 2 : ℂ) • (u + star u) := by
      rw [hub, smul_smul]
      norm_num
    have hsu : star u ∈ N := star_mem hu
    rw [hb', hθsmul _ _ (add_mem hu hsu), hθadd _ hu _ hsu, mul_smul_comm, smul_mul_assoc,
      mul_add, add_mul, hz u hu hu1 hu2, hz (star u) hsu (by rwa [star_star])
        (by rwa [star_star])]
  -- self-adjoint elements
  have h2 : ∀ b ∈ N, IsSelfAdjoint b → z * θ b = θ b * z := by
    intro b hb hsb
    rcases eq_or_ne b 0 with rfl | hb0
    · have h0 : θ 0 = 0 := by
        have := hθsmul 0 0 (zero_mem N)
        rwa [zero_smul, zero_smul] at this
      rw [h0, mul_zero, zero_mul]
    · have hn : (0 : ℝ) < ‖b‖ := norm_pos_iff.2 hb0
      have hb' : ((‖b‖⁻¹ : ℝ) : ℂ) • b ∈ N := N.smul_mem _ hb
      have hs' : IsSelfAdjoint (((‖b‖⁻¹ : ℝ) : ℂ) • b) := by
        rw [IsSelfAdjoint, star_smul, hsb.star_eq, Complex.star_def, Complex.conj_ofReal]
      have hn' : ‖((‖b‖⁻¹ : ℝ) : ℂ) • b‖ ≤ 1 := by
        rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      have h := h1 _ hb' hs' hn'
      have hb'' : b = ((‖b‖ : ℝ) : ℂ) • (((‖b‖⁻¹ : ℝ) : ℂ) • b) := by
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn.ne', Complex.ofReal_one, one_smul]
      rw [hb'', hθsmul _ _ hb', mul_smul_comm, smul_mul_assoc, h]
  -- the general case
  have hx : (1 / 2 : ℂ) • (a + star a) ∈ N := N.smul_mem _ (add_mem ha (star_mem ha))
  have hy : (-Complex.I / 2 : ℂ) • (a - star a) ∈ N := N.smul_mem _ (sub_mem ha (star_mem ha))
  have hxs : IsSelfAdjoint ((1 / 2 : ℂ) • (a + star a)) := by
    rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm, Complex.star_def]
    congr 1
    rw [map_div₀, map_one, map_ofNat]
  have hys : IsSelfAdjoint ((-Complex.I / 2 : ℂ) • (a - star a)) := by
    rw [IsSelfAdjoint, star_smul, star_sub, star_star, Complex.star_def]
    have : (starRingEnd ℂ) (-Complex.I / 2) = Complex.I / 2 := by
      rw [map_div₀, map_neg, Complex.conj_I, neg_neg, map_ofNat]
    rw [this, ← neg_sub a (star a), smul_neg, ← neg_smul]
    congr 1
    ring
  have hdec : a = (1 / 2 : ℂ) • (a + star a) +
      Complex.I • ((-Complex.I / 2 : ℂ) • (a - star a)) := by
    rw [smul_smul]
    have : Complex.I * (-Complex.I / 2) = 1 / 2 := by
      rw [mul_div_assoc', mul_neg, Complex.I_mul_I]
      norm_num
    rw [this, ← smul_add]
    have : a + star a + (a - star a) = (2 : ℂ) • a := by
      rw [two_smul]
      abel
    rw [this, smul_smul]
    norm_num
  rw [hdec, hθadd _ hx _ (N.smul_mem _ hy), hθsmul _ _ hy, mul_add, add_mul, mul_smul_comm,
    smul_mul_assoc, h2 _ hx hxs, h2 _ hy hys]

end Unitary

section Averaging

variable {N : VonNeumannAlgebra H} {R : VonNeumannAlgebra K} {θ : (H →L[ℂ] H) → (K →L[ℂ] K)}

/-- The conjugates `θ u * e * star (θ u)` of an operator `e` by the images of the unitaries `u`
of `N`. -/
def conjugates (N : VonNeumannAlgebra H) (θ : (H →L[ℂ] H) → (K →L[ℂ] K)) (e : K →L[ℂ] K) :
    Set (K →L[ℂ] K) :=
  {y | ∃ u ∈ N, star u * u = 1 ∧ u * star u = 1 ∧ y = θ u * e * star (θ u)}

/-- **Averaging over the unitaries of `N`.** Let `θ` be a star-homomorphism of `N` into a corner
`Q R Q` of a von Neumann algebra `R` on which the vector-sum functional of `Ξ` is a faithful
trace, and `e` a projection of the corner. The closed convex hull, in the norm of
`a ↦ (a Ξ_i)_i`, of the conjugates of `e` by the unitaries of `N` holds an element `z` of `R`
with `0 ≤ z ≤ 1` that commutes with the images of all the unitaries of `N`: its point of least
norm. -/
theorem exists_forall_unitary_comm_of_conjugates {ι : Type*} (Ξ : lp (fun _ : ι => K) 2)
    (htr : ∀ x ∈ R, ∀ y ∈ R, vecSum Ξ (x * y) = vecSum Ξ (y * x))
    (hf : ∀ a ∈ R, ampApply Ξ a = 0 → a = 0) {Q : K →L[ℂ] K} (hθR : ∀ a ∈ N, θ a ∈ R)
    (hθmul : ∀ a ∈ N, ∀ b ∈ N, θ (a * b) = θ a * θ b)
    (hθstar : ∀ a ∈ N, θ (star a) = star (θ a)) (hθone : θ 1 = Q) {e : K →L[ℂ] K}
    (heR : e ∈ R) (he : IsStarProjection e) (hQe : Q * e = e) :
    ∃ z ∈ R, 0 ≤ z ∧ z ≤ 1 ∧
      (∀ u ∈ N, star u * u = 1 → u * star u = 1 → z * θ u = θ u * z) ∧ Q * z = z ∧ z * Q = z ∧
      ∀ δ : ℝ, 0 < δ → ∃ a ∈ convexHull ℝ (conjugates N θ e), ‖ampApply Ξ (a - z)‖ < δ := by
  have hQQ : Q * Q = Q := by rw [← hθone, ← hθmul 1 (one_mem N) 1 (one_mem N), one_mul]
  have hQstar : star Q = Q := by rw [← hθone, ← hθstar 1 (one_mem N), star_one]
  have hQproj : IsStarProjection Q := ⟨hQQ, hQstar⟩
  have heQ : e * Q = e := by
    have := congrArg star hQe
    rwa [star_mul, hQstar, he.isSelfAdjoint.star_eq] at this
  set X := conjugates N θ e with hX
  set 𝒜 := convexHull ℝ X with h𝒜
  set S : Set (K →L[ℂ] K) := {h | h ∈ R ∧ 0 ≤ h ∧ h ≤ 1} with hS
  have hθu : ∀ u ∈ N, star u * u = 1 → star (θ u) * θ u = Q := by
    intro u hu hu1
    rw [← hθstar u hu, ← hθmul _ (star_mem hu) u hu, hu1, hθone]
  have hQnorm : ‖Q‖ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg Q hQproj.nonneg).2 hQproj.le_one
  have hθnorm : ∀ u ∈ N, star u * u = 1 → ‖θ u‖ ≤ 1 := by
    intro u hu hu1
    have h := CStarRing.norm_star_mul_self (x := θ u)
    rw [hθu u hu hu1] at h
    nlinarith [norm_nonneg (θ u)]
  have hXS : X ⊆ S := by
    rintro y ⟨u, hu, hu1, hu2, rfl⟩
    have hproj : IsStarProjection (θ u * e * star (θ u)) := by
      refine ⟨?_, ?_⟩
      · show θ u * e * star (θ u) * (θ u * e * star (θ u)) = _
        calc θ u * e * star (θ u) * (θ u * e * star (θ u))
            = θ u * (e * (star (θ u) * θ u)) * e * star (θ u) := by simp only [mul_assoc]
          _ = θ u * e * star (θ u) := by
            rw [hθu u hu hu1, heQ, mul_assoc (θ u) e e, he.isIdempotentElem.eq]
      · show star (θ u * e * star (θ u)) = _
        rw [star_mul, star_mul, star_star, he.isSelfAdjoint.star_eq, mul_assoc]
    exact ⟨mul_mem (mul_mem (hθR u hu) heR) (star_mem (hθR u hu)), hproj.nonneg, hproj.le_one⟩
  have hSconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · have : a • x + b • y = (a : ℂ) • x + (b : ℂ) • y := by
        rw [Complex.coe_smul, Complex.coe_smul]
      rw [this]
      exact add_mem (R.smul_mem _ hx.1) (R.smul_mem _ hy.1)
    · exact add_nonneg (smul_nonneg ha hx.2.1) (smul_nonneg hb hy.2.1)
    · calc a • x + b • y ≤ a • (1 : K →L[ℂ] K) + b • (1 : K →L[ℂ] K) :=
            add_le_add (smul_le_smul_of_nonneg_left hx.2.2 ha)
              (smul_le_smul_of_nonneg_left hy.2.2 hb)
        _ = 1 := by rw [← add_smul, hab, one_smul]
  have h𝒜S : 𝒜 ⊆ S := convexHull_min hXS hSconv
  have hΦlin : IsLinearMap ℝ (ampApply Ξ) :=
    ⟨ampApply_add Ξ, fun c a => by
      ext i
      simp⟩
  set 𝒦 := closure (ampApply Ξ '' 𝒜) with h𝒦
  have h𝒦conv : Convex ℝ 𝒦 := ((convex_convexHull ℝ X).is_linear_image hΦlin).closure
  have heX : e ∈ X :=
    ⟨1, one_mem N, by rw [star_one, one_mul], by rw [star_one, one_mul], by
      rw [hθone, hQe, hQstar, heQ]⟩
  have h𝒦ne : 𝒦.Nonempty := ⟨ampApply Ξ e, subset_closure ⟨e, subset_convexHull ℝ X heX, rfl⟩⟩
  obtain ⟨v, hv, hmin⟩ := exists_forall_norm_le_of_convex h𝒦ne isClosed_closure.isComplete h𝒦conv
  have h𝒦S : 𝒦 ⊆ ampApply Ξ '' S :=
    closure_minimal (Set.image_mono h𝒜S) (isClosed_image_ampApply R Ξ hf)
  obtain ⟨z, ⟨hzR, hz0, hz1⟩, rfl⟩ := h𝒦S hv
  have happ : ∀ δ : ℝ, 0 < δ → ∃ a ∈ 𝒜, ‖ampApply Ξ (a - z)‖ < δ := by
    intro δ hδ
    obtain ⟨_, ⟨a, ha, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hv δ hδ
    refine ⟨a, ha, ?_⟩
    rw [ampApply_sub, ← dist_eq_norm, dist_comm]
    exact hd
  have hconj : ∀ u ∈ N, star u * u = 1 → u * star u = 1 →
      ∀ a ∈ 𝒜, θ u * a * star (θ u) ∈ 𝒜 := by
    intro u hu hu1 hu2
    have hc : Convex ℝ {a | θ u * a * star (θ u) ∈ 𝒜} := by
      intro x hx y hy a b ha hb hab
      show θ u * (a • x + b • y) * star (θ u) ∈ 𝒜
      have : θ u * (a • x + b • y) * star (θ u) =
          a • (θ u * x * star (θ u)) + b • (θ u * y * star (θ u)) := by
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      rw [this]
      exact (convex_convexHull ℝ X) hx hy ha hb hab
    refine convexHull_min ?_ hc
    rintro y ⟨w, hw, hw1, hw2, rfl⟩
    refine subset_convexHull ℝ X ⟨u * w, mul_mem hu hw, ?_, ?_, ?_⟩
    · rw [star_mul, mul_assoc, ← mul_assoc (star u), hu1, one_mul, hw1]
    · rw [star_mul, mul_assoc, ← mul_assoc w, hw2, one_mul, hu2]
    · rw [hθmul u hu w hw, star_mul]
      simp only [mul_assoc]
  have hcontr : ∀ u ∈ N, star u * u = 1 → ∀ x ∈ R,
      ‖ampApply Ξ (θ u * x * star (θ u))‖ ≤ ‖ampApply Ξ x‖ := by
    intro u hu hu1 x hx
    have hθuR := hθR u hu
    have hn := hθnorm u hu hu1
    calc ‖ampApply Ξ (θ u * x * star (θ u))‖
        ≤ ‖star (θ u)‖ * ‖ampApply Ξ (θ u * x)‖ :=
          norm_ampApply_mul_le htr (mul_mem hθuR hx) (star_mem hθuR)
      _ ≤ 1 * ‖ampApply Ξ (θ u * x)‖ := by
          rw [norm_star]
          exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)
      _ = ‖ampApply Ξ (θ u * x)‖ := one_mul _
      _ ≤ ‖θ u‖ * ‖ampApply Ξ x‖ := norm_ampApply_mul_left_le Ξ _ _
      _ ≤ 1 * ‖ampApply Ξ x‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg _)
      _ = ‖ampApply Ξ x‖ := one_mul _
  have hinv : ∀ u ∈ N, star u * u = 1 → u * star u = 1 → θ u * z * star (θ u) = z := by
    intro u hu hu1 hu2
    have hzuR : θ u * z * star (θ u) ∈ R :=
      mul_mem (mul_mem (hθR u hu) hzR) (star_mem (hθR u hu))
    have hmem : ampApply Ξ (θ u * z * star (θ u)) ∈ 𝒦 := by
      rw [h𝒦, Metric.mem_closure_iff]
      intro δ hδ
      obtain ⟨a, ha, had⟩ := happ δ hδ
      refine ⟨_, ⟨θ u * a * star (θ u), hconj u hu hu1 hu2 a ha, rfl⟩, ?_⟩
      rw [dist_eq_norm, ← ampApply_sub]
      have : θ u * z * star (θ u) - θ u * a * star (θ u) = θ u * (z - a) * star (θ u) := by
        rw [mul_sub, sub_mul]
      rw [this]
      have haR : a ∈ R := (h𝒜S ha).1
      calc ‖ampApply Ξ (θ u * (z - a) * star (θ u))‖ ≤ ‖ampApply Ξ (z - a)‖ :=
            hcontr u hu hu1 _ (sub_mem hzR haR)
        _ = ‖ampApply Ξ (a - z)‖ := by rw [ampApply_sub, ampApply_sub, norm_sub_rev]
        _ < δ := had
    have heq := eq_of_forall_norm_le_of_convex h𝒦conv hv hmem hmin (hcontr u hu hu1 z hzR)
    have h0 : ampApply Ξ (θ u * z * star (θ u) - z) = 0 := by rw [ampApply_sub, heq, sub_self]
    exact sub_eq_zero.1 (hf _ (sub_mem hzuR hzR) h0)
  have hQzQ : Q * z * Q = z := by
    have := hinv 1 (one_mem N) (by rw [star_one, one_mul]) (by rw [star_one, one_mul])
    rwa [hθone, hQstar] at this
  have hQz : Q * z = z := by
    calc Q * z = Q * (Q * z * Q) := by rw [hQzQ]
      _ = Q * z * Q := by rw [← mul_assoc, ← mul_assoc, hQQ]
      _ = z := hQzQ
  have hzQ : z * Q = z := by
    calc z * Q = Q * z * Q * Q := by rw [hQzQ]
      _ = Q * z * Q := by rw [mul_assoc (Q * z), hQQ]
      _ = z := hQzQ
  refine ⟨z, hzR, hz0, hz1, fun u hu hu1 hu2 => ?_, hQz, hzQ, happ⟩
  calc z * θ u = θ u * z * star (θ u) * θ u := by rw [hinv u hu hu1 hu2]
    _ = θ u * (z * (star (θ u) * θ u)) := by simp only [mul_assoc]
    _ = θ u * z := by rw [hθu u hu hu1, hzQ]

/-- **A sub-bimodule that meets a minimal corner is dense in it for the trace norm.** Let `θ` be a
star-homomorphism of `N` into the corner `Q R Q` of a von Neumann algebra `R` with a trace `t`,
with `θ 1 = Q`, and `p` a minimal projection of the relative commutant of `θ N` in the corner.
Let `I` be a set of operators that is closed under addition, under right multiplication by `R`
and under left multiplication by `θ N`, and that holds a nonzero projection `e` of `R` with
`p * e = e`. Then `I` holds elements `r = p * r * p` of `R` as close to `p` in the trace norm
as we wish.

The element `z` of least trace norm in the closed convex hull of the conjugates of `e` by the
unitaries of `N` commutes with `θ N` and satisfies `z = p * z * p`, so it is a multiple `s • p`
of `p`; its trace is that of `e`, so `s ≠ 0`; the convex combinations of conjugates of `e` lie
in `I` and approach `s • p`. -/
theorem exists_mem_trace_star_mul_self_lt {t : (K →L[ℂ] K) → ℂ} (ht : R.IsTrace t)
    {Q : K →L[ℂ] K} (hθR : ∀ a ∈ N, θ a ∈ R)
    (hθadd : ∀ a ∈ N, ∀ b ∈ N, θ (a + b) = θ a + θ b)
    (hθsmul : ∀ (c : ℂ), ∀ a ∈ N, θ (c • a) = c • θ a)
    (hθmul : ∀ a ∈ N, ∀ b ∈ N, θ (a * b) = θ a * θ b)
    (hθstar : ∀ a ∈ N, θ (star a) = star (θ a)) (hθone : θ 1 = Q)
    {p : K →L[ℂ] K} (hp : IsStarProjection p) (hpR : p ∈ R) (hpQ : Q * p = p)
    (hpθ : ∀ a ∈ N, p * θ a = θ a * p)
    (hpmin : ∀ c ∈ R, (∀ a ∈ N, c * θ a = θ a * c) → ∃ s : ℂ, p * c * p = s • p)
    {e : K →L[ℂ] K} (he : IsStarProjection e) (heR : e ∈ R) (he0 : e ≠ 0) (hpe : p * e = e)
    (I : Set (K →L[ℂ] K)) (hIadd : ∀ y ∈ I, ∀ z ∈ I, y + z ∈ I)
    (hIr : ∀ y ∈ I, ∀ w ∈ R, y * w ∈ I) (hIl : ∀ a ∈ N, ∀ y ∈ I, θ a * y ∈ I)
    (heI : e ∈ I) {ε : ℝ} (hε : 0 < ε) :
    ∃ r ∈ I, r ∈ R ∧ p * r = r ∧ r * p = r ∧ (t (star (p - r) * (p - r))).re < ε := by
  obtain ⟨Ξ, hΞ, hΞf⟩ := ht.exists_vecSum
  have htr : ∀ x ∈ R, ∀ y ∈ R, vecSum Ξ (x * y) = vecSum Ξ (y * x) := fun x hx y hy => by
    rw [← hΞ _ (mul_mem hx hy), ← hΞ _ (mul_mem hy hx), ht.mul_comm hx hy]
  have hQstar : star Q = Q := by rw [← hθone, ← hθstar 1 (one_mem N), star_one]
  have hep : e * p = e := by
    have := congrArg star hpe
    rwa [star_mul, hp.isSelfAdjoint.star_eq, he.isSelfAdjoint.star_eq] at this
  have hQe : Q * e = e := by rw [← hpe, ← mul_assoc, hpQ]
  obtain ⟨z, hzR, hz0, -, hzu, -, -, happ⟩ :=
    exists_forall_unitary_comm_of_conjugates Ξ htr hΞf hθR hθmul hθstar hθone heR he hQe
  have hzθ : ∀ a ∈ N, z * θ a = θ a * z := fun a ha =>
    mul_map_comm_of_forall_unitary hθadd hθsmul hzu ha
  -- the convex combinations of conjugates of `e` stay in `I`, in `R` and under `p`
  set G : Set (K →L[ℂ] K) := {y | y ∈ I ∧ y ∈ R ∧ p * y = y ∧ y * p = y ∧ t y = t e} with hG
  have hGconv : Convex ℝ G := by
    intro x hx y hy a b ha hb hab
    have hsm : ∀ (c : ℝ) (w : K →L[ℂ] K), c • w = w * ((c : ℂ) • (1 : K →L[ℂ] K)) := by
      intro c w
      rw [mul_smul_comm, mul_one, Complex.coe_smul]
    have h1R : ∀ c : ℝ, ((c : ℂ) • (1 : K →L[ℂ] K)) ∈ R := fun c => R.smul_mem _ (one_mem R)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hsm a x, hsm b y]
      exact hIadd _ (hIr _ hx.1 _ (h1R a)) _ (hIr _ hy.1 _ (h1R b))
    · rw [hsm a x, hsm b y]
      exact add_mem (mul_mem hx.2.1 (h1R a)) (mul_mem hy.2.1 (h1R b))
    · rw [mul_add, mul_smul_comm, mul_smul_comm, hx.2.2.1, hy.2.2.1]
    · rw [add_mul, smul_mul_assoc, smul_mul_assoc, hx.2.2.2.1, hy.2.2.2.1]
    · have e1 : a • x = (a : ℂ) • x := (Complex.coe_smul a x).symm
      have e2 : b • y = (b : ℂ) • y := (Complex.coe_smul b y).symm
      rw [e1, e2, ht.map_add (R.smul_mem _ hx.2.1) (R.smul_mem _ hy.2.1), ht.map_smul _ hx.2.1,
        ht.map_smul _ hy.2.1, hx.2.2.2.2, hy.2.2.2.2, ← add_mul, ← Complex.ofReal_add, hab,
        Complex.ofReal_one, one_mul]
  have hXG : conjugates N θ e ⊆ G := by
    rintro y ⟨u, hu, hu1, -, rfl⟩
    have hθuR := hθR u hu
    have hsθ : star (θ u) = θ (star u) := (hθstar u hu).symm
    refine ⟨hIr _ (hIl u hu e heI) _ (star_mem hθuR),
      mul_mem (mul_mem hθuR heR) (star_mem hθuR), ?_, ?_, ?_⟩
    · rw [← mul_assoc, ← mul_assoc, hpθ u hu, mul_assoc (θ u) p e, hpe]
    · rw [hsθ, mul_assoc, ← hpθ _ (star_mem hu), ← mul_assoc, mul_assoc (θ u) e p, hep]
    · rw [ht.mul_comm (mul_mem hθuR heR) (star_mem hθuR), ← mul_assoc, hsθ,
        ← hθmul _ (star_mem hu) u hu, hu1, hθone, hQe]
  have h𝒜G : convexHull ℝ (conjugates N θ e) ⊆ G := convexHull_min hXG hGconv
  -- `z = p * z * p`
  have hpn : ‖p‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg p hp.nonneg).2 hp.le_one
  have hpz : p * z = z := by
    have h0 : ampApply Ξ (p * z - z) = 0 := by
      rw [← norm_le_zero_iff]
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      obtain ⟨a, ha, had⟩ := happ (δ / 2) (half_pos hδ)
      have hpa : p * a = a := (h𝒜G ha).2.2.1
      have hd : p * z - z = p * (z - a) - (z - a) := by
        rw [mul_sub, hpa]
        abel
      have hn : ‖ampApply Ξ (z - a)‖ < δ / 2 := by
        rwa [ampApply_sub, norm_sub_rev, ← ampApply_sub]
      calc ‖ampApply Ξ (p * z - z)‖ = ‖ampApply Ξ (p * (z - a)) - ampApply Ξ (z - a)‖ := by
            rw [hd, ampApply_sub]
        _ ≤ ‖ampApply Ξ (p * (z - a))‖ + ‖ampApply Ξ (z - a)‖ := norm_sub_le _ _
        _ ≤ ‖p‖ * ‖ampApply Ξ (z - a)‖ + ‖ampApply Ξ (z - a)‖ :=
            add_le_add (norm_ampApply_mul_left_le Ξ _ _) le_rfl
        _ ≤ 1 * ‖ampApply Ξ (z - a)‖ + ‖ampApply Ξ (z - a)‖ :=
            add_le_add (mul_le_mul_of_nonneg_right hpn (norm_nonneg _)) le_rfl
        _ ≤ 0 + δ := by linarith
    exact sub_eq_zero.1 (hΞf _ (sub_mem (mul_mem hpR hzR) hzR) h0)
  have hzp : z * p = z := by
    have := congrArg star hpz
    rwa [star_mul, hp.isSelfAdjoint.star_eq, hz0.isSelfAdjoint.star_eq] at this
  obtain ⟨s, hs⟩ := hpmin z hzR hzθ
  have hzs : z = s • p := by rw [← hs, hpz, hzp]
  -- the trace of `z` is the trace of `e`
  have htz : t z = t e := by
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨a, ha, had⟩ := happ (δ / (‖Ξ‖ + 1)) (div_pos hδ (by positivity))
    obtain ⟨-, haR, -, -, hta⟩ := h𝒜G ha
    have hn : ‖ampApply Ξ (z - a)‖ < δ / (‖Ξ‖ + 1) := by
      rwa [ampApply_sub, norm_sub_rev, ← ampApply_sub]
    have h1 : t z - t e = ⟪Ξ, ampApply Ξ (z - a)⟫_ℂ := by
      rw [← hta, ← ht.map_sub hzR haR, hΞ _ (sub_mem hzR haR)]
      rfl
    rw [h1, zero_add]
    calc ‖⟪Ξ, ampApply Ξ (z - a)⟫_ℂ‖ ≤ ‖Ξ‖ * ‖ampApply Ξ (z - a)‖ := norm_inner_le_norm _ _
      _ ≤ (‖Ξ‖ + 1) * (δ / (‖Ξ‖ + 1)) :=
          mul_le_mul (by linarith) hn.le (norm_nonneg _) (by positivity)
      _ = δ := by field_simp
  have hte : 0 < (t e).re := ht.re_pos_of_isStarProjection heR he he0
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hzs
    rw [← htz, hzs, ht.map_zero, Complex.zero_re] at hte
    exact lt_irrefl 0 hte
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 hs0
  obtain ⟨a, ha, had⟩ := happ (‖s‖ * √ε) (mul_pos hsn (Real.sqrt_pos.2 hε))
  obtain ⟨haI, haR, hpa, hap, -⟩ := h𝒜G ha
  have hrR : s⁻¹ • a ∈ R := R.smul_mem _ haR
  refine ⟨s⁻¹ • a, ?_, hrR, ?_, ?_, ?_⟩
  · have : s⁻¹ • a = a * (s⁻¹ • (1 : K →L[ℂ] K)) := by rw [mul_smul_comm, mul_one]
    rw [this]
    exact hIr _ haI _ (R.smul_mem _ (one_mem R))
  · rw [mul_smul_comm, hpa]
  · rw [smul_mul_assoc, hap]
  · have h1 : p - s⁻¹ • a = s⁻¹ • (z - a) := by
      rw [hzs, smul_sub, smul_smul, inv_mul_cancel₀ hs0, one_smul]
    have hmem : p - s⁻¹ • a ∈ R := sub_mem hpR hrR
    have h2 : t (star (p - s⁻¹ • a) * (p - s⁻¹ • a)) =
        ((‖ampApply Ξ (p - s⁻¹ • a)‖ ^ 2 : ℝ) : ℂ) := by
      rw [hΞ _ (mul_mem (star_mem hmem) hmem), vecSum_star_mul_self]
    have h3 : ‖ampApply Ξ (z - a)‖ < ‖s‖ * √ε := by
      rwa [ampApply_sub, norm_sub_rev, ← ampApply_sub]
    have h4 : ‖ampApply Ξ (z - a)‖ ^ 2 < ‖s‖ ^ 2 * ε := by
      have := pow_lt_pow_left₀ h3 (norm_nonneg _) two_ne_zero
      rwa [mul_pow, Real.sq_sqrt hε.le] at this
    rw [h2, Complex.ofReal_re, h1, ampApply_smul, norm_smul, norm_inv, mul_pow]
    calc ‖s‖⁻¹ ^ 2 * ‖ampApply Ξ (z - a)‖ ^ 2 < ‖s‖⁻¹ ^ 2 * (‖s‖ ^ 2 * ε) :=
          mul_lt_mul_of_pos_left h4 (by positivity)
      _ = ε := by field_simp

end Averaging

/-- **Simple decomposition of a corner over a subfactor of finite index.** Let `N` be a factor
with a trace, `R` a von Neumann algebra with a trace `t`, `Q` a nonzero projection of `R`, `θ` a
star-homomorphism of `N` into the corner `Q R Q` with `θ 1 = Q`, and `E` a map of the corner
into `θ N` that is bimodular over `θ N`, preserves `t` and satisfies the Pimsner–Popa inequality
`‖star y * y‖ ≤ C * ‖E (star y * y)‖`. Then `Q` is a finite sum of pairwise orthogonal nonzero
projections `p i` of `R` that commute with `θ N` and are minimal with this property, and every
nonzero `z` in `p i * R` generates `p i`: it is a finite sum `∑ θ (a l) * z * w l` with `a l` in
`N` and `w l` in `R`. So the right ideals `p i * R * Q` are simple bimodules over `N` and `R`. -/
theorem exists_simple_decomposition (N : VonNeumannAlgebra H) (hN : N.IsFactorB)
    {tN : (H →L[ℂ] H) → ℂ} (htN : N.IsTrace tN) (R : VonNeumannAlgebra K)
    {t : (K →L[ℂ] K) → ℂ} (ht : R.IsTrace t) (Q : K →L[ℂ] K) (hQ : IsStarProjection Q)
    (hQR : Q ∈ R) (hQ0 : Q ≠ 0) (θ : (H →L[ℂ] H) → (K →L[ℂ] K)) (hθR : ∀ a ∈ N, θ a ∈ R)
    (hθadd : ∀ a ∈ N, ∀ b ∈ N, θ (a + b) = θ a + θ b)
    (hθsmul : ∀ (c : ℂ), ∀ a ∈ N, θ (c • a) = c • θ a)
    (hθmul : ∀ a ∈ N, ∀ b ∈ N, θ (a * b) = θ a * θ b)
    (hθstar : ∀ a ∈ N, θ (star a) = star (θ a)) (hθone : θ 1 = Q)
    (E : (K →L[ℂ] K) → (K →L[ℂ] K)) (hE : ∀ y ∈ R, Q * y * Q = y → ∃ a ∈ N, E y = θ a)
    (hEbim : ∀ a ∈ N, ∀ b ∈ N, ∀ y ∈ R, Q * y * Q = y → E (θ a * y * θ b) = θ a * E y * θ b)
    (hEt : ∀ y ∈ R, Q * y * Q = y → t (E y) = t y) (C : ℝ)
    (hEpp : ∀ y ∈ R, Q * y * Q = y → ‖star y * y‖ ≤ C * ‖E (star y * y)‖) :
    ∃ (s : ℕ) (p : Fin s → K →L[ℂ] K),
      (∀ i, IsStarProjection (p i) ∧ p i ∈ R ∧ p i ≠ 0 ∧ ∀ a ∈ N, p i * θ a = θ a * p i) ∧
      (∀ i j, i ≠ j → p i * p j = 0) ∧ ∑ i, p i = Q ∧
      (∀ i, ∀ c ∈ R, (∀ a ∈ N, c * θ a = θ a * c) → ∃ z : ℂ, p i * c * p i = z • p i) ∧
      ∀ i, ∀ z ∈ R, p i * z = z → z ≠ 0 →
        ∃ (m : ℕ) (a : Fin m → H →L[ℂ] H) (w : Fin m → K →L[ℂ] K),
          (∀ l, a l ∈ N) ∧ (∀ l, w l ∈ R) ∧ ∑ l, θ (a l) * z * w l = p i := by
  classical
  obtain ⟨s, p, hp, horth, hsum, hmin⟩ := exists_minimal_decomposition hN htN ht hQR hQ0 hθadd
    hθsmul hθmul hθstar hθone hE hEbim hEt hEpp
  refine ⟨s, p, hp, horth, hsum, hmin, fun i z hzR hpz hz0 => ?_⟩
  have hQQ : Q * Q = Q := hQ.isIdempotentElem.eq
  have htQ : 0 < (t Q).re := ht.re_pos_of_isStarProjection hQR hQ hQ0
  have hQθ : ∀ a ∈ N, Q * θ a = θ a * Q := by
    intro a ha
    rw [← hθone, ← hθmul 1 (one_mem N) a ha, ← hθmul a ha 1 (one_mem N), one_mul, mul_one]
  have hC : 0 < C := by
    have h := trace_le_mul_trace_of_commute hN htN ht hQR hQ0 hθadd hθsmul hθmul hθstar hθone
      hE hEbim hEt hEpp hQ hQR hQQ hQ0 hQθ
    by_contra hC
    rw [not_lt] at hC
    nlinarith
  obtain ⟨hpi, hpiR, -, hpiθ⟩ := hp i
  have hQp : Q * p i = p i := by
    rw [← hsum, Finset.sum_mul, Finset.sum_eq_single i]
    · exact hpi.isIdempotentElem.eq
    · intro j _ hj
      exact horth j i hj
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hQz : Q * z = z := by rw [← hpz, ← mul_assoc, hQp]
  -- the sub-bimodule generated by `z`
  set I : Set (K →L[ℂ] K) := {y | ∃ (m : ℕ) (a : Fin m → H →L[ℂ] H) (w : Fin m → K →L[ℂ] K),
    (∀ l, a l ∈ N) ∧ (∀ l, w l ∈ R) ∧ ∑ l, θ (a l) * z * w l = y} with hI
  have hIadd : ∀ y ∈ I, ∀ y' ∈ I, y + y' ∈ I := by
    rintro _ ⟨m, a, w, ha, hw, rfl⟩ _ ⟨m', a', w', ha', hw', rfl⟩
    refine ⟨m + m', Fin.append a a', Fin.append w w', fun l => ?_, fun l => ?_, ?_⟩
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) l
      · rw [Fin.append_left]
        exact ha j
      · rw [Fin.append_right]
        exact ha' j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) l
      · rw [Fin.append_left]
        exact hw j
      · rw [Fin.append_right]
        exact hw' j
    · rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
  have hIr : ∀ y ∈ I, ∀ w ∈ R, y * w ∈ I := by
    rintro _ ⟨m, a, w, ha, hw, rfl⟩ w' hw'
    refine ⟨m, a, fun l => w l * w', ha, fun l => mul_mem (hw l) hw', ?_⟩
    rw [Finset.sum_mul]
    simp only [mul_assoc]
  have hIl : ∀ b ∈ N, ∀ y ∈ I, θ b * y ∈ I := by
    rintro b hb _ ⟨m, a, w, ha, hw, rfl⟩
    refine ⟨m, fun l => b * a l, w, fun l => mul_mem hb (ha l), hw, ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hθmul b hb _ (ha l)]
    simp only [mul_assoc]
  -- a nonzero projection under `p i` in the sub-bimodule
  have hzz : z * star z ∈ R := mul_mem hzR (star_mem hzR)
  have hzz0 : z * star z ≠ 0 := by
    intro h
    have h' := CStarRing.norm_self_mul_star (x := z)
    rw [h, norm_zero] at h'
    exact hz0 (norm_eq_zero.1 (mul_self_eq_zero.1 h'.symm))
  obtain ⟨e, k, heR, hkR, he, he0, -, hcomm, hfix⟩ :=
    exists_gap_projection R hzz (mul_star_self_nonneg z) hzz0
  have he_eq : e = z * (star z * k * k * e) := by
    conv_lhs => rw [← hfix]
    rw [hcomm.eq]
    simp only [mul_assoc]
  have hwR : star z * k * k * e ∈ R :=
    mul_mem (mul_mem (mul_mem (star_mem hzR) hkR) hkR) heR
  have heI : e ∈ I := by
    refine ⟨1, fun _ => 1, fun _ => star z * k * k * e, fun _ => one_mem N, fun _ => hwR, ?_⟩
    rw [Fin.sum_univ_one, hθone, hQz, ← he_eq]
  have hpe : p i * e = e := by
    conv_lhs => rw [he_eq]
    rw [← mul_assoc, hpz, ← he_eq]
  -- an element of the sub-bimodule close to `p i`, and the conclusion
  have hε : 0 < (t Q).re / (4 * C) := by positivity
  obtain ⟨r, hrI, hrR, hpr, hrp, hclose⟩ := exists_mem_trace_star_mul_self_lt ht hθR hθadd hθsmul
    hθmul hθstar hθone hpi hpiR hQp hpiθ (hmin i) he heR he0 hpe I hIadd hIr hIl heI hε
  have hclose' : 4 * C * (t (star (p i - r) * (p i - r))).re < (t Q).re := by
    rw [lt_div_iff₀ (by positivity)] at hclose
    linarith
  exact mem_of_trace_star_mul_self_lt hN htN ht hQ hQR hθR hθadd hθsmul hθmul hθstar hθone
    (fun y hy hyQ => exists_nonneg_map_eq ht hθR hθadd hθsmul hθmul hθstar hθone hE hEbim hEt
      hy hyQ) hEbim hEt hC hEpp hpi hpiR hQp hpiθ I hIadd hIr hIl hrI hrR hpr hrp hclose'

end VonNeumannAlgebra
