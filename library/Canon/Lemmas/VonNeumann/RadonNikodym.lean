import Canon.Lemmas.VonNeumann.VectorSum
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic

/-!
# A Radon–Nikodym lemma for faithful normal traces

Let `N` be a von Neumann algebra on `H` and `ξ : ℓ²(ι, H)` a square-summable family whose
vector-sum functional `ω = vecSum ξ` is tracial and faithful on `N`. The main result,
`VonNeumannAlgebra.exists_radonNikodym`, says that a functional `a ↦ ⟪ζ, ampApply ξ a⟫` with
`0 ≤ φ a ≤ ω a` on the positive elements of `N` is of the form `a ↦ ω (h * a)` for some `h ∈ N`
with `0 ≤ h ≤ 1`.

The proof projects onto the closed convex set `{(h ξ_i)_i | h ∈ N, 0 ≤ h ≤ 1}` of `ℓ²(ι, H)` and
uses the continuous functional calculus to test the variational inequality against approximate
support projections.
-/

open scoped InnerProductSpace ComplexOrder ENNReal
open Filter Topology

namespace VonNeumannAlgebra

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Nearest point of a closed convex subset of a complex Hilbert space, with its variational
inequality. -/
theorem exists_forall_re_inner_sub_le_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {C : Set E} (hne : C.Nonempty) (hcl : IsClosed C)
    (hconv : ∀ v ∈ C, ∀ w ∈ C, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ((1 - t : ℝ) : ℂ) • v + ((t : ℝ) : ℂ) • w ∈ C) (u : E) :
    ∃ v ∈ C, ∀ w ∈ C, RCLike.re ⟪u - v, w - v⟫_ℂ ≤ 0 := by
  let _ : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  have hconv' : Convex ℝ C := by
    intro v hv w hw a b ha hb hab
    have h := hconv v hv w hw b hb (by linarith)
    have ha' : a = 1 - b := by linarith
    rw [ha']
    exact h
  obtain ⟨v, hv, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hconv' u
  refine ⟨v, hv, fun w hw => ?_⟩
  have h := (norm_eq_iInf_iff_real_inner_le_zero hconv' hv).mp hmin w hw
  rwa [real_inner_eq_re_inner ℂ] at h

/-- For a self-adjoint operator `s` and `ε > 0` there is a function `h` of `s` with `0 ≤ h ≤ 1`,
commuting with everything that commutes with `s`, such that `s⁺ - ε ≤ s * h`. -/
theorem exists_approx_support (s : H →L[ℂ] H) (hs : IsSelfAdjoint s) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : H →L[ℂ] H, 0 ≤ h ∧ h ≤ 1 ∧ (∀ b, Commute s b → Commute h b) ∧
      s⁺ - (ε : ℂ) • (1 : H →L[ℂ] H) ≤ s * h := by
  set g : ℝ → ℝ := fun t => min 1 (max t 0 / ε) with hg
  have hgc : Continuous g := by fun_prop
  refine ⟨cfc g s, ?_, ?_, ?_, ?_⟩
  · exact cfc_nonneg fun x _ => le_min zero_le_one (div_nonneg (le_max_right _ _) hε.le)
  · exact cfc_le_one _ _ fun x _ => min_le_left _ _
  · exact fun b hb => hb.cfc_real g
  · have e1 : s * cfc g s = cfc (fun t => t * g t) s := by
      rw [cfc_mul (fun t => t) g s, cfc_id' ℝ s]
    have e2 : s⁺ - (ε : ℂ) • (1 : H →L[ℂ] H) = cfc (fun t : ℝ => max t 0 - ε) s := by
      rw [cfc_sub (fun t : ℝ => max t 0) (fun _ => ε) s, cfc_const ε s, CFC.posPart_def,
        cfcₙ_eq_cfc]
      congr 1
    rw [e1, e2]
    refine cfc_mono fun t _ => ?_
    simp only [hg]
    rcases le_or_gt ε (max t 0) with h | h
    · have h1 : 1 ≤ max t 0 / ε := (one_le_div hε).mpr h
      have h2 : max t 0 = t := by
        rcases le_total t 0 with h3 | h3
        · rw [max_eq_right h3] at h; linarith
        · exact max_eq_left h3
      rw [min_eq_left h1, h2]; linarith
    · rcases le_total t 0 with h3 | h3
      · rw [max_eq_right h3]; simp; linarith
      · rw [max_eq_left h3] at h ⊢
        have : 0 ≤ t * min 1 (t / ε) := mul_nonneg h3 (le_min zero_le_one (div_nonneg h3 hε.le))
        linarith

/-- An operator commuting with everything that commutes with an element of a von Neumann
algebra lies in that algebra. -/
theorem mem_of_forall_commute (N : VonNeumannAlgebra H) {x y : H →L[ℂ] H} (hx : x ∈ N)
    (h : ∀ b, Commute x b → Commute y b) : y ∈ N := by
  rw [← N.commutant_commutant, mem_commutant_iff]
  intro g hg
  exact ((h g ((mem_commutant_iff.mp hg) x hx)).eq).symm

/-- The positive part of an element of a von Neumann algebra belongs to it. -/
theorem posPart_mem (N : VonNeumannAlgebra H) {x : H →L[ℂ] H} (hx : x ∈ N) : x⁺ ∈ N :=
  N.mem_of_forall_commute hx fun _ hb => hb.cfcₙ_real _

/-- The negative part of an element of a von Neumann algebra belongs to it. -/
theorem negPart_mem (N : VonNeumannAlgebra H) {x : H →L[ℂ] H} (hx : x ∈ N) : x⁻ ∈ N :=
  N.mem_of_forall_commute hx fun _ hb => hb.cfcₙ_real _

/-- The square root of a positive element of a von Neumann algebra belongs to it. -/
theorem sqrt_mem (N : VonNeumannAlgebra H) {x : H →L[ℂ] H} (hx : x ∈ N) : CFC.sqrt x ∈ N :=
  N.mem_of_forall_commute hx fun _ hb => hb.cfcₙ_nnreal _

/-- On a von Neumann algebra on which the vector-sum functional `ω` of `ξ` is tracial, `ω (s * h)`
for the self-adjoint part `s` of `w` and a self-adjoint `h` is the real part of the `ℓ²` inner
product of `(w ξ_i)_i` and `(h ξ_i)_i`. -/
theorem vecSum_realPart_mul (N : VonNeumannAlgebra H) (ξ : lp (fun _ : ι => H) 2)
    (htr : ∀ a ∈ N, ∀ b ∈ N, vecSum ξ (a * b) = vecSum ξ (b * a))
    {w h : H →L[ℂ] H} (hw : w ∈ N) (hh : h ∈ N) (hsa : IsSelfAdjoint h) :
    vecSum ξ (((1 / 2 : ℂ) • (w + star w)) * h) =
      ((RCLike.re ⟪ampApply ξ w, ampApply ξ h⟫_ℂ : ℝ) : ℂ) := by
  have h1 : vecSum ξ (star w * h) = ⟪ampApply ξ w, ampApply ξ h⟫_ℂ := (inner_ampApply ξ w h).symm
  have h2 : vecSum ξ (w * h) = starRingEnd ℂ ⟪ampApply ξ w, ampApply ξ h⟫_ℂ := by
    rw [htr w hw h hh, ← h1, ← vecSum_star, star_mul, star_star, hsa.star_eq]
  rw [smul_mul_assoc, vecSum_smul, add_mul, vecSum_add, h1, h2]
  set z := ⟪ampApply ξ w, ampApply ξ h⟫_ℂ
  apply Complex.ext
  · simp; ring
  · simp

/-- A Hilbert space estimate used in the Radon–Nikodym lemma: if `v` is a point of a set, `δ`
satisfies the variational inequality at `v` against `y`, and `x` is `η`-close to `δ`, then
`‖δ‖² ≤ re ⟪v + δ, x⟫ - re ⟪x, y⟫ + η (‖y‖ + ‖v + δ‖)`. -/
theorem norm_sq_le_of_variational {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {δ v x y : E} {η : ℝ} (hx : ‖δ - x‖ ≤ η) (hvar : RCLike.re ⟪δ, y - v⟫_ℂ ≤ 0) :
    ‖δ‖ ^ 2 ≤ RCLike.re ⟪v + δ, x⟫_ℂ - RCLike.re ⟪x, y⟫_ℂ + η * (‖y‖ + ‖v + δ‖) := by
  have hη : 0 ≤ η := (norm_nonneg _).trans hx
  have b1 : RCLike.re ⟪x, y⟫_ℂ =
      RCLike.re ⟪δ, y - v⟫_ℂ + RCLike.re ⟪δ, v⟫_ℂ - RCLike.re ⟪δ - x, y⟫_ℂ := by
    rw [inner_sub_right, inner_sub_left]
    simp only [map_sub]
    ring
  have b2 : -(η * ‖y‖) ≤ RCLike.re ⟪δ - x, y⟫_ℂ := by
    have h1 : ‖⟪δ - x, y⟫_ℂ‖ ≤ η * ‖y‖ :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    exact (neg_le_neg h1).trans (neg_le_of_abs_le (RCLike.abs_re_le_norm _))
  have b3 : RCLike.re ⟪v + δ, x⟫_ℂ =
      RCLike.re ⟪v, δ⟫_ℂ + RCLike.re ⟪δ, δ⟫_ℂ - RCLike.re ⟪v + δ, δ - x⟫_ℂ := by
    rw [inner_sub_right, inner_add_left, inner_add_left]
    simp only [map_sub, map_add]
    ring
  have b4 : RCLike.re ⟪v + δ, δ - x⟫_ℂ ≤ η * ‖v + δ‖ := by
    have h1 : ‖⟪v + δ, δ - x⟫_ℂ‖ ≤ ‖v + δ‖ * η :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
    have h2 := (le_abs_self _).trans ((RCLike.abs_re_le_norm _).trans h1)
    linarith
  have b5 : RCLike.re ⟪v, δ⟫_ℂ = RCLike.re ⟪δ, v⟫_ℂ := inner_re_symm _ _
  have b6 : RCLike.re ⟪δ, δ⟫_ℂ = ‖δ‖ ^ 2 := inner_self_eq_norm_sq _
  rw [b3, b1, b5, b6]
  linarith

/-- If `φ a = ⟪ζ, (a ξ_i)_i⟫` is nonnegative on the positive elements of `N`, then it is real on
the self-adjoint elements of `N`. -/
theorem im_inner_ampApply_eq_zero (N : VonNeumannAlgebra H) (ξ ζ : lp (fun _ : ι => H) 2)
    (hpos : ∀ a ∈ N, 0 ≤ a → 0 ≤ ⟪ζ, ampApply ξ a⟫_ℂ) {t : H →L[ℂ] H} (ht : t ∈ N)
    (hsa : IsSelfAdjoint t) : (⟪ζ, ampApply ξ t⟫_ℂ).im = 0 := by
  have e : t = t⁺ - t⁻ := (CFC.posPart_sub_negPart t hsa).symm
  have h1 := hpos _ (N.posPart_mem ht) (CFC.posPart_nonneg t)
  have h2 := hpos _ (N.negPart_mem ht) (CFC.negPart_nonneg t)
  rw [Complex.nonneg_iff] at h1 h2
  rw [e, ampApply_sub, inner_sub_right, Complex.sub_im, ← h1.2, ← h2.2, sub_zero]

/-- If `φ a = ⟪ζ, (a ξ_i)_i⟫` is nonnegative on the positive elements of `N`, then the real part
of `φ w` is `φ` of the self-adjoint part of `w`. -/
theorem re_inner_ampApply_realPart (N : VonNeumannAlgebra H) (ξ ζ : lp (fun _ : ι => H) 2)
    (hpos : ∀ a ∈ N, 0 ≤ a → 0 ≤ ⟪ζ, ampApply ξ a⟫_ℂ) {w : H →L[ℂ] H} (hw : w ∈ N) :
    (⟪ζ, ampApply ξ ((1 / 2 : ℂ) • (w + star w))⟫_ℂ).re = (⟪ζ, ampApply ξ w⟫_ℂ).re := by
  obtain ⟨s, hs⟩ : ∃ s : H →L[ℂ] H, s = (1 / 2 : ℂ) • (w + star w) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : H →L[ℂ] H, t = (-Complex.I / 2 : ℂ) • (w - star w) := ⟨_, rfl⟩
  have htN : t ∈ N := by
    rw [ht]; exact N.toStarSubalgebra.smul_mem (sub_mem hw (star_mem hw)) _
  have htsa : IsSelfAdjoint t := by
    rw [isSelfAdjoint_iff, ht, star_smul, star_sub, star_star]
    have e : star (-Complex.I / 2 : ℂ) = Complex.I / 2 := by
      simp
    rw [e, ← neg_sub (star w) w, smul_neg, ← neg_smul]
    congr 1
    ring
  have hwst : w = s + Complex.I • t := by
    have e : Complex.I * (-Complex.I / 2) = 1 / 2 := by
      rw [mul_div_assoc', mul_neg, Complex.I_mul_I]; norm_num
    rw [hs, ht, smul_smul, e]
    module
  have h1 := N.im_inner_ampApply_eq_zero ξ ζ hpos htN htsa
  rw [← hs]
  conv_rhs => rw [hwst]
  rw [ampApply_add, ampApply_smul, inner_add_right, inner_smul_right, Complex.add_re,
    Complex.mul_re]
  simp [h1]

/-- For self-adjoint `s ∈ N` and `ε > 0`, the functional `φ a = ⟪ζ, (a ξ_i)_i⟫` (positive and
dominated by the vector-sum functional `ω` of `ξ` on `N`) satisfies
`φ s ≤ ω (s * h) + ε ‖ξ‖²` for some `h ∈ N` with `0 ≤ h ≤ 1`. -/
theorem exists_re_inner_le_vecSum_mul (N : VonNeumannAlgebra H) (ξ ζ : lp (fun _ : ι => H) 2)
    (hpos : ∀ a ∈ N, 0 ≤ a →
      0 ≤ ⟪ζ, ampApply ξ a⟫_ℂ ∧ ⟪ζ, ampApply ξ a⟫_ℂ ≤ vecSum ξ a)
    {s : H →L[ℂ] H} (hs : s ∈ N) (hsa : IsSelfAdjoint s) {ε : ℝ} (hε : 0 < ε) :
    ∃ h ∈ N, 0 ≤ h ∧ h ≤ 1 ∧
      (⟪ζ, ampApply ξ s⟫_ℂ).re ≤ (vecSum ξ (s * h)).re + ε * ‖ξ‖ ^ 2 := by
  obtain ⟨h, hh0, hh1, hhc, hhle⟩ := exists_approx_support s hsa hε
  refine ⟨h, N.mem_of_forall_commute hs hhc, hh0, hh1, ?_⟩
  have a1 := hpos _ (N.posPart_mem hs) (CFC.posPart_nonneg s)
  have a2 := (hpos _ (N.negPart_mem hs) (CFC.negPart_nonneg s)).1
  have a3 : ⟪ζ, ampApply ξ s⟫_ℂ = ⟪ζ, ampApply ξ s⁺⟫_ℂ - ⟪ζ, ampApply ξ s⁻⟫_ℂ := by
    rw [← inner_sub_right, ← ampApply_sub, CFC.posPart_sub_negPart s hsa]
  have a4 := vecSum_mono ξ hhle
  rw [vecSum_sub, vecSum_smul, vecSum_one, Complex.le_def] at a4
  have a5 := (Complex.le_def.mp a1.2).1
  have a6 := (Complex.nonneg_iff.mp a2).1
  have a7 := a4.1
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at a7
  rw [a3, Complex.sub_re]
  linarith

/-- **Radon–Nikodym lemma for a faithful normal trace.** Let `ω = ∑ i, ⟪ξ i, · ξ i⟫` be tracial
and faithful on the von Neumann algebra `N`, and let `ζ ∈ ℓ²` define a functional
`φ a = ⟪ζ, (a ξ_i)_i⟫` with `0 ≤ φ a ≤ ω a` for all positive `a ∈ N`. Then `φ = ω (h ·)` on `N`
for some `h ∈ N` with `0 ≤ h ≤ 1`. -/
theorem exists_radonNikodym (N : VonNeumannAlgebra H) (ξ ζ : lp (fun _ : ι => H) 2)
    (htr : ∀ a ∈ N, ∀ b ∈ N, vecSum ξ (a * b) = vecSum ξ (b * a))
    (hf : ∀ a ∈ N, ampApply ξ a = 0 → a = 0)
    (hpos : ∀ a ∈ N, 0 ≤ a →
      0 ≤ ⟪ζ, ampApply ξ a⟫_ℂ ∧ ⟪ζ, ampApply ξ a⟫_ℂ ≤ vecSum ξ a) :
    ∃ h ∈ N, 0 ≤ h ∧ h ≤ 1 ∧ ∀ a ∈ N, ⟪ζ, ampApply ξ a⟫_ℂ = vecSum ξ (h * a) := by
  classical
  -- the closed subspace generated by `N`
  let Λ : (H →L[ℂ] H) →ₗ[ℂ] lp (fun _ : ι => H) 2 :=
    { toFun := ampApply ξ
      map_add' := ampApply_add ξ
      map_smul' := ampApply_smul ξ }
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : Submodule ℂ (lp (fun _ : ι => H) 2),
      K₁ = Submodule.map Λ N.toStarSubalgebra.toSubalgebra.toSubmodule := ⟨_, rfl⟩
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : Submodule ℂ (lp (fun _ : ι => H) 2),
      K₀ = K₁.topologicalClosure := ⟨_, rfl⟩
  have hK₀c : IsClosed (K₀ : Set (lp (fun _ : ι => H) 2)) := by
    rw [hK₀]; exact K₁.isClosed_topologicalClosure
  have : CompleteSpace K₀ := hK₀c.completeSpace_coe
  have hΛK₁ : ∀ a ∈ N, ampApply ξ a ∈ K₁ := fun a ha => by
    rw [hK₁]; exact Submodule.mem_map_of_mem (f := Λ) ha
  have hΛK₀ : ∀ a ∈ N, ampApply ξ a ∈ K₀ := fun a ha => by
    rw [hK₀]; exact K₁.le_topologicalClosure (hΛK₁ a ha)
  obtain ⟨ζ', hζ'⟩ : ∃ ζ' : lp (fun _ : ι => H) 2, ζ' = K₀.starProjection ζ := ⟨_, rfl⟩
  have hζ'mem : ζ' ∈ K₀ := by rw [hζ']; exact Submodule.starProjection_apply_mem _ _
  have hζ'inner : ∀ w ∈ K₀, ⟪ζ', w⟫_ℂ = ⟪ζ, w⟫_ℂ := by
    intro w hw
    have h1 := Submodule.starProjection_inner_eq_zero (K := K₀) ζ w hw
    rw [inner_sub_left, sub_eq_zero] at h1
    rw [hζ']; exact h1.symm
  -- the closed convex set
  obtain ⟨C', hC'⟩ : ∃ C' : Set (H →L[ℂ] H), C' = {h | h ∈ N ∧ 0 ≤ h ∧ h ≤ 1} := ⟨_, rfl⟩
  have hCcl : IsClosed (ampApply ξ '' C') := by
    rw [hC']; exact isClosed_image_ampApply N ξ hf
  have hCne : (ampApply ξ '' C').Nonempty :=
    ⟨ampApply ξ 0, 0, by rw [hC']; exact ⟨zero_mem N, le_rfl, zero_le_one⟩, rfl⟩
  have hCconv : ∀ v ∈ ampApply ξ '' C', ∀ w ∈ ampApply ξ '' C', ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ((1 - t : ℝ) : ℂ) • v + ((t : ℝ) : ℂ) • w ∈ ampApply ξ '' C' := by
    rw [hC']
    rintro _ ⟨a, ⟨haN, ha0, ha1⟩, rfl⟩ _ ⟨b, ⟨hbN, hb0, hb1⟩, rfl⟩ t ht0 ht1
    refine ⟨((1 - t : ℝ) : ℂ) • a + ((t : ℝ) : ℂ) • b, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact add_mem (N.toStarSubalgebra.smul_mem haN _) (N.toStarSubalgebra.smul_mem hbN _)
    · have h1 : (0 : H →L[ℂ] H) ≤ (1 - t) • a := smul_nonneg (by linarith) ha0
      have h2 : (0 : H →L[ℂ] H) ≤ t • b := smul_nonneg ht0 hb0
      exact add_nonneg h1 h2
    · have h1 : (1 - t) • a ≤ (1 - t) • (1 : H →L[ℂ] H) :=
        smul_le_smul_of_nonneg_left ha1 (by linarith)
      have h2 : t • b ≤ t • (1 : H →L[ℂ] H) := smul_le_smul_of_nonneg_left hb1 ht0
      have h3 : (1 - t) • (1 : H →L[ℂ] H) + t • (1 : H →L[ℂ] H) = 1 := by
        rw [← add_smul]; simp
      calc ((1 - t : ℝ) : ℂ) • a + ((t : ℝ) : ℂ) • b = (1 - t) • a + t • b := rfl
        _ ≤ (1 - t) • (1 : H →L[ℂ] H) + t • (1 : H →L[ℂ] H) := add_le_add h1 h2
        _ = 1 := h3
    · rw [ampApply_add, ampApply_smul, ampApply_smul]
  obtain ⟨v, hvC, hvar⟩ := exists_forall_re_inner_sub_le_zero hCne hCcl hCconv ζ'
  obtain ⟨h, hhC, rfl⟩ := hvC
  have hhC' := hhC
  rw [hC'] at hhC'
  obtain ⟨hhN, hh0, hh1⟩ := hhC'
  obtain ⟨δ, hδ⟩ : ∃ δ : lp (fun _ : ι => H) 2, δ = ζ' - ampApply ξ h := ⟨_, rfl⟩
  rw [← hδ] at hvar
  have hζ'δ : ζ' = ampApply ξ h + δ := by rw [hδ]; abel
  have hδK₀ : δ ∈ K₀ := by rw [hδ]; exact sub_mem hζ'mem (hΛK₀ h hhN)
  have hbound : ∀ h' ∈ N, 0 ≤ h' → h' ≤ 1 → ‖ampApply ξ h'‖ ≤ ‖ξ‖ := by
    intro h' _ h0 h1
    have h2 : ‖h'‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg h' h0).mpr h1
    calc ‖ampApply ξ h'‖ ≤ ‖h'‖ * ‖ξ‖ := norm_ampApply_le ξ h'
      _ ≤ 1 * ‖ξ‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = ‖ξ‖ := one_mul _
  -- the key estimate
  have key : ∀ η > 0, ∀ ε > 0, ‖δ‖ ^ 2 ≤ η * (‖ξ‖ + ‖ζ'‖) + ε * ‖ξ‖ ^ 2 := by
    intro η hη ε hε
    have hδcl : δ ∈ closure (K₁ : Set (lp (fun _ : ι => H) 2)) := by
      rw [← Submodule.topologicalClosure_coe, ← hK₀]; exact hδK₀
    obtain ⟨x, hxK₁, hx⟩ := Metric.mem_closure_iff.mp hδcl η hη
    rw [hK₁] at hxK₁
    obtain ⟨w, hwN, rfl⟩ := hxK₁
    change dist δ (ampApply ξ w) < η at hx
    rw [dist_eq_norm] at hx
    have hwN' : w ∈ N := hwN
    obtain ⟨s, hs⟩ : ∃ s : H →L[ℂ] H, s = (1 / 2 : ℂ) • (w + star w) := ⟨_, rfl⟩
    have hsN : s ∈ N := by
      rw [hs]; exact N.toStarSubalgebra.smul_mem (add_mem hwN' (star_mem hwN')) _
    have hssa : IsSelfAdjoint s := by
      rw [isSelfAdjoint_iff, hs, star_smul, star_add, star_star, add_comm]
      congr 1
      simp
    obtain ⟨h', hh'N, hh'0, hh'1, e1⟩ := N.exists_re_inner_le_vecSum_mul ξ ζ hpos hsN hssa hε
    have e2 : (vecSum ξ (s * h')).re = RCLike.re ⟪ampApply ξ w, ampApply ξ h'⟫_ℂ := by
      rw [hs, N.vecSum_realPart_mul ξ htr hwN' hh'N (IsSelfAdjoint.of_nonneg hh'0)]
      simp
    have e3 : RCLike.re ⟪δ, ampApply ξ h' - ampApply ξ h⟫_ℂ ≤ 0 :=
      hvar _ ⟨h', by rw [hC']; exact ⟨hh'N, hh'0, hh'1⟩, rfl⟩
    have e4 := norm_sq_le_of_variational hx.le e3
    rw [← hζ'δ, hζ'inner _ (hΛK₀ w hwN')] at e4
    have e5 : (⟪ζ, ampApply ξ s⟫_ℂ).re = (⟪ζ, ampApply ξ w⟫_ℂ).re := by
      rw [hs]; exact N.re_inner_ampApply_realPart ξ ζ (fun a ha h0 => (hpos a ha h0).1) hwN'
    have e6 : RCLike.re ⟪ζ, ampApply ξ w⟫_ℂ = (⟪ζ, ampApply ξ w⟫_ℂ).re := rfl
    have e7 := hbound h' hh'N hh'0 hh'1
    have e8 : η * (‖ampApply ξ h'‖ + ‖ζ'‖) ≤ η * (‖ξ‖ + ‖ζ'‖) :=
      mul_le_mul_of_nonneg_left (by linarith) hη.le
    rw [e6, ← e5] at e4
    linarith
  have hδ0 : δ = 0 := by
    have h1 : ‖δ‖ ^ 2 ≤ 0 := by
      apply le_of_forall_pos_le_add
      intro e he
      have h2 := key (e / (2 * (‖ξ‖ + ‖ζ'‖ + 1))) (by positivity) (e / (2 * (‖ξ‖ ^ 2 + 1)))
        (by positivity)
      have h3 : e / (2 * (‖ξ‖ + ‖ζ'‖ + 1)) * (‖ξ‖ + ‖ζ'‖) ≤ e / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [norm_nonneg ξ, norm_nonneg ζ']
      have h4 : e / (2 * (‖ξ‖ ^ 2 + 1)) * ‖ξ‖ ^ 2 ≤ e / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg ‖ξ‖]
      linarith
    have h2 : ‖δ‖ = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h1 (sq_nonneg _))
    exact norm_eq_zero.mp h2
  refine ⟨h, hhN, hh0, hh1, fun a ha => ?_⟩
  have hsa : star h = h := (IsSelfAdjoint.of_nonneg hh0).star_eq
  calc ⟪ζ, ampApply ξ a⟫_ℂ = ⟪ζ', ampApply ξ a⟫_ℂ := (hζ'inner _ (hΛK₀ a ha)).symm
    _ = ⟪ampApply ξ h, ampApply ξ a⟫_ℂ := by
        rw [hζ'δ, hδ0, add_zero]
    _ = vecSum ξ (h * a) := by rw [inner_ampApply, hsa]

end VonNeumannAlgebra
