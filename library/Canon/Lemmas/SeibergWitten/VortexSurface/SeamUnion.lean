/-
Normal sections can be changed on a compact set to sections that are holomorphic there.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Mode
import Canon.Lemmas.SeibergWitten.VortexSurface.PathCalculus
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDerivs
import Canon.Lemmas.SeibergWitten.VortexSurface.Seam

/-!
# Larger seams

A normal section of a curve can be changed on a compact set `K` if a normal section near `K` is
given that agrees with it up to terms of third order at the curve. So the part of the product where
it is a holomorphic multiple of a given section can be made larger.

## Main result

* `SeibergWitten.VortexSurface.IsSeam.exists_union`
-/

open Asymptotics Complex Filter Manifold SeibergWitten.LargeField SeibergWitten.VortexLine Set
open Topology
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- On a compact set a bound near the zeros gives a bound everywhere. -/
theorem exists_forall_norm_le_mul {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V]
    {K : Set X} (hK : IsCompact K) {F : X → V} {G : X → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ x ∈ K, G x = 0 → F =O[𝓝 x] G) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖F x‖ ≤ C * ‖G x‖ := by
  refine hK.induction_on (p := fun s => ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ s, ‖F x‖ ≤ C * ‖G x‖)
    ⟨0, le_rfl, by simp⟩ (fun s t hst ⟨C, h0, hC⟩ => ⟨C, h0, fun x hx => hC x (hst hx)⟩) ?_
    fun x hx => ?_
  · rintro s t ⟨C, h0, hC⟩ ⟨C', -, hC'⟩
    refine ⟨max C C', h0.trans (le_max_left _ _), fun x hx => ?_⟩
    rcases hx with hx | hx
    · exact (hC x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact (hC' x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · have h1 : F =O[𝓝 x] G := by
      by_cases h0 : G x = 0
      · exact h x hx h0
      · refine (hF.continuousAt.isBigO_one ℝ).trans ((isBigO_const_left_iff_pos_le_norm
          one_ne_zero).2 ⟨‖G x‖ / 2, half_pos (norm_pos_iff.2 h0), ?_⟩)
        exact (hG.norm.continuousAt.eventually_const_lt (half_lt_self (norm_pos_iff.2 h0))).mono
          fun y hy => le_of_lt hy
    obtain ⟨C, h0, hC⟩ := h1.exists_nonneg
    exact ⟨_, mem_nhdsWithin_of_mem_nhds hC.bound, C, h0, fun y hy => hy⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ}

/-- The Dirac operator depends on the fields near the point. -/
theorem pathDirac_congr {P Q φ χ : ℝ → Y → ℍ[ℝ]} {t : ℝ} {y : Y}
    (hP : P t y = Q t y) (h : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), φ p.1 p.2 = χ p.1 p.2) :
    pathDirac he u P φ t y = pathDirac he u Q χ t y := by
  have h1 := pathDeriv_congr (e := e) h
  have h2 (k : Fin 3) : frameDeriv e k (φ t) y = frameDeriv e k (χ t) y := by
    rw [← pathDeriv_unit_succ, ← pathDeriv_unit_succ, h1]
  rw [pathDirac, pathDirac, ← pathDeriv_unit_zero (e := e) φ, ← pathDeriv_unit_zero (e := e) χ, h1,
    funext h2, hP, h.self_of_nhds]

include he in
/-- Bounded derivatives stay bounded if the function is changed on a compact set. -/
theorem exists_norm_pathDerivs_le_of_isCompact [T2Space Y] {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {f g : ℝ → Y → W} (hf : ∀ l, ∃ C, ∀ t y, ‖pathDerivs e f l t y‖ ≤ C)
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => g p.1 p.2)
    {K : Set (ℝ × Y)} (hK : IsCompact K) (h : ∀ p ∉ K, g p.1 p.2 = f p.1 p.2) (l : List (Fin 4)) :
    ∃ C, ∀ t y, ‖pathDerivs e g l t y‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf l
  obtain ⟨C', hC'⟩ := hK.exists_bound_of_continuousOn
    (contMDiff_pathDerivs he hg l).continuous.continuousOn
  have h1 (l : List (Fin 4)) (p : ℝ × Y) (hp : p ∉ K) :
      pathDerivs e g l p.1 p.2 = pathDerivs e f l p.1 p.2 := by
    induction l generalizing p with
    | nil => exact h p hp
    | cons k l ih =>
      refine congrFun (pathDeriv_congr ?_) (unit k)
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hp] with q hq using ih q hq
  refine ⟨max C C', fun t y => ?_⟩
  by_cases hp : (t, y) ∈ K
  · exact (hC' (t, y) hp).trans (le_max_right _ _)
  · rw [h1 l (t, y) hp]
    exact (hC t y).trans (le_max_left _ _)

section Change

variable {χ : ℝ → Y → ℝ} {σ σ' P P' : ℝ → Y → ℍ[ℝ]} {t : ℝ} {y : Y}

/-- The Dirac operator of a combination of two sections. -/
theorem pathDirac_add_smul_sub
    (hχ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => χ p.1 p.2)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hσ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ' p.1 p.2) :
    pathDirac he u (fun s z => P s z + χ s z • (P' s z - P s z))
        (fun s z => σ s z + χ s z • (σ' s z - σ s z)) t y =
      (1 - χ t y) • pathDirac he u P σ t y + χ t y • pathDirac he u P' σ' t y +
        (star (pathGradient e χ t y) * (σ' t y - σ t y) + (χ t y * (1 - χ t y) / 2) •
          (star (P' t y - P t y) * (σ' t y - σ t y) * imQ (direction he u y))) := by
  have h1 {f : ℝ → Y → ℍ[ℝ]}
      (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => f p.1 p.2) :
      MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => f p.1 p.2) (t, y) :=
    (hf (t, y)).mdifferentiableAt (by simp)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ → Y → ℍ[ℝ], δ = fun s z => σ' s z - σ s z := ⟨_, rfl⟩
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => δ p.1 p.2 := by
    rw [hδ]
    exact hσ'.sub hσ
  have h3 := pathDirac_add (he := he) (u := u) (P := P) (h1 hσ) (h1 h2)
  have h4 := pathDirac_smul (he := he) (u := u) (P := P) ((hχ (t, y)).mdifferentiableAt (by simp))
    (h1 h2)
  have h5 := pathDirac_add (he := he) (u := u) (P := P) (χ := fun s z => χ s z • δ s z) (h1 hσ)
    (h1 (f := fun s z => χ s z • δ s z) (hχ.smul h2))
  have h6 : σ' = fun s z => σ s z + δ s z := by simp [hδ]
  have h7 : (fun s z => σ s z + χ s z • (σ' s z - σ s z)) = fun s z => σ s z + χ s z • δ s z := by
    simp [hδ]
  rw [h7, pathDirac_eq_sub P, h5, h4, pathDirac_eq_sub P P', h6, h3]
  simp only [add_sub_cancel_left, Quaternion.star_smul]
  generalize star (P' t y - P t y) = a
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add]
  module

end Change

include he in
/-- The gradients of the squared norms of two sections that are close. -/
theorem isBigO_pathGradient_sub {σ δ : ℝ → Y → ℍ[ℝ]} {g : ℝ × Y → ℝ} {p : ℝ × Y}
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hδ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => δ p.1 p.2)
    (h0 : (fun x : ℝ × Y => δ x.1 x.2) =O[𝓝 p] g)
    (h1 : ∀ k, (fun x : ℝ × Y => pathDeriv e δ x.1 x.2 (unit k)) =O[𝓝 p] g) :
    (fun x : ℝ × Y => pathGradient e (fun s z => ‖σ s z + δ s z‖ ^ 2) x.1 x.2 -
      pathGradient e (fun s z => ‖σ s z‖ ^ 2) x.1 x.2) =O[𝓝 p] g := by
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ → Y → ℍ[ℝ], τ = fun s z => σ s z + (σ s z + δ s z) := ⟨_, rfl⟩
  have hτs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => τ p.1 p.2 := by
    rw [hτ]
    exact hσ.add (hσ.add hδ)
  have h2 : (fun s z => ‖σ s z + δ s z‖ ^ 2) = fun s z => ‖σ s z‖ ^ 2 +
      innerSL ℝ (δ s z) (τ s z) := by
    funext s z
    rw [norm_add_sq_real, hτ, innerSL_apply_apply, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_comm]
    ring
  have hd {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℝ → Y → W}
      (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => f p.1 p.2) (x : ℝ × Y) :
      MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) (fun p : ℝ × Y => f p.1 p.2) (x.1, x.2) :=
    (hf _).mdifferentiableAt (by simp)
  have h3 (x : ℝ × Y) : pathGradient e (fun s z => ‖σ s z + δ s z‖ ^ 2) x.1 x.2 -
      pathGradient e (fun s z => ‖σ s z‖ ^ 2) x.1 x.2 =
      ∑ k, (⟪pathDeriv e δ x.1 x.2 (unit k), τ x.1 x.2⟫ +
        ⟪δ x.1 x.2, pathDeriv e τ x.1 x.2 (unit k)⟫) • unit k := by
    rw [h2, pathGradient_add (hd ((contDiff_norm_sq ℝ).contMDiff.comp hσ) x)
      (hd (f := fun s z => innerSL ℝ (δ s z) (τ s z))
        (((innerSL ℝ).contMDiff.comp hδ).clm_apply hτs) x), add_sub_cancel_left, pathGradient]
    exact Finset.sum_congr rfl fun k _ => congrArg (· • unit k)
      (pathDeriv_bilin (e := e) (innerSL ℝ) (hd hδ x) (hd hτs x) (unit k))
  simp only [h3]
  have h4 {f h : ℝ × Y → ℍ[ℝ]} (hf : f =O[𝓝 p] g) (hh : Continuous h) :
      (fun x => ⟪f x, h x⟫) =O[𝓝 p] g := by
    have h5 := hf.norm_left.mul (hh.continuousAt.norm.isBigO_one ℝ)
    simp only [mul_one] at h5
    exact (IsBigO.of_norm_le fun y => norm_inner_le_norm (f y) (h y)).trans h5
  refine IsBigO.fun_sum fun k _ => ?_
  have h5 := (h4 (h1 k) hτs.continuous).add
    ((h4 h0 (contMDiff_pathDeriv he hτs (unit k)).continuous))
  exact ((ContinuousLinearMap.toSpanSingleton ℝ (unit k)).isBigO_comp _ _).trans h5

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The size of normal vectors. -/
theorem norm_normalVector_le {σ : ℝ → Y → ℍ[ℝ]} {t : ℝ} {y : Y} {C : ℝ}
    (h : ∀ k, ‖pathDeriv e σ t y (unit k)‖ ≤ C) (w : ℍ[ℝ]) :
    ‖normalVector e σ t y w‖ ≤ 4 * C * ‖w‖ := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans_eq
    (b := ∑ _ : Fin 4, C * ‖w‖) ?_)
  · have h1 : ‖unit k‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← Quaternion.normSq_eq_norm_mul_self,
        Quaternion.normSq_def']
      fin_cases k <;> simp [unit]
    rw [norm_smul, h1, mul_one]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h k) (norm_nonneg _))
  · simp
    ring

/-- A section and its positive multiples up to terms of second order have the same size. -/
theorem _root_.SeibergWitten.VortexSurface.IsPositiveMultiple.exists_norm_le {Y : Type*}
    {Ω : Set (ℝ × Y)} {c : ℝ} {σ σ' : ℝ → Y → ℍ[ℝ]} (h : IsPositiveMultiple Ω c σ σ') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Ω, ‖σ p.1 p.2‖ ≤ C * ‖σ' p.1 p.2‖ ∧
      ‖σ' p.1 p.2‖ ≤ C * ‖σ p.1 p.2‖ := by
  obtain ⟨C, d, hd, h⟩ := h
  refine ⟨max (2 / d) (2 * C), (by positivity : (0 : ℝ) ≤ 2 / d).trans (le_max_left _ _),
    fun p hp => ?_⟩
  obtain ⟨f, h1, h2, h3, -⟩ := h p hp
  have h4 : ‖f • σ p.1 p.2‖ = f * ‖σ p.1 p.2‖ := by
    rw [norm_smul, Real.norm_of_nonneg (hd.le.trans h1)]
  have h5 := norm_sub_norm_le (f • σ p.1 p.2) (σ' p.1 p.2)
  have h6 := norm_sub_norm_le (σ' p.1 p.2) (f • σ p.1 p.2)
  rw [norm_sub_rev, h4] at h5
  rw [h4] at h6
  have h7 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (σ p.1 p.2))
  have h8 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (σ p.1 p.2))
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    linarith
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    have := norm_nonneg (σ p.1 p.2)
    nlinarith

/-- Combinations of positive multiples are positive multiples. -/
theorem _root_.SeibergWitten.VortexSurface.IsPositiveMultiple.add_smul_sub {Y : Type*}
    {Ω K : Set (ℝ × Y)} {c : ℝ} {σ σ' σ₁ : ℝ → Y → ℍ[ℝ]} {χ : ℝ → Y → ℝ}
    (h : IsPositiveMultiple Ω c σ σ') (h' : IsPositiveMultiple K c σ σ₁)
    (hχ : ∀ p : ℝ × Y, χ p.1 p.2 ∈ Icc 0 1) (h0 : ∀ p ∉ K, χ p.1 p.2 = 0) :
    IsPositiveMultiple Ω c σ fun s y => σ' s y + χ s y • (σ₁ s y - σ' s y) := by
  obtain ⟨C, d, hd, h⟩ := h
  obtain ⟨C', d', hd', h'⟩ := h'
  refine ⟨max C C', min d d', lt_min hd hd', fun p hp => ?_⟩
  obtain ⟨f, h1, h2, h3, h4, h5⟩ := h p hp
  by_cases hpK : p ∈ K
  · obtain ⟨f', h1', h2', h3', h4', h5'⟩ := h' p hpK
    obtain ⟨hχ0, hχ1⟩ := hχ p
    have h6 : σ' p.1 p.2 + χ p.1 p.2 • (σ₁ p.1 p.2 - σ' p.1 p.2) -
        ((1 - χ p.1 p.2) * f + χ p.1 p.2 * f') • σ p.1 p.2 =
        (1 - χ p.1 p.2) • (σ' p.1 p.2 - f • σ p.1 p.2) +
          χ p.1 p.2 • (σ₁ p.1 p.2 - f' • σ p.1 p.2) := by
      module
    have h7 : ‖σ' p.1 p.2 + χ p.1 p.2 • (σ₁ p.1 p.2 - σ' p.1 p.2) -
        ((1 - χ p.1 p.2) * f + χ p.1 p.2 * f') • σ p.1 p.2‖ ≤
        (1 - χ p.1 p.2) * ‖σ' p.1 p.2 - f • σ p.1 p.2‖ +
          χ p.1 p.2 * ‖σ₁ p.1 p.2 - f' • σ p.1 p.2‖ := by
      rw [h6]
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hχ0, Real.norm_of_nonneg (sub_nonneg.2 hχ1)]
    have h8 := sub_nonneg.2 hχ1
    have h9 := sq_nonneg ‖σ p.1 p.2‖
    refine ⟨(1 - χ p.1 p.2) * f + χ p.1 p.2 * f', ?_, ?_, h7.trans ?_, h7.trans ?_, fun hc => ?_⟩
    · nlinarith [min_le_left d d', min_le_right d d']
    · nlinarith [le_max_left C C', le_max_right C C']
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_right (le_max_left C C') h9,
        mul_le_mul_of_nonneg_right (le_max_right C C') h9]
    · rw [← sub_eq_zero, h6, h5 hc, h5' hc]
      simp
  · simp only [h0 p hpK, zero_smul, add_zero]
    exact ⟨f, (min_le_left _ _).trans h1, h2.trans (le_max_left _ _), h3, h4.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)), h5⟩

/-- On compact sets, multiples by smooth functions that are real at the zeros are positive
multiples. -/
theorem isPositiveMultiple_of_isCompact (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    {K : Set (ℝ × Y)} (hK : IsCompact K) {c : ℝ} {σ σ₁ : ℝ → Y → ℍ[ℝ]} {q : ℝ → Y → ℂ}
    (hσ₁ : Continuous fun p : ℝ × Y => σ₁ p.1 p.2) (hq : Continuous fun p : ℝ × Y => q p.1 p.2)
    (h1 : ∀ p ∈ K, σ₁ p.1 p.2 = spinorSMul (direction he u p.2) (q p.1 p.2) (σ p.1 p.2))
    (h2 : ∀ p ∈ K, 0 < (q p.1 p.2).re ∧ |(q p.1 p.2).im| ≤ (q p.1 p.2).re / 2 ∧
      (c ≤ ‖σ p.1 p.2‖ → (q p.1 p.2).im = 0))
    (h3 : ∀ p ∈ K, σ₁ p.1 p.2 = 0 →
      (fun x : ℝ × Y => (q x.1 x.2).im) =O[𝓝 p] fun x => ‖σ₁ x.1 x.2‖) :
    IsPositiveMultiple K c σ σ₁ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hq.continuousOn
  obtain ⟨d, hd, hd'⟩ := hK.exists_forall_le' (continuous_re.comp hq).continuousOn
    fun p hp => (h2 p hp).1
  obtain ⟨C', hC0, hC'⟩ := exists_forall_norm_le_mul hK (continuous_im.comp hq) hσ₁.norm
    fun p hp h => h3 p hp (norm_eq_zero.1 h)
  refine ⟨max C (C' * (2 * C)), d, hd, fun p hp => ⟨(q p.1 p.2).re, hd' p hp,
    ((le_abs_self _).trans (abs_re_le_norm _)).trans ((hC p hp).trans (le_max_left _ _)), ?_⟩⟩
  have h4 : ‖σ₁ p.1 p.2 - (q p.1 p.2).re • σ p.1 p.2‖ = |(q p.1 p.2).im| * ‖σ p.1 p.2‖ := by
    rw [h1 p hp, spinorSMul, mul_sub, Quaternion.mul_coe_eq_smul, sub_sub_cancel_left, norm_neg,
      mul_smul_comm, norm_smul, norm_mul, norm_imQ (hn1 _), mul_one, Real.norm_eq_abs]
  obtain ⟨h0, h6, h7⟩ := h2 p hp
  have h5 : ‖σ₁ p.1 p.2‖ ≤ 2 * C * ‖σ p.1 p.2‖ := by
    have h8 := norm_sub_norm_le (σ₁ p.1 p.2) ((q p.1 p.2).re • σ p.1 p.2)
    rw [h4, norm_smul, Real.norm_of_nonneg h0.le] at h8
    have h9 := (le_abs_self _).trans ((abs_re_le_norm _).trans (hC p hp))
    have := norm_nonneg (σ p.1 p.2)
    nlinarith
  refine ⟨h4.trans_le (mul_le_mul_of_nonneg_right h6 (norm_nonneg _)), h4.trans_le ?_, fun hc => ?_⟩
  · have h8 := hC' p hp
    rw [norm_norm] at h8
    calc |(q p.1 p.2).im| * ‖σ p.1 p.2‖ ≤ C' * (2 * C * ‖σ p.1 p.2‖) * ‖σ p.1 p.2‖ :=
          mul_le_mul_of_nonneg_right (h8.trans (mul_le_mul_of_nonneg_left h5 hC0)) (norm_nonneg _)
      _ = C' * (2 * C) * ‖σ p.1 p.2‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  · rw [← sub_eq_zero, ← norm_eq_zero, h4, h7 hc]
    simp

variable [T2Space Y] [CompactSpace Y] {Ω L U K : Set (ℝ × Y)} {c : ℝ}
  {σ σ' P B σ₁ P₁ : ℝ → Y → ℍ[ℝ]} {q q₁ : ℝ → Y → ℂ}

/-- **Larger seams.** A normal section can be changed on a compact set `K` to another one that is a
holomorphic multiple of the given section there. -/
theorem IsSeam.exists_union (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hσ' : IsNormalSection he u v Ω σ' P B) (hp : IsPositiveMultiple Ω c σ σ')
    (hq : IsSeam he u Ω L c σ σ' P B q) (hU : IsOpen U) (hUΩ : U ⊆ Ω \ L) (hK : IsCompact K)
    (hKU : K ⊆ U)
    (hσ₁ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ₁ p.1 p.2)
    (hP₁ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => P₁ p.1 p.2)
    (hq₁ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Y => q₁ p.1 p.2)
    (h1 : ∀ p ∈ U, σ₁ p.1 p.2 = spinorSMul (direction he u p.2) (q₁ p.1 p.2) (σ p.1 p.2) ∧
      imQ (v p.1 p.2) * σ₁ p.1 p.2 = σ₁ p.1 p.2 * imQ (direction he u p.2) ∧
        pathDirac he u P₁ σ₁ p.1 p.2 = 0)
    (h2 : ∀ p ∈ U, 0 < (q₁ p.1 p.2).re ∧ |(q₁ p.1 p.2).im| ≤ (q₁ p.1 p.2).re / 2 ∧
      (c ≤ ‖σ p.1 p.2‖ → (q₁ p.1 p.2).im = 0))
    (h3 : ∀ p ∈ U, σ₁ p.1 p.2 = 0 →
      (fun x : ℝ × Y => (q₁ x.1 x.2).im) =O[𝓝 p] (fun x => ‖σ₁ x.1 x.2‖) ∧
      (fun x : ℝ × Y => σ₁ x.1 x.2 - σ' x.1 x.2) =O[𝓝 p] (fun x => ‖σ₁ x.1 x.2‖ ^ 2) ∧
      ∀ k, (fun x : ℝ × Y => pathDeriv e (fun s z => σ₁ s z - σ' s z) x.1 x.2 (unit k)) =O[𝓝 p]
        fun x => ‖σ₁ x.1 x.2‖ ^ 2) :
    ∃ (σ'' P' B' : ℝ → Y → ℍ[ℝ]) (q' : ℝ → Y → ℂ),
      IsNormalSection he u v Ω σ'' P' B' ∧ IsPositiveMultiple Ω c σ σ'' ∧
      (∀ s y, (s, y) ∉ U → σ'' s y = σ' s y ∧ P' s y = P s y ∧ B' s y = B s y ∧ q' s y = q s y) ∧
      IsSeam he u Ω (L ∪ K) c σ σ'' P' B' q' := by
  obtain ⟨K', hK', hKK', hK'U⟩ := exists_compact_between hK hU hKU
  obtain ⟨χ', hχ1, hχ0, hχ01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓘(ℝ, ℝ).prod (𝓡 3)) (n := (⊤ : ℕ∞)) hK.isClosed hKK'
  obtain ⟨χ, hχ⟩ : ∃ χ : ℝ → Y → ℝ, ∀ p : ℝ × Y, χ p.1 p.2 = χ' p :=
    ⟨fun s y => χ' (s, y), fun _ => rfl⟩
  have hχs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => χ p.1 p.2 := by
    simp only [hχ]
    exact χ'.contMDiff
  simp only [← hχ] at hχ1 hχ0 hχ01
  clear hχ
  have hm (p : ℝ × Y) (hp : p ∈ K') : p ∈ Ω ∧ p ∉ L := hUΩ (hK'U hp)
  have hpm₁ : IsPositiveMultiple K' c σ σ₁ :=
    isPositiveMultiple_of_isCompact hn1 hK' hσ₁.continuous hq₁.continuous
      (fun p hp => (h1 p (hK'U hp)).1) (fun p hp => h2 p (hK'U hp))
      fun p hp h => (h3 p (hK'U hp) h).1
  have hpm := hp.add_smul_sub hpm₁ hχ01 hχ0
  obtain ⟨σ'', hσ''⟩ : ∃ σ'' : ℝ → Y → ℍ[ℝ],
    σ'' = fun s y => σ' s y + χ s y • (σ₁ s y - σ' s y) := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P' : ℝ → Y → ℍ[ℝ],
    P' = fun s y => P s y + χ s y • (P₁ s y - P s y) := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B' : ℝ → Y → ℍ[ℝ], B' = fun s y => (1 - χ s y) • B s y := ⟨_, rfl⟩
  obtain ⟨q', hq'⟩ : ∃ q' : ℝ → Y → ℂ, q' = fun s y => q s y + χ s y • (q₁ s y - q s y) :=
    ⟨_, rfl⟩
  have hσs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ'' p.1 p.2 := by
    rw [hσ'']
    exact hσ'.contMDiff.add (hχs.smul (hσ₁.sub hσ'.contMDiff))
  have hPs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => P' p.1 p.2 := by
    rw [hP']
    exact hσ'.contMDiff_form.add (hχs.smul (hP₁.sub hσ'.contMDiff_form))
  have hBs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => B' p.1 p.2 := by
    rw [hB']
    exact (contMDiff_const.sub hχs).smul hσ'.contMDiff_spinor
  have hqs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Y => q' p.1 p.2 := by
    rw [hq']
    exact hq.contMDiff.add (hχs.smul (hq₁.sub hq.contMDiff))
  have h0 (p : ℝ × Y) (hp : p ∉ K') : σ'' p.1 p.2 = σ' p.1 p.2 ∧ P' p.1 p.2 = P p.1 p.2 ∧
      B' p.1 p.2 = B p.1 p.2 ∧ q' p.1 p.2 = q p.1 p.2 := by
    simp [hσ'', hP', hB', hq', hχ0 p hp]
  have hb (l : List (Fin 4)) : ∃ C, ∀ t y, ‖pathDerivs e σ'' l t y‖ ≤ C ∧
      ‖pathDerivs e P' l t y‖ ≤ C ∧ ‖pathDerivs e B' l t y‖ ≤ C := by
    obtain ⟨C₁, hC₁⟩ := exists_norm_pathDerivs_le_of_isCompact (he := he)
      (fun l => (hσ'.exists_norm_le l).imp fun C hC t y => (hC t y).1) hσs hK'
      (fun p hp => (h0 p hp).1) l
    obtain ⟨C₂, hC₂⟩ := exists_norm_pathDerivs_le_of_isCompact (he := he)
      (fun l => (hσ'.exists_norm_le l).imp fun C hC t y => (hC t y).2.1) hPs hK'
      (fun p hp => (h0 p hp).2.1) l
    obtain ⟨C₃, hC₃⟩ := exists_norm_pathDerivs_le_of_isCompact (he := he)
      (fun l => (hσ'.exists_norm_le l).imp fun C hC t y => (hC t y).2.2) hBs hK'
      (fun p hp => (h0 p hp).2.2.1) l
    exact ⟨max C₁ (max C₂ C₃), fun t y => ⟨(hC₁ t y).trans (le_max_left _ _),
      (hC₂ t y).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hC₃ t y).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  obtain ⟨C₀, hC₀, hC₀'⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Ω, ‖σ' p.1 p.2‖ ≤ C * ‖σ'' p.1 p.2‖ ∧
      (p ∈ K' → ‖σ₁ p.1 p.2‖ ≤ C * ‖σ'' p.1 p.2‖) := by
    obtain ⟨C₁, h4, hC₁⟩ := hp.exists_norm_le
    obtain ⟨C₂, h5, hC₂⟩ := hpm₁.exists_norm_le
    obtain ⟨C₃, h6, hC₃⟩ := hpm.exists_norm_le
    refine ⟨max C₁ C₂ * C₃, by positivity, fun p hp => ⟨?_, fun hp' => ?_⟩⟩
    · rw [hσ'', mul_assoc]
      exact (hC₁ p hp).2.trans (mul_le_mul (le_max_left _ _) (hC₃ p hp).1 (norm_nonneg _)
        (by positivity))
    · rw [hσ'', mul_assoc]
      exact (hC₂ p hp').2.trans (mul_le_mul (le_max_right _ _) (hC₃ p hp).1 (norm_nonneg _)
        (by positivity))
  have key {V : Type} [NormedAddCommGroup V] {F : ℝ × Y → V} (hF : Continuous F)
      (hF0 : ∀ p ∉ K', F p = 0)
      (hF1 : ∀ p ∈ K', σ₁ p.1 p.2 = 0 → F =O[𝓝 p] fun x : ℝ × Y => ‖σ₁ x.1 x.2‖ ^ 2) :
      ∃ C, 0 ≤ C ∧ ∀ p ∈ Ω, ‖F p‖ ≤ C * ‖σ'' p.1 p.2‖ ^ 2 := by
    obtain ⟨C, hC, hC'⟩ := exists_forall_norm_le_mul hK' hF (hσ₁.continuous.norm.pow 2)
      fun p hp h => hF1 p hp (by simpa using h)
    refine ⟨C * C₀ ^ 2, by positivity, fun p hp => ?_⟩
    by_cases hpK : p ∈ K'
    · refine (hC' p hpK).trans ?_
      rw [Pi.pow_apply, norm_pow, norm_norm, mul_assoc, ← mul_pow]
      gcongr
      exact (hC₀' p hp).2 hpK
    · rw [hF0 p hpK, norm_zero]
      positivity
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ → Y → ℍ[ℝ], δ = fun s y => χ s y • (σ₁ s y - σ' s y) := ⟨_, rfl⟩
  have hδs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => δ p.1 p.2 := by
    rw [hδ]
    exact hχs.smul (hσ₁.sub hσ'.contMDiff)
  have hD (p : ℝ × Y) (hp : p ∈ K') (h : σ₁ p.1 p.2 = 0) :
      (fun x : ℝ × Y => δ x.1 x.2) =O[𝓝 p] (fun x : ℝ × Y => ‖σ₁ x.1 x.2‖ ^ 2) ∧
      ∀ k, (fun x : ℝ × Y => pathDeriv e δ x.1 x.2 (unit k)) =O[𝓝 p]
        fun x : ℝ × Y => ‖σ₁ x.1 x.2‖ ^ 2 := by
    obtain ⟨-, h4, h5⟩ := h3 p (hK'U hp) h
    have h6 {f : ℝ × Y → ℝ} {F : ℝ × Y → ℍ[ℝ]} (hf : Continuous f)
        (hF : F =O[𝓝 p] fun x : ℝ × Y => ‖σ₁ x.1 x.2‖ ^ 2) :
        (fun x => f x • F x) =O[𝓝 p] fun x : ℝ × Y => ‖σ₁ x.1 x.2‖ ^ 2 := by
      simpa using (hf.continuousAt.isBigO_one ℝ).smul hF
    refine ⟨hδ ▸ h6 hχs.continuous h4, fun k => ?_⟩
    have h7 (x : ℝ × Y) : pathDeriv e δ x.1 x.2 (unit k) =
        pathDeriv e χ x.1 x.2 (unit k) • (σ₁ x.1 x.2 - σ' x.1 x.2) +
          χ x.1 x.2 • pathDeriv e (fun s z => σ₁ s z - σ' s z) x.1 x.2 (unit k) := by
      rw [hδ]
      exact pathDeriv_bilin (e := e) (.lsmul ℝ ℝ) ((hχs _).mdifferentiableAt (by simp))
        (((hσ₁.sub hσ'.contMDiff) _).mdifferentiableAt (by simp)) _
    simp only [h7]
    exact (h6 (contMDiff_pathDeriv he hχs (unit k)).continuous h4).add (h6 hχs.continuous (h5 k))
  have hχK (p : ℝ × Y) (hp : p ∈ K) : ∀ᶠ x in 𝓝 p, χ x.1 x.2 = 1 := nhds_le_nhdsSet hp hχ1
  refine ⟨σ'', P', B', q', ⟨hσs, hPs, hBs, hb, fun t y => ?_, fun t y => ?_, ?_, ?_⟩, hσ'' ▸ hpm,
    fun s y h => h0 (s, y) fun h' => h (hK'U h'), hqs, exists_norm_pathDerivs_le_of_isCompact
      (he := he) hq.exists_norm_le hqs hK' fun p hp => (h0 p hp).2.2.2, ?_, fun t y hy h => ?_,
    fun t y hy h => ?_, fun t y hy h => ?_, fun t y hy h => ?_⟩
  · by_cases hp : (t, y) ∈ K'
    · simp only [hσ'', mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
        (h1 _ (hK'U hp)).2.1, hσ'.imQ_mul t y]
    · rw [(h0 _ hp).1, hσ'.imQ_mul t y]
  · rw [hB', mul_smul_comm, hσ'.imQ_mul_spinor t y, smul_neg, smul_mul_assoc]
  · obtain ⟨C₁, hC₁⟩ := hσ'.exists_pathDirac_le
    obtain ⟨E, hE⟩ : ∃ E : (ℝ → Y → ℍ[ℝ]) → (ℝ → Y → ℍ[ℝ]) → (ℝ → Y → ℍ[ℝ]) → ℝ × Y → ℍ[ℝ],
      E = fun P σ B x => pathDirac he u P σ x.1 x.2 - (1 / 2 : ℝ) •
        (star (pathGradient e (fun s z => ‖σ s z‖ ^ 2) x.1 x.2) * B x.1 x.2) := ⟨_, rfl⟩
    have hEc {P σ B : ℝ → Y → ℍ[ℝ]}
        (hP : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => P p.1 p.2)
        (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
        (hB : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => B p.1 p.2) :
        Continuous (E P σ B) := by
      have h4 := (contMDiff_pathGradient he (c := fun s z => ‖σ s z‖ ^ 2)
        ((contDiff_norm_sq ℝ).contMDiff.comp hσ)).continuous
      rw [hE]
      exact (contMDiff_pathDirac hn hP hσ).continuous.sub
        ((h4.star.mul hB.continuous).const_smul (1 / 2 : ℝ) :)
    have h4 (p : ℝ × Y) (hp : p ∉ K') : E P' σ'' B' p - (1 - χ p.1 p.2) • E P σ' B p = 0 := by
      have h5 : ∀ᶠ x in 𝓝 (p.1, p.2), σ'' x.1 x.2 = σ' x.1 x.2 := by
        filter_upwards [hK'.isClosed.isOpen_compl.mem_nhds hp] with x hx using (h0 x hx).1
      have h6 : pathGradient e (fun s z => ‖σ'' s z‖ ^ 2) p.1 p.2 =
          pathGradient e (fun s z => ‖σ' s z‖ ^ 2) p.1 p.2 := by
        simp only [pathGradient]
        rw [pathDeriv_congr (f := fun s z => ‖σ'' s z‖ ^ 2) (g := fun s z => ‖σ' s z‖ ^ 2)
          (h5.mono fun x hx => congrArg (‖·‖ ^ 2) hx)]
      simp only [hE]
      rw [pathDirac_congr (h0 p hp).2.1 h5, h6, (h0 p hp).2.2.1, hχ0 p hp]
      simp
    have h5 (p : ℝ × Y) (hp : p ∈ K') (h : σ₁ p.1 p.2 = 0) :
        (fun x => E P' σ'' B' x - (1 - χ x.1 x.2) • E P σ' B x) =O[𝓝 p]
          fun x : ℝ × Y => ‖σ₁ x.1 x.2‖ ^ 2 := by
      have hmul {a f : ℝ × Y → ℍ[ℝ]} (ha : Continuous a)
          (hf : f =O[𝓝 p] fun x : ℝ × Y => ‖σ₁ x.1 x.2‖ ^ 2) :
          (fun x => a x * f x) =O[𝓝 p] (fun x : ℝ × Y => ‖σ₁ x.1 x.2‖ ^ 2) ∧
            (fun x => f x * a x) =O[𝓝 p] fun x : ℝ × Y => ‖σ₁ x.1 x.2‖ ^ 2 :=
        ⟨by simpa using (ha.continuousAt.isBigO_one ℝ).mul hf,
          by simpa using hf.mul (ha.continuousAt.isBigO_one ℝ)⟩
      have h6 := (h3 p (hK'U hp) h).2.1
      have h7 := isBigO_pathGradient_sub (he := he) hσ'.contMDiff hδs (hD p hp h).1 (hD p hp h).2
      replace h7 := isBigO_norm_left.1
        ((isBigO_norm_left.2 h7).congr_left fun x => (norm_star _).symm)
      have h8 : Continuous fun x : ℝ × Y => (χ x.1 x.2 * (1 - χ x.1 x.2) / 2) •
          star (P₁ x.1 x.2 - P x.1 x.2) :=
        ((hχs.continuous.mul (continuous_const.sub hχs.continuous)).div_const 2).smul
          (hP₁.continuous.sub hσ'.contMDiff_form.continuous).star
      have h9 : Continuous fun x : ℝ × Y => ((1 - χ x.1 x.2) / 2) • B x.1 x.2 :=
        ((continuous_const.sub hχs.continuous).div_const 2).smul hσ'.contMDiff_spinor.continuous
      refine (((hmul (contMDiff_pathGradient he hχs).continuous.star h6).1.add
        (hmul (imQCLM.continuous.comp (hn.continuous.comp continuous_snd))
          (hmul h8 h6).1).2).sub (hmul h9 h7).2).congr' ?_ .rfl
      filter_upwards [hU.mem_nhds (hK'U hp)] with x hx
      simp only [hE]
      rw [hσ'', hP', hB', hδ, pathDirac_add_smul_sub hχs hσ'.contMDiff hσ₁, (h1 x hx).2.2,
        smul_zero, add_zero]
      simp only [Function.comp_apply, star_sub, smul_mul_assoc, mul_smul_comm, imQCLM_apply,
        sub_mul _ _ (B x.1 x.2)]
      module
    obtain ⟨C₂, hC₂, h6⟩ := key (F := fun x => E P' σ'' B' x - (1 - χ x.1 x.2) • E P σ' B x)
      ((hEc hPs hσs hBs).sub ((continuous_const.sub hχs.continuous).smul
      (hEc hσ'.contMDiff_form hσ'.contMDiff hσ'.contMDiff_spinor))) h4 h5
    refine ⟨C₂ + |C₁| * C₀ ^ 2, fun t y hy => ?_⟩
    have h7 := h6 _ hy
    have h8 : ‖E P σ' B (t, y)‖ ≤ |C₁| * C₀ ^ 2 * ‖σ'' t y‖ ^ 2 := by
      rw [mul_assoc, ← mul_pow]
      refine (show ‖E P σ' B (t, y)‖ ≤ _ by simpa only [hE] using hC₁ t y hy).trans ?_
      gcongr
      · exact le_abs_self _
      · exact (hC₀' _ hy).1
    have h9 := norm_add_le (E P' σ'' B' (t, y) - (1 - χ t y) • E P σ' B (t, y))
      ((1 - χ t y) • E P σ' B (t, y))
    obtain ⟨h10, h11⟩ := hχ01 (t, y)
    rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 h11)] at h9
    have h12 : ‖E P' σ'' B' (t, y)‖ ≤ (C₂ + |C₁| * C₀ ^ 2) * ‖σ'' t y‖ ^ 2 := by
      have := norm_nonneg (E P σ' B (t, y))
      simp only at h7 h10 h11
      nlinarith
    simpa only [hE] using h12
  · obtain ⟨C₁, hC₁⟩ := hσ'.exists_normalVector_le
    have h4 (p : ℝ × Y) (hp : p ∉ K') : (fun k => pathDeriv e δ p.1 p.2 (unit k)) = 0 := by
      have h5 : ∀ᶠ x in 𝓝 (p.1, p.2), δ x.1 x.2 = (0 : ℝ → Y → ℍ[ℝ]) x.1 x.2 := by
        filter_upwards [hK'.isClosed.isOpen_compl.mem_nhds hp] with x hx
        simp [hδ, hχ0 x hx]
      funext k
      rw [pathDeriv_congr h5]
      simp [pathDeriv, Pi.zero_def, frameDeriv_fun_const]
    obtain ⟨C₂, hC₂, h5⟩ := key (continuous_pi fun k => (contMDiff_pathDeriv he hδs
      (unit k)).continuous) h4 fun p hp h => isBigO_pi.2 (hD p hp h).2
    choose C₃ hC₃ using fun k => hσ'.exists_norm_le [k]
    choose C₄ hC₄ using fun k => hb [k]
    refine ⟨|C₁| * C₀ ^ 2 + 4 * C₂ * (4 * ∑ k, |C₃ k| + 4 * ∑ k, |C₄ k|), fun t y hy w hw => ?_⟩
    have h6 : normalVector e σ'' t y w = normalVector e σ' t y w + normalVector e δ t y w := by
      have h7 (k : Fin 4) : pathDeriv e σ'' t y (unit k) =
          pathDeriv e σ' t y (unit k) + pathDeriv e δ t y (unit k) := by
        rw [hσ'', ← pathDeriv_add ((hσ'.contMDiff _).mdifferentiableAt (by simp))
          ((hδs _).mdifferentiableAt (by simp)), hδ]
      simp only [normalVector, h7, inner_add_left, add_smul, Finset.sum_add_distrib]
    have h7 : ‖normalVector e δ t y w‖ ≤ 4 * (C₂ * ‖σ'' t y‖ ^ 2) * ‖w‖ :=
      norm_normalVector_le (fun k => (norm_le_pi_norm _ k).trans (h5 _ hy)) w
    have h8 : ‖normalVector e σ' t y w‖ ≤ 4 * (∑ k, |C₃ k|) * ‖w‖ :=
      norm_normalVector_le (fun k => (hC₃ k t y).1.trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun k => |C₃ k|) (fun k _ => abs_nonneg _)
          (Finset.mem_univ k)))) w
    have h9 : ‖normalVector e σ'' t y w‖ ≤ 4 * (∑ k, |C₄ k|) * ‖w‖ :=
      norm_normalVector_le (fun k => (hC₄ k t y).1.trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun k => |C₄ k|) (fun k _ => abs_nonneg _)
          (Finset.mem_univ k)))) w
    have h10 : |‖normalVector e σ'' t y w‖ - ‖normalVector e σ' t y w‖| ≤
        ‖normalVector e δ t y w‖ := by
      rw [h6]
      simpa using abs_norm_sub_norm_le (normalVector e σ' t y w + normalVector e δ t y w)
        (normalVector e σ' t y w)
    have h11 : |‖normalVector e σ' t y w‖ ^ 2 - ‖w‖ ^ 2| ≤
        |C₁| * C₀ ^ 2 * ‖σ'' t y‖ ^ 2 * ‖w‖ ^ 2 := by
      refine (hC₁ t y hy w hw).trans ?_
      rw [mul_assoc |C₁|, ← mul_pow]
      gcongr
      · exact le_abs_self _
      · exact (hC₀' _ hy).1
    calc |‖normalVector e σ'' t y w‖ ^ 2 - ‖w‖ ^ 2| =
        |(‖normalVector e σ' t y w‖ ^ 2 - ‖w‖ ^ 2) + (‖normalVector e σ'' t y w‖ -
          ‖normalVector e σ' t y w‖) * (‖normalVector e σ'' t y w‖ +
            ‖normalVector e σ' t y w‖)| := by ring_nf
      _ ≤ |C₁| * C₀ ^ 2 * ‖σ'' t y‖ ^ 2 * ‖w‖ ^ 2 + 4 * (C₂ * ‖σ'' t y‖ ^ 2) * ‖w‖ *
          (4 * (∑ k, |C₄ k|) * ‖w‖ + 4 * (∑ k, |C₃ k|) * ‖w‖) := by
        refine (abs_add_le _ _).trans (add_le_add h11 ?_)
        rw [abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact mul_le_mul (h10.trans h7) (add_le_add h9 h8) (by positivity) (by positivity)
      _ = _ := by ring
  · obtain ⟨d, hd, hd'⟩ := hq.exists_le_re
    obtain ⟨d₁, hd₁, hd₁'⟩ := hK'.exists_forall_le' (continuous_re.comp hq₁.continuous).continuousOn
      fun p hp => (h2 p (hK'U hp)).1
    refine ⟨min d d₁, lt_min hd hd₁, fun t y => ?_⟩
    by_cases hp : (t, y) ∈ K'
    · have h4 := hd' t y
      have h5 := hd₁' (t, y) hp
      obtain ⟨h6, h7⟩ := hχ01 (t, y)
      simp only [hq', add_re, smul_re, sub_re, smul_eq_mul, Function.comp_apply] at *
      nlinarith [min_le_left d d₁, min_le_right d d₁]
    · rw [(h0 _ hp).2.2.2]
      exact (min_le_left _ _).trans (hd' t y)
  · by_cases hp : (t, y) ∈ K'
    · by_cases hpK : (t, y) ∈ K
      · have h4 := (hχK _ hpK).self_of_nhds
        simp only at h4
        simpa [hσ'', hq', h4] using (h1 _ (hK'U hp)).1
      · have h4 := hq.eq_smul t y hy (.inr ((h.resolve_left (by simp [hpK, (hm _ hp).2]))))
        have h5 := (h1 _ (hK'U hp)).1
        simp only [spinorSMul, mul_sub, Quaternion.mul_coe_eq_smul, mul_smul_comm] at h4 h5 ⊢
        rw [hσ'', hq']
        simp only [h4, h5, add_re, smul_re, sub_re, add_im, smul_im, sub_im, smul_eq_mul]
        module
    · rw [(h0 _ hp).1, (h0 _ hp).2.2.2]
      exact hq.eq_smul t y hy (h.imp_left fun h => h.resolve_right fun h => hp (interior_subset
        (hKK' h)))
  · by_cases hp : (t, y) ∈ K'
    · simp [hq', hq.im_eq_zero t y hy h, (h2 _ (hK'U hp)).2.2 h]
    · rw [(h0 _ hp).2.2.2, hq.im_eq_zero t y hy h]
  · rcases h with h | h
    · have hp : (t, y) ∉ K' := fun hp => (hm _ hp).2 h
      rw [← hq.pathDirac_eq_zero t y hy h]
      refine pathDirac_congr (h0 _ hp).2.1 ?_
      filter_upwards [hK'.isClosed.isOpen_compl.mem_nhds hp] with x hx using (h0 x hx).1
    · have h4 := (hχK _ h).self_of_nhds
      simp only at h4
      rw [← (h1 _ (hKU h)).2.2]
      refine pathDirac_congr (by simp [hP', h4]) ?_
      filter_upwards [hχK _ h] with x hx
      simp [hσ'', hx]
  · rcases h with h | h
    · rw [(h0 _ fun hp => (hm _ hp).2 h).2.2.1, hq.eq_zero t y hy h]
    · have h4 := (hχK _ h).self_of_nhds
      simp only at h4
      simp [hB', h4]

end SeibergWitten.VortexSurface
