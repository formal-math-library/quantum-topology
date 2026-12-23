/-
Composition of gapped paths of interactions on the square lattice.
-/
import Canon.Lemmas.Quantum.Lattice.TwoDim.TrivialPaths
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Composition of gapped paths

Two gapped paths of interactions with a common end are composed by running through each of them
with a smooth change of parameter which is stationary at the ends.  Together with the paths
between trivial interactions, this shows that the trivial interaction at the start of the path
defining short-range entanglement does not matter.

## Main results

* `Quantum.Lattice.IsGappedGroundState.mono`: a gap may be lowered.
* `Quantum.Lattice.IsQuasiLocalAlgebra.IsGappedPath.exists_trans`: gapped paths compose.
* `Quantum.Lattice.IsQuasiLocalAlgebra.IsShortRangeEntangled.exists_isGappedPath`: a short-range
  entangled interaction is joined to every trivial one.
-/

open Filter Topology Set
open scoped ENNReal ComplexOrder

namespace Quantum.Lattice

section Gap

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {Φ : ∀ X : Finset V, VolumeOp d X}
  {ω : A →ₗ[ℂ] ℂ} {γ γ' : ℝ}

/-- A gap may be lowered. -/
theorem IsGappedGroundState.mono (h : IsGappedGroundState ι Φ ω γ) (h0 : 0 < γ') (hle : γ' ≤ γ) :
    IsGappedGroundState ι Φ ω γ' := by
  refine ⟨h.isGroundState, h0, h.unique, fun X a b hb => le_trans ?_ (h.le_apply X a b hb)⟩
  refine mul_le_mul_of_nonneg_right hle (sub_nonneg.2 ?_)
  set x := ι X a
  set c := ω x
  have hs := h.isGroundState.isState
  have hstar : ω (star x) = star c :=
    CStarAlgebra.IsState.map_star (φ := ω.mkContinuous 1 fun b => by simpa using hs.norm_apply_le b)
      hs x
  have hpos := (Complex.nonneg_iff.1 (hs.apply_star_mul_self_nonneg (x - c • 1))).1
  simp only [star_sub, star_smul, star_one, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, map_sub, map_smul, smul_eq_mul, hs.apply_one, hstar, Complex.sub_re] at hpos
  have hcc : (c * star c).re = ‖c‖ ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  linarith [show (star c * c).re = ‖c‖ ^ 2 by rw [mul_comm]; exact hcc]

end Gap

namespace IsQuasiLocalAlgebra

variable {n : ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra (fun _ => n) ι}
  {Φ Φ' : ℝ → ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X}

/-- A faster decay gives a larger norm `‖·‖_ζ`. -/
theorem tailNorm_exp_le (hι : IsQuasiLocalAlgebra (fun _ => n) ι) {η η' : ℝ} (h : η ≤ η')
    (a : A) : hι.tailNorm (fun t => Real.exp (-t ^ η)) a ≤
      hι.tailNorm (fun t => Real.exp (-t ^ η')) a := by
  refine add_le_add le_rfl (iSup_mono fun N => iSup_mono fun b => iSup_mono fun hN =>
    iSup_mono fun _ => ENNReal.ofReal_le_ofReal ?_)
  exact div_le_div_of_nonneg_left (norm_nonneg _) (Real.exp_pos _) (Real.exp_le_exp.2
    (neg_le_neg (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) h)))

/-- The derivatives along a gapped path are uniformly equicontinuous. -/
theorem IsGappedPath.exists_norm_derivWithin_sub_le (hΦ : hι.IsGappedPath Φ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ X, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |s - t| < ε →
      ‖derivWithin (fun r => Φ r X) (Icc 0 1) s -
        derivWithin (fun r => Φ r X) (Icc 0 1) t‖ ≤ δ := by
  obtain ⟨ε, hε, h⟩ := hΦ.uniform (δ / 2) (half_pos hδ)
  refine ⟨ε, hε, fun X s hs t ht hst => ?_⟩
  rcases eq_or_ne s t with rfl | hne
  · simpa using hδ.le
  have h1 := h X s hs t ht hne hst
  have h2 := h X t ht s hs hne.symm (by rwa [abs_sub_comm])
  rw [show (t - s)⁻¹ • (Φ t X - Φ s X) = (s - t)⁻¹ • (Φ s X - Φ t X) by
    rw [← neg_sub s t, ← neg_sub (Φ s X) (Φ t X), inv_neg, neg_smul_neg]] at h2
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((s - t)⁻¹ • (Φ s X - Φ t X)) _).trans ?_
  rw [norm_sub_rev]
  linarith

/-- The derivatives along a gapped path are uniformly bounded. -/
theorem IsGappedPath.exists_norm_derivWithin_le (hΦ : hι.IsGappedPath Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖derivWithin (fun r => Φ r X) (Icc 0 1) s‖ ≤ C := by
  obtain ⟨C, hC⟩ := hΦ.bounded
  obtain ⟨C', hC'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hΦ.contDiffOn ∅).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)
  refine ⟨max 0 (max C C'), le_max_left _ _, fun X s hs => ?_⟩
  rcases X.eq_empty_or_nonempty with rfl | hX
  · exact (hC' s hs).trans ((le_max_right _ _).trans (le_max_right _ _))
  · have h1 : (1 : ℝ) ≤ X.card := by exact_mod_cast hX.card_pos
    refine le_trans ?_ ((le_max_left C C').trans (le_max_right _ _))
    nlinarith [hC s hs X, norm_nonneg (Φ s X),
      norm_nonneg (derivWithin (fun r => Φ r X) (Icc 0 1) s)]

/-- Along a change of parameter of the interval the terms of a gapped path keep a bounded and
uniformly equicontinuous derivative. -/
theorem IsGappedPath.exists_deriv_comp (hΦ : hι.IsGappedPath Φ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hgI : MapsTo g (Icc 0 1) (Icc 0 1)) :
    ∃ d : ∀ X : Finset (Fin 2 → ℤ), ℝ → VolumeOp (fun _ => n) X,
      (∀ X, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun r => Φ (g r) X) (d X s) (Icc 0 1) s) ∧
      (∀ X, ContinuousOn (d X) (Icc 0 1)) ∧
      (∃ C : ℝ, ∀ X, ∀ s ∈ Icc (0 : ℝ) 1, ‖Φ (g s) X‖ ≤ C ∧ X.card * ‖d X s‖ ≤ C) ∧
      ∀ δ > 0, ∃ ε > 0, ∀ X, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |s - t| < ε →
        ‖d X s - d X t‖ ≤ δ := by
  set F : ∀ X : Finset (Fin 2 → ℤ), ℝ → VolumeOp (fun _ => n) X :=
    fun X => derivWithin (fun r => Φ r X) (Icc 0 1) with hF
  have hg' : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hgd : ∀ s, HasDerivAt g (deriv g s) s := fun s =>
    (hg.differentiable one_ne_zero s).hasDerivAt
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg'.continuousOn (s := Icc (0 : ℝ) 1))
  set K := max K₀ 0
  have hK : ∀ s ∈ Icc (0 : ℝ) 1, |deriv g s| ≤ K := fun s hs =>
    (hK₀ s hs).trans (le_max_left _ _)
  obtain ⟨C, hC⟩ := hΦ.bounded
  obtain ⟨M, hM0, hM⟩ := hΦ.exists_norm_derivWithin_le
  refine ⟨fun X s => deriv g s • F X (g s), fun X s hs => ?_, fun X => ?_,
    ⟨max C (K * C), fun X s hs => ?_⟩, fun δ hδ => ?_⟩
  · exact ((((hΦ.contDiffOn X).differentiableOn one_ne_zero) _ (hgI hs)).hasDerivWithinAt).scomp s
      (hgd s).hasDerivWithinAt hgI
  · exact hg'.continuousOn.smul (((hΦ.contDiffOn X).continuousOn_derivWithin
      (uniqueDiffOn_Icc zero_lt_one) le_rfl).comp hg.continuous.continuousOn hgI)
  · have h := hC (g s) (hgI hs) X
    have h0 : 0 ≤ (X.card : ℝ) * ‖F X (g s)‖ := by positivity
    refine ⟨le_max_of_le_left (by linarith), le_max_of_le_right ?_⟩
    rw [norm_smul, Real.norm_eq_abs, mul_left_comm]
    refine mul_le_mul (hK s hs) ?_ h0 (le_max_right _ _)
    linarith [norm_nonneg (Φ (g s) X)]
  · obtain ⟨ε₁, hε₁, h1⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous (hg'.continuousOn (s := Icc (0 : ℝ) 1)))
      (δ / (2 * (M + 1))) (by positivity)
    have hK0 : 0 ≤ K := le_max_right _ _
    obtain ⟨ε₂, hε₂, h2⟩ := hΦ.exists_norm_derivWithin_sub_le
      (show 0 < δ / (2 * (K + 1)) by positivity)
    obtain ⟨ε₃, hε₃, h3⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous
        (hg.continuous.continuousOn (s := Icc (0 : ℝ) 1))) ε₂ hε₂
    refine ⟨min ε₁ ε₃, lt_min hε₁ hε₃, fun X s hs t ht hst => ?_⟩
    have ha := (h1 s hs t ht (by rw [Real.dist_eq]; exact hst.trans_le (min_le_left _ _))).le
    have hb := h2 X (g s) (hgI hs) (g t) (hgI ht) (by
      rw [← Real.dist_eq]
      exact h3 s hs t ht (by rw [Real.dist_eq]; exact hst.trans_le (min_le_right _ _)))
    rw [Real.dist_eq] at ha
    calc ‖deriv g s • F X (g s) - deriv g t • F X (g t)‖
        = ‖deriv g s • (F X (g s) - F X (g t)) + (deriv g s - deriv g t) • F X (g t)‖ := by
          congr 1
          module
      _ ≤ K * (δ / (2 * (K + 1))) + δ / (2 * (M + 1)) * M := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul]
            exact mul_le_mul (hK s hs) hb (norm_nonneg _) hK0
          · rw [norm_smul]
            exact mul_le_mul ha (hM X _ (hgI ht)) (norm_nonneg _) (by positivity)
      _ ≤ δ / 2 + δ / 2 := by
          refine add_le_add ?_ ?_
          · rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
          · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith
      _ = δ := add_halves δ

/-- Terms with a bounded and uniformly equicontinuous derivative meet the analytic clauses of a
gapped path. -/
theorem analytic_clauses_of_deriv {Ψ : ℝ → ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X}
    {D : ∀ X : Finset (Fin 2 → ℤ), ℝ → VolumeOp (fun _ => n) X} {C : ℝ}
    (hd : ∀ X, ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun r => Ψ r X) (D X s) (Icc 0 1) s)
    (hc : ∀ X, ContinuousOn (D X) (Icc 0 1))
    (hC : ∀ X, ∀ s ∈ Icc (0 : ℝ) 1, ‖Ψ s X‖ ≤ C ∧ X.card * ‖D X s‖ ≤ C)
    (he : ∀ δ > 0, ∃ ε > 0, ∀ X, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |s - t| < ε →
      ‖D X s - D X t‖ ≤ δ) :
    (∀ X, ContDiffOn ℝ 1 (fun s => Ψ s X) (Icc 0 1)) ∧
    (∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ X,
      ‖Ψ s X‖ + X.card * ‖derivWithin (fun r => Ψ r X) (Icc 0 1) s‖ ≤ C) ∧
    ∀ δ > 0, ∃ ε > 0, ∀ X, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      s ≠ t → |s - t| < ε →
        ‖(s - t)⁻¹ • (Ψ s X - Ψ t X) - derivWithin (fun r => Ψ r X) (Icc 0 1) t‖ ≤ δ := by
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hDeq : ∀ X, ∀ s ∈ Icc (0 : ℝ) 1, derivWithin (fun r => Ψ r X) (Icc 0 1) s = D X s :=
    fun X s hs => (hd X s hs).derivWithin (hu s hs)
  refine ⟨fun X => ?_, ⟨C + C, fun s hs X => ?_⟩, fun δ hδ => ?_⟩
  · exact (contDiffOn_one_iff_derivWithin hu).2
      ⟨fun s hs => (hd X s hs).differentiableWithinAt, (hc X).congr (hDeq X)⟩
  · rw [hDeq X s hs]
    exact add_le_add (hC X s hs).1 (hC X s hs).2
  · obtain ⟨ε, hε, h⟩ := he δ hδ
    refine ⟨ε, hε, fun X s hs t ht hst hlt => ?_⟩
    rw [hDeq X t ht]
    have hmv := (convex_uIcc t s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r => Ψ r X - r • D X t) (f' := fun r => D X r - D X t)
      (fun r hr => ((hd X r (Set.uIcc_subset_Icc ht hs hr)).mono (Set.uIcc_subset_Icc ht hs)).sub
        (by simpa using ((hasDerivAt_id r).smul_const (D X t)).hasDerivWithinAt))
      (fun r hr => h X r (Set.uIcc_subset_Icc ht hs hr) t ht
        ((Set.abs_sub_left_of_mem_uIcc hr).trans_lt hlt)) left_mem_uIcc right_mem_uIcc
    have hst' : s - t ≠ 0 := sub_ne_zero.2 hst
    rw [show (s - t)⁻¹ • (Ψ s X - Ψ t X) - D X t =
        (s - t)⁻¹ • ((Ψ s X - s • D X t) - (Ψ t X - t • D X t)) by
      rw [show (Ψ s X - s • D X t) - (Ψ t X - t • D X t) = (Ψ s X - Ψ t X) - (s - t) • D X t by
        module, smul_sub (s - t)⁻¹ (Ψ s X - Ψ t X), inv_smul_smul₀ hst'],
      norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hst')]
    exact hmv.trans_eq (mul_comm _ _)

/-- **Gapped paths compose.** Two gapped paths with a common end give one from the start of the
first to the end of the second. -/
theorem IsGappedPath.exists_trans (hΦ : hι.IsGappedPath Φ) (hΦ' : hι.IsGappedPath Φ')
    (hjoin : ∀ X, Φ 1 X = Φ' 0 X) :
    ∃ Ψ, hι.IsGappedPath Ψ ∧ (∀ X, Ψ 0 X = Φ 0 X) ∧ ∀ X, Ψ 1 X = Φ' 1 X := by
  set g : ℝ → ℝ := fun s => Real.smoothTransition (2 * s) with hgdef
  set g' : ℝ → ℝ := fun s => Real.smoothTransition (2 * s - 1) with hg'def
  have hg : ContDiff ℝ 1 g :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hg' : ContDiff ℝ 1 g' :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hgI : MapsTo g (Icc 0 1) (Icc 0 1) := fun s _ =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hgI' : MapsTo g' (Icc 0 1) (Icc 0 1) := fun s _ =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hlate : ∀ {s : ℝ}, 1 / 2 < s → g s = 1 := fun hs =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hearly : ∀ {s : ℝ}, s ≤ 1 / 2 → g' s = 0 := fun hs =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  set Ψ : ℝ → ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X :=
    fun s => if s ≤ 1 / 2 then Φ (g s) else Φ' (g' s) with hΨ
  have hΨsum : ∀ s X, Ψ s X = Φ (g s) X + Φ' (g' s) X - Φ' 0 X := fun s X => by
    simp only [hΨ]
    split_ifs with h
    · rw [hearly h, add_sub_cancel_right]
    · rw [hlate (lt_of_not_ge h), hjoin, add_sub_cancel_left]
  obtain ⟨d, hd, hdc, ⟨C, hC⟩, hde⟩ := hΦ.exists_deriv_comp hg hgI
  obtain ⟨d', hd', hdc', ⟨C', hC'⟩, hde'⟩ := hΦ'.exists_deriv_comp hg' hgI'
  obtain ⟨h1, h2, h3⟩ := analytic_clauses_of_deriv (Ψ := Ψ) (D := fun X s => d X s + d' X s)
    (C := C + C')
    (fun X s hs => by
      simp only [hΨsum]
      exact ((hd X s hs).add (hd' X s hs)).sub_const _)
    (fun X => (hdc X).add (hdc' X))
    (fun X s hs => by
      have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC X s hs).1
      have hC0' : 0 ≤ C' := (norm_nonneg _).trans (hC' X s hs).1
      constructor
      · simp only [hΨ]
        split_ifs with h
        · linarith [(hC X s hs).1]
        · linarith [(hC' X s hs).1]
      · refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Nat.cast_nonneg _)).trans ?_
        linarith [(hC X s hs).2, (hC' X s hs).2, mul_add (X.card : ℝ) ‖d X s‖ ‖d' X s‖])
    fun δ hδ => by
      obtain ⟨ε, hε, he⟩ := hde (δ / 2) (half_pos hδ)
      obtain ⟨ε', hε', he'⟩ := hde' (δ / 2) (half_pos hδ)
      refine ⟨min ε ε', lt_min hε hε', fun X s hs t ht hst => ?_⟩
      rw [add_sub_add_comm]
      refine (norm_add_le _ _).trans ((add_le_add (he X s hs t ht (hst.trans_le (min_le_left _ _)))
        (he' X s hs t ht (hst.trans_le (min_le_right _ _)))).trans (add_halves δ).le)
  obtain ⟨R, hR⟩ := hΦ.range
  obtain ⟨R', hR'⟩ := hΦ'.range
  refine ⟨Ψ, ⟨fun s hs X => ?_, ⟨max R R', fun s hs X h => ?_⟩, h1, h2, h3, ?_⟩,
    fun X => ?_, fun X => ?_⟩
  · simp only [hΨ]
    split_ifs
    · exact hΦ.isSelfAdjoint _ (hgI hs) X
    · exact hΦ'.isSelfAdjoint _ (hgI' hs) X
  · obtain ⟨x, hx, y, hy, hxy⟩ := h
    simp only [hΨ]
    split_ifs
    · exact hR _ (hgI hs) X ⟨x, hx, y, hy, (le_max_left _ _).trans hxy⟩
    · exact hR' _ (hgI' hs) X ⟨x, hx, y, hy, (le_max_right _ _).trans hxy⟩
  · obtain ⟨ω, γ, hω, η, hη, E, hE⟩ := hΦ.groundState
    obtain ⟨ω', γ', hω', η', hη', E', hE'⟩ := hΦ'.groundState
    have hmid : ω 1 = ω' 0 := by
      refine (hω' 0 (left_mem_Icc.2 zero_le_one)).2 _ ?_
      rw [← funext hjoin]
      exact (hω 1 (right_mem_Icc.2 zero_le_one)).1.isGroundState
    set φ : ℝ → A →ₗ[ℂ] ℂ := fun s => if s ≤ 1 / 2 then ω (g s) else ω' (g' s) with hφ
    have hφsum : ∀ (s : ℝ) (a : A), φ s a = ω (g s) a + ω' (g' s) a - ω' 0 a := fun s a => by
      simp only [hφ]
      split_ifs with h
      · rw [hearly h, add_sub_cancel_right]
      · rw [hlate (lt_of_not_ge h), hmid, add_sub_cancel_left]
    have hpos : 0 < min γ γ' := lt_min (hω 0 (left_mem_Icc.2 zero_le_one)).1.pos
      (hω' 0 (left_mem_Icc.2 zero_le_one)).1.pos
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hg.continuous_deriv le_rfl).continuousOn (s := Icc (0 : ℝ) 1))
    obtain ⟨K', hK'⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hg'.continuous_deriv le_rfl).continuousOn (s := Icc (0 : ℝ) 1))
    refine ⟨φ, min γ γ', fun s hs => ?_, max η η', ⟨lt_max_of_lt_left hη.1, max_lt hη.2 hη'.2⟩,
      max K 0 * max E 0 + max K' 0 * max E' 0, fun a ha s hs => ?_⟩
    · simp only [hΨ, hφ]
      split_ifs
      · exact ⟨(hω _ (hgI hs)).1.mono hpos (min_le_left _ _), (hω _ (hgI hs)).2⟩
      · exact ⟨(hω' _ (hgI' hs)).1.mono hpos (min_le_right _ _), (hω' _ (hgI' hs)).2⟩
    · have hle := hι.tailNorm_exp_le (le_max_left η η') a
      have hle' := hι.tailNorm_exp_le (le_max_right η η') a
      obtain ⟨D, hD, hDle⟩ := hE a (hle.trans_lt ha) _ (hgI hs)
      obtain ⟨D', hD', hDle'⟩ := hE' a (hle'.trans_lt ha) _ (hgI' hs)
      refine ⟨deriv g s • D + deriv g' s • D', ?_, ?_⟩
      · simp only [hφsum]
        exact ((hD.scomp s (hg.differentiable one_ne_zero s).hasDerivAt.hasDerivWithinAt hgI).add
          (hD'.scomp s (hg'.differentiable one_ne_zero s).hasDerivAt.hasDerivWithinAt
            hgI')).sub_const _
      · refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, add_mul, mul_assoc, mul_assoc]
        refine add_le_add (mul_le_mul ((hK s hs).trans (le_max_left _ _)) ?_ (norm_nonneg _)
          (le_max_right _ _)) (mul_le_mul ((hK' s hs).trans (le_max_left _ _)) ?_ (norm_nonneg _)
          (le_max_right _ _))
        · exact hDle.trans (mul_le_mul (le_max_left _ _) (ENNReal.toReal_mono ha.ne hle)
            ENNReal.toReal_nonneg (le_max_right _ _))
        · exact hDle'.trans (mul_le_mul (le_max_left _ _) (ENNReal.toReal_mono ha.ne hle')
            ENNReal.toReal_nonneg (le_max_right _ _))
  · simp [hΨ, hgdef]
  · simp only [hΨ, hg'def]
    rw [if_neg (by norm_num), Real.smoothTransition.one_of_one_le (by norm_num)]

/-- **The trivial start does not matter.** A short-range entangled interaction is joined by a
gapped path to every trivial interaction. -/
theorem IsShortRangeEntangled.exists_isGappedPath [NeZero n]
    {Φ : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X} (hΦ : hι.IsShortRangeEntangled Φ)
    {h₀ : Matrix (Fin n) (Fin n) ℂ} {e₀ : ℝ} (hh₀ : h₀.IsHermitian)
    (he₀ : IsLeast {μ : ℝ | Module.End.HasEigenvalue (Matrix.toLin' h₀) (μ : ℂ)} e₀)
    (h1₀ : Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' h₀) (e₀ : ℂ)) = 1) :
    ∃ Ψ, hι.IsGappedPath Ψ ∧ (∀ X, Ψ 1 X = Φ X) ∧ (∀ x, Ψ 0 {x} = productOp fun _ => h₀) ∧
      ∀ X : Finset (Fin 2 → ℤ), X.card ≠ 1 → Ψ 0 X = 0 := by
  obtain ⟨h, e, Ψ, hh, he, h1, hΨ, hend, hsite, hzero⟩ := hΦ
  obtain ⟨Θ, hΘ, hΘ0, hΘ1, hΘz⟩ := hι.exists_isGappedPath_onSite hh₀ hh he₀ he h1₀ h1
  obtain ⟨Γ, hΓ, hΓ0, hΓ1⟩ := hΘ.exists_trans hΨ fun X => by
    by_cases hX : X.card = 1
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hX
      rw [hΘ1, hsite]
    · rw [hΘz 1 X hX, hzero X hX]
  exact ⟨Γ, hΓ, fun X => by rw [hΓ1, hend], fun x => by rw [hΓ0, hΘ0],
    fun X hX => by rw [hΓ0, hΘz 0 X hX]⟩

/-- Short-range entanglement may be tested with any one trivial interaction. -/
theorem isShortRangeEntangled_iff [NeZero n]
    {Φ : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X}
    {h₀ : Matrix (Fin n) (Fin n) ℂ} {e₀ : ℝ} (hh₀ : h₀.IsHermitian)
    (he₀ : IsLeast {μ : ℝ | Module.End.HasEigenvalue (Matrix.toLin' h₀) (μ : ℂ)} e₀)
    (h1₀ : Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' h₀) (e₀ : ℂ)) = 1) :
    hι.IsShortRangeEntangled Φ ↔
      ∃ Ψ, hι.IsGappedPath Ψ ∧ (∀ X, Ψ 1 X = Φ X) ∧ (∀ x, Ψ 0 {x} = productOp fun _ => h₀) ∧
        ∀ X : Finset (Fin 2 → ℤ), X.card ≠ 1 → Ψ 0 X = 0 :=
  ⟨fun hΦ => hΦ.exists_isGappedPath hh₀ he₀ h1₀,
    fun ⟨Ψ, hΨ, h1, h2, h3⟩ => ⟨h₀, e₀, Ψ, hh₀, he₀, h1₀, hΨ, h1, h2, h3⟩⟩

end IsQuasiLocalAlgebra

end Quantum.Lattice
