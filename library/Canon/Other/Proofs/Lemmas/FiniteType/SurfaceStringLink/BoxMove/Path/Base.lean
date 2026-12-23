import Canon.Other.Proofs.Lemmas.FiniteType.Goussarov.PkPrimeEquivalence
import Canon.Other.Proofs.Lemmas.Manifold.Link.DiscTheorem
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.BarFamily
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Path.Pushes
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding

/-!
# Paths of charts of a bar

Two positive embeddings of space that carry the bar into the open slab are joined by a smooth
family of such embeddings, up to their values near the bar: both are squeezed to a small ball
about the middle of the bar, and a motion of the slab carries one small ball onto the other.

## Main results

* `Canon.SlabTangle.exists_chartPath`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- Space brought into the window of half width `3 μ R` about `m`, by the homothety of ratio `μ` on
the cube of half width `R`. -/
private def squeeze (m : V) (R μ : ℝ) (x : V) : V :=
  m + (μ * R) • Skein.boxMap 1 1 (R⁻¹ • (x - m))

private theorem squeeze_of_mem {m : V} {R μ : ℝ} (hR : 0 < R) {x : V}
    (hx : ∀ i, |x i - m i| < R) : squeeze m R μ x = m + μ • (x - m) := by
  rw [squeeze, Skein.boxMap_of_mem fun i => by
    simpa [abs_mul, abs_inv, abs_of_pos hR, inv_mul_lt_iff₀ hR] using hx i]
  ext i
  fin_cases i <;> simp <;> field_simp

private theorem norm_squeeze_sub_lt {m : V} {R μ : ℝ} (hR : 0 < R) (hμ : 0 < μ) (x : V) :
    ‖squeeze m R μ x - m‖ < 9 * (μ * R) := by
  obtain ⟨h0, h1, h2⟩ := Skein.abs_boxMap_lt (δ := 1) (μ := 1) one_ne_zero one_ne_zero
    (R⁻¹ • (x - m))
  rw [squeeze, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm 9]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_lt' (by norm_num)]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [abs_one, mul_one, abs_lt] at h0 h1 h2
  nlinarith

private theorem isPositiveEmbedding_squeeze {e : V → V}
    (he : Skein.IsPositiveEmbedding (standardOrientation 3) e) (m : V) {R μ : ℝ} (hR : 0 < R)
    (hμ : 0 < μ) : Skein.IsPositiveEmbedding (standardOrientation 3) (e ∘ squeeze m R μ) := by
  have he' := BraidWord.isPositiveEmbedding_comp_homothety he m (mul_pos hμ hR)
  have hb := Skein.contDiff_boxMap 1 1
  have hbox : Skein.IsPositiveEmbedding (standardOrientation 3)
      ((fun v => e (m + (μ * R) • v)) ∘ Skein.boxMap 1 1) :=
    Skein.isPositiveEmbedding_of_isOrientationPreserving (he'.2.1.comp hb.contMDiff)
      (he'.1.injective.comp (Skein.injective_boxMap one_ne_zero one_ne_zero))
      (he'.isOrientationPreserving.comp (fun p => PreservesOrientationAt.of_isPreconnected
        isPreconnected_univ (fun y _ => (hb.contMDiff y).of_le (by simp))
        (fun y _ => by
          rw [Skein.Closure.differential_eq_fderiv]
          exact Skein.bijective_fderiv_boxMap one_ne_zero one_ne_zero y)
        (mem_univ 0) (Skein.preservesOrientationAt_boxMap one_ne_zero one_pos) (mem_univ p))
        (he'.2.1.mdifferentiable (by simp)) (hb.contMDiff.mdifferentiable (by simp)))
  have := BraidWord.isPositiveEmbedding_comp_homothety hbox (-(R⁻¹ • m)) (inv_pos.2 hR)
  refine (congrArg _ (funext fun x => ?_)).mp this
  simp [squeeze, sub_eq_neg_add]

/-- Two positive embeddings with the bar in the open slab are joined by a smooth family of such
embeddings, which near the bar rests at them outside the times `(0, 1)`. -/
theorem exists_chartPath {L : ℝ} (hL : 0 ≤ L) {e₀ e₁ : V → V}
    (h₀ : Skein.IsPositiveEmbedding (standardOrientation 3) e₀)
    (h₁ : Skein.IsPositiveEmbedding (standardOrientation 3) e₁)
    (hs₀ : ∀ x ∈ Icc 0 L, e₀ (barPoint x) 2 ∈ Ioo (0 : ℝ) 1)
    (hs₁ : ∀ x ∈ Icc 0 L, e₁ (barPoint x) 2 ∈ Ioo (0 : ℝ) 1) :
    ∃ e : ℝ → V → V, ContDiff ℝ ∞ (fun q : ℝ × V => e q.1 q.2) ∧
      (∀ s, Skein.IsPositiveEmbedding (standardOrientation 3) (e s)) ∧
      (∀ s, ∀ x ∈ Icc 0 L, e s (barPoint x) 2 ∈ Ioo (0 : ℝ) 1) ∧
      ∃ W, IsOpen W ∧ (∀ x ∈ Icc 0 L, barPoint x ∈ W) ∧
        ∀ x ∈ W, (∀ s ≤ (0 : ℝ), e s x = e₀ x) ∧ ∀ s, 1 ≤ s → e s x = e₁ x := by
  set m : V := barPoint (L / 2) with hm
  set R : ℝ := L + 1
  have hR : 0 < R := by positivity
  set Ω : Set V := (fun x : V => x 2) ⁻¹' Ioo 0 1
  have hΩ : IsOpen Ω := isOpen_Ioo.preimage (by fun_prop)
  have hΩc : IsPreconnected Ω :=
    ((convex_Ioo (0 : ℝ) 1).linear_preimage (EuclideanSpace.proj 2).toLinearMap).isPreconnected
  have hmL : L / 2 ∈ Icc 0 L := ⟨by linarith, by linarith⟩
  obtain ⟨T, r, hr, ⟨K, hKΩ, -, hT⟩, hT1⟩ := exists_motion_germ
    (BraidWord.isPositiveEmbedding_comp_homothety h₀ m one_pos)
    (BraidWord.isPositiveEmbedding_comp_homothety h₁ m one_pos) hΩ hΩc
    (fun x _ => BoundarylessManifold.isInteriorPoint)
    (by rw [smul_zero, add_zero]; exact hs₀ _ hmL) (by rw [smul_zero, add_zero]; exact hs₁ _ hmL)
  have hTΩ : ∀ u, ∀ x ∈ Ω, T.toFun u x ∈ Ω := fun u x hx => by
    by_contra hn
    have hy := hT u _ fun hK => hn (hKΩ hK)
    exact hn ((LeftInverse.injective (T.left_inv u) hy).symm ▸ hx)
  -- the ratios of the squeeze and the times of the motion
  set μ₀ : ℝ := min (1 / 2) (r / (9 * R)) with hμ₀
  have hμ₀0 : 0 < μ₀ := by positivity
  set μ : ℝ → ℝ := fun s => μ₀ + (1 - μ₀) *
    (Real.smoothTransition (1 - 4 * s) + Real.smoothTransition (4 * s - 3))
  have hμmem : ∀ s, μ s ∈ Icc μ₀ 1 := fun s => by
    have hb : 0 ≤ Real.smoothTransition (1 - 4 * s) + Real.smoothTransition (4 * s - 3) ∧
        Real.smoothTransition (1 - 4 * s) + Real.smoothTransition (4 * s - 3) ≤ 1 := by
      refine ⟨add_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), ?_⟩
      rcases le_total s (1 / 2) with h | h
      · simp [Real.smoothTransition.zero_of_nonpos (show 4 * s - 3 ≤ 0 by linarith),
          Real.smoothTransition.le_one]
      · simp [Real.smoothTransition.zero_of_nonpos (show 1 - 4 * s ≤ 0 by linarith),
          Real.smoothTransition.le_one]
    have : μ₀ ≤ 1 / 2 := min_le_left _ _
    constructor <;> simp only [μ] <;> nlinarith
  have hμ0 : ∀ s, 0 < μ s := fun s => hμ₀0.trans_le (hμmem s).1
  have hμs : ContDiff ℝ ∞ μ := contDiff_const.add (contDiff_const.mul
    ((Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))).add
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))))
  have hμmid : ∀ s ∈ Icc (1 / 4 : ℝ) (3 / 4), μ s = μ₀ := fun s hs => by
    simp [μ, Real.smoothTransition.zero_of_nonpos (show 1 - 4 * s ≤ 0 by linarith [hs.1]),
      Real.smoothTransition.zero_of_nonpos (show 4 * s - 3 ≤ 0 by linarith [hs.2])]
  set σ : ℝ → ℝ := fun s => Real.smoothTransition (4 * s - 1)
  have hσs : ContDiff ℝ ∞ σ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hQ : ContDiff ℝ ∞ fun q : ℝ × V => squeeze m R (μ q.1) q.2 :=
    contDiff_const.add (((hμs.comp contDiff_fst).mul contDiff_const).smul
      ((Skein.contDiff_boxMap 1 1).comp ((contDiff_snd.sub contDiff_const).const_smul R⁻¹)))
  set F₀ : ℝ × V → V := fun q => T.toFun (σ q.1) (e₀ (squeeze m R (μ q.1) q.2))
  set F₁ : ℝ × V → V := fun q => e₁ (squeeze m R (μ q.1) q.2)
  have hF₀ : ContDiff ℝ ∞ F₀ := T.contDiff_space.comp
    ((hσs.comp contDiff_fst).prodMk ((contMDiff_iff_contDiff.1 h₀.2.1).comp hQ))
  have hF₁ : ContDiff ℝ ∞ F₁ := (contMDiff_iff_contDiff.1 h₁.2.1).comp hQ
  have hagree : ∀ q : ℝ × V, q.1 ∈ Ioo (1 / 2 : ℝ) (3 / 4) → F₀ q = F₁ q := fun q hq => by
    have hμq := hμmid q.1 ⟨by linarith [hq.1], hq.2.le⟩
    have hσq : σ q.1 = 1 := Real.smoothTransition.one_of_one_le (by linarith [hq.1])
    have hball : squeeze m R (μ q.1) q.2 - m ∈ ball (0 : V) r := by
      rw [mem_ball_zero_iff]
      refine (norm_squeeze_sub_lt hR (hμ0 _) q.2).trans_le ?_
      rw [hμq, mul_left_comm, ← le_div_iff₀ (by positivity)]
      exact min_le_right _ _
    have := hT1 _ hball
    simp only [one_smul, add_sub_cancel] at this
    simpa [F₀, F₁, hσq] using this
  set e : ℝ → V → V := fun s x => if s < 5 / 8 then F₀ (s, x) else F₁ (s, x) with he
  have heq₀ : ∀ q : ℝ × V, q.1 < 3 / 4 → e q.1 q.2 = F₀ q := fun q hq => by
    simp only [he]
    split_ifs with h
    · rfl
    · exact (hagree q ⟨by linarith, hq⟩).symm
  have heq₁ : ∀ q : ℝ × V, 1 / 2 < q.1 → e q.1 q.2 = F₁ q := fun q hq => by
    simp only [he]
    split_ifs with h
    · exact hagree q ⟨hq, by linarith⟩
    · rfl
  have hsm : ContDiff ℝ ∞ fun q : ℝ × V => e q.1 q.2 := contDiff_iff_contDiffAt.2 fun q => by
    rcases lt_or_ge q.1 (5 / 8) with h | h
    · exact hF₀.contDiffAt.congr_of_eventuallyEq (by
        filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
          (show q.1 < 3 / 4 by linarith)] with y hy using heq₀ y hy)
    · exact hF₁.contDiffAt.congr_of_eventuallyEq (by
        filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
          (show 1 / 2 < q.1 by linarith)] with y hy using heq₁ y hy)
  -- near the bar the squeeze is the homothety
  set W : Set V := {x | ∀ i, |x i - m i| < R}
  have hW : IsOpen W := by
    simp only [W, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  have hbarW : ∀ x ∈ Icc 0 L, barPoint x ∈ W := fun x hx i => by
    fin_cases i
    · simpa [m, R, barPoint, abs_lt] using ⟨by linarith [hx.1], by linarith [hx.2]⟩
    all_goals simpa [m, R, barPoint] using hR
  have hbar : ∀ s, ∀ x ∈ Icc 0 L,
      squeeze m R (μ s) (barPoint x) = barPoint (L / 2 + μ s * (x - L / 2)) ∧
        L / 2 + μ s * (x - L / 2) ∈ Icc 0 L := fun s x hx => by
    refine ⟨?_, ?_⟩
    · rw [squeeze_of_mem hR (hbarW x hx)]
      ext i
      fin_cases i <;> simp [m, barPoint]
    · obtain ⟨h₁, h₂⟩ := hμmem s
      have := hμ0 s
      constructor <;> nlinarith [hx.1, hx.2]
  refine ⟨e, hsm, fun s => ?_, fun s x hx => ?_, W, hW, hbarW, fun x hx =>
    ⟨fun s hs => ?_, fun s hs => ?_⟩⟩
  · rcases lt_or_ge s (5 / 8) with h | h
    · rw [show e s = T.toFun (σ s) ∘ (e₀ ∘ squeeze m R (μ s)) from
        funext fun x => if_pos h]
      exact (isPositiveEmbedding_squeeze h₀ m hR (hμ0 s)).comp_motion T _
    · rw [show e s = e₁ ∘ squeeze m R (μ s) from funext fun x => if_neg h.not_gt]
      exact isPositiveEmbedding_squeeze h₁ m hR (hμ0 s)
  · obtain ⟨hb, hb'⟩ := hbar s x hx
    simp only [he]
    split_ifs
    · simp only [F₀, hb]
      exact hTΩ _ _ (hs₀ _ hb')
    · simp only [F₁, hb]
      exact hs₁ _ hb'
  · have hμ1 : μ s = 1 := by
      simp [μ, Real.smoothTransition.one_of_one_le (show 1 ≤ 1 - 4 * s by linarith),
        Real.smoothTransition.zero_of_nonpos (show 4 * s - 3 ≤ 0 by linarith)]
    have hσ0 : σ s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [heq₀ (s, x) (show s < 3 / 4 by linarith)]
    simp [F₀, hσ0, hμ1, squeeze_of_mem hR hx, T.zero]
  · have hμ1 : μ s = 1 := by
      simp [μ, Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * s - 3 by linarith),
        Real.smoothTransition.zero_of_nonpos (show 1 - 4 * s ≤ 0 by linarith)]
    rw [heq₁ (s, x) (show 1 / 2 < s by linarith)]
    simp [F₁, hμ1, squeeze_of_mem hR hx]

end Canon.SlabTangle
