/-
The linearised monopole equations with further fields, tested with functions on a wide strip.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.WideCoupling
import Canon.Lemmas.SeibergWitten.VortexSurface.WideStart

/-!
# The linearised equations with further fields

The linearised Seiberg-Witten equations near a holomorphic curve are tested with the modes of
functions on the wide strip of the curve, which are cut off near its edges. There may be further
fields in the equations.

## Main definitions

* `SeibergWitten.VortexSurface.WideCurve.IsWideCutoff`: cut-off functions near the edges.
* `SeibergWitten.VortexSurface.WideCurve.IsComodeMap`: the modes of the second type as a map.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_abs_inner_bordered_sub_le`
-/

open Complex FloerAnalysis Manifold MeasureTheory
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface
open SeibergWitten.VortexLine Set
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface.WideCurve

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {g n : ℕ} {α β : ℝ}

/-- The functions `η j` and `τ` cut off functions on a wide strip: `η j` is one between the numbers
`q' j` and zero at the distance `r / 2` from them, and `τ` is zero near the places that are left
out, and one off `[0, 1] × ℝ`. -/
structure IsWideCutoff (X : WideCurve Y g) (r : ℝ) (q' : Fin g → Bool → ℝ) (η : Fin g → ℝ → ℝ)
    (τ : ℂ → ℝ) : Prop where
  edge (j : Fin g) : ContDiff ℝ ∞ (η j) ∧ (∀ s, η j s ∈ Icc (0 : ℝ) 1) ∧
    (∀ s ∈ Icc (q' j false) (q' j true), η j s = 1) ∧
      ∀ s ∉ Icc (q' j false - r / 2) (q' j true + r / 2), η j s = 0
  contDiff : ContDiff ℝ ∞ τ
  mem_Icc (z : ℂ) : τ z ∈ Icc (0 : ℝ) 1
  eq_one {z : ℂ} (hz : z.re ∉ Ioo 0 1) : τ z = 1
  disjoint : Disjoint (tsupport τ) X.Z

/-- The map `ι` embeds the test fields into the space `H`, and `T` maps functions on the strip to
their modes of the second type, at the scale `ρ`. -/
structure IsComodeMap (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (κ : ℝ) (f : ℂ → ℝ) (K r ρ : ℝ) (q' : Fin g → Bool → ℝ)
    (X : WideCurve Y g) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : (ℝ → Y → SpinorPair) → H) (T : SquarePaths (IntervalFunctions g α β) →L[ℝ] H) : Prop where
  inner_eq (V W : ℝ → Y → SpinorPair) (hV : IsTestField univ V) (hW : IsTestField univ W) :
    ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))
  norm_apply_le (x : SquarePaths (IntervalFunctions g α β)) : ‖T x‖ ≤ √(2 * K) * ‖x‖
  inner_comode (c : ℂ → EuclideanSpace ℂ (Fin g)) (x : SquarePaths (IntervalFunctions g α β))
    (V : ℝ → Y → SpinorPair) (hc : Continuous c) (hcc : HasCompactSupport c)
    (h : ∀ j, tsupport (fun z => c z j) ⊆ stripPart r X.Z q' j) (hx : IsPlanePath c x)
    (hV : IsTestField univ V) : ⟪ι V, T x⟫ =
      ∫ p : ℝ × Y, ⟪V p.1 p.2, X.comode he u κ f ρ c p.1 p.2⟫ ∂(volume.prod (frameVolume e))

variable [T2Space Y] [CompactSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {K K₁ κ A r ℓ h κ₀ : ℝ} {f : ℂ → ℝ}
  {p q q' : Fin g → Bool → ℝ} {X : WideCurve Y g} {η : Fin g → ℝ → ℝ} {τ : ℂ → ℝ}
  {Z₀ : Set (ℝ × Y)} {G : Fin n → ℝ → ℝ → Y → SpinorPair}
  {Start : ℝ → ℝ → (ℝ → Y → ℍ[ℝ]) → (ℝ → Y → ℍ[ℝ]) → Prop}

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y] in
/-- The errors of the equations, where `H` is bounded by `l`. -/
private theorem errors_le {ε N v l H s k D : ℝ} (hε : 0 ≤ ε) (hN : 0 ≤ N) (hv : 0 ≤ v) (hl : 0 ≤ l)
    (hs : 0 ≤ s) (hk : 0 ≤ k) (hD : 0 ≤ D) (hH : H ≤ N * l) :
    ε / (1 + N) * (v + H) * s + 5 * k * (ε * s * v + (ε * s + D) * v) ≤
      (v + l) * ((1 + 10 * k) * ε * s + 5 * k * D) := by
  have h1 : v + H ≤ (1 + N) * (v + l) := by linarith [mul_nonneg hN hv]
  have h2 : ε / (1 + N) * (v + H) * s ≤ ε * (v + l) * s := by
    refine mul_le_mul_of_nonneg_right ?_ hs
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    field_simp
  have h3 : 5 * k * ((2 * ε * s + D) * v) ≤ 5 * k * ((2 * ε * s + D) * (v + l)) := by
    gcongr
    linarith
  linarith

/-- **The linearised equations with further fields**, tested with the mode of a function that is cut
off. The number `D` bounds the values of the operator on the strip behind the edges. -/
theorem IsWide.exists_abs_inner_bordered_sub_le (hX : X.IsWide he u K κ A r ℓ α β h p q q')
    (hK : 0 ≤ K) (hr : 0 < r) (hf : IsProfile κ₀ f) (hκ₀ : 0 < κ₀)
    (hS : X.IsStartClass he u κ₀ f K₁ r q q' Z₀ G Start) (hη : X.IsWideCutoff r q' η τ)
    {B ε C : ℝ} (hB : 0 ≤ B) (hε : 0 < ε)
    (hcut : ∀ a : ℂ → EuclideanSpace ℂ (Fin g), IsStripTest α β a →
      let E := ∫ z in {z : ℂ | z.re ∈ Icc α β}, (‖wideOperator X.S X.m X.c a z‖ ^ 2 + ‖a z‖ ^ 2)
      ∫ z in {z : ℂ | z.re ∈ Icc α β}, ∑ j, deriv (η j) z.re ^ 2 * ‖a z j‖ ^ 2 ≤
        ε ^ 2 * E + C * ∑ j, ∫ z in {z : ℂ | z.re ∈ Icc α β \ Ioo (q j false) (q j true)},
          ‖wideOperator X.S X.m X.c a z j‖ ^ 2 ∧
      ∫ z in {z : ℂ | z.re ∈ Icc α β}, ‖fderiv ℝ τ z‖ ^ 2 * ‖a z‖ ^ 2 ≤ ε ^ 2 * E) :
    ∃ δ ρ₀ : ℝ, 0 < δ ∧
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : (ℝ → Y → SpinorPair) → H}
      {ρ D : ℝ} {A' φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair} {v : Fin n → ℝ}
      {a : ℂ → EuclideanSpace ℂ (Fin g)} {x y b w : SquarePaths (IntervalFunctions g α β)}
      {T : SquarePaths (IntervalFunctions g α β) →L[ℝ] H}, ρ₀ ≤ ρ → Start δ ρ A' φ →
      X.IsComodeMap he u κ₀ f K r ρ q' ι T → IsTestField univ V → IsStripTest α β a →
      IsPlanePath a x → IsPlanePath (wideOperator X.S X.m X.c a) y → IsPlanePath (X.rest p a) b →
      ‖b‖ ≤ B * (‖x‖ + ‖y‖) →
      IsPlanePath (cutStrip η τ fun z => wideOperator X.S X.m X.c a z + X.rest p a z) w →
      0 ≤ D → D ≤ ‖y‖ →
      ∑ j, ∫ z in {z : ℂ | z.re ∈ Icc α β \ Ioo (q j false) (q j true)},
        ‖wideOperator X.S X.m X.c a z j‖ ^ 2 ≤ D ^ 2 →
      let L := ι (borderedHessian he u A' φ (fun i => G i ρ) V v)
      |⟪L, ι (X.mode he u κ₀ f ρ (cutStrip η τ a))⟫ - ⟪ι V, T w⟫| ≤ (‖ι V‖ + ‖L‖) *
        ((1 + 10 * √K) * ε * (‖x‖ + ‖y‖) + 5 * √K * √|C| * D) := by
  obtain ⟨C₂, δ₁, ρ₁, hC₂, hδ₁, h1⟩ := hX.exists_pathMean_pathHessian_le hS
  obtain ⟨δ₂, ρ₂, hδ₂, h2⟩ := hX.exists_abs_inner_sub_le hK hr hf hκ₀ hη.edge hη.contDiff hη.mem_Icc
    hη.disjoint (fun z => hη.eq_one) (B := B + ε + √|C|) (by positivity)
    (show 0 < ε / (1 + C₂) by positivity)
  obtain ⟨C₃, -, h3⟩ := hX.exists_abs_integral_mode_sub_le hf hκ₀
  refine ⟨min δ₁ δ₂, max (max ρ₁ ρ₂) 1, lt_min hδ₁ hδ₂, fun {H _ _ ι ρ D A' φ V v a x y b w T} hρ
    hSt hT hV ha hx hy hb hbB hw hD hDy hD2 => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨r1, r2⟩, r3⟩ := hρ
  intro L
  have hpm {W : ℝ → Y → SpinorPair} (hW : IsTestField univ W) : pathMean e W = ‖ι W‖ := by
    rw [pathMean, ← Real.sqrt_sq (norm_nonneg (ι W)), ← real_inner_self_eq_norm_sq,
      hT.inner_eq W W hW hW]
    simp only [real_inner_self_eq_norm_sq]
  obtain ⟨hH, hL, -, h4⟩ := h1 ρ A' φ V v r1 (hS.mono hSt (min_le_left _ _)) hV
  rw [hpm hH, hpm hL] at h4
  -- the further fields are orthogonal to modes
  have hc := isPlaneTest_cutStrip (a := a) hr (fun j => (hη.edge j).1) (fun j => (hη.edge j).2.2.2)
    hη.contDiff hη.disjoint ha.contDiff ha.hasCompactSupport
  have hm := (h3 ρ _ _ r3 hc hc).1
  have h5 : ⟪L, ι (X.mode he u κ₀ f ρ (cutStrip η τ a))⟫ =
      ⟪ι (pathHessian he u (-1) A' φ V), ι (X.mode he u κ₀ f ρ (cutStrip η τ a))⟫ := by
    rw [hT.inner_eq _ _ hL hm, hT.inner_eq _ _ hH hm]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [borderedHessian, inner_add_left, sum_inner, real_inner_smul_left,
      hS.inner_column_mode hX.isCurveSetting.isRetraction.pos _ ρ
        fun j => (hc j).tsupport_subset, mul_zero, Finset.sum_const_zero, add_zero]
  -- the errors where functions are cut off
  obtain ⟨s, hs⟩ : ∃ s, s = ‖x‖ + ‖y‖ := ⟨_, rfl⟩
  have hys : ‖y‖ ≤ s := hs ▸ le_add_of_nonneg_left (norm_nonneg _)
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hys
  obtain ⟨k1, k2⟩ := hcut a ha
  have k3 := mul_le_mul_of_nonneg_left (ha.integral_norm_sq_add_le hx hy) (sq_nonneg ε)
  rw [← hs] at k3 hbB ⊢
  have k4 : C * ∑ j, ∫ z in {z : ℂ | z.re ∈ Icc α β \ Ioo (q j false) (q j true)},
      ‖wideOperator X.S X.m X.c a z j‖ ^ 2 ≤ |C| * D ^ 2 :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Finset.sum_nonneg fun j _ =>
      integral_nonneg fun z => sq_nonneg _)).trans (mul_le_mul_of_nonneg_left hD2 (abs_nonneg C))
  have k5 : 0 ≤ ε * s := mul_nonneg hε.le hs0
  have k6 : 0 ≤ √|C| * D := mul_nonneg (Real.sqrt_nonneg _) hD
  have k7 : √|C| * D ≤ √|C| * s := mul_le_mul_of_nonneg_left (hDy.trans hys) (Real.sqrt_nonneg _)
  have k8 := mul_nonneg hB hs0
  have h6 := h2 (θ := fun _ _ => 1) (E := ε * s + √|C| * D) (E' := ε * s) r2
    (hS.isNear (hS.mono hSt (min_le_right _ _))) hT.inner_eq hT.norm_apply_le hT.inner_comode hV
    (by simpa only [one_smul] using hV) (fun _ _ _ h => (h rfl).elim) ha hx hy hb ?_ hw
    (add_nonneg k5 k6) ?_ k5 ?_ ?_ ?_
  · simp only [one_smul] at h6
    rw [← hs] at h6
    rw [h5, mul_assoc (5 * √K)]
    exact h6.trans (errors_le hε.le hC₂ (norm_nonneg _) (norm_nonneg _) hs0 (Real.sqrt_nonneg K) k6
      h4)
  · rw [← hs]
    exact hbB.trans (mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg |C|]) hs0)
  · rw [← hs]
    linarith
  · rw [← hs]
    linarith
  · refine k1.trans ((add_le_add k3 k4).trans ?_)
    rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt (abs_nonneg C)]
    linarith [mul_nonneg k5 k6]
  · exact k2.trans (k3.trans_eq (mul_pow _ _ _).symm)

end SeibergWitten.VortexSurface.WideCurve
