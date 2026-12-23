/-
The linearised equations of a holomorphic curve and the operator on its wide strip.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.BehindCut
import Canon.Lemmas.FloerAnalysis.SquareStrip.TestMaps
import Canon.Lemmas.SeibergWitten.VortexSurface.WideCoupling
import Canon.Lemmas.SeibergWitten.VortexSurface.WideEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.WideStart

/-!
# The equations of a curve and of its strip

The linearised Seiberg-Witten equations near a holomorphic curve, with further fields, are tested
with the mode of a function on the wide strip. The result is the product of the variation with the
values of the operator on the strip, up to small errors. The errors near the ends of the strip are
bounded by the size of the variation there, and by the values of the operator.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_abs_inner_borderedHessian_sub_le`
-/

open Complex ContinuousLinearMap FloerAnalysis Manifold MeasureTheory
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexLine Set
open scoped ContDiff Quaternion RealInnerProductSpace Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface.WideCurve

section Strip

variable {g : ℕ} {α β : ℝ} {η : Fin g → ℝ → ℝ} {τ : ℂ → ℝ} {a : ℂ → EuclideanSpace ℂ (Fin g)}
  {x : SquarePaths (IntervalFunctions g α β)}

/-- Functions that are not changed by cutting off. -/
private theorem apply_eq_self
    {χ : SquarePaths (IntervalFunctions g α β) →L[ℝ] SquarePaths (IntervalFunctions g α β)}
    (hχ : ∀ a x, IsPlanePath a x → IsPlanePath (cutStrip η τ a) (χ x)) (hx : IsPlanePath a x)
    (h : ∀ j z, a z j ≠ 0 → η j z.re = 1 ∧ τ z = 1) : χ x = x := by
  have h1 : cutStrip η τ a = a := funext fun z => PiLp.ext fun j => by
    by_cases h2 : a z j = 0
    · simp [cutStrip, h2]
    · simp [cutStrip, h j z h2]
  exact (h1 ▸ hχ a x hx).unique hx

/-- Where a cut-off function is one, its derivative is zero. -/
private theorem deriv_eq_zero_of_eq_one {f : ℝ → ℝ} (h : ∀ s, f s ∈ Icc (0 : ℝ) 1) {s : ℝ}
    (hs : f s = 1) : deriv f s = 0 :=
  IsLocalMax.deriv_eq_zero (.of_forall fun t => (h t).2.trans_eq hs.symm)

end Strip

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g n : ℕ} {K K₂ κ A r ℓ α β h κ₀ C₀ : ℝ} {f : ℂ → ℝ}
  {p p₁ q q' : Fin g → Bool → ℝ} {X : WideCurve Y g} {Z₀ : Set (ℝ × Y)}
  {G : Fin n → ℝ → ℝ → Y → SpinorPair}
  {Start : ℝ → ℝ → (ℝ → Y → ℍ[ℝ]) → (ℝ → Y → ℍ[ℝ]) → Prop} {b : ℝ → Y → ℝ}
  {η : Fin g → ℝ → ℝ} {τ : ℂ → ℝ}

omit [T2Space Y] [CompactSpace Y] in
/-- Products with the modes of the second type of functions near the edges. -/
private theorem integral_comode_le (hX : X.IsWide he u K κ A r ℓ α β h p q q') (hr : 0 < r)
    (hη : IsEdgeCutoff p₁ q η) (hτ : ∀ z : ℂ, z.re ∉ Ioo 0 1 → τ z = 1)
    (hZ : X.Z ⊆ {z | z.re ∈ Ioo (0 : ℝ) 1}) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {E : (ℝ → Y → SpinorPair) → H} {ρ : ℝ}
    {T : SquarePaths (IntervalFunctions g α β) →L[ℝ] H}
    {χ χ₂ : SquarePaths (IntervalFunctions g α β) →L[ℝ] SquarePaths (IntervalFunctions g α β)}
    (hT : ∀ (c : ℂ → EuclideanSpace ℂ (Fin g)) x V, Continuous c → HasCompactSupport c →
      (∀ j, tsupport (fun z => c z j) ⊆ stripPart r X.Z q' j) → IsPlanePath c x →
      IsTestField univ V → ⟪E V, T x⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2,
        X.comode he u κ₀ f ρ c p.1 p.2⟫ ∂(volume.prod (frameVolume e)))
    (hχ : ∀ x y, ⟪χ x, y⟫ = ⟪x, χ y⟫)
    (hχ1 : ∀ a x, IsPlanePath a x → IsPlanePath (cutStrip η τ a) (χ x))
    {η₂ : Fin g → ℝ → ℝ} {τ₂ : ℂ → ℝ} (hη₂ : ∀ j, ∀ s ∈ Icc (q' j false) (q' j true), η₂ j s = 1)
    (hτ₂ : ∀ z : ℂ, z.re ∉ Ioo 0 1 → τ₂ z = 1)
    (hχ₂ : ∀ a x, IsPlanePath a x → IsPlanePath (cutStrip η₂ τ₂ a) (χ₂ x))
    {c : ℂ → EuclideanSpace ℂ (Fin g)} (hc : Continuous c) (hcs : HasCompactSupport c)
    (h0 : ∀ j z, c z j ≠ 0 → z.re ∈ Icc (p₁ j false) (p₁ j true) \ Icc 0 1)
    (h1 : ∫ z, ‖c z‖ ^ 2 ≤ 1) {V : ℝ → Y → SpinorPair} (hV : IsTestField univ V) :
    ∫ p : ℝ × Y, ⟪V p.1 p.2, X.comode he u κ₀ f ρ c p.1 p.2⟫ ∂(volume.prod (frameVolume e)) ≤
      ‖χ (adjoint (T ∘L χ₂) (E V))‖ := by
  have hq (j : Fin g) {s : ℝ} (hs : s ∈ Icc (p₁ j false) (p₁ j true)) :
      s ∈ Icc (q' j false) (q' j true) := by
    have h2 : s ∈ Ioo (q j false) (q j true) := by
      by_contra h3
      exact one_ne_zero ((hη.eq_one hs).symm.trans (hη.eq_zero h3))
    exact ⟨(hX.hasBarriers.left j).2.1.trans h2.1.le, h2.2.le.trans (hX.hasBarriers.right j).2.2.1⟩
  have ho {s : ℝ} (hs : s ∉ Icc (0 : ℝ) 1) : s ∉ Ioo (0 : ℝ) 1 := fun h => hs ⟨h.1.le, h.2.le⟩
  obtain ⟨x, hx⟩ := exists_isPlanePath (α := α) (β := β) hc hcs
  have hx1 : χ x = x := apply_eq_self hχ1 hx fun j z hz =>
    ⟨hη.eq_one (h0 j z hz).1, hτ z (ho (h0 j z hz).2)⟩
  have hx2 : χ₂ x = x := apply_eq_self hχ₂ hx fun j z hz =>
    ⟨hη₂ j _ (hq j (h0 j z hz).1), hτ₂ z (ho (h0 j z hz).2)⟩
  have hn : ‖x‖ ≤ 1 := by
    have h2 : Integrable fun z => ‖c z‖ ^ 2 := (hc.norm.pow 2).integrable_of_hasCompactSupport
      (hcs.mono fun z hz h0 => hz (by simp [show c z = 0 from h0]))
    refine (sq_le_one_iff₀ (norm_nonneg x)).1 ?_
    rw [hx.norm_sq_eq hc.aestronglyMeasurable]
    exact (setIntegral_le_integral h2 (.of_forall fun z => sq_nonneg _)).trans h1
  have hs (j : Fin g) : tsupport (fun z => c z j) ⊆ stripPart r X.Z q' j := by
    let D : Set ℂ := {z | z.re ∈ Icc (p₁ j false) (p₁ j true) ∧ z.re ∉ Ioo 0 1}
    have h2 : IsClosed D :=
      (isClosed_Icc.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_re).isClosed_compl
    have h3 : Function.support (fun z => c z j) ⊆ D := fun z hz => ⟨(h0 j z hz).1, ho (h0 j z hz).2⟩
    refine (closure_minimal h3 h2).trans fun z hz => ⟨fun h3 => hz.2 (hZ h3), ?_⟩
    have h3 := hq j hz.1
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  rw [← hT c x V hc hcs hs hx hV]
  have h3 : ⟪E V, T x⟫ = ⟪χ (adjoint (T ∘L χ₂) (E V)), x⟫ := by
    rw [hχ, hx1, adjoint_inner_left, comp_apply, hx2]
  rw [h3]
  exact (real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hn)

/-- **The linearised equations, tested with the modes of functions on the strip.** Here `s` and `ε`
are small, and the error at the barriers is at most `s` times the size of the variation there. -/
theorem IsWide.exists_abs_inner_borderedHessian_sub_le
    (hX : X.IsWide he u K κ A r ℓ α β h p q q') (hK : 0 ≤ K) (hr : 0 < r) (hf : IsProfile κ₀ f)
    (hκ₀ : 0 < κ₀) (hS : X.IsStartClass he u κ₀ f K₂ r q q' Z₀ G Start)
    (hb : X.HasEndBound he u κ₀ f C₀ r p₁ q' b G Start) (hC₀ : 0 ≤ C₀)
    (hp : ∀ j, p₁ j false ≤ p j false ∧ p j true ≤ p₁ j true) (hη : IsEdgeCutoff p₁ q η)
    (hτ : ∀ z : ℂ, z.re ∉ Ioo 0 1 → τ z = 1) {η₂ : Fin g → ℝ → ℝ} {τ₂ : ℂ → ℝ}
    (hη₂ : ∀ j, ContDiff ℝ ∞ (η₂ j) ∧ (∀ s, η₂ j s ∈ Icc (0 : ℝ) 1) ∧
      (∀ s ∈ Icc (q' j false) (q' j true), η₂ j s = 1) ∧
      ∀ s ∉ Icc (q' j false - r / 2) (q' j true + r / 2), η₂ j s = 0)
    (hτ₂ : ContDiff ℝ ∞ τ₂) (hτ₂1 : ∀ z, τ₂ z ∈ Icc (0 : ℝ) 1)
    (hτ₂Z : ∀ z ∈ X.Z, ∀ᶠ x in 𝓝 z, τ₂ x = 0) (hτ₂0 : ∀ z : ℂ, z.re ∉ Ioo 0 1 → τ₂ z = 1)
    {B C₁ s ε ε₁ ε₂ : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hs : 5 * √K * √ε₁ ≤ s)
    (hε₂ : 5 * √K * √ε₂ ≤ ε / 2)
    (hE : ∀ a : ℂ → EuclideanSpace ℂ (Fin g), IsStripTest α β a →
      let E := ∫ z in {z : ℂ | z.re ∈ Icc α β}, (‖wideOperator X.S X.m X.c a z‖ ^ 2 + ‖a z‖ ^ 2)
      ∫ z in {z : ℂ | z.re ∈ Icc α β}, ∑ j, deriv (η₂ j) z.re ^ 2 * ‖a z j‖ ^ 2 ≤
        ε₁ * E + C₁ * ∑ j, ∫ z in {z : ℂ | z.re ∈ Icc α β \ Ioo (q j false) (q j true)},
          ‖wideOperator X.S X.m X.c a z j‖ ^ 2 ∧
      ∫ z in {z : ℂ | z.re ∈ Icc α β}, ‖fderiv ℝ τ₂ z‖ ^ 2 * ‖a z‖ ^ 2 ≤ ε₂ * E) :
    ∃ C δ ρ₀ : ℝ, 0 < δ ∧ ∀ {ρ : ℝ} {A' φ : ℝ → Y → ℍ[ℝ]} {H : Type*} [NormedAddCommGroup H]
      [InnerProductSpace ℝ H] [CompleteSpace H] {E : (ℝ → Y → SpinorPair) → H}
      {T : SquarePaths (IntervalFunctions g α β) →L[ℝ] H}
      {χ χ₂ P : SquarePaths (IntervalFunctions g α β) →L[ℝ] SquarePaths (IntervalFunctions g α β)},
      ρ₀ ≤ ρ → Start δ ρ A' φ → (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪E V, E W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      (∀ x, ‖T x‖ ≤ √(2 * K) * ‖x‖) →
      (∀ (c : ℂ → EuclideanSpace ℂ (Fin g)) x V, Continuous c → HasCompactSupport c →
        (∀ j, tsupport (fun z => c z j) ⊆ stripPart r X.Z q' j) → IsPlanePath c x →
        IsTestField univ V → ⟪E V, T x⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2,
          X.comode he u κ₀ f ρ c p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      -- the cut-off functions as maps, and a projection behind them
      (∀ x y, ⟪χ x, y⟫ = ⟪x, χ y⟫) →
      (∀ a x, IsPlanePath a x → IsPlanePath (cutStrip η τ a) (χ x)) →
      (∀ a x, IsPlanePath a x → IsPlanePath (cutStrip η₂ τ₂ a) (χ₂ x)) →
      (∀ x, ‖P x‖ ≤ ‖x‖) → (∀ x y, (∀ z, ⟪x, χ z⟫ = 0) → ⟪x, y⟫ = ⟪x, P y⟫) →
      ∀ {a : ℂ → EuclideanSpace ℂ (Fin g)} {x y x' : SquarePaths (IntervalFunctions g α β)},
        IsStripTest α β a → IsPlanePath a x → IsPlanePath (wideOperator X.S X.m X.c a) y →
        IsPlanePath (X.rest p a) x' → ‖x'‖ ≤ ‖y‖ / 4 + B * ‖x‖ →
        χ x' = x' ∧ ∀ (V : ℝ → Y → SpinorPair) (v : Fin n → ℝ), IsTestField univ V →
          let L := E (borderedHessian he u A' φ (fun i => G i ρ) V v)
          ∃ w : ℝ, 0 ≤ w ∧ w ≤ ‖E V‖ ∧
            w ≤ C₀ * (r * ‖L‖ + ‖χ (adjoint (T ∘L χ₂) (E V))‖) + ε * (‖E V‖ + ‖L‖) ∧
            |⟪L, E (X.mode he u κ₀ f ρ (cutStrip η₂ τ₂ a))⟫ - ⟪E V, T (χ₂ (y + x'))⟫| ≤
              (s * w + ε * (‖E V‖ + ‖L‖)) * (‖x‖ + ‖y‖) + C * ((‖E V‖ + ‖L‖) * ‖P y‖) := by
  have hZ : X.Z ⊆ {z | z.re ∈ Ioo (0 : ℝ) 1} := fun z hz => by
    by_contra h1
    exact one_ne_zero ((hτ₂0 z h1).symm.trans (hτ₂Z z hz).self_of_nhds)
  have hZ' : Disjoint (tsupport τ₂) X.Z := disjoint_right.2 fun z hz =>
    notMem_tsupport_iff_eventuallyEq.2 (hτ₂Z z hz)
  obtain ⟨C₂, δ₁, ρ₁, hC₂, hδ₁, h1⟩ := hX.exists_pathMean_pathHessian_le hS
  obtain ⟨δ₂, ρ₂, hδ₂, h2⟩ := hb.exists_pathMean_le hε
  obtain ⟨B', hB'⟩ : ∃ B', B' = 1 + B + √ε₁ + √|C₁| + √ε₂ := ⟨_, rfl⟩
  have hB'0 : 0 ≤ B' := hB' ▸ by positivity
  obtain ⟨δ₃, ρ₃, hδ₃, h3⟩ := hX.exists_abs_inner_sub_le hK hr hf hκ₀ hη₂ hτ₂ hτ₂1 hZ' hτ₂0 hB'0
    (ε := ε / (2 * (1 + C₂))) (by positivity)
  obtain ⟨C₃, hC₃, h4⟩ := hX.exists_abs_integral_mode_sub_le hf hκ₀
  refine ⟨5 * √K * √|C₁|, min δ₁ (min δ₂ δ₃), max (max ρ₁ ρ₂) (max ρ₃ 1), by positivity,
    fun {ρ A' φ H _ _ _ E T χ χ₂ P} hρ hst hι hTn hT hχ hχ1 hχ₂ hP hP1 a x y x' ha hx hy hx'
      hx'n => ⟨?_, fun V v hV => ?_⟩⟩
  · refine apply_eq_self hχ1 hx' fun j z hz => ?_
    have h5 : z.re ∈ Icc (p j false) (p j true) \ Icc 0 1 := by
      by_contra h5
      exact hz (indicator_of_notMem (s := {z : ℂ | z.re ∈ Icc (p j false) (p j true) \ Icc 0 1}) h5
        fun z => X.operator a z j - wideOperator X.S X.m X.c a z j)
    exact ⟨hη.eq_one ⟨(hp j).1.trans h5.1.1, h5.1.2.trans (hp j).2⟩,
      hτ z fun h6 => h5.2 ⟨h6.1.le, h6.2.le⟩⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ1, hρ2⟩, hρ3, hρ0⟩ := hρ
  have hpm {W : ℝ → Y → SpinorPair} (hW : IsTestField univ W) : pathMean e W = ‖E W‖ := by
    rw [pathMean, ← Real.sqrt_sq (norm_nonneg (E W)), ← real_inner_self_eq_norm_sq, hι W W hW hW]
    simp only [real_inner_self_eq_norm_sq]
  have hbV : IsTestField univ fun t y => b t y • V t y :=
    hV.smul_of_tsupport hb.hasBoundedDerivs.contMDiff (subset_univ _)
  obtain ⟨hHV, hL, -, h5⟩ := h1 ρ A' φ V v hρ1 (hS.mono hst (min_le_left _ _)) hV
  have hδ' := (min_le_right δ₁ (min δ₂ δ₃)).trans (min_le_left _ _)
  have hδ'' := (min_le_right δ₁ (min δ₂ δ₃)).trans (min_le_right _ _)
  obtain ⟨c, hc, hcs, hc0, hc1, h6⟩ := h2 ρ A' φ hρ2 (hS.mono hst hδ') V v hV
  simp only [hpm hV, hpm hHV, hpm hL, hpm hbV] at h5 h6
  set L := E (borderedHessian he u A' φ (fun i => G i ρ) V v)
  have hw : ‖E fun t y => b t y • V t y‖ ≤ ‖E V‖ := by
    rw [← hpm hV, ← hpm hbV, ← one_mul (pathMean e V)]
    exact hV.isCompactPath.pathMean_le_mul he zero_le_one fun t y => by
      rw [norm_smul, Real.norm_of_nonneg (hb.mem_Icc t y).1]
      exact mul_le_mul_of_nonneg_right (hb.mem_Icc t y).2 (norm_nonneg _)
  refine ⟨‖E fun t y => b t y • V t y‖, norm_nonneg _, hw, h6.trans ?_, ?_⟩
  · have h7 := integral_comode_le hX hr hη hτ hZ hT hχ hχ1 (fun j => (hη₂ j).2.2.1) hτ₂0 hχ₂
      hc.continuous hcs hc0 hc1 hV
    gcongr
  -- the further fields are orthogonal to modes
  have hcut := isPlaneTest_cutStrip (a := a) hr (fun j => (hη₂ j).1) (fun j => (hη₂ j).2.2.2) hτ₂
    hZ' ha.contDiff ha.hasCompactSupport
  have hm := (h4 ρ _ _ hρ0 hcut hcut).1
  have h7 : ⟪L, E (X.mode he u κ₀ f ρ (cutStrip η₂ τ₂ a))⟫ =
      ⟪E (pathHessian he u (-1) A' φ V), E (X.mode he u κ₀ f ρ (cutStrip η₂ τ₂ a))⟫ := by
    rw [hι _ _ hL hm, hι _ _ hHV hm]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [borderedHessian]
    rw [inner_add_left, sum_inner, Finset.sum_eq_zero fun i _ => ?_, add_zero]
    rw [real_inner_smul_left, hS.inner_column_mode hX.isCurveSetting.isRetraction.pos i ρ
      (fun j => (hcut j).tsupport_subset), mul_zero]
  -- the errors where functions are cut off
  obtain ⟨S, hS'⟩ : ∃ S, S = ‖x‖ + ‖y‖ := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS' ▸ by positivity
  have hyS : ‖y‖ ≤ S := hS' ▸ le_add_of_nonneg_left (norm_nonneg _)
  have hxS : ‖x‖ ≤ S := hS' ▸ le_add_of_nonneg_right (norm_nonneg _)
  have h8 := ha.integral_norm_sq_add_le hx hy
  rw [← hS'] at h8 ⊢
  have h9 (t : ℝ) {F : ℝ} (hF : 0 ≤ F) (hFS : F ≤ S ^ 2) : t * F ≤ (√t * S) ^ 2 := by
    rw [mul_pow]
    rcases le_total 0 t with ht | ht
    · rw [Real.sq_sqrt ht]
      exact mul_le_mul_of_nonneg_left hFS ht
    · exact (mul_nonpos_of_nonpos_of_nonneg ht hF).trans (by positivity)
  obtain ⟨F, hF⟩ : ∃ F, F = ∫ z in {z : ℂ | z.re ∈ Icc α β},
      (‖wideOperator X.S X.m X.c a z‖ ^ 2 + ‖a z‖ ^ 2) := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := hF ▸ integral_nonneg fun z => by positivity
  obtain ⟨e1, e2⟩ := hE a ha
  rw [← hF] at h8 e1 e2
  have e3 := sum_integral_le_of_isEdgeCutoff hη hχ hχ1 hP1
    (aestronglyMeasurable_wideOperator X.S X.m X.c ha.contDiff) hy
  have k0 := mul_le_mul_of_nonneg_left ((hP y).trans hyS) (Real.sqrt_nonneg |C₁|)
  have k1 : 0 ≤ √ε₁ * S := by positivity
  have k2 : 0 ≤ √|C₁| * S := by positivity
  have k3 : 0 ≤ √ε₂ * S := by positivity
  have k4 := mul_le_mul_of_nonneg_left hxS hB
  have k5 : B' * S = S + B * S + √ε₁ * S + √|C₁| * S + √ε₂ * S := by rw [hB']; ring
  have k6 : ε₁ * F + C₁ * ∑ j, ∫ z in {z : ℂ | z.re ∈ Icc α β \ Ioo (q j false) (q j true)},
      ‖wideOperator X.S X.m X.c a z j‖ ^ 2 ≤ (√ε₁ * S + √|C₁| * ‖P y‖) ^ 2 := by
    have k7 := mul_le_mul_of_nonneg_left e3 (abs_nonneg C₁)
    have k8 := mul_le_mul_of_nonneg_right (le_abs_self C₁) (Finset.sum_nonneg fun j _ =>
      integral_nonneg (μ := volume.restrict {z : ℂ | z.re ∈ Icc α β \ Ioo (q j false) (q j true)})
        fun z => sq_nonneg ‖wideOperator X.S X.m X.c a z j‖ : (0 : ℝ) ≤ ∑ j, _)
    have k9 : (√ε₁ * S + √|C₁| * ‖P y‖) ^ 2 =
        (√ε₁ * S) ^ 2 + |C₁| * ‖P y‖ ^ 2 + 2 * (√ε₁ * S) * (√|C₁| * ‖P y‖) := by
      rw [add_sq, mul_pow √|C₁|, Real.sq_sqrt (abs_nonneg C₁)]
      ring
    have k10 : 0 ≤ 2 * (√ε₁ * S) * (√|C₁| * ‖P y‖) := by positivity
    linarith [h9 ε₁ hF0 h8]
  have e4 := h3 (E := √ε₁ * S + √|C₁| * ‖P y‖) (E' := √ε₂ * S) hρ3
    (hS.isNear (hS.mono hst hδ'')) hι hTn hT hV hbV
    (fun t y h h' c hc0 => hb.apply_eq_zero h h' fun j hj =>
      hc0 j (deriv_eq_zero_of_eq_one (hη₂ j).2.1 ((hη₂ j).2.2.1 _ hj))) ha hx hy hx'
    (by rw [← hS', k5]; linarith [norm_nonneg y]) (hχ₂ _ _ (hy.add hx')) (by positivity)
    (by rw [← hS', k5]; linarith [mul_nonneg hB hS0]) (by positivity)
    (by rw [← hS', k5]; linarith [mul_nonneg hB hS0]) (e1.trans k6) (e2.trans (h9 ε₂ hF0 h8))
  rw [h7]
  refine e4.trans ?_
  rw [← hS']
  have hl := norm_nonneg L
  have hn := norm_nonneg (E V)
  have f1 : ε / (2 * (1 + C₂)) * (‖E V‖ + ‖E (pathHessian he u (-1) A' φ V)‖) ≤
      ε / 2 * (‖E V‖ + ‖L‖) := by
    calc _ ≤ ε / (2 * (1 + C₂)) * ((1 + C₂) * (‖E V‖ + ‖L‖)) := by
          gcongr
          linarith [mul_nonneg hC₂ hn]
      _ = _ := by field_simp
  have f2 := mul_le_mul_of_nonneg_right hε₂ (mul_nonneg hS0 hn)
  have f3 := mul_le_mul_of_nonneg_right hs
    (mul_nonneg hS0 (norm_nonneg (E fun t y => b t y • V t y)))
  have f4 := mul_le_mul_of_nonneg_left (hw.trans (le_add_of_nonneg_right hl))
    (by positivity : 0 ≤ 5 * √K * √|C₁| * ‖P y‖)
  linarith [mul_le_mul_of_nonneg_right f1 hS0, mul_nonneg hε.le (mul_nonneg hS0 hl)]

end SeibergWitten.VortexSurface.WideCurve
