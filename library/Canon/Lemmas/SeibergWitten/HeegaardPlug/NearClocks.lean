/-
Means at the places of near clocks.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.RegularDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscCurves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FollowedLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MeanBounds

/-!
# Clocks with small changes

The clocks of a rigid surface are those of its disc, read in a strip that is a little narrower. The
means of exact lines for both clocks are near each other, if the strips are thin enough.

## Main results

* `SeibergWitten.HeegaardPlug.exists_forall_clockPlace_mem`: means at the places of near clocks.
* `SeibergWitten.HeegaardPlug.StripClock.exists_holds_abs_sub_lt`: the clocks of a surface.
* `SeibergWitten.HeegaardPlug.exists_holds_comp_clockPlace_mem`: all clocks of finitely many discs.
-/

open Filter FloerAnalysis.GenericCurves HeegaardFloer Manifold MeasureTheory Metric MonopoleFloer
open FurtherProofs.MonopoleKnot Set Topology Uniformity
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Places

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {c : OpenPartialHomeomorph S ℂ}
  {Q : Type*}

/-- Means at the places of the clocks `k₀` are near those at the places of near clocks. -/
theorem exists_forall_clockPlace_mem (k₀ : Q → Weight × PageFunction c)
    {V : Set (((Weight × PageFunction c) ⊕ Q × ℕ → ℝ) × ((Weight × PageFunction c) ⊕ Q × ℕ → ℝ))}
    (hV : V ∈ 𝓤 ((Weight × PageFunction c) ⊕ Q × ℕ → ℝ)) :
    ∃ V' ∈ 𝓤 (Weight × PageFunction c → ℝ), ∃ N : ℕ, ∃ ν > 0,
      ∀ (k : Q → Weight × PageFunction c) (f f' : Weight × PageFunction c → ℝ), (f, f') ∈ V' →
        (∀ q, ∀ i < N, |f' ((Prod.map Weight.velocity id)^[i] (k q)) -
          f' ((Prod.map Weight.velocity id)^[i] (k₀ q))| < ν) →
        (f ∘ clockPlace k₀, f' ∘ clockPlace k) ∈ V := by
  rw [Pi.uniformity, (HasBasis.iInf' fun j : (Weight × PageFunction c) ⊕ Q × ℕ =>
    Metric.uniformity_basis_dist.comap fun a : (_ → ℝ) × (_ → ℝ) => (a.1 j, a.2 j)).mem_iff] at hV
  obtain ⟨⟨K, r⟩, ⟨hK, hr⟩, hV⟩ := hV
  obtain ⟨ν, hν, hνr⟩ : ∃ ν > 0, ∀ j ∈ K, ν + ν < r j :=
    (eventually_mem_nhdsWithin.and ((eventually_all_finite hK).2 fun j hj => ((continuous_id.add
      continuous_id).tendsto' (0 : ℝ) 0 (add_zero 0)).eventually_lt_const (hr j hj)
        |>.filter_mono nhdsWithin_le_nhds)).exists (f := 𝓝[>] (0 : ℝ))
  obtain ⟨N, hN⟩ := (hK.image (Sum.elim (fun _ => 0) Prod.snd)).bddAbove
  refine ⟨{a | ∀ j ∈ K, dist (a.1 (clockPlace k₀ j)) (a.2 (clockPlace k₀ j)) < ν},
    (eventually_all_finite hK).2 fun j _ => (Pi.uniformContinuous_proj (fun _ => ℝ) _).eventually
      (Metric.dist_mem_uniformity hν), N + 1, ν, hν, fun k f f' hf h => hV (mem_iInter₂.2
        fun j hj => ?_)⟩
  refine LE.le.trans_lt ?_ (hνr j hj)
  obtain j | ⟨q, i⟩ := j
  · exact (hf _ hj).le.trans (le_add_of_nonneg_left hν.le)
  · refine (dist_triangle_right _ _ _).trans (add_le_add (hf _ hj).le ?_)
    exact (h q i (Nat.lt_succ_of_le (hN ⟨_, hj, rfl⟩))).le

end Places

section Uniform

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [R1Space Y]

/-- A function of two variables that vanishes off a compact set is bounded, and its values change
little with the first variable. -/
private theorem exists_bound_and_eventually {Φ : X × Y → ℝ} {x₀ : X} {K : Set Y} (hK : IsCompact K)
    (h : ∀ y, ContinuousAt Φ (x₀, y)) (h0 : ∀ᶠ x in 𝓝 x₀, ∀ y ∉ K, Φ (x, y) = 0) :
    (∃ C, ∀ y, |Φ (x₀, y)| ≤ C) ∧
      ∀ ε > 0, ∀ᶠ x in 𝓝 x₀, ∀ y, |Φ (x, y) - Φ (x₀, y)| < ε := by
  have h1 : Continuous fun y => Φ (x₀, y) := continuous_iff_continuousAt.2 fun y =>
    ContinuousAt.comp (g := Φ) (h y) (Continuous.prodMk_right x₀).continuousAt
  refine ⟨(HasCompactSupport.intro hK h0.self_of_nhds).exists_bound_of_continuous h1,
    fun ε hε => ?_⟩
  have h2 (y : Y) : ∀ᶠ z : X × Y in 𝓝 (x₀, y), |Φ (z.1, z.2) - Φ (x₀, z.2)| < ε :=
    ((h y).sub (h1.comp continuous_snd).continuousAt).abs.tendsto.eventually_lt_const (by simpa)
  filter_upwards [h0, hK.eventually_forall_of_forall_eventually
    (P := fun x y => |Φ (x, y) - Φ (x₀, y)| < ε) fun y _ => h2 y] with x h3 h4 y
  by_cases hy : y ∈ K
  · exact h4 y hy
  · rwa [h3 y hy, h0.self_of_nhds y hy, sub_zero, abs_zero]

end Uniform

/-- The velocities of a weight that is read at another speed. -/
private theorem iterate_velocity_apply {ρ ρ₀ : Weight} {l : ℝ} (h : ∀ t, ρ.1 t = ρ₀.1 (l * t))
    (i : ℕ) (t : ℝ) : (Weight.velocity^[i] ρ).1 t = l ^ i * (Weight.velocity^[i] ρ₀).1 (l * t) := by
  induction i generalizing t with
  | zero => simp [h]
  | succ i hi =>
    simp only [Function.iterate_succ_apply', Weight.velocity, funext hi, deriv_const_mul_field]
    rw [deriv_comp_mul_left l (Weight.velocity^[i] ρ₀).1, smul_eq_mul]
    ring

section Linear

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M] {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}

/-- The means of a solution are additive: places that are near each other have near means. -/
private theorem abs_pageMeans_sub_le {d : M → Fin 3 → ℝ} (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d)
    (hd1 : ∀ x, d x ⬝ᵥ d x = 1) {f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) {z : ℝ → MonopoleFloer.Field M}
    (hz : IsSmoothFamily z) {I : Set ℝ} (hI : IsClosed I) {K : Set (S × ℝ)} (hK : IsClosed K)
    {C : ℝ} (h : ∀ (i : Weight × PageFunction c) (α β : ℝ), tsupport i.1.1 ⊆ I →
      tsupport i.2.1 ⊆ K → (∀ t, |i.1.1 t| ≤ α) → (∀ p, |i.2.1 p| ≤ β) →
        |F.pageMeans hf (fun x => ∑ k, d x k • f k x) z i| ≤ C * (α * β))
    {i j : Weight × PageFunction c} (hi : ∀ t ∉ I, i.1.1 t = 0 ∧ j.1.1 t = 0)
    (hj : ∀ p ∉ K, i.2.1 p = 0 ∧ j.2.1 p = 0) {α β ε : ℝ} (hα : ∀ t, |j.1.1 t| ≤ α)
    (hβ : ∀ p, |i.2.1 p| ≤ β) (h1 : ∀ t, |i.1.1 t - j.1.1 t| ≤ ε)
    (h2 : ∀ p, |i.2.1 p - j.2.1 p| ≤ ε) :
    |F.pageMeans hf (fun x => ∑ k, d x k • f k x) z i -
      F.pageMeans hf (fun x => ∑ k, d x k • f k x) z j| ≤ C * (ε * β) + C * (α * ε) := by
  have := isFiniteMeasure_frameVolume hf
  have hdir : direction hf (fun x => ∑ k, d x k • f k x) = d := funext fun x =>
    direction_sum_smul hf (by simpa only [dotProduct, ← sq] using hd1 x)
  have hc (h : PageFunction c) : Continuous fun p : ℝ × M => F.pageField h p.2 ⬝ᵥ
      starCurvature hf (fun x => ∑ k, d x k • f k x) (z p.1).1 p.2 :=
    (((F.contMDiff_indicator h).continuous.smul F.contMDiff.continuous).comp
      continuous_snd).dotProduct (continuous_pi fun k =>
        (contMDiff_starCurvature_family hf (hdir.symm ▸ hd) hz k).continuous)
  let m (t : ℝ) (h : PageFunction c) : ℝ := ∫ y, F.pageField h y ⬝ᵥ
    starCurvature hf (fun x => ∑ k, d x k • f k x) (z t).1 y ∂frameVolume f
  have hm (h : PageFunction c) : Continuous fun t => m t h := by
    simpa using continuous_parametric_integral_of_continuous (μ := frameVolume f) (hc h)
      isCompact_univ
  have hmi (ρ : Weight) (h : PageFunction c) : Integrable fun t => ρ.1 t * m t h :=
    (ρ.2.1.continuous.mul (hm h)).integrable_of_hasCompactSupport ρ.2.2.mul_right
  let ρ : Weight := ⟨i.1.1 - j.1.1, i.1.2.1.sub j.1.2.1, i.1.2.2.sub j.1.2.2⟩
  let η : PageFunction c := ⟨i.2.1 - j.2.1, i.2.2.1.sub j.2.2.1, i.2.2.2.1.sub j.2.2.2.1,
    (tsupport_sub _ _).trans (union_subset i.2.2.2.2 j.2.2.2.2)⟩
  have hη (t : ℝ) : m t η = m t i.2 - m t j.2 := by
    have h3 (h : PageFunction c) : Integrable (fun y => F.pageField h y ⬝ᵥ
        starCurvature hf (fun x => ∑ k, d x k • f k x) (z t).1 y) (frameVolume f) :=
      ((hc h).comp (Continuous.prodMk_right t)).integrable_of_hasCompactSupport (.of_compactSpace _)
    refine Eq.trans (integral_congr_ae (.of_forall fun y => ?_)) (integral_sub (h3 i.2) (h3 j.2))
    have h4 : F.pageField η y = F.pageField i.2 y - F.pageField j.2 y := by
      rw [PlugField.pageField, PlugField.pageField, PlugField.pageField, ← sub_smul]
      exact congrArg (· • F.field y) (congrFun (indicator_sub' _ _ _) y)
    exact (congrArg (· ⬝ᵥ _) h4).trans (sub_dotProduct _ _ _)
  have h3 : F.pageMeans hf (fun x => ∑ k, d x k • f k x) z i -
      F.pageMeans hf (fun x => ∑ k, d x k • f k x) z j =
      F.pageMeans hf (fun x => ∑ k, d x k • f k x) z (ρ, i.2) +
        F.pageMeans hf (fun x => ∑ k, d x k • f k x) z (j.1, η) := by
    change (∫ t, i.1.1 t * m t i.2) - ∫ t, j.1.1 t * m t j.2 =
      (∫ t, ρ.1 t * m t i.2) + ∫ t, j.1.1 t * m t η
    rw [← integral_sub (hmi _ _) (hmi _ _), ← integral_add (hmi _ _) (hmi _ _)]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [hη, ρ, Pi.sub_apply]
    ring
  rw [h3]
  refine (abs_add_le _ _).trans
    (add_le_add (h (ρ, i.2) ε β ?_ ?_ h1 hβ) (h (j.1, η) α ε ?_ ?_ hα h2))
  · exact closure_minimal (fun t ht => by_contra fun h => ht (by simp [ρ, hi t h])) hI
  · exact closure_minimal (fun p hp => by_contra fun h => hp (hj p h).1) hK
  · exact closure_minimal (fun t ht => by_contra fun h => ht (hi t h).2) hI
  · exact closure_minimal (fun p hp => by_contra fun h => hp (by simp [η, hj p h])) hK

end Linear

section Clocks

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [CompactSpace S] [ConnectedSpace S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L w δ₀ : ℝ} [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [CompactSpace M] {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ}

/-- **The means for the clock of a surface** are near those for the clock of the disc. -/
theorem StripClock.exists_holds_abs_sub_lt (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hA : IsAligning F w A P ν ε δ δ₀) {d : M → Fin 3 → ℝ}
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1) {ε₁ : ℝ}
    (hε : (F 0).IsFine ε₁) {q : ℂ → SymmetricProductSpace S g}
    (H : StripClock q (c.symm '' closedBall 0 1)) {k₀ : Weight × PageFunction c}
    (hk : ∀ t, k₀.1.1 t = H.im (-t))
    (hk' : ∀ p, k₀.2.1 p = -(H.re (2 - p.2) * H.weight p.1)) (i : ℕ) {ν₀ : ℝ} (hν : 0 < ν₀)
    (D₀ : ℝ) :
    HoldsForFineFields F w A P ν ε δ fun {n _ _ μ _} _ _ => ∀ k : Weight × PageFunction c,
      (∀ t, k.1.1 t = H.im (-t / (1 - 2 * ε n + 2 * μ))) →
      (∀ p s, k.2.1 (p, s) = -((1 - 2 * ε n + 2 * μ)⁻¹ ^ 2) *
        H.re ((2 - s - ε n + μ) / (1 - 2 * ε n + 2 * μ)) * H.weight p) →
      ∀ (f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
        (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (κ : ℝ), ∀ᶠ r in atTop,
        ∀ v, (F n).IsMotion (A n) f κ v → ∀ z,
          IsFlowOn hf (fun x => ∑ k, d x k • f k x) (fun t _ => (r • v t, 0)) univ z →
          (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm f 0 (timeDeriv 1 z t) ^ 2 ≤ D₀ * r) →
          ∀ y ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)), ∀ m : ℕ, m < T →
            (∀ᶠ t in atBot, z t ∈ (F n).labelSet d ε₁ r y m) →
              let T := (F n).pageMeans hf (fun x => ∑ k, d x k • f k x) z
              |T ((Prod.map Weight.velocity id)^[i] k) -
                T ((Prod.map Weight.velocity id)^[i] k₀)| < ν₀ := by
  have hH := H.isStripClock
  -- the supports
  let G := Weight.velocity^[i] (⟨H.im, hH.contDiff_im, hH.hasCompactSupport⟩ : Weight)
  obtain ⟨R, hR⟩ := G.2.2.isCompact.isBounded.subset_closedBall 0
  obtain ⟨s, hs, hsre⟩ := (isCompact_of_isClosed_isBounded (isClosed_tsupport H.re)
    ((isBounded_Ioo 0 1).subset hH.tsupport_subset)).exists_cthickening_subset_open isOpen_Ioo
      hH.tsupport_subset
  have hsre (x : ℝ) (hx : H.re x ≠ 0) : s < x ∧ x < 1 - s := by
    have h1 := hsre (mem_cthickening_of_dist_le (x - s) x s _ (subset_tsupport _ hx)
      (by simp [abs_of_pos hs]))
    have h2 := hsre (mem_cthickening_of_dist_le (x + s) x s _ (subset_tsupport _ hx)
      (by simp [abs_of_pos hs]))
    exact ⟨by linarith [h1.1], by linarith [h2.2]⟩
  let K : Set (S × ℝ) := tsupport H.weight ×ˢ Icc (1 + s / 2) (2 - s / 2)
  have hK : IsCompact K := (isClosed_tsupport _).isCompact.prod isCompact_Icc
  have hKc : K ⊆ (c.symm '' closedBall 0 1)ᶜ ×ˢ Ioo 1 2 := prod_mono
    (fun x hx => (H.tsupport_subset_diff hx).2) fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨C, hC⟩ :=
    exists_forall_abs_pageMeans_le hD hF hA.toIsShrinking hd hd1 hε hK hKc (2 * R) D₀
  -- the clocks depend continuously on the width of the strip
  let l (x : ℝ × ℝ) : ℝ := 1 - 2 * x.1 + 2 * x.2
  have hl : Continuous l := by fun_prop
  have hl0 : l 0 = 1 := by simp [l]
  let Φ (p : (ℝ × ℝ) × ℝ) : ℝ := (-(l p.1)⁻¹) ^ i * G.1 (-(l p.1)⁻¹ * p.2)
  let Ψ (p : (ℝ × ℝ) × S × ℝ) : ℝ :=
    -((l p.1)⁻¹ ^ 2) * H.re ((2 - p.2.2 - p.1.1 + p.1.2) / l p.1) * H.weight p.2.1
  have hΦ (t : ℝ) : ContinuousAt Φ (0, t) := by
    have h1 : ContinuousAt (fun p : (ℝ × ℝ) × ℝ => -(l p.1)⁻¹) (0, t) :=
      ((hl.comp continuous_fst).continuousAt.inv₀ (by simp [hl0])).neg
    exact (h1.pow i).mul (G.2.1.continuous.continuousAt.comp (h1.mul continuousAt_snd))
  have hΨ (p : S × ℝ) : ContinuousAt Ψ (0, p) := by
    have h1 : ContinuousAt (fun p : (ℝ × ℝ) × S × ℝ => l p.1) (0, p) :=
      (hl.comp continuous_fst).continuousAt
    have h2 : l ((0 : ℝ × ℝ), p).1 ≠ 0 := by simp [hl0]
    have h3 : ContinuousAt (fun p : (ℝ × ℝ) × S × ℝ => 2 - p.2.2 - p.1.1 + p.1.2) (0, p) := by
      fun_prop
    exact (((h1.inv₀ h2).pow 2).neg.mul
      (hH.contDiff_re.continuous.continuousAt.comp (h3.div h1 h2))).mul
        (H.contMDiff_weight.continuous.comp (continuous_fst.comp continuous_snd)).continuousAt
  have hnear : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), 0 < l x ∧ l x < 2 ∧ |x.2 - x.1| < s / 2 := by
    refine (hl.continuousAt.eventually_const_lt (by simp [hl0])).and
      ((hl.continuousAt.eventually_lt_const (by simp [hl0])).and ?_)
    exact (Continuous.tendsto' (by fun_prop) (0 : ℝ × ℝ) 0 (by simp)).eventually_lt_const
      (half_pos hs)
  have hΦ0 : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), ∀ t ∉ Icc (-(2 * R)) (2 * R), Φ (x, t) = 0 := by
    filter_upwards [hnear] with x hx t ht
    refine mul_eq_zero_of_right _ (by_contra fun h => ht (abs_le.1 ?_))
    have h1 := mem_closedBall_zero_iff.1 (hR (subset_tsupport _ h))
    rw [norm_mul, norm_neg, norm_inv, Real.norm_of_nonneg hx.1.le, inv_mul_le_iff₀ hx.1] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hx.2.1.le
      (nonneg_of_mul_nonneg_right ((norm_nonneg t).trans h1) hx.1))
  have hΨ0 : ∀ᶠ x in 𝓝 (0 : ℝ × ℝ), ∀ p ∉ K, Ψ (x, p) = 0 := by
    filter_upwards [hnear] with x hx p hp
    by_contra h
    obtain ⟨h1, h2⟩ := hsre _ (right_ne_zero_of_mul (left_ne_zero_of_mul h))
    have h5 : 0 < 1 - 2 * s := by linarith
    rw [lt_div_iff₀ hx.1] at h1
    rw [div_lt_iff₀ hx.1] at h2
    obtain ⟨h3, h4⟩ := abs_lt.1 hx.2.2
    have h6 := mul_lt_mul_of_pos_right h3 h5
    have h7 := mul_lt_mul_of_pos_right h4 h5
    have h8 := mul_pos hs hs
    simp only [l] at h1 h2
    exact hp ⟨subset_tsupport _ (right_ne_zero_of_mul h), by linarith, by linarith⟩
  obtain ⟨⟨α, hα⟩, hΦ1⟩ := exists_bound_and_eventually isCompact_Icc hΦ hΦ0
  obtain ⟨⟨β, hβ⟩, hΨ1⟩ := exists_bound_and_eventually hK hΨ hΨ0
  obtain ⟨e, he, he1, he0⟩ : ∃ e, C * (e * (β + 1)) + C * (α * e) < ν₀ ∧ e < 1 ∧ 0 < e :=
    (((Continuous.tendsto' (f := fun e => C * (e * (β + 1)) + C * (α * e)) (by fun_prop) 0 0
      (by simp)).eventually_lt_const hν |>.filter_mono nhdsWithin_le_nhds).and
        (((eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds).and
          self_mem_nhdsWithin)).exists (f := 𝓝[>] (0 : ℝ))
  have key := (hΦ1 e he0).and ((hΨ1 e he0).and (hΦ0.and hΨ0))
  refine .of_isFlat ⟨0, 0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ => ?_⟩
  filter_upwards [hC, hA.tendsto.eventually key.curry_nhds] with n hn h1
  refine .of_forall fun _ _ _ _ => .of_forall fun _ => .of_forall fun _ => ?_
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds] with μ h1 N _ k hk1 hk2 f hf κ
  filter_upwards [hn f hf κ] with r hr v hv z hz hzD y hy m hm hzy
  obtain ⟨h1, h2, h3, h4⟩ := h1
  have hi (k : Weight × PageFunction c) :
      (Prod.map Weight.velocity id)^[i] k = (Weight.velocity^[i] k.1, k.2) := by
    rw [Prod.map_iterate, Function.iterate_id]
    rfl
  have hk3 : (Weight.velocity^[i] k.1).1 = fun t => Φ ((ε n, μ), t) :=
    funext <| iterate_velocity_apply (ρ₀ := ⟨H.im, hH.contDiff_im, hH.hasCompactSupport⟩)
      (l := -(l (ε n, μ))⁻¹) (fun t => (hk1 t).trans (congrArg H.im (by simp only [l]; ring))) i
  have hk4 : (Weight.velocity^[i] k₀.1).1 = fun t => Φ (0, t) :=
    funext <| iterate_velocity_apply (ρ₀ := ⟨H.im, hH.contDiff_im, hH.hasCompactSupport⟩)
      (l := -(l 0)⁻¹) (fun t => (hk t).trans (congrArg H.im (by simp [hl0]))) i
  have hk5 : k.2.1 = fun p => Ψ ((ε n, μ), p) := funext fun p => hk2 p.1 p.2
  have hk6 : k₀.2.1 = fun p => Ψ (0, p) := funext fun p => (hk' p).trans (by simp [Ψ, hl0])
  simp only [hi]
  refine (abs_pageMeans_sub_le hd hd1 hf hz.1 isClosed_Icc hK.isClosed
    (hr v hv z hz hzD y hy m hm hzy) (ε := e) (α := α) (β := β + 1) ?_ ?_ ?_ ?_ ?_ ?_).trans_lt he
  · exact fun t ht =>
      ⟨(congrFun hk3 t).trans (h3 t ht), (congrFun hk4 t).trans (hΦ0.self_of_nhds t ht)⟩
  · exact fun p hp =>
      ⟨(congrFun hk5 p).trans (h4 p hp), (congrFun hk6 p).trans (hΨ0.self_of_nhds p hp)⟩
  · exact fun t => hk4 ▸ hα t
  · exact fun p => by
      have h5 := abs_add_le (Ψ ((ε n, μ), p) - Ψ (0, p)) (Ψ (0, p))
      rw [sub_add_cancel] at h5
      rw [hk5]
      linarith [h2 p, hβ p]
  · exact fun t => by rw [hk3, hk4]; exact (h1 t).le
  · exact fun p => by rw [hk5, hk6]; exact (h2 p).le

/-- **Lines near a disc** are near it for the clocks of its surface, too. -/
theorem exists_holds_comp_clockPlace_mem (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hA : IsAligning F w A P ν ε δ δ₀) {d : M → Fin 3 → ℝ}
    (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1) {Q : Type*} [Finite Q]
    {q : Q → ℂ → SymmetricProductSpace S g} (H : ∀ i, StripClock (q i) (c.symm '' closedBall 0 1))
    {k₀ : Q → Weight × PageFunction c} (hk : ∀ i t, (k₀ i).1.1 t = (H i).im (-t))
    (hk' : ∀ i p, (k₀ i).2.1 p = -((H i).re (2 - p.2) * (H i).weight p.1))
    {V : Set (((Weight × PageFunction c) ⊕ Q × ℕ → ℝ) × ((Weight × PageFunction c) ⊕ Q × ℕ → ℝ))}
    (hV : V ∈ 𝓤 ((Weight × PageFunction c) ⊕ Q × ℕ → ℝ)) :
    ∃ V₁ ∈ 𝓤 (Weight × PageFunction c → ℝ), ∀ {ε₁ : ℝ}, (F 0).IsFine ε₁ → ∀ D₀ : ℝ,
      HoldsForFineFields F w A P ν ε δ fun {n _ _ μ _} _ _ => ∀ k : Q → Weight × PageFunction c,
        (∀ i, (∀ t, (k i).1.1 t = (H i).im (-t / (1 - 2 * ε n + 2 * μ))) ∧
          ∀ p s, (k i).2.1 (p, s) = -((1 - 2 * ε n + 2 * μ)⁻¹ ^ 2) *
            (H i).re ((2 - s - ε n + μ) / (1 - 2 * ε n + 2 * μ)) * (H i).weight p) →
        ∀ (f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
          (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (κ : ℝ), ∀ᶠ r in atTop,
          ∀ v, (F n).IsMotion (A n) f κ v → ∀ z,
            IsFlowOn hf (fun x => ∑ k, d x k • f k x) (fun t _ => (r • v t, 0)) univ z →
            (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm f 0 (timeDeriv 1 z t) ^ 2 ≤ D₀ * r) →
            ∀ y ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)), ∀ m : ℕ, m < T →
              (∀ᶠ t in atBot, z t ∈ (F n).labelSet d ε₁ r y m) →
              let T σ := (F n).pageMeans hf (fun x => ∑ k, d x k • f k x) fun t => z (t + σ)
              ∀ e σ, (e, T σ) ∈ V₁ → (e ∘ clockPlace k₀, T σ ∘ clockPlace k) ∈ V := by
  obtain ⟨V₁, hV₁, N, ν₁, hν₁, h⟩ := exists_forall_clockPlace_mem k₀ hV
  refine ⟨V₁, hV₁, fun {ε₁} hε D₀ => (HoldsForFineFields.finite_forall fun i : Q × Fin N =>
    StripClock.exists_holds_abs_sub_lt hD hF hA hd hd1 hε (H i.1) (hk i.1) (hk' i.1) i.2 hν₁
      D₀).mono fun {n _ _ μ _} _ _ _ h1 k hk1 f hf κ => ?_⟩
  filter_upwards [eventually_all.2 fun i : Q × Fin N => h1 i (k i.1) (hk1 i.1).1 (hk1 i.1).2 f hf κ]
    with r h1 v hv z hz hE y hy m hm hl T e σ he
  refine h k _ _ he fun i j hj => h1 (i, ⟨j, hj⟩) _ (hv.shift σ) _ (hz.shift σ)
    (fun a b hab => ?_) y hy m hm
      ((tendsto_atBot_add_const_right _ _ tendsto_id).eventually hl)
  simp only [timeDeriv_shift]
  rw [intervalIntegral.integral_comp_add_right fun t => fieldNorm f 0 (timeDeriv 1 z t) ^ 2]
  exact hE _ _ (add_le_add_left hab _)

end Clocks

end SeibergWitten.HeegaardPlug
