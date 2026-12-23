/-
Slow variations near a holomorphic curve and the modes of the first type.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartMode
import Canon.Lemmas.SeibergWitten.VortexSurface.CoverDerivative
import Canon.Lemmas.SeibergWitten.VortexSurface.LineConstants
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeMap

/-!
# Slow variations near modes of the first type

Near a holomorphic curve the linearised Seiberg-Witten equations bound the distance of a slow
variation from the translations of the vortices by a normal field of the curve. On the normal discs
of a chart this is a theorem of `VortexSurface.ChartMode`. There the normal field only depends on
the disc and on the constant that gives the unit section. So the normal fields of finitely many
constants give one for the whole curve, whose derivatives do not depend on the charts.

## Main result

* `SeibergWitten.VortexSurface.exists_norm_sub_mode_le_of_slow`: the nearest mode.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v m : ℝ → Y → Fin 3 → ℝ} {κ d r K : ℝ} {g : ℂ → ℝ}
  {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

omit [T2Space Y] in
include he in
/-- Test fields give continuous integrable densities. -/
private theorem integrable_density (hσ : Continuous fun p : ℝ × Y => σ p.1 p.2)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => m p.1 p.2)
    {V : ℝ → Y → SpinorPair} (hV : IsTestField Ω V) :
    Continuous (fun p : ℝ × Y => ‖V p.1 p.2‖ ^ 2 + ∑ i, ‖planeDeriv e v m V i p.1 p.2‖ ^ 2 +
      ∑ i, ‖‖σ p.1 p.2‖ • pathDeriv e V p.1 p.2 (unit i)‖ ^ 2) ∧
    Integrable (fun p : ℝ × Y => ‖V p.1 p.2‖ ^ 2 + ∑ i, ‖planeDeriv e v m V i p.1 p.2‖ ^ 2 +
      ∑ i, ‖‖σ p.1 p.2‖ • pathDeriv e V p.1 p.2 (unit i)‖ ^ 2) (volume.prod (frameVolume e)) ∧
    ∫ p : ℝ × Y, (‖V p.1 p.2‖ ^ 2 + ∑ i, ‖planeDeriv e v m V i p.1 p.2‖ ^ 2 +
      ∑ i, ‖‖σ p.1 p.2‖ • pathDeriv e V p.1 p.2 (unit i)‖ ^ 2) ∂(volume.prod (frameVolume e)) =
        pathMean e V ^ 2 + ∑ i, pathMean e (planeDeriv e v m V i) ^ 2 +
          ∑ i, pathMean e (fun t y => ‖σ t y‖ • pathDeriv e V t y (unit i)) ^ 2 := by
  have hi {f : ℝ → Y → SpinorPair} (hf : IsCompactPath f) :
      Integrable (fun p : ℝ × Y => ‖f p.1 p.2‖ ^ 2) (volume.prod (frameVolume e)) :=
    (hf.memLp he 2).integrable_norm_pow two_ne_zero
  have q1 := hV.isCompactPath
  have q2 (k : Fin 4) := (hV.planeDeriv he hv hm k).isCompactPath
  have q3 (k : Fin 4) : IsCompactPath fun t y => ‖σ t y‖ • pathDeriv e V t y (unit k) :=
    (hV.pathDeriv he (unit k)).isCompactPath.of_eq_zero
      (hσ.norm.smul (hV.pathDeriv he (unit k)).1.continuous) fun t y h => by rw [h, smul_zero]
  have i2 := integrable_finsetSum Finset.univ fun k _ => hi (q2 k)
  have i3 := integrable_finsetSum Finset.univ fun k _ => hi (q3 k)
  have i4 : Integrable (fun p : ℝ × Y => ‖V p.1 p.2‖ ^ 2 +
      ∑ i, ‖planeDeriv e v m V i p.1 p.2‖ ^ 2) (volume.prod (frameVolume e)) := (hi q1).add i2
  refine ⟨((q1.1.norm.pow 2).add (continuous_finsetSum Finset.univ fun k _ =>
    (q2 k).1.norm.pow 2)).add (continuous_finsetSum Finset.univ fun k _ => (q3 k).1.norm.pow 2),
      i4.add i3, ?_⟩
  rw [integral_add i4 i3, integral_add (hi q1) i2, integral_finsetSum _ fun k _ => hi (q2 k),
    integral_finsetSum _ fun k _ => hi (q3 k)]
  simp only [pathMean_sq]

omit [T2Space Y] [CompactSpace Y] in
/-- The sum of the bounds. -/
private theorem curveMeanOne_le (hd : 0 < d) {η : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair} {C D : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (h : pathMean e (spread σ d foot η) ≤ C * pathMean e V)
    (h' : ∀ k, pathMean e (spread σ d foot fun t y =>
      pathDeriv e (fun s z => η (foot (s, z)).1 (foot (s, z)).2) t y (unit k)) ^ 2 ≤
        D * (pathMean e V ^ 2 + (pathMean e V ^ 2 + ∑ i, pathMean e (planeDeriv e v m V i) ^ 2 +
          ∑ i, pathMean e (fun t y => ‖σ t y‖ • pathDeriv e V t y (unit i)) ^ 2))) :
    curveMeanOne e σ d foot η ≤ (C + 4 * √(2 * D)) / d *
      (pathMean e V + (∑ i, pathMean e (planeDeriv e v m V i)) +
        ∑ i, pathMean e fun t y => ‖σ t y‖ • pathDeriv e V t y (unit i)) := by
  have hx : 0 ≤ pathMean e V := pathMean_nonneg _
  have hy : 0 ≤ ∑ i, pathMean e fun t y => ‖σ t y‖ • pathDeriv e V t y (unit i) :=
    Finset.sum_nonneg fun i _ => pathMean_nonneg _
  have hz : 0 ≤ ∑ i, pathMean e (planeDeriv e v m V i) :=
    Finset.sum_nonneg fun i _ => pathMean_nonneg _
  have h1 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun i => pathMean e (planeDeriv e v m V i)) fun i _ => pathMean_nonneg _
  have h2 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun i => pathMean e fun t y => ‖σ t y‖ • pathDeriv e V t y (unit i))
      fun i _ => pathMean_nonneg _
  have h3 : curveMeanOne e σ d foot η = (pathMean e (spread σ d foot η) +
      ∑ k, pathMean e (spread σ d foot fun t y =>
        pathDeriv e (fun s z => η (foot (s, z)).1 (foot (s, z)).2) t y (unit k))) / d := by
    simp only [curveMeanOne, curveMean, ← Finset.sum_div, add_div]
  rw [h3]
  generalize pathMean e V = x at *
  generalize ∑ i, pathMean e (planeDeriv e v m V i) = z at *
  generalize ∑ i, pathMean e (fun t y => ‖σ t y‖ • pathDeriv e V t y (unit i)) = y at *
  generalize ∑ i, pathMean e (planeDeriv e v m V i) ^ 2 = z' at *
  generalize ∑ i, pathMean e (fun t y => ‖σ t y‖ • pathDeriv e V t y (unit i)) ^ 2 = y' at *
  have h4 : D * (x ^ 2 + (x ^ 2 + z' + y')) ≤ (√(2 * D) * (x + z + y)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm 2 D, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hD
    nlinarith [mul_nonneg hx hz, mul_nonneg hx hy, mul_nonneg hy hz]
  have h5 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
    le_of_sq_le_sq ((h' k).trans h4) (by positivity)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
  push_cast at h5
  have h6 : C * x ≤ C * (x + z + y) := mul_le_mul_of_nonneg_left (by linarith) hC
  rw [div_mul_eq_mul_div, add_mul, mul_assoc 4]
  exact div_le_div_of_nonneg_right (add_le_add (h.trans h6) h5) hd.le

/-- **The nearest mode of the first type.** Near a holomorphic curve the linearised Seiberg-Witten
equations bound the distance of a slow variation from the translations of the vortices by a normal
field of the curve. -/
theorem exists_norm_sub_mode_le_of_slow
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
    (hg : IsProfile κ g) (hκ : 0 < κ)
    (hd : IsRetraction e σ d foot R) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C *
      (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
    (hΩ : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q → p ∈ Ω → q ∈ Ω)
    {d₁ : ℝ} (hd₁ : 0 < d₁) (hd₁d : d₁ ≤ d)
    (hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => m p.1 p.2)
    (hml : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e m l t y‖ ≤ C)
    (hm1 : ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d₁ → m t y ⬝ᵥ m t y = 1)
    (hm2 : ∃ C, ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d₁ → ∀ w : ℍ[ℝ],
      imQ (v t y) * w = w * imQ (direction he u y) →
        ‖normalVector e σ t y w * imQ (m t y) - imQ (v t y) * normalVector e σ t y w‖ ≤
          C * ‖σ t y‖ * ‖w‖) :
    ∃ C ρ₀ d₂ : ℝ, 0 < d₂ ∧ d₂ ≤ d₁ ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ V : ℝ → Y → SpinorPair,
      IsTestField (Ω ∩ {p | ‖σ p.1 p.2‖ < d₂}) V →
      (∀ t y, slowPart (v t y) (m t y) (direction he u y) (V t y) = V t y) →
      ∃ η : ℝ → Y → ℍ[ℝ], IsTestField univ η ∧ IsTestField Ω (spread σ d foot η) ∧
        (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) ∧
        ρ * pathMean e (fun t y =>
            V t y - mode v e κ g ρ σ (normalField he u v σ d foot η) t y) ≤
          C * (pathMean e (pathHessian he u 1 (vortexForm he u v g ρ P σ)
              (vortexSpinor κ g ρ σ B) V) +
            (∑ i, pathMean e fun t y => ‖σ t y‖ • pathDeriv e V t y (unit i)) +
            ρ * pathMean e (fun t y => ‖σ t y‖ • V t y) + pathMean e V) ∧
        curveMeanOne e σ d foot η ≤ C * (pathMean e V + (∑ i, pathMean e (planeDeriv e v m V i)) +
          ∑ i, pathMean e fun t y => ‖σ t y‖ • pathDeriv e V t y (unit i)) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hd0 := hd.pos
  have hσc := hσ.contMDiff.continuous
  obtain ⟨C₀, hC₀, h0⟩ := exists_norm_le_discMap hc
  obtain ⟨r, K, hr, hrd₁, hK, hchart⟩ := exists_isDiscChart hn hn1 hv hv1 (hd.mono hd₁ hd₁d) hC₀
    (fun p hp => h0 p (hp.trans_le hd₁d)) hvl hσ
  have hrd := hrd₁.trans hd₁d
  obtain ⟨s, hs, hsr, hsd⟩ : ∃ s, 0 < s ∧ s < r ∧ s ≤ d / 3 :=
    ⟨min (r / 2) (d / 3), by positivity, (min_le_left _ _).trans_lt (by linarith), min_le_right _ _⟩
  obtain ⟨C₁, ρ₁, hC₁, h1⟩ := exists_mode_chart hu hu0 hv hvl hv1 hσ hg hκ hd hc hΩ hm hml hm1 hm2
    hK hrd hrd₁ hs hsr
  obtain ⟨n, c, γ, hc1, hγ, hγ0, hγ1, hγc⟩ := exists_lineConstants hn hn1 ⟨hv, hvl⟩ hv1
  obtain ⟨C₂, hC₂, h2⟩ := exists_modeMap_alphaPart hg hκ hn hn1 hv hv1 hσ hs
  obtain ⟨C₃, hC₃, h3⟩ := exists_pathMean_sub_le_of_isDiscCover (K := K) hn hn1 hv hvl hv1 hσ hd hc
    hΩ hrd hs hsr hsd hC₂ hC₁
  obtain ⟨C₄, hC₄, h4⟩ := exists_pathMean_deriv_sq_le hn hn1 hv hvl hv1 hσ hd hc hΩ hrd hs hsr hsd
    hγ hγ0 hγ1
  refine ⟨C₃ + (C₃ + 4 * √(2 * (C₄ * C₁))) / d, max 1 ρ₁, s, hs, hsr.le.trans hrd₁,
    fun ρ hρ V hV hVs => ?_⟩
  have hρ0 : 0 < ρ := zero_lt_one.trans_le ((le_max_left _ _).trans hρ)
  obtain ⟨T, hT, hTm, hTs⟩ := h2 ρ hρ0
  obtain ⟨G, hG, hGW⟩ := h1 ρ ((le_max_right _ _).trans hρ) V hV hVs
  obtain ⟨hA, hφ⟩ := contMDiff_vortexForm_vortexSpinor (κ := κ) hg hρ0 hn hn1 hv hv1 hσ.contMDiff
    hσ.contMDiff_form hσ.contMDiff_spinor hσ.imQ_mul
  have hL := IsTestField.pathHessian (he := he) hu hu0 hA hφ hV 1
  -- the part of the curve
  set Z : Set (ℝ × Y) := foot '' tsupport fun p : ℝ × Y => V p.1 p.2
  obtain ⟨hZ, hZ0⟩ : IsCompact Z ∧ ∀ p ∈ Z, p ∈ Ω ∧ σ p.1 p.2 = 0 :=
    hV.isCompact_foot hd hΩ (hsr.le.trans hrd)
  -- charts for every constant
  have hcl (a : Fin n) : IsClosed {p : ℝ × Y |
      ‖alphaPart (v p.1 p.2) (direction he u p.2) (c a) - c a‖ ≤ 1 / 5} :=
    isClosed_le ((((contMDiff_alphaMap (he := he) hn hv).clm_apply
      (contMDiff_const (c := c a))).continuous).sub continuous_const).norm continuous_const
  choose t A O S Φ β hβ hβ1 using fun a => exists_isDiscCover hn1 hv1 hσ hd hrd hr
    (hZ.inter_right (hcl a)) (fun p hp => hZ0 p hp.1) (fun _ => c a) fun q hq =>
      hchart q (hZ0 q hq.1).1 (hZ0 q hq.1).2 (c a) (hc1 a) (lt_of_le_of_lt hq.2 (by norm_num))
  choose W hWG hW hWb using fun a i => hGW ((hβ a).isDiscChart i)
  have hcov := IsDiscCover.sigma hβ (θ := fun a p => γ a p.1 p.2) (fun a => (hγ a).contMDiff)
    (fun a p => hγ0 a _ _) fun p => (hγ1 _ _).le
  have hsum (p : ℝ × Y) (hp : p ∈ Z) : ∑ i : Σ a, t a, γ i.1 p.1 p.2 * β i.1 i.2 p = 1 := by
    refine (Fintype.sum_sigma _).trans ((Finset.sum_congr rfl fun a _ => ?_).trans (hγ1 p.1 p.2))
    refine (Finset.mul_sum Finset.univ (fun i => β a i p) (γ a p.1 p.2)).symm.trans ?_
    by_cases h5 : γ a p.1 p.2 = 0
    · rw [h5, zero_mul]
    · rw [hβ1 a p ⟨hp, hγc a _ _ h5⟩, mul_one]
  obtain ⟨h5, h6, h7⟩ := h3 hcov (T := T) (W := fun i => W i.1 i.2) hρ0.le hV hL.isCompactPath
    hsum hT hTs (fun i => hW i.1 i.2) fun i b hb => ⟨(hWb i.1 i.2 b hb).2.1, by
      have h5 := (hWb i.1 i.2 b hb).2.2.2
      simp only [hTm fun _ _ => W i.1 i.2 b] at h5
      exact h5⟩
  set w : ℝ → Y → ℍ[ℝ] := fun t' y => ∑ i : Σ a, t a, (γ i.1 t' y * β i.1 i.2 (t', y)) •
    W i.1 i.2 (A i.1 i.2 t' y)
  have hw : IsTestField univ w := hcov.isTestField_sum fun i => hW i.1 i.2
  have hβO (a : Fin n) (i : t a) {q : ℝ × Y} (hq : β a i q ≠ 0) : q ∈ O a i :=
    ((hβ a).tsupport_subset i (subset_tsupport _ hq)).1
  have hΦ (a : Fin n) (i : t a) {q : ℝ × Y} (h0 : σ q.1 q.2 = 0) (hq : q ∈ O a i) :
      A a i q.1 q.2 ∈ S a i ∧ Φ a i (A a i q.1 q.2, 0) = q :=
    ((hβ a).isDiscChart i).chart_eq hn1 hv1 hσ hd hrd hr hq h0
  -- the normal field
  set η : ℝ → Y → ℍ[ℝ] := fun t' y => alphaPart (v t' y) (direction he u y) (w t' y)
  have hη0 (q : ℝ × Y) (h0 : σ q.1 q.2 = 0) : η q.1 q.2 = w q.1 q.2 := by
    refine (isProj_alphaMap (hv1 _ _) (hn1 _)).map_id _ (Submodule.sum_mem _ fun i _ => ?_)
    by_cases h8 : β i.1 i.2 q = 0
    · rw [show β i.1 i.2 (q.1, q.2) = 0 from h8, mul_zero, zero_smul]
      exact Submodule.zero_mem _
    · obtain ⟨h9, h10⟩ := hΦ i.1 i.2 h0 (hβO i.1 i.2 h8)
      have h11 := (hWb i.1 i.2 _ h9).1
      rw [h10] at h11
      exact Submodule.smul_mem _ _ h11
  have hηw : spread σ d foot η = spread σ d foot w := by
    funext t' y
    rcases le_or_gt d ‖σ t' y‖ with h8 | h8
    · rw [spread, spread, tubeCutoff_eq_zero hd0 (by linarith), zero_smul, zero_smul]
    · rw [spread, spread, hη0 _ (hd.eq_zero (t', y) h8)]
  have hη : IsTestField univ η := hw.of_eq_zero
    ((contMDiff_alphaMap (he := he) hn hv).clm_apply hw.1) fun t' y h8 => by
      show alphaMap (v t' y) (direction he u y) (w t' y) = 0
      rw [h8, map_zero]
  have hx : 0 ≤ pathMean e V := pathMean_nonneg _
  have hy : 0 ≤ ∑ i, pathMean e fun t y => ‖σ t y‖ • pathDeriv e V t y (unit i) :=
    Finset.sum_nonneg fun i _ => pathMean_nonneg _
  have hz : 0 ≤ ∑ i, pathMean e (planeDeriv e v m V i) :=
    Finset.sum_nonneg fun i _ => pathMean_nonneg _
  refine ⟨η, hη, by rwa [hηw], fun t' y => imQ_mul_alphaPart (hv1 t' y) (hn1 y), ?_, ?_⟩
  · have h8 : (fun t' y => V t' y - mode v e κ g ρ σ (normalField he u v σ d foot η) t' y) =
        fun t' y => V t' y - T t' y (spread σ d foot w t' y) := by
      funext t' y
      rw [← hTm, ← hηw]
      rfl
    rw [h8]
    refine h7.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) ?_)
    have h9 := mul_nonneg hρ0.le (pathMean_nonneg (e := e) fun t y => ‖σ t y‖ • V t y)
    have h10 : 0 ≤ pathMean e (pathHessian he u 1 (vortexForm he u v g ρ P σ)
      (vortexSpinor κ g ρ σ B) V) := pathMean_nonneg _
    linarith
  -- the derivatives
  obtain ⟨c2, i2, e2⟩ := integrable_density (he := he) hσc hv hm hV
  have c1 : Continuous fun p : ℝ × Y => ‖V p.1 p.2‖ ^ 2 := hV.1.continuous.norm.pow 2
  have i1 := hV.integrable_norm_sq he
  have hWW (a : Fin n) (i j : t a) (q : ℝ × Y) (h0 : σ q.1 q.2 = 0) (hi : q ∈ O a i)
      (hj : q ∈ O a j) : W a i (A a i q.1 q.2) = W a j (A a j q.1 q.2) := by
    rw [hWG, hWG]
    exact hG _ _ ((((hβ a).isDiscChart i).eqOn_disc hn1 hv1 hσ hd hrd hr ((hβ a).isDiscChart j) hi
      hj h0).mono (Metric.ball_subset_ball hsr.le))
  have hWZ (a : Fin n) (i : t a) (q : ℝ × Y) (h0 : σ q.1 q.2 = 0) (hi : q ∈ O a i)
      (hq : q ∉ Z ∩ {p : ℝ × Y | ‖alphaPart (v p.1 p.2) (direction he u p.2) (c a) - c a‖ ≤
        1 / 5}) : γ a q.1 q.2 • W a i (A a i q.1 q.2) = 0 := by
    by_cases h8 : γ a q.1 q.2 = 0
    · rw [h8, zero_smul]
    · obtain ⟨h9, h10⟩ := hΦ a i h0 hi
      rw [((hβ a).isDiscChart i).eq_zero_of_notMem hn1 hv1 hσ hd hrd hsr.le h9 (by
        rw [h10]
        exact fun h => hq ⟨h, hγc a _ _ h8⟩) (hWb a i _ h9).2.1, smul_zero]
  have hηW (q : ℝ × Y) (h0 : σ q.1 q.2 = 0) :
      η q.1 q.2 = ∑ a, γ a q.1 q.2 • ∑ i, β a i q • W a i (A a i q.1 q.2) := by
    rw [hη0 q h0]
    show ∑ i : Σ a, t a, _ = _
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _
  have h8 := h4 (G := fun p => C₁ * (‖V p.1 p.2‖ ^ 2 + (‖V p.1 p.2‖ ^ 2 +
      ∑ i, ‖planeDeriv e v m V i p.1 p.2‖ ^ 2 +
        ∑ i, ‖‖σ p.1 p.2‖ • pathDeriv e V p.1 p.2 (unit i)‖ ^ 2))) hβ hW hWW
    (fun a => hZ.isClosed.inter (hcl a)) hβ1 hWZ (by rwa [hηw]) hηW
    (continuous_const.mul (c1.add c2)) ((i1.add i2).const_mul _) (fun p => by positivity)
    fun a i b hb => by
      have h9 := ((hβ a).isDiscChart i).integrableOn_comp hsr c1 hb
      have h10 := ((hβ a).isDiscChart i).integrableOn_comp hsr c2 hb
      rw [integral_const_mul, integral_add h9 h10, mul_add]
      exact add_le_add (hWb a i b hb).2.1 (hWb a i b hb).2.2.1
  rw [integral_const_mul, integral_add i1 i2, e2, ← pathMean_sq, ← mul_assoc] at h8
  refine (curveMeanOne_le hd0 hC₃ (by positivity) (hηw ▸ h6) h8).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₃) (by linarith))

end SeibergWitten.VortexSurface
