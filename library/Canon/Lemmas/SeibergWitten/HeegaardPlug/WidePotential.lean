/-
The potential of the linearised equation of a disc, on the strip and on a slightly wider one.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.ChangePaths
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeExists
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageLifts

/-!
# The potential of a disc on the wide strip

In a complex linear frame along a holomorphic disc the linearised equation is `∂ₜ - i ∂ₛ` up to a
potential. The closed pages carry the same potential on a strip that is a little wider. Both are
bounded continuous functions of the plane, and they are near each other for small handles: the
potential is smooth with limits at the ends of the strip.

## Main results

* `SeibergWitten.HeegaardPlug.exists_potential`: the two potentials.
-/

open Complex FloerAnalysis FloerAnalysis.Orientation HeegaardFloer Set
open scoped BoundedContinuousFunction ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {g : ℕ}

/-- Functions with limits at the ends of the strip change little when the strip is made a little
wider. -/
private theorem exists_norm_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {l m : ℝ → F} (hf : ContDiffOn ℝ ∞ f strip) (hl : EndLimit f l (-1))
    (hm : EndLimit f m 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ q ∈ strip, ∀ q' ∈ strip, |q'.1 - q.1| ≤ η → ∀ k ∈ Icc (1 : ℝ) 2, k - 1 ≤ η →
      q'.2 = q.2 / k → ‖f q' - f q‖ ≤ ε := by
  obtain ⟨T, hT⟩ := hl.exists_norm_sub_le (ε := ε / 4) (by positivity)
  obtain ⟨T', hT'⟩ := hm.exists_norm_sub_le (ε := ε / 4) (by positivity)
  obtain ⟨C, hC⟩ := (hasBoundedDeriv_of_endLimits hf hm hl).2 1
  have hL (q : ℝ × ℝ) (hq : q ∈ strip) (q' : ℝ × ℝ) (hq' : q' ∈ strip) :
      ‖f q' - f q‖ ≤ C * ‖q' - q‖ :=
    ((convex_Icc 0 1).prod convex_univ).norm_image_sub_le_of_norm_fderivWithin_le
      (hf.differentiableOn (by simp)) (fun p hp => by
        rw [← norm_iteratedFDerivWithin_one _ (uniqueDiffOn_strip p hp)]
        exact hC p hp) hq hq'
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (0, 0) ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩)
  set R := max 1 (max T T') with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hend (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (a b : ℝ)
      (hab : R ≤ a ∧ R ≤ b ∨ a ≤ -R ∧ b ≤ -R) : ‖f (s, a) - f (s, b)‖ ≤ ε / 2 := by
    have h1 : T ≤ R := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : T' ≤ R := (le_max_right _ _).trans (le_max_right _ _)
    obtain ⟨ha, hb⟩ | ⟨ha, hb⟩ := hab
    · have h3 := hT' (s, a) ⟨hs, mem_univ _⟩ (by simpa using h2.trans ha)
      have h4 := hT' (s, b) ⟨hs, mem_univ _⟩ (by simpa using h2.trans hb)
      calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (m s) _
        _ ≤ ε / 4 + ε / 4 := add_le_add h3 (norm_sub_rev (m s) _ ▸ h4)
        _ = ε / 2 := by ring
    · have h3 := hT (s, a) ⟨hs, mem_univ _⟩ (by simp; linarith)
      have h4 := hT (s, b) ⟨hs, mem_univ _⟩ (by simp; linarith)
      calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (l s) _
        _ ≤ ε / 4 + ε / 4 := add_le_add h3 (norm_sub_rev (l s) _ ▸ h4)
        _ = ε / 2 := by ring
  have hη : 0 < ε / (2 * R * (C + 1)) := by positivity
  refine ⟨_, hη, fun q hq q' hq' h1 k hk hk' h2 => ?_⟩
  have hCη : C * (2 * R * (ε / (2 * R * (C + 1)))) ≤ ε := by
    rw [show C * (2 * R * (ε / (2 * R * (C + 1)))) = ε * (C / (C + 1)) by field_simp]
    exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (by linarith))
  set η := ε / (2 * R * (C + 1))
  have hk0 : 0 < k := by linarith [hk.1]
  obtain h3 | h3 := le_total |q.2| (2 * R)
  · refine (hL q hq q' hq').trans ((mul_le_mul_of_nonneg_left ?_ hC0).trans hCη)
    rw [Prod.norm_def]
    refine max_le (h1.trans ?_) ?_
    · exact le_mul_of_one_le_left hη.le (by linarith)
    · have h4 : q.2 / k - q.2 = -(q.2 * ((k - 1) / k)) := by field_simp; ring
      have h5 : (k - 1) / k ≤ η :=
        (div_le_self (by linarith [hk.1]) hk.1).trans hk'
      rw [Prod.snd_sub, h2, h4, norm_neg, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (by linarith [hk.1]) hk0.le)]
      exact mul_le_mul h3 h5 (div_nonneg (by linarith [hk.1]) hk0.le) (by positivity)
  · have h4 : ‖f (q'.1, q'.2) - f (q'.1, q.2)‖ ≤ ε / 2 := by
      refine hend _ hq'.1 _ _ ?_
      rw [h2, le_div_iff₀ hk0, div_le_iff₀ hk0]
      obtain h5 | h5 := le_total 0 q.2
      · rw [abs_of_nonneg h5] at h3
        exact .inl ⟨by nlinarith [hk.2], by linarith⟩
      · rw [abs_of_nonpos h5] at h3
        exact .inr ⟨by nlinarith [hk.2], by linarith⟩
    have h5 : ‖f (q'.1, q.2) - f q‖ ≤ ε / 2 := by
      refine (hL q hq (q'.1, q.2) ⟨hq'.1, mem_univ _⟩).trans ?_
      have h6 : ‖((q'.1, q.2) : ℝ × ℝ) - q‖ ≤ η := by
        rw [Prod.norm_def]
        exact max_le h1 (by simpa using hη.le)
      nlinarith [mul_le_mul_of_nonneg_left h6 hC0, mul_nonneg hC0 hη.le]
    calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (f (q'.1, q.2)) _
      _ ≤ ε / 2 + ε / 2 := add_le_add h4 h5
      _ = ε := add_halves ε

/-- Multiples of such functions as bounded functions of the plane, on the strip and on a wider
one. -/
private theorem exists_wide {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace ℂ F'] (Λ : F →L[ℝ] F') {P : ℝ × ℝ → F}
    {a b : ℝ → F} (hPs : ContDiffOn ℝ ∞ P strip) (ha : EndLimit P a (-1)) (hb : EndLimit P b 1) :
    let R (m k : ℝ) (w : ℂ) : F' := (-(I / k)) • Λ (P ((w.re - m) / k, w.im / k))
    ∃ Q : ℝ × ℝ →ᵇ F', (∀ q ∈ strip, Q q = R 0 1 (q.1 + q.2 * I)) ∧
      ∀ ε > 0, ∃ μ₀ > 0, ∀ μ ∈ Ioc 0 μ₀, ∀ c ∈ Icc (1 / 2 : ℝ) 1, ∃ S : ℝ × ℝ →ᵇ F',
        (∀ q ∈ strip, S q = R (-μ / c) ((c + 2 * μ) / c) (q.1 + q.2 * I)) ∧ ‖S - Q‖ ≤ ε := by
  intro R
  obtain ⟨B, hB⟩ := (hasBoundedDeriv_of_endLimits hPs hb ha).2 0
  simp only [norm_iteratedFDerivWithin_zero] at hB
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (0, 0) ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩)
  -- the function at moved places
  have key (z : ℂ) {p : ℝ × ℝ → ℝ × ℝ} (hp : Continuous p) (hps : ∀ q, p q ∈ strip) :
      ∃ S : ℝ × ℝ →ᵇ F', ∀ q, S q = z • Λ (P (p q)) :=
    ⟨.ofNormedAddCommGroup (fun q => z • Λ (P (p q))) ((Λ.continuous.comp
      (hPs.continuousOn.comp_continuous hp hps)).const_smul z) (‖z‖ * (‖Λ‖ * B)) fun q => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (Λ.le_of_opNorm_le_of_le le_rfl (hB _ (hps q)))
          (norm_nonneg z), fun _ => rfl⟩
  let η (s : ℝ) : ℝ := projIcc 0 1 zero_le_one s
  have hη : Continuous η := continuous_subtype_val.comp continuous_projIcc
  have hηs (s : ℝ) : η s ∈ Icc (0 : ℝ) 1 := (projIcc 0 1 zero_le_one s).2
  have hη1 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : η s = s :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hs)
  obtain ⟨Q, hQ⟩ := key (-(I / (1 : ℝ))) (p := fun q => ((η q.1 - 0) / 1, q.2 / 1))
    (by fun_prop) fun q => ⟨by simpa using hηs q.1, mem_univ _⟩
  refine ⟨Q, fun q hq => ?_, fun ε hε => ?_⟩
  · rw [hQ, hη1 _ hq.1]
    simp [R]
  obtain ⟨δ, hδ, hPδ⟩ := exists_norm_sub_le hPs ha hb (ε := ε / (2 * (‖Λ‖ + 1))) (by positivity)
  refine ⟨min (min (δ / 4) (1 / 4)) (ε / (8 * (‖Λ‖ + 1) * (B + 1))), by positivity,
    fun μ hμ c hc => ?_⟩
  have hμ1 : μ ≤ δ / 4 := hμ.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hμ2 : μ ≤ 1 / 4 := hμ.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hμ3 : μ ≤ ε / (8 * (‖Λ‖ + 1) * (B + 1)) := hμ.2.trans (min_le_right _ _)
  have hc0 : 0 < c := by linarith [hc.1]
  have hν0 : 0 < μ / c := div_pos hμ.1 hc0
  have hν : μ / c ≤ 2 * μ := by
    rw [div_le_iff₀ hc0]
    nlinarith [hμ.1, hc.1]
  have hk : (c + 2 * μ) / c = 1 + 2 * (μ / c) := by field_simp
  have hm : -μ / c = -(μ / c) := neg_div _ _
  rw [hk, hm]
  set ν := μ / c
  have hps (q : ℝ × ℝ) : ((η q.1 - -ν) / (1 + 2 * ν), q.2 / (1 + 2 * ν)) ∈ strip := by
    have h2 := hηs q.1
    refine ⟨⟨div_nonneg (by linarith [h2.1]) (by linarith), ?_⟩, mem_univ _⟩
    rw [div_le_one (by linarith)]
    linarith [h2.2]
  obtain ⟨S, hS⟩ := key (-(I / (1 + 2 * ν : ℝ)))
    (p := fun q => ((η q.1 - -ν) / (1 + 2 * ν), q.2 / (1 + 2 * ν))) (by fun_prop) hps
  refine ⟨S, fun q hq => ?_, (BoundedContinuousFunction.norm_le hε.le).2 fun q => ?_⟩
  · rw [hS, hη1 _ hq.1]
    simp [R]
  have h2 : ‖P ((η q.1 - -ν) / (1 + 2 * ν), q.2 / (1 + 2 * ν)) - P (η q.1, q.2)‖ ≤
      ε / (2 * (‖Λ‖ + 1)) := by
    refine hPδ _ ⟨hηs _, mem_univ _⟩ _ (hps q) ?_ (1 + 2 * ν) ⟨by linarith, by linarith⟩
      (by linarith) rfl
    have h3 := hηs q.1
    have h4 : (η q.1 - -ν) / (1 + 2 * ν) - η q.1 = ν * (1 - 2 * η q.1) / (1 + 2 * ν) := by
      field_simp
      ring
    rw [h4, abs_div, abs_mul, abs_of_pos hν0, abs_of_pos (show 0 < 1 + 2 * ν by linarith)]
    refine (div_le_self (by positivity) (by linarith)).trans
      ((mul_le_of_le_one_right hν0.le ?_).trans (by linarith))
    exact abs_le.2 ⟨by linarith [h3.2], by linarith [h3.1]⟩
  have h3 : (S - Q) q = (I * ((2 * ν / (1 + 2 * ν) : ℝ) : ℂ)) •
      Λ (P ((η q.1 - -ν) / (1 + 2 * ν), q.2 / (1 + 2 * ν))) -
        I • Λ (P ((η q.1 - -ν) / (1 + 2 * ν), q.2 / (1 + 2 * ν)) - P (η q.1, q.2)) := by
    have h4 : I * ((2 * ν / (1 + 2 * ν) : ℝ) : ℂ) = I - I / (1 + 2 * ν : ℝ) := by
      have h5 : ((1 + 2 * ν : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 1 + 2 * ν ≠ 0)
      push_cast at h5 ⊢
      field_simp
      ring
    rw [BoundedContinuousFunction.sub_apply, hS, hQ, h4, map_sub, sub_zero, div_one, div_one]
    simp only [ofReal_one, div_one]
    module
  rw [h3]
  have h4 : ‖Λ‖ * (ε / (2 * (‖Λ‖ + 1))) ≤ ε / 2 := by
    rw [show ‖Λ‖ * (ε / (2 * (‖Λ‖ + 1))) = ε / 2 * (‖Λ‖ / (‖Λ‖ + 1)) by field_simp]
    exact mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity)).2 (by linarith [norm_nonneg Λ]))
  have h5 : 2 * ν / (1 + 2 * ν) * (‖Λ‖ * B) ≤ ε / 2 := by
    have h6 : 2 * ν / (1 + 2 * ν) ≤ 4 * μ :=
      (div_le_self (by linarith) (by linarith)).trans (by linarith)
    have h7 : ‖Λ‖ * B ≤ (‖Λ‖ + 1) * (B + 1) :=
      mul_le_mul (by linarith) (by linarith) hB0 (by positivity)
    rw [le_div_iff₀ (by positivity)] at hμ3
    calc _ ≤ 4 * μ * ((‖Λ‖ + 1) * (B + 1)) := mul_le_mul h6 h7 (by positivity) (by linarith [hμ.1])
      _ ≤ ε / 2 := by linarith
  refine (norm_sub_le _ _).trans ((add_le_add ?_ ?_).trans (add_halves ε).le)
  · rw [norm_smul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
    exact (mul_le_mul_of_nonneg_left (Λ.le_of_opNorm_le_of_le le_rfl (hB _ (hps q)))
      (div_nonneg (by linarith) (by linarith))).trans h5
  · rw [norm_smul, norm_I, one_mul]
    exact (Λ.le_of_opNorm_le_of_le le_rfl h2).trans h4

/-- The potential in a frame that is changed by a path of frames has limits at the ends. -/
private theorem exists_endLimit {S S' W : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    (hI : Intertwines S' S W) (hWu : ∀ q ∈ strip, IsUnit (W q)) {σ : ℤˣ}
    {l s : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} (hW : EndLimit W l σ)
    (hl : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s)) (hS : EndLimit S s σ) : ∃ m, EndLimit S' m σ := by
  refine ⟨_, (((hW.inverse hl).mul (((hW.fderivWithin_apply (1, 0)).add
    ((EndLimit.const (Gauge.mulI g) σ).mul (hW.fderivWithin_apply (0, 1)))).add
      (hS.mul hW)))).congr (T₀ := 0) fun q hq _ => ?_⟩
  have h1 := hI.eq q hq
  rw [dbarField] at h1
  rw [h1, Ring.inverse_mul_cancel_left _ _ (hWu q hq)]

/-- A potential with limits at the ends as a bounded function, and the one on the wide strip near
it. -/
theorem exists_potential_of_endLimit {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin g → ℂ) X] {r : StripRep g X} {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    (hP : ContDiffOn ℝ ∞ (gaugePotential r G) strip) {a b : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    (ha : EndLimit (gaugePotential r G) a (-1)) (hb : EndLimit (gaugePotential r G) b 1) :
    ∃ Q : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g),
      (∀ q ∈ strip, Q q = widePotential r G 0 1 (q.1 + q.2 * I)) ∧
      ∀ ε > 0, ∃ μ₀ > 0, ∀ μ ∈ Ioc 0 μ₀, ∀ c ∈ Icc (1 / 2 : ℝ) 1,
        ∃ S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g),
          (∀ q ∈ strip, S q = widePotential r G (-μ / c) ((c + 2 * μ) / c) (q.1 + q.2 * I)) ∧
            ‖S - Q‖ ≤ ε :=
  let e := PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g => ℂ
  exists_wide (e.symm.arrowCongr e.symm).toContinuousLinearMap hP ha hb

/-- **The potential of a disc** as a bounded function, and the one on the wide strip near it. -/
theorem exists_potential {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin g → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin g → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin g → ℂ) ω X] {Tα Tβ : Set X}
    {F : FramedTori (d := g) Tα Tβ} {r : StripRep g X} {x y : X} {φ : WhitneyClass Tα Tβ x y}
    (hr : r.IsOver φ) {k : ℤ} {G₀ : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    (hG : IsGauge F r x y k G₀) {W : ℝ → ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    {l l' : ℝ → ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} (hW : IsFramePath W l l')
    (hI : Intertwines (gaugePotential r fun q => G₀ q * W 1 q) (gaugePotential r G₀) (W 1)) :
    let G (q : ℝ × ℝ) := G₀ q * W 1 q
    ∃ Q : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g),
      (∀ q ∈ strip, Q q = widePotential r G 0 1 (q.1 + q.2 * I)) ∧
      ∀ ε > 0, ∃ μ₀ > 0, ∀ μ ∈ Ioc 0 μ₀, ∀ c ∈ Icc (1 / 2 : ℝ) 1,
        ∃ S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g),
          (∀ q ∈ strip, S q = widePotential r G (-μ / c) ((c + 2 * μ) / c) (q.1 + q.2 * I)) ∧
            ‖S - Q‖ ≤ ε := by
  intro G
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hWu (q) (hq : q ∈ strip) : IsUnit (W 1 q) := hW.isUnit 1 h1 q hq
  -- the potential is bounded, and smooth up to the ends
  set P := gaugePotential r G
  have hS := hG.isPotential hr
  obtain ⟨a, ha⟩ := exists_endLimit hI hWu (hW.left 1 h1) (fun s hs => (hW.isUnit_end 1 h1 s hs).1)
    hS.endLimit_left
  obtain ⟨b, hb⟩ := exists_endLimit hI hWu (hW.right 1 h1) (fun s hs => (hW.isUnit_end 1 h1 s hs).2)
    hS.endLimit_right
  have hPs : ContDiffOn ℝ ∞ P strip := by
    have hd := hI.contDiffOn.fderivWithin uniqueDiffOn_strip (m := ∞) le_rfl
    have hd' : ContDiffOn ℝ ∞ (dbarField (W 1)) strip :=
      (hd.clm_apply contDiffOn_const).add (contDiffOn_const.mul (hd.clm_apply contDiffOn_const))
    refine ((contDiffOn_inverse hI.contDiffOn hWu).mul
      (hd'.add (hS.contDiffOn.mul hI.contDiffOn))).congr fun q hq => ?_
    rw [hI.eq q hq, Ring.inverse_mul_cancel_left _ _ (hWu q hq)]
  exact exists_potential_of_endLimit hPs ha hb

end SeibergWitten.HeegaardPlug
