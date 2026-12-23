/-
Gluing normal forms that are constant in time near their common end only.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.FieldGlue
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SignSystem

/-!
# Gluing at a common end

A coherent system of orientations is multiplicative under gluing of potentials that are constant in
time near both ends.  A deformation that keeps the common end shows that it is multiplicative as
soon as the potentials are constant near the common end.

## Main results

* `Links5.isPotential_glue`: the glued potential.
* `Links5.isSignSystem_glue`: its orientation.
-/

open scoped ContDiff Topology
open Set Filter HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace Links5

variable {d : ℕ} {a b c : Fin d → ℝ} {R T : ℝ}
  {S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- Two potentials that are constant near a common end glue to a potential. -/
theorem isPotential_glue (hS : IsPotential a b S) (hS' : IsPotential b c S')
    (hR : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≥ R, S (s, t) = diagI b ∧ S' (s, -t) = diagI b) (hT : |R| < T) :
    IsPotential a c (glueField S S' T) := by
  have hmid : ∀ p ∈ strip, |p.2| < T - |R| → glueField S S' T p = diagI b := fun p hp ht => by
    have h := abs_lt.1 ht
    have := le_abs_self R
    rw [glueField]
    split_ifs
    · exact (hR p.1 hp.1 (p.2 + T) (by linarith)).1
    · have := (hR p.1 hp.1 (-(p.2 - T)) (by linarith)).2
      rwa [neg_neg] at this
  refine ⟨fun p hp => ?_, convergesAtEnd_congr_tail (hS.translate (-T)).left (R₀ := 0) ?_,
    convergesAtEnd_congr_tail (hS'.translate T).right (R₀ := 0) ?_⟩
  · rcases lt_trichotomy p.2 0 with h0 | h0 | h0
    · refine ((hS.translate (-T)).contDiffOn p hp).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds
          (continuous_snd.continuousAt.preimage_mem_nhds (Iio_mem_nhds h0))] with q hq
        simp [glueField, le_of_lt (show q.2 < 0 from hq)]
      · simp [glueField, h0.le]
    · refine (contDiffWithinAt_const (c := diagI b)).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          (continuous_snd.abs.continuousAt.preimage_mem_nhds
            (Iio_mem_nhds (show |p.2| < T - |R| by rw [h0, abs_zero]; linarith)))] with q hq hq'
        exact hmid q hq hq'
      · exact hmid p hp (by rw [h0, abs_zero]; linarith)
    · refine ((hS'.translate T).contDiffOn p hp).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds
          (continuous_snd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h0))] with q hq
        simp [glueField, not_le.2 (show 0 < q.2 from hq)]
      · simp [glueField, not_le.2 h0]
  · intro q _ hq
    replace hq : q.2 ≤ 0 := by simp at hq; linarith
    simp [glueField, hq]
  · intro q _ hq
    replace hq : ¬q.2 ≤ 0 := by simp at hq; linarith
    simp [glueField, hq]

/-- **Gluing at a common end multiplies the orientations.** -/
theorem isSignSystem_glue {sgn : (Fin d → ℝ) → (Fin d → ℝ) →
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ} (hs : IsSignSystem sgn)
    (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c) (hS : IsPotential a b S)
    (hS' : IsPotential b c S')
    (hR : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≥ R, S (s, t) = diagI b ∧ S' (s, -t) = diagI b)
    {f f' : StripBorder d} (hf : IsModelFraming f S) (hf' : IsModelFraming f' S') :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, IsModelFraming (gluedBorder f f' T) (glueField S S' T) ∧
      sgn a c (glueField S S' T) (gluedBorder f f' T) =
        (-1) ^ (f.m * (f'.m + f'.n)) * (sgn a b S f * sgn b c S' f') := by
  have hM := stripModel d
  obtain ⟨S₀, hS₀, hR₀⟩ := exists_static_potential a b
  obtain ⟨S₀', hS₀', hR₀'⟩ := exists_static_potential b c
  have hfr : ∀ {x y : Fin d → ℝ} {S}, IsGeneric x → IsGeneric y → IsPotential x y S →
      ∃ f : StripBorder d, IsModelFraming f S := fun hx hy hS =>
    (realisation d).exists_framing (hM.realises _ _ _ hx hy hS) (hM.isFredholm _ _ _ hx hy hS)
  obtain ⟨f₀, hf₀⟩ := hfr ha hb hS₀
  obtain ⟨f₀', hf₀'⟩ := hfr hb hc hS₀'
  set R₁ := max R 1
  let P : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun τ p => (1 - τ) • S₀ p + τ • S p
  let P' : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun τ p => (1 - τ) • S₀' p + τ • S' p
  have seg : ∀ {x y : Fin d → ℝ} {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      IsPotential x y A → IsPotential x y B →
      (∀ τ ∈ Icc (0 : ℝ) 1, IsPotential x y fun p => (1 - τ) • A p + τ • B p) ∧
      IsSupContinuous (fun τ p => (1 - τ) • A p + τ • B p) (Icc (0 : ℝ) 1) := by
    intro x y A B hA hB
    obtain ⟨C, hC⟩ := hA.exists_bound
    obtain ⟨C', hC'⟩ := hB.exists_bound
    exact ⟨fun τ hτ => convex_isPotential x y hA hB (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ),
      isSupContinuous_segment continuousOn_id (C := C' + C)
        fun p hp => (norm_sub_le _ _).trans (add_le_add (hC' p hp) (hC p hp))⟩
  obtain ⟨hP, hPc⟩ := seg hS₀ hS
  obtain ⟨hP', hPc'⟩ := seg hS₀' hS'
  have hPR : ∀ τ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≥ R₁, P τ (s, t) = diagI b ∧ P' τ (s, -t) = diagI b := by
    intro τ s hs t ht
    have h := hR s hs t ((le_max_left _ _).trans ht)
    have h1 : (1 : ℝ) ≤ t := (le_max_right _ _).trans ht
    simp only [P, P', h.1, h.2, (hR₀ s t).2 h1, (hR₀' s (-t)).1 (by linarith)]
    exact ⟨by module, by module⟩
  have e0 : P 0 = S₀ := funext fun p => by simp only [P]; module
  have e0' : P' 0 = S₀' := funext fun p => by simp only [P']; module
  have e1 : P 1 = S := funext fun p => by simp only [P]; module
  have e1' : P' 1 = S' := funext fun p => by simp only [P']; module
  obtain ⟨σ, hσ⟩ := hM.exists_transportSign ha hb hP hPc f₀ f
  obtain ⟨σ', hσ'⟩ := hM.exists_transportSign hb hc hP' hPc' f₀' f'
  have hsσ := (hs.isModelSign a b ha hb).transport P f₀ f σ hP hPc (by rwa [e0]) (by rwa [e1]) hσ
  have hsσ' := (hs.isModelSign b c hb hc).transport P' f₀' f' σ' hP' hPc' (by rwa [e0'])
    (by rwa [e1']) hσ'
  have hglue := exists_transportSign_gluedBorder (R := R₁) (A := fun _ _ => Gauge.mulI d)
    (A' := fun _ _ => Gauge.mulI d) (B := P) (B' := P')
    (fun τ hτ => (hP τ hτ).isFredholmField two_lt_four four_ne_top ha hb)
    (fun τ hτ => (hP' τ hτ).isFredholmField two_lt_four four_ne_top hb hc)
    (isSupContinuous_const _) hPc (isSupContinuous_const _) hPc'
    (fun τ _ => ⟨fun _ _ _ _ _ _ => rfl, fun s hs t t' ht ht' => by
      have h := hPR τ s hs (-t') (by linarith [le_abs_self R₁])
      rw [neg_neg] at h
      rw [h.2, (hPR τ s hs t ((le_abs_self _).trans ht)).1]⟩)
    (fun T hT τ hτ => by
      rw [glueField_const]
      exact (isPotential_glue (hP τ hτ) (hP' τ hτ) (hPR τ) hT).isFredholmField two_lt_four
        four_ne_top ha hc)
    (f := f₀) (b := f) (f' := f₀') (b' := f') (by rwa [e0]) (by rwa [e1]) (by rwa [e0'])
    (by rwa [e1']) hσ hσ'
  obtain ⟨T₀, hT₀⟩ := hs.glue a b c ha hb hc 1 S₀ S₀' f₀ f₀' hS₀ hR₀ hS₀' hR₀' hf₀ hf₀'
  refine eventually_atTop.1 ?_
  filter_upwards [hglue, eventually_ge_atTop T₀, eventually_gt_atTop |R₁|] with T hT hTT hTR
  simp only [glueField_const] at hT
  obtain ⟨h1, h2, h3⟩ := hT
  have key := (hs.isModelSign a c ha hc).transport (fun τ => glueField (P τ) (P' τ) T) _ _ _
    (fun τ hτ => isPotential_glue (hP τ hτ) (hP' τ hτ) (hPR τ) hTR) (hPc.glue hPc' T) h2 h3 h1
  simp only [e0, e0', e1, e1'] at key h3 hsσ hsσ'
  refine ⟨h3, ?_⟩
  rw [key, (hT₀ T hTT).2, hsσ, hsσ', pow_add]
  linear_combination (-1 : ℤ) ^ (f.m * (f'.m + f'.n)) * σ * σ' *
    (sgn a b S₀ f₀ * sgn b c S₀' f₀') * neg_one_pow_mul_self (f₀.m * (f₀'.m + f₀'.n))

end Links5
