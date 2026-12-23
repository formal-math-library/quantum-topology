/-
Solvability on the punctured strip between smooth decaying fields and between Banach spaces.
-/
import Canon.Lemmas.Links5.Proofs.PuncturedStrip.Weighted
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.BorderIndex

/-!
# Solvability on the punctured strip

Let a Fredholm operator from sections of class `W^{1,p}` to `L^p` be given by the formula of two
fields.  Every function of `L^p` is one of its values up to a multiple of a fixed good right-hand
side `g` exactly when every good right-hand side is, up to a multiple of `g`, the value of the
operator of the fields at a good unknown.

## Main results

* `Links5.forall_exists_fieldOperator_iff`: the comparison.
-/

open Set Filter MeasureTheory FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Punctured (moveTime puncturedStrip scale)
open FarFloer.ContactIndependence FarFloer.Signs
open scoped ContDiff Real Topology ENNReal

noncomputable section

namespace Links5

variable {C : Finset ℝ} {hC : IsSpaced C} {d : ℕ} {w : ℝ × ℝ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- Good right-hand sides are closed under linear combinations. -/
theorem IsStripTarget.add_smul {f g : ℝ × ℝ → Fin d → ℂ} (hf : IsStripTarget C f)
    (hg : IsStripTarget C g) (c : ℝ) : IsStripTarget C (f + c • g) := by
  have hadd : ∀ {f g : ℝ × ℝ → Fin d → ℂ} {σ : ℤˣ}, EndLimit f (fun _ => 0) σ →
      EndLimit g (fun _ => 0) σ → EndLimit (f + c • g) (fun _ => 0) σ := fun hf hg =>
    (hf.add (hg.comp_contDiff (contDiff_const_smul c))).congr_limit fun _ _ => by simp
  exact ⟨fun x hx => by simp [hf.zero x hx, hg.zero x hx],
    hf.contDiffOn.add (hg.contDiffOn.const_smul c), fun σ => hadd (hf.endLimit σ) (hg.endLimit σ),
    fun c hc => hadd (hf.endLimit_puncture c hc) (hg.endLimit_puncture c hc)⟩

/-- The classes without weight are linear. -/
theorem stripClass_add_smul (hC : IsSpaced C) (h0 : (0 : ℝ) ∈ C) (hw : IsStripScale C w)
    (hp' : p ≠ ⊤) {f g : ℝ × ℝ → Fin d → ℂ} (hf : IsStripTarget C f) (hg : IsStripTarget C g)
    (c : ℝ) : stripClass C w p 0 (f + c • g) = stripClass C w p 0 f + c • stripClass C w p 0 g := by
  have h := fun {f : ℝ × ℝ → Fin d → ℂ} (hf : IsStripTarget C f) =>
    (eventually_stripClass hC h0 hw hp' hf).1.self_of_nhdsWithin (mem_Ici.2 le_rfl)
  refine Lp.ext ?_
  filter_upwards [h (hf.add_smul hg c), h hf, h hg,
    Lp.coeFn_add (stripClass C w p 0 f) (c • stripClass C w p 0 g),
    Lp.coeFn_smul c (stripClass C w p 0 g)] with x h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₄]
  simp only [Pi.add_apply, h₂, h₅, Pi.smul_apply, h₃, smul_add]
  rw [smul_comm c]

set_option maxHeartbeats 800000 in
-- the classes of sections of class `W^{1,p}` are slow to unfold
/-- **Solvability** between smooth decaying fields and between Banach spaces. -/
theorem forall_exists_fieldOperator_iff (h0 : (0 : ℝ) ∈ C) (h : IsStripField C A B)
    (hw : IsStripScale C w) (hp : 2 < p) (hp' : p ≠ ⊤)
    {L : Punctured.PuncturedSections d hC p →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C)}
    (hL : L.IsFredholm)
    (hLval : ∀ η : Punctured.PuncturedSections d hC p, ∀ᵐ x ∂puncturedMeasure C, L η x =
        ((η : Lp (TR.Jet d) p (puncturedMeasure C)) x).2.1 +
          A x ((η : Lp (TR.Jet d) p (puncturedMeasure C)) x).2.2 +
          scale C x • B x ((η : Lp (TR.Jet d) p (puncturedMeasure C)) x).1)
    {g : ℝ × ℝ → Fin d → ℂ} (hg : IsStripTarget C g) :
    (∀ f, IsStripTarget C f → ∃ (c : ℝ) (u : ℝ × ℝ → Fin d → ℂ), IsStripSection C u ∧
        fieldOperator C w A B u + c • g = f) ↔
      ∀ y, ∃ (c : ℝ) (v : Punctured.PuncturedSections d hC p),
        L v + c • stripClass C w p 0 g = y := by
  have : CompleteSpace (Punctured.PuncturedSections d hC p) :=
    Punctured.completeSpace_puncturedSections hp hp'
  set μ := puncturedMeasure C
  have hfred := (ScaledHalfPlane.isFredholm_coprod hL
    (ContinuousLinearMap.toSpanSingleton ℝ (stripClass C w p 0 g))).1
  set T := L.coprod (ContinuousLinearMap.toSpanSingleton ℝ (stripClass C w p 0 g))
  constructor
  · intro H y
    have hd : Dense (T.range : Set (Lp (Fin d → ℂ) p μ)) := by
      refine (dense_stripClass hC h0 hw hp hp').mono ?_
      rintro _ ⟨f, hf, rfl⟩
      obtain ⟨c, u, hu, rfl⟩ := H f hf
      obtain ⟨η, hη⟩ := hu.exists_section hC hp'
      refine ⟨(η, c), ?_⟩
      rw [stripClass_add_smul hC h0 hw hp' (h.isStripTarget hw hu.toIsStripTarget) hg,
        ← apply_section h0 h hw hp' hLval hu hη]
      rfl
    obtain ⟨⟨v, c⟩, hv⟩ : y ∈ T.range := by
      have := hd.closure_eq ▸ mem_univ y
      rwa [hfred.isClosed_range.closure_eq] at this
    exact ⟨c, v, hv⟩
  · intro H f hf
    have hsurj : Function.Surjective T := fun y => let ⟨c, v, hv⟩ := H y; ⟨(v, c), hv⟩
    have hS := isPuncturedTerm_weightTerm h
    set Kc : Punctured.PuncturedSections d hC p →L[ℝ] Lp (Fin d → ℂ) p μ :=
      (Punctured.zeroPart hS ∘L valueLp μ) ∘L Submodule.subtypeL _
    have hT : T = L ∘L ContinuousLinearMap.fst ℝ _ ℝ +
        (ContinuousLinearMap.snd ℝ _ ℝ).smulRight (stripClass C w p 0 g) := by
      ext x <;> simp [T]
    have hlim : Tendsto (fun δ : ℝ => (L + δ • Kc) ∘L ContinuousLinearMap.fst ℝ _ ℝ +
        (ContinuousLinearMap.snd ℝ (Punctured.PuncturedSections d hC p) ℝ).smulRight
          (stripClass C w p δ g)) (𝓝[>] 0) (𝓝 T) := by
      have h1 : Continuous fun δ : ℝ => (L + δ • Kc) ∘L
          ContinuousLinearMap.fst ℝ (Punctured.PuncturedSections d hC p) ℝ :=
        Continuous.clm_comp (by fun_prop) continuous_const
      rw [hT]
      exact ((h1.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds).add
        (((ContinuousLinearMap.smulRightL ℝ _ _ _).continuous.tendsto _).comp
          (eventually_stripClass hC h0 hw hp' hg).2)
    obtain ⟨δ, hδs, hδf, hδg, hδ⟩ := ((hlim.eventually
      (eventually_surjective_of_closedComplemented hsurj hfred.closedComplemented_ker)).and
        (((eventually_stripClass (p := p) hC h0 hw hp' hf).1.filter_mono
          (nhdsWithin_mono 0 Ioi_subset_Ici_self)).and
          (((eventually_stripClass (p := p) hC h0 hw hp' hg).1.filter_mono
            (nhdsWithin_mono 0 Ioi_subset_Ici_self)).and self_mem_nhdsWithin))).exists
    obtain ⟨⟨η, c⟩, hη⟩ := hδs (stripClass C w p δ f)
    have hη' : L η + δ • Kc η = stripClass C w p δ f - c • stripClass C w p δ g :=
      eq_sub_of_add_eq hη
    obtain ⟨u, hu, hfu⟩ := exists_section_of_weighted h0 h hw hp hp' (hf.add_smul hg (-c)) hδ
      (η := η) (by
        filter_upwards [hLval η, Punctured.coeFn_zeroPart hS (valueLp μ (η : Lp (TR.Jet d) p μ)),
          (jetValue d).coeFn_compLpL (η : Lp (TR.Jet d) p μ), hδf, hδg,
          Lp.coeFn_add (L η) (δ • Kc η), Lp.coeFn_smul δ (Kc η),
          Lp.coeFn_sub (stripClass C w p δ f) (c • stripClass C w p δ g),
          Lp.coeFn_smul c (stripClass C w p δ g)] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
        have hK : Kc η x = weightTerm C A x ((η : Lp (TR.Jet d) p μ) x).1 :=
          h₂.trans (congrArg _ h₃)
        rw [← h₁, ← hK]
        have h₁₀ := congrArg (fun y : Lp (Fin d → ℂ) p μ => y x) hη'
        simp only [h₆, h₈, Pi.add_apply, Pi.sub_apply, h₇, h₉, Pi.smul_apply, h₄, h₅] at h₁₀
        rw [h₁₀, Pi.add_apply, Pi.smul_apply]
        module)
    exact ⟨c, u, hu, by rw [hfu]; module⟩

end Links5

end
