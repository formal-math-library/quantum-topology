/-
A rigid strip of a joining cut off late.
-/
import Canon.Lemmas.FloerApplications.Signs.SplicedSign
import Canon.Lemmas.FloerAnalysis.TRI.DiscPiece

/-!
# A rigid strip of a joining cut off late

Near a section at which the linearised equation of a joining is a bijection it stays one, so the
empty border frames there and has one sign.  So the section times a late cut-off has the sign of
the section, and its representative can be taken to stand still.

## Main results

* `RefinedNotions.eventually_bijective_joining`: bijectivity persists.
* `RefinedNotions.exists_cut_strip`: the strip cut off late.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Continuation
open FloerAnalysis.Orientation (fieldOperator familyLead familySign noBorder)
open FarFloer.Signs

noncomputable section

namespace RefinedNotions

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {L : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {M : ℝ}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ξ : TR.StripSections d p}

/-- Bijectivity of the linearised equation persists near a section. -/
theorem eventually_bijective_joining (hp : 2 < p) (hp' : p ≠ ⊤)
    (hL : IsStraightJoining Tα Tβ L M) {x y : X} (hc : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : ∃ r < ρ, ∀ q, ‖CR.rep ξ q‖ ≤ r)
    (hb : Function.Bijective (fderiv ℝ (equation (p := p) Φ L) ξ)) :
    ∀ᶠ ζ in 𝓝 ξ, Function.Bijective (fderiv ℝ (equation (p := p) Φ L) ζ) := by
  have : CompleteSpace (TR.StripSections d p) := completeSpace_stripBoundarySpace hp hp' _ _
  obtain ⟨hU, heq⟩ := isOpen_and_contDiffOn_equation (p := p) hp hp' (hL.isStripCoeff hc)
  have hcont := (heq.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds hξ)
  let e : TR.StripSections d p ≃L[ℝ] Lp (Fin d → ℂ) p (volume.restrict HeegaardFloer.strip) :=
    ContinuousLinearEquiv.ofBijective (fderiv ℝ (equation (p := p) Φ L) ξ)
      (LinearMap.ker_eq_bot.2 hb.1) (LinearMap.range_eq_top.2 hb.2)
  filter_upwards [hcont.eventually_mem
    (ContinuousLinearEquiv.isOpen.mem_nhds ⟨e, ContinuousLinearEquiv.coe_ofBijective _ _ _⟩)]
    with ζ ⟨u, hu⟩
  rw [← hu]
  exact u.bijective

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : Orientation.FramedTori (d := d) Tα Tβ}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {a b : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (a : X) b}

/-- **The strip cut off late.**  A rigid section of a joining has as near as wished sections that
vanish late and have, with representatives that stand still, the same sign. -/
theorem exists_cut_strip (hI : Orientation.complexPath d X ∈ 𝒥) (hF : F.ExtendsLocally)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hL : IsStraightJoining Tα Tβ L M)
    (hc : TR.IsDiscChart Tα Tβ (a : X) b Φ Ψ V W ρ R) (hf : IsDecayingSection ρ (CR.rep ξ))
    (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ (a : X) b u})
    (hu : ∀ q ∈ HeegaardFloer.strip, stripForm u.1 q = Φ (q, CR.rep ξ q)) (hφ : Quot.mk _ u = φ)
    (hb : Function.Bijective (fderiv ℝ (equation (p := p) Φ L) ξ)) {C : Finset ℝ}
    {hC : IsSpaced C} (hC₀ : C = ∅) {η : Punctured.PuncturedSections d hC p}
    (hη : EqOn (Punctured.rep η) (CR.rep ξ) HeegaardFloer.strip) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℝ, ∀ N ≥ N₀, ∃ (η₂ : Punctured.PuncturedSections d hC p) (f : ℝ × ℝ → Fin d → ℂ)
      (r : StripRep d X) (S : ℝ),
      EqOn (Punctured.rep η₂) f HeegaardFloer.strip ∧ IsDecayingSection ρ f ∧
      (∀ q ∈ HeegaardFloer.strip, N + 1 ≤ |q.2| → f q = 0) ∧
      (∀ q ∈ HeegaardFloer.strip, ‖f q‖ ≤ ‖CR.rep ξ q‖) ∧ ‖η₂ - η‖ ≤ δ ∧
      (∀ q ∈ HeegaardFloer.strip, AgreeAt r (memberRep Φ L f) q q) ∧ r.IsOver φ ∧
      r.IsStaticBeyond S ∧
      (noBorder d).IsFraming (fieldOperator (familyLead r L) r.potential) (stripSections d)
        (stripTargets d) (stripForms d) ∧
      familySign o φ r L (noBorder d) =
        familySign o φ (memberRep Φ L (CR.rep ξ)) L (noBorder d) := by
  subst hC₀
  obtain ⟨Kj, hW⟩ := GLUA.exists_isJetSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (CR.realSubspace d) (CR.realSubspace d)
  -- sections on the strip without punctures
  let e : Punctured.PuncturedSections d hC p ≃L[ℝ] TR.StripSections d p := Punctured.stripEquiv
  have hrep : ∀ (ζ : TR.StripSections d p), ∀ q ∈ HeegaardFloer.strip,
      Punctured.rep (e.symm ζ) q = CR.rep ζ q := fun ζ q hq => by
    refine (Punctured.rep_eq_rep_stripEquiv (e.symm ζ) hq).trans ?_
    exact congrArg (fun v => CR.rep v q) (e.apply_symm_apply ζ)
  have he : e η = ξ := Orientation.eq_of_rep_eqOn fun q hq =>
    (Punctured.rep_eq_rep_stripEquiv η hq).symm.trans (hη hq)
  have hcut := tendsto_middleCutoff hW hp' ξ
  have hlim : Tendsto (fun N => e.symm (hW.cut (isCutoff_middleCutoff N) ξ)) atTop (𝓝 η) := by
    have h := (e.symm.continuous.tendsto ξ).comp hcut
    rwa [show e.symm ξ = η from he ▸ e.symm_apply_apply η] at h
  -- the ball on which the linearised equation is a bijection
  have hsmall : ∃ r < ρ, ∀ q, ‖CR.rep ξ q‖ ≤ r := by
    obtain ⟨r, hr, hle⟩ := hf.small
    refine ⟨max r 0, max_lt hr hc.radius_pos, fun q => ?_⟩
    by_cases hq : q ∈ HeegaardFloer.strip
    · exact (hle q hq).trans (le_max_left _ _)
    · rw [CR.rep_of_notMem ξ hq, norm_zero]
      exact le_max_right _ _
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_bijective_joining hp hp' hL hc hsmall hb)
  have hover : ∀ g, IsDecayingSection ρ g → (memberRep Φ L g).IsOver φ := fun g hg =>
    hφ ▸ hL.isOver_of_ball hc a.2 b.2 hg hf.isBallSection u.2 hu
  have hfr : ∀ ζ ∈ ball ξ ε, IsDecayingSection ρ (CR.rep ζ) → (noBorder d).IsFraming
      (fieldOperator (familyLead (memberRep Φ L (CR.rep ζ)) L)
        (memberRep Φ L (CR.rep ζ)).potential)
      (stripSections d) (stripTargets d) (stripForms d) := fun ζ hζ hdec => by
    obtain ⟨v, hv, hvu⟩ :=
      GLUB.exists_whitneyDisk_of_isBallSection hc a.2 b.2 hdec.isBallSection
    exact hL.isFraming_memberRep_noBorder hp hp' hF hc hv hdec hvu (hball ζ hζ)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((hlim.eventually_mem (closedBall_mem_nhds η hδ)).and
    (hcut.eventually_mem (ball_mem_nhds ξ hε)))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hclose, hmem⟩ := hN₀ N hN
  set ζ := hW.cut (isCutoff_middleCutoff N) ξ
  have hd : IsDecayingSection ρ (CR.rep ζ) := isDecayingSection_cut (hW := hW) hf N
  have h0 : ∀ q ∈ HeegaardFloer.strip, N + 1 ≤ |q.2| → CR.rep ζ q = 0 := fun q hq h => by
    rw [rep_cut hW _ _ hq, middleCutoff_eq_zero h, zero_smul]
  -- the representative that stands still
  obtain ⟨S, hS₁, hS₂, hS₃, hS₄⟩ : ∃ S : ℝ, N + 1 < S ∧ R + 1 ≤ S ∧ M ≤ S ∧ 0 < S :=
    ⟨max (N + 2) (max (R + 1) (max M 1)), lt_max_of_lt_left (by linarith),
      (le_max_left _ _).trans (le_max_right _ _),
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
      lt_max_of_lt_right (lt_max_of_lt_right (lt_max_of_lt_right one_pos))⟩
  have hag : ∀ q ∈ HeegaardFloer.strip,
      AgreeAt (stillRep (memberRep Φ L (CR.rep ζ)) S) (memberRep Φ L (CR.rep ζ)) q q :=
    fun q hq => agreeAt_stillRep
      (fun q hq hqR => agreeAt_memberRep_clamp hL hc h0 hS₁ hS₂ hS₃ hq hqR) hq
  have hfrζ := hfr ζ hmem hd
  have hfrS := hfrζ
  rw [← fieldOperator_congr_strip (K := L) hag] at hfrS
  refine ⟨_, CR.rep ζ, _, S, hrep _, hd, h0, fun q hq => ?_, mem_closedBall_iff_norm.1 hclose,
    hag, isOver_congr_strip (hover _ hd) hag, isStaticBeyond_stillRep hS₄, hfrS, ?_⟩
  · rw [rep_cut hW _ _ hq, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ((isCutoff_middleCutoff N).abs_le_one _)
  · rw [familySign_congr_strip hI hF hL.toIsTamedJoining (hover _ hd) hag rfl
      (fun ξ ξ' _ => funext fun i => i.elim0) hfrζ]
    exact familySign_eq_of_mem_ball hI hF hL hc hover hfr (mem_ball_self hε) hmem hf hd

end RefinedNotions

end
