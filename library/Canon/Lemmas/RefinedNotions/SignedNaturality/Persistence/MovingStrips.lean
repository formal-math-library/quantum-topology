/-
Signs of discs for a moving complex structure in a steady system.
-/
import Canon.Lemmas.FloerApplications.Signs.Moving.NearbySigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.MovingEnds

/-!
# Discs for a moving complex structure

Diffeomorphisms that move with a parameter carry two tori to others, and frames of the image tori
move with them.  In a steady system the signs of a disc that these frames define at the complex
structures of the images are near the first parameter those that the first frames define at the
pulled back structures: one border frames a path of adapted representatives.

## Main results

* `RefinedNotions.eventually_orientationSign_eq`: the signs agree.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.ModuliTransport HeegaardFloer.Conjugation
open HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Orientation FarFloer.Sutured FarFloer.Signs

noncomputable section

namespace RefinedNotions

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {F : FramedTori (d := d) Tα Tβ} {x y : X}
  {Y : ℝ → Type*} [∀ a, TopologicalSpace (Y a)] [∀ a, ChartedSpace (Fin d → ℂ) (Y a)]
  [∀ a, IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (Y a)] [∀ a, IsManifold 𝓘(ℂ, Fin d → ℂ) ω (Y a)]
  {Tα' Tβ' : ∀ a, Set (Y a)} {Φ : ∀ a, X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ Y a}
  {F' : ∀ a, FramedTori (d := d) (Tα' a) (Tβ' a)} {A B : ℝ → X → Matrix (Fin d) (Fin d) ℝ} {t₀ : ℝ}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}

/-- **Signs of discs near the parameter** in a steady system. -/
theorem eventually_orientationSign_eq (hM : AreMovingFrames Φ F F' A B t₀) (hst : IsSteady s)
    (hs : IsSignSystem s) (hfl : HasFlatCharts (d := d) Tα Tβ)
    (hK : ∀ a, Intertwines (Φ a) (K a) (complexPath d (Y a))) (hK₀ : K t₀ = complexPath d X)
    (hKs : ∀ z : X, ContDiffOn ℝ ∞ (fun b : ℝ × (ℝ × (Fin d → ℂ)) => coefficients (K b.1) z b.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target)))
    (ht : ∀ᶠ a in 𝓝 t₀, IsTamedPath Tα Tβ (K a))
    (ht' : ∀ a, IsTamedPath (Tα' a) (Tβ' a) (complexPath d (Y a))) (hx : x ∈ Tα ∩ Tβ)
    (hy : y ∈ Tα ∩ Tβ) (φ : WhitneyClass Tα Tβ x y) :
    ∀ᶠ a in 𝓝 t₀, ∃ (q : StripRep d X) (b : StripBorder d), q.IsOver φ ∧
      b.IsFraming (q.operator (K a)) (stripSections d) (stripTargets d) (stripForms d) ∧
      orientationSign s (F' a) (Φ a x) (Φ a y) (complexPath d (Y a)) (pushRep (Φ a) q) b =
        orientationSign s F x y (K a) q b := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hF := hM.extendsLocally
  obtain ⟨k, R, r, hr, hrF⟩ := exists_isFramedRep hfl hF hx hy φ
  obtain ⟨N, hNc, hN, hN₀, hNu⟩ := hM.exists_fields hr hrF hK hK₀ fun z => (hKs z).continuousOn
  -- the moving ends and the potentials between them
  let θ (a : ℝ) : Fin d → ℝ := (F' a).angle (Φ a x)
  let η (a : ℝ) : Fin d → ℝ := shiftEnd k ((F' a).angle (Φ a y))
  have hθ : Continuous θ := hM.continuous_angle x hx
  have hη : Continuous η := (FarFloer.Signs.continuous_shiftEnd k).comp (hM.continuous_angle y hy)
  have hmem a := mem_inter_of_isOver (isOver_pushRep (hM.image_α a) (hM.image_β a) rfl rfl hr)
  have hθg a : IsGeneric (θ a) := (F' a).isGeneric _ (hmem a).1
  have hηg a : IsGeneric (η a) := ((F' a).isGeneric _ (hmem a).2).shiftEnd k
  let S (a : ℝ) : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := stdPotential (θ a) (η a)
  have hS a : IsPotential (θ a) (η a) (S a) ∧ IsStatic (θ a) (η a) 1 (S a) :=
    isPotential_stdPotential (θ a) (η a)
  have hSc : IsSupContinuous S univ := isSupContinuous_stdPotential hθ.continuousOn hη.continuousOn
  let q (a : ℝ) : StripRep d X := withFrame r (N a) (S a)
  have hq {a : ℝ} (ha : ∀ p ∈ strip, IsUnit (N a p)) : (q a).IsOver φ :=
    (hN a).isOver (hM.image_α a) (hM.image_β a) hr hrF ha (hS a).1.contDiffOn (hS a).2
  have hop {a : ℝ} (ha : ∀ p ∈ strip, IsUnit (N a p)) :
      (q a).operator (K a) = modelOperator (S a) :=
    operator_withFrame fun p hp => ⟨ha p hp, frameStructure_pushRep (hK a) r ▸ (hN a).map_mulI p hp⟩
  -- one border for all near parameters
  obtain ⟨b, hb⟩ := ht.self_of_nhds.exists_framing hF (hq hNu.self_of_nhds)
  rw [hop hNu.self_of_nhds] at hb
  obtain ⟨ρ, hρ, hnear⟩ := hst.exists_sign_eq_strip hs (hθg t₀) (hηg t₀) (hS t₀).1 hb
  have hall : ∀ᶠ a in 𝓝 t₀, IsTamedPath Tα Tβ (K a) ∧ (∀ p ∈ strip, IsUnit (N a p)) ∧
      IsModelFraming b (S a) ∧ s (θ a) (η a) (S a) b = s (θ t₀) (η t₀) (S t₀) b := by
    filter_upwards [ht, hNu, hθ.continuousAt.eventually (Metric.closedBall_mem_nhds _ hρ),
      hη.continuousAt.eventually (Metric.closedBall_mem_nhds _ hρ),
      nhdsWithin_univ t₀ ▸ hSc t₀ (mem_univ _) ρ hρ] with a h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁, h₂, hnear _ _ _ (hθg a) (hηg a) h₃ h₄ (hS a).1 fun p hp => h₅ p hp⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hall
  have hb' {a : ℝ} (ha : a ∈ Metric.ball t₀ ε) : b.IsFraming ((q a).operator (K a))
      (stripSections d) (stripTargets d) (stripForms d) := by
    rw [hop (hball a ha).2.1]
    exact (hball a ha).2.2.1
  refine Metric.eventually_nhds_iff_ball.2 ⟨ε, hε, fun a ha =>
    ⟨q a, b, hq (hball a ha).2.1, hb' ha, ?_⟩⟩
  -- the path from the first parameter
  let α (τ : ℝ) : ℝ := t₀ + τ * (a - t₀)
  have hαc : Continuous α := by fun_prop
  have hα {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : α τ ∈ Metric.ball t₀ ε := by
    rw [Metric.mem_ball, Real.dist_eq] at ha ⊢
    simp only [α, add_sub_cancel_left, abs_mul, abs_of_nonneg hτ.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hτ.2).trans_lt ha
  have hT : ∀ τ ∈ Icc (0 : ℝ) 1, IsTamedPath Tα Tβ (K (α τ)) ∧ (q (α τ)).IsOver φ := fun τ hτ =>
    ⟨(hball _ (hα hτ)).1, hq (hball _ (hα hτ)).2.1⟩
  have hKc : ContinuousOn (fun τ => K (α τ)) (Icc 0 1) :=
    (continuousOn_smoothFamily isOpen_univ hKs).comp hαc.continuousOn (mapsTo_univ _ _)
  have hSt (τ : ℝ) : IsStill (S (α τ)) R := fun s _ t =>
    ⟨fun ht => (((hS _).2 s t).1 (ht.trans (neg_le_neg hrF.one_le))).trans
      (((hS _).2 s _).1 (neg_le_neg hrF.one_le)).symm, fun ht =>
        (((hS _).2 s t).2 (hrF.one_le.trans ht)).trans (((hS _).2 s _).2 hrF.one_le).symm⟩
  have hfam : StripRep.IsContinuousFamily (fun τ => q (α τ)) x y := by
    refine isContinuousFamily_withFrame (R := R) hr
      (hNc.comp (f := fun a : ℝ × (ℝ × ℝ) => (α a.1, a.2)) (by fun_prop)
        fun a ha => ⟨mem_univ _, ha.2⟩) ?_
      (fun s hs t => ⟨fun ht => (hrF.left s hs t ht).1, fun ht => (hrF.right s hs t ht).1⟩)
      (fun s hs t => ⟨fun ht => (hrF.left s hs t ht).2.trans (hrF.left s hs _ le_rfl).2.symm,
        fun ht => (hrF.right s hs t ht).2.trans (hrF.right s hs _ le_rfl).2.symm⟩)
      (fun τ _ s hs t => ⟨fun ht => (((hN _).late s hs t).1 ht).trans
        (((hN _).late s hs _).1 le_rfl).symm, fun ht => (((hN _).late s hs t).2 ht).trans
          (((hN _).late s hs _).2 le_rfl).symm⟩) fun τ _ => hSt τ
    have hc₁ := continuous_diagI.comp (hθ.comp hαc)
    have hc₂ := continuous_diagI.comp (hη.comp hαc)
    have hu : Continuous fun a : ℝ × (ℝ × ℝ) => Real.smoothTransition a.2.2 :=
      Real.smoothTransition.continuous.comp (by fun_prop)
    exact (((continuous_const.sub hu).smul (hc₁.comp continuous_fst)).add
      (hu.smul (hc₂.comp continuous_fst))).continuousOn
  have hσ : TransportSign (fun τ => (q (α τ)).operator (K (α τ))) (stripSections d)
      (stripTargets d) (stripForms d) b b 1 :=
    transportSign_congr (fun τ hτ u _ => by rw [hop (hball _ (hα hτ)).2.1]) <|
      FloerAnalysis.Orientation.transportSign_of_framing (realisation d)
        (fun τ _ => (stripModel d).realises _ _ _ (hθg _) (hηg _) (hS _).1)
        (fun τ _ => (stripModel d).isFredholm _ _ _ (hθg _) (hηg _) (hS _).1)
        (continuousOn_modelMap (fun τ _ => (hS (α τ)).1)
          (hSc.comp hαc.continuousOn fun _ _ => mem_univ _))
        fun τ hτ => (hball _ (hα hτ)).2.2.1
  have hX := orientationSign_transport (J := fun τ => K (α τ)) (r := fun τ => q (α τ)) hF
    hs.isModelSign hT hKc hfam (fun _ _ _ _ _ _ _ h₀ h₁ hf hg hs' =>
      gaugeSign_transport (hT 0 h0).1.complex hF hs.isModelSign (fun τ hτ => (hT τ hτ).2) hfam h₀
        h₁ hf hg hs') (hb' (hα h0)) (hb' (hα h1)) hσ
  have e₀ : orientationSign s F x y (K (α 0)) (q (α 0)) b = s (θ t₀) (η t₀) (S t₀) b := by
    have hb₀ := hb' (hα h0)
    rw [show α 0 = t₀ by simp [α], hK₀] at hb₀ ⊢
    rw [orientationSign_complexPath (hK₀ ▸ ht.self_of_nhds) hF (hq hNu.self_of_nhds)
      hs.isModelSign (hrF.withFrame_of_one hN₀).isGauge hb₀, gaugeSign_one]
    simp only [θ, η, hM.angle_eq x hx, hM.angle_eq y hy]
    rfl
  rw [show α 1 = a by simp [α], one_mul, e₀] at hX
  rw [(hN a).orientationSign_eq (hM.image_α a) (hM.image_β a) hr hrF (hM.extendsLocally' a) (ht' a)
    (hK a) hs.isModelSign (hq (hball a ha).2.1) (hb' ha)]
  exact (hball a ha).2.2.2.trans hX.symm

end RefinedNotions
