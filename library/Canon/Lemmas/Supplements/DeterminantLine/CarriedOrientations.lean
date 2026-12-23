/-
Orientations of determinant lines carried along paths of operators.
-/
import Canon.Lemmas.Supplements.DeterminantLine.ComparedOrientations
import Canon.Lemmas.Supplements.DeterminantLine.ContinuousOrientation

/-!
# Orientations carried along paths

Orientations of the determinant lines of a path of Fredholm operators are continuous if and only if
framings of the operators compare them by the sign of transport.

## Main result

* `Supplements.DeterminantLine.forall_isContinuousAt_iff`: continuity and transport.
-/

open SingularInstanton Module Set Filter Topology
open FloerAnalysis.Orientation (Realisation)

noncomputable section

namespace Supplements.DeterminantLine

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {W E : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A framing induces an orientation or its opposite. -/
theorem exists_isInducedBy_smul {D : U → T} {hD : IsLinearMap ℝ fun u : U0 => D u} {f : Border U T}
    (hf : f.IsFraming D U0 T0 Q0) (o : Ray ℝ (Line hD T0)) : ∃ ρ : ℤˣ, IsInducedBy f (ρ • o) := by
  have hf' : f.IsFraming D U0 T0 univ := ⟨hf.1, fun _ => trivial, hf.2.2⟩
  obtain ⟨w, hw⟩ := exists_isInducedBy (hD := hD) hf'
  obtain ⟨ρ, hρ, -⟩ := existsUnique_smul_eq hf' o w
  exact ⟨ρ, hρ ▸ hw⟩

/-- A framing that induces `ρ` times an orientation induces no other multiple of it. -/
theorem isInducedBy_smul_iff_eq {D : U → T} {hD : IsLinearMap ℝ fun u : U0 => D u} {f : Border U T}
    (hf : f.IsFraming D U0 T0 Q0) {o : Ray ℝ (Line hD T0)} {ρ : ℤˣ} (h : IsInducedBy f (ρ • o))
    (σ : ℤˣ) : IsInducedBy f (σ • o) ↔ σ = ρ := by
  have h1 := isInducedBy_smul_iff hf hf h (σ * ρ)
  rw [smul_smul, mul_assoc, Int.units_mul_self, mul_one,
    relSign_self hf U0.zero_mem T0.zero_mem hD.map_zero] at h1
  rw [h1, ← Units.val_one, Units.val_inj, eq_comm, mul_eq_one_iff_eq_inv, Int.units_inv_eq_self]

variable {R : Realisation U0 T0 Q0 W E}

/-- Continuous orientations stay continuous when the parameter is changed. -/
theorem isContinuousAt_comp {P P' : Type*} [TopologicalSpace P] [TopologicalSpace P']
    {D : P → U → T} {hD : ∀ t, IsLinearMap ℝ fun u : U0 => D t u}
    {o : ∀ t, Ray ℝ (Line (hD t) T0)} {g : P' → P} {t₀ : P'} (hg : ContinuousAt g t₀)
    (h : IsContinuousAt R hD o (g t₀)) :
    IsContinuousAt R (fun t => hD (g t)) (fun t => o (g t)) t₀ := by
  obtain ⟨m, n, ψ, e, he, h⟩ := h
  exact ⟨m, n, ψ, fun t => e (g t), he.comp hg, hg.eventually h⟩

variable [CompleteSpace W] [CompleteSpace E] {D : ℝ → U → T} {L : ℝ → W →L[ℝ] E}
  (hR : ∀ t ∈ Icc (0 : ℝ) 1, R.Realises (D t) (L t)) (hL : ∀ t ∈ Icc (0 : ℝ) 1, (L t).IsFredholm)
  (hc : ContinuousOn L (Icc 0 1))
include hR hL hc

/-- Along the beginning of a path of Fredholm operators a continuous orientation compares the
framings. -/
theorem transportSign_initial {hD : ∀ t : Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : U0 => D t u}
    {μ : ∀ t : Icc (0 : ℝ) 1, Ray ℝ (Line (hD t) T0)} (hμ : ∀ t, IsContinuousAt R hD μ t)
    {f g : Border U T} (hf : f.IsFraming (D 0) U0 T0 Q0) (h₀ : IsInducedBy f (μ 0))
    {t : Icc (0 : ℝ) 1} (hg : g.IsFraming (D t) U0 T0 Q0) {ρ : ℤˣ} (h : IsInducedBy g (ρ • μ t)) :
    TransportSign (fun τ => D (τ * t)) (U0 : Set U) T0 Q0 f g ρ := by
  have hk : ContinuousOn (fun τ : ℝ => τ * t) (Icc 0 1) := by fun_prop
  have hm : MapsTo (fun τ : ℝ => τ * t) (Icc 0 1) (Icc 0 1) := fun τ hτ =>
    ⟨mul_nonneg hτ.1 t.2.1, mul_le_one₀ hτ.2 t.2.1 t.2.2⟩
  let k : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun τ => ⟨τ * t, hm τ.2⟩
  have hk' : Continuous k := by fun_prop
  have e0 : k 0 = 0 := Subtype.ext (zero_mul _)
  have e1 : k 1 = t := Subtype.ext (one_mul _)
  refine (transportSign_iff_exists_isContinuousAt (R := R) (D := fun τ => D (τ * t))
    (fun τ hτ => hR _ (hm hτ)) (fun τ hτ => hL _ (hm hτ)) (hc.comp hk hm) (by rwa [zero_mul])
    (by rwa [one_mul]) ρ).2 ⟨fun τ => μ (k τ), fun τ => isContinuousAt_comp hk'.continuousAt (hμ _),
      ?_, ?_⟩
  · exact (congrArg (fun z => IsInducedBy f (μ z)) e0).mpr h₀
  · exact (congrArg (fun z => IsInducedBy g (ρ • μ z)) e1).mpr h

/-- Opposite orientations are continuous as well. -/
theorem isContinuousAt_smul {hD : ∀ t : Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : U0 => D t u}
    {μ : ∀ t : Icc (0 : ℝ) 1, Ray ℝ (Line (hD t) T0)} (hμ : ∀ t, IsContinuousAt R hD μ t) (σ : ℤˣ)
    (t : Icc (0 : ℝ) 1) : IsContinuousAt R hD (fun t => σ • μ t) t :=
  (isContinuousOrientation_iff hR hL hc).1 (((isContinuousOrientation_iff hR hL hc
    (hD := fun t ht => hD ⟨t, ht⟩) (o := fun t ht => μ ⟨t, ht⟩)).2 hμ).smul σ) t

/-- **Orientations are continuous along a path** of Fredholm operators if and only if transport
along its beginnings compares them: if a framing of the first operator induces `σ` times its
orientation, and a framing of the operator at `t` differs from it by the sign `ρ` of transport, then
the second framing induces `σ * ρ` times the orientation at `t`. -/
theorem forall_isContinuousAt_iff {hD : ∀ t : Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : U0 => D t u}
    {ν : ∀ t : Icc (0 : ℝ) 1, Ray ℝ (Line (hD t) T0)} :
    (∀ t, IsContinuousAt R hD ν t) ↔ ∀ (t : Icc (0 : ℝ) 1) (f g : Border U T) (σ ρ : ℤˣ),
      f.IsFraming (D 0) U0 T0 Q0 → g.IsFraming (D t) U0 T0 Q0 →
        TransportSign (fun τ => D (τ * t)) (U0 : Set U) T0 Q0 f g ρ →
          IsInducedBy f (σ • ν 0) → IsInducedBy g ((σ * ρ) • ν t) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨fun h t f g σ ρ hf hg htr hσ => ?_, fun H => ?_⟩
  · obtain ⟨ρ', hρ'⟩ := exists_isInducedBy_smul hg (σ • ν t)
    have h2 := transportSign_initial hR hL hc (isContinuousAt_smul hR hL hc h σ) hf hσ hg hρ'
    have hm : MapsTo (fun τ : ℝ => τ * t) (Icc 0 1) (Icc 0 1) := fun τ hτ =>
      ⟨mul_nonneg hτ.1 t.2.1, mul_le_one₀ hτ.2 t.2.1 t.2.2⟩
    have h3 := htr.unique (fun τ hτ => (hR _ (hm hτ)).isLinearMap) h2 ρ.ne_zero ρ'.ne_zero
    rw [mul_comm, ← smul_smul, Units.ext h3]
    exact hρ'
  · obtain ⟨f₀, hf₀⟩ := R.exists_framing (hR 0 h0) (hL 0 h0)
    obtain ⟨f₁, hf₁⟩ := R.exists_framing (hR 1 h1) (hL 1 h1)
    obtain ⟨s, hs⟩ := R.exists_transportSign hR hL hc f₀ f₁
    obtain ⟨s, rfl⟩ := hs.isUnit (fun t ht => (hR t ht).isLinearMap) hf₀ hf₁
    obtain ⟨μ, hμ, hμ₀, -⟩ := (transportSign_iff_exists_isContinuousAt hR hL hc hf₀ hf₁ s).1 hs
    obtain ⟨σ, hσ⟩ := exists_isInducedBy_smul hf₀ (ν 0)
    have key : ν = fun t => σ • μ t := funext fun t => by
      obtain ⟨b, hb⟩ := R.exists_framing (hR t t.2) (hL t t.2)
      obtain ⟨ρ, hρ⟩ := exists_isInducedBy_smul hb (μ t)
      have h2 := (H t f₀ b σ ρ hf₀ hb (transportSign_initial hR hL hc hμ hf₀ hμ₀ hb hρ) hσ).unique
        hb hρ
      rw [mul_comm, ← smul_smul] at h2
      rw [← smul_left_cancel ρ h2, smul_smul, Int.units_mul_self, one_smul]
    exact fun t => key ▸ isContinuousAt_smul hR hL hc hμ σ t

end Supplements.DeterminantLine
