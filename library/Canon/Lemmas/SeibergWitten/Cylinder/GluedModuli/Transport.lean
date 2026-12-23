/-
Monopoles, signs and injective linearisations under the conjugation of a field.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndSolutions.Conjugate
import Canon.Lemmas.SeibergWitten.GaugeGroup.SmoothConjugation
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Flow
import Canon.Lemmas.SeibergWitten.Reduction.Conjugation

/-!
# Conjugate configurations of the monopoles of a structure

The bijection of configurations of two conjugate directions, which carries monopoles to monopoles,
also carries gauge equivalent configurations to gauge equivalent ones and preserves the sign and
the injectivity of the linearised operator.  So lists of monopoles near configurations of several
fields of one spin-c structure give a list of the monopoles of one of the fields, with the signs.

## Main results

* `SeibergWitten.gaugeEquivalent_iff_of_conjugation`: the gauge classes.
* `SeibergWitten.gaugeEquivalent_of_conjugations`: the choice of the conjugation is harmless.
* `SeibergWitten.injective_iff_and_monopoleSign_eq_of_conjugation`: the kernel and the sign.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory Matrix Filter Module

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u u' : (x : M) → TangentSpace I x} {g : M → ℍ[ℝ]}

/-- **Gauge classes correspond** under the multiplication by a conjugating map. -/
theorem gaugeEquivalent_iff_of_conjugation
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)) ∧ ∀ x, u' x ≠ 0)
    (hg1 : ∀ x, normSq (g x) = 1)
    (h : ∀ x, imQ (direction he u' x) = star (g x) * imQ (direction he u x) * g x)
    {c c' d d' : Configuration he}
    (hd : ∀ᵐ x ∂frameVolume e,
      (d.1 x).1 = ((c.1 x).1.1 * g x, (c.1 x).1.2 + conjugationForm he u g x))
    (hd' : ∀ᵐ x ∂frameVolume e,
      (d'.1 x).1 = ((c'.1 x).1.1 * g x, (c'.1 x).1.2 + conjugationForm he u g x)) :
    GaugeEquivalent he u c c' ↔ GaugeEquivalent he u' d d' :=
  exists_congr fun _ => and_congr_right fun _ =>
    and_congr (iff_of_true hu hu') (isGaugeImage_iff_of_conjugation hg1 h hd hd')

variable [T2Space M] [CompactSpace M]

/-- **The choice of the conjugating map is harmless**: two of them move a configuration to gauge
equivalent ones. -/
theorem gaugeEquivalent_of_conjugations
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)) ∧ ∀ x, u' x ≠ 0)
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ x, normSq (g x) = 1)
    (h : ∀ x, imQ (direction he u' x) = star (g x) * imQ (direction he u x) * g x)
    {g' : M → ℍ[ℝ]} (hg' : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g') (hg1' : ∀ x, normSq (g' x) = 1)
    (h' : ∀ x, imQ (direction he u' x) = star (g' x) * imQ (direction he u x) * g' x)
    {c d d' : Configuration he}
    (hd : ∀ᵐ x ∂frameVolume e,
      (d.1 x).1 = ((c.1 x).1.1 * g x, (c.1 x).1.2 + conjugationForm he u g x))
    (hd' : ∀ᵐ x ∂frameVolume e,
      (d'.1 x).1 = ((c.1 x).1.1 * g' x, (c.1 x).1.2 + conjugationForm he u g' x)) :
    GaugeEquivalent he u' d d' := by
  have hdir := contMDiff_direction he u' hu'.1 hu'.2
  have hn : ∀ x, direction he u' x ⬝ᵥ direction he u' x = 1 := fun x =>
    dotProduct_direction_self he u' (hu'.2 x)
  have h1 : ∀ x, g x * star (g x) = 1 := fun x => by
    rw [Quaternion.self_mul_star, hg1, Quaternion.coe_one]
  have hc : Cylinder.IsConjugate he (u, fun _ => ((1 : ℍ[ℝ]), (0 : Fin 3 → ℝ)))
      (u', fun x => (g x, conjugationForm he u g x)) :=
    ⟨g, hg, hg1, h, fun x => by simp⟩
  have hc' : Cylinder.IsConjugate he (u, fun _ => ((1 : ℍ[ℝ]), (0 : Fin 3 → ℝ)))
      (u', fun x => (g' x, conjugationForm he u g' x)) :=
    ⟨g', hg', hg1', h', fun x => by simp⟩
  obtain ⟨γ, hγ, hγ1, hff⟩ := (Cylinder.isConjugate_self_iff hdir hn).1 (hc.symm.trans hc')
  refine ⟨γ, isGaugeTransformation_of_smooth he hγ hγ1, hu', fun i => frameDeriv e i γ,
    fun i => isWeakFrameDeriv_frameDeriv he i (hγ.of_le (by simp)), ?_⟩
  filter_upwards [hd, hd'] with x hx hx'
  rw [Complex.inv_eq_conj (hγ1 x)]
  obtain ⟨h2, h3⟩ := hff x
  refine ⟨?_, fun i => ?_⟩
  · simp only [hx, hx', spinorSMul_conj_eq_mul_phaseQ] at h2 ⊢
    rw [h2, mul_assoc]
  · have h4 : ((d'.1 x).1.2 i) = (c.1 x).1.2 i + conjugationForm he u g' x i := by rw [hx']; rfl
    have h5 : ((d.1 x).1.2 i) = (c.1 x).1.2 i + conjugationForm he u g x i := by rw [hx]; rfl
    have h6 : conjugationForm he u g' x i =
        conjugationForm he u g x i + 2 * (starRingEnd ℂ (γ x) * frameDeriv e i γ x).im := h3 i
    rw [h4, h5, h6, add_assoc]


/-- **The kernel and the sign correspond** under the multiplication by a conjugating map. -/
theorem injective_iff_and_monopoleSign_eq_of_conjugation (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)) ∧ ∀ x, u' x ≠ 0)
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ x, normSq (g x) = 1)
    (h : ∀ x, imQ (direction he u' x) = star (g x) * imQ (direction he u x) * g x)
    {c d : Configuration he}
    (hd : ∀ᵐ x ∂frameVolume e,
      (d.1 x).1 = ((c.1 x).1.1 * g x, (c.1 x).1.2 + conjugationForm he u g x)) :
    (Function.Injective (linearization he u (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2)) ↔
      Function.Injective (linearization he u' (fun x => (d.1 x).1.1) (fun x => (d.1 x).1.2))) ∧
    monopoleSign he u' d = monopoleSign he u c := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hfin : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have hdir := contMDiff_direction he u hu.1 hu.2
  have hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1 := fun x =>
    dotProduct_direction_self he u (hu.2 x)
  have hdg : ∀ j, Continuous (frameDeriv e j g) := fun j =>
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he j) hg).continuous
  have hq : ∀ᵐ x ∂frameVolume e, normSq (g x) = 1 := ae_of_all _ hg1
  have hqm : MemLp g 2 (frameVolume e) :=
    hg.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hw : ∀ j, IsWeakFrameDeriv he j g (frameDeriv e j g) ∧
      MemLp (frameDeriv e j g) 2 (frameVolume e) ∧ MemLp (frameDeriv e j g) 4 (frameVolume e) :=
    fun j => ⟨isWeakFrameDeriv_frameDeriv he j (hg.of_le (by simp)),
      (hdg j).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      (hdg j).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩
  have hsym : ∀ t : ℝ, ∀ᵐ x ∂frameVolume e, ∀ J,
      linearizationSymbol he u' x (t • (d.1 x).1.1) (d.1 x).1.2
          (tripleMulJet (g x) (fun j => frameDeriv e j g x) J) =
        ((linearizationSymbol he u x (t • (c.1 x).1.1) (c.1 x).1.2 J).1 * g x,
          (linearizationSymbol he u x (t • (c.1 x).1.1) (c.1 x).1.2 J).2) := fun t => by
    filter_upwards [hd] with x hx J
    rw [hx, ← smul_mul_assoc]
    exact linearizationSymbol_conjugation hdir hn hg hg1 h x _ _ J
  refine ⟨?_, monopoleSign_eq_of_symbol hE hu hu' hq hqm hw hsym⟩
  have h1 := eigenspace_linearizationOperator_eq_map_of_intertwining
    (isIntertwining_of_symbol hE hq hqm hw (hsym 1)) 0
  simp only [one_smul] at h1
  rw [← eigenspace_linearizationOperator_zero_eq_bot_iff he,
    ← eigenspace_linearizationOperator_zero_eq_bot_iff he, h1,
    Submodule.map_eq_bot_iff]

end SeibergWitten
