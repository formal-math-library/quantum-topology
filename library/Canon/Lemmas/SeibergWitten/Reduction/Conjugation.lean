/-
Suitability and the count depend on the vector field only through its spin-c structure.
-/
import Canon.Lemmas.SeibergWitten.HomologousConjugation
import Canon.Lemmas.SeibergWitten.Reduction.Conjugation.Basic
import Canon.Lemmas.SeibergWitten.Reduction.SpinorMultiplication
import Canon.Lemmas.SeibergWitten.Reduction.Transport
import Canon.Lemmas.SeibergWitten.DirectionHomotopy
import Canon.Lemmas.SeibergWitten.FrameTransport.Jets
import Canon.Lemmas.SeibergWitten.SpinorConjugation

/-!
# Change of the field inside one spin-c structure

If a smooth map `g` to the unit quaternions conjugates the direction of `u` to that of `u'`, then
right multiplication of spinors by `g` carries the complex structure, the Hermitian product, the
quadratic map and the linearised operator of `u` to those of `u'`.  So it carries suitable
perturbations, gauge orbits, signs and counts of `u` to those of `u'`.

## Main results

* `SeibergWitten.linearizationSymbol_conjugation`: the linearised operator at a point.
* `SeibergWitten.restrictedPerturbations_eq_of_conjugation`: the restricted perturbations.
* `SeibergWitten.isSuitable_and_isMonopoleCount_iff_of_homologous`: suitability and the count.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory Matrix Filter Module

noncomputable section

namespace SeibergWitten

section Algebra

/-- Multiplication by `G` preserves the Hermitian products. -/
theorem spinorInner_conjVec_mul {G : ℍ[ℝ]} (hG : normSq G = 1) (n : Fin 3 → ℝ) (ψ φ : ℍ[ℝ]) :
    spinorInner (conjVec G n) (ψ * G) (φ * G) = spinorInner n ψ φ := by
  have h : ∀ p q : ℍ[ℝ], p * G * star (q * G) = p * star q := fun p q => by
    rw [star_mul, mul_assoc, ← mul_assoc G, Quaternion.self_mul_star, hG, Quaternion.coe_one,
      one_mul]
  simp only [spinorInner, spinorSMul_conjVec_mul hG, h]

/-- Multiplication by `G` preserves the polarised quadratic maps. -/
theorem quadraticPolar_conjVec_mul {G : ℍ[ℝ]} (hG : normSq G = 1) (n v : Fin 3 → ℝ)
    (ψ φ : ℍ[ℝ]) : quadraticPolar (conjVec G n) (ψ * G) (φ * G) v = quadraticPolar n ψ φ v := by
  simp only [quadraticPolar, quadratic, clifford, ← add_mul, ← sub_mul, ← mul_assoc,
    spinorInner_conjVec_mul hG]

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u u' : (x : M) → TangentSpace I x} {g : M → ℍ[ℝ]}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- **The linearised operator at a point** commutes with the multiplication by `g`. -/
theorem linearizationSymbol_conjugation
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1)
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ x, normSq (g x) = 1)
    (h : ∀ x, imQ (direction he u' x) = star (g x) * imQ (direction he u x) * g x)
    (x : M) (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    linearizationSymbol he u' x (ψ * g x) (a + conjugationForm he u g x)
        (tripleMulJet (g x) (fun j => frameDeriv e j g x) J) =
      ((linearizationSymbol he u x ψ a J).1 * g x, (linearizationSymbol he u x ψ a J).2) := by
  have hd := direction_eq_conjVec h x
  have hdirac := congrArg Prod.fst (seibergWittenAt_conjugationJet hdir hn hg hg1 h 0 x
    ((J.1.1, a), fun j => ((J.2 j).1, 0)))
  simp only [seibergWittenAt, conjugationJet] at hdirac
  refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
  · simp only [linearizationSymbol, linearizationSpinor, tripleMulJet, hdirac, hd, clifford,
      ← mul_assoc, spinorSMul_conjVec_mul (hg1 x), add_mul, sub_mul, smul_mul_assoc]
  · simp only [linearizationSymbol, linearizationForm, tripleMulJet, hd,
      quadraticPolar_conjVec_mul (hg1 x)]
  · simp only [linearizationSymbol, linearizationFunction, tripleMulJet, hd,
      spinorInner_conjVec_mul (hg1 x)]

variable [T2Space M] [CompactSpace M]

/-- One half of the comparison of the restricted perturbations. -/
theorem exists_flat_of_conjugation
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1)
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ x, normSq (g x) = 1)
    (h : ∀ x, imQ (direction he u' x) = star (g x) * imQ (direction he u x) * g x)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (ha : ∃ a : ↥(frameSobolevJets (Fin 3 → ℝ) he), ∀ᵐ x ∂frameVolume e, ∀ i : Fin 3,
      curvature he u x (a.1 x).1 (a.1 x).2 (i + 1) (i + 2)
        + η x ![e (i + 1) x, e (i + 2) x] = 0) :
    ∃ a : ↥(frameSobolevJets (Fin 3 → ℝ) he), ∀ᵐ x ∂frameVolume e, ∀ i : Fin 3,
      curvature he u' x (a.1 x).1 (a.1 x).2 (i + 1) (i + 2)
        + η x ![e (i + 1) x, e (i + 2) x] = 0 := by
  obtain ⟨a, ha⟩ := ha
  have := isLocallyFiniteMeasure_frameVolume he
  have hθ := contMDiff_conjugationForm hdir hg
  have hE : ∀ k, ContMDiff I I.tangent ∞ fun x => (⟨x, e k x⟩ : TangentBundle I M) :=
    fun k => contMDiff_totalSpace_of_isLocalFrameOn he k
  have hmem : MemLp (fun x => a.1 x) 2 (frameVolume e) := Lp.memLp a.1
  set F : M → (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) := fun x =>
    ((a.1 x).1 + conjugationForm he u g x,
      fun j => (a.1 x).2 j + frameDeriv e j (conjugationForm he u g) x)
  have hF : MemLp F 2 (frameVolume e) := memLp_prod_iff.mpr
    ⟨hmem.fst.add (hθ.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      memLp_pi_iff.mpr fun j => ((memLp_pi_iff.mp hmem.snd) j).add
        ((contMDiff_frameDeriv (hE j) hθ).continuous.memLp_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))⟩
  have hw : ∀ j, IsWeakFrameDeriv he j (fun x => (F x).1) (fun x => (F x).2 j) := fun j =>
    (a.2 j).add (isWeakFrameDeriv_frameDeriv he j (hθ.of_le (by simp)))
  refine ⟨sobolevJetOf he F hF hw, ?_⟩
  filter_upwards [ha, sobolevJetOf_ae he F hF hw] with x hx hx' i
  rw [hx', curvature_conjugationForm hdir hn hg hg1 h]
  exact hx i

/-- **The restricted perturbations depend only on the spin-c structure.** -/
theorem restrictedPerturbations_eq_of_conjugation
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ x, normSq (g x) = 1)
    (h : ∀ x, imQ (direction he u' x) = star (g x) * imQ (direction he u x) * g x) (k : ℕ) :
    restrictedPerturbations he u k = restrictedPerturbations he u' k := by
  have hdir := contMDiff_direction he u hu.1 hu.2
  have hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1 := fun x =>
    dotProduct_direction_self he u (hu.2 x)
  have hn' : ∀ x, direction he u' x ⬝ᵥ direction he u' x = 1 := fun x => by
    rw [direction_eq_conjVec h, conjVec_dotProduct_conjVec, hg1, hn, one_pow, one_mul]
  have h' : ∀ x, imQ (direction he u x) =
      star (star (g x)) * imQ (direction he u' x) * star (g x) := fun x => by
    have h1 : g x * star (g x) = 1 := by rw [Quaternion.self_mul_star, hg1, Quaternion.coe_one]
    rw [h, star_star, ← mul_assoc, ← mul_assoc, h1, one_mul, mul_assoc, h1, mul_one]
  ext η
  refine and_congr_right fun _ => not_congr ⟨exists_flat_of_conjugation hdir hn hg hg1 h,
    exists_flat_of_conjugation (contMDiff_direction_conj hdir hg h) hn'
      (contMDiff_star_quaternion hg) (fun x => by rw [Quaternion.normSq_star, hg1]) h'⟩

omit [T2Space M] [CompactSpace M] in
/-- A gauge image is carried to a gauge image by the multiplication by `g`. -/
theorem isGaugeImage_iff_of_conjugation (hg1 : ∀ x, normSq (g x) = 1)
    (h : ∀ x, imQ (direction he u' x) = star (g x) * imQ (direction he u x) * g x) {γ : M → ℂ}
    {c c' d d' : Configuration he}
    (hd : ∀ᵐ x ∂frameVolume e,
      (d.1 x).1 = ((c.1 x).1.1 * g x, (c.1 x).1.2 + conjugationForm he u g x))
    (hd' : ∀ᵐ x ∂frameVolume e,
      (d'.1 x).1 = ((c'.1 x).1.1 * g x, (c'.1 x).1.2 + conjugationForm he u g x)) :
    IsGaugeImage he u γ c c' ↔ IsGaugeImage he u' γ d d' := by
  refine exists_congr fun dγ => and_congr_right fun _ => Filter.eventually_congr ?_
  filter_upwards [hd, hd'] with x hx hx'
  have hne : g x ≠ 0 := fun h0 => by simpa [h0] using hg1 x
  simp only [hx, hx', direction_eq_conjVec h x, spinorSMul_conjVec_mul (hg1 x),
    mul_left_inj' hne, Pi.add_apply]
  refine and_congr_right fun _ => forall_congr' fun i => ⟨fun h1 => ?_, fun h1 => ?_⟩ <;> linarith

/-- **The bijection of configurations of two conjugate directions**: spinors are multiplied by
`g` and one-forms moved by the form of `g`; it carries the monopoles of every perturbation to
monopoles. -/
theorem exists_configurationEquiv_of_conjugation
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1)
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ x, normSq (g x) = 1)
    (h : ∀ x, imQ (direction he u' x) = star (g x) * imQ (direction he u x) * g x) :
    ∃ R : Configuration he ≃ Configuration he, ∀ c : Configuration he,
      (∀ᵐ x ∂frameVolume e,
        ((R c).1 x).1 = ((c.1 x).1.1 * g x, (c.1 x).1.2 + conjugationForm he u g x)) ∧
      ∀ η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
        IsMonopole he u η c ↔ IsMonopole he u' η (R c) := by
  choose F hF using fun c => exists_configuration_conjugationJet hdir hg c
  choose G hG using fun c => exists_configuration_conjugationJet (he := he)
    (contMDiff_direction_conj hdir hg h) (contMDiff_star_quaternion hg) c
  have hgg : ∀ x, g x * star (g x) = 1 ∧ star (g x) * g x = 1 := fun x => by
    simp [Quaternion.self_mul_star, Quaternion.star_mul_self, hg1]
  have hform := conjugationForm_star hg hg1 h
  refine ⟨⟨F, G, fun c => configuration_ext_fst ?_, fun c => configuration_ext_fst ?_⟩,
    fun c => ⟨(hF c).mono fun x hx => by simp only [Equiv.coe_fn_mk, hx]; rfl, fun η => ?_⟩⟩
  · filter_upwards [hG (F c), hF c] with x hx hx'
    simp [hx, hx', conjugationJet, mul_assoc, (hgg x).1, hform]
  · filter_upwards [hF (G c), hG c] with x hx hx'
    simp [hx, hx', conjugationJet, mul_assoc, (hgg x).2, hform]
  · refine eventually_congr ((hF c).mono fun x hx => ?_)
    simp only [Equiv.coe_fn_mk, hx, seibergWittenAt_conjugationJet hdir hn hg hg1 h η x (c.1 x),
      Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, mul_eq_zero]
    exact and_congr_left fun _ => (or_iff_left fun h0 => by simpa [h0] using hg1 x).symm

/-- **Suitability and the count depend only on the spin-c structure of the field.** -/
theorem isSuitable_and_isMonopoleCount_iff_of_homologous (hE : finrank ℝ E = 3)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0)
    (hu' : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)))
    (hu'0 : ∀ x, u' x ≠ 0) (h : SmoothEulerStructure.Homologous I u u') (k : ℕ)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (IsSuitable he u k η ↔ IsSuitable he u' k η) ∧
      ∀ n, IsMonopoleCount he u η n ↔ IsMonopoleCount he u' η n := by
  obtain ⟨g, hg, hg1, hgc⟩ := exists_conjugating_of_homologous he hu hu0 hu' hu'0 h
  have hdir := contMDiff_direction he u hu hu0
  have hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1 := fun x =>
    dotProduct_direction_self he u (hu0 x)
  obtain ⟨R, hR⟩ := exists_configurationEquiv_of_conjugation hdir hn hg hg1 hgc
  have := isLocallyFiniteMeasure_frameVolume he
  have hfin : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have hdg : ∀ j, Continuous (frameDeriv e j g) := fun j =>
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he j) hg).continuous
  have hq : ∀ᵐ x ∂frameVolume e, normSq (g x) = 1 := ae_of_all _ hg1
  have hqm : MemLp g 2 (frameVolume e) :=
    hg.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hd : ∀ j, IsWeakFrameDeriv he j g (frameDeriv e j g) ∧
      MemLp (frameDeriv e j g) 2 (frameVolume e) ∧ MemLp (frameDeriv e j g) 4 (frameVolume e) :=
    fun j => ⟨isWeakFrameDeriv_frameDeriv he j (hg.of_le (by simp)),
      (hdg j).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      (hdg j).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩
  have hsym : ∀ (c : Configuration he) (t : ℝ), ∀ᵐ x ∂frameVolume e, ∀ J,
      linearizationSymbol he u' x (t • ((R c).1 x).1.1) ((R c).1 x).1.2
          (tripleMulJet (g x) (fun j => frameDeriv e j g x) J) =
        ((linearizationSymbol he u x (t • (c.1 x).1.1) (c.1 x).1.2 J).1 * g x,
          (linearizationSymbol he u x (t • (c.1 x).1.1) (c.1 x).1.2 J).2) := by
    intro c t
    filter_upwards [(hR c).1] with x hx J
    rw [hx, ← smul_mul_assoc]
    exact linearizationSymbol_conjugation hdir hn hg hg1 hgc x _ _ J
  have hgauge : ∀ c c', GaugeEquivalent he u c c' ↔ GaugeEquivalent he u' (R c) (R c') :=
    fun c c' => exists_congr fun γ => and_congr_right fun _ =>
      and_congr (iff_of_true ⟨hu, hu0⟩ ⟨hu', hu'0⟩)
        (isGaugeImage_iff_of_conjugation hg1 hgc (hR c).1 (hR c').1)
  have hirr : ∀ c, IsIrreducible he u c ↔ IsIrreducible he u' (R c) := fun c =>
    and_congr_right fun _ => and_congr (iff_of_true ⟨hu, hu0⟩ ⟨hu', hu'0⟩)
      (forall_congr' fun γ => imp_congr_left (and_congr_right fun _ =>
        and_congr (iff_of_true ⟨hu, hu0⟩ ⟨hu', hu'0⟩)
          (isGaugeImage_iff_of_conjugation hg1 hgc (hR c).1 (hR c).1)))
  refine ⟨isSuitable_iff_of_equiv R ⟨hu, hu0⟩ ⟨hu', hu'0⟩
      (by rw [restrictedPerturbations_eq_of_conjugation ⟨hu, hu0⟩ hg hg1 hgc])
      (fun c => (hR c).2 η) (fun c => and_congr ((hR c).2 η) (and_congr (hirr c) ?_)) hgauge,
    isMonopoleCount_iff_of_equiv R ⟨hu, hu0⟩ ⟨hu', hu'0⟩ (fun c => (hR c).2 η) hgauge
      fun c => monopoleSign_eq_of_symbol hE ⟨hu, hu0⟩ ⟨hu', hu'0⟩ hq hqm hd (hsym c)⟩
  have h1 := invertible_iff_of_symbol hE hq hqm hd (hsym c 1)
  simpa only [one_smul] using h1

end SeibergWitten
