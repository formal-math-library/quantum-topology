import Canon.Lemmas.Port.Notions.Knot.LinkingNumber
import Canon.Lemmas.Port.Knot.GaussIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.Int

/-!
# Properties of the linking number

Integrality, symmetry, change of sign under reversal and invariance under deformations through
disjoint loops.
-/

noncomputable section

open Set MeasureTheory
open scoped Topology

namespace Port

variable {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The Gauss integral through the integrand of `Port.GaussIntegral`. -/
lemma gaussLinkingIntegral_eq_density (γ δ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    gaussLinkingIntegral γ δ =
      (4 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, GaussIntegral.density γ δ s t :=
  rfl

lemma AreDisjointLoops.exists_int_gaussLinkingIntegral (h : AreDisjointLoops γ δ) :
    ∃ k : ℤ, gaussLinkingIntegral γ δ = k := by
  obtain ⟨k, hk⟩ := GaussIntegral.exists_int_integral_density h.contDiff_left h.contDiff_right
    h.periodic_left h.periodic_right h.apply_ne
  refine ⟨k, ?_⟩
  rw [gaussLinkingIntegral_eq_density, hk]
  field_simp

lemma linkingNumber_cast (h : AreDisjointLoops γ δ) :
    (linkingNumber h : ℝ) = gaussLinkingIntegral γ δ := by
  obtain ⟨k, hk⟩ := h.exists_int_gaussLinkingIntegral
  rw [linkingNumber, hk, round_intCast]

lemma linkingNumber_eq_of_eq_intCast (h : AreDisjointLoops γ δ) {k : ℤ}
    (hk : gaussLinkingIntegral γ δ = k) : linkingNumber h = k := by
  rw [linkingNumber, hk, round_intCast]

lemma AreDisjointLoops.symm (h : AreDisjointLoops γ δ) : AreDisjointLoops δ γ :=
  ⟨h.contDiff_right, h.contDiff_left, h.periodic_right, h.periodic_left,
    fun s t e => h.apply_ne t s e.symm⟩

lemma gaussLinkingIntegral_comm (h : AreDisjointLoops γ δ) :
    gaussLinkingIntegral δ γ = gaussLinkingIntegral γ δ := by
  have hc := GaussIntegral.continuous_density h.contDiff_left h.contDiff_right h.apply_ne
  have hi : IntegrableOn (Function.uncurry fun t s => GaussIntegral.density γ δ s t)
      (uIoc (0 : ℝ) 1 ×ˢ uIoc (0 : ℝ) 1) :=
    (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hd : ∀ s t, GaussIntegral.density δ γ t s = GaussIntegral.density γ δ s t := fun s t => by
    rw [GaussIntegral.density, GaussIntegral.density, norm_sub_rev]
    congr 1
    simp [Matrix.det_fin_three]
    ring
  rw [gaussLinkingIntegral_eq_density, gaussLinkingIntegral_eq_density,
    intervalIntegral_intervalIntegral_swap hi]
  simp only [hd]

/-- The Gauss integral is constant along a deformation of two loops through disjoint loops. -/
lemma gaussLinkingIntegral_eq_of_homotopy {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {Γ Δ : X → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hΓ : Continuous fun p : X × ℝ => Γ p.1 p.2)
    (hΓ' : Continuous fun p : X × ℝ => deriv (Γ p.1) p.2)
    (hΔ : Continuous fun p : X × ℝ => Δ p.1 p.2)
    (hΔ' : Continuous fun p : X × ℝ => deriv (Δ p.1) p.2)
    (h : ∀ x, AreDisjointLoops (Γ x) (Δ x)) (x y : X) :
    gaussLinkingIntegral (Γ x) (Δ x) = gaussLinkingIntegral (Γ y) (Δ y) := by
  have hd : Continuous fun p : (X × ℝ) × ℝ =>
      GaussIntegral.density (Γ p.1.1) (Δ p.1.1) p.2 p.1.2 := by
    simp only [GaussIntegral.density, Matrix.det_fin_three]
    refine Continuous.div ?_ ?_ fun p =>
      pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 ((h p.1.1).apply_ne _ _)))
    · have h1 : Continuous fun p : (X × ℝ) × ℝ => deriv (Γ p.1.1) p.2 :=
        hΓ'.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
      have h2 : Continuous fun p : (X × ℝ) × ℝ => deriv (Δ p.1.1) p.1.2 :=
        hΔ'.comp continuous_fst
      have h3 : Continuous fun p : (X × ℝ) × ℝ => Γ p.1.1 p.2 :=
        hΓ.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
      have h4 : Continuous fun p : (X × ℝ) × ℝ => Δ p.1.1 p.1.2 := hΔ.comp continuous_fst
      simp only [Matrix.of_apply, Matrix.cons_val]
      fun_prop
    · exact (((hΓ.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).sub
        (hΔ.comp continuous_fst)).norm).pow 3
  have hinner : Continuous fun p : X × ℝ =>
      ∫ s in (0 : ℝ)..1, GaussIntegral.density (Γ p.1) (Δ p.1) s p.2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : X × ℝ) s => GaussIntegral.density (Γ p.1) (Δ p.1) s p.2) hd 0 1
  have hG : Continuous fun x => gaussLinkingIntegral (Γ x) (Δ x) := by
    simp only [gaussLinkingIntegral_eq_density]
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x t => ∫ s in (0 : ℝ)..1, GaussIntegral.density (Γ x) (Δ x) s t) hinner 0 1).const_mul
      _
  have hk : Continuous fun x => linkingNumber (h x) := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
    simpa [Function.comp_def, linkingNumber_cast] using hG
  rw [← linkingNumber_cast (h x), ← linkingNumber_cast (h y), PreconnectedSpace.constant ‹_› hk]

end Port
