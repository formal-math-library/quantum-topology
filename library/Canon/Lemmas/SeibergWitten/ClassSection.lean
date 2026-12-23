/-
Sections of the spinor bundle from the class of a field.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Phase
import Canon.Lemmas.SeibergWitten.LargeField.LocalSection
import Canon.Lemmas.SeibergWitten.SectionClass

/-!
# Sections from the class

Let `G` be a field on a three-manifold, and `u` a field without zeros. A spinor on which `G` acts
by its length, for the complex structure of the direction of `u`, is given near a closed set `Z` and
has its zeros in `Z`. If all fields with such a spinor without zeros off a neighbourhood of `Z` have
the class of `u`, then the given spinor, times a phase, extends to the manifold without other zeros.

It is continued by a constant, as a spinor for the complex structure of another field: the unit
field that `G` and the spinor determine. As this field has the class of `u`, a map to the unit
quaternions conjugates it to the direction of `u`, and carries the spinors to each other.

## Main results

* `SeibergWitten.exists_section_of_homologous`
-/

open Filter Manifold Matrix Quaternion Set Topology
open SeibergWitten.Cylinder SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten

variable {M : Type} [TopologicalSpace M]

/-- A constant that no positive multiple of the section cancels near `Z`. -/
private theorem exists_forall_add_smul_ne_zero {G n : M → Fin 3 → ℝ} (hG : Continuous G)
    (hn : Continuous n) {Z : Set M} {s₀ : M → ℍ[ℝ]}
    (h₀ : ∀ᶠ y in 𝓝ˢ Z, imQ (G y) * s₀ y = √(G y ⬝ᵥ G y) • (s₀ y * imQ (n y))) {p : ℍ[ℝ]}
    (hp : ∀ y ∈ Z, G y ≠ 0 → imQ (G y) * p ≠ √(G y ⬝ᵥ G y) • (p * imQ (n y)))
    (h0 : ∀ y, G y = 0 → ∃ w : ℍ[ℝ], 0 < ⟪p, w⟫ ∧ ∀ᶠ z in 𝓝 y, 0 ≤ ⟪s₀ z, w⟫) :
    ∃ p' : ℍ[ℝ], p' ≠ 0 ∧ ∀ᶠ y in 𝓝ˢ Z, ∀ c : ℝ, 0 ≤ c → p' + c • s₀ y ≠ 0 := by
  obtain rfl | ⟨y₀, hy₀⟩ := Z.eq_empty_or_nonempty
  · exact ⟨1, one_ne_zero, by simp⟩
  have h1 : ∀ᶠ y in 𝓝ˢ Z, ∀ c : ℝ, 0 ≤ c → p + c • s₀ y ≠ 0 := by
    rw [eventually_nhdsSet_iff_forall] at h₀ ⊢
    intro y hy
    by_cases hy0 : G y = 0
    · obtain ⟨w, hw, hw'⟩ := h0 y hy0
      filter_upwards [hw'] with z hz c hc h
      have h2 : ⟪p + c • s₀ z, w⟫ = 0 := by rw [h, inner_zero_left]
      rw [inner_add_left, real_inner_smul_left] at h2
      linarith [mul_nonneg hc hz]
    · have hc : Continuous fun z =>
          imQ (G z) * p - √(G z ⬝ᵥ G z) • (p * imQ (n z)) :=
        ((imQCLM.continuous.comp hG).mul continuous_const).sub
          ((Continuous.sqrt (hG.dotProduct hG)).smul
            (continuous_const.mul (imQCLM.continuous.comp hn)))
      filter_upwards [h₀ y hy, hc.continuousAt.eventually_ne (sub_ne_zero.2 (hp y hy hy0))]
        with z hz hz' c _ h
      refine hz' ?_
      rw [eq_neg_of_add_eq_zero_left h, mul_neg, neg_mul, mul_smul_comm, hz, smul_mul_assoc,
        smul_neg, smul_comm, sub_self]
  refine ⟨p, fun h => ?_, h1⟩
  by_cases hy0 : G y₀ = 0
  · obtain ⟨w, hw, -⟩ := h0 y₀ hy0
    rw [h, inner_zero_left] at hw
    exact hw.false
  · exact hp y₀ hy₀ hy0 (by simp [h])

variable [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : M) → TangentSpace (𝓡 3) x}

/-- **The section from the class.** A section near `Z` extends without other zeros, up to a phase,
if all fields with a section off a neighbourhood of `Z` have the class of `u`. -/
theorem exists_section_of_homologous {G : M → Fin 3 → ℝ}
    (hG : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ G)
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))
    (hu0 : ∀ x, u x ≠ 0) {Z V : Set M} (hZ : IsClosed Z) (hZV : Z ⊆ V)
    (hclass : ∀ u₁ : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u₁ x⟩ : TangentBundle (𝓡 3) M)) →
        (∀ x, u₁ x ≠ 0) → ∀ U s₁, Vᶜ ⊆ U → IsSectionOn he u₁ G U s₁ →
          SmoothEulerStructure.Homologous (𝓡 3) u₁ u)
    {s₀ : M → ℍ[ℝ]} (h₀ : ∀ᶠ y in 𝓝ˢ Z,
      imQ (G y) * s₀ y = √(G y ⬝ᵥ G y) • (s₀ y * imQ (direction he u y)) ∧
        (G y ≠ 0 → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s₀ y) ∧ (s₀ y = 0 → y ∈ Z)) {p : ℍ[ℝ]}
    (hp : ∀ y ∈ Z, G y ≠ 0 →
      imQ (G y) * p ≠ √(G y ⬝ᵥ G y) • (p * imQ (direction he u y)))
    (h0 : ∀ y, G y = 0 → y ∈ Z ∧ ∃ w : ℍ[ℝ], 0 < ⟪p, w⟫ ∧ ∀ᶠ z in 𝓝 y, 0 ≤ ⟪s₀ z, w⟫) :
    ∃ (s : M → ℍ[ℝ]) (f : M → ℂ), (∀ y, G y ≠ 0 → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s y) ∧
      (∀ y, imQ (G y) * s y = √(G y ⬝ᵥ G y) • (s y * imQ (direction he u y))) ∧
      (∀ y, s y = 0 → y ∈ Z) ∧ ∀ᶠ y in 𝓝ˢ Z, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ f y ∧ ‖f y‖ = 1 ∧
        s y = spinorSMul (direction he u y) (f y) (s₀ y) := by
  classical
  set n : M → Fin 3 → ℝ := direction he u with hndef
  have hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n := contMDiff_direction he u hu hu0
  have hn1 (y : M) : n y ⬝ᵥ n y = 1 := dotProduct_direction_self he u (hu0 y)
  -- the constant
  obtain ⟨p', hp'0, hp'⟩ := exists_forall_add_smul_ne_zero hG.continuous hn.continuous
    (h₀.mono fun y hy => hy.1) hp fun y hy => (h0 y hy).2
  -- the cut-off
  obtain ⟨O, hO, hZO, hO'⟩ := eventually_nhdsSet_iff_exists.1 (h₀.and hp')
  obtain ⟨O₁, hO₁, hZO₁, hO₁O⟩ := normal_exists_closure_subset hZ hO hZO
  obtain ⟨χ, hχ1, hχ0, hχI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) (𝓡 3) hZ
    (hZO₁.trans (interior_maximal Subset.rfl hO₁))
  set q : M → ℍ[ℝ] := fun y => (1 - χ y) • p' + χ y • s₀ y with hq
  have hq1 : ∀ᶠ y in 𝓝ˢ Z, q y = s₀ y := hχ1.mono fun y hy => by simp [hq, hy]
  have hq0 : ∀ y, q y = 0 → y ∈ Z := fun y hy => by
    by_cases hyO : y ∈ O
    · obtain ⟨⟨-, -, h1⟩, h2⟩ := hO' y hyO
      obtain h3 | h3 := (hχI y).2.eq_or_lt
      · exact h1 (by simpa [hq, h3] using hy)
      · refine (h2 (χ y / (1 - χ y)) (div_nonneg (hχI y).1 (sub_pos.2 h3).le) ?_).elim
        have h4 : (1 - χ y)⁻¹ • q y = 0 := by rw [hy, smul_zero]
        rwa [hq, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ (sub_pos.2 h3).ne', one_smul,
          inv_mul_eq_div] at h4
    · refine (hp'0 ?_).elim
      simpa [hq, hχ0 y fun h => hyO (hO₁O (subset_closure h))] using hy
  have hqs : ∀ y, G y ≠ 0 → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q y := fun y hy => by
    by_cases hyO : y ∈ O
    · exact ((contMDiffAt_const.sub χ.contMDiff.contMDiffAt).smul contMDiffAt_const).add
        (χ.contMDiff.contMDiffAt.smul ((hO' y hyO).1.2.1 hy))
    · refine (contMDiffAt_const (c := p')).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h => hyO (hO₁O h)] with z hz
      simp [hq, hχ0 z fun h => hz (subset_closure h)]
  -- the other field
  have hG0 : ∀ y ∉ Z, 0 < G y ⬝ᵥ G y := fun y hy =>
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _).lt_of_ne fun h =>
      hy (h0 y (dotProduct_self_eq_zero.1 h.symm)).1
  have hN0 : ∀ y ∉ Z, 0 < normSq (q y) := fun y hy =>
    normSq_nonneg.lt_of_ne fun h => hy (hq0 y (normSq_eq_zero.1 h.symm))
  set m : M → Fin 3 → ℝ := fun y => if y ∈ Z then n y else
    (normSq (q y) * √(G y ⬝ᵥ G y))⁻¹ • conjVec (q y) (G y) with hm
  have hmq : ∀ y ∉ Z, imQ (G y) * q y = √(G y ⬝ᵥ G y) • (q y * imQ (m y)) := fun y hy => by
    have h1 := hN0 y hy
    have h2 := Real.sqrt_pos.2 (hG0 y hy)
    rw [hm]
    simp only [if_neg hy]
    rw [imQ_smul, imQ_conjVec, mul_smul_comm, ← mul_assoc, ← mul_assoc, self_mul_star,
      coe_mul_eq_smul, smul_mul_assoc, smul_smul, smul_smul]
    rw [show √(G y ⬝ᵥ G y) * (normSq (q y) * √(G y ⬝ᵥ G y))⁻¹ * normSq (q y) = 1 by
      field_simp, one_smul]
  have hm1 : ∀ y, m y ⬝ᵥ m y = 1 := fun y => by
    by_cases hy : y ∈ Z
    · simp only [hm, if_pos hy, hn1]
    · have h1 := hN0 y hy
      have h2 := hG0 y hy
      have h3 := Real.sqrt_pos.2 h2
      simp only [hm, if_neg hy, smul_dotProduct, dotProduct_smul, conjVec_dotProduct_conjVec,
        smul_eq_mul]
      field_simp
      rw [Real.sq_sqrt h2.le]
  have hmn : ∀ᶠ y in 𝓝ˢ Z, m y = n y := by
    filter_upwards [hq1, h₀] with y hy hy'
    by_cases hyZ : y ∈ Z
    · simp only [hm, if_pos hyZ]
    · have h1 := hmq y hyZ
      rw [hy, hy'.1] at h1
      have h2 := mul_left_cancel₀ (fun h => hyZ (hy'.2.2 h))
        (smul_right_injective _ (Real.sqrt_pos.2 (hG0 y hyZ)).ne' h1)
      rw [← imVec_imQ (m y), ← h2, imVec_imQ]
  have hms : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m := fun y => by
    by_cases hy : y ∈ Z
    · exact (hn y).congr_of_eventuallyEq (eventually_nhdsSet_iff_forall.1 hmn y hy)
    · have h1 : ContDiff ℝ ∞ fun p : ℍ[ℝ] × (Fin 3 → ℝ) => conjVec p.1 p.2 :=
        imVecCLM.contDiff.comp (((starQuaternionCLM.contDiff.comp contDiff_fst).mul
          (imQCLM.contDiff.comp contDiff_snd)).mul contDiff_fst)
      have h2 (z : M) : ∑ j, conjVec (q z) (G z) j ^ 2 = normSq (q z) ^ 2 * (G z ⬝ᵥ G z) := by
        rw [← dotProduct_self_eq_sum_sq, conjVec_dotProduct_conjVec]
      refine (((contDiffAt_inv_sqrt_smul (y := conjVec (q y) (G y)) ?_).comp (q y, G y)
        h1.contDiffAt).comp_contMDiffAt (f := fun z => (q z, G z)) (x := y)
          ((hqs y fun h => hy (h0 y h).1).prodMk_space (hG y))).congr_of_eventuallyEq ?_
      · rw [h2]
        exact (mul_pos (pow_pos (hN0 y hy) 2) (hG0 y hy)).ne'
      · filter_upwards [hZ.isOpen_compl.mem_nhds hy] with z hz
        simp only [hm, if_neg hz, Function.comp_apply]
        rw [h2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq normSq_nonneg]
  obtain ⟨w, hws, hw0, hwm⟩ := exists_field_direction hms hm1 he
  obtain ⟨g, hg, hg1, hgm⟩ := exists_conjugating_of_homologous he hws hw0 hu hu0
    (hclass w hws hw0 Zᶜ q (compl_subset_compl.2 hZV) ⟨hZ.isOpen_compl, fun y hy =>
      (hqs y fun h => hy (h0 y h).1).contMDiffWithinAt, fun y hy h => hy (hq0 y h), fun y hy => by
        rw [hwm, hmq y hy]⟩)
  have hgg (y : M) : g y * star (g y) = 1 := by rw [self_mul_star, hg1, coe_one]
  have hmg (y : M) : imQ (m y) * g y = g y * imQ (n y) := by
    rw [hgm, hwm, ← mul_assoc, ← mul_assoc, hgg, one_mul]
  refine ⟨fun y => q y * g y, fun y => spinorQuotient (n y) 1 (g y), fun y hy => ?_, fun y => ?_,
    fun y hy => ?_, ?_⟩
  · exact (contDiffAt_fst.mul contDiffAt_snd).comp_contMDiffAt (f := fun z => (q z, g z)) (x := y)
      ((hqs y hy).prodMk_space (hg y))
  · have h1 : imQ (G y) * q y = √(G y ⬝ᵥ G y) • (q y * imQ (m y)) := by
      by_cases hy : y ∈ Z
      · rw [hq1.self_of_nhdsSet y hy, hmn.self_of_nhdsSet y hy, (h₀.self_of_nhdsSet y hy).1]
      · exact hmq y hy
    rw [← mul_assoc, h1, smul_mul_assoc, mul_assoc, hmg, mul_assoc]
  · refine hq0 y ((mul_eq_zero.1 hy).resolve_right fun h => ?_)
    simpa [h] using hg1 y
  · filter_upwards [hq1, hmn] with y hy hy'
    have h1 := hmg y
    rw [hy'] at h1
    have h2 : imQ (n y) * 1 = 1 * imQ (n y) := by rw [mul_one, one_mul]
    refine ⟨(contMDiff_spinorQuotient hn contMDiff_const hg) y, ?_, ?_⟩
    · rw [norm_spinorQuotient (hn1 y) h2 h1 norm_one, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq,
        ← normSq_eq_norm_mul_self, hg1, one_pow]
    · have h3 := spinorSMul_spinorQuotient (hn1 y) h2 h1 norm_one
      rw [spinorSMul, one_mul] at h3
      rw [hy, spinorSMul, h3]

end SeibergWitten
