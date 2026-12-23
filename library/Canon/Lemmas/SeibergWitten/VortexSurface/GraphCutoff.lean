/-
Functions with compact support on surfaces in the normal discs of a holomorphic curve.
-/
import Canon.Lemmas.EmbeddedContact.Local.Branches
import Canon.Lemmas.EmbeddedContact.Nearby.NearDerivative
import Canon.Lemmas.SeibergWitten.VortexSurface.ApproximateSolution
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscDerivative

/-!
# Functions with compact support on surfaces near a holomorphic curve

Surfaces in the normal discs of a holomorphic curve are proper, so the parts of them in compact sets
are compact. The product of a function with a cut-off satisfies a linear equation up to an error
with the derivative of the cut-off. So regular linear equations have approximate solutions whose
supports are in those of slow cut-offs.

## Main results

* `SeibergWitten.VortexSurface.isCompact_setOf_mem`: compact parts of surfaces.
* `SeibergWitten.VortexSurface.norm_surfaceOperator_ofReal_mul_sub_le`: the error of a cut-off.
* `SeibergWitten.VortexSurface.exists_forall_exists_tsupport_subset`: the approximate solutions.
-/

open Complex EmbeddedContact FarFloer.Taubes Filter Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs.InstantonKnot
open scoped ContDiff Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

universe u

namespace SeibergWitten.VortexSurface

section Proper

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

variable {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {C : Parametrisation Y}
  {b : C.Domain → ℝ × Space} {X : C.Domain → ℂ}
  {E : TangentBundle (𝓡 3) Y → Y} {f : C.Domain → ℂ}
  {W : C.Domain → ℝ × Y} (hW : W = (moved E C (frameSection α J C b f ())).map)

include hW in
/-- Surfaces in the normal discs of a curve are proper. -/
theorem isCompact_setOf_mem [T2Space Y] [T2Space C.Domain]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hC : C.IsCurve α J) (hWc : ContinuousOn W C.interior) {r' : ℝ}
    (hfr : ∀ z ∈ C.interior, ‖f z‖ ≤ r')
    {K : ℝ} (hK : ∀ z ∈ C.interior, ∀ (x : ℂ × ℂ) (h : ℍ[ℝ]), normalDeriv α J E C b X z (f z) x =
      tangentVector e (W z) h → ‖h‖ ≤ K * ‖x‖ ∧ ‖x‖ ≤ K * ‖h‖)
    {Q : Set (ℝ × Y)} (hQ : IsCompact Q) : IsCompact {z ∈ C.interior | W z ∈ Q} := by
  obtain ⟨R, hR⟩ := hQ.exists_bound_of_continuousOn (f := fun p : ℝ × Y => p.1)
    continuous_fst.continuousOn
  have h1 (z : C.Domain) (hz : z ∈ C.interior) : |(W z).1 - (C.map z).1| ≤ |K| * r' := by
    obtain ⟨h, hh⟩ := surjective_tangentVector (he := he) (p := W z)
      (normalDeriv α J E C b X z (f z) (0, f z))
    have h2 := (hK z hz _ h hh.symm).1
    have h3 : (W z).1 = (C.map z).1 + h.re := by
      have h4 : h.re = (normalDeriv α J E C b X z (f z) (0, f z)).1 := congrArg Prod.fst hh
      rw [h4, hW]
      exact fst_map_constantMove z (f z) (f z)
    rw [h3, add_sub_cancel_left]
    have h5 : |h.re| ≤ ‖h‖ := by
      have h6 := abs_real_inner_le_norm (1 : ℍ[ℝ]) h
      simpa [Quaternion.inner_def] using h6
    refine h5.trans (h2.trans ?_)
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
    exact mul_le_mul (le_abs_self K) (hfr z hz) (norm_nonneg _) (abs_nonneg K)
  have h2 := hC.isCompact_height (R + |K| * r')
  have h3 : {z ∈ C.interior | W z ∈ Q} =
      {z ∈ C.interior | |(C.map z).1| ≤ R + |K| * r'} ∩ W ⁻¹' Q := by
    ext z
    refine ⟨fun hz => ⟨⟨hz.1, ?_⟩, hz.2⟩, fun hz => ⟨hz.1.1, hz.2⟩⟩
    have h4 : |(W z).1| ≤ R := hR _ hz.2
    have h5 := h1 z hz.1
    rw [abs_le] at h4 h5 ⊢
    constructor <;> linarith
  rw [h3]
  exact h2.of_isClosed_subset ((hWc.mono fun z hz => hz.1).preimage_isClosed_of_isClosed
    h2.isClosed hQ.isClosed) inter_subset_left

end Proper

section Cutoff

variable {M : Type u} {C : Parametrisation M} {X g : C.Domain → ℂ} {β : C.Domain → ℝ}
  {z : C.Domain} {D : ℂ →L[ℝ] ℝ}

/-- The values and derivatives of a product with a real function. -/
theorem fieldJet_ofReal_mul (hβ : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) β z D)
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z) : fieldJet X (fun z => β z * g z) z =
      β z • fieldJet X g z + (0, D (X z) * g z, D (I * X z) * g z) := by
  obtain ⟨A, hA⟩ : ∃ A : ℂ →L[ℝ] ℂ, A = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z := ⟨_, rfl⟩
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => (β z : ℂ)) z (ofRealCLM ∘L D) :=
    ofRealCLM.hasFDerivAt.hasMFDerivAt.comp z hβ
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z A := hA ▸ hg.hasMFDerivAt
  have h3 := (h1.mul h2).mfderiv
  have h4 (c : ℂ) : (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => β z * g z) z) c =
      β z * A c + D c * g z := by
    refine (DFunLike.congr_fun h3 c).trans ?_
    change β z * A c + g z * (D c : ℂ) = _
    ring
  refine Prod.ext ?_ (Prod.ext ((h4 _).trans ?_) ((h4 _).trans ?_))
  · simp [fieldJet]
  · simp [fieldJet, hA]
  · simp [fieldJet, hA]

/-- The linear equation for a function that is cut off. -/
theorem norm_surfaceOperator_ofReal_mul_sub_le (hz : z ∈ C.interior)
    (hβ : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) β z D) (hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z)
    {L : ℂ × ℂ × ℂ →L[ℝ] ℂ} {K c : ℝ} (hL : ‖L‖ ≤ K) (hD : |D (X z)| ≤ c)
    (hD' : |D (I * X z)| ≤ c) :
    ‖surfaceOperator C X 0 (fun z => β z * g z) z - L (fieldJet X (fun z => β z * g z) z) -
      β z * (surfaceOperator C X 0 g z - L (fieldJet X g z))‖ ≤ (2 + K) * c * ‖g z‖ := by
  have hc : 0 ≤ c := (abs_nonneg _).trans hD
  set w : ℂ × ℂ × ℂ := (0, D (X z) * g z, D (I * X z) * g z)
  have h1 : ‖(D (X z) : ℂ) * g z‖ ≤ c * ‖g z‖ := by
    rw [norm_mul, norm_real]
    exact mul_le_mul_of_nonneg_right hD (norm_nonneg _)
  have h2 : ‖(D (I * X z) : ℂ) * g z‖ ≤ c * ‖g z‖ := by
    rw [norm_mul, norm_real]
    exact mul_le_mul_of_nonneg_right hD' (norm_nonneg _)
  have h3 : ‖w‖ ≤ c * ‖g z‖ := by
    rw [Prod.norm_mk, norm_zero, Prod.norm_mk]
    exact max_le (by positivity) (max_le h1 h2)
  have h4 : surfaceOperator C X 0 (fun z => β z * g z) z -
      L (fieldJet X (fun z => β z * g z) z) -
      β z * (surfaceOperator C X 0 g z - L (fieldJet X g z)) =
        D (X z) * g z + I * (D (I * X z) * g z) - L w := by
    rw [surfaceOperator_zero_eq X _ hz, surfaceOperator_zero_eq X _ hz, fieldJet_ofReal_mul hβ hg,
      map_add, map_smul]
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, real_smul]
    ring
  rw [h4]
  calc _ ≤ ‖(D (X z) : ℂ) * g z‖ + ‖I * (D (I * X z) * g z)‖ + ‖L w‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ c * ‖g z‖ + c * ‖g z‖ + K * (c * ‖g z‖) := by
        gcongr
        · rwa [norm_mul, norm_I, one_mul]
        · exact (L.le_of_opNorm_le hL w).trans (mul_le_mul_of_nonneg_left h3
            ((norm_nonneg L).trans hL))
    _ = _ := by ring

end Cutoff

variable {M : Type u} {C : Parametrisation M} [CompactSpace C.Domain] [T2Space C.Domain]
  [IsManifold 𝓘(ℂ) ω C.Domain] {ς : C.Domain → ℤˣ} {q : C.Domain → ℤ} {X : C.Domain → ℂ}
  (hX : IsSurfaceField C ς q X)

variable {L : C.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ} (hL : ContinuousOn L C.interior)

include hL

/-- The error of an approximate solution with compact support is square integrable. -/
theorem integrable_norm_surfaceOperator_sub_sq {g G : C.Domain → ℂ} (hG : Continuous G)
    (hGs : tsupport G ⊆ C.interior) (hg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g C.interior)
    (hgs : tsupport g ⊆ C.interior) : Integrable
      (fun z : surface C => ‖surfaceOperator C X 0 g z - L z (fieldJet X g z) - G z‖ ^ 2)
      (surfaceMetric hX).volume := by
  set F : C.Domain → ℂ := fun z => surfaceOperator C X 0 g z - L z (fieldJet X g z) - G z
  have hF : ContinuousOn F C.interior := by
    have h3 := (contMDiffOn_fieldJet hX hg).continuousOn
    refine (ContinuousOn.sub ?_ (hL.clm_apply h3)).sub hG.continuousOn
    exact (h3.snd.fst.add (continuousOn_const.mul h3.snd.snd)).congr fun z hz =>
      surfaceOperator_zero_eq X g hz
  have hFs : tsupport F ⊆ C.interior := by
    refine (closure_minimal (fun z hz => ?_) ((isClosed_tsupport g).union
      (isClosed_tsupport G))).trans (union_subset hgs hGs)
    by_contra h
    rw [mem_union, not_or] at h
    have h3 := notMem_tsupport_iff_eventuallyEq.1 h.1
    have h4 : fieldJet X g z = 0 := by
      have h5 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z = 0 := h3.mfderiv_eq.trans mfderiv_const
      rw [fieldJet, h5]
      exact Prod.ext h3.self_of_nhds rfl
    refine hz ?_
    have h5 : surfaceOperator C X 0 g z = 0 := by
      by_cases hz : z ∈ C.interior
      · rw [surfaceOperator_zero_eq X g hz, h4]
        simp
      · exact surfaceOperator_of_mem_punctures (not_not.1 hz)
    simp only [F, h4, h5, map_zero, image_eq_zero_of_notMem_tsupport h.2, sub_zero]
  exact (memLp_of_tsupport_subset hX (hF.continuous_of_tsupport_subset isOpen_punctured hFs)
    hFs 2).integrable_norm_pow two_ne_zero

/-- **Regular linear equations** have approximate solutions with supports in those of cut-off
functions. -/
theorem exists_forall_exists_tsupport_subset {θ : C.Domain → ℂ} (hθ : Continuous θ)
    (hθs : tsupport θ ⊆ C.interior) (hLb : ∃ K, ∀ z ∈ C.interior, ‖L z‖ ≤ K)
    (hR : IsRegularTerm hX θ L) : ∃ K : ℝ, ∀ (δ c : ℝ) (G : C.Domain → ℂ) (β : C.Domain → ℝ),
      0 < δ → Continuous G → tsupport G ⊆ C.interior → (∀ z, β z ∈ Icc 0 1) →
      (∀ z, G z ≠ 0 → β z = 1) → ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ β C.interior →
      (∀ z ∈ C.interior, ∀ D : ℂ →L[ℝ] ℝ, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) β z D →
        |D (X z)| ≤ c ∧ |D (I * X z)| ≤ c) → ∃ g : C.Domain → ℂ,
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g C.interior ∧ tsupport g ⊆ C.interior ∩ tsupport β ∧
        ∫ z : surface C, ‖g z‖ ^ 2 ∂(surfaceMetric hX).volume ≤
          K * ∫ z : surface C, ‖G z‖ ^ 2 ∂(surfaceMetric hX).volume ∧
        ∫ z : surface C, ‖surfaceOperator C X 0 g z - L z (fieldJet X g z) - G z‖ ^ 2
            ∂(surfaceMetric hX).volume ≤
          (δ + K * c ^ 2) * ∫ z : surface C, ‖G z‖ ^ 2 ∂(surfaceMetric hX).volume := by
  obtain ⟨K, hK⟩ := exists_forall_exists_integral_sub_le hX hθ hθs hL hLb hR
  obtain ⟨K₁, hK₁⟩ := hLb
  refine ⟨|K| * (1 + 2 * (2 + K₁) ^ 2), fun δ c G β hδ hG hGs hβ hβG hβs hβc => ?_⟩
  obtain ⟨g, hg, hgs, hg1, hg2⟩ := hK (δ / 2) G (by positivity) hG hGs
  set A := ∫ z : surface C, ‖G z‖ ^ 2 ∂(surfaceMetric hX).volume
  have hA : 0 ≤ A := integral_nonneg fun z => by positivity
  have hsupp : tsupport (fun z => β z * g z) ⊆ tsupport g ∩ tsupport β :=
    subset_inter (closure_mono fun z hz => right_ne_zero_of_mul hz)
      (closure_mono fun z hz => ofReal_ne_zero.1 (left_ne_zero_of_mul hz))
  have hgI : Integrable (fun z : surface C => ‖g z‖ ^ 2) (surfaceMetric hX).volume :=
    (memLp_of_tsupport_subset hX (hg.continuousOn.continuous_of_tsupport_subset isOpen_punctured
      hgs) hgs 2).integrable_norm_pow two_ne_zero
  have h1 : ∫ z : surface C, ‖g z‖ ^ 2 ∂(surfaceMetric hX).volume ≤ |K| * A :=
    hg1.trans (mul_le_mul_of_nonneg_right (le_abs_self K) hA)
  have h2 : |K| * A ≤ |K| * (1 + 2 * (2 + K₁) ^ 2) * A := by
    rw [mul_assoc]
    gcongr
    exact le_mul_of_one_le_left hA (le_add_of_nonneg_right (by positivity))
  refine ⟨fun z => β z * g z, ?_, hsupp.trans (inter_subset_inter_left _ hgs), ?_, ?_⟩
  · exact (hβs.smul hg).congr fun z _ => real_smul.symm
  · refine (integral_mono_of_nonneg (.of_forall fun z => by positivity) hgI
      (.of_forall fun z => ?_)).trans (h1.trans h2)
    dsimp only
    rw [norm_mul, norm_real, Real.norm_of_nonneg (hβ z).1]
    exact pow_le_pow_left₀ (mul_nonneg (hβ z).1 (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) (hβ z).2) 2
  · set F : C.Domain → ℂ := fun z => surfaceOperator C X 0 g z - L z (fieldJet X g z) - G z
    have h3 : Integrable (fun z : surface C => ‖F z‖ ^ 2) (surfaceMetric hX).volume :=
      integrable_norm_surfaceOperator_sub_sq hX hL hG hGs hg hgs
    refine (integral_mono_of_nonneg (.of_forall fun z => by positivity)
      ((h3.const_mul 2).add (hgI.const_mul (2 * (2 + K₁) ^ 2 * c ^ 2)))
      (.of_forall fun z => ?_)).trans ?_
    · obtain ⟨D, hD⟩ : ∃ D : ℂ →L[ℝ] ℝ, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) β z D :=
        ⟨_, ((hβs.contMDiffAt (isOpen_punctured.mem_nhds z.2)).mdifferentiableAt
          (by simp)).hasMFDerivAt⟩
      have h4 := norm_surfaceOperator_ofReal_mul_sub_le z.2 hD
        ((hg.contMDiffAt (isOpen_punctured.mem_nhds z.2)).mdifferentiableAt (by simp))
        (hK₁ z z.2) (hβc z z.2 D hD).1 (hβc z z.2 D hD).2
      set E := surfaceOperator C X 0 (fun z => β z * g z) z -
        L z (fieldJet X (fun z => β z * g z) z) - β z * (surfaceOperator C X 0 g z -
          L z (fieldJet X g z)) with hE
      have h5 : surfaceOperator C X 0 (fun z => β z * g z) z -
          L z (fieldJet X (fun z => β z * g z) z) - G z = β z * F z + E := by
        have h6 : (β z : ℂ) * G z = G z := by
          by_cases h : G z = 0
          · rw [h, mul_zero]
          · rw [hβG z h, ofReal_one, one_mul]
        simp only [F]
        linear_combination h6 - hE
      have h6 : ‖(β z : ℂ) * F z‖ ≤ ‖F z‖ := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg (hβ z).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hβ z).2
      simp only [Pi.add_apply]
      rw [h5]
      calc ‖(β z : ℂ) * F z + E‖ ^ 2 ≤ (‖F z‖ + (2 + K₁) * c * ‖g z‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add h6 h4)) 2
        _ ≤ _ := by nlinarith [sq_nonneg (‖F z‖ - (2 + K₁) * c * ‖g z‖)]
    · simp only [Pi.add_apply]
      rw [integral_add (h3.const_mul 2) (hgI.const_mul _), integral_const_mul, integral_const_mul]
      calc _ ≤ 2 * (δ / 2 * A) + 2 * (2 + K₁) ^ 2 * c ^ 2 * (|K| * A) := by gcongr
        _ ≤ 2 * (δ / 2 * A) + 2 * (2 + K₁) ^ 2 * c ^ 2 * (|K| * A) + |K| * c ^ 2 * A :=
            le_add_of_nonneg_right (by positivity)
        _ = _ := by ring

end SeibergWitten.VortexSurface
