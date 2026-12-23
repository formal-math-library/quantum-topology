/-
The sign and non-degeneracy are invariant under gauge transformations of class `L²_2`.
-/
import Canon.Lemmas.SeibergWitten.GaugeGroup.Monopole
import Canon.Lemmas.SeibergWitten.Reduction.SpinorMultiplication

/-!
# Gauge invariance of the sign

A gauge transformation `γ` of class `L²_2` acts on the spinor of a triple as right multiplication
by the unit quaternion of `γ⁻¹`, whose derivatives are of class `L⁴`, and carries the symbol of
the linearised operator at a configuration to the symbol at the image.  So gauge equivalent
configurations have one sign and are non-degenerate together, and a suitable perturbation has
exactly one count.

## Main results

* `SeibergWitten.GaugeEquivalent.monopoleSign_eq`: the sign is gauge invariant.
* `SeibergWitten.GaugeEquivalent.isNondegenerate_iff`: non-degeneracy is gauge invariant.
* `SeibergWitten.IsSuitable.exists_isMonopoleCount_iff`: the count exists and is unique.
-/

open scoped Manifold ContDiff ENNReal ComplexConjugate
open Set Quaternion Manifold MeasureTheory Filter Module

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- **The symbol under a gauge transformation**: with `z` the inverse of the gauge transformation
and `θ` its logarithmic derivative divided by `i`, the symbol at the image commutes with the
right multiplication by the quaternion of `z`. -/
theorem linearizationSymbol_gaugeJet (hu : ∀ y, u y ≠ 0) (x : M) {z : ℂ}
    (hz : z.re ^ 2 + z.im ^ 2 = 1) (θ : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    linearizationSymbol he u x (spinorSMul (direction he u x) z ψ) (a + (2 : ℝ) • θ)
        (tripleMulJet ((z.re : ℍ[ℝ]) - z.im • imQ (direction he u x))
          (fun j => spinorSMul (direction he u x) (-Complex.I * θ j * z) 1
            - z.im • frameDeriv e j (fun y => imQ (direction he u y)) x) J) =
      (spinorSMul (direction he u x) z (linearizationSymbol he u x ψ a J).1,
        (linearizationSymbol he u x ψ a J).2) := by
  have hn := direction_sq_add_sq_add_sq he u (hu x)
  have hφ : J.1.1 * ((z.re : ℍ[ℝ]) - z.im • imQ (direction he u x)) =
      spinorSMul (direction he u x) z J.1.1 := rfl
  have hd : (fun j => (J.2 j).1 * ((z.re : ℍ[ℝ]) - z.im • imQ (direction he u x)) +
      J.1.1 * (spinorSMul (direction he u x) (-Complex.I * θ j * z) 1
        - z.im • frameDeriv e j (fun y => imQ (direction he u y)) x)) =
      fun j => spinorSMul (direction he u x) (-Complex.I * θ j * z) J.1.1
        + (spinorSMul (direction he u x) z (J.2 j).1
          - z.im • (J.1.1 * frameDeriv e j (fun y => imQ (direction he u y)) x)) := by
    funext j
    simp only [spinorSMul, one_mul, mul_sub, mul_smul_comm]
    abel
  refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
  · simp only [linearizationSymbol, linearizationSpinor, tripleMulJet, hφ, hd,
      dirac_gaugeJet he u hu]
    have hcl : clifford J.1.2.1 (spinorSMul (direction he u x) z ψ) =
        spinorSMul (direction he u x) z (clifford J.1.2.1 ψ) := (mul_assoc _ _ _).symm
    simp only [hcl, spinorSMul_comm (direction he u x) Complex.I z]
    simp only [spinorSMul, add_mul, sub_mul, smul_mul_assoc]
  · simp only [linearizationSymbol, linearizationForm, tripleMulJet, hφ,
      quadraticPolar_spinorSMul_unit hn hz]
  · simp only [linearizationSymbol, linearizationFunction, tripleMulJet, hφ,
      spinorInner_spinorSMul_unit hn hz]

/-- **The intertwining of a gauge transformation.**  If a gauge transformation carries `c` to
`c'`, the symbols of the linearised operators along the two paths correspond under right
multiplication by a field of unit quaternions with derivatives in `L⁴`. -/
theorem GaugeEquivalent.exists_symbol_eq (hE : finrank ℝ E = 3) {c c' : Configuration he}
    (h : GaugeEquivalent he u c c') :
    ∃ (q : M → ℍ[ℝ]) (dq : Fin 3 → M → ℍ[ℝ]),
      (∀ᵐ x ∂frameVolume e, normSq (q x) = 1) ∧ MemLp q 2 (frameVolume e) ∧
      (∀ j, IsWeakFrameDeriv he j q (dq j) ∧ MemLp (dq j) 2 (frameVolume e) ∧
        MemLp (dq j) 4 (frameVolume e)) ∧
      ∀ t : ℝ, ∀ᵐ x ∂frameVolume e, ∀ J,
        linearizationSymbol he u x (t • (c'.1 x).1.1) (c'.1 x).1.2
            (tripleMulJet (q x) (fun j => dq j x) J) =
          ((linearizationSymbol he u x (t • (c.1 x).1.1) (c.1 x).1.2 J).1 * q x,
            (linearizationSymbol he u x (t • (c.1 x).1.1) (c.1 x).1.2 J).2) := by
  obtain ⟨γ, hγ, hu, him⟩ := h
  obtain ⟨dγ, ddγ, hd, -, hid⟩ := hγ.exists_derivs hE
  obtain ⟨dγ', hdγ', hcar⟩ := him
  set N : M → ℍ[ℝ] := fun x => imQ (direction he u x) with hN_def
  have hN : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ N := contMDiff_imQ_direction hu he
  have hdN : ∀ j, Continuous (frameDeriv e j N) := fun j =>
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he j) hN).continuous
  have hz2 : MemLp (fun x => conj (γ x)) 2 (frameVolume e) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' hγ.1.memLp
  set q : M → ℍ[ℝ] := fun x => ((conj (γ x)).re : ℍ[ℝ]) - (conj (γ x)).im • N x with hq_def
  set dq : Fin 3 → M → ℍ[ℝ] := fun j x => ((conj (dγ j x)).re : ℍ[ℝ])
    - (conj (dγ j x)).im • N x - (conj (γ x)).im • frameDeriv e j N x with hdq_def
  have hq1 : ∀ᵐ x ∂frameVolume e, normSq (q x) = 1 := by
    filter_upwards [hγ.2] with x hx
    have h1 : ‖conj (γ x)‖ = 1 := by rw [Complex.norm_conj, hx]
    have h2 := norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu.2 x)) h1 1
    rw [spinorSMul, one_mul, norm_one] at h2
    rw [Quaternion.normSq_eq_norm_mul_self]
    simp only [hq_def, hN_def, h2, mul_one]
  have := isLocallyFiniteMeasure_frameVolume he
  have hfin : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have hqd : ∀ j, IsWeakFrameDeriv he j q (dq j) := fun j =>
    isWeakFrameDeriv_re_sub_im_smul ((hd j).1.clm_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) hz2 hN
  have hterm : ∀ (p : ℝ≥0∞) (z : M → ℂ) (b : M → ℍ[ℝ]), Continuous b →
      MemLp z p (frameVolume e) → MemLp (fun x => (z x).im • b x) p (frameVolume e) := by
    intro p z b hb hz
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hb.continuousOn
    exact memLp_bilin_of_ae_norm_le (ContinuousLinearMap.lsmul ℝ ℝ :
      ℝ →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ]).flip hb.aestronglyMeasurable
      (ae_of_all _ fun x => hC x (mem_univ x)) (Complex.imCLM.comp_memLp' hz)
  have hre : ∀ (p : ℝ≥0∞) (z : M → ℂ), MemLp z p (frameVolume e) →
      MemLp (fun x => ((z x).re : ℍ[ℝ])) p (frameVolume e) := fun p z hz =>
    ((Complex.reCLM.smulRight (1 : ℍ[ℝ])).comp_memLp' hz).ae_eq
      (ae_of_all _ fun x => by simp [← Quaternion.coe_mul_eq_smul])
  have hz4 : MemLp (fun x => conj (γ x)) 4 (frameVolume e) :=
    MemLp.of_bound hz2.1 1 (hγ.2.mono fun x hx => by rw [Complex.norm_conj]; exact hx.le)
  have hqL : ∀ (p : ℝ≥0∞), (∀ j, MemLp (fun x => dγ j x) p (frameVolume e)) →
      MemLp (fun x => conj (γ x)) p (frameVolume e) → ∀ j, MemLp (dq j) p (frameVolume e) :=
    fun p hp hz j =>
      ((hre p _ ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' (hp j))).sub
        (hterm p _ N hN.continuous ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' (hp j)))).sub
        (hterm p _ _ (hdN j) hz)
  refine ⟨q, dq, hq1, (hre 2 _ hz2).sub (hterm 2 _ N hN.continuous hz2),
    fun j => ⟨hqd j, hqL 2 (fun k => (hd k).2.1) hz2 j, hqL 4 (fun k => (hd k).2.2) hz4 j⟩,
    fun t => ?_⟩
  have hW : ∀ᵐ x ∂frameVolume e, ∀ i, dγ' i x = dγ i x := by
    rw [ae_all_iff]
    exact fun i => (hdγ' i).ae_eq (hd i).1
  filter_upwards [hcar, hW, hid, hγ.2] with x hx hw hi h1 J
  have hflip : ∀ j, conj (dγ j x) =
      -Complex.I * ((conj (γ x) * dγ j x).im : ℂ) * conj (γ x) := fun j => by
    conv_lhs => rw [eq_I_mul_im_mul h1 (hi.1 j)]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hinv : (γ x)⁻¹ = conj (γ x) := Complex.inv_eq_conj h1
  have e1 : t • (c'.1 x).1.1 =
      spinorSMul (direction he u x) (conj (γ x)) (t • (c.1 x).1.1) := by
    rw [hx.1, hinv, spinorSMul_smul]
  have e2 : (c'.1 x).1.2 = (c.1 x).1.2 + (2 : ℝ) • fun i => (conj (γ x) * dγ i x).im := by
    funext i
    rw [hx.2 i, hinv, hw i]
    rfl
  have key := linearizationSymbol_gaugeJet (he := he) hu.2 x (z := conj (γ x))
    (by rw [Complex.conj_re, Complex.conj_im, neg_sq, ← one_pow (M := ℝ) 2, ← h1, Complex.sq_norm, Complex.normSq_apply]; ring)
    (fun i => (conj (γ x) * dγ i x).im) (t • (c.1 x).1.1) ((c.1 x).1.2) J
  rw [e1, e2]
  refine Eq.trans ?_ key
  congr 2
  funext j
  simp only [spinorSMul, one_mul, hdq_def, hN_def, ← hflip j]

/-- **The sign is gauge invariant.** -/
theorem GaugeEquivalent.monopoleSign_eq (hE : finrank ℝ E = 3) {c c' : Configuration he}
    (h : GaugeEquivalent he u c c') : monopoleSign he u c' = monopoleSign he u c := by
  obtain ⟨q, dq, hq, hqm, hd, hsym⟩ := h.exists_symbol_eq hE
  obtain ⟨γ, -, hu, -⟩ := h
  exact monopoleSign_eq_of_symbol hE hu hu hq hqm hd hsym

/-- **Non-degeneracy is gauge invariant.** -/
theorem GaugeEquivalent.isNondegenerate_iff (hE : finrank ℝ E = 3)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {c c' : Configuration he}
    (h : GaugeEquivalent he u c c') :
    IsNondegenerate he u η c ↔ IsNondegenerate he u η c' := by
  obtain ⟨q, dq, hq, hqm, hd, hsym⟩ := h.exists_symbol_eq hE
  refine and_congr (h.isMonopole_iff hE) (and_congr (h.isIrreducible_iff hE) ?_)
  have h1 := invertible_iff_of_symbol hE hq hqm hd (hsym 1)
  simpa only [one_smul] using h1

/-- **A suitable perturbation has exactly one count**, the sum of the signs over one set of
representatives of its moduli space. -/
theorem IsSuitable.exists_isMonopoleCount_iff (hE : finrank ℝ E = 3) {k : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (h : IsSuitable he u k η) :
    ∃ n : ℤ, ∀ m : ℤ, IsMonopoleCount he u η m ↔ m = n := by
  obtain ⟨R, hR, hRu⟩ := h.exists_representatives hE
  exact ⟨∑ r ∈ R, monopoleSign he u r, fun m => isMonopoleCount_iff_eq_sum
    ⟨h.2.2.2.1, h.2.2.2.2⟩ (fun c c' _ _ hc => (hc.monopoleSign_eq hE).symm) hR hRu m⟩

end SeibergWitten
