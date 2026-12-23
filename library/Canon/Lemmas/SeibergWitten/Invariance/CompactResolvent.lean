/-
Compact resolvent of the derivative of the family on the slice.
-/
import Canon.Lemmas.SeibergWitten.Compactness.ZeroSet
import Canon.Lemmas.SeibergWitten.Invariance.Family
import Canon.Lemmas.SeibergWitten.Invariance.WeakSlice
import Canon.Lemmas.SpectralFlow.CompactResolvent.Maximal

/-!
# Compact resolvent on the slice

At the trivial configuration the derivative of the family holds all weak solutions, so it is
self-adjoint with compact resolvent; elsewhere it differs from this by a compact symmetric
multiplication.

## Main results

* `SeibergWitten.PathData.compactResolvent_spaceDeriv`: compact resolvent at every point.
-/

open MeasureTheory Set Module Quaternion Manifold Filter Manifold.SobolevEmbedding
  SymmetricFamilyCount
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace SeibergWitten

attribute [local instance] holderTriple_four fact_one_le_four

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

omit [T2Space M] in
/-- The triples in the closure of the slice have vanishing function. -/
theorem snd_snd_eq_zero_of_sliceTarget (he : IsLocalFrameOn I E ∞ e univ) (y : sliceTarget he) :
    ∀ᵐ x ∂frameVolume e, (tripleEquiv.symm (y.1 x)).2.2 = 0 := by
  obtain ⟨R, hR⟩ := exists_coefficientLp (ν := frameVolume e) (A := fun _ : M =>
    ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] _)).comp
      (tripleEquiv.symm : TripleSpace →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) continuous_const
  have h0 : R y.1 = 0 := by
    refine closure_minimal ?_ (isClosed_eq R.continuous continuous_const) y.2
    rintro _ ⟨f, rfl⟩
    refine Lp.ext ?_
    filter_upwards [hR (sliceValue he f), coeFn_sliceValue he f,
      Lp.coeFn_zero ℝ 2 (frameVolume e)] with x h1 h2 h3
    show R (sliceValue he f) x = _
    rw [h1, h2, h3]
    simp [pairToTriple_apply]
  filter_upwards [hR y.1, Lp.coeFn_zero ℝ 2 (frameVolume e)] with x h1 h2
  exact h1.symm.trans ((congrArg (fun F : Lp ℝ 2 (frameVolume e) => F x) h0).trans h2)

omit [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The product of a triple with an embedded pair. -/
theorem inner_triple_pairEmbedding (y : Lp TripleSpace 2 (frameVolume e))
    (Y : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)) :
    ⟪y, pairEmbedding (frameVolume e) Y⟫ =
      ∫ x, ⟪y x, tripleEquiv (pairToTriple (Y x))⟫ ∂frameVolume e := by
  refine (L2.inner_def _ _).trans (integral_congr_ae ?_)
  filter_upwards [ContinuousLinearMap.coeFn_compLp
    ((tripleEquiv : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] TripleSpace).comp pairToTriple) Y] with x h1
  exact congrArg (fun p : TripleSpace => ⟪y x, p⟫) h1

namespace PathData

variable {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x} (P : PathData he u)

/-- A weak solution at the trivial configuration is an element of the slice. -/
theorem exists_eq_of_weak (hE : finrank ℝ E = 3) (t : ℝ) (h k : sliceTarget he)
    (hw : ∀ b, ⟪h, spaceDeriv P.family (t, 0) b⟫ = ⟪k, sliceIncl he b⟫) :
    ∃ a, sliceIncl he a = h ∧ spaceDeriv P.family (t, 0) a = k := by
  have hT : ∀ b : coclosedSlice he,
      spaceDeriv P.family (t, 0) b = sliceProj he (P.lin t b.1) := fun b => by
    rw [P.spaceDeriv_family]
    simp [valueDeriv]
  have hpair : ∀ b : coclosedSlice he,
      ∫ x, ⟪h.1 x, tripleEquiv (pairToTriple
          (transportLinear he (P.isFrame t) (P.field t) x (b.1.1 x)))⟫ ∂frameVolume e =
        ∫ x, ⟪k.1 x, tripleEquiv (pairToTriple (b.1.1 x).1)⟫ ∂frameVolume e := fun b => by
    have h1 := hw b
    rw [hT, real_inner_comm, inner_sliceProj, real_inner_comm, inner_triple_pairEmbedding] at h1
    refine Eq.trans ?_ (h1.trans ?_)
    · refine integral_congr_ae ?_
      filter_upwards [P.lin_eq t b.1] with x hx
      rw [hx]
    · show ⟪k.1, sliceValue he b⟫ = _
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_sliceValue he b] with x hx
      rw [hx]
  obtain ⟨bA, hbA⟩ := exists_form_of_weakSlice hE he P.base_regular h k fun c hc hdiv => by
    have hF : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ fun x => ((0, c x) : ℍ[ℝ] × (Fin 3 → ℝ)) :=
      (ContinuousLinearMap.inr ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hc
    have hd : ∀ i x, frameDeriv e i (fun y => ((0, c y) : ℍ[ℝ] × (Fin 3 → ℝ))) x =
        ((0, fun j => frameDeriv e i (fun y => c y j) x) : ℍ[ℝ] × (Fin 3 → ℝ)) := fun i x => by
      refine (frameDeriv_clm_apply e i (ContinuousLinearMap.inr ℝ ℍ[ℝ] (Fin 3 → ℝ))
        (hc.mdifferentiableAt (by simp))).trans (Prod.ext rfl (funext fun j => ?_))
      exact (frameDeriv_clm_apply e i (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ)
        (hc.mdifferentiableAt (by simp))).symm
    have hmem : FrameHodge.smoothJet he hF ∈ coclosedSlice he := mem_coclosedSlice.2 (by
      filter_upwards [FrameHodge.coeFn_smoothJet he hF] with x hx
      rw [hx]
      simp only [hd]
      exact hdiv x)
    refine Eq.trans ?_ ((hpair ⟨_, hmem⟩).trans ?_) <;> refine integral_congr_ae ?_ <;>
      filter_upwards [FrameHodge.coeFn_smoothJet he hF] with x hx <;> rw [hx]
    · simp [transportLinear, hd, dirac, spinorDeriv, clifford, pairToTriple_apply, frameCurl]
    · rfl
  obtain ⟨bS, hbS⟩ := exists_spinor_of_weakSlice hE he (P.isFrame t) (P.field_regular t) h.1 k.1
    fun s hs => by
      refine Eq.trans ?_ ((hpair s).trans ?_) <;> refine integral_congr_ae ?_ <;>
        filter_upwards [hs] with x hx
      · simp [transportLinear, hx.1, hx.2, pairToTriple_apply, Pi.zero_def]
      · simp [pairToTriple_apply, hx.1]
  refine ⟨bS + bA, Subtype.ext (Lp.ext ?_), ?_⟩
  · filter_upwards [coeFn_sliceValue he (bS + bA), Lp.coeFn_add bS.1.1 bA.1.1, hbS, hbA,
      snd_snd_eq_zero_of_sliceTarget he h] with x h1 h2 h3 h4 h5
    rw [coe_sliceIncl, h1, show (bS + bA).1.1 x = bS.1.1 x + bA.1.1 x from h2]
    simp only [Prod.fst_add, h3.1, h4.1]
    refine tripleEquiv.symm.injective ?_
    simp [pairToTriple_apply, Prod.ext_iff, h5]
  · have hlin : pairEmbedding (frameVolume e) (P.lin t (bS + bA).1) = k.1 := by
      refine Lp.ext ?_
      filter_upwards [ContinuousLinearMap.coeFn_compLp
          ((tripleEquiv : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] TripleSpace).comp pairToTriple)
          (P.lin t (bS + bA).1), P.lin_eq t (bS + bA).1, Lp.coeFn_add bS.1.1 bA.1.1, hbS, hbA,
        snd_snd_eq_zero_of_sliceTarget he k] with x h1 h2 h3 h4 h5 h6
      refine h1.trans ?_
      rw [h2, show (bS + bA).1.1 x = bS.1.1 x + bA.1.1 x from h3, map_add]
      refine tripleEquiv.symm.injective ?_
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [pairToTriple_apply, transportLinear, h5.1, h5.2.1, dirac, spinorDeriv, clifford,
          ← h4.2.2]
      · simp [pairToTriple_apply, transportLinear, h4.1, h4.2.1, ← h5.2.2, Pi.zero_def]
      · simp [pairToTriple_apply, h6]
    rw [hT]
    refine Subtype.ext ?_
    show ((sliceTarget he).orthogonalProjectionOnto
      (pairEmbedding (frameVolume e) (P.lin t (bS + bA).1)) : Lp TripleSpace 2 (frameVolume e)) = k.1
    rw [hlin, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- The derivative at the trivial configuration has compact resolvent. -/
theorem compactResolvent_spaceDeriv_zero (hE : finrank ℝ E = 3) (t : ℝ) :
    SpectralFlow.CompactResolvent (sliceIncl he) (spaceDeriv P.family (t, 0)) := by
  have := completeSpace_coclosedSlice he
  exact SpectralFlow.CompactResolvent.of_maximal (isCompactOperator_sliceIncl he)
    (injective_sliceIncl he) (P.inner_spaceDeriv_symm hE (t, 0)) (P.exists_eq_of_weak hE t)

/-- The derivative differs from that at the trivial configuration by a multiplication. -/
theorem spaceDeriv_sub_eq (hE : finrank ℝ E = 3) (t : ℝ) (c w : coclosedSlice he)
    {B : C(M, (ℍ[ℝ] × (Fin 3 → ℝ)) →L[ℝ] (ℍ[ℝ] × (Fin 3 → ℝ)) →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ))}
    (hB : ∀ x p q, B x p q = transportQuadratic he (P.frame t) (direction he u x) x p q
      + transportQuadratic he (P.frame t) (direction he u x) x q p) :
    spaceDeriv P.family (t, c) w - spaceDeriv P.family (t, 0) w =
      sliceProj he (jetFieldMul hE he B (jetValueFour hE he _ c.1) w.1) := by
  rw [P.spaceDeriv_family, P.spaceDeriv_family, ← map_sub]
  refine congrArg (sliceProj he) ?_
  have h0 : P.valueDeriv (t, c) w - P.valueDeriv (t, 0) w =
      P.quad t c.1 w.1 + P.quad t w.1 c.1 := by
    simp [valueDeriv]
    abel
  rw [h0]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (P.quad t c.1 w.1) (P.quad t w.1 c.1), P.quad_eq t c.1 w.1,
    P.quad_eq t w.1 c.1, coeFn_jetFieldMul hE he B (jetValueFour hE he _ c.1) w.1,
    coeFn_jetValueFour hE he c.1] with x h1 h2 h3 h4 h5
  refine h1.trans ((congrArg₂ (· + ·) h2 h3).trans ?_)
  refine (h4.trans ?_).symm
  rw [h5]
  exact hB x _ _

/-- The derivative is a compact perturbation of that at the trivial configuration. -/
theorem exists_compact_perturbation (hE : finrank ℝ E = 3) (t : ℝ) (c : coclosedSlice he) :
    ∃ K : coclosedSlice he →L[ℝ] sliceTarget he, IsCompactOperator K ∧
      ∀ w, spaceDeriv P.family (t, c) w = spaceDeriv P.family (t, 0) w + K w := by
  obtain ⟨B, hB, hBe⟩ := exists_continuous_transportQuadratic he (P.isFrame t)
    (contMDiff_direction he u P.base_regular.1 P.base_regular.2)
  have hB' : Continuous fun x => B x + (B x).flip :=
    continuous_toContinuousLinearMap fun p => continuous_toContinuousLinearMap fun q => by
      simp only [_root_.add_apply, ContinuousLinearMap.flip_apply]
      fun_prop
  exact ⟨sliceProj he ∘L jetFieldMul hE he ⟨fun x => B x + (B x).flip, hB'⟩
      (jetValueFour hE he _ c.1) ∘L (coclosedSlice he).subtypeL,
    ((isCompactOperator_jetFieldMul hE he _ _).comp_clm _).clm_comp (sliceProj he), fun w =>
      sub_eq_iff_eq_add'.1 (P.spaceDeriv_sub_eq hE t c w fun x p q => by simp [hBe])⟩

/-- **Compact resolvent at every point.** -/
theorem compactResolvent_spaceDeriv (hE : finrank ℝ E = 3) (z : ℝ × coclosedSlice he) :
    SpectralFlow.CompactResolvent (sliceIncl he) (spaceDeriv P.family z) := by
  obtain ⟨t, c⟩ := z
  have := completeSpace_coclosedSlice he
  obtain ⟨K, hK, hptw⟩ := P.exists_compact_perturbation hE t c
  rw [show spaceDeriv P.family (t, c) = spaceDeriv P.family (t, 0) + K from
    ContinuousLinearMap.ext hptw]
  refine (P.compactResolvent_spaceDeriv_zero hE t).add hK fun a b => ?_
  have h1 := P.inner_spaceDeriv_symm hE (t, c) a b
  rw [hptw a, hptw b, inner_add_left, inner_add_right,
    P.inner_spaceDeriv_symm hE (t, 0) a b] at h1
  exact add_left_cancel h1

end PathData

end SeibergWitten
