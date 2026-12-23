/-
The family of equations on the slice along a path of frames and perturbations.
-/
import Canon.Lemmas.Analysis.SymmetricFamilyCount.Family
import Canon.Lemmas.SeibergWitten.FrameTransport.Family
import Canon.Lemmas.SeibergWitten.FrameTransport.GaugeOrthogonal
import Canon.Lemmas.SeibergWitten.Invariance.Decomposition

/-!
# The family on the slice

The equations of a path of frames, fields and closed perturbations are read in the variables of
one frame, as a polynomial of degree two, and projected to the closure of the slice in square
mean.  The projection loses no zeros since the values are orthogonal to the gauge orbits.

## Main definitions and results

* `SeibergWitten.PathData`: the path with the coefficients of its polynomial.
* `SeibergWitten.PathData.family`: the projected family.
* `SeibergWitten.PathData.family_eq_zero_iff`: its zeros.
* `SeibergWitten.PathData.inner_spaceDeriv_symm`, `SeibergWitten.PathData.inner_family_phase`:
  symmetry and orthogonality to the phases.
-/

open MeasureTheory Set Module Quaternion Manifold Filter Manifold.SobolevEmbedding
  SymmetricFamilyCount
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- A path of frames of positive determinant in `e`, of fields with the direction of `u` and of
weakly closed perturbations, with the coefficients of its equations in the variables of `e`. -/
structure PathData (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) where
  /-- The frames. -/
  frame : ℝ → Fin 3 → (x : M) → TangentSpace I x
  isFrame : ∀ t, IsLocalFrameOn I E ∞ (frame t) univ
  det_pos : ∀ t x, 0 < (frameMatrix he (frame t) x).det
  /-- The fields. -/
  field : ℝ → (x : M) → TangentSpace I x
  field_regular : ∀ t, ContMDiff I I.tangent ∞ (fun x => (⟨x, field t x⟩ : TangentBundle I M)) ∧
    ∀ x, field t x ≠ 0
  base_regular : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0
  direction_eq : ∀ t, direction (isFrame t) (field t) = direction he u
  /-- The perturbations. -/
  pert : ℝ → (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ
  closed : ∀ t (w : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ w →
    ∫ x, ∑ k, frameDeriv e k w x * pert t x ![e (k + 1) x, e (k + 2) x] ∂frameVolume e = 0
  /-- The constant coefficient. -/
  const : ℝ → Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)
  /-- The linear coefficient. -/
  lin : ℝ → Configuration he →L[ℝ] Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)
  /-- The coefficient of degree two. -/
  quad : ℝ → Configuration he →L[ℝ] Configuration he →L[ℝ]
    Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)
  contDiff_const : ContDiff ℝ ∞ const
  contDiff_lin : ContDiff ℝ ∞ lin
  contDiff_quad : ContDiff ℝ ∞ fun p : ℝ × Configuration he × Configuration he =>
    quad p.1 p.2.1 p.2.2
  const_eq : ∀ t, ⇑(const t) =ᵐ[frameVolume e] fun x => seibergWittenAt he u (pert t) x 0
  lin_eq : ∀ t c, ⇑(lin t c) =ᵐ[frameVolume e]
    fun x => transportLinear he (isFrame t) (field t) x (c.1 x)
  quad_eq : ∀ t c h, ⇑(quad t c h) =ᵐ[frameVolume e]
    fun x => transportQuadratic he (frame t) (direction he u x) x (c.1 x).1 (h.1 x).1
  monopole_iff : ∀ t (c : Configuration he) (c' : Configuration (isFrame t)),
    (∀ᵐ x ∂frameVolume (frame t), c'.1 x = transportJet he (frame t) x (c.1 x)) →
      (IsMonopole (isFrame t) (field t) (pert t) c' ↔ const t + lin t c + quad t c c = 0)

namespace PathData

variable {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x} (P : PathData he u)

/-- The equations in the variables of `e`. -/
def value (z : ℝ × coclosedSlice he) : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e) :=
  P.const z.1 + P.lin z.1 z.2.1 + P.quad z.1 z.2.1 z.2.1

/-- The derivative of the equations in the slice. -/
def valueDeriv (z : ℝ × coclosedSlice he) :
    coclosedSlice he →L[ℝ] Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e) :=
  (P.lin z.1 + P.quad z.1 z.2.1 + (P.quad z.1).flip z.2.1).comp (coclosedSlice he).subtypeL

/-- The projection of pairs to the closure of the slice. -/
def sliceProj (he : IsLocalFrameOn I E ∞ e univ) :
    Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e) →L[ℝ] sliceTarget he :=
  (sliceTarget he).orthogonalProjectionOnto ∘L pairEmbedding (frameVolume e)

/-- The projected family. -/
def family (z : ℝ × coclosedSlice he) : sliceTarget he :=
  sliceProj he (P.value z)

omit [T2Space M] [CompactSpace M] in
theorem inner_sliceProj (Y : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)) (y : sliceTarget he) :
    ⟪sliceProj he Y, y⟫ = ⟪pairEmbedding (frameVolume e) Y, y.1⟫ :=
  (sliceTarget he).inner_orthogonalProjectionOnto_eq_of_mem_right y _

omit [T2Space M] [CompactSpace M] in
theorem contDiff_value : ContDiff ℝ ∞ P.value := by
  have hx : ContDiff ℝ ∞ fun z : ℝ × coclosedSlice he => (z.2.1 : Configuration he) :=
    (coclosedSlice he).subtypeL.contDiff.comp contDiff_snd
  exact ((P.contDiff_const.comp contDiff_fst).add
    ((P.contDiff_lin.comp contDiff_fst).clm_apply hx)).add
      (P.contDiff_quad.comp (contDiff_fst.prodMk (hx.prodMk hx)))

/-- The family is smooth. -/
theorem contDiff_family : ContDiff ℝ ∞ P.family :=
  (sliceProj he).contDiff.comp P.contDiff_value

/-- The derivative in the slice. -/
theorem spaceDeriv_family (z : ℝ × coclosedSlice he) (w : coclosedSlice he) :
    spaceDeriv P.family z w = sliceProj he (P.valueDeriv z w) := by
  have h1 : HasFDerivAt (fun x => P.value (z.1, x))
      ((fderiv ℝ P.value z).comp (.inr ℝ ℝ (coclosedSlice he))) z.2 :=
    ((P.contDiff_value.differentiable (by simp)) z).hasFDerivAt.comp z.2
      (f := fun x => (z.1, x)) (hasFDerivAt_prodMk_right z.1 z.2)
  have h2 : HasFDerivAt (fun x : coclosedSlice he => P.value (z.1, x)) (P.valueDeriv z) z.2 :=
    ((hasFDerivAt_quadraticPolynomial (P.const z.1) (P.lin z.1) (P.quad z.1) z.2.1).1).comp z.2
      (f := fun x : coclosedSlice he => (x : Configuration he))
      (coclosedSlice he).subtypeL.hasFDerivAt
  have h3 : spaceDeriv P.family z = (sliceProj he).comp (P.valueDeriv z) := by
    rw [← h1.unique h2]
    exact congrArg (fun T => T.comp (.inr ℝ ℝ (coclosedSlice he)))
      (((sliceProj he).hasFDerivAt.comp z
        ((P.contDiff_value.differentiable (by simp)) z).hasFDerivAt).fderiv)
  rw [h3]
  rfl

/-- **The derivative is symmetric.** -/
theorem inner_spaceDeriv_symm (hE : finrank ℝ E = 3) (z : ℝ × coclosedSlice he)
    (a a' : coclosedSlice he) :
    ⟪spaceDeriv P.family z a, sliceIncl he a'⟫ = ⟪sliceIncl he a, spaceDeriv P.family z a'⟫ := by
  rw [P.spaceDeriv_family, P.spaceDeriv_family, inner_sliceProj, real_inner_comm _ (sliceIncl he a),
    inner_sliceProj, real_inner_comm _ (pairEmbedding _ (P.valueDeriv z a'))]
  exact inner_transportDeriv_symm hE he (P.isFrame z.1) (P.det_pos z.1) (P.field_regular z.1)
    (P.direction_eq z.1) (P.lin_eq z.1) (P.quad_eq z.1) z.2.1 a.1 a'.1

/-- The equations are orthogonal to the orbit directions. -/
theorem inner_value_gaugeDirection (z : ℝ × coclosedSlice he) {w : M → ℝ}
    (hw : ContMDiff I 𝓘(ℝ) ∞ w) {G : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hG : ⇑G =ᵐ[frameVolume e] gaugeDirectionField he u (fun x => (z.2.1.1 x).1) w) :
    ⟪pairEmbedding (frameVolume e) (P.value z), pairEmbedding (frameVolume e) G⟫ = 0 :=
  (inner_monopoleValue_gaugeDirection he (P.isFrame z.1) (P.det_pos z.1) P.base_regular
    (P.field_regular z.1) (P.direction_eq z.1) (P.const_eq z.1) (P.lin_eq z.1) (P.quad_eq z.1) hw
      z.2.1 hG).trans (by rw [P.closed z.1 w hw, mul_zero])

/-- **The projection loses no zeros.** -/
theorem family_eq_zero_iff (hE : finrank ℝ E = 3) {z : ℝ × coclosedSlice he} :
    P.family z = 0 ↔ P.value z = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [family, h, map_zero]⟩
  set Y := P.value z
  have hs : ∀ f, ⟪pairEmbedding (frameVolume e) Y, sliceValue he f⟫ = 0 := fun f => by
    rw [← coe_sliceIncl, ← inner_sliceProj, show sliceProj he Y = 0 from h, inner_zero_left]
  refine eq_zero_of_orthogonal_slice_exact hE he P.base_regular hs fun w hw => ?_
  -- the spinor part of the value vanishes
  obtain ⟨S, hS⟩ := exists_coefficientLp (ν := frameVolume e) (A := fun _ : M =>
    (ContinuousLinearMap.inl ℝ ℍ[ℝ] (Fin 3 → ℝ)).comp (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)))
    continuous_const
  obtain ⟨N, hN⟩ := exists_jetComp he
    ((ContinuousLinearMap.inl ℝ ℍ[ℝ] (Fin 3 → ℝ)).comp (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)))
  have hY : S Y = 0 := by
    refine eq_zero_of_orthogonal_slice_exact hE he P.base_regular (fun f => ?_) fun v hv => ?_
    · have hmem : N f.1 ∈ coclosedSlice he := mem_coclosedSlice.2 (by
        filter_upwards [hN f.1] with x hx
        simp [hx])
      refine Eq.trans ?_ (hs ⟨N f.1, hmem⟩)
      show ⟪pairEmbedding _ (S Y), pairEmbedding _ (jetValue he _ f.1)⟫ =
        ⟪pairEmbedding _ Y, pairEmbedding _ (jetValue he _ (N f.1))⟫
      rw [inner_pairEmbedding, inner_pairEmbedding]
      refine integral_congr_ae ?_
      filter_upwards [hS Y, coeFn_jetValue he f.1, coeFn_jetValue he (N f.1), hN f.1]
        with x h1 h2 h3 h4
      rw [h1, h2, h3, h4, inner_tripleEquiv_pairToTriple, inner_tripleEquiv_pairToTriple]
      simp [configurationPairing]
    · rw [inner_pairEmbedding]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hS Y, coeFn_exactPair he (FrameHodge.smoothJet he hv)] with x h1 h2
      rw [h1, h2, inner_tripleEquiv_pairToTriple]
      simp [configurationPairing]
  obtain ⟨G, -, hG⟩ := exists_gaugeDirectionLp he P.base_regular hw
  have h0 := P.inner_value_gaugeDirection z hw (hG z.2.1)
  rw [inner_pairEmbedding] at h0 ⊢
  refine (mul_eq_zero.1 ?_).resolve_left (two_ne_zero (α := ℝ))
  rw [← integral_const_mul, ← h0]
  refine integral_congr_ae ?_
  filter_upwards [hS Y, Lp.coeFn_zero (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e), hG z.2.1,
    coeFn_exactPair he (FrameHodge.smoothJet he hw), FrameHodge.coeFn_smoothJet he hw]
    with x h1 h2 h3 h4 h5
  have h6 : (Y x).1 = 0 :=
    congrArg Prod.fst ((h1.symm.trans ((congrArg (fun F : Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2
      (frameVolume e) => F x) hY).trans h2)))
  rw [h3, h4, h5, inner_tripleEquiv_pairToTriple, inner_tripleEquiv_pairToTriple]
  simp [configurationPairing, gaugeDirectionField, h6, Y, dotProduct, Fin.sum_univ_three]
  ring

/-- A zero of the family is a configuration which is carried to a monopole. -/
theorem family_eq_zero_iff_isMonopole (hE : finrank ℝ E = 3) {z : ℝ × coclosedSlice he}
    {c' : Configuration (P.isFrame z.1)}
    (hc' : ∀ᵐ x ∂frameVolume (P.frame z.1), c'.1 x = transportJet he (P.frame z.1) x (z.2.1.1 x)) :
    P.family z = 0 ↔ IsMonopole (P.isFrame z.1) (P.field z.1) (P.pert z.1) c' :=
  (P.family_eq_zero_iff hE).trans (P.monopole_iff z.1 z.2.1 c' hc').symm

/-- **The family is orthogonal to the phases.** -/
theorem inner_family_phase {J : sliceTarget he →L[ℝ] sliceTarget he}
    (hJ : ∀ y, ⇑(J y : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
      fun x => phaseAt (direction he u x) ((y : Lp TripleSpace 2 (frameVolume e)) x))
    (z : ℝ × coclosedSlice he) : ⟪P.family z, J (sliceIncl he z.2)⟫ = 0 := by
  obtain ⟨G, -, hG⟩ := exists_gaugeDirectionLp he P.base_regular
    (contMDiff_const (c := (1 : ℝ)))
  have h0 := P.inner_value_gaugeDirection z contMDiff_const (hG z.2.1)
  rw [family, inner_sliceProj, L2.inner_def]
  rw [inner_pairEmbedding, ← neg_eq_zero, ← integral_neg] at h0
  refine (integral_congr_ae ?_).trans h0
  filter_upwards [ContinuousLinearMap.coeFn_compLp
      ((tripleEquiv : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] TripleSpace).comp pairToTriple) (P.value z),
    hJ (sliceIncl he z.2), coeFn_sliceValue he z.2, hG z.2.1] with x h1 h2 h3 h4
  rw [coe_sliceIncl, h3, phaseAt_tripleEquiv] at h2
  refine (congrArg₂ (fun p q : TripleSpace => ⟪p, q⟫) h1 h2).trans ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [show ((spinorSMul (direction he u x) Complex.I (pairToTriple (z.2.1.1 x).1).1, 0, 0) :
      ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) = pairToTriple
        (spinorSMul (direction he u x) Complex.I (z.2.1.1 x).1.1, 0) from rfl,
    inner_tripleEquiv_pairToTriple, h4, inner_tripleEquiv_pairToTriple]
  simp [configurationPairing, gaugeDirectionField, spinorSMul_I, frameDeriv_fun_const, dotProduct]

end PathData

end SeibergWitten
