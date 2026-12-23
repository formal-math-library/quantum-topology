/-
Jets of gauge directions.
-/
import Canon.Lemmas.SeibergWitten.Invariance.Decomposition

/-!
# Jets of gauge directions
-/

open MeasureTheory Set Module Quaternion Manifold Filter Manifold.SobolevEmbedding
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x} {u u' : (x : M) → TangentSpace I x}

omit [FiniteDimensional ℝ E] in
/-- The operator on the jet of a function gives the direction of the orbit. -/
theorem linearizationSymbol_functionJet (he : IsLocalFrameOn I E ∞ e univ) (x : M) (ψ : ℍ[ℝ])
    (a : Fin 3 → ℝ) (r : ℝ) (g : Fin 3 → ℝ) :
    linearizationSymbol he u x ψ a ((0, 0, r), fun i => (0, 0, g i)) =
      (r • (ψ * imQ (direction he u x)), fun k => 2 * g k, 0) := by
  have hq : imQ (0 : Fin 3 → ℝ) = 0 := map_zero imQCLM
  simp [linearizationSymbol, linearizationSpinor, linearizationForm, linearizationFunction,
    dirac, spinorDeriv, clifford, spinorSMul_I, quadraticPolar_im, spinorInner, hq,
    Prod.ext_iff, funext_iff]

/-- Along a zero of a polynomial of degree two which is orthogonal to a continuous field the
derivative is orthogonal to it. -/
theorem inner_deriv_eq_zero_of_forall_inner {X Y Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] (ι : Y →L[ℝ] Z) (c : Y) (L : X →L[ℝ] Y) (Q : X →L[ℝ] X →L[ℝ] Y)
    {D : X → Y} (hD : Continuous D) (hall : ∀ a, ⟪ι (c + L a + Q a a), ι (D a)⟫ = 0) {x : X}
    (hzero : c + L x + Q x x = 0) (h : X) : ⟪ι (L h + Q x h + Q h x), ι (D x)⟫ = 0 := by
  set φ : ℝ → ℝ := fun s => ⟪ι (L h + Q x h + Q h x + s • Q h h), ι (D (x + s • h))⟫ with hφ
  have hφc : Continuous φ := by fun_prop
  have hφ0 : φ = fun _ => 0 := by
    refine hφc.ext_on (dense_compl_singleton (0 : ℝ)) continuous_const fun s hs => ?_
    have hY : c + L (x + s • h) + Q (x + s • h) (x + s • h) =
        s • (L h + Q x h + Q h x + s • Q h h) := by
      rw [← sub_zero (c + L (x + s • h) + Q (x + s • h) (x + s • h)), ← hzero]
      simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply]
      module
    have h0 := hall (x + s • h)
    rw [hY, map_smul, real_inner_smul_left] at h0
    exact (mul_eq_zero.1 h0).resolve_left hs
  simpa [hφ] using congrFun hφ0 0

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- The directions `(f ψ n, 2 df)` depend linearly and continuously on `f` of class `L²_1`. -/
theorem exists_gaugeJetDirection (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (c : Configuration he) :
    ∃ G : ↥(frameSobolevJets ℝ he) →L[ℝ] Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e),
      ∀ f, ⇑(G f) =ᵐ[frameVolume e] fun x =>
        ((f.1 x).1 • ((c.1 x).1.1 * imQ (direction he u x)), (2 : ℝ) • (f.1 x).2) := by
  have hN : Continuous fun x => imQ (direction he u x) :=
    continuous_imQ.comp (contMDiff_direction he u hu.1 hu.2).continuous
  let N : M → (ℍ[ℝ] × (Fin 3 → ℝ)) →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) := fun x =>
    (ContinuousLinearMap.inl ℝ ℍ[ℝ] (Fin 3 → ℝ)).comp
      (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (imQ (direction he u x))).comp
        (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)))
  let B : M → (ℍ[ℝ] × (Fin 3 → ℝ)) →L[ℝ] ℝ →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) := fun x =>
    (ContinuousLinearMap.lsmul ℝ ℝ).flip.comp (N x)
  have hB : Continuous B := continuous_toContinuousLinearMap fun p =>
    continuous_toContinuousLinearMap fun r => by
      simp only [N, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.mul_apply',
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.inl_apply]
      fun_prop
  refine ⟨jetFieldMul hE he ⟨B, hB⟩ (jetValueFour hE he _ c) + (2 : ℝ) • exactPair he,
    fun f => ?_⟩
  filter_upwards [Lp.coeFn_add (jetFieldMul hE he ⟨B, hB⟩ (jetValueFour hE he _ c) f)
      ((2 : ℝ) • exactPair he f), coeFn_jetFieldMul hE he ⟨B, hB⟩ (jetValueFour hE he _ c) f,
    coeFn_jetValueFour hE he c, Lp.coeFn_smul (2 : ℝ) (exactPair he f), coeFn_exactPair he f]
    with x h1 h2 h3 h4 h5
  refine h1.trans ?_
  rw [Pi.add_apply, h2, h4, Pi.smul_apply, h5, h3]
  simp [B, N]

end SeibergWitten
