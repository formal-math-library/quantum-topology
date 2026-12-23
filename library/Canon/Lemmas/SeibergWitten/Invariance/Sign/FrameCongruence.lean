/-
The linearised operators of a second frame, congruent to operators on triples of the first.
-/
import Canon.Lemmas.SeibergWitten.Invariance.Sign.JetTransport
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.CompactResolvent
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Flow
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Reducible
import Canon.Lemmas.SpectralFlow.CompactResolvent.Congruence
import Canon.Lemmas.SpectralFlow.Flow
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The sign in the variables of a reference frame

Let `A` be the matrix of `e'` in `e`, positive definite.  The map `(φ, b, f) ↦ (φ, A b, f)` turns
the linearised operators of `e'` into congruent operators on the triples of `e`, which depend
affinely on the configuration.  The segment from an isometry to this map consists of bijections,
so the congruent operators have the same flows and their parity is the sign.

## Main definitions and results

* `SeibergWitten.tripleFrame`, `SeibergWitten.weightedTriple`: the map and its weighted transpose.
* `SeibergWitten.exists_frameCongruence`: the operators, with the sign as the parity of their
  flow from the zero configuration.
-/

open MeasureTheory Set Module Quaternion Manifold Filter AffineMap Manifold.SobolevEmbedding
  SpectralFlow.CompactResolvent
open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace

noncomputable section

namespace SeibergWitten

attribute [local instance] holderTriple_four fact_one_le_four

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- An injective map of the spaces carries flows to flows. -/
private theorem isSpectralFlow_of_map {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (c : W →ₗ[ℝ] V) (hc : Function.Injective c)
    {T : ℝ → (W →ₗ.[ℝ] W)} {D : ℝ → (V →ₗ.[ℝ] V)}
    (h : ∀ t μ, SpectralFlow.eigenspace (D t) μ = (SpectralFlow.eigenspace (T t) μ).map c)
    {α β : ℝ} {n : ℤ} (hn : SpectralFlow.IsSpectralFlow T α β n) :
    SpectralFlow.IsSpectralFlow D α β n := by
  obtain ⟨k, t, a, h0, hk, hgap, hsum⟩ := hn.isPartitionCount
  refine SpectralFlow.IsPartitionCount.isSpectralFlow ⟨k, t, a, h0, hk,
    fun i hi => ⟨(hgap i hi).1, (hgap i hi).2.of_eigenspace_eq_map c hc fun s _ μ _ => h s μ⟩, ?_⟩
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [SpectralFlow.eigenCount_eq_of_forall_eigenspace c hc fun μ _ => h (t (i + 1)) μ,
    SpectralFlow.eigenCount_eq_of_forall_eigenspace c hc fun μ _ => h (t i) μ]

/-- The congruence by the end of a segment of bijections from an isometry has the flow of the
operators. -/
private theorem segmentFlow_congruence_mapSegment {X X' 𝓗 𝓗' Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [CompleteSpace X']
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] [NormedAddCommGroup 𝓗']
    [InnerProductSpace ℝ 𝓗'] [CompleteSpace 𝓗'] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {j : X →L[ℝ] 𝓗} {j' : X' →L[ℝ] 𝓗'} {S : Y → X' →L[ℝ] 𝓗'} (hS : Continuous S)
    (hcr : ∀ p, SpectralFlow.CompactResolvent j' (S p)) (Φ₀ : 𝓗 ≃L[ℝ] 𝓗') (X₀ : X ≃L[ℝ] X')
    (Φ₁ : 𝓗 →L[ℝ] 𝓗') (X₁ : X →L[ℝ] X') (hiso : ∀ y z, ⟪Φ₀ y, Φ₀ z⟫ = ⟪y, z⟫)
    (hj₀ : ∀ a, j' (X₀ a) = Φ₀ (j a)) (hj₁ : ∀ a, j' (X₁ a) = Φ₁ (j a))
    (hbij : ∀ θ ∈ Icc (0 : ℝ) 1, Function.Bijective (mapSegment θ (Φ₀ : 𝓗 →L[ℝ] 𝓗') Φ₁) ∧
      Function.Bijective (mapSegment θ (X₀ : X →L[ℝ] X') X₁)) (x y : Y) :
    SpectralFlow.segmentFlow j (fun q => congruence (S q) Φ₁ X₁) x y =
      SpectralFlow.segmentFlow j' S x y := by
  have hpath := segmentFlow_congruence_path (j := j) (x := x) (y := y) convex_univ hS.continuousOn
    (fun p _ => hcr p) (fun θ => mapSegment θ (Φ₀ : 𝓗 →L[ℝ] 𝓗') Φ₁)
    (fun θ => mapSegment θ (X₀ : X →L[ℝ] X') X₁) (continuous_mapSegment _ _).continuousOn
    (continuous_mapSegment _ _).continuousOn hbij
    (fun θ _ a => by simp [mapSegment_apply, hj₀, hj₁]) trivial trivial
  simp only [mapSegment_zero, mapSegment_one] at hpath
  rw [← hpath]
  exact segmentFlow_congruence_isometry convex_univ hS.continuousOn (fun p _ => hcr p)
    ((Φ₀.toLinearEquiv).isometryOfInner hiso) X₀ hj₀ trivial trivial

/-- The congruences of an affine family with compact differences are affine, with compact
differences. -/
private theorem exists_congruence_affine {X X' 𝓗 𝓗' Z W : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] [NormedAddCommGroup 𝓗'] [InnerProductSpace ℝ 𝓗']
    [CompleteSpace 𝓗'] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {S : Z → X' →L[ℝ] 𝓗'} {N : Z →L[ℝ] X' →L[ℝ] 𝓗'}
    (hS : ∀ z, S z = S 0 + N z) (hN : ∀ z, IsCompactOperator (N z)) (ι : W →L[ℝ] Z)
    (Φ : 𝓗 →L[ℝ] 𝓗') (B : X →L[ℝ] X') :
    ∃ K : W →L[ℝ] X →L[ℝ] 𝓗,
      (∀ w, congruence (S (ι w)) Φ B = congruence (S (ι 0)) Φ B + K w) ∧
        ∀ w, IsCompactOperator (K w) := by
  refine ⟨(ContinuousLinearMap.adjoint Φ).postcomp X ∘L B.precomp 𝓗' ∘L N ∘L ι, fun w => ?_,
    fun w => ((hN (ι w)).comp_clm B).clm_comp (ContinuousLinearMap.adjoint Φ)⟩
  ext a
  simp [congruence, hS (ι w)]

/-- The form of a triple contracted with a matrix. -/
def tripleFrame (A : Matrix (Fin 3) (Fin 3) ℝ) : V₈ →L[ℝ] V₈ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (v.1, A.mulVec v.2.1, v.2.2)
      map_add' := fun v w => by simp [Matrix.mulVec_add]
      map_smul' := fun c v => by simp [Matrix.mulVec_smul] }

@[simp]
theorem tripleFrame_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (v : V₈) :
    tripleFrame A v = (v.1, A.mulVec v.2.1, v.2.2) := rfl

/-- A triple with the form contracted with the transpose of a matrix, times a number. -/
def weightedTriple (A : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ) : V₈ →L[ℝ] V₈ :=
  ρ • tripleFrame A.transpose

theorem weightedTriple_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ) (X : V₈) :
    weightedTriple A ρ X = (ρ • X.1, fun l => ρ * ∑ k, A k l * X.2.1 k, ρ * X.2.2) := by
  simp [weightedTriple, Matrix.mulVec, dotProduct, Prod.ext_iff, funext_iff]

/-- The weighted transpose moves the matrix to the other factor. -/
theorem inner_tripleEquiv_weightedTriple (A : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ) (X q : V₈) :
    ⟪tripleEquiv (weightedTriple A ρ X), tripleEquiv q⟫ =
      ρ * ⟪tripleEquiv X, tripleEquiv (tripleFrame A q)⟫ := by
  simp [inner_tripleEquiv_eq_add, weightedTriple_apply, Quaternion.inner_def, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three]
  ring

/-- A map of triples on the Euclidean triples. -/
def tripleConj (B : V₈ →L[ℝ] V₈) : TripleSpace →L[ℝ] TripleSpace :=
  (tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L B ∘L (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)

@[simp]
theorem tripleConj_apply (B : V₈ →L[ℝ] V₈) (p : TripleSpace) :
    tripleConj B p = tripleEquiv (B (tripleEquiv.symm p)) := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

omit [FiniteDimensional ℝ E] in
/-- The field `A` on triples is smooth. -/
theorem contMDiff_tripleFrame (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) :
    ContMDiff I 𝓘(ℝ, V₈ →L[ℝ] V₈) ∞ fun x => tripleFrame (frameMatrix he e' x) := by
  let L : (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] V₈ →L[ℝ] V₈ :=
    { toFun := fun A => tripleFrame (Matrix.of A) - tripleFrame 0
      map_add' := fun A B => by
        refine ContinuousLinearMap.ext fun v => ?_
        simp [Prod.ext_iff, funext_iff, Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c A => by
        refine ContinuousLinearMap.ext fun v => ?_
        simp [Prod.ext_iff, funext_iff, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] }
  have hM : ContMDiff I 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) ∞ fun x i j => frameMatrix he e' x i j :=
    contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 fun j => contMDiff_frameMatrix he he' i j
  let Lc : (Fin 3 → Fin 3 → ℝ) →L[ℝ] V₈ →L[ℝ] V₈ := LinearMap.toContinuousLinearMap L
  refine ((Lc.contMDiff.comp hM).add (contMDiff_const (c := tripleFrame 0))).congr fun x => ?_
  exact (sub_add_cancel (tripleFrame (frameMatrix he e' x)) _).symm

omit [FiniteDimensional ℝ E] in
/-- **The transported jet of a triple.** -/
theorem jetTransportAt_tripleFrame (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (x : M) (J : V₈ × (Fin 3 → V₈)) :
    jetTransportAt he e' (fun y => tripleFrame (frameMatrix he e' y)) x J =
      ((J.1.1, fun m => ∑ n, frameMatrix he e' x m n * J.1.2.1 n, J.1.2.2),
        fun i => (∑ k, frameMatrix he e' x i k • (J.2 k).1,
          fun j => ∑ l, (frameDeriv e' i (fun y => frameMatrix he e' y j l) x * J.1.2.1 l
            + frameMatrix he e' x j l * ∑ k, frameMatrix he e' x i k * (J.2 k).2.1 l),
          ∑ k, frameMatrix he e' x i k * (J.2 k).2.2)) := by
  have hB := contMDiff_tripleFrame he he'
  have hA : ∀ j l, MDifferentiableAt I 𝓘(ℝ) (fun y => frameMatrix he e' y j l) x := fun j l =>
    (contMDiff_frameMatrix he he' j l).mdifferentiableAt (by simp)
  have hd : ∀ (i : Fin 3) (P : V₈ →L[ℝ] ℝ),
      P (frameDeriv e' i (fun y => tripleFrame (frameMatrix he e' y)) x J.1) =
        frameDeriv e' i (fun y => P (tripleFrame (frameMatrix he e' y) J.1)) x := fun i P =>
    (frameDeriv_clm_apply e' i (P ∘L ContinuousLinearMap.apply ℝ V₈ J.1)
      (hB.mdifferentiableAt (by simp))).symm
  have hQ : ∀ (i : Fin 3) (P : V₈ →L[ℝ] ℍ[ℝ]),
      P (frameDeriv e' i (fun y => tripleFrame (frameMatrix he e' y)) x J.1) =
        frameDeriv e' i (fun y => P (tripleFrame (frameMatrix he e' y) J.1)) x := fun i P =>
    (frameDeriv_clm_apply e' i (P ∘L ContinuousLinearMap.apply ℝ V₈ J.1)
      (hB.mdifferentiableAt (by simp))).symm
  have hform : ∀ i j, (frameDeriv e' i (fun y => tripleFrame (frameMatrix he e' y)) x J.1).2.1 j =
      ∑ l, frameDeriv e' i (fun y => frameMatrix he e' y j l) x * J.1.2.1 l := fun i j => by
    refine (hd i ((ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ) ∘L
      ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ ∘L
        ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ))).trans ?_
    have hm : ∀ l, MDifferentiableAt I 𝓘(ℝ)
        (fun y => frameMatrix he e' y j l * J.1.2.1 l) x := fun l =>
      (hA j l).mul mdifferentiableAt_const
    show frameDeriv e' i (fun y => ∑ l, frameMatrix he e' y j l * J.1.2.1 l) x = _
    simp only [Fin.sum_univ_three]
    have h01 : MDifferentiableAt I 𝓘(ℝ) (fun y => frameMatrix he e' y j 0 * J.1.2.1 0 +
        frameMatrix he e' y j 1 * J.1.2.1 1) x := (hm 0).add (hm 1)
    rw [frameDeriv_fun_add e' i h01 (hm 2), frameDeriv_fun_add e' i (hm 0) (hm 1),
      frameDeriv_fun_mul e' i (hA j 0) mdifferentiableAt_const,
      frameDeriv_fun_mul e' i (hA j 1) mdifferentiableAt_const,
      frameDeriv_fun_mul e' i (hA j 2) mdifferentiableAt_const]
    simp [frameDeriv_fun_const]
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl rfl)) (funext fun i => ?_)
  have h1 : (frameDeriv e' i (fun y => tripleFrame (frameMatrix he e' y)) x J.1).1 = 0 := by
    refine (hQ i (ContinuousLinearMap.fst ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ))).trans ?_
    exact frameDeriv_fun_const e' i J.1.1 x
  have h2 : (frameDeriv e' i (fun y => tripleFrame (frameMatrix he e' y)) x J.1).2.2 = 0 := by
    refine (hd i (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ ∘L
      ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ))).trans ?_
    exact frameDeriv_fun_const e' i J.1.2.2 x
  refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) ?_)
  · simp [jetTransportAt, h1, Fin.sum_univ_three]
  · simp [jetTransportAt, hform, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · simp [jetTransportAt, h2, Fin.sum_univ_three]

omit [FiniteDimensional ℝ E] in
/-- On pairs the transport of triples is that of configurations. -/
theorem jetTransportAt_tripleFrame_pairJetToTriple (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (x : M)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    jetTransportAt he e' (fun y => tripleFrame (frameMatrix he e' y)) x (pairJetToTriple J) =
      pairJetToTriple (transportJet he e' x J) := by
  rw [jetTransportAt_tripleFrame he he']
  simp [transportJet]

/-- The segment from a positive multiple of the identity to the field consists of injective maps. -/
theorem injective_combination_tripleFrame {s θ : ℝ} (hs : 0 < s) (hθ : θ ∈ Icc (0 : ℝ) 1)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosDef) :
    Function.Injective (mapSegment θ (ContinuousLinearMap.lsmul ℝ ℝ s) (tripleFrame A)) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [mapSegment_apply] at hv
  have hv' : ((1 - θ) * s + θ) • v.1 = 0 ∧
      ((((1 - θ) * s) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) + θ • A).mulVec v.2.1 = 0 ∧
        ((1 - θ) * s + θ) * v.2.2 = 0 := by
    simpa [Prod.ext_iff, add_smul, Matrix.add_mulVec, Matrix.smul_mulVec, add_mul, smul_smul,
      mul_assoc] using hv
  have hne : (1 - θ) * s + θ ≠ 0 := by
    rcases hθ.2.eq_or_lt with h | h
    · simp [h]
    · exact (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) hs) hθ.1).ne'
  have hpd : ((((1 - θ) * s) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) + θ • A).PosDef := by
    rcases hθ.1.eq_or_lt with h | h
    · subst h
      simpa using (Matrix.PosDef.one (n := Fin 3) (R := ℝ)).smul hs
    · exact Matrix.PosDef.posSemidef_add
        (Matrix.PosSemidef.one.smul (mul_nonneg (sub_nonneg.2 hθ.2) hs.le)) (hA.smul h)
  refine Prod.ext ((smul_eq_zero.1 hv'.1).resolve_left hne) (Prod.ext ?_
    ((mul_eq_zero.1 hv'.2.2).resolve_left hne))
  exact Matrix.mulVec_injective_iff_isUnit.2 hpd.isUnit (by simpa using hv'.2.1)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- An invertible field on triples gives compatible bijections of `L²` and of `L²_1`. -/
theorem exists_tripleTransport (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {B : M → V₈ →L[ℝ] V₈}
    (hB : ContMDiff I 𝓘(ℝ, V₈ →L[ℝ] V₈) ∞ B) (hinj : ∀ x, Function.Injective (B x)) :
    ∃ (Φ : Lp TripleSpace 2 (frameVolume e) ≃L[ℝ] Lp TripleSpace 2 (frameVolume e'))
      (ΦX : ↥(frameSobolevJets V₈ he) ≃L[ℝ] ↥(frameSobolevJets V₈ he')),
      (∀ y, ⇑(Φ y) =ᵐ[frameVolume e'] fun x => tripleConj (B x) (y x)) ∧
      (∀ J, ∀ᵐ x ∂frameVolume e', (ΦX J).1 x = jetTransportAt he e' B x (J.1 x)) ∧
      ∀ J, tripleIncl he' (ΦX J) = Φ (tripleIncl he J) := by
  obtain ⟨Φ, hΦ⟩ := exists_lpTransportEquiv he he' (B := fun x => tripleConj (B x))
    ((contMDiff_const.clm_comp (hB.clm_comp contMDiff_const)))
    fun x => tripleEquiv.injective.comp ((hinj x).comp tripleEquiv.symm.injective)
  obtain ⟨ΦX, hΦX⟩ := exists_jetTransportEquiv he he' hB hinj
  refine ⟨Φ, ΦX, hΦ, hΦX, fun J => Lp.ext ?_⟩
  filter_upwards [coeFn_tripleIncl he' (ΦX J), hΦX J, hΦ (tripleIncl he J),
    (frameVolume_absolutelyContinuous_of_frames he he').ae_le (coeFn_tripleIncl he J)]
    with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  simp [jetTransportAt]

variable {u' : (x : M) → TangentSpace I x}

/-- **The sign is the parity of the flow from the zero configuration.** -/
theorem monopoleSign_eq_negOnePow_segmentFlow (hE : finrank ℝ E = 3)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)) ∧ ∀ x, u' x ≠ 0)
    (c' : Configuration he') :
    monopoleSign he' u' c' = ((SpectralFlow.segmentFlow (tripleIncl he')
      (linearizationL hE he' hu') 0 (jetValueFour hE he' _ c')).negOnePow : ℤˣ) := by
  classical
  have := completeSpace_frameSobolevJets (V := V₈) he'
  set S := linearizationL hE he' hu'
  have hS : ContinuousOn S univ := (continuous_linearizationL hE he' hu').continuousOn
  have hcr : ∀ p ∈ (univ : Set (Lp C₇ 4 (frameVolume e'))),
      SpectralFlow.CompactResolvent (tripleIncl he') (S p) := fun p _ =>
    compactResolvent_linearizationL hE he' hu' p
  set c₄ := jetValueFour hE he' (ℍ[ℝ] × (Fin 3 → ℝ)) c'
  set p₀ := formPart (frameVolume e') c₄
  have hsp : ∀ᵐ x ∂frameVolume e', p₀ x = ((0 : ℍ[ℝ]), (c'.1 x).1.2) := by
    filter_upwards [coeFn_smul_spinorPart_add_formPart (frameVolume e') c₄ 0,
      coeFn_jetValueFour hE he' c'] with x hx hc
    rw [zero_smul, zero_add] at hx
    rw [show p₀ x = _ from hx, show c₄ x = _ from hc, zero_smul]
  have h1 := isSpectralFlow_segmentFlow convex_univ hS hcr (x := (0 : Lp C₇ 4 (frameVolume e')))
    (y := p₀) trivial trivial
  have h2 := isSpectralFlow_segmentFlow convex_univ hS hcr (x := p₀) (y := c₄) trivial trivial
  have hev : Even (SpectralFlow.segmentFlow (tripleIncl he') S 0 p₀) := by
    refine even_of_isSpectralFlow_reducible he' hu' (fun t x => t • (c'.1 x).1.2)
      (α := 0) (β := 1) (isSpectralFlow_of_map _ (injective_tripleGerm _) (fun t μ => ?_) h1)
    refine eigenspace_linearizationOperator_eq_map hE he' hu' _ ?_ μ
    filter_upwards [Lp.coeFn_smul t p₀, hsp] with x hx hp
    rw [show lineMap (0 : Lp C₇ 4 (frameVolume e')) p₀ t = t • p₀ by
      simp [lineMap_apply_module], hx, Pi.smul_apply, hp, Prod.smul_mk, smul_zero]
  have hpath : SpectralFlow.IsSpectralFlow (linearizationPath he' u' c') 0 1
      (SpectralFlow.segmentFlow (tripleIncl he') S p₀ c₄) := by
    refine isSpectralFlow_of_map _ (injective_tripleGerm _) (fun t μ => ?_) h2
    refine eigenspace_linearizationOperator_eq_map hE he' hu' _ ?_ μ
    rw [lineMap_apply_module]
    filter_upwards [Lp.coeFn_add ((1 - t) • p₀) (t • c₄), Lp.coeFn_smul (1 - t) p₀,
      Lp.coeFn_smul t c₄, hsp, coeFn_jetValueFour hE he' c'] with x a1 a2 a3 a4 a5
    rw [a1, Pi.add_apply, a2, a3, Pi.smul_apply, Pi.smul_apply, a4,
      show c₄ x = (c'.1 x).1 from a5]
    exact Prod.ext (by simp) (by simp [← add_smul])
  rw [← segmentFlow_add convex_univ hS hcr (x := (0 : Lp C₇ 4 (frameVolume e'))) (y := p₀)
    (z := c₄) trivial trivial trivial, Int.negOnePow_add, Int.negOnePow_even _ hev, one_mul]
  unfold monopoleSign
  rcases Int.even_or_odd (SpectralFlow.segmentFlow (tripleIncl he') S p₀ c₄) with h | h
  · rw [if_pos ⟨inferInstance, hu', _, hpath, h⟩, Int.negOnePow_even _ h]
    rfl
  · rw [if_neg, Int.negOnePow_odd _ h]
    · rfl
    · rintro ⟨-, -, n, hn, hn'⟩
      exact (Int.not_even_iff_odd.2 h) (hn.unique hpath ▸ hn')

omit [T2Space M] in
/-- The adjoint of the transport is the weighted transpose. -/
theorem coeFn_adjoint_tripleFrame (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    {Φ : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e')}
    (hΦ : ∀ y, ⇑(Φ y) =ᵐ[frameVolume e'] fun x =>
      tripleConj (tripleFrame (frameMatrix he e' x)) (y x))
    (Y : Lp TripleSpace 2 (frameVolume e')) :
    ⇑(ContinuousLinearMap.adjoint Φ Y) =ᵐ[frameVolume e] fun x =>
      tripleConj (weightedTriple (frameMatrix he e' x) (frameRatio he e' x)) (Y x) := by
  obtain ⟨C, hC⟩ := exists_frameVolume_le_smul he' he
  obtain ⟨W, hW⟩ := exists_transportLp hC
    (A := fun x => tripleConj (weightedTriple (frameMatrix he e' x) (frameRatio he e' x)))
    (continuous_toContinuousLinearMap fun p => by
      have hA : ∀ i j, Continuous fun x => frameMatrix he e' x i j := fun i j =>
        (contMDiff_frameMatrix he he' i j).continuous
      have hc : Continuous (frameRatio he e') := (contMDiff_frameRatio he he').continuous
      simp only [tripleConj_apply, weightedTriple_apply]
      exact tripleEquiv.continuous.comp ((hc.smul continuous_const).prodMk
        ((continuous_pi fun l => hc.mul (continuous_finsetSum _ fun k _ =>
          (hA k l).mul continuous_const)).prodMk (hc.mul continuous_const))))
  have hadj : ContinuousLinearMap.adjoint Φ = W :=
    ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun Y y => by
      rw [L2.inner_def, L2.inner_def, integral_frameVolume_eq_integral_frameRatio_smul he he']
      refine integral_congr_ae ?_
      filter_upwards [hW Y,
        (frameVolume_absolutelyContinuous_of_frames he' he).ae_le (hΦ y)] with x h1 h2
      rw [h1, h2]
      simp only [tripleConj_apply, smul_eq_mul]
      nth_rw 1 [← tripleEquiv.apply_symm_apply (y x)]
      nth_rw 2 [← tripleEquiv.apply_symm_apply (Y x)]
      rw [inner_tripleEquiv_weightedTriple]).symm
  rw [hadj]
  exact hW Y

omit [T2Space M] in
/-- Division by the square root of the ratio of the volumes is an isometry. -/
theorem inner_tripleTransport_scalar (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ)
    {Φ : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e')}
    (hΦ : ∀ y, ⇑(Φ y) =ᵐ[frameVolume e'] fun x =>
      tripleConj (ContinuousLinearMap.lsmul ℝ ℝ (√(frameRatio he e' x))⁻¹) (y x))
    (y z : Lp TripleSpace 2 (frameVolume e)) : ⟪Φ y, Φ z⟫ = ⟪y, z⟫ := by
  rw [L2.inner_def, L2.inner_def, integral_frameVolume_eq_integral_frameRatio_smul he he']
  refine integral_congr_ae ?_
  have hac := frameVolume_absolutelyContinuous_of_frames he' he
  filter_upwards [hac.ae_le (hΦ y), hac.ae_le (hΦ z)] with x h1 h2
  rw [h1, h2]
  have hρ := frameRatio_pos he he' x
  simp only [tripleConj_apply, ContinuousLinearMap.lsmul_apply, map_smul,
    ContinuousLinearEquiv.apply_symm_apply, real_inner_smul_left, real_inner_smul_right,
    smul_eq_mul]
  rw [← mul_assoc (√(frameRatio he e' x))⁻¹, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hρ.le,
    mul_inv_cancel₀ hρ.ne', one_mul]

/-- The congruence by the field has the flow of the operators. -/
theorem segmentFlow_tripleFrame (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (hpos : ∀ x, (frameMatrix he e' x).PosDef)
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)) ∧ ∀ x, u' x ≠ 0)
    {Φ₁ : Lp TripleSpace 2 (frameVolume e) →L[ℝ] Lp TripleSpace 2 (frameVolume e')}
    (hΦ₁ : ∀ y, ⇑(Φ₁ y) =ᵐ[frameVolume e'] fun x =>
      tripleConj (tripleFrame (frameMatrix he e' x)) (y x))
    {X₁ : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he')}
    (hX₁ : ∀ J, ∀ᵐ x ∂frameVolume e', (X₁ J).1 x =
      jetTransportAt he e' (fun y => tripleFrame (frameMatrix he e' y)) x (J.1 x))
    (hj₁ : ∀ J, tripleIncl he' (X₁ J) = Φ₁ (tripleIncl he J))
    (p : Lp C₇ 4 (frameVolume e')) :
    SpectralFlow.segmentFlow (tripleIncl he)
        (fun q => congruence (linearizationL hE he' hu' q) Φ₁ X₁) 0 p =
      SpectralFlow.segmentFlow (tripleIncl he') (linearizationL hE he' hu') 0 p := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  have := completeSpace_frameSobolevJets (V := V₈) he'
  let B₀ : M → V₈ →L[ℝ] V₈ := fun x =>
    ContinuousLinearMap.lsmul ℝ ℝ (√(frameRatio he e' x))⁻¹
  have hs : ∀ x, 0 < (√(frameRatio he e' x))⁻¹ := fun x =>
    inv_pos.2 (Real.sqrt_pos.2 (frameRatio_pos he he' x))
  have hB₀ : ContMDiff I 𝓘(ℝ, V₈ →L[ℝ] V₈) ∞ B₀ := by
    refine (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V₈ →L[ℝ] V₈).contMDiff.comp (fun x => ?_)
    exact ((Real.contDiffAt_sqrt (frameRatio_pos he he' x).ne').inv
      (Real.sqrt_ne_zero'.2 (frameRatio_pos he he' x))).comp_contMDiffAt
        (contMDiff_frameRatio he he' x)
  obtain ⟨Φ₀, X₀, hΦ₀, hX₀, hj₀⟩ := exists_tripleTransport he he' hB₀ fun x v w h =>
    smul_right_injective V₈ (hs x).ne' h
  have hseg : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ x, Function.Injective
      (mapSegment θ (B₀ x) (tripleFrame (frameMatrix he e' x))) := fun θ hθ x =>
    injective_combination_tripleFrame (hs x) hθ (hpos x)
  have hA := contMDiff_tripleFrame he he'
  have hbij : ∀ θ ∈ Icc (0 : ℝ) 1,
      Function.Bijective (mapSegment θ (Φ₀ : _ →L[ℝ] Lp TripleSpace 2 (frameVolume e')) Φ₁) ∧
      Function.Bijective (mapSegment θ (X₀ : _ →L[ℝ] ↥(frameSobolevJets V₈ he')) X₁) := by
    intro θ hθ
    refine ⟨bijective_mapSegment_lp he he' (B₀ := fun x => tripleConj (B₀ x))
      (B₁ := fun x => tripleConj (tripleFrame (frameMatrix he e' x)))
      (contMDiff_const.clm_comp (hB₀.clm_comp contMDiff_const))
      (contMDiff_const.clm_comp (hA.clm_comp contMDiff_const)) (fun x => ?_) hΦ₀ hΦ₁,
      bijective_mapSegment_jet he he' hB₀ hA (hseg θ hθ) hX₀ hX₁⟩
    have e1 : mapSegment θ (tripleConj (B₀ x)) (tripleConj (tripleFrame (frameMatrix he e' x))) =
        tripleConj (mapSegment θ (B₀ x) (tripleFrame (frameMatrix he e' x))) :=
      ContinuousLinearMap.ext fun p => by
        simp only [mapSegment_apply, tripleConj_apply, map_add, map_smul]
    rw [e1]
    exact tripleEquiv.injective.comp ((hseg θ hθ x).comp tripleEquiv.symm.injective)
  have h0 : ∀ y : Lp TripleSpace 2 (frameVolume e),
      ⇑((Φ₀ : _ →L[ℝ] Lp TripleSpace 2 (frameVolume e')) y) =ᵐ[frameVolume e'] fun x =>
        tripleConj (ContinuousLinearMap.lsmul ℝ ℝ (√(frameRatio he e' x))⁻¹) (y x) := fun y => by
    rw [ContinuousLinearEquiv.coe_coe]
    exact hΦ₀ y
  have hiso : ∀ y z, ⟪Φ₀ y, Φ₀ z⟫ = ⟪y, z⟫ := fun y z => by
    simpa only [ContinuousLinearEquiv.coe_coe] using inner_tripleTransport_scalar he he' h0 y z
  exact segmentFlow_congruence_mapSegment (continuous_linearizationL hE he' hu')
    (compactResolvent_linearizationL hE he' hu') Φ₀ X₀ Φ₁ X₁ hiso hj₀ hj₁ hbij 0 p

/-- **The operators of the second frame on triples of the first.** -/
theorem exists_frameCongruence (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (hpos : ∀ x, (frameMatrix he e' x).PosDef)
    (hu' : ContMDiff I I.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I M)) ∧ ∀ x, u' x ≠ 0) :
    ∃ Te : Configuration he →
        ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e),
      (∃ K : Configuration he →L[ℝ]
          ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e),
        (∀ c, Te c = Te 0 + K c) ∧ ∀ c, IsCompactOperator (K c)) ∧
      (∀ c, SpectralFlow.CompactResolvent (tripleIncl he) (Te c)) ∧
      (∀ c J, ⇑(Te c J) =ᵐ[frameVolume e] fun x => tripleEquiv
        (weightedTriple (frameMatrix he e' x) (frameRatio he e' x)
          (linearizationSymbol he' u' x (transportJet he e' x (c.1 x)).1.1
            (transportJet he e' x (c.1 x)).1.2
            (jetTransportAt he e' (fun y => tripleFrame (frameMatrix he e' y)) x (J.1 x))))) ∧
      ∀ (c : Configuration he) (c' : Configuration he'),
        (∀ᵐ x ∂frameVolume e', c'.1 x = transportJet he e' x (c.1 x)) →
        monopoleSign he' u' c' =
          ((SpectralFlow.segmentFlow (tripleIncl he) Te 0 c).negOnePow : ℤˣ) := by
  have := completeSpace_frameSobolevJets (V := V₈) he
  have := completeSpace_frameSobolevJets (V := V₈) he'
  obtain ⟨Φ₁, X₁, hΦ₁, hX₁, hj₁⟩ := exists_tripleTransport he he' (contMDiff_tripleFrame he he')
    fun x => by
      simpa using injective_combination_tripleFrame one_pos ⟨zero_le_one, le_rfl⟩ (hpos x)
  obtain ⟨T, hT⟩ := exists_configurationTransport he he'
  let ι : Configuration he →L[ℝ] Lp C₇ 4 (frameVolume e') :=
    (jetValueFour hE he' _) ∘L (T : Configuration he →L[ℝ] Configuration he')
  let F : Lp C₇ 4 (frameVolume e') →
      ↥(frameSobolevJets V₈ he) →L[ℝ] Lp TripleSpace 2 (frameVolume e) := fun p =>
    congruence (linearizationL hE he' hu' p) (Φ₁ : _ →L[ℝ] Lp TripleSpace 2 (frameVolume e'))
      (X₁ : _ →L[ℝ] ↥(frameSobolevJets V₈ he'))
  refine ⟨fun c => F (ι c), exists_congruence_affine (linearizationL_eq_add hE he' hu')
      (isCompactOperator_jetFieldMul hE he' (potentialField he' hu')) ι _ _,
    fun c => compactResolvent_congruence (compactResolvent_linearizationL hE he' hu' _) Φ₁ X₁ hj₁,
    fun c J => ?_, fun c c' hc' => ?_⟩
  · have h0 : ∀ y : Lp TripleSpace 2 (frameVolume e),
        ⇑((Φ₁ : _ →L[ℝ] Lp TripleSpace 2 (frameVolume e')) y) =ᵐ[frameVolume e'] fun x =>
          tripleConj (tripleFrame (frameMatrix he e' x)) (y x) := fun y => by
      rw [ContinuousLinearEquiv.coe_coe]
      exact hΦ₁ y
    have hW := coeFn_adjoint_tripleFrame he he' h0
      (linearizationL hE he' hu' (ι c) (X₁ J))
    refine hW.trans ?_
    have hac := frameVolume_absolutelyContinuous_of_frames he' he
    filter_upwards [hac.ae_le (coeFn_linearizationL hE he' hu' (ι c) (X₁ J)),
      hac.ae_le (coeFn_jetValueFour hE he' (T c)), hac.ae_le (hT c), hac.ae_le (hX₁ J)]
      with x h2 h3 h4 h5
    show tripleConj _ (linearizationL hE he' hu' (ι c) (X₁ J) x) = _
    rw [h2, show ι c x = _ from h3, h4, h5]
    simp
  · have hc : T c = c' := Subtype.ext (Lp.ext (by
      filter_upwards [hT c, hc'] with x h1 h2
      rw [h1, h2]))
    have h := SpectralFlow.segmentFlow_comp_affineMap (tripleIncl he) F
      ι.toLinearMap.toAffineMap 0 c
    rw [monopoleSign_eq_negOnePow_segmentFlow hE he' hu' c',
      ← segmentFlow_tripleFrame hE he he' hpos hu'
        (Φ₁ := (Φ₁ : _ →L[ℝ] Lp TripleSpace 2 (frameVolume e')))
        (X₁ := (X₁ : _ →L[ℝ] ↥(frameSobolevJets V₈ he')))
        (fun y => by rw [ContinuousLinearEquiv.coe_coe]; exact hΦ₁ y)
        (fun J => by rw [ContinuousLinearEquiv.coe_coe]; exact hX₁ J)
        (fun J => by simp only [ContinuousLinearEquiv.coe_coe]; exact hj₁ J)]
    have h1 : ι.toLinearMap.toAffineMap 0 = 0 := map_zero ι
    have h2 : ι.toLinearMap.toAffineMap c = jetValueFour hE he' _ c' := by
      simp only [ι, LinearMap.coe_toAffineMap, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hc]
    rw [h1, h2] at h
    exact congrArg (fun n : ℤ => ((n.negOnePow : ℤˣ) : ℤ)) h.symm

end SeibergWitten
