/-
The slice and the constant functions inside the triples of class `L²_1`.
-/
import Canon.Lemmas.Manifold.FrameHodge.Harmonic
import Canon.Lemmas.Manifold.CircleLattice.Cover
import Canon.Lemmas.SeibergWitten.Invariance.Decomposition
import Canon.Lemmas.SeibergWitten.Invariance.Sign.Blocks.Core
import Canon.Lemmas.SeibergWitten.Invariance.Sign.LocallyConstantJets

/-!
# The slice and the constants inside the triples

The closure of the slice together with the constant functions is a closed subspace of the square
integrable triples.  Its orthogonal projection maps triples of class `L²_1` to the slice and the
constants, and what it annihilates are the triples of a differential and a function of mean zero.

## Main results

* `SeibergWitten.exists_sliceSplitting`: the inclusion and the projection.
* `SeibergWitten.exists_exact_of_slice_eq_zero`: the kernel of the projection.
-/

open MeasureTheory Set Module Quaternion Manifold Filter Manifold.SobolevEmbedding
open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace

noncomputable section

namespace SeibergWitten

/-- A bounded map with values in the range of a bounded injection factors through it by a bounded
map. -/
theorem exists_continuousLinearMap_lift {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {i : Y →L[ℝ] Z} (hi : Function.Injective i)
    (P : X →L[ℝ] Z) (h : ∀ x, ∃ y, i y = P x) : ∃ π : X →L[ℝ] Y, ∀ x, i (π x) = P x := by
  choose f hf using h
  let g : X →ₗ[ℝ] Y :=
    { toFun := f
      map_add' := fun a b => hi (by rw [map_add, hf, hf, hf, map_add])
      map_smul' := fun c a => hi (by rw [RingHom.id_apply, map_smul, hf, hf, map_smul]) }
  refine ⟨.ofSeqClosedGraph (g := g) fun u x y hu hgu => hi ?_, hf⟩
  refine (tendsto_nhds_unique ((i.continuous.tendsto y).comp hgu) ?_).trans (hf x).symm
  exact ((P.continuous.tendsto x).comp hu).congr fun n => (hf (u n)).symm

section Abstract

variable {X S Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- The Hilbert sum of a subspace and a line spanned by a unit vector orthogonal to it. -/
theorem exists_isometry_prod_line (T : Submodule ℝ Z) {u : Z} (huu : ⟪u, u⟫ = 1)
    (horth : ∀ y : T, ⟪(y : Z), u⟫ = 0) :
    ∃ ι : WithLp 2 (T × ℝ) →ₗᵢ[ℝ] Z, ∀ w, ι w = (w.fst : Z) + w.snd • u := by
  let ιl : WithLp 2 (T × ℝ) →ₗ[ℝ] Z :=
    T.subtype.comp (WithLp.fstL 2 ℝ T ℝ).toLinearMap +
      (WithLp.sndL 2 ℝ T ℝ).toLinearMap.smulRight u
  have hιl : ∀ w, ιl w = (w.fst : Z) + w.snd • u := fun w => rfl
  refine ⟨⟨ιl, fun w => ?_⟩, hιl⟩
  rw [norm_eq_sqrt_real_inner (ιl w), norm_eq_sqrt_real_inner w, hιl, inner_add_left,
    inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_comm (w.fst : Z) u, horth, huu,
    WithLp.prod_inner_apply, Submodule.coe_inner, RCLike.inner_apply, conj_trivial]
  simp

/-- A map whose pairings with a Hilbert sum of a space and a line come from a subspace of the
former is, followed by the adjoint inclusion, a bounded map into that subspace and the line. -/
theorem exists_adjoint_lift [CompleteSpace Z] {T : Type*} [NormedAddCommGroup T]
    [InnerProductSpace ℝ T] [CompleteSpace T] (jX : X →L[ℝ] Z) {incl : S →L[ℝ] T}
    (hincl : Function.Injective incl) (ι : WithLp 2 (T × ℝ) →ₗᵢ[ℝ] Z)
    (h : ∀ a, ∃ (s : S) (r : ℝ), ∀ w, ⟪jX a, ι w⟫ = ⟪incl s, w.fst⟫ + r * w.snd) :
    ∃ π : X →L[ℝ] S × ℝ, ∀ a, ContinuousLinearMap.adjoint ι.toContinuousLinearMap (jX a) =
      WithLp.toLp 2 (incl (π a).1, (π a).2) := by
  obtain ⟨π, hπ⟩ := exists_continuousLinearMap_lift
    (i := (((WithLp.prodContinuousLinearEquiv 2 ℝ T ℝ).symm : T × ℝ →L[ℝ] WithLp 2 (T × ℝ)) ∘L
      incl.prodMap (ContinuousLinearMap.id ℝ ℝ)))
    ((WithLp.prodContinuousLinearEquiv 2 ℝ T ℝ).symm.injective.comp
      (hincl.prodMap Function.injective_id))
    (ContinuousLinearMap.adjoint ι.toContinuousLinearMap ∘L jX) fun a => by
    obtain ⟨s, r, hsr⟩ := h a
    refine ⟨(s, r), ext_inner_right ℝ fun w => ?_⟩
    show ⟪WithLp.toLp 2 (incl s, r), w⟫ =
      ⟪ContinuousLinearMap.adjoint ι.toContinuousLinearMap (jX a), w⟫
    rw [ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap, hsr, WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    rfl
  exact ⟨π, fun a => (hπ a).symm⟩

end Abstract

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

variable (he : IsLocalFrameOn I E ∞ e univ)

/-- A function as a triple. -/
def functionTriple : ℝ →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) × ℝ :=
  (ContinuousLinearMap.inr ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)).comp (ContinuousLinearMap.inr ℝ (Fin 3 → ℝ) ℝ)

@[simp]
theorem functionTriple_apply (c : ℝ) : functionTriple c = (0, 0, c) := rfl

/-- The unit constant function, negatively oriented, with its jet. -/
theorem exists_constantTriple [Nonempty M] :
    ∃ (Pu : Lp TripleSpace 2 (frameVolume e))
      (C : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)),
      (⇑Pu =ᵐ[frameVolume e] fun _ =>
        tripleEquiv (functionTriple (-(Real.sqrt ((frameVolume e).real univ))⁻¹))) ∧
      ⟪Pu, Pu⟫ = 1 ∧ (∀ y : sliceTarget he, ⟪(y : Lp TripleSpace 2 (frameVolume e)), Pu⟫ = 0) ∧
      (∀ᵐ x ∂frameVolume e, C.1 x =
        (functionTriple (-(Real.sqrt ((frameVolume e).real univ))⁻¹), 0)) ∧
      tripleIncl he C = Pu := by
  have := isFiniteMeasure_frameVolume he
  set κ : ℝ := -(Real.sqrt ((frameVolume e).real univ))⁻¹ with hκ
  have hvol := frameVolume_real_univ_pos he
  have hu := (memLp_const (p := 2) (μ := frameVolume e) (tripleEquiv (functionTriple κ))).coeFn_toLp
  have hC : ∀ᵐ x ∂frameVolume e, (FrameHodge.smoothJet he (F := fun _ => functionTriple κ)
      contMDiff_const).1 x = (functionTriple κ, 0) := by
    filter_upwards [FrameHodge.coeFn_smoothJet he (F := fun _ => functionTriple κ)
      contMDiff_const] with x hx
    rw [hx]
    simp [FrameHodge.frameDeriv_constant, Pi.zero_def]
  refine ⟨(memLp_const (tripleEquiv (functionTriple κ))).toLp _, _, hu, ?_, fun y => ?_, hC,
    Lp.ext ?_⟩
  · rw [L2.inner_def, integral_congr_ae (g := fun _ => κ * κ) (hu.mono fun x hx => by
      simp only [hx]
      rw [inner_tripleEquiv 0]
      simp [spinorInner]), integral_const, smul_eq_mul, mul_comm, hκ, neg_mul_neg, ← mul_inv,
      Real.mul_self_sqrt hvol.le, inv_mul_cancel₀ hvol.ne']
  · refine closure_minimal ?_ (isClosed_eq (continuous_id.inner continuous_const)
      continuous_const) y.2
    rintro _ ⟨f, rfl⟩
    show ⟪sliceValue he f, _⟫ = 0
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hu, coeFn_sliceValue he f] with x h1 h2
    rw [h1, h2, Pi.zero_apply, inner_tripleEquiv 0]
    simp [spinorInner]
  · filter_upwards [coeFn_tripleIncl he (FrameHodge.smoothJet he (F := fun _ => functionTriple κ)
      contMDiff_const), hC, hu] with x h1 h2 h3
    rw [h1, h2, h3]

omit [T2Space M] [CompactSpace M] in
/-- On the closure of the slice only the pair of a triple counts. -/
theorem inner_tripleIncl_sliceTarget
    {a : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)} {b : Configuration he}
    (hb : ∀ᵐ x ∂frameVolume e, (b.1 x).1 = tripleToPair (a.1 x).1) (y : sliceTarget he) :
    ⟪tripleIncl he a, (y : Lp TripleSpace 2 (frameVolume e))⟫ =
      ⟪pairEmbedding (frameVolume e) (jetValue he _ b),
        (y : Lp TripleSpace 2 (frameVolume e))⟫ := by
  refine closure_minimal ?_ (isClosed_eq (continuous_const.inner continuous_id)
    (continuous_const.inner continuous_id)) y.2
  rintro _ ⟨f, rfl⟩
  show ⟪_, sliceValue he f⟫ = ⟪_, sliceValue he f⟫
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_sliceValue he f, coeFn_tripleIncl he a, ContinuousLinearMap.coeFn_compLp
      ((tripleEquiv : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] TripleSpace).comp pairToTriple)
      (jetValue he (ℍ[ℝ] × (Fin 3 → ℝ)) b), coeFn_jetValue he b, hb] with x h1 h2 h3 h4 h5
  rw [show pairEmbedding (frameVolume e) (jetValue he _ b) x =
    tripleEquiv (pairToTriple (jetValue he (ℍ[ℝ] × (Fin 3 → ℝ)) b x)) from h3, h1, h2, h4, h5,
    inner_tripleEquiv 0, inner_tripleEquiv 0]
  simp [spinorInner, tripleToPair]

/-- The pairings of a triple of class `L²_1` with the slice and a constant come from the
slice. -/
theorem exists_inner_tripleIncl {Pu : Lp TripleSpace 2 (frameVolume e)}
    {ι : WithLp 2 (sliceTarget he × ℝ) →ₗᵢ[ℝ] Lp TripleSpace 2 (frameVolume e)}
    (hι : ∀ w, ι w = (w.fst : Lp TripleSpace 2 (frameVolume e)) + w.snd • Pu)
    (a : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)) :
    ∃ (s : coclosedSlice he) (r : ℝ), ∀ w,
      ⟪tripleIncl he a, ι w⟫ = ⟪sliceIncl he s, w.fst⟫ + r * w.snd := by
  obtain ⟨Q, hQ⟩ := exists_jetComp he tripleToPair
  obtain ⟨s, v, hsv⟩ := exists_slice_add_exact he (Q a)
  refine ⟨s, ⟪tripleIncl he a, Pu⟫, fun w => ?_⟩
  rw [hι, inner_add_right, real_inner_smul_right,
    inner_tripleIncl_sliceTarget he (b := Q a) ((hQ a).mono fun x hx => congrArg Prod.fst hx)
      w.fst, hsv, map_add, inner_add_left,
    real_inner_comm (w.fst : Lp TripleSpace 2 (frameVolume e))
      (pairEmbedding (frameVolume e) (exactPair he v)), inner_sliceTarget_exact, add_zero,
    Submodule.coe_inner, mul_comm]
  rfl

omit [T2Space M] [CompactSpace M] in
/-- The inclusion of the slice and a line into the triples of class `L²_1`. -/
theorem exists_sliceDomainInclusion {κ : ℝ}
    {C : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)}
    (hC : ∀ᵐ x ∂frameVolume e, C.1 x = (functionTriple κ, 0)) :
    ∃ ιX : coclosedSlice he × ℝ →L[ℝ] ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he),
      (∀ σ, tripleIncl he (ιX σ) = sliceValue he σ.1 + σ.2 • tripleIncl he C) ∧
      ∀ σ, ∀ᵐ x ∂frameVolume e,
        (ιX σ).1 x = pairJetToTriple (σ.1.1.1 x) + (functionTriple (κ * σ.2), 0) := by
  refine (exists_jetComp he pairToTriple).elim fun N hN => ?_
  have hN' : ∀ f : coclosedSlice he, tripleIncl he (N f.1) = sliceValue he f := fun f => by
    refine Lp.ext ?_
    filter_upwards [coeFn_tripleIncl he (N f.1), hN f.1, coeFn_sliceValue he f] with x h1 h2 h3
    rw [h1, h2, h3]
  refine ⟨(N.comp ((coclosedSlice he).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _))) +
    (ContinuousLinearMap.snd ℝ (coclosedSlice he) ℝ).smulRight C, fun σ => ?_, fun σ => ?_⟩
  · show tripleIncl he (N σ.1.1 + σ.2 • C) = _
    rw [map_add, map_smul, hN']
  · show ∀ᵐ x ∂frameVolume e, (N σ.1.1 + σ.2 • C).1 x = _
    filter_upwards [Lp.coeFn_add (N σ.1.1).1 (σ.2 • C).1, Lp.coeFn_smul σ.2 C.1, hN σ.1.1, hC]
      with x h1 h2 h3 h4
    rw [show (N σ.1.1 + σ.2 • C).1 x = ((N σ.1.1).1 + (σ.2 • C).1) x from rfl, h1, Pi.add_apply,
      show (σ.2 • C).1 x = σ.2 • C.1 x from h2, h3, h4, pairJetToTriple_apply]
    refine congrArg₂ (· + ·) rfl ?_
    rw [Prod.smul_mk, smul_zero, ← map_smul, smul_eq_mul, mul_comm]

/-- **The slice and the constant functions inside the triples**: an isometric inclusion of the
Hilbert sum of the closure of the slice and a line into the square integrable triples, compatible
with the domains, with `c` going to the constant function `-c / √vol`, and the projection. -/
theorem exists_sliceSplitting [Nonempty M] :
    ∃ (ι : WithLp 2 (sliceTarget he × ℝ) →ₗᵢ[ℝ] Lp TripleSpace 2 (frameVolume e))
      (ιX : coclosedSlice he × ℝ →L[ℝ] ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he))
      (π : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he) →L[ℝ] coclosedSlice he × ℝ),
      (∀ w, ⇑(ι w) =ᵐ[frameVolume e] fun x => (w.fst : Lp TripleSpace 2 (frameVolume e)) x +
        tripleEquiv (functionTriple (-(Real.sqrt ((frameVolume e).real univ))⁻¹ * w.snd))) ∧
      (∀ σ, tripleIncl he (ιX σ) = ι (WithLp.toLp 2 (sliceIncl he σ.1, σ.2))) ∧
      (∀ σ, ∀ᵐ x ∂frameVolume e, (ιX σ).1 x = pairJetToTriple (σ.1.1.1 x) +
        (functionTriple (-(Real.sqrt ((frameVolume e).real univ))⁻¹ * σ.2), 0)) ∧
      ∀ a, ContinuousLinearMap.adjoint ι.toContinuousLinearMap (tripleIncl he a) =
        WithLp.toLp 2 (sliceIncl he (π a).1, (π a).2) := by
  refine (exists_constantTriple he).elim fun Pu h => h.elim fun C h => ?_
  refine (exists_isometry_prod_line (sliceTarget he) h.2.1 h.2.2.1).elim fun ι hι => ?_
  refine (exists_sliceDomainInclusion he h.2.2.2.1).elim fun ιX hιX => ?_
  have := completeSpace_coclosedSlice he
  have := completeSpace_frameSobolevJets (V := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he
  refine (exists_adjoint_lift (tripleIncl he) (injective_sliceIncl he) ι
    (exists_inner_tripleIncl he hι)).elim fun π hπ => ?_
  refine ⟨ι, ιX, π, fun w => ?_, fun σ => ?_, hιX.2, hπ⟩
  · rw [hι]
    filter_upwards [Lp.coeFn_add (w.fst : Lp TripleSpace 2 (frameVolume e)) (w.snd • Pu),
      Lp.coeFn_smul w.snd Pu, h.1] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, ← map_smul, ← map_smul, smul_eq_mul, mul_comm]
  · rw [hιX.1 σ, h.2.2.2.2, hι]
    rfl

/-- **The kernel of the projection**: a triple of class `L²_1` orthogonal to the slice is a
differential next to a function. -/
theorem exists_exact_of_slice_eq_zero (a : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he))
    (hs : ∀ f, ⟪tripleIncl he a, sliceValue he f⟫ = 0) :
    ∃ v : ↥(frameSobolevJets ℝ he),
      ∀ᵐ x ∂frameVolume e, (a.1 x).1.1 = 0 ∧ (a.1 x).1.2.1 = (v.1 x).2 := by
  obtain ⟨Q, hQ⟩ := exists_jetComp he tripleToPair
  obtain ⟨s, v, hsv⟩ := exists_slice_add_exact he (Q a)
  have h1 := inner_tripleIncl_sliceTarget he (a := a) (b := Q a)
    ((hQ a).mono fun x hx => congrArg Prod.fst hx) (sliceIncl he s)
  rw [coe_sliceIncl, hs s, hsv, map_add, inner_add_left,
    real_inner_comm (sliceValue he s) (pairEmbedding (frameVolume e) (exactPair he v)),
    ← coe_sliceIncl, inner_sliceTarget_exact, add_zero] at h1
  have hs0 : sliceIncl he s = 0 := Subtype.ext (inner_self_eq_zero.1 h1.symm)
  rw [injective_sliceIncl he (hs0.trans (map_zero _).symm), Submodule.coe_zero, map_zero,
    zero_add] at hsv
  refine ⟨v, ?_⟩
  filter_upwards [coeFn_jetValue he (Q a), hQ a, coeFn_exactPair he v] with x h2 h3 h4
  rw [hsv, h4, h3] at h2
  exact ⟨(congrArg Prod.fst h2).symm, (congrArg Prod.snd h2).symm⟩

end SeibergWitten
