/-
The equations in the co-closed slice with a multiplier, from `L²_1` to `L²`.
-/
import Canon.Lemmas.Analysis.ParametrisedTransversality.Index
import Canon.Lemmas.Manifold.FrameHodge.Operator
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Flow
import Canon.Lemmas.SeibergWitten.MonopoleMap.Map

/-!
# The equations in the slice with a multiplier

A triple `(ψ, a, f)` is sent to the value of the Seiberg-Witten map at `(ψ, a)`, moved by the
tangent of the gauge orbit at `(ψ, a)` along `f`, and to `2 d* a`.  From `L²_1` to the square
integrable triples with function of integral zero this is a smooth map.  Its derivatives are
Fredholm of index one, and where `f = 0` the derivative is the linearised operator with the
function row of the trivial configuration.

## Main definitions and results

* `SeibergWitten.sliceEquation`, `SeibergWitten.sliceSymbol`: the map and its derivative at a
  point.
* `SeibergWitten.sliceRange`: the target.
* `SeibergWitten.exists_sliceMap`: the map.
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold
open Manifold.SobolevEmbedding
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace SeibergWitten

attribute [local instance] holderTriple_four fact_one_le_four

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

open LinearMap.FiniteRangeSetoid in
/-- An equivalence followed by the projection to the orthogonal complement of a line is Fredholm
of index one. -/
theorem isFredholm_orthogonalProjection_comp {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (e : X ≃L[ℝ] Y) {v : Y} (hv : v ≠ 0) :
    ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto ∘L (e : X →L[ℝ] Y)).IsFredholm ∧
      ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto ∘L (e : X →L[ℝ] Y)).toLinearMap.index = 1 := by
  set u := (ℝ ∙ v)ᗮ.orthogonalProjectionOnto ∘L (e : X →L[ℝ] Y) with hu
  have hker : u.toLinearMap.ker = ℝ ∙ e.symm v := by
    ext x
    simp only [hu, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, Submodule.orthogonalProjectionOnto_eq_zero_iff,
      Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, by rw [← map_smul, hc, e.symm_apply_apply]⟩,
      fun ⟨c, hc⟩ => ⟨c, by rw [← hc, map_smul, e.apply_symm_apply]⟩⟩
  have hsurj : Function.Surjective u := fun z => ⟨e.symm z.1, by simp [hu]⟩
  refine ⟨ContinuousLinearMap.isFredholm_iff_exists_isQuasiInverse.2
    ⟨(e.symm : Y →L[ℝ] X) ∘L (ℝ ∙ v)ᗮ.subtypeL, ?_, ?_⟩, ?_⟩
  · refine LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.2
      (LinearMap.hasFiniteRange_iff_range.2 ?_)
    refine (Submodule.fg_iff_finiteDimensional _).2
      (Submodule.finiteDimensional_of_le (S₂ := ℝ ∙ e.symm v) ?_)
    rintro _ ⟨x, rfl⟩
    rw [← hker, LinearMap.mem_ker]
    simp [hu]
  · refine LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.2
      (LinearMap.hasFiniteRange_iff_range.2 ?_)
    convert Submodule.fg_bot
    refine LinearMap.range_eq_bot.2 (LinearMap.ext fun z => ?_)
    simp [hu]
  · rw [LinearMap.index_of_surjective (f := u.toLinearMap) hsurj, hker,
      finrank_span_singleton (fun h => hv (by simpa using congrArg e h))]
    rfl

/-- A triple with its function removed. -/
def pairProj : V₈ →L[ℝ] V₈ := pairToTriple.comp tripleToPair

@[simp] theorem pairProj_apply (v : V₈) : pairProj v = (v.1, v.2.1, 0) := rfl

/-- Half of the pair of a triple next to all of its function. -/
def selectTriple : V₈ →L[ℝ] V₈ := ContinuousLinearMap.id ℝ V₈ - (1 / 2 : ℝ) • pairProj

theorem selectTriple_apply (v : V₈) :
    selectTriple v = ((1 / 2 : ℝ) • v.1, (1 / 2 : ℝ) • v.2.1, v.2.2) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [selectTriple]; module
  · simp [selectTriple]; module
  · simp [selectTriple]

/-- Where the function vanishes the polarisation of the quadratic part is the cross term. -/
theorem pairProj_cross_selectTriple (n : Fin 3 → ℝ) {v : V₈} (hv : v.2.2 = 0) (w : V₈) :
    pairProj (linearizationCross n (tripleToPair v) (selectTriple w)) +
        pairProj (linearizationCross n (tripleToPair w) (selectTriple v)) =
      pairProj (linearizationCross n (tripleToPair v) w) := by
  have hv' : selectTriple v = (1 / 2 : ℝ) • pairToTriple (tripleToPair v) := by
    rw [selectTriple_apply, hv]
    simp
  have hw : selectTriple w = (1 / 2 : ℝ) • pairToTriple (tripleToPair w) + (0, 0, w.2.2) := by
    rw [selectTriple_apply]
    simp
  have hw' : w = pairToTriple (tripleToPair w) + (0, 0, w.2.2) := by simp
  conv_rhs => rw [hw']
  rw [hv', hw]
  simp only [map_add, map_smul, pairProj, ContinuousLinearMap.comp_apply]
  have h := congrArg pairToTriple (tripleToPair_cross_symm n (tripleToPair v) (tripleToPair w))
  simp only [map_add, map_smul] at h
  linear_combination (norm := module) h

/-- A compact change of an operator with compact resolvent, followed by the projection to the
orthogonal complement of a line, is Fredholm of index one. -/
theorem isFredholm_projection_comp_of_compactResolvent {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {j T K : X →L[ℝ] Y} (hT : SpectralFlow.CompactResolvent j T)
    (hK : IsCompactOperator K) {v : Y} (hv : v ≠ 0) :
    ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto ∘L (T + K)).IsFredholm ∧
      (Function.Surjective ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto ∘L (T + K)) →
        finrank ℝ ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto ∘L (T + K)).toLinearMap.ker = 1) := by
  obtain ⟨k, hk⟩ := hT.exists_bijective
  set eq := SpectralFlow.CompactResolvent.equivOfBijective hk
  obtain ⟨hu1, hidx⟩ := isFredholm_orthogonalProjection_comp eq hv
  have heq : (eq : X →L[ℝ] Y) = T - k • j := ContinuousLinearMap.ext fun a => by simp [eq]
  have hK' : IsCompactOperator ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto ∘L (T + K) -
      (ℝ ∙ v)ᗮ.orthogonalProjectionOnto ∘L (eq : X →L[ℝ] Y)) := by
    have h3 : IsCompactOperator (k • j) := hT.isCompactOperator.smul k
    rw [heq, ← ContinuousLinearMap.comp_sub, show T + K - (T - k • j) = K + k • j by abel]
    exact (hK.add h3).clm_comp (ℝ ∙ v)ᗮ.orthogonalProjectionOnto
  obtain ⟨h1, -, h3⟩ := ParametrisedTransversality.finrank_ker_of_add_compact hu1 hK'
  exact ⟨h1, fun hs => by exact_mod_cast (h3 hs).2.trans hidx⟩

/-- A quadratic polynomial with values in a subspace, as a map into it. -/
theorem exists_quadratic_into {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (Z : Submodule ℝ Y) [Z.HasOrthogonalProjection]
    {G : Y} (T : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y) (hG : G ∈ Z) (hT : ∀ h, T h ∈ Z)
    (hB : ∀ J h, B J h ∈ Z) :
    ∃ F : X → Z, ContDiff ℝ ∞ F ∧ (∀ J, (F J : Y) = G + T J + B J J) ∧
      (∀ J, fderiv ℝ F J = Z.orthogonalProjectionOnto ∘L (T + (B J + B.flip J))) ∧
      ∀ J h, (fderiv ℝ F J h : Y) = T h + B J h + B h J := by
  have hq := fun J => hasFDerivAt_quadraticPolynomial G T B J
  have hπ : ∀ g ∈ Z, ((Z.orthogonalProjectionOnto g : Z) : Y) = g := fun g hg =>
    Submodule.starProjection_eq_self_iff.2 hg
  have hd : ∀ J, fderiv ℝ (fun J => Z.orthogonalProjectionOnto (G + T J + B J J)) J =
      Z.orthogonalProjectionOnto ∘L (T + (B J + B.flip J)) := fun J => by
    rw [← add_assoc]
    exact (Z.orthogonalProjectionOnto.hasFDerivAt.comp J (hq J).1).fderiv
  refine ⟨_, Z.orthogonalProjectionOnto.contDiff.comp (hq 0).2,
    fun J => hπ _ (add_mem (add_mem hG (hT J)) (hB J J)), hd, fun J h => ?_⟩
  show ((fderiv ℝ (fun J => Z.orthogonalProjectionOnto (G + T J + B J J)) J h : Z) : Y) = _
  rw [hd]
  refine (hπ _ (add_mem (hT h) (add_mem (hB J h) (hB h J)))).trans ?_
  exact (add_assoc _ _ _).symm

/-- The bilinear part at a point, for the direction `n`. -/
def sliceFieldAt (n : Fin 3 → ℝ) : C₇ →L[ℝ] V₈ →L[ℝ] TripleSpace :=
  (ContinuousLinearMap.compL ℝ V₈ TripleSpace TripleSpace
      ((tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L pairProj ∘L
        (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)) ∘L
    ContinuousLinearMap.precomp TripleSpace selectTriple) ∘L potentialAt n

theorem sliceFieldAt_apply (n : Fin 3 → ℝ) (c : C₇) (v : V₈) :
    sliceFieldAt n c v = tripleEquiv (pairProj (linearizationCross n c (selectTriple v))) := by
  simp [sliceFieldAt, potentialAt_apply]

/-- The sum of three classes, almost everywhere. -/
theorem coeFn_add_add {α W : Type*} [MeasurableSpace α] [NormedAddCommGroup W] {μ : Measure α}
    {p : ENNReal} {a b c : Lp W p μ} {fa fb fc : α → W} (ha : ⇑a =ᵐ[μ] fa) (hb : ⇑b =ᵐ[μ] fb)
    (hc : ⇑c =ᵐ[μ] fc) : ⇑(a + b + c) =ᵐ[μ] fun x => fa x + fb x + fc x := by
  filter_upwards [Lp.coeFn_add (a + b) c, Lp.coeFn_add a b, ha, hb, hc] with x h1 h2 h3 h4 h5
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, h5]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The jet of the pair of a jet of a triple. -/
def pairOfJet (J : V₈ × (Fin 3 → V₈)) : C₇ × (Fin 3 → C₇) :=
  (tripleToPair J.1, fun i => tripleToPair (J.2 i))

/-- The jet of the function of a jet of a triple, as a triple. -/
def functionJet (J : V₈ × (Fin 3 → V₈)) : V₈ × (Fin 3 → V₈) :=
  ((0, 0, J.1.2.2), fun i => (0, 0, (J.2 i).2.2))

/-- The equations at the jet of a triple `(ψ, a, f)`: the Seiberg-Witten map at `(ψ, a)` moved by
the gauge direction of `f`, and `2 d* a`. -/
def sliceEquation (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) (J : V₈ × (Fin 3 → V₈)) : V₈ :=
  pairToTriple (seibergWittenAt he u η x (pairOfJet J) +
      tripleToPair (linearizationSymbol he u x J.1.1 J.1.2.1 (functionJet J))) +
    (0, 0, (linearizationSymbol he u x 0 0 J).2.2)

/-- The linearised operator at `(ψ, a)` with the function row of the trivial configuration. -/
def sliceSymbol (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (x : M)
    (p : C₇) (J : V₈ × (Fin 3 → V₈)) : V₈ :=
  pairToTriple (tripleToPair (linearizationSymbol he u x p.1 p.2 J)) +
    (0, 0, (linearizationSymbol he u x 0 0 J).2.2)

theorem sliceSymbol_eq (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (x : M) (p : C₇) (J : V₈ × (Fin 3 → V₈)) :
    sliceSymbol he u x p J =
      linearizationSymbol he u x 0 0 J + pairProj (linearizationCross (direction he u x) p J.1) := by
  rw [sliceSymbol, linearizationSymbol_eq_add_cross he u x p.1 p.2]
  simp [Prod.ext_iff]

theorem sliceEquation_eq (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) (J : V₈ × (Fin 3 → V₈)) :
    sliceEquation he u η x J =
      pairToTriple (seibergWittenAt he u η x 0) + linearizationSymbol he u x 0 0 J +
        pairProj (linearizationCross (direction he u x) (tripleToPair J.1) (selectTriple J.1)) := by
  have hJ : J = pairJetToTriple (pairOfJet J) + functionJet J := by
    refine Prod.ext (by simp [pairOfJet, functionJet]) (funext fun i => ?_)
    simp [pairOfJet, functionJet]
  have hs : selectTriple J.1 =
      (1 / 2 : ℝ) • pairToTriple (tripleToPair J.1) + (0, 0, J.1.2.2) := by
    rw [selectTriple_apply]
    simp
  have hsum : linearizationSymbol he u x 0 0 J =
      linearizationSymbol he u x 0 0 (pairJetToTriple (pairOfJet J)) +
        linearizationSymbol he u x 0 0 (functionJet J) := by
    conv_lhs => rw [hJ]
    exact linearizationSymbol_add he u x 0 0 _ _
  rw [sliceEquation, ← seibergWittenAt_zero_add, linearizationSymbol_eq_add_cross he u x J.1.1,
    hs, show (J.1.1, J.1.2.1) = tripleToPair J.1 from rfl,
    show (functionJet J).1 = ((0 : ℍ[ℝ]), (0 : Fin 3 → ℝ), J.1.2.2) from rfl,
    show (pairOfJet J).1 = tripleToPair J.1 from rfl]
  simp only [map_add, map_smul, pairProj, ContinuousLinearMap.comp_apply]
  rw [hsum]
  simp only [pairToTriple_apply, tripleToPair_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp; abel
  · simp; abel
  · simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- The constant triple with function one, as a jet. -/
def unitFunction (he : IsLocalFrameOn I E ∞ e univ) : ↥(frameSobolevJets V₈ he) :=
  FrameHodge.smoothJet he (contMDiff_const (c := ((0, 0, 1) : V₈)))

theorem coeFn_unitFunction (he : IsLocalFrameOn I E ∞ e univ) :
    ∀ᵐ x ∂frameVolume e, (unitFunction he).1 x = ((0, 0, 1), 0) := by
  filter_upwards [FrameHodge.coeFn_smoothJet he (contMDiff_const (c := ((0, 0, 1) : V₈)))] with x hx
  refine hx.trans (Prod.ext rfl (funext fun i => ?_))
  simp [frameDeriv]; rfl

/-- The square integrable triples whose function has integral zero. -/
def sliceRange (he : IsLocalFrameOn I E ∞ e univ) :
    Submodule ℝ (Lp TripleSpace 2 (frameVolume e)) :=
  (ℝ ∙ tripleIncl he (unitFunction he))ᗮ

instance (he : IsLocalFrameOn I E ∞ e univ) : CompleteSpace (sliceRange he) :=
  (Submodule.isClosed_orthogonal _).completeSpace_coe

instance (he : IsLocalFrameOn I E ∞ e univ) : (sliceRange he).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- The product with the constant function is the integral of the function. -/
theorem inner_tripleIncl_unitFunction (he : IsLocalFrameOn I E ∞ e univ)
    (g : Lp TripleSpace 2 (frameVolume e)) :
    ⟪tripleIncl he (unitFunction he), g⟫ =
      ∫ x, (tripleEquiv.symm (g x)).2.2 ∂frameVolume e := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_tripleIncl he (unitFunction he), coeFn_unitFunction he] with x h1 h2
  rw [h1, h2, ← tripleEquiv.apply_symm_apply (g x), inner_tripleEquiv 0,
    tripleEquiv.symm_apply_apply]
  simp [spinorInner]

theorem mem_sliceRange_iff {he : IsLocalFrameOn I E ∞ e univ}
    {g : Lp TripleSpace 2 (frameVolume e)} :
    g ∈ sliceRange he ↔ ∫ x, (tripleEquiv.symm (g x)).2.2 ∂frameVolume e = 0 := by
  rw [sliceRange, Submodule.mem_orthogonal_singleton_iff_inner_right,
    inner_tripleIncl_unitFunction]

variable {u : (x : M) → TangentSpace I x}

/-- The operator of the trivial configuration kills the constant function. -/
theorem linearizationL_unitFunction (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0) :
    linearizationL hE he hu 0 (unitFunction he) = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_linearizationL hE he hu 0 (unitFunction he), coeFn_unitFunction he,
    Lp.coeFn_zero C₇ 4 (frameVolume e), Lp.coeFn_zero TripleSpace 2 (frameVolume e)]
    with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  simp [linearizationSymbol, linearizationSpinor, linearizationFunction, dirac,
    spinorDeriv, clifford, spinorSMul, spinorInner]
  funext k
  simp [linearizationForm, quadraticPolar_im, clifford, spinorSMul, spinorInner]

/-- The operator of the trivial configuration maps to the target. -/
theorem linearizationL_zero_mem_sliceRange (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (h : ↥(frameSobolevJets V₈ he)) : linearizationL hE he hu 0 h ∈ sliceRange he := by
  rw [sliceRange, Submodule.mem_orthogonal_singleton_iff_inner_right,
    ← inner_linearizationL hE he hu 0, linearizationL_unitFunction, inner_zero_left]

/-- Triples without function lie in the target. -/
theorem mem_sliceRange_of_pairProj {he : IsLocalFrameOn I E ∞ e univ}
    {g : Lp TripleSpace 2 (frameVolume e)} {v : M → V₈}
    (hg : ⇑g =ᵐ[frameVolume e] fun x => tripleEquiv (pairProj (v x))) : g ∈ sliceRange he := by
  rw [mem_sliceRange_iff]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hg] with x hx
  simp [hx]

/-- The constant function is not zero in mean square. -/
theorem tripleIncl_unitFunction_ne_zero [Nonempty M] (he : IsLocalFrameOn I E ∞ e univ) :
    tripleIncl he (unitFunction he) ≠ 0 := by
  intro h0
  have h1 := inner_tripleIncl_unitFunction he (tripleIncl he (unitFunction he))
  rw [h0, inner_zero_left, eq_comm] at h1
  have := isOpenPosMeasure_frameVolume he
  have := isFiniteMeasure_frameVolume he
  have h2 : ∫ x, (tripleEquiv.symm ((tripleIncl he (unitFunction he)) x)).2.2 ∂frameVolume e =
      ∫ _x, (1 : ℝ) ∂frameVolume e := integral_congr_ae (by
    filter_upwards [coeFn_tripleIncl he (unitFunction he), coeFn_unitFunction he] with x e1 e2
    rw [e1, e2, tripleEquiv.symm_apply_apply])
  rw [h0] at h2
  rw [h1, integral_const, smul_eq_mul, mul_one, eq_comm, measureReal_eq_zero_iff] at h2
  exact (isOpen_univ (X := M)).measure_ne_zero (frameVolume e) univ_nonempty h2

/-- The field of the bilinear part. -/
def sliceField (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0) :
    C(M, C₇ →L[ℝ] V₈ →L[ℝ] TripleSpace) :=
  ⟨fun x => sliceFieldAt (direction he u x),
    (ContinuousLinearMap.compL ℝ C₇ (V₈ →L[ℝ] TripleSpace) (V₈ →L[ℝ] TripleSpace) _).continuous.comp
      (potentialField he hu).continuous⟩

/-- The bilinear part, with compact partial maps. -/
theorem exists_sliceBilinear (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0) :
    ∃ Bs : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he) →L[ℝ]
        Lp TripleSpace 2 (frameVolume e),
      (∀ J h, Bs J h =ᵐ[frameVolume e] fun x => tripleEquiv (pairProj
        (linearizationCross (direction he u x) (tripleToPair (J.1 x).1)
          (selectTriple (h.1 x).1)))) ∧
      ∀ J, IsCompactOperator (Bs J) ∧ IsCompactOperator (Bs.flip J) := by
  obtain ⟨p, hp⟩ := exists_jetComp he tripleToPair
  let B := sliceField he hu
  let Bs : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he) →L[ℝ]
      Lp TripleSpace 2 (frameVolume e) := jetFieldMul hE he B ∘L (jetValueFour hE he C₇ ∘L p)
  have hB : ∀ J h, Bs J h =ᵐ[frameVolume e] fun x => B x (tripleToPair (J.1 x).1) (h.1 x).1 :=
    fun J h => by
    filter_upwards [coeFn_jetFieldMul hE he B (jetValueFour hE he C₇ (p J)) h,
      coeFn_jetValueFour hE he (p J), hp J] with x h1 h2 h3
    refine h1.trans ?_
    rw [h2, h3]
  refine ⟨Bs, fun J h => (hB J h).trans (ae_of_all _ fun x => sliceFieldAt_apply _ _ _),
    fun J => ⟨isCompactOperator_jetFieldMul hE he B (jetValueFour hE he C₇ (p J)), ?_⟩⟩
  let f : C(M, V₈ →L[ℝ] C₇ →L[ℝ] TripleSpace) :=
    ⟨fun x => (B x).flip,
      (ContinuousLinearMap.flipₗᵢ ℝ C₇ V₈ TripleSpace).continuous.comp B.continuous⟩
  have hflip : Bs.flip J = jetFieldMul hE he f (jetValueFour hE he V₈ J) ∘L p := by
    refine ContinuousLinearMap.ext fun h => Lp.ext ?_
    filter_upwards [hB h J, coeFn_jetFieldMul hE he f (jetValueFour hE he V₈ J) (p h),
      coeFn_jetValueFour hE he J, hp h] with x h1 h2 h3 h4
    refine h1.trans (Eq.trans ?_ h2.symm)
    rw [h3, h4]
    rfl
  rw [hflip]
  exact (isCompactOperator_jetFieldMul hE he f _).comp_clm p

/-- **The equations in the slice with a multiplier**: a smooth map into the triples with function
of integral zero, with Fredholm derivatives of index one, whose derivative where the function
vanishes is the linearised operator with the function row of the trivial configuration. -/
theorem exists_sliceMap [Nonempty M] (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : MemLp (fun x => (fun k => η x ![e (k + 1) x, e (k + 2) x] : Fin 3 → ℝ)) 2
      (frameVolume e)) :
    ∃ F : ↥(frameSobolevJets V₈ he) → sliceRange he, ContDiff ℝ ∞ F ∧
      (∀ J, ⇑(F J : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
        fun x => tripleEquiv (sliceEquation he u η x (J.1 x))) ∧
      (∀ J, (fderiv ℝ F J).IsFredholm ∧ (Function.Surjective (fderiv ℝ F J) →
        finrank ℝ (fderiv ℝ F J).toLinearMap.ker = 1)) ∧
      ∀ J : ↥(frameSobolevJets V₈ he), (∀ᵐ x ∂frameVolume e, (J.1 x).1.2.2 = 0) → ∀ h,
        ⇑(fderiv ℝ F J h : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
          fun x => tripleEquiv (sliceSymbol he u x (tripleToPair (J.1 x).1) (h.1 x)) := by
  obtain ⟨Bs, hB, hBc⟩ := exists_sliceBilinear hE he hu
  obtain ⟨G₀, hG₀⟩ := exists_monopoleConstLp he hu.1 hu.2 η hη
  have := completeSpace_frameSobolevJets (V := V₈) he
  have hT₀ : ∀ h, linearizationL hE he hu 0 h =ᵐ[frameVolume e]
      fun x => tripleEquiv (linearizationSymbol he u x 0 0 (h.1 x)) := fun h => by
    filter_upwards [coeFn_linearizationL hE he hu 0 h, Lp.coeFn_zero C₇ 4 (frameVolume e)]
      with x h1 h2
    rw [h1, h2]
    rfl
  have hG := ((tripleEquiv : V₈ →L[ℝ] TripleSpace).comp pairToTriple).coeFn_compLp G₀
  obtain ⟨F, hF, hval, hder, hderv⟩ := exists_quadratic_into (sliceRange he)
    (linearizationL hE he hu 0) Bs
    (mem_sliceRange_of_pairProj (v := fun x => pairToTriple (G₀ x))
      (hG.mono fun x hx => hx.trans (by simp)))
    (linearizationL_zero_mem_sliceRange hE he hu) fun J h => mem_sliceRange_of_pairProj (hB J h)
  refine ⟨F, hF, fun J => ?_, fun J => ?_, fun J hJ h => ?_⟩
  · rw [hval]
    refine (coeFn_add_add hG (hT₀ J) (hB J J)).trans ?_
    filter_upwards [hG₀] with x h
    rw [sliceEquation_eq, ← h, map_add, map_add]
    rfl
  · rw [hder]
    exact isFredholm_projection_comp_of_compactResolvent
      (compactResolvent_linearizationL hE he hu 0) ((hBc J).1.add (hBc J).2)
      (tripleIncl_unitFunction_ne_zero he)
  · rw [hderv]
    refine (coeFn_add_add (hT₀ h) (hB J h) (hB h J)).trans ?_
    filter_upwards [hJ] with x e6
    rw [sliceSymbol_eq, ← map_add, ← map_add, add_assoc, pairProj_cross_selectTriple _ e6]

end SeibergWitten
