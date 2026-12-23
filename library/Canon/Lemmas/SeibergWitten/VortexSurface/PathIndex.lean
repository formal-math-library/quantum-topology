/-
The index of the linearised Seiberg-Witten equations along a path of pairs, from estimates.
-/
import Canon.Lemmas.MonopoleFloer.Levels.DegreeDimension
import Canon.Lemmas.MonopoleFloer.Lines.Basic
import Canon.Lemmas.MonopoleFloer.Push.Datum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.TurnPath
import Canon.Lemmas.SeibergWitten.VortexSurface.MassiveEstimate
import Canon.Lemmas.SeibergWitten.VortexSurface.PathSections

/-!
# The index of a path of pairs

Along a path of pairs that is constant near both ends of the line the linearised Seiberg-Witten
equations with gauge fixing have the index `k - k'`, where `k` and `k'` are the degrees of the
limits.  Estimates with finitely many test fields bound this index from both sides: if the equations
together with the products with `m` test fields are onto, then `m ≤ k - k'`, and if they are
injective, then `k - k' ≤ m`.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.le_sub_of_pathMean_le`: the lower bound of the index.
* `FurtherProofs.MonopoleKnot.SliceDatum.sub_le_of_pathMean_le`: the upper bound.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set Module
open SeibergWitten SeibergWitten.VortexSurface SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion RealInnerProductSpace ENNReal

noncomputable section

namespace FurtherProofs

open InstantonKnot

section Tests

variable {X G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup G]
  [InnerProductSpace ℝ G] [CompleteSpace G] {L : X →L[ℝ] G} (hL : L.IsFredholm) {m : ℕ}
  (A : X →L[ℝ] EuclideanSpace ℝ (Fin m))
include hL

/-- **The index is at least the number of conditions** if the operator with the conditions is onto.
-/
private theorem le_index (h : ∀ (q : G) (c : EuclideanSpace ℝ (Fin m)),
    (∀ x, ⟪q, L x⟫ + ⟪c, A x⟫ = 0) → q = 0 ∧ c = 0) : m ≤ L.toLinearMap.index := by
  obtain ⟨h1, h2⟩ := PropertyP.isFredholm_prod hL A
  set e := WithLp.prodContinuousLinearEquiv 2 ℝ G (EuclideanSpace ℝ (Fin m))
  set K : Submodule ℝ (WithLp 2 (G × EuclideanSpace ℝ (Fin m))) :=
    (L.prod A).range.comap e.toLinearEquiv.toLinearMap
  have hK : IsClosed (K : Set (WithLp 2 (G × EuclideanSpace ℝ (Fin m)))) :=
    h1.isClosed_range.preimage e.continuous
  have := hK.completeSpace_coe
  have h3 : K = ⊤ := by
    refine (Submodule.orthogonal_eq_bot_iff).1 ((Submodule.eq_bot_iff _).2 fun r hr => ?_)
    obtain ⟨h4, h5⟩ := h r.fst r.snd fun x => by
      have h6 := (Submodule.mem_orthogonal' K r).1 hr (e.symm (L x, A x)) ⟨x, rfl⟩
      rwa [WithLp.prod_inner_apply] at h6
    exact e.injective (Prod.ext h4 h5)
  have h4 : (L.prod A).range = ⊤ := (Submodule.eq_top_iff'.2 fun p => by
    have h5 : e.symm p ∈ K := h3 ▸ Submodule.mem_top
    simpa [K] using h5)
  rw [finrank_euclideanSpace_fin, LinearMap.index_of_surjective (LinearMap.range_eq_top.1 h4)] at h2
  omega

omit [CompleteSpace G] in
/-- **The index is at most the number of conditions** if the operator with the conditions is
injective. -/
private theorem index_le (h : ∀ x, L x = 0 → A x = 0 → x = 0) : L.toLinearMap.index ≤ m := by
  obtain ⟨-, h2⟩ := PropertyP.isFredholm_prod hL A
  have h3 : Function.Injective (L.prod A).toLinearMap := (injective_iff_map_eq_zero _).2 fun x hx =>
    h x (congrArg Prod.fst hx) (congrArg Prod.snd hx)
  rw [finrank_euclideanSpace_fin, LinearMap.index_of_injective h3] at h2
  omega

end Tests

namespace MonopoleKnot

/-- The perturbation of a family is constant if those of the ends are. -/
theorem SpincBundle.Family.IsOver.isTermDeriv_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*} {N : κ → SliceDatum} {ε : κ → ℝ}
    {W : S.Ends N ε} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : S.Family Λ}
    (hP : P.IsOver W) (hP' : ∀ m, ∃ k, P.neckTerm m = W.endTerm k)
    (hN : ∀ k, ∃ a, (N k).perturbation = fun _ => a) (l : Λ) (u : M → PairSpace) :
    P.IsTermDeriv l u 0 := fun J w _ => by
  have h1 (s : ℝ) (x : M) : P.term l (u + s • w) x = P.term l u x := by
    have h2 (v : M → PairSpace) := hP.term_eq (l := l)
      (fun m hm => absurd (hP' m) (by push Not; exact hm)) v x
    rw [h2, h2]
    refine congrArg _ (finsum_congr fun k => ?_)
    obtain ⟨a, ha⟩ := hN k
    have h3 : (W.endTerm k).datum.perturbation = fun _ => a := ha
    simp only [SpincBundle.Neck.term, h3]
  filter_upwards [Lp.coeFn_zero PairSpace 2 T.volume] with x hx
  simp only [h1]
  rw [zero_apply, hx]
  exact hasDerivAt_const _ _

namespace SliceDatum

variable {D : SliceDatum} {a a' x y : MonopoleFloer.Field D.Slice} {k k' : ℤ}
  {z : ℝ → MonopoleFloer.Field D.Slice}

/-- **The index of a path** that is constant far out. -/
private theorem exists_isFredholm_path (hq : IsTame D.isLocalFrameOn D.field fun _ => a)
    (hq' : IsTame D.isLocalFrameOn D.field fun _ => a') (hx : (D.perturb hq).IsNondegenerate x)
    (hy : (D.perturb hq').IsNondegenerate y) (hk : (D.perturb hq).HasDegree x k)
    (hk' : (D.perturb hq').HasDegree y k') (hz : IsSmoothFamily z) {R : ℝ}
    (h₀ : ∀ t ≤ -R, z t = x) (h₁ : ∀ t ≥ R, z t = y) :
    ∃ hm : MemLp (fun p => (pairProduct (D.pathEquiv (0, z) p)).toContinuousLinearMap) ∞
        D.metric.cylinder.volume,
      (D.spinc.pairs.diracOperator pairSymbol (fieldMulL _ _ hm)).IsFredholm ∧
        (D.spinc.pairs.diracOperator pairSymbol (fieldMulL _ _ hm)).toLinearMap.index =
          k - k' := by
  let W := D.cylinder.change ⟨fun _ => a, hq, D.allowed, D.gaugeField_mem⟩
    ⟨fun _ => a', hq', D.allowed, D.gaugeField_mem⟩
  obtain ⟨P, hP, hPG, -, hPn⟩ := W.exists_isOver Unit (G := 1) (fun _ => Matrix.PosDef.one)
    fun _ _ => .of_forall fun _ => rfl
  let x' : ∀ i, MonopoleFloer.Field (W.toEnd i).datum.Slice
    | .inl _ => x
    | .inr _ => y
  have hx' (i) : (W.toEnd i).datum.IsNondegenerate (x' i) := by
    rcases i with i | i
    exacts [hx, hy]
  have hxs (i) : IsSmoothField (x' i) := (hx' i).1.smooth
  have hu : D.spinc.pairs.IsSmooth (D.pathEquiv (0, z)) := isSmooth_path.2 ⟨contMDiff_const, hz⟩
  have hux (i) (t : ℝ) (ht : R < (W.toEnd i).sign * t) :
      (W.toEnd i).time (D.pathEquiv (0, z)) t = 0 ∧
        (W.toEnd i).slice (D.pathEquiv (0, z)) t = x' i := by
    have h1 {s : ℝ} {b : MonopoleFloer.Field D.Slice} (hs : z s = b) (p : D.Slice) :
        D.pathEquiv (0, z) (s, p) = D.pathEquiv (0, fun _ => b) (t, p) := by
      subst hs
      rfl
    rcases i with i | i
    · have ht' : R < -1 * t := ht
      exact (W.toEnd (.inl i)).time_slice_eq (c := 0) (z := fun _ => x)
        (h1 (h₀ (t + -1) (by linarith)))
    · have ht' : R < 1 * t := ht
      exact (W.toEnd (.inr i)).time_slice_eq (c := 0) (z := fun _ => y)
        (h1 (h₁ (t + 1) (by linarith)))
  have hua : SpincBundle.IsAsymptotic W.toEnd (D.pathEquiv (0, z)) x' :=
    ⟨hu, fun i => ⟨R, 1, one_pos, SpincBundle.End.isAsymptotic_of_eq (hux i) 1⟩⟩
  have h := W.isEndSystem
  have hm := SpincBundle.memLp_pairProduct (S := D.spinc)
    ⟨hu, SpincBundle.exists_norm_le_of_isAsymptotic (Φ := W.toEnd) h hu hxs hua.2⟩
  have hB := hP.isTermDeriv_zero hPn (by rintro (_ | _); exacts [⟨a, rfl⟩, ⟨a', rfl⟩]) ()
    (D.pathEquiv (0, z))
  have hF := hB.isFredholm (Φ := W.toEnd) h (fun i => (hx' i).1) (fun i => (hx' i).2) hP.isAdapted
    hu hux ⟨0, fun ψ hψ _ f => by simp⟩ hm
  have hd := SpincBundle.Family.hasDimension_of_hasDegree (Φ := W.toEnd) (P := P) (l := ())
    (C := fun _ _ => ()) h
    (φ := fun p => toSpinor D.isLocalFrameOn D.contMDiff_field D.field_ne_zero 1 p.2) (R' := 0)
    (d := fun
      | .inl _ => k
      | .inr _ => k') ?_ ?_ ?_ hP.isAdapted hx' (by rintro (_ | _); exacts [hk, hk'])
    (hP.posDef ()) (D.spinc.theory.isCondition_of_contDiff contDiff_const) hua (n := k - k') ?_
  · have h2 := hP.isAdapted.eq_of_hasDimension hm h (hP.posDef ()) hx' hua hu hux hB hF hd
    rw [add_zero] at hF h2
    exact ⟨hm, hF, by linarith⟩
  · exact (isSmooth_cylinder_toSpinor D.isLocalFrameOn D.contMDiff_field
      D.field_ne_zero (Φ := fun _ => 1)).2 contMDiff_const
  · exact fun p => (norm_toSpinor _ _ _).trans norm_one
  · have h1 (t : ℝ) (w : D.Slice) : spinorPair (toSpinor D.isLocalFrameOn D.contMDiff_field
        D.field_ne_zero 1 w) = D.pathEquiv (0, fun _ => (0, fun _ => 1)) (t, w) := by
      refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) rfl)
      exact Fin.cases rfl (fun i => (zero_div 2).symm) i
    rintro (_ | _) t _ w
    exacts [h1 t w, h1 t w]
  · rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique, Int.cast_sub]
    show (k : ℝ) - k' = -(-1 * k + 1 * k')
    ring

section Jets

variable (hz : IsSmoothFamily z) {U : ℝ × D.Slice → SpinorPair ≃ₗᵢ[ℝ] PairSpace}
  (hU : ∀ c κ q, D.pathEquiv (c, κ) q = U q (extendedSection (c q.1, κ q.1) q.2))
  (hm : MemLp (fun p => (pairProduct (D.pathEquiv (0, z) p)).toContinuousLinearMap) ∞
    D.metric.cylinder.volume) {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V)
include hz hU hV

/-- The linearised equations on test fields. -/
private theorem diracOperator_ae_eq {J : D.spinc.pairs.jets}
    (hJ : D.spinc.pairs.IsJet J.1 fun q => U q (V q.1 q.2)) :
    D.spinc.pairs.diracOperator pairSymbol (fieldMulL _ _ hm) J =ᵐ[D.metric.cylinder.volume]
      fun q => U q (pathHessian D.isLocalFrameOn D.field 1 (fun t y => imQ ((z t).1 y))
        (fun t => (z t).2) V q.1 q.2) := by
  have h1 := hJ.coeFn_diracOperator_fieldMulL pairSymbol hm 0
  rw [add_zero] at h1
  obtain ⟨hc, hκ⟩ := isSmoothFamily_triple hV.1
  have h4 := linearisation_toPath D.isLocalFrameOn D.contMDiff_field D.field_ne_zero
    (c := fun t => (extendedSection.symm (V t)).1) (w := fun t => (extendedSection.symm (V t)).2)
    (hc.prodMk_space (hκ.1.prodMk_space hκ.2)) hz
  have h5 : toPath D.isLocalFrameOn D.contMDiff_field D.field_ne_zero
      (fun t => (extendedSection.symm (V t)).1) (fun t => (extendedSection.symm (V t)).2) =
        fun q => U q (V q.1 q.2) := pathEquiv_symm hU V
  rw [h5] at h4
  filter_upwards [h1, Lp.coeFn_zero PairSpace 2 D.metric.cylinder.volume] with q h2 h3
  rw [h2, zero_apply, h3]
  refine (congrArg (_ + ·) (add_zero _)).trans ((congrFun h4 q).trans ?_)
  exact pathEquiv_linearised hU isSmoothMap_zero rfl hz hV.1 q

/-- The formal adjoint on test fields. -/
private theorem formalAdjoint_ae_eq {K : D.spinc.targets.jets}
    (hK : D.spinc.targets.IsJet K.1 fun q => U q (V q.1 q.2)) :
    D.spinc.targets.formalAdjoint pairSymbol (fieldMulL _ _ hm) K =ᵐ[D.metric.cylinder.volume]
      fun q => U q (pathHessian D.isLocalFrameOn D.field (-1) (fun t y => imQ ((z t).1 y))
        (fun t => (z t).2) V q.1 q.2) := by
  have hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × D.Slice => imQ ((z p.1).1 p.2) := imQCLM.contMDiff.comp hz.1
  have h1 := hV.pathHessian (he := D.isLocalFrameOn) (A := fun t y => imQ ((z t).1 y))
    (φ := fun t => (z t).2) D.contMDiff_field D.field_ne_zero hA hz.2 (-1)
  obtain ⟨h2, h3⟩ := isSmooth_section hU h1
  obtain ⟨K', hK'⟩ := h2.exists_isJet h3
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) D.Slice
  have hμ : D.metric.cylinder.volume = (volume : Measure ℝ).prod (frameVolume D.frame) :=
    MetricFrame.volume_cylinder D.metric
  have hKV : D.spinc.targets.jetValue K =ᵐ[D.metric.cylinder.volume] fun q => U q (V q.1 q.2) :=
    hK.fst_ae_eq
  have hKW : D.spinc.pairs.jetValue K' =ᵐ[D.metric.cylinder.volume] fun q =>
      U q (pathHessian D.isLocalFrameOn D.field (-1) (fun t y => imQ ((z t).1 y))
        (fun t => (z t).2) V q.1 q.2) := hK'.fst_ae_eq
  have h4 (J : D.spinc.pairs.jets) : ⟪D.spinc.pairs.jetValue J,
      D.spinc.targets.formalAdjoint pairSymbol (fieldMulL _ _ hm) K -
        D.spinc.pairs.jetValue K'⟫ = 0 := by
    refine MetricBundle.jets_induction (isClosed_eq
      (D.spinc.pairs.jetValue.continuous.inner continuous_const) continuous_const)
        (fun J w hw hJ => ?_) J
    obtain ⟨W, hW, rfl⟩ := exists_isTestField hU hJ.isSmooth hw
    have hJW : D.spinc.pairs.jetValue J =ᵐ[D.metric.cylinder.volume] fun q => U q (W q.1 q.2) :=
      hJ.fst_ae_eq
    rw [inner_sub_right, ← D.spinc.isParallelSymbol_pairSymbol.inner_diracOperator,
      (inner_eq_integral_symm (diracOperator_ae_eq hz hU hm hW hJ) hKV).1,
      (inner_eq_integral_symm hJW hKW).1, hμ, sub_eq_zero]
    exact integral_inner_pathHessian (A := fun t y => imQ ((z t).1 y)) (φ := fun t => (z t).2)
      D.contMDiff_field D.field_ne_zero hA hz.2 hW hV 1
  have h5 := sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 (congrFun
    (D.spinc.pairs.denseRange_jetValue.equalizer (continuous_id.inner continuous_const)
      continuous_const (funext h4)) _))
  rw [h5]
  exact hKW

variable {m : ℕ} {G : Fin m → ℝ → D.Slice → SpinorPair}
  {g : Fin m → Lp PairSpace 2 D.metric.cylinder.volume}
  (hg : ∀ i, g i =ᵐ[D.metric.cylinder.volume] fun q => U q (G i q.1 q.2)) {K : ℝ}
omit hV
include hg

/-- The estimate of the formal adjoint on all sections. -/
private theorem norm_jetValue_add_le (h : ∀ V, IsTestField univ V → ∀ c : Fin m → ℝ,
    pathMean D.frame V + ‖c‖ ≤ K * pathMean D.frame fun t p =>
      pathHessian D.isLocalFrameOn D.field (-1) (fun t y => imQ ((z t).1 y)) (fun t => (z t).2)
        V t p + ∑ i, c i • G i t p) (c : Fin m → ℝ) (J : D.spinc.targets.jets) :
    ‖D.spinc.targets.jetValue J‖ + ‖c‖ ≤ K * ‖D.spinc.targets.formalAdjoint pairSymbol
      (fieldMulL _ _ hm) J + ∑ i, c i • g i‖ := by
  have h0 : IsClosed {J : D.spinc.targets.jets | ‖D.spinc.targets.jetValue J‖ + ‖c‖ ≤
      K * ‖D.spinc.targets.formalAdjoint pairSymbol (fieldMulL _ _ hm) J + ∑ i, c i • g i‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  refine MetricBundle.jets_induction h0 (fun J w hw hJ => ?_) J
  obtain ⟨V, hV, rfl⟩ := exists_isTestField hU (isSmooth_targets.1 hJ.isSmooth) hw
  have hJV : D.spinc.targets.jetValue J =ᵐ[D.metric.cylinder.volume] fun q => U q (V q.1 q.2) :=
    hJ.fst_ae_eq
  rw [norm_eq_pathMean hJV]
  refine (h V hV c).trans_eq (congrArg (K * ·) (norm_eq_pathMean (U := U) ?_).symm)
  filter_upwards [formalAdjoint_ae_eq hz hU hm hV hJ, Lp.coeFn_add
    (D.spinc.targets.formalAdjoint pairSymbol (fieldMulL _ _ hm) J) (∑ i, c i • g i),
    Lp.coeFn_finsetSum Finset.univ fun i => c i • g i,
    ae_all_iff.2 fun i => Lp.coeFn_smul (c i) (g i), ae_all_iff.2 hg] with q h1 h2 h3 h4 h5
  rw [h2, Pi.add_apply, h1, h3, Finset.sum_apply, map_add, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [h4, Pi.smul_apply, h5, map_smul]

/-- Sections that are orthogonal to the linearised equations, up to the given sections. -/
private theorem eq_zero_of_forall_inner (h : ∀ V, IsTestField univ V → ∀ c : Fin m → ℝ,
    pathMean D.frame V + ‖c‖ ≤ K * pathMean D.frame fun t p =>
      pathHessian D.isLocalFrameOn D.field (-1) (fun t y => imQ ((z t).1 y)) (fun t => (z t).2)
        V t p + ∑ i, c i • G i t p) {q : Lp PairSpace 2 D.metric.cylinder.volume} {c : Fin m → ℝ}
    (hq : ∀ J, ⟪q, D.spinc.pairs.diracOperator pairSymbol (fieldMulL _ _ hm) J⟫ +
      ∑ i, c i * ⟪g i, D.spinc.pairs.jetValue J⟫ = 0) : q = 0 ∧ c = 0 := by
  have h1 := D.cylinder.isEndSystem
  obtain ⟨N, hN⟩ := h1.exists_isCurvatureBound fun i => (D.cylinder.toEnd i).isSliceBundle_targets
  obtain ⟨J, rfl, hJ⟩ := D.spinc.isParallelSymbol_pairSymbol.exists_jet_of_weakSolution
    isDiracSymbol_pairSymbol h1.isExhaustion hN (B := fieldMulL _ _ hm) (p := q)
      (q := -∑ i, c i • g i) fun J => by
    rw [inner_neg_left, eq_neg_iff_add_eq_zero, ← hq J]
    refine congrArg (_ + ·) ?_
    rw [sum_inner]
    exact Finset.sum_congr rfl fun i _ => real_inner_smul_left _ _ _
  have h2 := norm_jetValue_add_le hz hU hm hg h c J
  rw [hJ, neg_add_cancel, norm_zero, mul_zero] at h2
  have h3 := norm_nonneg (D.spinc.targets.jetValue J)
  have h4 := norm_nonneg c
  exact ⟨norm_le_zero_iff.1 (by linarith), norm_le_zero_iff.1 (by linarith)⟩

/-- The estimate of the linearised equations on all sections. -/
private theorem norm_jetValue_le (h : ∀ V, IsTestField univ V → pathMean D.frame V ≤ K *
    (pathMean D.frame (pathHessian D.isLocalFrameOn D.field 1 (fun t y => imQ ((z t).1 y))
      (fun t => (z t).2) V) + ∑ i, |∫ p : ℝ × D.Slice, ⟪V p.1 p.2, G i p.1 p.2⟫
        ∂(volume.prod (frameVolume D.frame))|)) (J : D.spinc.pairs.jets) :
    ‖D.spinc.pairs.jetValue J‖ ≤
      K * (‖D.spinc.pairs.diracOperator pairSymbol (fieldMulL _ _ hm) J‖ +
        ∑ i, |⟪D.spinc.pairs.jetValue J, g i⟫|) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) D.Slice
  have hμ : D.metric.cylinder.volume = (volume : Measure ℝ).prod (frameVolume D.frame) :=
    MetricFrame.volume_cylinder D.metric
  have h0 : IsClosed {J : D.spinc.pairs.jets | ‖D.spinc.pairs.jetValue J‖ ≤
      K * (‖D.spinc.pairs.diracOperator pairSymbol (fieldMulL _ _ hm) J‖ +
        ∑ i, |⟪D.spinc.pairs.jetValue J, g i⟫|)} := isClosed_le (by fun_prop) (by fun_prop)
  refine MetricBundle.jets_induction h0 (fun J w hw hJ => ?_) J
  obtain ⟨V, hV, rfl⟩ := exists_isTestField hU hJ.isSmooth hw
  have hJV : D.spinc.pairs.jetValue J =ᵐ[D.metric.cylinder.volume] fun q => U q (V q.1 q.2) :=
    hJ.fst_ae_eq
  rw [norm_eq_pathMean hJV, norm_eq_pathMean (diracOperator_ae_eq hz hU hm hV hJ)]
  simp only [(inner_eq_integral_symm hJV (hg _)).1, hμ]
  exact h V hV

end Jets

section Temporal

variable (D) in
/-- The products with finitely many sections. -/
private def products {m : ℕ} (g : Fin m → Lp PairSpace 2 D.metric.cylinder.volume) :
    D.spinc.pairs.jets →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i => innerSL ℝ (g i) ∘L D.spinc.pairs.jetValue

variable (hq : IsTame D.isLocalFrameOn D.field fun _ => a)
  (hq' : IsTame D.isLocalFrameOn D.field fun _ => a') (hx : (D.perturb hq).IsNondegenerate x)
  (hy : (D.perturb hq').IsNondegenerate y) (hk : (D.perturb hq).HasDegree x k)
  (hk' : (D.perturb hq').HasDegree y k') (hz : IsSmoothFamily z) {R : ℝ}
  (h₀ : ∀ t ≤ -R, z t = x) (h₁ : ∀ t ≥ R, z t = y) {m : ℕ} {G : Fin m → ℝ → D.Slice → SpinorPair}
  (hG : ∀ i, IsTestField univ (G i)) {K : ℝ}
include hq hq' hx hy hk hk' hz h₀ h₁ hG

/-- The lower bound of the index in temporal gauge. -/
private theorem le_sub_temporal (h : ∀ V, IsTestField univ V → ∀ c : Fin m → ℝ,
    pathMean D.frame V + ‖c‖ ≤ K * pathMean D.frame fun t p =>
      pathHessian D.isLocalFrameOn D.field (-1) (fun t y => imQ ((z t).1 y)) (fun t => (z t).2)
        V t p + ∑ i, c i • G i t p) : m ≤ k - k' := by
  obtain ⟨hm, hF, hi⟩ := exists_isFredholm_path hq hq' hx hy hk hk' hz h₀ h₁
  obtain ⟨U, hU⟩ := exists_forall_isometry D
  choose g hg using fun i =>
    (isSmooth_section hU (hG i)).1.exists_isJet (isSmooth_section hU (hG i)).2
  have hgG (i) : D.spinc.pairs.jetValue (g i) =ᵐ[D.metric.cylinder.volume]
      fun q => U q (G i q.1 q.2) := (hg i).fst_ae_eq
  rw [← hi]
  refine le_index hF (products D fun i => D.spinc.pairs.jetValue (g i)) fun q c hqc => ?_
  obtain ⟨h1, h2⟩ := eq_zero_of_forall_inner hz hU hm hgG h (q := q) (c := c.ofLp) fun J => by
    refine (congrArg (_ + ·) ?_).trans (hqc J)
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  exact ⟨h1, WithLp.ofLp_injective 2 h2⟩

/-- The upper bound of the index in temporal gauge. -/
private theorem sub_le_temporal (h : ∀ V, IsTestField univ V → pathMean D.frame V ≤ K *
    (pathMean D.frame (pathHessian D.isLocalFrameOn D.field 1 (fun t y => imQ ((z t).1 y))
      (fun t => (z t).2) V) + ∑ i, |∫ p : ℝ × D.Slice, ⟪V p.1 p.2, G i p.1 p.2⟫
        ∂(volume.prod (frameVolume D.frame))|)) : k - k' ≤ m := by
  obtain ⟨hm, hF, hi⟩ := exists_isFredholm_path hq hq' hx hy hk hk' hz h₀ h₁
  obtain ⟨U, hU⟩ := exists_forall_isometry D
  choose g hg using fun i =>
    (isSmooth_section hU (hG i)).1.exists_isJet (isSmooth_section hU (hG i)).2
  have hgG (i) : D.spinc.pairs.jetValue (g i) =ᵐ[D.metric.cylinder.volume]
      fun q => U q (G i q.1 q.2) := (hg i).fst_ae_eq
  rw [← hi]
  refine index_le hF (products D fun i => D.spinc.pairs.jetValue (g i)) fun J hJ hA => ?_
  have h2 := norm_jetValue_le hz hU hm hgG h J
  have h3 (i) : ⟪D.spinc.pairs.jetValue J, D.spinc.pairs.jetValue (g i)⟫ = 0 :=
    (real_inner_comm _ _).trans (congrArg (fun a : EuclideanSpace ℝ (Fin m) => a i) hA)
  simp only [hJ, h3, norm_zero, abs_zero, Finset.sum_const_zero, add_zero, mul_zero] at h2
  exact D.spinc.pairs.injective_jetValue ((norm_le_zero_iff.1 h2).trans (map_zero _).symm)

end Temporal

variable {A φ : ℝ → D.Slice → ℍ[ℝ]} {γ : ℝ → D.Slice → ℝ}

/-- A path of pairs in temporal gauge is smooth. -/
private theorem isSmoothFamily_temporal
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × D.Slice => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × D.Slice => φ p.1 p.2)
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × D.Slice => γ p.1 p.2) :
    IsSmoothFamily fun t => gaugeField D.isLocalFrameOn D.field
      (fun p => Complex.exp (γ t p * Complex.I)) (fun p => imPart (A t p), φ t) :=
  isSmoothFamily_gaugeField D.isLocalFrameOn D.contMDiff_field D.field_ne_zero
    (z := fun t => (fun p => imPart (A t p), φ t)) ⟨imVecCLM.contMDiff.comp hA, hφ⟩
      (((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp : ContDiff ℝ ∞ fun t : ℝ =>
        Complex.exp (t * Complex.I)).comp_contMDiff hγ)
          fun _ _ => Complex.norm_exp_ofReal_mul_I _

/-- Products of variations do not change in another gauge. -/
private theorem inner_turnVariation {V W : ℝ → D.Slice → SpinorPair} {t : ℝ} {p : D.Slice} :
    ⟪turnVariation D.isLocalFrameOn D.field γ V t p,
      turnVariation D.isLocalFrameOn D.field γ W t p⟫ = ⟪V t p, W t p⟫ := by
  simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← turnVariation_add, norm_turnVariation D.field_ne_zero]

/-- Sums of variations in another gauge. -/
private theorem turnVariation_sum {m : ℕ} (V : Fin m → ℝ → D.Slice → SpinorPair) (t : ℝ)
    (p : D.Slice) : turnVariation D.isLocalFrameOn D.field γ (fun t p => ∑ i, V i t p) t p =
      ∑ i, turnVariation D.isLocalFrameOn D.field γ (V i) t p := by
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact norm_eq_zero.1 ((norm_turnVariation D.field_ne_zero).trans norm_zero)
  | succ m ih => simp only [Fin.sum_univ_succ, turnVariation_add, ih]

/-- The norm in mean square does not change in another gauge. -/
private theorem pathMean_turnVariation (V : ℝ → D.Slice → SpinorPair) :
    pathMean D.frame (turnVariation D.isLocalFrameOn D.field γ V) = pathMean D.frame V := by
  simp only [pathMean, norm_turnVariation D.field_ne_zero]

/-- Test fields are turned test fields. -/
private theorem exists_turnVariation_eq
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × D.Slice => γ p.1 p.2)
    {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) :
    ∃ W, IsTestField univ W ∧ turnVariation D.isLocalFrameOn D.field γ W = V :=
  ⟨_, hV.turnVariation (he := D.isLocalFrameOn) (θ := fun t p => -γ t p) D.field_ne_zero
    D.contMDiff_field hγ.neg, funext₂ fun _ _ => turnVariation_turnVariation_neg D.field_ne_zero⟩

section Index

variable (hq : IsTame D.isLocalFrameOn D.field fun _ => a)
  (hq' : IsTame D.isLocalFrameOn D.field fun _ => a') (hx : (D.perturb hq).IsNondegenerate x)
  (hy : (D.perturb hq').IsNondegenerate y) (hk : (D.perturb hq).HasDegree x k)
  (hk' : (D.perturb hq').HasDegree y k')
  (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × D.Slice => A p.1 p.2)
  (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × D.Slice => φ p.1 p.2)
  (hγ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × D.Slice => γ p.1 p.2)
  (hγA : ∀ t p, deriv (fun s => γ s p) t = (A t p).re / 2) {R : ℝ}
  (h₀ : ∀ t ≤ -R, gaugeField D.isLocalFrameOn D.field (fun p => Complex.exp (γ t p * Complex.I))
    (fun p => imPart (A t p), φ t) = x)
  (h₁ : ∀ t ≥ R, gaugeField D.isLocalFrameOn D.field (fun p => Complex.exp (γ t p * Complex.I))
    (fun p => imPart (A t p), φ t) = y)
  {m : ℕ} {G : Fin m → ℝ → D.Slice → SpinorPair} (hG : ∀ i, IsTestField univ (G i)) {K : ℝ}

include hq hq' hx hy hk hk' hA hφ hγ hγA h₀ h₁ hG

/-- **The lower bound of the index.** If the formal adjoint of the linearised equations along the
path has an estimate together with `m` test fields, the difference of the degrees is at least `m`.
-/
theorem le_sub_of_pathMean_le (h : ∀ U, IsTestField univ U → ∀ c : Fin m → ℝ,
    pathMean D.frame U + ‖c‖ ≤ K * pathMean D.frame fun t p =>
      pathHessian D.isLocalFrameOn D.field (-1) A φ U t p + ∑ i, c i • G i t p) :
    m ≤ k - k' := by
  refine le_sub_temporal hq hq' hx hy hk hk' (isSmoothFamily_temporal hA hφ hγ) h₀ h₁
    (fun i => (hG i).turnVariation (he := D.isLocalFrameOn) D.field_ne_zero D.contMDiff_field hγ)
      (K := K) fun V hV c => ?_
  obtain ⟨W, hW, rfl⟩ := exists_turnVariation_eq hγ hV
  rw [pathMean_turnVariation]
  refine (h W hW c).trans_eq (congrArg (K * ·) ((pathMean_turnVariation (γ := γ) _).symm.trans
    (congrArg (pathMean D.frame) (funext₂ fun t p => ?_))))
  rw [turnVariation_add, turnVariation_sum, pathHessian_temporal hγ hγA hW]
  simp only [turnVariation_smul]

/-- **The upper bound of the index.** If the linearised equations along the path and the products
with `m` test fields bound all variations, the difference of the degrees is at most `m`. -/
theorem sub_le_of_pathMean_le (h : ∀ V, IsTestField univ V → pathMean D.frame V ≤ K *
    (pathMean D.frame (pathHessian D.isLocalFrameOn D.field 1 A φ V) +
      ∑ i, |∫ p : ℝ × D.Slice, ⟪V p.1 p.2, G i p.1 p.2⟫ ∂(volume.prod (frameVolume D.frame))|)) :
    k - k' ≤ m := by
  refine sub_le_temporal hq hq' hx hy hk hk' (isSmoothFamily_temporal hA hφ hγ) h₀ h₁
    (fun i => (hG i).turnVariation (he := D.isLocalFrameOn) D.field_ne_zero D.contMDiff_field hγ)
      (K := K) fun V hV => ?_
  obtain ⟨W, hW, rfl⟩ := exists_turnVariation_eq hγ hV
  rw [pathMean_turnVariation, funext₂ (pathHessian_temporal hγ hγA hW 1), pathMean_turnVariation]
  simp only [inner_turnVariation]
  exact h W hW

end Index

end SliceDatum

end MonopoleKnot

end FurtherProofs
