/-
A chart at a saddle of index one as positive coordinates.
-/
import Canon.Lemmas.Manifold.PositiveCoordinates
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Manifold.TangentPullback
import Canon.Sutured.Diagram
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Saddle charts

In a chart at a standard zero of index one the field reads `(-x₀, x₁, x₂)`.  On a small ball about
the zero the differential of the chart, up to a sign, gives positive coordinates.

## Main definitions

* `Sutured.Outer.IsSaddleBox`: a ball in such a chart with its sign and centre.

## Main results

* `Sutured.Outer.exists_isSaddleBox`: a standard zero of index one has one in each neighbourhood.
-/

open Module Set Filter Bundle Metric
open scoped Manifold Topology ContDiff

noncomputable section

namespace Sutured.Outer

/-- The model space of a three-manifold. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The linear part `(-x₀, x₁, x₂)` of a saddle of index one. -/
def saddle (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-v 0, v 1, v 2]

/-- The coordinates centred at `a` of the chart `e`. -/
def centredChart (e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)) (a : M) (q : M) :
    Fin 3 → ℝ :=
  EuclideanSpace.equiv (Fin 3) ℝ ((e q).1 - (e a).1)

/-- The open set `B` is the ball of radius `R` about `a` in the centred coordinates of `e`, with
compact closure in the interior of the source; there `w` reads as a saddle, and `σ` times the
differential of the coordinates gives positive coordinates. -/
structure IsSaddleBox (o : Manifold.Orientation (𝓡∂ 3) M) (w : ∀ q : M, TangentSpace (𝓡∂ 3) q)
    (a : M) (e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)) (R σ : ℝ) (B : Set M) : Prop where
  pos : 0 < R
  sign : σ = 1 ∨ σ = -1
  mem : a ∈ B
  isOpen : IsOpen B
  eq : B = e.source ∩ centredChart e a ⁻¹' ball 0 R
  closure_subset : closure B ⊆ e.source
  isCompact_closure : IsCompact (closure B)
  isInteriorPoint : ∀ q ∈ closure B, (𝓡∂ 3).IsInteriorPoint q
  exists_eq : ∀ v : Fin 3 → ℝ, ‖v‖ < R → ∃ q ∈ B, centredChart e a q = v
  injOn : InjOn (centredChart e a) e.source
  contMDiffOn : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (centredChart e a) e.source
  isPositiveCoordinates : Manifold.IsPositiveCoordinates finrank_euclideanSpace_fin o B fun q =>
    σ • (mfderiv (𝓡∂ 3) 𝓘(ℝ, Fin 3 → ℝ) (centredChart e a) q :
      TangentSpace (𝓡∂ 3) q →L[ℝ] Fin 3 → ℝ)
  field_eq : ∀ q ∈ e.source,
    (mfderiv (𝓡∂ 3) 𝓘(ℝ, Fin 3 → ℝ) (centredChart e a) q (w q) : Fin 3 → ℝ) =
      saddle (centredChart e a q)

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The centred coordinates of a chart of the maximal atlas are smooth, with invertible
differential, and injective. -/
theorem centredChart_properties {e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) (a : M) :
    ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (centredChart e a) e.source ∧
      InjOn (centredChart e a) e.source ∧
      ∀ q ∈ e.source,
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, Fin 3 → ℝ) (centredChart e a) q =
          (EuclideanSpace.equiv (Fin 3) ℝ : E3 →L[ℝ] Fin 3 → ℝ).comp
            (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) (fun r => (e r).1) q : E3 →L[ℝ] E3)) ∧
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, Fin 3 → ℝ) (centredChart e a) q :
          E3 →L[ℝ] Fin 3 → ℝ).IsInvertible := by
  -- the chart is differentiable with invertible differential
  have hed : e.MDifferentiable (𝓡∂ 3) (𝓡∂ 3) :=
    ⟨fun q hq => (mdifferentiableAt_of_mem_maximalAtlas
        (IsManifold.maximalAtlas_subset_of_le (by simp) he) hq).mdifferentiableWithinAt,
      fun q hq => (mdifferentiableAt_symm_of_mem_maximalAtlas
        (IsManifold.maximalAtlas_subset_of_le (by simp) he) hq).mdifferentiableWithinAt⟩
  let T : E3 →L[ℝ] Fin 3 → ℝ := (EuclideanSpace.equiv (Fin 3) ℝ : E3 →L[ℝ] Fin 3 → ℝ)
  have hsmooth : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, E3) ∞ (fun r => (e r).1) e.source :=
    (𝓡∂ 3).contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas he)
  have hxs : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (centredChart e a) e.source :=
    T.contMDiff.comp_contMDiffOn (hsmooth.sub contMDiffOn_const)
  have hderiv : ∀ q ∈ e.source, mfderiv (𝓡∂ 3) 𝓘(ℝ, Fin 3 → ℝ) (centredChart e a) q =
      T.comp (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) (fun r => (e r).1) q : E3 →L[ℝ] E3) := fun q hq => by
    have hd : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, E3) (fun r => (e r).1 - (e a).1) q
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) (fun r => (e r).1) q) := by
      have h1 := ((hsmooth.contMDiffAt (e.open_source.mem_nhds hq)).mdifferentiableAt
        (by simp)).hasMFDerivAt.sub (hasMFDerivAt_const (e a).1 q)
      exact h1.congr_mfderiv (sub_zero _)
    exact (T.hasMFDerivAt.comp q hd).mfderiv
  have hinj : ∀ q ∈ e.source,
      Function.Bijective (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) (fun r => (e r).1) q) := fun q hq => by
    have h1 : mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) (fun r => (e r).1) q =
        mfderiv (𝓡∂ 3) (𝓡∂ 3) e q :=
      (((𝓡∂ 3).hasMFDerivAt (x := e q)).comp q
        (hed.mdifferentiableAt hq).hasMFDerivAt).mfderiv.trans (ContinuousLinearMap.id_comp _)
    rw [h1]
    exact hed.mfderiv_bijective hq
  refine ⟨hxs, fun q hq q' hq' h => ?_, fun q hq => ⟨hderiv q hq, ?_⟩⟩
  · have h1 := sub_left_inj.1 ((EuclideanSpace.equiv (Fin 3) ℝ).injective h)
    exact e.injOn hq hq' (Subtype.ext h1)
  · rw [hderiv q hq]
    exact ContinuousLinearMap.IsInvertible.comp ⟨_, rfl⟩
      (Manifold.isInvertible_mfderiv_of_bijective (hinj q hq))

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- An interior point has, in the centred coordinates of a chart, small closed balls with compact
preimage in any of its neighbourhoods. -/
theorem exists_centredBall [T2Space M] {e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) {a : M} (hai : (𝓡∂ 3).IsInteriorPoint a)
    (hae : a ∈ e.source) {U' : Set M} (hU'o : IsOpen U') (haU' : a ∈ U') :
    ∃ r : ℝ, 0 < r ∧ IsOpen (e.source ∩ centredChart e a ⁻¹' ball 0 r) ∧
      closure (e.source ∩ centredChart e a ⁻¹' ball 0 r) ⊆ e.source ∩ U' ∧
      IsCompact (closure (e.source ∩ centredChart e a ⁻¹' ball 0 r)) ∧
      ∀ v : Fin 3 → ℝ, ‖v‖ < r →
        ∃ q ∈ e.source ∩ centredChart e a ⁻¹' ball 0 r, centredChart e a q = v := by
  obtain ⟨hxs, hinvc, -⟩ := centredChart_properties he a
  -- a closed ball of the coordinates in the image of the neighbourhood
  set U'' : Set M := e.source ∩ U' with hU''
  let O : Set E3 := interior (range (𝓡∂ 3)) ∩ (𝓡∂ 3).symm ⁻¹' (e '' U'')
  have hO : IsOpen O := isOpen_interior.inter
    ((e.isOpen_image_of_subset_source (e.open_source.inter hU'o) inter_subset_left).preimage
      (𝓡∂ 3).continuous_symm)
  let shift : (Fin 3 → ℝ) → E3 := fun v => (e a).1 + (EuclideanSpace.equiv (Fin 3) ℝ).symm v
  have hshift : Continuous shift := continuous_const.add (ContinuousLinearEquiv.continuous _)
  have h0O : shift 0 ∈ O := by
    refine ⟨?_, a, ⟨hae, haU'⟩, ?_⟩
    · have := (Brouwer.isInteriorPoint_iff_of_mem_source (𝓡∂ 3) e hae).1 hai
      simpa [shift] using this
    · rw [show shift 0 = (𝓡∂ 3) (e a) by simp [shift], ModelWithCorners.left_inv]
  obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hO.preimage hshift).mem_nhds h0O)
  let G : (Fin 3 → ℝ) → M := fun v => e.symm ((𝓡∂ 3).symm (shift v))
  have htgt : ∀ v ∈ closedBall (0 : Fin 3 → ℝ) r, (𝓡∂ 3).symm (shift v) ∈ e.target ∧
      G v ∈ U'' ∧ centredChart e a (G v) = v := fun v hv => by
    obtain ⟨hint, q, hq, he'⟩ := hrO hv
    have hG : G v = q := by
      show e.symm ((𝓡∂ 3).symm (shift v)) = q
      rw [← he', e.left_inv hq.1]
    refine ⟨he' ▸ e.map_source hq.1, hG.symm ▸ hq, ?_⟩
    have hval : (e q).1 = shift v := by
      show (𝓡∂ 3) (e q) = _
      rw [he']
      exact (𝓡∂ 3).right_inv (interior_subset hint)
    rw [hG, centredChart, hval]
    simp [shift]
    rfl
  have hGc : ContinuousOn G (closedBall 0 r) :=
    e.continuousOn_symm.comp ((𝓡∂ 3).continuous_symm.comp hshift).continuousOn
      fun v hv => (htgt v hv).1
  have hK : IsCompact (G '' closedBall 0 r) := (isCompact_closedBall 0 r).image_of_continuousOn hGc
  set B : Set M := e.source ∩ centredChart e a ⁻¹' ball 0 r with hB
  have hBK : B ⊆ G '' closedBall 0 r := fun q hq => ⟨_, ball_subset_closedBall hq.2,
    hinvc (htgt _ (ball_subset_closedBall hq.2)).2.1.1 hq.1
      (htgt _ (ball_subset_closedBall hq.2)).2.2⟩
  have hKU : G '' closedBall 0 r ⊆ U'' := by
    rintro _ ⟨v, hv, rfl⟩
    exact (htgt v hv).2.1
  have hclB : closure B ⊆ U'' := (closure_minimal hBK hK.isClosed).trans hKU
  refine ⟨r, hr, hxs.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball, hclB,
    hK.of_isClosed_subset isClosed_closure (closure_minimal hBK hK.isClosed), fun v hv => ?_⟩
  have hv' : v ∈ closedBall (0 : Fin 3 → ℝ) r := by simpa using hv.le
  refine ⟨G v, ⟨(htgt v hv').2.1.1, ?_⟩, (htgt v hv').2.2⟩
  rw [mem_preimage, (htgt v hv').2.2]
  simpa using hv

/-- A standard zero of index one has a saddle box in each of its neighbourhoods. -/
theorem exists_isSaddleBox [T2Space M] (o : Manifold.Orientation (𝓡∂ 3) M)
    {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {a : M} (h : HasStandardZero w a 1) {U : Set M}
    (hU : U ∈ 𝓝 a) :
    ∃ e R σ B, B ⊆ U ∧ IsSaddleBox o w a e R σ B := by
  obtain ⟨hai, e, he, hae, hw⟩ := h
  obtain ⟨hxs, hinvc, hd⟩ := centredChart_properties he a
  let D : ∀ q : M, TangentSpace (𝓡∂ 3) q →L[ℝ] Fin 3 → ℝ := fun q =>
    mfderiv (𝓡∂ 3) 𝓘(ℝ, Fin 3 → ℝ) (centredChart e a) q
  have hDinv : ∀ q ∈ e.source, (D q).IsInvertible := fun q hq => (hd q hq).2
  obtain ⟨σ, hσ, hσpos⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      Manifold.IsPositiveCoordAt finrank_euclideanSpace_fin o a (σ • D a) := by
    rcases Manifold.isPositiveCoordAt_or_neg (hE := finrank_euclideanSpace_fin) (o := o)
      (hDinv a hae) with h | h
    · exact ⟨1, Or.inl rfl, by rwa [one_smul]⟩
    · refine ⟨-1, Or.inr rfl, ?_⟩
      convert h using 1
      exact ContinuousLinearMap.ext fun v => by simp
  have hcont : ContinuousOn (fun p : TangentBundle (𝓡∂ 3) M => σ • D p.1 p.2)
      (TotalSpace.proj ⁻¹' e.source) :=
    (Manifold.continuousOn_mfderiv_snd e.open_source (hxs.of_le (by simp))).const_smul σ
  have hσD : (σ • D a).IsInvertible := hσpos.isInvertible
  have hev := Manifold.eventually_isPositiveCoordAt_iff (hE := finrank_euclideanSpace_fin) (o := o)
    e.open_source (L := fun q => σ • D q) hcont hae hσD
  have hint : (𝓡∂ 3).interior M ∈ 𝓝 a :=
    (ModelWithCorners.isOpen_interior (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp)).mem_nhds hai
  obtain ⟨U₁, hU₁, hU₁o, haU₁⟩ := mem_nhds_iff.1 hev
  obtain ⟨U₂, hU₂, hU₂o, haU₂⟩ := mem_nhds_iff.1 hU
  obtain ⟨U₃, hU₃, hU₃o, haU₃⟩ := mem_nhds_iff.1 hint
  set U' : Set M := U₁ ∩ U₂ ∩ U₃
  have hU'o : IsOpen U' := (hU₁o.inter hU₂o).inter hU₃o
  have haU' : a ∈ U' := ⟨⟨haU₁, haU₂⟩, haU₃⟩
  obtain ⟨r, hr, hBo, hclB, hBc, hball⟩ := exists_centredBall he hai hae hU'o haU'
  set B : Set M := e.source ∩ centredChart e a ⁻¹' ball 0 r with hB
  have haB : a ∈ B := ⟨hae, by simp [centredChart, hr]⟩
  have hBU : B ⊆ U' := fun q hq => (hclB (subset_closure hq)).2
  refine ⟨e, r, σ, B, fun q hq => hU₂ (hBU hq).1.2, hr, hσ, haB, hBo, rfl,
    hclB.trans inter_subset_left, hBc, fun q hq => hU₃ (hclB hq).2.2,
    hball, hinvc, hxs, ⟨hBo, hcont.mono (preimage_mono inter_subset_left), fun q hq =>
      (hU₁ (hBU hq).1.1).2.2 hσpos⟩, fun q hq => ?_⟩
  rw [(hd q hq).1]
  refine (congrArg (EuclideanSpace.equiv (Fin 3) ℝ) (hw q hq)).trans (funext fun i => ?_)
  fin_cases i <;> simp [saddle, centredChart]

end Sutured.Outer
