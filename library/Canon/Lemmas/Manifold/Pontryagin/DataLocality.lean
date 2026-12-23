/-
The locality of the integrals of Pontryagin forms of tangent data.
-/
import Canon.Lemmas.Manifold.Integral.InteriorStokes
import Canon.Lemmas.Manifold.Integral.SupportParametrization
import Canon.Lemmas.Manifold.Integral.TransferEmbedding
import Canon.Lemmas.Manifold.DifferentialForm.OpensSheaf
import Canon.Lemmas.Manifold.Pontryagin.DataTransfer

/-!
# Locality of the integral of the Pontryagin form

Let an open set of a closed manifold be embedded in another one. If two tangent data, one on each,
agree in the sense that their projections and the two mixed composites are locally constant off a
compact subset of the open set, the parts of their forms over this subset and over its image have
the same integral: the difference is the derivative of a form supported in the subset.

## Main results

* `Manifold.isSmoothForm_piecewise_of_eq_zero`: forms cut off where they vanish.
* `Manifold.TangentData.integral_piecewise_eq`: locality.
-/

open scoped Manifold ContDiff Topology
open Filter Set Function Module TopologicalSpace

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']

open scoped Classical in
omit [FiniteDimensional ℝ E] in
/-- A smooth form which vanishes on `O \ B` stays smooth when cut off outside the closed set
`B`. -/
theorem isSmoothForm_piecewise_of_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k : ℕ} {α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V} (hα : IsSmoothForm I α)
    {O B : Set M} (hO : IsOpen O) (hB : IsClosed B) (hBO : B ⊆ O)
    (h0 : ∀ x ∈ O \ B, α x = 0) : IsSmoothForm I (B.piecewise α 0) := by
  refine isSmoothForm_of_pullback_on_open (I := I) (I₂ := I) (f := id) (a := α) hO hB hBO
    contMDiffOn_id hα (fun y hy => ?_) fun y hy => piecewise_eq_of_notMem _ _ _ hy
  have hid : pullback I I id α y = α y := by
    ext v
    simp [pullback, mfderiv_id]
  rw [hid]
  by_cases hyB : y ∈ B
  · exact piecewise_eq_of_mem _ _ _ hyB
  · rw [piecewise_eq_of_notMem _ _ _ hyB, h0 y ⟨hy, hyB⟩]
    rfl

namespace TangentData

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  (D : TangentData I M F) (D' : TangentData I M' F')
  [FiniteDimensional ℝ F] [FiniteDimensional ℝ F'] [MeasurableSpace E] [BorelSpace E]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [T2Space M'] [CompactSpace M']

open scoped Classical in
/-- **Locality of the integral.** Let `f` embed the open set `O` of `M` in `M'`, keeping
orientations, and let `B ⊆ O` be compact. If near every point of `O \ B` the projections of the
data and their two mixed composites along `f` are constant, the forms over `B` and over `f '' B`
have equal integrals. -/
theorem integral_piecewise_eq (hE : finrank ℝ E = 4) (o : Orientation I M)
    (o' : Orientation I M') {f : M → M'} {O B : Set M} (hO : IsOpen O) (hB : IsCompact B)
    (hBO : B ⊆ O) (hf : ∀ x ∈ O, IsLocalDiffeomorphAt I I ∞ f x) (hinj : InjOn f O)
    (ho : ∀ x ∈ O, o.PreservesAt o' f x)
    (hconst : ∀ x ∈ O \ B, ∀ᶠ y in 𝓝 x,
      D.projector y = D.projector x ∧ D'.projector (f y) = D'.projector (f x) ∧
      (D.incl y).comp ((show E →L[ℝ] E from mfderiv I I f y).inverse.comp (D'.proj (f y))) =
        (D.incl x).comp ((show E →L[ℝ] E from mfderiv I I f x).inverse.comp (D'.proj (f x))) ∧
      (D'.incl (f y)).comp ((show E →L[ℝ] E from mfderiv I I f y).comp (D.proj y)) =
        (D'.incl (f x)).comp ((show E →L[ℝ] E from mfderiv I I f x).comp (D.proj x))) :
    integral I o (B.piecewise D.form 0) = integral I o' ((f '' B).piecewise D'.form 0) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let U : Opens M := ⟨O, hO⟩
  let v : U → M := Subtype.val
  let k : U → M' := f ∘ v
  have hv : IsLocalDiffeomorph I I ∞ v := isLocalDiffeomorph_subtype_val U
  have hk : IsLocalDiffeomorph I I ∞ k := fun x => (hv x).comp I M' (hf _ x.2)
  set D₀ := D.comap hv
  set D₁ := D'.comap hk
  have hfo : ∀ x ∈ O, map f (𝓝 x) = 𝓝 (f x) := fun x hx => by
    obtain ⟨Φ, hxΦ, hΦ⟩ := hf x hx
    rw [map_congr (eventuallyEq_of_mem (Φ.open_source.mem_nhds hxΦ) hΦ), hΦ hxΦ]
    exact Φ.toOpenPartialHomeomorph.map_nhds_eq hxΦ
  -- the difference on the open set
  have hdv : ∀ x : U, (show E →L[ℝ] E from mfderiv I I v x) = ContinuousLinearMap.id ℝ E :=
    fun x => mfderiv_opens_subtype_val U x
  have hdk : ∀ x : U, (show E →L[ℝ] E from mfderiv I I k x) =
      (show E →L[ℝ] E from mfderiv I I f x.1) := fun x => by
    have h := mfderiv_comp x ((hf _ x.2).mdifferentiableAt (by simp))
      ((hv x).mdifferentiableAt (by simp))
    exact h.trans (by rw [mfderiv_opens_subtype_val]; rfl)
  obtain ⟨η, hη, hdiff, hη0⟩ := D₀.exists_form_sub_eq_extDeriv D₁
  have hηB : ∀ x : U, x.1 ∉ B → η x = 0 := fun x hx => by
    refine hη0 x ?_
    filter_upwards [continuous_subtype_val.continuousAt.eventually (hconst _ ⟨x.2, hx⟩)]
      with y hy
    obtain ⟨h1, h2, h3, h4⟩ := hy
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [D.projector_comap hv, D.projector_comap hv]
      exact h1
    · rw [D'.projector_comap hk, D'.projector_comap hk]
      exact h2
    · simp only [D₀, D₁, comap, hdv, hdk, ContinuousLinearMap.comp_id]
      exact h3
    · simp only [D₀, D₁, comap, hdv, hdk, ContinuousLinearMap.inverse_id,
        ContinuousLinearMap.id_comp]
      exact h4
  -- the three forms on the whole manifold
  have hzero : ∀ x ∈ O \ B, D.form x = 0 := fun x hx =>
    D.form_eq_zero_of_eventually_eq ((hconst x hx).mono fun y hy => hy.1)
  have hzero' : ∀ y ∈ f '' O \ f '' B, D'.form y = 0 := by
    rintro _ ⟨⟨x, hx, rfl⟩, hxB⟩
    refine D'.form_eq_zero_of_eventually_eq ?_
    rw [← hfo x hx, eventually_map]
    exact (hconst x ⟨hx, fun h => hxB (mem_image_of_mem f h)⟩).mono fun y hy => hy.2.1
  set η' : (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ := fun x =>
    if h : x ∈ O then (show E [⋀^Fin 3]→L[ℝ] ℝ from η ⟨x, h⟩) else 0
  have hη'B : ∀ x ∉ B, η' x = 0 := fun x hx => by
    by_cases h : x ∈ O
    · exact (dif_pos h).trans (hηB ⟨x, h⟩ hx)
    · exact dif_neg h
  have hη'U : pullback I I v η' = η := funext fun x => by
    rw [pullback_subtypeVal_apply]
    exact dif_pos x.2
  have hη's : IsSmoothForm I η' := by
    refine isSmoothForm_iff_forall_restrict.2 fun x => ?_
    by_cases hx : x ∈ O
    · exact ⟨U, hx, hη'U.symm ▸ hη⟩
    · refine ⟨⟨Bᶜ, hB.isClosed.isOpen_compl⟩, fun h => hx (hBO h), ?_⟩
      rw [show pullback I I _ η' = fun _ => 0 from funext fun y => by
        rw [pullback_subtypeVal_apply]
        exact hη'B _ y.2]
      exact isSmoothForm_zero
  set a := B.piecewise D.form 0
  set a' := (f '' B).piecewise D'.form 0
  have ha : IsSmoothForm I a :=
    isSmoothForm_piecewise_of_eq_zero D.isSmoothForm_form hO hB.isClosed hBO hzero
  have hfc : ContinuousOn f O := fun x hx => (hf x hx).contMDiffAt.continuousAt.continuousWithinAt
  have hfO : IsOpen (f '' O) := isOpen_iff_mem_nhds.2 (by
    rintro _ ⟨x, hx, rfl⟩
    exact (hfo x hx) ▸ image_mem_map (hO.mem_nhds hx))
  have ha' : IsSmoothForm I a' :=
    isSmoothForm_piecewise_of_eq_zero D'.isSmoothForm_form hfO
      (hB.image_of_continuousOn (hfc.mono hBO)).isClosed (image_mono hBO) hzero'
  set b : (x : M) → TangentSpace I x [⋀^Fin 4]→L[ℝ] ℝ := fun x => a x + extDeriv I η' x
  have hb : ∀ x ∈ O, b x = pullback I I f a' x := fun x hx => by
    have h1 : pullback I I f a' x = pullback I I f D'.form x := by
      ext w
      show a' (f x) _ = D'.form (f x) _
      have he : a' (f x) = D'.form (f x) := by
        by_cases h : f x ∈ f '' B
        · exact piecewise_eq_of_mem _ _ _ h
        · exact (piecewise_eq_of_notMem _ _ _ h).trans
            (hzero' _ ⟨mem_image_of_mem f hx, h⟩).symm
      rw [he]
    have h2 : a x = D.form x := by
      by_cases h : x ∈ B
      · exact piecewise_eq_of_mem _ _ _ h
      · exact (piecewise_eq_of_notMem _ _ _ h).trans (hzero x ⟨hx, h⟩).symm
    have hd : (show E [⋀^Fin 4]→L[ℝ] ℝ from extDeriv I η' x) =
        (show E [⋀^Fin 4]→L[ℝ] ℝ from D₁.form ⟨x, hx⟩) -
          (show E [⋀^Fin 4]→L[ℝ] ℝ from D₀.form ⟨x, hx⟩) := by
      have h := congrFun (extDeriv_pullback hη's (contMDiff_subtype_val (U := U))) ⟨x, hx⟩
      rw [hη'U, ← hdiff, pullback_subtypeVal_apply] at h
      exact h.symm
    have h0 : (show E [⋀^Fin 4]→L[ℝ] ℝ from D₀.form ⟨x, hx⟩) =
        (show E [⋀^Fin 4]→L[ℝ] ℝ from D.form x) := by
      rw [show D₀.form ⟨x, hx⟩ = _ from (D.pullback_form_comap hv ⟨x, hx⟩).symm,
        pullback_subtypeVal_apply]
    have h3 : (show E [⋀^Fin 4]→L[ℝ] ℝ from D₁.form ⟨x, hx⟩) =
        (show E [⋀^Fin 4]→L[ℝ] ℝ from pullback I I f D'.form x) := by
      rw [show D₁.form ⟨x, hx⟩ = _ from (D'.pullback_form_comap hk ⟨x, hx⟩).symm]
      ext w
      show D'.form (f x) (fun i => mfderiv I I k ⟨x, hx⟩ (w i)) =
        D'.form (f x) (fun i => mfderiv I I f x (w i))
      exact congrArg _ (funext fun i => DFunLike.congr_fun (hdk ⟨x, hx⟩) (w i))
    rw [h1]
    show (show E [⋀^Fin 4]→L[ℝ] ℝ from a x) + (show E [⋀^Fin 4]→L[ℝ] ℝ from extDeriv I η' x) = _
    rw [hd, h0, h3, show (show E [⋀^Fin 4]→L[ℝ] ℝ from a x) = D.form x from h2]
    exact add_sub_cancel _ _
  have hb0 : ∀ x ∉ B, b x = 0 := fun x hx => by
    show a x + extDeriv I η' x = 0
    rw [extDeriv_congr_of_eqOn hB.isClosed.isOpen_compl (η' := fun _ => 0)
        (fun y hy => hη'B y hy) hx,
      show a x = 0 from piecewise_eq_of_notMem _ _ _ hx]
    have h00 : extDeriv I (fun y : M => (0 : TangentSpace I y [⋀^Fin 3]→L[ℝ] ℝ)) = 0 := by
      have h1 := extDeriv_smul (I := I) (0 : ℝ)
        (fun y : M => (0 : TangentSpace I y [⋀^Fin 3]→L[ℝ] ℝ))
      rw [zero_smul, zero_smul] at h1
      exact h1
    simp [h00]
  rw [← integral_eq_integral_of_injOn o o' hO hB hBO
      (fun x _ => BoundarylessManifold.isInteriorPoint)
      (fun x hx => (hf x hx).contMDiffAt.contMDiffWithinAt) hinj ho ha' hb hb0
      fun y hy => piecewise_eq_of_notMem _ _ _ hy,
    integral_add_of_continuousInCharts I o (ha.continuousInCharts I)
      (hη's.extDeriv.continuousInCharts I) hE.symm,
    integral_extDeriv_eq_zero o (hE.symm) hη's, add_zero]

end TangentData

end Manifold

end
