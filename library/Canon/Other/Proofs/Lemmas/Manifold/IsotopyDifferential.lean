import Canon.Other.Proofs.Manifold.Orientation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Differentials along isotopies

The differential of the stages of a smooth isotopy varies continuously in time and place, so its
matrix in a continuous frame does, and whether it preserves given orientations does not change in
time.

## Main results

* `Canon.Manifold.continuous_slice_tangentMap`, `Canon.Manifold.continuous_frame_repr`,
  `Canon.Manifold.preservesOrientation_slice`.
-/

open Bundle Filter Module Set TopologicalSpace
open scoped Manifold Topology ContDiff

noncomputable section

namespace Canon.Manifold

variable {E H M Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace Q]

omit [IsManifold I ∞ M] in
/-- The stages of an isotopy have as differentials the partial differentials of the isotopy. -/
theorem mfderiv_slice {G : ℝ × M → M} {t : ℝ} {x : M}
    (hG : MDifferentiableAt (𝓘(ℝ).prod I) I G (t, x)) :
    mfderiv I I (fun y ↦ G (t, y)) x =
      (mfderiv (𝓘(ℝ).prod I) I G (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  refine (mfderiv_comp (I := I) (I' := 𝓘(ℝ).prod I) (I'' := I) x hG
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id)).trans ?_
  exact congrArg (ContinuousLinearMap.comp _) mfderiv_prod_right

/-- Moved by the differentials of the stages of a smooth isotopy, tangent vectors vary
continuously. -/
theorem continuous_slice_tangentMap {G : ℝ × M → M} {S : Set M} (hS : IsOpen S)
    (hG : ContMDiffOn (𝓘(ℝ).prod I) I ∞ G (univ ×ˢ S)) {τ : Q → ℝ} (hτ : Continuous τ)
    {v : Q → TangentBundle I M} (hv : Continuous v) (hmem : ∀ q, (v q).1 ∈ S) :
    Continuous fun q ↦ (⟨G (τ q, (v q).1),
      mfderiv I I (fun y ↦ G (τ q, y)) (v q).1 (v q).2⟩ : TangentBundle I M) := by
  have hU : IsOpen (univ ×ˢ S : Set (ℝ × M)) := isOpen_univ.prod hS
  have h₁ : Continuous fun q ↦ ((equivTangentBundleProd 𝓘(ℝ) ℝ I M).symm
      (⟨τ q, (0 : ℝ)⟩, v q)) := by
    refine (contMDiff_equivTangentBundleProd_symm (n := 0) (I := 𝓘(ℝ)) (M := ℝ) (I' := I)
      (M' := M)).continuous.comp
      (Continuous.prodMk ?_ hv)
    exact ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm.continuous.comp
      (hτ.prodMk continuous_const) :)
  have h₂ := (hG.continuousOn_tangentMapWithin (by simp) hU.uniqueMDiffOn).comp_continuous h₁
    fun q ↦ ⟨mem_univ _, hmem q⟩
  refine (congrArg Continuous (funext fun q ↦ ?_)).mp h₂
  have hd : MDifferentiableAt (𝓘(ℝ).prod I) I G (τ q, (v q).1) :=
    (hG.contMDiffAt (hU.mem_nhds ⟨mem_univ _, hmem q⟩)).mdifferentiableAt (by simp)
  refine TotalSpace.mk_inj.2 ?_
  rw [mfderiv_slice hd]
  show mfderivWithin (𝓘(ℝ).prod I) I G (univ ×ˢ S) (τ q, (v q).1) (0, (v q).2) = _
  rw [mfderivWithin_of_mem_nhds (hU.mem_nhds ⟨mem_univ _, hmem q⟩)]
  rfl

/-- The second component of a continuous family of tangent vectors in the chart at a point is
continuous where the family is over that chart. -/
theorem continuousAt_tangentCoordChange {v : Q → TangentBundle I M} {q : Q} (hv : ContinuousAt v q)
    {y : M} (hy : (v q).1 ∈ (chartAt H y).source) :
    ContinuousAt (fun p ↦ tangentCoordChange I (v p).1 y (v p).1 (v p).2) q := by
  have h := (trivializationAt E (TangentSpace I : M → Type _) y).continuousAt
    ((TangentBundle.trivializationAt_source (I := I) y).symm ▸ hy : v q ∈ _)
  exact continuous_snd.continuousAt.comp (h.comp hv)

/-- The coordinates of a continuous family of tangent vectors in a continuous frame are
continuous. -/
theorem continuous_frame_repr [CompleteSpace E] {ι : Type*} [Finite ι]
    (b : M → Basis ι ℝ E)
    (hb : ∀ a, Continuous fun y ↦ (⟨y, b y a⟩ : TangentBundle I M))
    {v : Q → TangentBundle I M} (hv : Continuous v) (a : ι) :
    Continuous fun q ↦ (b (v q).1).repr (v q).2 a := by
  have : Fintype ι := Fintype.ofFinite ι
  refine continuous_iff_continuousAt.2 fun q ↦ ?_
  let y := (v q).1
  let C : Q → E →L[ℝ] E := fun p ↦ tangentCoordChange I (v p).1 y (v p).1
  let Φ : Q → (ι → ℝ) →L[ℝ] E := fun p ↦
    ∑ j, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).smulRight (C p (b (v p).1 j))
  have hy : (v q).1 ∈ (chartAt H y).source := mem_chart_source H y
  have hw : ∀ j, ContinuousAt (fun p ↦ C p (b (v p).1 j)) q := fun j ↦
    continuousAt_tangentCoordChange (v := fun p ↦ ⟨(v p).1, b (v p).1 j⟩)
      ((hb j).comp ((FiberBundle.continuous_proj E _).comp hv)).continuousAt hy
  have hΦ : ContinuousAt Φ q := tendsto_finsetSum _ fun j _ ↦
    ((ContinuousLinearMap.smulRightL ℝ (ι → ℝ) E
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j)).continuous.continuousAt.comp
        (hw j))
  have happ : ∀ p c, Φ p c = C p (∑ j, c j • b (v p).1 j) := fun p c ↦ by
    simp [Φ, map_sum]
  have hsol : ∀ p, Φ p (fun j ↦ (b (v p).1).repr (v p).2 j) = C p (v p).2 := fun p ↦ by
    rw [happ]
    exact congrArg (C p) ((b (v p).1).sum_repr _)
  have hC : C q = ContinuousLinearMap.id ℝ E := ContinuousLinearMap.ext fun w ↦
    tangentCoordChange_self (I := I) (mem_extChartAt_source (I := I) y)
  let e : (ι → ℝ) ≃L[ℝ] E := (b y).equivFunL.symm
  have he : Φ q = (e : (ι → ℝ) →L[ℝ] E) := ContinuousLinearMap.ext fun c ↦ by
    rw [happ, hC]
    exact (Basis.equivFun_symm_apply (b y) c).symm
  have hinv : ContinuousAt (fun p ↦ (Φ p).inverse (C p (v p).2)) q := by
    refine ContinuousAt.clm_apply ?_ (continuousAt_tangentCoordChange hv.continuousAt hy)
    exact (he ▸ (contDiffAt_map_inverse (n := 0) e).continuousAt :
      ContinuousAt ContinuousLinearMap.inverse (Φ q)).comp hΦ
  have hopen : ∀ᶠ p in 𝓝 q, (Φ p).IsInvertible :=
    hΦ.preimage_mem_nhds ((ContinuousLinearEquiv.isOpen.mem_nhds ⟨e, he.symm⟩))
  refine ((continuous_apply a).continuousAt.comp hinv).congr (hopen.mono fun p hp ↦ ?_)
  show (Φ p).inverse (C p (v p).2) a = _
  rw [← hsol p, hp.inverse_apply_self]

variable [FiniteDimensional ℝ E]

/-- For a continuous family of linear bijections to tangent spaces of an oriented manifold,
preserving orientations is open and closed in the parameter. -/
theorem isClopen_setOf_preservesOrientation (o : ManifoldOrientation I M)
    (a : Orientation ℝ E (Fin (finrank ℝ E))) {y : Q → M} {A : Q → E →L[ℝ] E}
    (hA : ∀ w, Continuous fun q ↦ (⟨y q, A q w⟩ : TangentBundle I M))
    (hbij : ∀ q, Function.Bijective (A q)) :
    IsClopen {q | PreservesOrientation (A q).toLinearMap a (o.orient (y q))} := by
  have key : ∀ o' : ManifoldOrientation I M,
      IsOpen {q | PreservesOrientation (A q).toLinearMap a (o'.orient (y q))} := fun o' ↦ by
    refine isOpen_iff_eventually.2 fun q₀ hq₀ ↦ ?_
    let C : Q → E →L[ℝ] E := fun q ↦ (tangentCoordChange I (y q) (y q₀) (y q)).comp (A q)
    have hC : ContinuousAt C q₀ := continuousAt_clm_apply.2 fun w ↦
      continuousAt_tangentCoordChange (hA w).continuousAt (mem_chart_source H (y q₀))
    have hy : ContinuousAt y q₀ :=
      ((FiberBundle.continuous_proj E (TangentSpace I)).comp (hA 0)).continuousAt
    have h0 : C q₀ = A q₀ := ContinuousLinearMap.ext fun w ↦
      tangentCoordChange_self (I := I) (mem_extChartAt_source (I := I) (y q₀))
    filter_upwards [hC.preimage_mem_nhds ((isOpen_setOf_preservesOrientation a
      (o'.orient (y q₀))).mem_nhds (by rw [h0]; exact hq₀)),
      hy.eventually (o'.eventually_preserves (y q₀))] with q hq hq'
    exact hq'.of_comp_left hq
  refine ⟨?_, key o⟩
  rw [← isOpen_compl_iff]
  convert key (-o) using 1
  ext q
  simp only [mem_compl_iff, mem_ofPred_eq, ManifoldOrientation.neg_orient]
  exact ⟨fun h ↦ (preservesOrientation_or_neg (hbij q) a _).resolve_left h,
    fun h h' ↦ h'.not_neg h⟩

/-- Along a smooth isotopy starting at the identity all stages preserve an orientation. -/
theorem preservesOrientation_slice (o : ManifoldOrientation I M) {G : ℝ × M → M} {S : Set M}
    (hS : IsOpen S) (hG : ContMDiffOn (𝓘(ℝ).prod I) I ∞ G (univ ×ˢ S))
    (h₀ : ∀ x ∈ S, G (0, x) = x)
    (hbij : ∀ t, ∀ x ∈ S, Function.Bijective (mfderiv I I (fun y ↦ G (t, y)) x))
    (t : ℝ) {x : M} (hx : x ∈ S) :
    PreservesOrientation (differential I I (fun y ↦ G (t, y)) x).toLinearMap
      (o.orient x) (o.orient (G (t, x))) := by
  let P : ℝ → Prop := fun s ↦
    PreservesOrientation (differential I I (fun y ↦ G (s, y)) x).toLinearMap
      (o.orient x) (o.orient (G (s, x)))
  have hd : ∀ w : E, Continuous fun s : ℝ ↦
      (⟨G (s, x), mfderiv I I (fun y ↦ G (s, y)) x w⟩ : TangentBundle I M) := fun w ↦
    continuous_slice_tangentMap hS hG (τ := id) continuous_id (v := fun _ ↦ ⟨x, w⟩)
      continuous_const fun _ ↦ hx
  have hP : IsClopen {s | P s} :=
    isClopen_setOf_preservesOrientation o (o.orient x) hd fun s ↦ hbij s x hx
  have h0 : P 0 := by
    show PreservesOrientation _ _ (o.orient (G (0, x)))
    rw [h₀ x hx, show differential I I (fun y ↦ G (0, y)) x = ContinuousLinearMap.id ℝ E from
      (Filter.EventuallyEq.mfderiv_eq (Filter.eventually_of_mem (hS.mem_nhds hx) h₀ :
        (fun y ↦ G (0, y)) =ᶠ[𝓝 x] id)).trans mfderiv_id]
    exact preservesOrientation_id _
  exact (eq_univ_iff_forall.1 (hP.eq_univ ⟨0, h0⟩)) t

end Canon.Manifold
