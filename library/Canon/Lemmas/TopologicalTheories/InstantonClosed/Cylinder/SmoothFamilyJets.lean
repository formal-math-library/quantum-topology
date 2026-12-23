/-
Families in time whose mixed derivatives in time and along a frame are continuous.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.TimeFamily
import Canon.Lemmas.InstantonFloer.Closed.HolonomyFrameBounds
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smoothness in time and point from mixed derivatives

A sequence of families `F j` of smooth functions, each the derivative in time of the one before
along every word of the frame, consists of families smooth in time and point together when all
derivatives along words are continuous in both: in a chart the differential of one of them is made
of the next in time and of the longer words along the frame.

## Main results

* `FarTopology.InstantonClosed.Cylinder.isSmoothFamily_of_jets`: the criterion.
* `FarTopology.InstantonClosed.Cylinder.contMDiffOn_of_jets`: the criterion on an open set of
  times.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The map from coordinates in the frame to the model space, at a point of a chart. -/
def chartFrameMap (x₀ : M) (y : EuclideanSpace ℝ (Fin 3)) :
    (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ∑ a, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a).smulRight
    (Manifold.chartVectorField (e.toFun a) x₀ y)

/-- The frame read in a chart spans the model space, smoothly in the point. -/
theorem contDiffOn_inverse_chartFrameMap (x₀ : M) :
    ContDiffOn ℝ ∞ (fun y => (chartFrameMap e x₀ y).inverse) (extChartAt (𝓡 3) x₀).target ∧
      ∀ y ∈ (extChartAt (𝓡 3) x₀).target,
        ∀ v, chartFrameMap e x₀ y ((chartFrameMap e x₀ y).inverse v) = v := by
  have hinv : ∀ y ∈ (extChartAt (𝓡 3) x₀).target, ∃ L : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (L : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = chartFrameMap e x₀ y := fun y hy => by
    obtain ⟨B, hB, -⟩ := Manifold.exists_basis_chartVectorField e.isFrame x₀ hy
    refine ⟨B.equivFun.symm.toContinuousLinearEquiv, ContinuousLinearMap.ext fun c => ?_⟩
    simp [chartFrameMap, B.equivFun_symm_apply, hB]
  refine ⟨fun y hy => ?_, fun y hy v => ?_⟩
  · obtain ⟨L, hL⟩ := hinv y hy
    have hT : ContDiffOn ℝ ∞ (chartFrameMap e x₀) (extChartAt (𝓡 3) x₀).target :=
      ContDiffOn.sum fun a _ => contDiffOn_const.smulRight
        (Manifold.contDiffOn_chartVectorField (e.contMDiff_toFun a) x₀)
    have h : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (chartFrameMap e x₀ y) :=
      hL ▸ contDiffAt_map_inverse L
    exact h.comp_contDiffWithinAt y (hT y hy)
  · obtain ⟨L, hL⟩ := hinv y hy
    rw [← hL, ContinuousLinearMap.inverse_equiv]
    exact L.apply_symm_apply v

/-- The differential in a chart from the derivatives along the frame. -/
theorem hasFDerivAt_chart {f : M → V} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) (x₀ : M)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ (extChartAt (𝓡 3) x₀).target) :
    HasFDerivAt (fun z => f ((extChartAt (𝓡 3) x₀).symm z))
      ((∑ a, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a).smulRight
        (Manifold.frameDeriv e.toFun a f ((extChartAt (𝓡 3) x₀).symm y))).comp
        (chartFrameMap e x₀ y).inverse) y := by
  have hd : DifferentiableAt ℝ (fun z => f ((extChartAt (𝓡 3) x₀).symm z)) y :=
    mdifferentiableAt_iff_differentiableAt.1 (((hf.comp_contMDiffOn
      (contMDiffOn_extChartAt_symm x₀)).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hy)).mdifferentiableAt (by simp))
  refine hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  conv_lhs => rw [← (contDiffOn_inverse_chartFrameMap e x₀).2 y hy v]
  simp only [chartFrameMap, ContinuousLinearMap.comp_apply, map_sum,
    _root_.sum_apply, ContinuousLinearMap.smulRight_apply, map_smul]
  exact Finset.sum_congr rfl fun a _ =>
    congrArg _ (frameDeriv_eq_fderiv_chart e hf a x₀ hy).symm

variable {F : ℕ → ℝ → M → V}

/-- Mixed derivatives continuous on an open set of times make each family smooth in time and the
coordinates of a chart there. -/
theorem contDiffOn_chart_of_jets {I : Set ℝ} (hI : IsOpen I)
    (hsm : ∀ j, ∀ t ∈ I, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (F j t))
    (hc : ∀ j (w : List (Fin 3)), ContinuousOn
      (fun p : ℝ × M => w.foldr (Manifold.frameDeriv e.toFun) (F j p.1) p.2) (I ×ˢ univ))
    (hd : ∀ j (w : List (Fin 3)), ∀ t ∈ I, ∀ x,
      HasDerivAt (fun s => w.foldr (Manifold.frameDeriv e.toFun) (F j s) x)
        (w.foldr (Manifold.frameDeriv e.toFun) (F (j + 1) t) x) t)
    (j : ℕ) (x₀ : M) :
    ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
      F j q.1 ((extChartAt (𝓡 3) x₀).symm q.2)) (I ×ˢ (extChartAt (𝓡 3) x₀).target) := by
  set U := (extChartAt (𝓡 3) x₀).target
  have hSo : IsOpen (I ×ˢ U : Set (ℝ × EuclideanSpace ℝ (Fin 3))) :=
    hI.prod (isOpen_extChartAt_target x₀)
  set G : ℕ → List (Fin 3) → ℝ × EuclideanSpace ℝ (Fin 3) → V := fun j w q =>
    w.foldr (Manifold.frameDeriv e.toFun) (F j q.1) ((extChartAt (𝓡 3) x₀).symm q.2)
  have hGc : ∀ j w, ContinuousOn (G j w) (I ×ˢ U) := fun j w =>
    (hc j w).comp (continuousOn_fst.prodMk
      ((continuousOn_extChartAt_symm x₀).comp continuousOn_snd fun q hq => hq.2))
      fun q hq => ⟨hq.1, trivial⟩
  set L1 : ℕ → List (Fin 3) → ℝ × EuclideanSpace ℝ (Fin 3) → ℝ →L[ℝ] V := fun j w q =>
    ContinuousLinearMap.toSpanSingleton ℝ (G (j + 1) w q)
  set L2 : ℕ → List (Fin 3) → ℝ × EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] V := fun j w q =>
    (∑ a, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) a).smulRight
      (G j (a :: w) q)).comp (chartFrameMap e x₀ q.2).inverse
  have hinv := (contDiffOn_inverse_chartFrameMap e x₀).1
  have hL1c : ∀ j w, ContinuousOn (L1 j w) (I ×ˢ U) := fun j w =>
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := V)).continuous.comp_continuousOn
      (hGc (j + 1) w)
  have hL2c : ∀ j w, ContinuousOn (L2 j w) (I ×ˢ U) := fun j w =>
    (continuousOn_finsetSum _ fun a _ =>
      (ContinuousLinearMap.smulRightL ℝ (Fin 3 → ℝ) V
        (ContinuousLinearMap.proj a)).continuous.comp_continuousOn (hGc j (a :: w))).clm_comp
      (hinv.continuousOn.comp continuousOn_snd fun q hq => hq.2)
  have hfd : ∀ j w, ∀ q ∈ (I ×ˢ U : Set (ℝ × EuclideanSpace ℝ (Fin 3))),
      HasFDerivAt (G j w) ((L1 j w q).coprod (L2 j w q)) q := fun j w q hq =>
    (hasStrictFDerivAt_uncurry_coprod (f := fun t y => G j w (t, y))
      (f₁ := fun t y => L1 j w (t, y)) (f₂ := fun t y => L2 j w (t, y))
      (Filter.eventually_of_mem (hSo.mem_nhds hq) fun p hp =>
        (hd j w p.1 hp.1 ((extChartAt (𝓡 3) x₀).symm p.2)).hasFDerivAt)
      (Filter.eventually_of_mem (hSo.mem_nhds hq) fun p hp =>
        hasFDerivAt_chart e (Manifold.contMDiff_foldr_frameDeriv e.isFrame (hsm j p.1 hp.1) w) x₀ hp.2)
      ((hL1c j w).continuousAt (hSo.mem_nhds hq))
      ((hL2c j w).continuousAt (hSo.mem_nhds hq))).hasFDerivAt
  suffices h : ∀ (n : ℕ) j w, ContDiffOn ℝ n (G j w) (I ×ˢ U) from
    contDiffOn_infty.2 fun n => h n j []
  intro n
  induction n with
  | zero => exact fun j w => contDiffOn_zero.2 (hGc j w)
  | succ n ih =>
    intro j w
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hSo]
    refine ⟨fun q hq => (hfd j w q hq).differentiableAt.differentiableWithinAt, by simp,
      ContDiffOn.congr ?_ fun q hq => (hfd j w q hq).fderiv⟩
    have h1 : ContDiffOn ℝ n (L1 j w) (I ×ˢ U) :=
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := V)).contDiff.comp_contDiffOn
        (ih (j + 1) w)
    have h2 : ContDiffOn ℝ n (L2 j w) (I ×ˢ U) :=
      (ContDiffOn.sum fun a _ => contDiffOn_const.smulRight (ih j (a :: w))).clm_comp
        ((hinv.of_le (by exact_mod_cast le_top)).comp contDiffOn_snd fun q hq => hq.2)
    exact (h1.clm_comp (contDiffOn_const
        (c := ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))))).add
      (h2.clm_comp (contDiffOn_const
        (c := ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)))))

/-- Mixed derivatives continuous on an open set of times make each family smooth there. -/
theorem contMDiffOn_of_jets {I : Set ℝ} (hI : IsOpen I)
    (hsm : ∀ j, ∀ t ∈ I, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (F j t))
    (hc : ∀ j (w : List (Fin 3)), ContinuousOn
      (fun p : ℝ × M => w.foldr (Manifold.frameDeriv e.toFun) (F j p.1) p.2) (I ×ˢ univ))
    (hd : ∀ j (w : List (Fin 3)), ∀ t ∈ I, ∀ x,
      HasDerivAt (fun s => w.foldr (Manifold.frameDeriv e.toFun) (F j s) x)
        (w.foldr (Manifold.frameDeriv e.toFun) (F (j + 1) t) x) t)
    (j : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ (fun p : ℝ × M => F j p.1 p.2) (I ×ˢ univ) := by
  intro p hp
  set φ := extChartAt (𝓡 3) p.2
  have hG : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 𝓘(ℝ, V) ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => F j q.1 (φ.symm q.2)) (I ×ˢ φ.target) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiffOn_chart_of_jets e hI hsm hc hd j p.2).contMDiffOn
  have hφ : ContMDiffOn (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ φ φ.source := by
    simpa [φ, extChartAt_source] using contMDiffOn_extChartAt (I := 𝓡 3) (n := ∞) (x := p.2)
  have hc' := hG.comp (contMDiffOn_fst.prodMk (hφ.comp (t := φ.source)
      (contMDiffOn_snd (I := 𝓘(ℝ, ℝ)) (s := (I ×ˢ φ.source : Set (ℝ × M)))) fun q hq => hq.2))
    fun q hq => ⟨hq.1, φ.map_source hq.2⟩
  refine ((hc'.congr fun q hq => ?_).contMDiffAt
    ((hI.prod (isOpen_extChartAt_source p.2)).mem_nhds
      ⟨hp.1, mem_extChartAt_source p.2⟩)).contMDiffWithinAt
  exact (congrArg (F j q.1) (φ.left_inv hq.2)).symm

/-- **Smoothness from mixed derivatives.** -/
theorem isSmoothFamily_of_jets (hsm : ∀ j t, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (F j t))
    (hc : ∀ j (w : List (Fin 3)),
      Continuous fun p : ℝ × M => w.foldr (Manifold.frameDeriv e.toFun) (F j p.1) p.2)
    (hd : ∀ j (w : List (Fin 3)) t x,
      HasDerivAt (fun s => w.foldr (Manifold.frameDeriv e.toFun) (F j s) x)
        (w.foldr (Manifold.frameDeriv e.toFun) (F (j + 1) t) x) t)
    (j : ℕ) : IsSmoothFamily (F j) := by
  have h := contMDiffOn_of_jets e isOpen_univ (fun j t _ => hsm j t)
    (fun j w => (hc j w).continuousOn) (fun j w t _ => hd j w t) j
  rwa [univ_prod_univ, contMDiffOn_univ] at h

end FarTopology.InstantonClosed.Cylinder
