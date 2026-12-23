/-
Parallel isomorphisms of vector bundles off a set of codimension two.
-/
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BySections
import Canon.Lemmas.WebFoams.Perturbations.SlightExtension

/-!
# Parallel isomorphisms off sets of codimension two

Over the complement of a closed set of codimension two let the fibres of two vector bundles with
metric connections be identified such that covariant derivatives correspond.  Then the
identification extends smoothly over the set.

## Main result

* `FurtherProofs.Orbifold.IsSlight.exists_isCovered`.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
  {T : InstantonKnot.MetricFrame I M n} {S : Set M} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F F' : InstantonKnot.MetricBundle T V}
  {U : M → V ≃ₗᵢ[ℝ] V}

omit [I.Boundaryless] in
/-- The derivative of a parallel isomorphism in a gauge. -/
private theorem frameDeriv_readMap {k : T.Index} {y : M} (hk : y ∈ T.source k)
    (hU : ∀ φ, F'.IsSmoothAt φ y → F.IsSmoothAt (fun z => U z (φ z)) y ∧
      ∀ i, F.deriv i (fun z => U z (φ z)) y = U y (F'.deriv i φ y)) :
    ContMDiffAt I 𝓘(ℝ, V →L[ℝ] V) ∞ (F'.readMap F (.refl M) U k k) y ∧ ∀ i,
      frameDeriv (T.gauge k) i (F'.readMap F (.refl M) U k k) y =
        F'.readMap F (.refl M) U k k y ∘L F'.gaugeForm k i y -
          F.gaugeForm k i y ∘L F'.readMap F (.refl M) U k k y := by
  let φ (p : V) (z : M) : V := (F'.turn k z).symm p
  have hφ (p : V) : F'.IsSmoothAt (φ p) y := (InstantonKnot.MetricBundle.isSmoothAt_iff hk).2
    (contMDiffAt_const.congr_of_eventuallyEq (.of_forall fun z => (F'.turn k z).apply_symm_apply p))
  have h1 (p : V) : ContMDiffAt I 𝓘(ℝ, V) ∞ (fun z => F'.readMap F (.refl M) U k k z p) y :=
    (InstantonKnot.MetricBundle.isSmoothAt_iff hk).1 (hU _ (hφ p)).1
  have h2 := InstantonKnot.contMDiffAt_clm_of_apply h1
  refine ⟨h2, fun i => ContinuousLinearMap.ext fun p => ?_⟩
  have h3 := Manifold.frameDeriv_clm_apply (e := T.gauge k) (i := i)
    (ContinuousLinearMap.apply ℝ V p) (h2.mdifferentiableAt (by simp))
  have h4 := InstantonKnot.MetricBundle.forms_read_gradient hk (hU _ (hφ p)).1.isDiffAt i
  have h5 := InstantonKnot.MetricBundle.forms_read_gradient hk (hφ p).isDiffAt i
  have h6 : F'.read k (φ p) = fun _ => p := funext fun z => (F'.turn k z).apply_symm_apply p
  rw [h6, Manifold.frameDeriv_fun_const, zero_add] at h5
  have h7 : F.forms.read k (F.gradient fun z => U z (φ p z)) y i =
      F'.readMap F (.refl M) U k k y (F'.gaugeForm k i y p) := by
    rw [← h5, InstantonKnot.MetricBundle.read, InstantonKnot.MetricBundle.read,
      F.forms_turn_apply, F'.forms_turn_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, InstantonKnot.MetricBundle.gradient_apply, (hU _ (hφ p)).2]
    exact congrArg (fun v => T.turn k y i j • F.turn k y (U y v))
      ((F'.turn k y).symm_apply_apply _).symm
  exact h3.symm.trans (eq_sub_of_add_eq (h4.symm.trans h7))

set_option maxSynthPendingDepth 3 in
/-- **Parallel isomorphisms** off a set of codimension two extend. -/
theorem IsSlight.exists_isCovered (hS : IsSlight I S)
    (hU : ∀ y ∉ S, ∀ φ, F.IsSmoothAt φ y → F'.IsSmoothAt (fun z => (U z).symm (φ z)) y ∧
      ∀ i, F'.deriv i (fun z => (U z).symm (φ z)) y = (U y).symm (F.deriv i φ y)) :
    ∃ W : M → V ≃ₗᵢ[ℝ] V, F'.IsCovered F (.refl M) W ∧ ∀ y ∉ S, W y = U y := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let Ψ := F.readMap F' (.refl M) (fun z => (U z).symm)
  let compL : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) →L[ℝ] V →L[ℝ] V := ContinuousLinearMap.compL ℝ V V V
  have h (x : M) : ∃ g : M → V →L[ℝ] V, ContMDiffAt I 𝓘(ℝ, V →L[ℝ] V) ∞ g x ∧
      ∀ᶠ y in 𝓝 x, y ∉ S → g y = Ψ (T.index x) (T.index x) y := by
    set k := T.index x
    refine hS.exists_contMDiffAt (T := T) (k := k) (T.mem_source_index x)
      (L := fun i y => compL.flip (F.gaugeForm k i y) - compL (F'.gaugeForm k i y)) (b := 0)
      (fun i y hy => ?_) (fun i => contMDiffOn_const) ?_
    · have h1 := compL.flip.contMDiff.contMDiffAt.comp y (F.contMDiffAt_gaugeForm hy i)
      have h2 := compL.contMDiff.contMDiffAt.comp y (F'.contMDiffAt_gaugeForm hy i)
      exact (h1.sub h2).contMDiffWithinAt
    · filter_upwards [(T.isOpen_source k).mem_nhds (T.mem_source_index x)] with y hy hyS
      obtain ⟨h1, h2⟩ := frameDeriv_readMap (F := F') (F' := F) (U := fun z => (U z).symm) hy
        (hU y hyS)
      exact ⟨h1.mdifferentiableAt (by simp), fun i => (h2 i).trans (add_zero _).symm⟩
  choose g hg hgΨ using h
  have h1 (x : M) (p : V) : ‖g x x p‖ = ‖p‖ := by
    refine tendsto_nhds_unique_of_frequently_eq (f := fun y => ‖g x y p‖) (g := fun _ => ‖p‖)
      ((hg x).continuousAt.clm_apply continuousAt_const).norm tendsto_const_nhds
        ((mem_closure_iff_frequently.1 (hS.dense_compl x)).mp ((hgΨ x).mono fun y hy hyS => ?_))
    rw [hy hyS]
    exact (((F.turn _ y).symm.trans ((U y).symm.trans (F'.turn _ y))).norm_map p)
  let R (x : M) : V ≃ₗᵢ[ℝ] V :=
    LinearIsometry.toLinearIsometryEquiv ⟨(g x x : V →ₗ[ℝ] V), h1 x⟩ rfl
  let W (x : M) : V ≃ₗᵢ[ℝ] V :=
    ((F.turn (T.index x) x).trans ((R x).trans (F'.turn (T.index x) x).symm)).symm
  let G (x : M) (φ : M → V) (z : M) : V :=
    (F'.turn (T.index x) z).symm (g x z (F.read (T.index x) φ z))
  have hG {x : M} (φ : M → V) {y : M} (hy : y ∉ S → g x y = Ψ (T.index x) (T.index x) y)
      (hyS : y ∉ S) : G x φ y = (U y).symm (φ y) := by
    show (F'.turn (T.index x) y).symm (g x y (F.turn (T.index x) y (φ y))) = _
    rw [hy hyS]
    simp [Ψ, InstantonKnot.MetricBundle.readMap]
  have hread (x : M) (φ : M → V) : F'.read (T.index x) (G x φ) =
      fun z => g x z (F.read (T.index x) φ z) := funext fun z =>
    (F'.turn (T.index x) z).apply_symm_apply _
  have hW {x : M} {φ : M → V} (hφ : F.IsSmoothAt φ x) :
      (fun z => (W z).symm (φ z)) =ᶠ[𝓝 x] G x φ := by
    have h2 : ∀ᶠ z in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, V →L[ℝ] V) (g x) z := by
      have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
      exact ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 ((hg x).of_le (m := 1) (by simp))).mono
        fun z hz => hz.mdifferentiableAt one_ne_zero
    filter_upwards [(T.isOpen_source _).mem_nhds (T.mem_source_index x), hφ.eventually_isDiffAt, h2,
      (hgΨ x).eventually_nhds] with z hz hzφ hzg hzΨ
    refine hS.eq_of_isDiffAt (F := F') (g := G z φ) ?_ ?_ ?_
    · refine (InstantonKnot.MetricBundle.isDiffAt_iff (T.mem_source_index z)).2 ?_
      rw [hread]
      exact ((hg z).mdifferentiableAt (by simp)).clm_apply hzφ
    · refine (InstantonKnot.MetricBundle.isDiffAt_iff hz).2 ?_
      rw [hread]
      exact hzg.clm_apply ((InstantonKnot.MetricBundle.isDiffAt_iff hz).1 hzφ)
    · filter_upwards [hgΨ z, hzΨ] with y h3 h4 hyS
      rw [hG φ h3 hyS, hG φ h4 hyS]
  refine ⟨W, InstantonKnot.MetricBundle.isCovered_of_forall fun φ x _ hφ => ?_, fun y hy => ?_⟩
  · refine InstantonKnot.MetricBundle.IsSmoothAt.congr_of_eventuallyEq ?_ (hW hφ)
    refine (InstantonKnot.MetricBundle.isSmoothAt_iff (T.mem_source_index x)).2 ?_
    rw [hread]
    exact (hg x).clm_apply hφ
  · have h2 : (W y).symm = (U y).symm := LinearIsometryEquiv.ext fun p =>
      hG (x := y) (fun _ => p) (hgΨ y).self_of_nhds hy
    rw [← (W y).symm_symm, h2, LinearIsometryEquiv.symm_symm]

end FurtherProofs.Orbifold
