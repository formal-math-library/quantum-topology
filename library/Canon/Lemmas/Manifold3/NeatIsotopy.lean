/-
An isotopy of a surface into the boundary of a 3-manifold, pushed off the boundary.
-/
import Canon.Lemmas.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.Manifold.CollarPush
import Canon.Lemmas.Manifold.StableEmbedding
import Canon.Lemmas.Manifold.TransverseToBoundary
import Canon.Lemmas.Manifold3.BoundaryParallelGraph
import Canon.Lemmas.TopManifold.Boundary

/-!
# Neat isotopies

A smooth isotopy of a properly embedded surface into the boundary may touch the boundary before it
ends.  Pushed inwards by a height function which vanishes on the boundary of the surface, it becomes
an isotopy of properly embedded surfaces, and its end is a graph over a part of the boundary.

## Main results

* `Manifold3.isBoundaryParallel_range_push`: a part of the boundary that is pushed inwards is
  boundary-parallel.
* `Manifold3.exists_neat_isotopy`: the isotopy of properly embedded surfaces.
-/

open Set Filter Function Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- A part of the boundary that is pushed inwards, by a height function which vanishes on the
boundary of the part, is boundary-parallel. -/
theorem isBoundaryParallel_range_push {M S : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [TopologicalSpace S] [CompactSpace S]
    {Ψ : EuclideanHalfSpace 1 × M → M} (hΨ : Continuous Ψ) (hΨ0 : ∀ x, Ψ (halfLineMk 0, x) = x)
    (hΨi : ∀ t x, 0 < halfLineCoord t → (𝓡∂ 3).IsInteriorPoint (Ψ (t, x)))
    (hΨinj : InjOn Ψ (univ ×ˢ (𝓡∂ 3).boundary M)) {f : S → M} (hf : Continuous f)
    (hfi : Injective f) (hfb : ∀ x, f x ∈ (𝓡∂ 3).boundary M) {w : S → ℝ} (hw : Continuous w)
    (hw01 : ∀ x, w x ∈ Icc (0 : ℝ) 1) {φ : ℝ × S → S} (hφ : Continuous φ) (hφ0 : ∀ x, φ (0, x) = x)
    (hφi : ∀ t ∈ Icc (0 : ℝ) 1, Injective fun x => φ (t, x))
    (hφw : ∀ s t x y, 0 ≤ s → s < t → t ≤ 1 → φ (t, x) = φ (s, y) → w x ≤ w y ∧ w y ≠ 0)
    {e : ℝ} (he : 0 < e) : IsBoundaryParallel (range fun x => Ψ (halfLineMk (e * w x), f x)) := by
  rw [IsBoundaryParallel, TopManifold.boundary_eq_modelBoundary]
  refine isBoundaryParallelRel_range_graph (k := fun p : ℝ × S => Ψ (halfLineMk (e * p.1), f p.2))
    (Continuous.continuousOn ?_) (fun p hp q hq h => ?_) (fun r hr x => ⟨fun h => ?_, fun h => ?_⟩)
    hw hw01 hφ.continuousOn hφ0 hφi hφw
  · exact hΨ.comp ((continuous_halfLineMk.comp (continuous_const.mul continuous_fst)).prodMk
      (hf.comp continuous_snd))
  · have h1 : (halfLineMk (e * p.1), f p.2) = (halfLineMk (e * q.1), f q.2) :=
      hΨinj (mk_mem_prod (mem_univ _) (hfb p.2)) (mk_mem_prod (mem_univ _) (hfb q.2)) h
    obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    have h4 := congrArg halfLineCoord h2
    rw [halfLineCoord_mk_of_nonneg (mul_nonneg he.le hp.1.1),
      halfLineCoord_mk_of_nonneg (mul_nonneg he.le hq.1.1)] at h4
    exact Prod.ext (mul_left_cancel₀ he.ne' h4) (hfi h3)
  · by_contra h2
    refine ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hΨi _ _ ?_) h
    rw [halfLineCoord_mk_of_nonneg (mul_nonneg he.le hr.1)]
    exact mul_pos he (lt_of_le_of_ne hr.1 (Ne.symm h2))
  · simp only [h, mul_zero, hΨ0]
    exact hfb x

/-- **Isotopies into the boundary can be made neat.**  Let `F t`, `t ∈ [0, 1]`, be a smooth isotopy
of embeddings of a compact surface which starts at a properly embedded surface, keeps the boundary
of the surface in the boundary of the 3-manifold and ends in it.  Then the properly embedded surface
has a smooth isotopy `G t` through surfaces which meet the boundary of the 3-manifold exactly in
their own boundary, and transversally, whose end is boundary-parallel. -/
theorem exists_neat_isotopy {i : S → M} (hi : Manifold.IsProperlyEmbedded (𝓡∂ 2) (𝓡∂ 3) i)
    {F : ℝ → S → M} (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ (fun p : ℝ × S => F p.1 p.2)
      (Icc 0 1 ×ˢ univ))
    (hFi : ∀ t ∈ Icc (0 : ℝ) 1, Injective (F t))
    (hFd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡∂ 3) (F t) x))
    (hF0 : F 0 = i)
    (hFb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ (𝓡∂ 2).boundary S, F t x ∈ (𝓡∂ 3).boundary M)
    (hF1 : ∀ x, F 1 x ∈ (𝓡∂ 3).boundary M) :
    ∃ G : ℝ → S → M, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ (fun p : ℝ × S => G p.1 p.2) ∧
      (∀ t, Injective (G t)) ∧ (∀ t x, Injective (mfderiv (𝓡∂ 2) (𝓡∂ 3) (G t) x)) ∧
      (∀ t x, (𝓡∂ 3).IsBoundaryPoint (G t x) ↔ (𝓡∂ 2).IsBoundaryPoint x) ∧
      (∀ t x, (𝓡∂ 2).IsBoundaryPoint x →
        ∃ v, @id (EuclideanSpace ℝ (Fin 3)) (mfderiv (𝓡∂ 2) (𝓡∂ 3) (G t) x v) 0 ≠ 0) ∧
      G 0 = i ∧ IsBoundaryParallel (range (G 1)) := by
  obtain ⟨Ψ, hΨ, hΨ0, hΨi, hΨs, hΨinj⟩ := exists_push_injOn_boundary (m := 2) (M := M)
  obtain ⟨w, φ, hw, hw01, hwb, hwd, hφ, hφ0, hφi, hφw⟩ := exists_height_push S
  set l : ℝ → ℝ := Real.smoothTransition with hl
  have hlI : ∀ t, l t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hls : ContDiff ℝ ∞ l := Real.smoothTransition.contDiff
  let a : (ℝ × ℝ) × S → ℝ := fun p => p.1.1 ^ 2 * l p.1.2 * w p.2
  have ha0 : ∀ p, 0 ≤ a p := fun p =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (hlI _).1) (hw01 _).1
  let H : (ℝ × ℝ) × S → M := fun p => Ψ (halfLineMk (a p), F (l p.1.2) p.2)
  have h12 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ) ∞ fun p : (ℝ × ℝ) × S => p.1.2 :=
    contDiff_snd.contMDiff.comp contMDiff_fst
  have h11 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ) ∞ fun p : (ℝ × ℝ) × S => p.1.1 :=
    contDiff_fst.contMDiff.comp contMDiff_fst
  have has : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ) ∞ a :=
    ((h11.pow 2).mul (hls.contMDiff.comp h12)).mul (hw.comp contMDiff_snd)
  have hFs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 2)) (𝓡∂ 3) ∞
      fun p : (ℝ × ℝ) × S => F (l p.1.2) p.2 :=
    hF.comp_contMDiff ((hls.contMDiff.comp h12).prodMk contMDiff_snd) fun p => ⟨hlI _, mem_univ _⟩
  have hH : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ H :=
    hΨ.comp ((contMDiff_halfLineMk_comp has ha0).prodMk hFs)
  have hH0 : ∀ t, (fun x => H ((0, t), x)) = F (l t) := fun t => funext fun x => by
    simp [H, a, hΨ0]
  -- a small push keeps the maps embeddings
  have hstab : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, Injective (fun x => H ((e, t), x)) ∧
      ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡∂ 3) (fun y => H ((e, t), y)) x) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have h1 : Injective fun x => H ((0, t), x) := by
      rw [hH0]
      exact hFi _ (hlI t)
    have h2 : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡∂ 3) (fun y => H ((0, t), y)) x) := fun x => by
      rw [hH0]
      exact hFd _ (hlI t) x
    filter_upwards [eventually_injective_of_immersion (hH.of_le (by simp)) h1 h2,
      TopologicalFour.eventually_forall_injective_mfderiv (hH.of_le (by simp)) isCompact_univ
        fun x _ => h2 x] with z hz1 hz2 using ⟨hz1, fun x => hz2 x (mem_univ x)⟩
  obtain ⟨e, he, he0⟩ := ((hstab.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hproj : ∀ t, ∃ t' ∈ Icc (0 : ℝ) 1, (fun x => H ((e, t), x)) = fun x => H ((e, t'), x) :=
    fun t => ⟨projIcc 0 1 zero_le_one t, (projIcc 0 1 zero_le_one t).2, funext fun x => by
      simp only [H, a, hl, Real.smoothTransition.projIcc]⟩
  have hFbd : ∀ t x, (𝓡∂ 2).IsBoundaryPoint x → H ((e, t), x) = F (l t) x := fun t x hx => by
    simp only [H, a, (hwb x).2 hx, mul_zero, hΨ0]
  have hG0 : ∀ t, l t = 0 → (fun x => H ((e, t), x)) = i := fun t ht => funext fun x => by
    simp only [H, a, ht, mul_zero, zero_mul, hΨ0, hF0]
  have hib : ∀ x, (𝓡∂ 3).IsBoundaryPoint (i x) ↔ (𝓡∂ 2).IsBoundaryPoint x := fun x =>
    Set.ext_iff.1 hi.preimage_boundary x
  refine ⟨fun t x => H ((e, t), x), hH.comp (((contMDiff_const (c := e)).prodMk_space
    contMDiff_fst).prodMk contMDiff_snd), fun t => ?_, fun t x => ?_, fun t x => ?_,
    fun t x hx => ?_, hG0 0 Real.smoothTransition.zero, ?_⟩
  · obtain ⟨t', ht', h⟩ := hproj t
    have h1 := (he t' ht').1
    rwa [← h] at h1
  · obtain ⟨t', ht', h⟩ := hproj t
    have h1 := (he t' ht').2 x
    rwa [← h] at h1
  · rcases (hlI t).1.eq_or_lt with ht | ht
    · have h1 := congrFun (hG0 t ht.symm) x
      simp only at h1 ⊢
      rw [h1]
      exact hib x
    · by_cases hx : (𝓡∂ 2).IsBoundaryPoint x
      · simp only [hFbd t x hx, hx, iff_true]
        exact hFb _ (hlI t) x hx
      · refine iff_of_false (fun h => ?_) hx
        refine ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hΨi _ _ ?_) h
        rw [halfLineCoord_mk_of_nonneg (ha0 _)]
        exact mul_pos (mul_pos (pow_pos he0 2) ht)
          (lt_of_le_of_ne (hw01 x).1 fun h => hx ((hwb x).1 h.symm))
  · rcases (hlI t).1.eq_or_lt with ht | ht
    · have h1 := hi.exists_mfderiv_apply_ne_zero hx fun h => hwd x hx (by
        have h1 : w =ᶠ[𝓝 x] fun _ => 0 := eventually_of_mem h fun y hy => (hwb y).2 hy
        rw [h1.mfderiv_eq, mfderiv_const]
        rfl)
      rwa [← hG0 t ht.symm] at h1
    · have hwm : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) w x := hw.mdifferentiableAt (by simp)
      have hFm : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 3) (F (l t)) x :=
        (hFs.comp ((contMDiff_const (c := ((0 : ℝ), t))).prodMk contMDiff_id)).mdifferentiableAt
          (by simp)
      have hw0 : w x = 0 := (hwb x).2 hx
      have hwp := mfderiv_single_pos_of_forall_le hwm (fun y => hw0 ▸ (hw01 y).1) (hwd x hx)
      have hFp := mfderiv_apply_zero_nonneg (m := 2) hFm (hFb _ (hlI t) x hx)
        (v := EuclideanSpace.single 0 1) (by
          rw [range_modelWithCornersEuclideanHalfSpace]
          exact add_nonneg (zero_le_extChartAt_apply_zero _ _) (by simp))
      have h1 := mfderiv_push_apply_zero (x := x) (f := F (l t)) (a := fun y => (e ^ 2 * l t) * w y)
        (hΨ.mdifferentiableAt (by simp)) hΨ0 hFm
        ((contMDiff_const.mul hw).mdifferentiableAt (by simp)) (fun y => ha0 ((e, t), y))
        (by simp [hw0]) (EuclideanSpace.single 0 1)
      have h2 := const_smul_mfderiv hwm (e ^ 2 * l t)
      refine ⟨EuclideanSpace.single 0 1, fun h => ?_⟩
      have h3 : @id ℝ (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun y => e ^ 2 * l t * w y) x
          (EuclideanSpace.single 0 1)) =
            e ^ 2 * l t * @id ℝ (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) w x (EuclideanSpace.single 0 1)) :=
        DFunLike.congr_fun h2 (EuclideanSpace.single 0 1)
      rw [h3] at h1
      have h4 := mul_pos (mul_pos (mul_pos (pow_pos he0 2) ht) hwp) (hΨs _ (hFb _ (hlI t) x hx))
      exact (add_pos_of_pos_of_nonneg h4 hFp).ne' (h1.symm.trans h)
  · have hF1c : Continuous (F 1) := by
      have h1 := hFs.continuous.comp (Continuous.prodMk_right ((0 : ℝ), (1 : ℝ)))
      simpa only [comp_def, hl, Real.smoothTransition.one] using h1
    have h1 : (fun x => H ((e, 1), x)) = fun x => Ψ (halfLineMk (e ^ 2 * w x), F 1 x) :=
      funext fun x => by simp [H, a, hl]
    show IsBoundaryParallel (range fun x => H ((e, 1), x))
    rw [h1]
    exact isBoundaryParallel_range_push hΨ.continuous hΨ0 hΨi hΨinj hF1c
      (hFi 1 ⟨zero_le_one, le_rfl⟩) hF1 hw.continuous hw01 hφ hφ0 hφi hφw (pow_pos he0 2)

end Manifold3

end
