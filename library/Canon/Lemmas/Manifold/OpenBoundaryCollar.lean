/-
The smooth collar of the boundary of a manifold that need not be compact.
-/
import Canon.Lemmas.Manifold.OpenCollarOfGerm
import Canon.Lemmas.Manifold.OpenInwardPush

/-!
# The smooth collar of the boundary of a manifold that need not be compact

An inward push of a manifold with boundary, restricted to the boundary, is a local diffeomorphism of
the half-open cylinder along the bottom.  So the boundary has a smooth collar, and its parts of
bounded height can be made closed.

## Main results

* `Manifold.exists_closedCollar_boundary`
-/

open Set Filter Topology Module
open scoped Manifold ContDiff

namespace Manifold

variable {m : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]

/-- An inward push restricted to an immersed piece of the boundary has bijective differential along
the bottom. -/
theorem IsInwardPush.bijective_mfderiv {V : Set W} {Ψ : EuclideanHalfSpace 1 × W → W}
    (h : IsInwardPush (m + 1) V Ψ) {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) S] {j : S → W}
    (hj : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ j) {x : S} (hx : j x ∈ V)
    (hb : (𝓡∂ (m + 1)).IsBoundaryPoint (j x))
    (hi : Function.Injective (mfderiv (𝓡 m) (𝓡∂ (m + 1)) j x)) :
    Function.Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1))
      (fun p : EuclideanHalfSpace 1 × S => Ψ (p.1, j p.2)) (halfLineMk 0, x)) := by
  set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    mfderiv (𝓡∂ 1) (𝓡∂ (m + 1)) (fun t => Ψ (t, j x)) (halfLineMk 0)
  let B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    mfderiv (𝓡 m) (𝓡∂ (m + 1)) j x
  let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 1)) := mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1))
    (fun p : EuclideanHalfSpace 1 × S => Ψ (p.1, j p.2)) (halfLineMk 0, x)
  have hA : 0 < A e 0 := h.normalSpeed_pos _ hb hx
  have hB : ∀ w, B w 0 = 0 := fun w => mfderiv_apply_zero_eq_zero (hj.mdifferentiableAt (by simp))
    (BoundarylessManifold.isInteriorPoint' x) hb w
  have hD : ∀ τ w, D (τ, w) = A τ + B w := fun τ w => by
    refine (mfderiv_prod_eq_add_apply
      (v := ((τ, w) : TangentSpace ((𝓡∂ 1).prod (𝓡 m)) ((halfLineMk 0, x) : _ × S)))
      ((h.contMDiff.comp (contMDiff_fst.prodMk (hj.comp contMDiff_snd))).mdifferentiableAt
        (by simp))).trans ?_
    have hj0 : (mfderiv (𝓡 m) (𝓡∂ (m + 1)) (fun z => Ψ (halfLineMk 0, j z)) x :
        EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) = B := by
      rw [show (fun z => Ψ (halfLineMk 0, j z)) = j from funext fun z => h.zero (j z)]
    exact congrArg (A τ + ·) (DFunLike.congr_fun hj0 w)
  have hinj : Function.Injective D := (injective_iff_map_eq_zero D).2 fun ⟨τ, w⟩ hp => by
    have hτ : τ = τ 0 • e := by
      ext i
      fin_cases i
      simp [e]
    have h0 : τ 0 * A e 0 = 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) => v 0) ((hD τ w).symm.trans hp)
      rw [hτ, map_smul] at this
      simpa [hB] using this
    have hτ0 : τ = 0 := by rw [hτ, (mul_eq_zero.1 h0).resolve_right hA.ne', zero_smul]
    subst hτ0
    have hw : B w = 0 := by simpa using (hD 0 w).symm.trans hp
    exact Prod.ext rfl (hi (hw.trans (map_zero B).symm))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
    (by simp [add_comm])).1 hinj⟩

variable [T2Space W] [SigmaCompactSpace W] [IsManifold (𝓡∂ (m + 1)) ∞ W]

/-- **The smooth collar of the boundary**, compact or not, with closed parts of bounded height. -/
theorem exists_closedCollar_boundary :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary W) :=
      BoundaryChart.boundaryChartedSpace (m + 1) W
    ∃ c : EuclideanHalfSpace 1 × (𝓡∂ (m + 1)).boundary W → W,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c ∧ IsOpenEmbedding c ∧
      (∀ x, c (halfLineMk 0, x) = x) ∧ ∀ r, IsClosed (c '' {p | halfLineCoord p.1 ≤ r}) := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary W) :=
    BoundaryChart.boundaryChartedSpace (m + 1) W
  have hcs := BoundaryChart.chartsRestrict_boundaryChartedSpace (m + 1) W
  have : IsManifold (𝓡 m) ∞ ((𝓡∂ (m + 1)).boundary W) :=
    BoundaryChart.isManifold_boundary (m + 1) W
  have hcl : IsClosed ((𝓡∂ (m + 1)).boundary W) :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ (m + 1)) (M := W) (n := ∞) (by simp)
  have : SigmaCompactSpace ((𝓡∂ (m + 1)).boundary W) :=
    hcl.isClosedEmbedding_subtypeVal.sigmaCompactSpace
  obtain ⟨Ψ, hΨ⟩ := exists_isInwardPush_univ (n := m + 1) (M := W)
  have hj : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ (Subtype.val : (𝓡∂ (m + 1)).boundary W → W) :=
    BoundaryChart.contMDiff_subtypeVal (n := m + 1) cs hcs
  have hjd : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡∂ (m + 1))
      (Subtype.val : (𝓡∂ (m + 1)).boundary W → W) x) := fun x v w hvw => by
    have := ((BoundaryChart.mfderiv_subtypeVal (n := m + 1) cs hcs x v).symm.trans hvw).trans
      (BoundaryChart.mfderiv_subtypeVal (n := m + 1) cs hcs x w)
    exact (BoundaryChartChange.dropZero_insertZero (n := m + 1) v).symm.trans
      ((congrArg _ this).trans (BoundaryChartChange.dropZero_insertZero (n := m + 1) w))
  have hc : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
      fun p : EuclideanHalfSpace 1 × (𝓡∂ (m + 1)).boundary W => Ψ (p.1, p.2.1) :=
    hΨ.contMDiff.comp (contMDiff_fst.prodMk (hj.comp contMDiff_snd))
  have h0 : ∀ x : (𝓡∂ (m + 1)).boundary W, Ψ (halfLineMk 0, x.1) = x.1 := fun x => hΨ.zero x
  obtain ⟨c, hc, hce, hc0, hcc⟩ := exists_closedCollar_of_germ hc.continuous
    (by simpa only [h0] using hcl.isClosedEmbedding_subtypeVal) fun x =>
      isLocalDiffeomorphAt_halfLine_prod_of_bijective_mfderiv_of_boundary hc x
        (hΨ.bijective_mfderiv hj (mem_univ _) x.2 (hjd x))
        (Eventually.of_forall fun x' => by rw [h0]; exact x'.2)
  exact ⟨c, hc, hce, fun x => (hc0 x).trans (h0 x), hcc⟩

end Manifold
