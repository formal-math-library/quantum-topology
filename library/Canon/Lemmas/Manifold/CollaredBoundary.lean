/-
Oriented boundaries with local collars.
-/
import Canon.Lemmas.Bordism.BoundaryFrame
import Canon.Lemmas.Manifold.HalfSpaceStructure
import Canon.Lemmas.Manifold.OrientedBoundary
import Canon.Lemmas.Manifold.OutwardTransfer

/-!
# Boundaries with local collars

A map onto the boundary of an oriented manifold which near every point is the bottom of a collar
that reverses orientation makes its source the oriented boundary.  A manifold with such a boundary,
for any model with corners, is modelled on a half-space.

## Main results

* `Manifold.isBoundary_of_collars`
* `Manifold.exists_halfSpace_of_collars`
-/

open Function Module Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {m : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [IsManifold (𝓡 m) ∞ N] {oN : Orientation (𝓡 m) N}

omit [IsManifold (𝓡 m) ∞ N] in
/-- The vector along the half-line, reversed, points out of a half-cylinder. -/
theorem isOutwardPointing_halfCylinder (x : N) :
    IsOutwardPointing ((𝓡∂ 1).prod (𝓡 m)) (halfLineMk 0, x)
      ((-EuclideanSpace.single 0 1, 0) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m)) := by
  have h : (𝓡∂ 1).IsBoundaryPoint (halfLineMk 0) := by
    rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
    show 0 = (halfLineMk 0).1 0
    simp [halfLineMk]
  have h' : (halfLineMk 0, x) ∈ ((𝓡∂ 1).prod (𝓡 m)).boundary (EuclideanHalfSpace 1 × N) := by
    rw [ModelWithCorners.boundary_of_boundaryless_right]
    exact ⟨h, mem_univ x⟩
  refine ⟨h', 1, one_pos, fun t ht _ => ?_⟩
  rw [extChartAt_prod, ModelWithCorners.range_prod, interior_prod_eq]
  refine ⟨?_, by simp⟩
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  show 0 < ((halfLineMk 0).1 - t • -EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0
  simpa [halfLineMk] using ht

section HalfSpace

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]
  [IsManifold (𝓡∂ (m + 1)) ∞ W] {oW : Orientation (𝓡∂ (m + 1)) W}

/-- **Oriented boundaries from local collars.**  An embedding onto the boundary of an oriented
manifold that is near every point the bottom of a collar, one that reverses orientation, makes its
source the oriented boundary. -/
theorem isBoundary_of_collars [NeZero m] {j : N → W} (hj : IsEmbedding j)
    (hr : range j = (𝓡∂ (m + 1)).boundary W)
    (hc : ∀ x, ∃ c : EuclideanHalfSpace 1 × N → W,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c (halfLineMk 0, x) ∧
      (BordismB.halfLine.prod oN).PreservesAt (-oW) c (halfLineMk 0, x) ∧
      (fun y => c (halfLineMk 0, y)) =ᶠ[𝓝 x] j) :
    ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ j ∧ oN.IsBoundary j oW := by
  have hs : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ j := fun x => by
    obtain ⟨c, hc, -, hcj⟩ := hc x
    exact (hc.contMDiffAt.comp x (contMDiffAt_const.prodMk contMDiffAt_id)).congr_of_eventuallyEq
      hcj.symm
  have h : finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 =
      finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by simp
  refine ⟨hs, .of_forall_exists_basis (hs.of_le (by simp)) hj hr h (fun x b hb => ?_)
    fun h0 => absurd h0 (by simp [NeZero.ne m])⟩
  obtain ⟨c, hc, ⟨A, hA, hor⟩, hcj⟩ := hc x
  have hx : c (halfLineMk 0, x) = j x := hcj.self_of_nhds
  let β : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)
  have hβ : β ⟨0, by simp⟩ = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by simp [β]
  have hor' : _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin (m + 1))) (finCongr A.finrank_eq)
      (_root_.Orientation.map
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m)))) A
          (_root_.Orientation.prod β.orientation (oN.toFun x))) =
      -(oW.toFun (c (halfLineMk 0, x))) := hor
  rw [← hb] at hor'
  obtain ⟨C, hC, hC0, hCi⟩ := _root_.Orientation.exists_basis_of_map_prod_eq_neg
    (V₁ := EuclideanSpace ℝ (Fin 1)) (V₂ := EuclideanSpace ℝ (Fin m))
    (V₃ := EuclideanSpace ℝ (Fin (m + 1))) A β finrank_euclideanSpace_fin b
    (oW.toFun (c (halfLineMk 0, x))) hor' h
  have hcd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c (halfLineMk 0, x) :=
    hc.mdifferentiableAt (by simp)
  have hb' : (𝓡∂ (m + 1)).IsBoundaryPoint (j x) := hr.le (mem_range_self x)
  let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 1)) :=
    mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c (halfLineMk 0, x)
  have hout : IsOutwardPointing (𝓡∂ (m + 1)) (j x) (D (-EuclideanSpace.single 0 1, 0)) :=
    (congrArg (fun p => IsOutwardPointing (𝓡∂ (m + 1)) p (D (-EuclideanSpace.single 0 1, 0)))
      hx).mp ((isOutwardPointing_halfCylinder x).map_mfderiv hcd (hc.bijective_mfderiv (by simp))
        (hx ▸ hb'))
  have hjD : (mfderiv (𝓡 m) (𝓡∂ (m + 1)) j x : EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 1))) = D.comp (.inr ℝ _ _) := by
    have h1 : mfderiv (𝓡 m) (𝓡∂ (m + 1)) (fun y => c (halfLineMk 0, y)) x =
        (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c (halfLineMk 0, x)).comp
          (mfderiv (𝓡 m) ((𝓡∂ 1).prod (𝓡 m)) (fun y : N => (halfLineMk 0, y)) x) :=
      mfderiv_comp x hcd (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    rw [mfderiv_prod_right] at h1
    exact hcj.mfderiv_eq.symm.trans h1
  refine ⟨C, ?_, ?_, fun i => ?_⟩
  · exact hC.trans (congrArg (β := _root_.Orientation ℝ (EuclideanSpace ℝ (Fin (m + 1)))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1)))))) oW.toFun hx)
  · have h1 := hC0.trans
      ((congrArg (fun v : EuclideanSpace ℝ (Fin 1) => A (-v, 0)) hβ).trans (hA _))
    exact (congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) =>
      IsOutwardPointing (𝓡∂ (m + 1)) (j x) v) h1).mpr hout
  · exact ((hCi i).trans (hA _)).trans (DFunLike.congr_fun hjD (b i)).symm

end HalfSpace

/-- **A manifold whose boundary has local collars is modelled on a half-space.**  Let `j` be an
embedding onto the boundary of the oriented manifold `W`, for any model with corners, that is near
every point the bottom of a collar that reverses orientation.  Then `W` is diffeomorphic to an
oriented manifold modelled on the half-space, with the source of `j` as its oriented boundary. -/
theorem exists_halfSpace_of_collars [NeZero m] {E H : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hE : finrank ℝ E = m + 1) [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
    [IsManifold I ∞ W] {oW : Orientation I W} {j : N → W} (hj : IsEmbedding j)
    (hr : range j = I.boundary W)
    (hc : ∀ x, ∃ c : EuclideanHalfSpace 1 × N → W,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) I ∞ c (halfLineMk 0, x) ∧
      (BordismB.halfLine.prod oN).PreservesAt (-oW) c (halfLineMk 0, x) ∧
      (fun y => c (halfLineMk 0, y)) =ᶠ[𝓝 x] j) :
    ∃ (W' : Type) (_ : TopologicalSpace W') (_ : ChartedSpace (EuclideanHalfSpace (m + 1)) W')
      (_ : IsManifold (𝓡∂ (m + 1)) ∞ W') (oW' : Orientation (𝓡∂ (m + 1)) W')
      (Ψ : W ≃ₘ^∞⟮I, 𝓡∂ (m + 1)⟯ W'), oW.Preserves oW' Ψ ∧
        ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ (Ψ ∘ j) ∧ oN.IsBoundary (Ψ ∘ j) oW' := by
  have hs : ContMDiff (𝓡 m) I ∞ j := fun x => by
    obtain ⟨c, hc, -, hcj⟩ := hc x
    exact (hc.contMDiffAt.comp x (contMDiffAt_const.prodMk contMDiffAt_id)).congr_of_eventuallyEq
      hcj.symm
  obtain ⟨cs, hm, h1, h2⟩ := exists_halfSpaceStructure hE hs hj hr fun x => by
    obtain ⟨c, hc, -, hcj⟩ := hc x
    have h1 : mfderiv (𝓡 m) I (fun y => c (halfLineMk 0, y)) x =
        (mfderiv ((𝓡∂ 1).prod (𝓡 m)) I c (halfLineMk 0, x)).comp
          (mfderiv (𝓡 m) ((𝓡∂ 1).prod (𝓡 m)) (fun y : N => (halfLineMk 0, y)) x) :=
      mfderiv_comp x (hc.mdifferentiableAt (by simp))
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    rw [mfderiv_prod_right] at h1
    have h2 : (mfderiv (𝓡 m) I j x : EuclideanSpace ℝ (Fin m) →L[ℝ] E) = _ :=
      hcj.mfderiv_eq.symm.trans h1
    intro v w hvw
    have h3 : mfderiv ((𝓡∂ 1).prod (𝓡 m)) I c (halfLineMk 0, x) (0, v) =
        mfderiv ((𝓡∂ 1).prod (𝓡 m)) I c (halfLineMk 0, x) (0, w) :=
      (DFunLike.congr_fun h2 v).symm.trans (hvw.trans (DFunLike.congr_fun h2 w))
    exact (Prod.mk.inj ((hc.bijective_mfderiv (by simp)).1 h3)).2
  let Ψ : W ≃ₘ^∞⟮I, 𝓡∂ (m + 1)⟯ W := ⟨Equiv.refl W, h2, h1⟩
  let oW' : Orientation (𝓡∂ (m + 1)) W := oW.comap Ψ.symm (Ψ.symm.contMDiff.of_le (by simp))
    fun x => (Ψ.symm.isLocalDiffeomorph x).bijective_mfderiv (by simp)
  have hΨ : oW.Preserves oW' Ψ :=
    Orientation.Preserves.diffeomorph_symm (f := Ψ.symm) (oW.preserves_comap _ _ _)
  refine ⟨W, inferInstance, cs, hm, oW', Ψ, hΨ, isBoundary_of_collars hj ?_ fun x => ?_⟩
  · exact hr.trans ((Set.image_id _).symm.trans (Ψ.image_boundary (by simp)))
  · obtain ⟨c, hc, ho, hcj⟩ := hc x
    exact ⟨Ψ ∘ c, hc.comp _ _ (Ψ.isLocalDiffeomorph _),
      Orientation.PreservesAt.comp (Orientation.preserves_neg_neg_iff.2 hΨ _) ho
        (Ψ.mdifferentiable (by simp) _) (hc.mdifferentiableAt (by simp)), hcj⟩

end Manifold
