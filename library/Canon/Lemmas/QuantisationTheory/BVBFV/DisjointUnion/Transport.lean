/-
Forms on pairs of points carried along an open embedding.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.HalfSpaceLift
import Canon.Lemmas.Manifold.BoundaryTangentFlow
import Canon.Lemmas.Manifold.CutAlongGluing
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.SurjectiveMFDerivOpen

/-!
# Two-point smoothness along a local diffeomorphism

A form on the pairs of an open embedded piece which is smooth on the blown-up pairs of the piece is
smooth on the blown-up pairs of the ambient manifold over the piece, in whatever charts this has.

## Main results

* `QuantisationTheory.BVBFV.Union.exists_chartChange`: a chart read in a chart of the piece.
* `QuantisationTheory.BVBFV.Union.isSmoothOnTwoPointsIn_image`: the transport over an open part.
* `QuantisationTheory.BVBFV.Union.isSmoothOnTwoPointsIn_range`: the transport.
-/

open scoped Manifold ContDiff Topology
open Set Filter
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

section Differential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N]

/-- A change of charts through a map has the changes of tangent coordinates as differential. -/
theorem mfderiv_tangentCoordChange_of_chartChange {f : M → N} {y₀ : M} {x₀ : N} {G : E' → E}
    {z : E'} (hG : DifferentiableAt ℝ G z) (hz : z ∈ (extChartAt I' x₀).target)
    (hf : MDifferentiableAt I I' f ((extChartAt I y₀).symm (G z)))
    (h : ∀ᶠ b in 𝓝[range I'] z, G b ∈ (extChartAt I y₀).target ∧
      f ((extChartAt I y₀).symm (G b)) = (extChartAt I' x₀).symm b) (v : E') :
    mfderiv I I' f ((extChartAt I y₀).symm (G z))
        (tangentCoordChange I y₀ ((extChartAt I y₀).symm (G z)) ((extChartAt I y₀).symm (G z))
          (fderiv ℝ G z v)) =
      tangentCoordChange I' x₀ ((extChartAt I' x₀).symm z) ((extChartAt I' x₀).symm z) v := by
  set φ := extChartAt I' x₀
  set ψ := extChartAt I y₀
  have hzr : z ∈ range I' := extChartAt_target_subset_range x₀ hz
  set s := {b | G b ∈ ψ.target ∧ f (ψ.symm (G b)) = φ.symm b} ∩ range I'
  have hs : s ∈ 𝓝[range I'] z := inter_mem h self_mem_nhdsWithin
  have hzs : z ∈ s := ⟨h.self_of_nhdsWithin hzr, hzr⟩
  have hU : UniqueMDiffWithinAt 𝓘(ℝ, E') s z :=
    (I'.uniqueMDiffOn z hzr).mono_of_mem_nhdsWithin hs
  have hφs : φ.symm z ∈ (chartAt H' x₀).source := by
    rw [← extChartAt_source (I := I')]
    exact φ.map_target hz
  have hψs : ψ.symm (G z) ∈ (chartAt H y₀).source := by
    rw [← extChartAt_source (I := I)]
    exact ψ.map_target hzs.1.1
  have k₁ : ∀ {w}, φ (φ.symm z) = w →
      mfderivWithin 𝓘(ℝ, E') I' φ.symm (range I') w v =
        tangentCoordChange I' x₀ (φ.symm z) (φ.symm z) v := by
    rintro w rfl
    exact DFunLike.congr_fun
      (Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := I') hφs) v
  have k₂ : ∀ {w} u, ψ (ψ.symm (G z)) = w →
      mfderivWithin 𝓘(ℝ, E) I ψ.symm (range I) w u =
        tangentCoordChange I y₀ (ψ.symm (G z)) (ψ.symm (G z)) u := by
    rintro w u rfl
    exact DFunLike.congr_fun
      (Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := I) hψs) u
  have e₁ : HasMFDerivWithinAt 𝓘(ℝ, E') I' φ.symm s z
      (mfderivWithin 𝓘(ℝ, E') I' φ.symm (range I') z) :=
    (mdifferentiableWithinAt_extChartAt_symm hz).hasMFDerivWithinAt.mono inter_subset_right
  have e₃ := hf.hasMFDerivAt.comp_hasMFDerivWithinAt z
    ((mdifferentiableWithinAt_extChartAt_symm (I := I) hzs.1.1).hasMFDerivWithinAt.comp z
      (hG.hasFDerivAt.hasFDerivWithinAt (s := s)).hasMFDerivWithinAt
      fun b hb => extChartAt_target_subset_range _ hb.1.1)
  have e₄ := e₃.congr_of_eventuallyEq
    (eventually_of_mem self_mem_nhdsWithin fun b hb => hb.1.2.symm) hzs.1.2.symm
  rw [← k₁ (φ.right_inv hz)]
  refine (congrArg (mfderiv I I' f (ψ.symm (G z)))
    (k₂ (fderiv ℝ G z v) (ψ.right_inv hzs.1.1)).symm).trans ?_
  exact (DFunLike.congr_fun (hU.eq e₁ e₄) v).symm

end Differential

variable {n : ℕ} {Q P : PolarisedManifold n} {f : Q.M → P.M}

/-- A local diffeomorphism at a point keeps whether it is on the boundary. -/
theorem isBoundaryPoint_apply_iff_of_isLocalDiffeomorphAt {y : Q.M}
    (hy : IsLocalDiffeomorphAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f y) :
    (𝓡∂ (n + 1)).IsBoundaryPoint (f y) ↔ (𝓡∂ (n + 1)).IsBoundaryPoint y := by
  rw [← not_iff_not, ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
    ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  refine ⟨fun h => ?_,
    fun h => (hy.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
      (hy.mfderivToContinuousLinearEquiv (by simp)).surjective h⟩
  have hg := hy.localInverse_isLocalDiffeomorphAt
  have := (hg.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
    (hg.mfderivToContinuousLinearEquiv (by simp)).surjective h
  rwa [hy.localInverse_left_inv hy.localInverse_mem_target] at this

/-- A local diffeomorphism keeps the boundary. -/
theorem isBoundaryPoint_apply_iff (hf : IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f)
    (y : Q.M) : (𝓡∂ (n + 1)).IsBoundaryPoint (f y) ↔ (𝓡∂ (n + 1)).IsBoundaryPoint y :=
  isBoundaryPoint_apply_iff_of_isLocalDiffeomorphAt (hf y)

section OpenPart

variable {U : Set Q.M} (hU : IsOpen U)
  (hloc : ∀ y ∈ U, IsLocalDiffeomorphAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f y)

include hU hloc in
/-- **A chart read in a chart of an open part of the piece** on which the map is a local
diffeomorphism, extended across the wall. -/
theorem exists_chartChange_of_isLocalDiffeomorphAt (x₁ : P.M)
    {a : EuclideanSpace ℝ (Fin (n + 1))} (ha : a ∈ (extChartAt (𝓡∂ (n + 1)) x₁).target) {y : Q.M}
    (hyU : y ∈ U) (hy : f y = (extChartAt (𝓡∂ (n + 1)) x₁).symm a) :
    ∃ (G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
      (B : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ContDiff ℝ ∞ G ∧ IsOpen B ∧ a ∈ B ∧ IsHalfSpaceChange G B ∧
      ∀ b ∈ B ∩ range (𝓡∂ (n + 1)), b ∈ (extChartAt (𝓡∂ (n + 1)) x₁).target ∧
        G b ∈ (extChartAt (𝓡∂ (n + 1)) y).target ∧
        f ((extChartAt (𝓡∂ (n + 1)) y).symm (G b)) = (extChartAt (𝓡∂ (n + 1)) x₁).symm b ∧
        (extChartAt (𝓡∂ (n + 1)) y).symm (G b) ∈ U := by
  set I := 𝓡∂ (n + 1)
  set φ := extChartAt I x₁
  set ψ := extChartAt I y
  set g := (hloc y hyU).localInverse
  have hrange : range I = {b : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ b 0} :=
    range_modelWithCornersEuclideanHalfSpace (n + 1)
  have har : a ∈ range I := extChartAt_target_subset_range x₁ ha
  have hga : g (φ.symm a) = y := by
    rw [← hy]
    exact (hloc y hyU).localInverse_left_inv (hloc y hyU).localInverse_mem_target
  have hN : φ.target ∩ φ.symm ⁻¹' (g.source ∩ g ⁻¹' (ψ.source ∩ U)) ∈ 𝓝[range I] a := by
    refine inter_mem (extChartAt_target_mem_nhdsWithin_of_mem ha) ?_
    refine ((continuousOn_extChartAt_symm x₁ a ha).mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin_of_mem ha)).preimage_mem_nhdsWithin ?_
    refine (g.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage g.open_source
      ((isOpen_extChartAt_source y).inter hU)).mem_nhds ⟨?_, ?_⟩
    · rw [← hy]
      exact (hloc y hyU).localInverse_mem_source
    · show g (φ.symm a) ∈ ψ.source ∩ U
      rw [hga]
      exact ⟨mem_extChartAt_source y, hyU⟩
  obtain ⟨V, hV, haV, hVsub⟩ := mem_nhdsWithin.1 hN
  have hg : ContDiffOn ℝ ∞ (fun b => ψ (g (φ.symm b))) (V ∩ {b | 0 ≤ b 0}) := by
    rw [← hrange]
    exact ((contMDiffOn_extChartAt (I := I)).comp ((g.contMDiffOn_toFun.comp
      ((contMDiffOn_extChartAt_symm (I := I) x₁).mono fun b hb => (hVsub hb).1)
      fun b hb => (hVsub hb).2.1))
      fun b hb => by rw [← extChartAt_source (I := I)]; exact (hVsub hb).2.2.1).contDiffOn
  obtain ⟨g', O, hO, haO, hgc, hgeq⟩ := SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds
    (EuclideanSpace.proj (0 : Fin (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
    (e := EuclideanSpace.single 0 1) (by simp) (a := 0) (x := a) hg (hV.mem_nhds haV)
  obtain ⟨G, hG, hGg⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt (g := g') (p := a)
    (eventually_of_mem (hO.mem_nhds haO) fun b hb => hgc.contDiffAt (hO.mem_nhds hb))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1
    (inter_mem (inter_mem (hV.mem_nhds haV) (hO.mem_nhds haO)) hGg)
  set B := Metric.ball a r
  have hval : ∀ b ∈ B ∩ range I, b ∈ φ.target ∧ G b ∈ ψ.target ∧
      f (ψ.symm (G b)) = φ.symm b ∧ ψ.symm (G b) ∈ U := by
    intro b hb
    obtain ⟨hbt, hbs, hbψ, hbU⟩ := hVsub ⟨(hsub hb.1).1.1, hb.2⟩
    have hbe : G b = ψ (g (φ.symm b)) := by
      rw [(hsub hb.1).2]
      exact hgeq b (hsub hb.1).1.2 (by rw [hrange] at hb; exact hb.2)
    refine ⟨hbt, by rw [hbe]; exact ψ.map_source hbψ, ?_⟩
    rw [hbe, ψ.left_inv hbψ, (hloc y hyU).localInverse_right_inv hbs]
    exact ⟨rfl, hbU⟩
  refine ⟨G, B, hG, Metric.isOpen_ball, Metric.mem_ball_self hr, fun b hb hb0 => ?_, hval⟩
  have hbR : b ∈ range I := by rw [hrange]; exact hb0
  obtain ⟨hbt, hGt, hfe, hGU⟩ := hval b ⟨hb, hbR⟩
  refine ⟨?_, ?_, fun v v' hvv => ?_⟩
  · have := extChartAt_target_subset_range y hGt
    rw [range_modelWithCornersEuclideanHalfSpace] at this
    exact this
  · have h1 := Manifold.isBoundaryPoint_iff_extChartAt_apply_zero (ψ.map_target hGt)
    have h2 := Manifold.isBoundaryPoint_iff_extChartAt_apply_zero (φ.map_target hbt)
    rw [ψ.right_inv hGt] at h1
    rw [φ.right_inv hbt, ← hfe,
      isBoundaryPoint_apply_iff_of_isLocalDiffeomorphAt (hloc _ hGU)] at h2
    exact h1.symm.trans h2
  · have hev : ∀ᶠ c in 𝓝[range I] b, G c ∈ ψ.target ∧ f (ψ.symm (G c)) = φ.symm c :=
      eventually_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hb))
        self_mem_nhdsWithin) fun c hc => ⟨(hval c hc).2.1, (hval c hc).2.2.1⟩
    have hd := mfderiv_tangentCoordChange_of_chartChange
      (hG.differentiable (by simp) b) hbt ((hloc _ hGU).mdifferentiableAt (by simp)) hev
    have e : tangentCoordChange I x₁ (φ.symm b) (φ.symm b) v =
        tangentCoordChange I x₁ (φ.symm b) (φ.symm b) v' := by
      rw [← hd v, ← hd v', hvv]
    have hbs := φ.map_target hbt
    have := congrArg (tangentCoordChange I (φ.symm b) x₁ (φ.symm b)) e
    rwa [tangentCoordChange_comp ⟨⟨hbs, mem_extChartAt_source _⟩, hbs⟩,
      tangentCoordChange_comp ⟨⟨hbs, mem_extChartAt_source _⟩, hbs⟩,
      tangentCoordChange_self hbs, tangentCoordChange_self hbs] at this

end OpenPart

/-- **A chart read in a chart of the piece**, extended across the wall. -/
theorem exists_chartChange (hf : IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f) (x₁ : P.M)
    {a : EuclideanSpace ℝ (Fin (n + 1))}
    (ha : a ∈ (extChartAt (𝓡∂ (n + 1)) x₁).target) {y : Q.M}
    (hy : f y = (extChartAt (𝓡∂ (n + 1)) x₁).symm a) :
    ∃ (G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
      (B : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ContDiff ℝ ∞ G ∧ IsOpen B ∧ a ∈ B ∧ IsHalfSpaceChange G B ∧
      ∀ b ∈ B ∩ range (𝓡∂ (n + 1)), b ∈ (extChartAt (𝓡∂ (n + 1)) x₁).target ∧
        G b ∈ (extChartAt (𝓡∂ (n + 1)) y).target ∧
        f ((extChartAt (𝓡∂ (n + 1)) y).symm (G b)) = (extChartAt (𝓡∂ (n + 1)) x₁).symm b := by
  obtain ⟨G, B, hG, hB, haB, hGB, hval⟩ :=
    exists_chartChange_of_isLocalDiffeomorphAt isOpen_univ (fun z _ => hf z) x₁ ha (mem_univ y) hy
  exact ⟨G, B, hG, hB, haB, hGB, fun b hb => ⟨(hval b hb).1, (hval b hb).2.1, (hval b hb).2.2.1⟩⟩

/-- The forms read in two product charts differ by the change of charts. -/
theorem formInChartB_prod_eq_pullback_of_mdifferentiableAt {q : ℕ} (η : P.PairForm q)
    {x₁ : P.M} {y : Q.M} {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hG : ContDiff ℝ ∞ G)
    {B : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hB : IsOpen B)
    (hval : ∀ b ∈ B ∩ range (𝓡∂ (n + 1)), b ∈ (extChartAt (𝓡∂ (n + 1)) x₁).target ∧
        G b ∈ (extChartAt (𝓡∂ (n + 1)) y).target ∧
        f ((extChartAt (𝓡∂ (n + 1)) y).symm (G b)) = (extChartAt (𝓡∂ (n + 1)) x₁).symm b)
    {z : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hz₁ : z.1 ∈ B ∩ range (𝓡∂ (n + 1))) (hz₂ : z.2 ∈ B ∩ range (𝓡∂ (n + 1)))
    (hd₁ : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f
      ((extChartAt (𝓡∂ (n + 1)) y).symm (G z.1)))
    (hd₂ : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f
      ((extChartAt (𝓡∂ (n + 1)) y).symm (G z.2))) :
    Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₁, x₁) η z =
      (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (y, y)
        (Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          (Prod.map f f) η) (Prod.map G G z)).compContinuousLinearMap
            (fderiv ℝ (Prod.map G G) z) := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  have hev : ∀ᶠ b in 𝓝[range II] z, Prod.map G G b ∈ (extChartAt II (y, y)).target ∧
      Prod.map f f ((extChartAt II (y, y)).symm (Prod.map G G b)) =
        (extChartAt II (x₁, x₁)).symm b := by
    refine eventually_of_mem (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      ((hB.prod hB).mem_nhds (show z ∈ B ×ˢ B from ⟨hz₁.1, hz₂.1⟩)))) fun b hb => ?_
    obtain ⟨hbr, hb⟩ := hb
    rw [ModelWithCorners.range_prod] at hbr
    rw [extChartAt_prod, extChartAt_prod]
    exact ⟨⟨(hval _ ⟨hb.1, hbr.1⟩).2.1, (hval _ ⟨hb.2, hbr.2⟩).2.1⟩,
      Prod.ext (hval _ ⟨hb.1, hbr.1⟩).2.2 (hval _ ⟨hb.2, hbr.2⟩).2.2⟩
  have hzt : z ∈ (extChartAt II (x₁, x₁)).target := by
    rw [extChartAt_prod]
    exact ⟨(hval _ hz₁).1, (hval _ hz₂).1⟩
  have hGG : ContDiff ℝ ∞ (Prod.map G G) :=
    (hG.comp contDiff_fst).prodMk (hG.comp contDiff_snd)
  have hpt := (hev.self_of_nhdsWithin (extChartAt_target_subset_range _ hzt)).2
  set p := (extChartAt II (y, y)).symm (Prod.map G G z) with hp
  ext v
  show η ((extChartAt II (x₁, x₁)).symm z) (fun i => tangentCoordChange II (x₁, x₁)
      ((extChartAt II (x₁, x₁)).symm z) ((extChartAt II (x₁, x₁)).symm z) (v i)) =
    η (Prod.map f f p) (fun i => mfderiv II II (Prod.map f f) p
      (tangentCoordChange II (y, y) p p (fderiv ℝ (Prod.map G G) z (v i))))
  rw [← hpt]
  refine congrArg (η (Prod.map f f p)) (funext fun i => ?_)
  rw [hpt]
  exact (mfderiv_tangentCoordChange_of_chartChange (hGG.differentiable (by simp) z) hzt
    (by rw [extChartAt_prod]; exact hd₁.prodMap hd₂) hev
    (v i)).symm

/-- The forms read in two product charts differ by the change of charts through a local
diffeomorphism. -/
theorem formInChartB_prod_eq_pullback {q : ℕ}
    (hf : IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f) (η : P.PairForm q) {x₁ : P.M}
    {y : Q.M} {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hG : ContDiff ℝ ∞ G) {B : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hB : IsOpen B)
    (hval : ∀ b ∈ B ∩ range (𝓡∂ (n + 1)), b ∈ (extChartAt (𝓡∂ (n + 1)) x₁).target ∧
        G b ∈ (extChartAt (𝓡∂ (n + 1)) y).target ∧
        f ((extChartAt (𝓡∂ (n + 1)) y).symm (G b)) = (extChartAt (𝓡∂ (n + 1)) x₁).symm b)
    {z : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hz₁ : z.1 ∈ B ∩ range (𝓡∂ (n + 1))) (hz₂ : z.2 ∈ B ∩ range (𝓡∂ (n + 1))) :
    Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₁, x₁) η z =
      (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (y, y)
        (Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          (Prod.map f f) η) (Prod.map G G z)).compContinuousLinearMap
            (fderiv ℝ (Prod.map G G) z) :=
  formInChartB_prod_eq_pullback_of_mdifferentiableAt η hG hB hval hz₁ hz₂
    ((hf _).mdifferentiableAt (by simp)) ((hf _).mdifferentiableAt (by simp))

set_option synthInstance.maxHeartbeats 40000 in
/-- **Transport over an open part.**  If the pull-back to an open part of the piece on which the
map is a local diffeomorphism is smooth on its blown-up pairs, the form is smooth on the blown-up
pairs over the image of the part. -/
theorem isSmoothOnTwoPointsIn_image {q : ℕ} {η : P.PairForm q} {U : Set Q.M} (hU : IsOpen U)
    (hloc : ∀ y ∈ U, IsLocalDiffeomorphAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f y)
    (h : IsSmoothOnTwoPointsIn Q (U ×ˢ U) (Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map f f) η)) :
    IsSmoothOnTwoPointsIn P ((f '' U) ×ˢ (f '' U)) η := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  set D : P.M → Set (NearbyPair n) := regionDomain P ((f '' U) ×ˢ (f '' U))
  have hoff : Manifold.IsSmoothFormOn II (((f '' U) ×ˢ (f '' U)) ∩ {z | z.1 ≠ z.2}) η := by
    rintro ⟨u, v⟩ ⟨⟨⟨a, haU, ha⟩, ⟨b, hbU, hb⟩⟩, hne⟩
    dsimp only at ha hb hne
    subst ha hb
    have hab : a ≠ b := fun e => hne (congrArg f e)
    set ff := Prod.map f f
    set g₁ := (hloc a haU).localInverse
    set g₂ := (hloc b hbU).localInverse
    have hga : g₁ (f a) = a :=
      (hloc a haU).localInverse_left_inv (hloc a haU).localInverse_mem_target
    have hgb : g₂ (f b) = b :=
      (hloc b hbU).localInverse_left_inv (hloc b hbU).localInverse_mem_target
    have hsrc : g₁.source ×ˢ g₂.source ∈ 𝓝 (f a, f b) :=
      (g₁.open_source.prod g₂.open_source).mem_nhds
      ⟨(hloc a haU).localInverse_mem_source, (hloc b hbU).localInverse_mem_source⟩
    have hgs : ∀ᶠ x in 𝓝 (f a, f b), ContMDiffAt II II ∞ (Prod.map g₁ g₂) x :=
      eventually_of_mem hsrc fun x hx =>
        (g₁.contMDiffOn_toFun.contMDiffAt (g₁.open_source.mem_nhds hx.1)).prodMap'
          (g₂.contMDiffOn_toFun.contMDiffAt (g₂.open_source.mem_nhds hx.2))
    have hη : ∀ᶠ x in 𝓝 (f a, f b), Manifold.pullback II II (Prod.map g₁ g₂)
        (Manifold.pullback II II ff η) x = η x := by
      have hin : Prod.map g₁ g₂ ⁻¹' (U ×ˢ U) ∈ 𝓝 (f a, f b) :=
        (hgs.self_of_nhds.continuousAt).preimage_mem_nhds ((hU.prod hU).mem_nhds (by
          rw [Prod.map_apply, hga, hgb]
          exact ⟨haU, hbU⟩))
      filter_upwards [hsrc, hgs, hin] with x hx hd hxU
      have hid : ff ∘ Prod.map g₁ g₂ =ᶠ[𝓝 x] id :=
        eventually_of_mem ((g₁.open_source.prod g₂.open_source).mem_nhds hx) fun x' hx' =>
          Prod.ext ((hloc a haU).localInverse_right_inv hx'.1)
            ((hloc b hbU).localInverse_right_inv hx'.2)
      rw [← Manifold.pullback_comp_apply (f := Prod.map g₁ g₂) (g := ff)
        (((hloc _ hxU.1).mdifferentiableAt (by simp)).prodMap
          ((hloc _ hxU.2).mdifferentiableAt (by simp))) (hd.mdifferentiableAt (by simp))]
      have hx : (ff ∘ Prod.map g₁ g₂) x = x := hid.self_of_nhds
      ext v
      show η ((ff ∘ Prod.map g₁ g₂) x) (fun i => mfderiv II II (ff ∘ Prod.map g₁ g₂) x (v i)) =
        η x v
      rw [hid.mfderiv_eq, hx, mfderiv_id]
      rfl
    have hs := Manifold.contDiffWithinAt_formInChart_pullback (f := Prod.map g₁ g₂) hgs
      (η := Manifold.pullback II II ff η) (x := (f a, f b)) (by
        rw [Prod.map_apply, hga, hgb]
        exact h.1 (a, b) ⟨⟨haU, hbU⟩, hab⟩)
    refine hs.congr_of_eventuallyEq ?_ ?_
    · have := (continuousAt_extChartAt_symm (I := II) (f a, f b)).tendsto
      rw [extChartAt_to_inv] at this
      filter_upwards [(this.eventually hη).filter_mono nhdsWithin_le_nhds] with b hb
      exact congrArg (fun T => ContinuousAlternatingMap.compContinuousLinearMap T _) hb.symm
    · exact congrArg (fun T => ContinuousAlternatingMap.compContinuousLinearMap T _)
        (by rw [extChartAt_to_inv]; exact hη.self_of_nhds.symm)
  have hI : IsOpen (f '' U) := by
    have hh : IsLocalHomeomorphOn f U :=
      (show IsLocalDiffeomorphOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f U from
        fun x => hloc x.1 x.2).isLocalHomeomorphOn
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    rw [← hh.map_nhds_eq hx]
    exact image_mem_map (hU.mem_nhds hx)
  have hO : IsOpen ((f '' U) ×ˢ (f '' U)) := hI.prod hI
  refine ⟨hoff, fun x₁ => exists_extension_of_local x₁ (fun c₀ hc₀ => ?_) hO⟩
  by_cases h0 : c₀.2.1 * c₀.2.2.2.1 = 0
  swap
  · refine ⟨{c | c.2.1 * c.2.2.2.1 ≠ 0}, isOpen_ne_fun (by fun_prop) continuous_const, h0,
      nearbyReading P x₁ η, fun c hc => ?_, fun c _ _ _ => rfl⟩
    have hpt : nearbyPoints P x₁ c ∈ ((f '' U) ×ˢ (f '' U)) ∩ {z | z.1 ≠ z.2} :=
      ⟨hc.2.2, nearbyPoints_fst_ne_snd hc.2.1
        (lt_of_le_of_ne hc.2.1.1 (Ne.symm (left_ne_zero_of_mul hc.1)))
        (lt_of_le_of_ne hc.2.1.2.1 (Ne.symm (right_ne_zero_of_mul hc.1)))⟩
    have hz := Manifold.contDiffWithinAt_formInChart (I := II) (η := η) (x₁, x₁)
      (nearbyPairMap_mem_target hc.2.1)
      (hoff _ (by rw [extChartAt_prod_symm_nearbyPairMap]; exact hpt))
    exact Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffWithinAt
      ((hz.comp c contDiff_nearbyPairMap.contDiffWithinAt fun d hd =>
        extChartAt_target_subset_range _ (nearbyPairMap_mem_target hd.2.1)).prodMk
        (contDiff_nearbyPairMap.fderiv_right (by simp)).contDiffWithinAt)
  obtain ⟨hc, ⟨y, hyU, hy⟩, -⟩ := hc₀
  obtain ⟨G, B, hG, hB, haB, hGB, hval⟩ :=
    exists_chartChange_of_isLocalDiffeomorphAt hU hloc x₁ hc.2.2.2.2.2.2.1 hyU hy
  obtain ⟨R, V, hVo, hcV, hR, hmap, hUR⟩ := exists_halfSpaceLift hG hB hGB
    ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1⟩ haB h0
  obtain ⟨F, hF, hFe⟩ := h.2 y
  have hmem : ∀ c ∈ V ∩ D x₁, (nearbyPairMap c).1 ∈ B ∩ range (𝓡∂ (n + 1)) ∧
      (nearbyPairMap c).2 ∈ B ∩ range (𝓡∂ (n + 1)) ∧ R c ∈ regionDomain Q (U ×ˢ U) y ∧
      (0 < c.2.1 → 0 < c.2.2.2.1 → 0 < (R c).2.1 ∧ 0 < (R c).2.2.2.1) := by
    rintro c ⟨hcu, ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩, -⟩
    obtain ⟨hb, e⟩ := hmap c hcu
    obtain ⟨⟨s1, s2, s3, s4, s5, s6⟩, hpos⟩ := hUR c ⟨hcu, d1, d2, d3, d4, d5, d6⟩
    have m1 := And.intro hb.1 (extChartAt_target_subset_range x₁ d7)
    have m2 := And.intro hb.2 (extChartAt_target_subset_range x₁ d8)
    refine ⟨m1, m2, ⟨⟨s1, s2, s3, s4, s5, s6, ?_, ?_⟩, ?_⟩, hpos⟩
    · rw [e]; exact (hval _ m1).2.1
    · rw [e]; exact (hval _ m2).2.1
    · show nearbyPoints Q y (R c) ∈ U ×ˢ U
      rw [nearbyPoints, e]
      exact ⟨(hval _ m1).2.2.2, (hval _ m2).2.2.2⟩
  refine ⟨V, hVo, hcV, fun c => (F (R c)).compContinuousLinearMap (fderiv ℝ R c),
    Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      ((hF.comp hR.contDiffOn fun c hc' => (hmem c hc').2.2.1).prodMk
        (hR.fderiv_right (by simp)).contDiffOn), fun c hc' ht hr => ?_⟩
  obtain ⟨m1, m2, hRc, hpos⟩ := hmem c hc'
  obtain ⟨hr1, hr2⟩ := hpos ht hr
  have hGG : ContDiff ℝ ∞ (Prod.map G G) :=
    (hG.comp contDiff_fst).prodMk (hG.comp contDiff_snd)
  have hcomp : nearbyPairMap ∘ R =ᶠ[𝓝 c] Prod.map G G ∘ nearbyPairMap :=
    eventually_of_mem (hVo.mem_nhds hc'.1) fun d hd => (hmap d hd).2
  have hder := hcomp.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (contDiff_nearbyPairMap.differentiable (by simp) _)
      (hR.differentiable (by simp) c),
    fderiv_comp _ (hGG.differentiable (by simp) _)
      (contDiff_nearbyPairMap.differentiable (by simp) c)] at hder
  show (F (R c)).compContinuousLinearMap (fderiv ℝ R c) = _
  rw [hFe _ hRc hr1 hr2, nearbyReading, nearbyReading,
    formInChartB_prod_eq_pullback_of_mdifferentiableAt η hG hB
      (fun b hb => ⟨(hval b hb).1, (hval b hb).2.1, (hval b hb).2.2.1⟩) m1 m2
      ((hloc _ (hval _ m1).2.2.2).mdifferentiableAt (by simp))
      ((hloc _ (hval _ m2).2.2.2).mdifferentiableAt (by simp)),
    (hmap c hc'.1).2]
  ext v
  exact congrArg (Manifold.formInChartB II (y, y) (Manifold.pullback II II (Prod.map f f) η)
    (Prod.map G G (nearbyPairMap c))) (funext fun i => DFunLike.congr_fun hder (v i))

/-- **Transport.**  If the pull-back to the piece is smooth on its blown-up pairs, the form is
smooth on the blown-up pairs over the piece. -/
theorem isSmoothOnTwoPointsIn_range (hf : IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f)
    {q : ℕ} {η : P.PairForm q}
    (h : IsSmoothOnTwoPoints Q (Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map f f) η)) :
    IsSmoothOnTwoPointsIn P (range f ×ˢ range f) η := by
  rw [← image_univ]
  refine isSmoothOnTwoPointsIn_image isOpen_univ (fun y _ => hf y) ?_
  rw [univ_prod_univ]
  exact isSmoothOnTwoPointsIn_univ_iff.2 h

end QuantisationTheory.BVBFV.Union
