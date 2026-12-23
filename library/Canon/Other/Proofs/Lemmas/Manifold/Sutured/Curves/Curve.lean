import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.EdgeSurface
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Basic

/-!
# Curve systems on the edge of a piece

A curve system on the edge is a closed subset which near each of its points is a regular zero set
on the edge; the sutures that are not filled and the boundary of a sheet are such systems. On the
edge as a surface a curve system is locally a coordinate axis, and two systems that cross are
locally both axes, so their crossings are finite.

## Main definitions

* `Canon.Sutured.Piece.IsCurve`, `Canon.Sutured.Piece.Crosses`

## Main results

* `Canon.Sutured.Piece.IsCurve.exists_chart_axis`, `Canon.Sutured.Piece.Crosses.exists_chart_axes`
* `Canon.Sutured.Piece.isCurve_sutures_diff_filled`, `Canon.Sutured.Piece.isCurve_rim`,
  `Canon.Sutured.Piece.isCurve_zeros`
* `Canon.Sutured.Piece.finite_inter`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- A pair of numbers as a point of the plane, the first on the second axis. -/
private def toPlane : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1)

private theorem toPlane_one (p : ℝ × ℝ) : toPlane p 1 = p.1 := by simp [toPlane]

private theorem toPlane_zero (p : ℝ × ℝ) : toPlane p 0 = p.2 := by simp [toPlane]

private theorem surjective_toPlane : Surjective toPlane := fun v =>
  ⟨(v 1, v 0), by ext i; fin_cases i <;> simp [toPlane_one, toPlane_zero]⟩

/-- The order of the last two functions does not matter. -/
private theorem surjective_mfderiv_swap {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h q p : N → ℝ} {x : N}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q)
    (hp : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ p)
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (h y, q y, p y)) x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (h y, p y, q y)) x) := by
  let σ : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)
  have hd := σ.hasFDerivAt.hasMFDerivAt.comp x
    (((hh.prodMk_space (hq.prodMk_space hp)) x).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [show (fun y => (h y, p y, q y)) = σ ∘ fun y => (h y, q y, p y) from rfl, hd.mfderiv]
  exact σ.surjective.comp hs

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Z]
  [IsManifold (𝓡 2) ∞ Z]

/-- Two functions on a surface that vanish at a point where their differential is onto are
coordinates about it. -/
theorem exists_chart_axes_of_surjective {g : Z → ℝ × ℝ}
    (hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ g) {z : Z} (hz : g z = 0)
    (hs : Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) g z)) {U : Set Z} (hU : IsOpen U) (hzU : z ∈ U) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Z, z ∈ e.source ∧ e.source ⊆ U ∧ e z = 0 ∧
      ∀ w ∈ e.source, e w 1 = (g w).1 ∧ e w 0 = (g w).2 := by
  have hd : HasMFDerivAt (𝓡 2) (𝓡 2) (toPlane ∘ g) z
      (toPlane.comp (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) g z)) :=
    toPlane.hasFDerivAt.hasMFDerivAt.comp z ((hg z).mdifferentiableAt (by simp)).hasMFDerivAt
  obtain ⟨e, he, hze, heU, hef⟩ := exists_chart_eqOn hU
    ((toPlane.contMDiff.comp hg).contMDiffOn (s := U)) hzU
    (by rw [hd.mfderiv]; exact surjective_toPlane.comp hs)
  refine ⟨e, he, hze, heU, by rw [hef hze, comp_apply, hz, map_zero], fun w hw => ?_⟩
  rw [hef hw]
  exact ⟨toPlane_one _, toPlane_zero _⟩

/-- A function on a surface that vanishes at a point where it is regular is a coordinate about
it. -/
theorem exists_chart_axis_of_surjective {r : Z → ℝ}
    (hr : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ r) {z : Z} (hz : r z = 0)
    (hs : Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) r z)) {U : Set Z} (hU : IsOpen U) (hzU : z ∈ U) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Z, z ∈ e.source ∧ e.source ⊆ U ∧ e z = 0 ∧
      ∀ w ∈ e.source, e w 1 = r w := by
  set c := chartAt (EuclideanSpace ℝ (Fin 2)) z
  have hzc : z ∈ c.source := mem_chart_source _ z
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡 2) 𝓘(ℝ, ℝ) r z
  let C : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 2) (𝓡 2) c z
  obtain ⟨k, hk, hk0⟩ : ∃ k, D k = 0 ∧ k ≠ 0 := by
    by_contra! h
    have := LinearMap.finrank_le_finrank_of_injective (f := D.toLinearMap)
      ((injective_iff_map_eq_zero _).2 h)
    simp at this
  obtain ⟨i, hi⟩ : ∃ i, C k i ≠ 0 := by
    by_contra! h
    exact hk0 ((mdifferentiable_chart (I := 𝓡 2) z).mfderiv_injective hzc
      ((show C k = 0 from PiLp.ext h).trans (map_zero C).symm))
  let π : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
  let g : Z → ℝ × ℝ := fun w => (r w, π (c w) - π (c z))
  have hπ : HasFDerivAt (fun v => π v - π (c z)) π (c z) := π.hasFDerivAt.sub_const _
  have hcd := ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas
    (I := 𝓡 2) (n := ∞) z) hzc).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := hπ.hasMFDerivAt.comp z hcd
  have h1 := ((hr z).mdifferentiableAt (by simp)).hasMFDerivAt
  have hg : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) g z (D.prod (π.comp C)) :=
    ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
  have hgs : Surjective (D.prod (π.comp C)) := fun p => by
    obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin 2), D u = p.1 := hs p.1
    refine ⟨u + ((p.2 - C u i) / C k i) • k, Prod.ext ?_ ?_⟩
    · show D (u + _ • k) = p.1
      rw [map_add, map_smul, hk, smul_zero, add_zero, hu]
    · show π (C (u + _ • k)) = p.2
      rw [map_add, map_smul, map_add, map_smul, smul_eq_mul]
      show C u i + (p.2 - C u i) / C k i * C k i = p.2
      rw [div_mul_cancel₀ _ hi, add_sub_cancel]
  have hgo : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ g c.source :=
    hr.contMDiffOn.prodMk_space
      ((π.contDiff.sub contDiff_const).contMDiff.comp_contMDiffOn
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓡 2) z)))
  have hd := toPlane.hasFDerivAt.hasMFDerivAt.comp z hg
  obtain ⟨e, he, hze, heU, hef⟩ := exists_chart_eqOn (hU.inter c.open_source)
    ((toPlane.contMDiff.comp_contMDiffOn hgo).mono inter_subset_right) ⟨hzU, hzc⟩
    (by rw [hd.mfderiv]; exact surjective_toPlane.comp hgs)
  refine ⟨e, he, hze, fun w hw => (heU hw).1, ?_, fun w hw => ?_⟩
  · rw [hef hze, comp_apply, show g z = 0 from Prod.ext hz (sub_self _), map_zero]
  · rw [hef hw]
    exact toPlane_one _

namespace Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable (P : Piece N)

/-- A closed curve system on the edge: near each of its points a regular zero set there. -/
structure IsCurve (A : Set N) : Prop where
  subset_edge : A ⊆ P.edge
  isClosed : IsClosed A
  regular : ∀ x ∈ A, ∃ (q : N → ℝ) (W : Set N), IsOpen W ∧ x ∈ W ∧
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q ∧ A ∩ W = P.edge ∩ W ∩ q ⁻¹' {0} ∧
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, q y)) x)

/-- Two curve systems cross transversally. -/
def Crosses (A B : Set N) : Prop :=
  ∀ x ∈ A ∩ B, ∃ (q p : N → ℝ) (W : Set N), IsOpen W ∧ x ∈ W ∧
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ p ∧
    A ∩ W = P.edge ∩ W ∩ q ⁻¹' {0} ∧ B ∩ W = P.edge ∩ W ∩ p ⁻¹' {0} ∧
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, q y, p y)) x)

variable {P} {A B : Set N}

/-- A point of a curve has nearby on it only points of its component. -/
theorem IsCurve.exists_nhds_subset_component [IsManifold (𝓡 3) ∞ N] (hA : P.IsCurve A) {x : N}
    (hx : x ∈ A) : ∃ O, IsOpen O ∧ x ∈ O ∧ A ∩ O ⊆ connectedComponentIn A x := by
  obtain ⟨_, hι⟩ := exists_isSurfaceIn_zeros P.isCompactSide.contMDiff P.isCompactSide.regular
  have := hι.isManifold
  obtain ⟨q, W, hW, hxW, hq, hAW, hs⟩ := hA.regular x hx
  have hqι := hq.comp hι.contMDiff
  obtain ⟨e, -, hze, heU, he0, he⟩ := exists_chart_axis_of_surjective hqι
    (z := ⟨x, hA.subset_edge hx⟩) ((hAW.le ⟨hx, hxW⟩).2 : q x = 0)
    ((hι.surjective_mfderiv_comp_iff
      ((P.isCompactSide.contMDiff x).mdifferentiableAt (by simp)) (fun w => w.2)
      (P.isCompactSide.regular x (hA.subset_edge hx)) ((hq x).mdifferentiableAt (by simp))).2 hs)
    (hW.preimage continuous_subtype_val) hxW
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.open_target (e ⟨x, hA.subset_edge hx⟩)
    (e.map_source hze)
  rw [he0] at hball
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1
    (e.isOpen_inter_preimage (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (ε := r)))
  have hmem : ∀ w : {y // P.height y = 0}, w.1 ∈ O ↔ w ∈ e.source ∧ e w ∈ ball 0 r := fun w => by
    rw [← mem_preimage (f := Subtype.val), hOe]
    exact Iff.rfl
  refine ⟨O ∩ W, hO.inter hW, ⟨?_, hxW⟩, ?_⟩
  · exact (hmem ⟨x, hA.subset_edge hx⟩).2 ⟨hze, by rw [he0]; exact mem_ball_self hr⟩
  set S : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 r ∩ {v | v 1 = 0}
  have hS : IsPreconnected S := by
    refine ((convex_ball 0 r).inter ?_).isPreconnected
    exact convex_hyperplane (f := fun v : EuclideanSpace ℝ (Fin 2) => v 1)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
  have himage : (fun v => (e.symm v : N)) '' S ⊆ A := by
    rintro _ ⟨v, hv, rfl⟩
    have hve := e.map_target (hball hv.1)
    refine ((hAW.ge ⟨⟨(e.symm v).2, heU hve⟩, ?_⟩).1)
    show q _ = 0
    rw [show q (e.symm v : N) = e (e.symm v) 1 from (he _ hve).symm, e.right_inv (hball hv.1)]
    exact hv.2
  have hcomp := (hS.image (fun v => (e.symm v : N)) (continuous_subtype_val.comp_continuousOn
    (e.continuousOn_symm.mono fun v hv => hball hv.1))).subset_connectedComponentIn
      (show x ∈ _ from ⟨0, ⟨mem_ball_self hr, rfl⟩, by
        show (e.symm 0 : N) = x
        rw [← he0, e.left_inv hze]⟩) himage
  rintro y ⟨hy, hyO, hyW⟩
  obtain ⟨hye, hyb⟩ := (hmem ⟨y, hA.subset_edge hy⟩).1 hyO
  refine hcomp ⟨_, ⟨hyb, ?_⟩, congrArg Subtype.val (e.left_inv hye)⟩
  show e ⟨y, hA.subset_edge hy⟩ 1 = 0
  rw [he _ hye]
  exact (hAW.le ⟨hy, hyW⟩).2

variable {ι : Z → N}

/-- On the edge as a surface a curve system is locally a coordinate axis. -/
theorem IsCurve.exists_chart_axis (hA : P.IsCurve A) (hι : IsSurfaceIn ι)
    (hι0 : ∀ w, P.height (ι w) = 0) {z : Z} (hz : ι z ∈ A) {U : Set Z} (hU : IsOpen U)
    (hzU : z ∈ U) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Z, z ∈ e.source ∧ e.source ⊆ U ∧ e z = 0 ∧
      ∀ w ∈ e.source, ι w ∈ A ↔ e w 1 = 0 := by
  obtain ⟨q, W, hW, hxW, hq, hAW, hs⟩ := hA.regular (ι z) hz
  obtain ⟨e, he, hze, heU, he0, hef⟩ := exists_chart_axis_of_surjective (hq.comp hι.contMDiff)
    ((hAW.le ⟨hz, hxW⟩).2 : q (ι z) = 0)
    ((hι.surjective_mfderiv_comp_iff
      ((P.isCompactSide.contMDiff _).mdifferentiableAt (by simp)) hι0
      (P.isCompactSide.regular _ (hι0 z)) ((hq _).mdifferentiableAt (by simp))).2 hs)
    (hU.inter (hW.preimage hι.contMDiff.continuous)) ⟨hzU, hxW⟩
  refine ⟨e, he, hze, fun w hw => (heU hw).1, he0, fun w hw => ?_⟩
  rw [hef w hw]
  exact ⟨fun h => (hAW.le ⟨h, (heU hw).2⟩).2, fun h => (hAW.ge ⟨⟨hι0 w, (heU hw).2⟩, h⟩).1⟩

/-- Where two curve systems cross they are locally the two axes. -/
theorem Crosses.exists_chart_axes (hAB : P.Crosses A B) (hι : IsSurfaceIn ι)
    (hι0 : ∀ w, P.height (ι w) = 0) {z : Z} (hzA : ι z ∈ A) (hzB : ι z ∈ B) {U : Set Z}
    (hU : IsOpen U) (hzU : z ∈ U) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Z, z ∈ e.source ∧ e.source ⊆ U ∧ e z = 0 ∧
      ∀ w ∈ e.source, (ι w ∈ A ↔ e w 1 = 0) ∧ (ι w ∈ B ↔ e w 0 = 0) := by
  obtain ⟨q, p, W, hW, hxW, hq, hp, hAW, hBW, hs⟩ := hAB (ι z) ⟨hzA, hzB⟩
  have hqp : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ fun y => (q y, p y) := hq.prodMk_space hp
  obtain ⟨e, he, hze, heU, he0, hef⟩ := exists_chart_axes_of_surjective (hqp.comp hι.contMDiff)
    (Prod.ext (hAW.le ⟨hzA, hxW⟩).2 (hBW.le ⟨hzB, hxW⟩).2 : ((q (ι z), p (ι z)) : ℝ × ℝ) = 0)
    ((hι.surjective_mfderiv_comp_iff
      ((P.isCompactSide.contMDiff _).mdifferentiableAt (by simp)) hι0
      (P.isCompactSide.regular _ (hι0 z)) ((hqp _).mdifferentiableAt (by simp))).2 hs)
    (hU.inter (hW.preimage hι.contMDiff.continuous)) ⟨hzU, hxW⟩
  refine ⟨e, he, hze, fun w hw => (heU hw).1, he0, fun w hw => ?_⟩
  rw [(hef w hw).1, (hef w hw).2]
  exact ⟨⟨fun h => (hAW.le ⟨h, (heU hw).2⟩).2, fun h => (hAW.ge ⟨⟨hι0 w, (heU hw).2⟩, h⟩).1⟩,
    ⟨fun h => (hBW.le ⟨h, (heU hw).2⟩).2, fun h => (hBW.ge ⟨⟨hι0 w, (heU hw).2⟩, h⟩).1⟩⟩

/-- Crossings of transversal systems are finite. -/
theorem finite_inter [IsManifold (𝓡 3) ∞ N] (hA : P.IsCurve A) (hB : P.IsCurve B)
    (hAB : P.Crosses A B) :
    (A ∩ B).Finite := by
  obtain ⟨_, hι⟩ := exists_isSurfaceIn_zeros P.isCompactSide.contMDiff P.isCompactSide.regular
  have := hι.isManifold
  have hiso : ∀ x ∈ A ∩ B, ∃ O, IsOpen O ∧ x ∈ O ∧ A ∩ B ∩ O ⊆ {x} := fun x hx => by
    obtain ⟨e, -, hze, -, he0, he⟩ := hAB.exists_chart_axes hι (fun w => w.2)
      (z := ⟨x, hA.subset_edge hx.1⟩) hx.1 hx.2 isOpen_univ (mem_univ _)
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 e.open_source
    refine ⟨O, hO, hOe.ge hze, fun y hy => ?_⟩
    have hye : (⟨y, hA.subset_edge hy.1.1⟩ : {y // P.height y = 0}) ∈ e.source := hOe.le hy.2
    refine congrArg Subtype.val (e.injOn hye hze ?_)
    rw [he0]
    ext i
    fin_cases i
    exacts [(he _ hye).2.1 hy.1.2, (he _ hye).1.1 hy.1.1]
  choose! O hO hxO hOs using hiso
  obtain ⟨s, hsAB, hs⟩ := (P.isCompact_edge.of_isClosed_subset (hA.isClosed.inter hB.isClosed)
    (inter_subset_left.trans hA.subset_edge)).elim_nhds_subcover O
      fun x hx => (hO x hx).mem_nhds (hxO x hx)
  refine s.finite_toSet.subset fun y hy => ?_
  obtain ⟨x, hxs, hyO⟩ := mem_iUnion₂.1 (hs hy)
  exact (hOs x (hsAB x hxs) ⟨hy, hyO⟩ : y = x) ▸ hxs

variable (P)

/-- A regular zero set on the edge is a curve system. -/
theorem isCurve_zeros {p : N → ℝ} (hp : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ p)
    (hpr : ∀ x ∈ P.edge, p x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, p y)) x)) :
    P.IsCurve (P.edge ∩ p ⁻¹' {0}) where
  subset_edge := inter_subset_left
  isClosed := (isClosed_eq P.continuous_height continuous_const).inter
    (isClosed_singleton.preimage hp.continuous)
  regular x hx := ⟨p, univ, isOpen_univ, mem_univ x, hp, by simp, hpr x hx.1 hx.2⟩

/-- All sutures are a curve system. -/
theorem isCurve_sutures : P.IsCurve P.sutures :=
  P.isCurve_zeros P.contMDiff_sign fun x hx h0 =>
    P.transverse x hx (by simp [show P.sign x = 0 from h0])

/-- The filled sutures are closed. -/
theorem isClosed_filled [IsManifold (𝓡 3) ∞ N] : IsClosed P.filled := by
  refine isClosed_of_closure_subset fun x hx => ?_
  have hxs : x ∈ P.sutures := closure_minimal P.filled_subset P.isCurve_sutures.isClosed hx
  obtain ⟨O, hO, hxO, hOc⟩ := P.isCurve_sutures.exists_nhds_subset_component hxs
  obtain ⟨y, hyO, hy⟩ := mem_closure_iff.1 hx O hO hxO
  have hyx := hOc ⟨P.filled_subset hy, hyO⟩
  refine P.filled_components y hy ?_
  show x ∈ connectedComponentIn P.sutures y
  rw [← connectedComponentIn_eq hyx]
  exact mem_connectedComponentIn hxs

/-- The sutures that are not filled are a curve system. -/
theorem isCurve_sutures_diff_filled [IsManifold (𝓡 3) ∞ N] : P.IsCurve (P.sutures \ P.filled) where
  subset_edge x hx := hx.1.1
  isClosed := by
    refine isClosed_of_closure_subset fun x hx => ?_
    have hxs : x ∈ P.sutures :=
      closure_minimal sdiff_subset P.isCurve_sutures.isClosed hx
    refine ⟨hxs, fun hxf => ?_⟩
    obtain ⟨O, hO, hxO, hOc⟩ := P.isCurve_sutures.exists_nhds_subset_component hxs
    obtain ⟨y, hyO, hy⟩ := mem_closure_iff.1 hx O hO hxO
    exact hy.2 (P.filled_components x hxf (hOc ⟨hy.1, hyO⟩))
  regular x hx := by
    refine ⟨P.sign, P.filledᶜ, P.isClosed_filled.isOpen_compl, hx.2, P.contMDiff_sign, ?_,
      P.transverse x hx.1.1 (by simp [hx.1.2])⟩
    ext y
    exact ⟨fun h => ⟨⟨h.1.1.1, h.2⟩, h.1.1.2⟩, fun h => ⟨⟨⟨h.1.1, h.2⟩, h.1.2⟩, h.1.2⟩⟩

variable {P}

/-- The boundary of a sheet is a curve system off the filled sutures, crossing the others. -/
theorem isCurve_rim [IsManifold (𝓡 3) ∞ N] {φ : N → ℂ} (hφ : P.IsSheet φ) :
    P.IsCurve (P.rim φ) ∧ Disjoint (P.rim φ) P.filled ∧
      P.Crosses (P.rim φ) (P.sutures \ P.filled) := by
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff
  have hRo : IsOpen {y | 0 < (φ y).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)
  have hrim : ∀ y, 0 < (φ y).re → (y ∈ P.rim φ ↔ P.height y = 0 ∧ (φ y).im = 0) := fun y hy => by
    refine ⟨fun h => ⟨h.1, by rw [h.2]; rfl⟩, fun h => ⟨h.1, Complex.ext ?_ h.2⟩⟩
    have hn := hφ.norm_eq_one y h.1.ge
    rw [show φ y = ((φ y).re : ℂ) from Complex.ext rfl h.2, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hy] at hn
    exact hn
  have hre : ∀ x ∈ P.rim φ, 0 < (φ x).re := fun x hx => by rw [hx.2]; simp
  refine ⟨⟨fun x hx => hx.1, (isClosed_eq P.continuous_height continuous_const).inter
      (isClosed_eq hφ.contMDiff.continuous continuous_const), fun x hx =>
      ⟨fun y => (φ y).im, _, hRo, hre x hx, him, ?_, hφ.transverse x hx.1 hx.2⟩⟩,
    disjoint_left.2 fun x hx hf => hφ.ne_one_of_filled x hf hx.2, fun x hx => ?_⟩
  · ext y
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, ((hrim y h.2).1 h.1).2⟩,
      fun h => ⟨(hrim y h.1.2).2 ⟨h.1.1, h.2⟩, h.1.2⟩⟩
  refine ⟨fun y => (φ y).im, P.sign, {y | 0 < (φ y).re} ∩ P.filledᶜ,
    hRo.inter P.isClosed_filled.isOpen_compl, ⟨hre x hx.1, hx.2.2⟩, him, P.contMDiff_sign,
    ?_, ?_, ?_⟩
  · ext y
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, ((hrim y h.2.1).1 h.1).2⟩,
      fun h => ⟨(hrim y h.1.2.1).2 ⟨h.1.1, h.2⟩, h.1.2⟩⟩
  · ext y
    exact ⟨fun h => ⟨⟨h.1.1.1, h.2⟩, h.1.1.2⟩, fun h => ⟨⟨⟨h.1.1, h.2⟩, h.1.2.2⟩, h.1.2⟩⟩
  exact surjective_mfderiv_swap P.isCompactSide.contMDiff P.contMDiff_sign him
    (hφ.transverse_sutures x hx.1.1 hx.2.1.2 hx.1.2)

end Piece

end Canon.Sutured

end
