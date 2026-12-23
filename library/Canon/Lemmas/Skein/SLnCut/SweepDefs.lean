import Canon.Lemmas.Skein.SLnCut.LiftsTransverseDefs
import Canon.Lemmas.Skein.SLnCut.WallSegment
import Canon.Lemmas.Skein.Fibred.AmbientPush
import Canon.Lemmas.Skein.Wall.WallChartChange
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Pushes of a window at a wall

A position of a web transverse to `A` is one which becomes a transverse drawing after the framing
is turned: no end is over `A`, the crossings are transversal and their heights differ.  A window
is a wall chart with a damping function equal to `1` near the wall points of a compact set `K`.
The push by `(w, ε)` moves a point `(x, y, h)` of the window to `(x + w, y, h + ε y)`; for small
parameters the points of `K` that it puts over the wall lie in the window.

## Main definitions

* `Skein.IsTransversePosition A c e`.
* `Skein.SLnCut.wallPush ψ χ a`, `Skein.SLnCut.IsSweepWindow`.

## Main results

* `Skein.SLnCut.IsSweepWindow.eventually_fst_mem_iff`: the pushed crossings.
* `Skein.SLnCut.IsSweepWindow.exists_pos_forall_diffeomorph_family`: pushes are diffeotopies.
* `Skein.SLnCut.exists_isSweepWindow`: windows for compact sets at a seam.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein

section Position

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {nC nE : ℕ}

/-- The circles `c` and edges `e` are in transverse position to `A`: no end is over `A`, every
crossing is transversal, and two points over one component of `A` at one height are equal. -/
structure IsTransversePosition (A : Set S)
    (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) : Prop where
  /-- No end is over `A`. -/
  end_notMem : ∀ x, (endFrame e x).proj.1 ∉ A
  /-- Circles cross transversally. -/
  circle : ∀ i t, (c i t).proj.1 ∈ A → IsTransverseAtB I A (fun t => (c i t).proj.1) t
  /-- Edges cross transversally. -/
  edge : ∀ j, ∀ t ∈ Ioo (0 : ℝ) 1, (e j t).proj.1 ∈ A →
    IsTransverseAtB I A (fun t => (e j t).proj.1) t
  /-- The crossings over one component of `A` have different heights. -/
  heights : ∀ p ∈ Sigma.fst '' webFrames c e, ∀ q ∈ Sigma.fst '' webFrames c e, p.1 ∈ A → q.1 ∈ A →
    connectedComponentIn A p.1 = connectedComponentIn A q.1 → p.2 = q.2 → p = q

omit [IsManifold I ∞ S] in
/-- A transverse drawing is in transverse position. -/
theorem IsTransverseDrawing.isTransversePosition {A : Set S}
    {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} (h : IsTransverseDrawing A c e) :
    IsTransversePosition A c e :=
  ⟨h.end_notMem, fun i t ht => (h.circle i t ht).1, fun j t ht hA => (h.edge j t ht hA).1,
    h.heights⟩

end Position

namespace SLnCut

open KRel Fibred

/-- The displacement of the push by `(w, ε)`: `χ` times `(w, 0, ε y)`. -/
def pushDisp (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (z : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  χ z.2 • (z.1.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
    (z.1.2 * z.2 1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]

/-- The push by `a = (w, ε)` of a window: in the chart `ψ`, damped by `χ`, the point `(x, y, h)`
moves to `(x + w, y, h + ε y)`. -/
def wallPush (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ) (χ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (a : ℝ × ℝ) : S × ℝ → S × ℝ :=
  implant ψ fun q => q + pushDisp χ (a, q)

/-- A window at the wall `A` around the compact set `K`: a wall chart and a damping function of
compact support, equal to `1` on an open set of the chart which contains the points of `K` over
the wall. -/
structure IsSweepWindow (o : Manifold.Orientation I S) (A : Set S)
    (e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ) (χ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin 3))) (K : Set (S × ℝ)) : Prop where
  /-- The chart. -/
  isWallChart : IsWallChart o A e ψ
  /-- The damping is smooth. -/
  contDiff : ContDiff ℝ ∞ χ
  /-- The damping has compact support. -/
  hasCompactSupport : HasCompactSupport χ
  /-- The window is open. -/
  isOpen : IsOpen U
  /-- The damping is `1` in the window. -/
  eq_one : ∀ q ∈ U, χ q = 1
  /-- The set is compact. -/
  isCompact : IsCompact K
  /-- The wall points of the set are in the window. -/
  mem_image : ∀ p ∈ K, p.1 ∈ A → p ∈ ψ '' U
  /-- The wall is closed. -/
  isClosed_wall : IsClosed A

variable {o : Manifold.Orientation I S} {A : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {χ : EuclideanSpace ℝ (Fin 3) → ℝ}
  {U : Set (EuclideanSpace ℝ (Fin 3))} {K : Set (S × ℝ)}

/-- The displacement of a push is smooth. -/
theorem contDiff_pushDisp (hχ : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (pushDisp χ) :=
  (hχ.comp contDiff_snd).smul (((contDiff_fst.comp contDiff_fst).smul contDiff_const).add
    (((contDiff_snd.comp contDiff_fst).mul
      ((contDiff_piLp_apply (p := 2) (i := (1 : Fin 3))).comp contDiff_snd)).smul contDiff_const))

/-- Off the support of the damping nothing is displaced. -/
theorem pushDisp_of_notMem_tsupport (a : ℝ × ℝ) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∉ tsupport χ) : pushDisp χ (a, q) = 0 := by
  simp [pushDisp, image_eq_zero_of_notMem_tsupport hq]

/-- The push by zero displaces nothing. -/
theorem pushDisp_zero (q : EuclideanSpace ℝ (Fin 3)) : pushDisp χ (0, q) = 0 := by
  simp [pushDisp]

namespace IsSweepWindow

variable (hw : IsSweepWindow o A e ψ χ U K)
include hw

/-- A smaller compact set has the same window. -/
theorem mono {K' : Set (S × ℝ)} (hK : _root_.IsCompact K') (h : K' ⊆ K) :
    IsSweepWindow o A e ψ χ U K' :=
  ⟨hw.isWallChart, hw.contDiff, hw.hasCompactSupport, hw.isOpen, hw.eq_one, hK,
    fun p hp => hw.mem_image p (h hp), hw.isClosed_wall⟩

/-- The push by zero is the identity. -/
theorem wallPush_zero (x : S × ℝ) : wallPush ψ χ 0 x = x := by
  by_cases hr : x ∈ range ψ
  · obtain ⟨q, rfl⟩ := hr
    rw [wallPush, hw.isWallChart.isFibreChart.implant_apply, pushDisp_zero, add_zero]
  · simp [wallPush, implant, hr]

/-- In the window the push is the affine map. -/
theorem wallPush_apply (a : ℝ × ℝ) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ U) :
    wallPush ψ χ a (ψ q) = ψ (q + (a.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (a.2 * q 1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) := by
  rw [wallPush, hw.isWallChart.isFibreChart.implant_apply, pushDisp, hw.eq_one q hq, one_smul]

/-- The pushes are jointly continuous. -/
theorem continuous_wallPush [T2Space S] :
    Continuous fun z : (ℝ × ℝ) × S × ℝ => wallPush ψ χ z.1 z.2 :=
  (hw.isWallChart.isFibreChart.contMDiff_implant
    (Φ := fun a q => q + pushDisp χ (a, q)) (contDiff_snd.add (contDiff_pushDisp hw.contDiff))
    hw.hasCompactSupport.isCompact
    fun a q hq => by rw [pushDisp_of_notMem_tsupport a hq, add_zero]).continuous

/-- **The pushed crossings.**  For small parameters a point of `K` is pushed over the wall exactly
when it is the point `q` of the window with `q₀ + w = 0`. -/
theorem eventually_fst_mem_iff [T2Space S] :
    ∀ᶠ a : ℝ × ℝ in 𝓝 0, ∀ p ∈ K, (wallPush ψ χ a p).1 ∈ A ↔
      ∃ q ∈ U, ψ q = p ∧ q 0 + a.1 = 0 := by
  have hF := hw.isWallChart.isFibreChart
  have hopen : IsOpen (ψ '' U) := by
    have hU : ψ '' U = range ψ ∩ fibreInv ψ ⁻¹' U := by
      ext x
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨mem_range_self q, by rw [mem_preimage, hF.fibreInv_apply]; exact hq⟩
      · rintro ⟨⟨q, rfl⟩, hq⟩
        rw [mem_preimage, hF.fibreInv_apply] at hq
        exact ⟨q, hq, rfl⟩
    rw [hU]
    exact ContinuousOn.isOpen_inter_preimage
      (fun x hx => (hF.contMDiffAt_fibreInv hx).continuousAt.continuousWithinAt) hF.isOpen_range
      hw.isOpen
  have hout : ∀ᶠ a : ℝ × ℝ in 𝓝 0, ∀ p ∈ K \ ψ '' U, (wallPush ψ χ a p).1 ∉ A := by
    refine (hw.isCompact.diff hopen).eventually_forall_of_forall_eventually fun p hp => ?_
    have h0 : (wallPush ψ χ 0 p).1 ∈ Aᶜ := by
      rw [hw.wallPush_zero]
      exact fun hA => hp.2 (hw.mem_image p hp.1 hA)
    exact ((continuous_fst.comp hw.continuous_wallPush).continuousAt (x := (0,
        p))).preimage_mem_nhds
      (hw.isClosed_wall.isOpen_compl.mem_nhds h0)
  filter_upwards [hout] with a ha p hp
  constructor
  · intro hA
    obtain ⟨q, hq, rfl⟩ : p ∈ ψ '' U := by_contra fun h => ha p ⟨hp, h⟩ hA
    refine ⟨q, hq, rfl, ?_⟩
    rw [hw.wallPush_apply a hq, hw.isWallChart.mem_wall_iff _ (hF.proj_mem_source _),
      hF.chart_proj] at hA
    simpa using hA
  · rintro ⟨q, hq, rfl, h0⟩
    rw [hw.wallPush_apply a hq, hw.isWallChart.mem_wall_iff _ (hF.proj_mem_source _), hF.chart_proj]
    simpa using h0

/-- **Pushes are diffeotopies.**  A push with small parameters is the end of a smooth family of
diffeomorphisms, made of pushes, which starts at the identity and fixes the points over the
boundary. -/
theorem exists_pos_forall_diffeomorph_family [T2Space S] :
    ∃ r > 0, ∀ a : ℝ × ℝ, ‖a‖ < r →
      ∃ φ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
        ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
          (fun q : ℝ × S × ℝ => φ q.1 q.2) ∧
        (∀ v x, φ v x = wallPush ψ χ (Real.smoothTransition v • a) x) ∧
        ∀ v x, x.1 ∈ I.boundary S → φ v x = x := by
  have hF := hw.isWallChart.isFibreChart
  obtain ⟨r, hr, h⟩ := hF.exists_pos_forall_diffeomorph_family (contDiff_pushDisp hw.contDiff)
    hw.hasCompactSupport.isCompact (fun a _ hq => pushDisp_of_notMem_tsupport a hq) pushDisp_zero
  refine ⟨r, hr, fun a ha => ?_⟩
  obtain ⟨φ, hφ, hφq, hφo⟩ := h a ha
  have hnot : ∀ v x, x ∉ range ψ → φ v x = x := fun v x hx =>
    hφo v x fun hx' => hx (image_subset_range _ _ hx')
  refine ⟨φ, hφ, fun v x => ?_, fun v x hx => hnot v x ?_⟩
  · by_cases hr : x ∈ range ψ
    · obtain ⟨q, rfl⟩ := hr
      rw [hφq, wallPush, hF.implant_apply]
    · rw [hnot v x hr]
      simp [wallPush, implant, hr]
  · rintro ⟨q, rfl⟩
    have h1 := hF.isInteriorPoint q
    have h2 : I.IsInteriorPoint (ψ q).1 := by
      have h3 : ψ q ∈ (I.prod 𝓘(ℝ, ℝ)).interior (S × ℝ) := h1
      rw [ModelWithCorners.interior_prod] at h3
      exact h3.1
    exact Set.disjoint_left.1 (I.disjoint_interior_boundary (M := S)) h2 hx

end IsSweepWindow

end SLnCut

namespace SLnCut

universe u

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {a b : Set S₀} {pr : S₀ → S}

open KRel Fibred in
/-- **Windows exist.**  Every compact set of the thickened glued surface has a window at the
seam. -/
theorem exists_isSweepWindow (h : Surface.IsEdgeGluing o₀ o a b pr) {K : Set (S × ℝ)}
    (hK : IsCompact K) : ∃ e ψ χ U, IsSweepWindow o (pr '' a) e ψ χ U K := by
  have := h.t2Space
  obtain ⟨e, ψ, hψ, hsrc⟩ := h.exists_isWallChart_subset_source (hK.image continuous_fst)
  have hF := hψ.isFibreChart
  set L : Set (S × ℝ) := K ∩ Prod.fst ⁻¹' (pr '' a)
  have hL : IsCompact L := hK.inter_right (h.isClosed_image.preimage continuous_fst)
  have hLr : ∀ p ∈ L, p ∈ range ψ := fun p hp =>
    hψ.mem_range_iff.2 (hsrc ⟨mem_image_of_mem _ hp.1, hp.2⟩)
  obtain ⟨M, hM⟩ := (hL.image_of_continuousOn fun p hp =>
    (hF.contMDiffAt_fibreInv (hLr p hp)).continuousAt.continuousWithinAt).isBounded.exists_norm_le
  let β : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨|M| + 1, |M| + 2, by positivity,
    by linarith⟩
  refine ⟨e, ψ, β, Metric.ball 0 (|M| + 1), hψ, β.contDiff, β.hasCompactSupport,
    Metric.isOpen_ball, fun q hq => β.one_of_mem_closedBall (Metric.ball_subset_closedBall hq), hK,
    fun p hp hpA => ⟨fibreInv ψ p, ?_, hF.apply_fibreInv (hLr p ⟨hp, hpA⟩)⟩, h.isClosed_image⟩
  rw [Metric.mem_ball, dist_zero_right]
  linarith [hM _ ⟨p, ⟨hp, hpA⟩, rfl⟩, le_abs_self M]

end SLnCut

end Skein
