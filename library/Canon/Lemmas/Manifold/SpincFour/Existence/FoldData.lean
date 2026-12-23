/-
The gradient of a function and a band around its zeros.
-/
import Canon.Lemmas.Manifold.SpincFour.Existence.PositiveFrame
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Fold data

For a function `f` with regular value `0` on a compact Riemannian four-manifold the gradient is
smooth and does not vanish on a band `0 ≤ f < δ²`.  A cut-off `β ≥ 0` in the variable `t` with
`t² = f`, positive at `0` and supported in `|t| < δ / 2`, rounds off `|t|` to `√(t² + β t)`.

## Main results

* `Manifold.SpincStructureFour.Existence.exists_gradient`: smooth gradients.
* `Manifold.SpincStructureFour.Existence.FoldData`: the band and the cut-off.
* `Manifold.SpincStructureFour.Existence.exists_foldData`: they exist.
-/

open Bundle Matrix Module Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.SpincStructureFour.Existence

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡
    4) ∞ M]

/-- **The gradient of a smooth function is smooth.** -/
theorem exists_gradient
    (g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4)) (fun x : M => TangentSpace (𝓡
        4) x))
    (o : Orientation (𝓡 4) M) {f : M → ℝ} (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) :
    ∃ G : (x : M) → TangentSpace (𝓡 4) x,
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x, G x⟩ : TangentBundle (𝓡 4) M)) ∧
      ∀ x v, g.inner x (G x) v = mvfderiv (𝓡 4) f x v := by
  choose U e hUo hxU he using fun x : M => exists_isPositiveFrame g o x
  let G : (x : M) → TangentSpace (𝓡 4) x := fun x =>
    ∑ k, mvfderiv (𝓡 4) f x (e x k x) • e x k x
  have hG : ∀ y x, x ∈ U y → ∀ v,
      g.inner x (∑ k, mvfderiv (𝓡 4) f x (e y k x) • e y k x) v = mvfderiv (𝓡 4) f x v := by
    intro y x hx v
    obtain ⟨b, hb, -⟩ := (he y).positive x hx
    have ho : ∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0 := fun k l => by
      rw [hb, hb]; exact (he y).ortho x hx k l
    have h2 : mvfderiv (𝓡 4) f x v = ∑ k, g.inner x (b k) v * mvfderiv (𝓡 4) f x (e y k x) := by
      conv_lhs => rw [← b.sum_repr v, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, repr_eq_inner ho, hb]
    rw [h2, map_sum, _root_.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by
      rw [map_smul, _root_.smul_apply, smul_eq_mul, hb, mul_comm]
  refine ⟨G, fun y => ?_, fun x v => hG x x (hxU x) v⟩
  have hev : (fun x => (⟨x, G x⟩ : TangentBundle (𝓡 4) M)) =ᶠ[𝓝 y]
      fun x => ⟨x, ∑ k, mvfderiv (𝓡 4) f x (e y k x) • e y k x⟩ :=
    Filter.eventually_of_mem ((hUo y).mem_nhds (hxU y)) fun x hx => by
      refine congrArg (TotalSpace.mk x) (sub_eq_zero.1 ?_)
      by_contra hne
      have h := g.pos x _ hne
      rw [map_sub (g.inner x), _root_.sub_apply, hG x x (hxU x), hG y x hx, sub_self] at h
      exact lt_irrefl 0 h
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
  refine ContMDiffAt.sum_section (fun k _ => ContMDiffAt.smul_section ?_
    (((he y).smooth k).contMDiffAt ((hUo y).mem_nhds (hxU y))))
  have hs : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ).tangent ∞
      (fun x => tangentMap (𝓡 4) 𝓘(ℝ, ℝ) f ⟨x, e y k x⟩) (U y) :=
    (hf.contMDiff_tangentMap le_rfl).comp_contMDiffOn ((he y).smooth k)
  exact ((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp_contMDiffOn hs).contMDiffAt
    ((hUo y).mem_nhds (hxU y))

/-- A band around the zeros of `f` below the level `c`, the gradient of `f`, and a cut-off. -/
structure FoldData (g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4)) (fun x : M =>
    TangentSpace (𝓡 4) x))
    (f : M → ℝ) (c : ℝ) where
  /-- The width of the band. -/
  width : ℝ
  /-- It is positive. -/
  width_pos : 0 < width
  /-- The band is below the level. -/
  sq_width_lt : width ^ 2 < c
  /-- The gradient. -/
  grad : (x : M) → TangentSpace (𝓡 4) x
  /-- It is smooth. -/
  contMDiff_grad : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
    (fun x => (⟨x, grad x⟩ : TangentBundle (𝓡 4) M))
  /-- Its defining property. -/
  inner_grad : ∀ x v, g.inner x (grad x) v = mvfderiv (𝓡 4) f x v
  /-- It does not vanish over the band. -/
  grad_pos : ∀ x, 0 ≤ f x → f x < width ^ 2 → 0 < g.inner x (grad x) (grad x)
  /-- The cut-off. -/
  bump : ℝ → ℝ
  /-- It is smooth. -/
  contDiff_bump : ContDiff ℝ ∞ bump
  /-- It is nonnegative. -/
  bump_nonneg : ∀ t, 0 ≤ bump t
  /-- It is positive at `0`. -/
  bump_zero_pos : 0 < bump 0
  /-- It is supported in half of the band. -/
  bump_eq_zero : ∀ t, width / 2 ≤ |t| → bump t = 0

/-- **Fold data exist.** -/
theorem exists_foldData [CompactSpace M]
    (g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4)) (fun x : M => TangentSpace (𝓡
        4) x))
    (o : Orientation (𝓡 4) M) {f : M → ℝ} (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ p, f p = 0 → mvfderiv (𝓡 4) f p ≠ 0) {c : ℝ} (hc : 0 < c) :
    Nonempty (FoldData g f c) := by
  obtain ⟨G, hG, hGf⟩ := exists_gradient g o hf
  let : RiemannianBundle (fun y : M => TangentSpace (𝓡 4) y) := ⟨g.toRiemannianMetric⟩
  have hcont : Continuous fun x => g.inner x (G x) (G x) := (hG.inner_bundle hG).continuous
  have hpos : ∀ x, f x = 0 → g.inner x (G x) (G x) ≠ 0 := fun x hx h0 => by
    refine hreg x hx (ContinuousLinearMap.ext fun v => ?_)
    rw [← hGf]
    by_contra hne
    exact absurd h0 (g.pos x _ fun h => hne (by rw [h, map_zero])).ne'
  obtain ⟨d, hd, hdf⟩ : ∃ d > 0, ∀ x, 0 ≤ f x → f x < d → g.inner x (G x) (G x) ≠ 0 := by
    set Z := {x | g.inner x (G x) (G x) = 0 ∧ 0 ≤ f x} with hZ
    rcases Z.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx _ h => by
        have : x ∈ Z := ⟨h, hx⟩
        rw [he] at this
        exact this⟩
    · obtain ⟨z, hz, hmin⟩ := ((isClosed_eq hcont continuous_const).inter
        (isClosed_le continuous_const hf.continuous)).isCompact.exists_isMinOn hne
        hf.continuous.continuousOn
      refine ⟨f z, hz.2.lt_of_ne fun h => hpos z h.symm hz.1, fun x hx hxd h => ?_⟩
      exact absurd (hmin (a := x) ⟨h, hx⟩) (not_le.2 hxd)
  set δ := Real.sqrt (min d c / 2) with hδ
  have hm : 0 < min d c / 2 := half_pos (lt_min hd hc)
  have hδ0 : 0 < δ := Real.sqrt_pos.2 hm
  have hsq : δ ^ 2 = min d c / 2 := Real.sq_sqrt hm.le
  let b : ContDiffBump (0 : ℝ) := ⟨δ / 4, δ / 2, by linarith, by linarith⟩
  exact ⟨{
    width := δ
    width_pos := hδ0
    sq_width_lt := by rw [hsq]; linarith [min_le_right d c]
    grad := G
    contMDiff_grad := hG
    inner_grad := hGf
    grad_pos := fun x hx hxδ => lt_of_le_of_ne
      (by
        rcases eq_or_ne (G x) 0 with h | h
        · simp [h]
        · exact (g.pos x _ h).le)
      (hdf x hx (by rw [hsq] at hxδ; linarith [min_le_left d c])).symm
    bump := b
    contDiff_bump := b.contDiff
    bump_nonneg := fun _ => b.nonneg
    bump_zero_pos := by
      rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
      exact one_pos
    bump_eq_zero := fun t ht => b.zero_of_le_dist (by
      rwa [Real.dist_eq, sub_zero]) }⟩

end Manifold.SpincStructureFour.Existence
