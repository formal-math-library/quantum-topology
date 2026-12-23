/-
Smooth functions with given signs on the curves of a surface.
-/
import Canon.Lemmas.Export.Skein.CompactCurve
import Canon.Lemmas.Surface.CrossingSides
import Canon.Lemmas.Surface.SmoothCurveTopology
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth functions with given signs

A smooth arc of a surface crosses the zero set of a continuous function, which need not be smooth.
Near the crossing the parameter of the arc, with a sign, has the sign of this function along the arc
(`Surface.exists_contMDiffOn_mul_pos_of_isArcAt`).  Such functions near finitely many points are
glued to a smooth function on the surface with the given signs on a closed set
(`Surface.exists_contMDiff_mul_pos`).
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Skein Skein.SurfaceDiagram

noncomputable section

namespace Surface

section Glue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

/-- **Smooth functions with given signs.**  On the closed set `Z` let `σ` have, off the finite set
`P`, a nonzero value of a locally constant sign, and near each point of `P` the sign of a smooth
function `f p`.  A smooth function has the sign of `σ` on `Z` off `P` and equals `f p` near every
point `p` of `P`. -/
theorem exists_contMDiff_mul_pos {Z P : Set M} (hZ : IsClosed Z) (hP : P.Finite) {σ : M → ℝ}
    (hσ : ∀ x ∈ Z, x ∉ P → ∀ᶠ y in 𝓝 x, 0 < σ x * σ y) {f : M → M → ℝ}
    (hf : ∀ p ∈ P, ∃ U ∈ 𝓝 p, ContMDiffOn I 𝓘(ℝ) ∞ (f p) U ∧
      ∀ x ∈ Z ∩ U, x ∉ P → 0 < f p x * σ x) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ g ∧ (∀ p ∈ P, g =ᶠ[𝓝 p] f p) ∧
      ∀ x ∈ Z, x ∉ P → 0 < g x * σ x := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨V, hV, hVd⟩ := hP.t2_separation
  choose! U hU hfU hfσ using hf
  have hB : ∀ p ∈ P, ∃ B ∈ 𝓝 p, IsClosed B ∧ B ⊆ interior (U p) ∩ V p := fun p hp =>
    exists_mem_nhds_isClosed_subset
      (inter_mem (interior_mem_nhds.2 (hU p hp)) ((hV p).2.mem_nhds (hV p).1))
  choose! B hB hBc hBU using hB
  have hd : ∀ p ∈ P, ∀ q ∈ P, ∀ x, x ∈ V p → x ∈ B q → q = p := fun p hp q hq x hx hxq => by
    by_contra hne
    exact disjoint_left.1 (hVd hq hp hne) (hBU q hq hxq).2 hx
  set T : M → Set ℝ := fun x =>
    {v | (∀ p ∈ P, x ∈ B p → v = f p x) ∧ (x ∈ Z → x ∉ P → 0 < v * σ x)}
  have hT : ∀ x, Convex ℝ (T x) := by
    intro x v hv w hw a b ha hb hab
    refine ⟨fun p hp hx => ?_, fun hx hxP => ?_⟩
    · rw [hv.1 p hp hx, hw.1 p hp hx, ← add_smul, hab, one_smul]
    · have h1 := hv.2 hx hxP
      have h2 := hw.2 hx hxP
      rw [smul_eq_mul, smul_eq_mul, add_mul, mul_assoc, mul_assoc]
      rcases ha.eq_or_lt with rfl | ha
      · rw [zero_add] at hab
        simpa [hab] using h2
      · exact add_pos_of_pos_of_nonneg (mul_pos ha h1) (mul_nonneg hb h2.le)
  have hloc : ∀ x, ∃ O ∈ 𝓝 x, ∃ g : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ g O ∧ ∀ y ∈ O, g y ∈ T y := by
    intro x
    by_cases hx : ∃ p ∈ P, x ∈ B p
    · obtain ⟨p, hp, hxp⟩ := hx
      refine ⟨interior (U p) ∩ V p, (isOpen_interior.inter (hV p).2).mem_nhds (hBU p hp hxp), f p,
        (hfU p hp).mono (inter_subset_left.trans interior_subset), fun y hy => ⟨fun q hq hyq => ?_,
        fun hyZ hyP => hfσ p hp y ⟨hyZ, interior_subset hy.1⟩ hyP⟩⟩
      rw [hd p hp q hq y hy.2 hyq]
    · have hO : (⋃ p ∈ P, B p)ᶜ ∈ 𝓝 x := (hP.isClosed_biUnion hBc).isOpen_compl.mem_nhds
        fun h => hx (by simpa using h)
      have hno : ∀ y ∈ (⋃ p ∈ P, B p)ᶜ, ∀ v : ℝ, ∀ p ∈ P, y ∈ B p → v = f p y :=
        fun y hy v p hp hyp => (hy (mem_biUnion hp hyp)).elim
      by_cases hxZ : x ∈ Z
      · have hxP : x ∉ P := fun h => hx ⟨x, h, mem_of_mem_nhds (hB x h)⟩
        exact ⟨_, inter_mem hO (hσ x hxZ hxP), fun _ => σ x, contMDiffOn_const,
          fun y hy => ⟨hno y hy.1 _, fun _ _ => hy.2⟩⟩
      · exact ⟨_, inter_mem hO (hZ.isOpen_compl.mem_nhds hxZ), fun _ => 0, contMDiffOn_const,
          fun y hy => ⟨hno y hy.1 _, fun h => (hy.2 h).elim⟩⟩
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local I (n := ⊤) hT hloc
  refine ⟨g, g.contMDiff, fun p hp => ?_, fun x hx hxP => (hg x).2 hx hxP⟩
  filter_upwards [hB p hp] with x hx
  exact (hg x).1 p hp hx

end Glue

section Arc

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- **The sign along a crossing arc.**  A smooth arc `α` crosses at `p` the zero set `K` of a
function `σ` which takes both signs near `p`.  A smooth function, injective on the arc, has the sign
of `σ` on the arc off `p`. -/
theorem exists_contMDiffOn_mul_pos_of_isArcAt {α K : Set F} {p : F} (hα : IsArcAt α p) {σ : F → ℝ}
    (hσ : ∀ᶠ y in 𝓝 p, ContinuousAt σ y ∧ (y ∈ K ↔ σ y = 0)) (hpos : ∃ᶠ y in 𝓝 p, 0 < σ y)
    (hneg : ∃ᶠ y in 𝓝 p, σ y < 0)
    (hc : ∃ c : OpenPartialHomeomorph F ℂ, p ∈ c.source ∧ c p = 0 ∧
      c '' (K ∩ c.source) = {z | z.im = 0} ∩ c.target ∧
      c '' (α ∩ c.source) = {z | z.re = 0} ∩ c.target) :
    ∃ f : F → ℝ, ∃ U ∈ 𝓝 p, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ) ∞ f U ∧ InjOn f (α ∩ U) ∧
      ∀ x ∈ α ∩ U, x ≠ p → 0 < f x * σ x := by
  obtain ⟨e, ⟨hes, -⟩, hpe, hep, heα⟩ := hα
  obtain ⟨δ, hδ, hδt⟩ := Metric.isOpen_iff.1 e.open_target 0 (hep ▸ e.map_source hpe)
  -- the arc, run through at constant speed in the chart
  let v : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => t • EuclideanSpace.single 0 1
  have hv : Continuous v := by fun_prop
  have hvn : ∀ t, ‖v t‖ = |t| := fun t => by
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
  let k : ℝ → ℝ := fun t => max (-(δ / 2)) (min (δ / 2) t)
  have hk : ∀ t, |k t| ≤ δ / 2 := fun t => abs_le.2 ⟨le_max_left _ _,
    max_le (by linarith) (min_le_left _ _)⟩
  have hk' : ∀ t, |t| ≤ δ / 2 → k t = t := fun t ht => by
    simp only [k]
    rw [min_eq_right (abs_le.1 ht).2, max_eq_right (abs_le.1 ht).1]
  have hkt : ∀ t, v (k t) ∈ e.target := fun t => hδt (by
    rw [mem_ball_zero_iff, hvn]
    exact (hk t).trans_lt (half_lt_self hδ))
  let θ : ℝ → F := fun t => e.symm (v (k t))
  have hθ : Continuous θ := e.continuousOn_symm.comp_continuous (by fun_prop) hkt
  have hθα : ∀ t, θ t ∈ α := fun t => by
    obtain ⟨x, hx, hxt⟩ := heα.superset ⟨by simp [v], hkt t⟩
    rw [show θ t = x from (congrArg e.symm hxt).symm.trans (e.left_inv hx.2)]
    exact hx.1
  have hθ0 : θ 0 = p := by
    have : k 0 = 0 := hk' 0 (by simpa using (half_pos hδ).le)
    show e.symm (v (k 0)) = p
    rw [this, show v 0 = 0 by simp [v], ← hep, e.left_inv hpe]
  have hinj : InjOn θ (Icc (0 - δ / 2) (0 + δ / 2)) := fun s hs t ht h => by
    have hs' : |s| ≤ δ / 2 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have ht' : |t| ≤ δ / 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 := e.symm.injOn (hkt s) (hkt t) h
    rw [hk' s hs', hk' t ht'] at h1
    simpa [v] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h1
  rw [← hθ0] at hσ hpos hneg hc
  obtain ⟨τ, κ, hτ, hκ, hr, hl⟩ := exists_sides_of_crossing hθ hθα (half_pos hδ) hinj hσ hpos hneg
    hc
  have hτ2 : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  set ρ := min κ (δ / 2) with hρ
  have hρ0 : 0 < ρ := lt_min hκ (half_pos hδ)
  have hU : e.source ∩ e ⁻¹' Metric.ball 0 ρ ∈ 𝓝 p := inter_mem (e.open_source.mem_nhds hpe)
    ((e.continuousAt hpe).preimage_mem_nhds (by rw [hep]; exact Metric.ball_mem_nhds 0 hρ0))
  have hcoord : ∀ x ∈ α ∩ (e.source ∩ e ⁻¹' Metric.ball 0 ρ), e x = v (e x 0) := fun x hx => by
    have h1 := (heα.subset (mem_image_of_mem e ⟨hx.1, hx.2.1⟩)).1
    ext i
    fin_cases i
    · simp [v]
    · simpa [v] using h1
  refine ⟨fun x => τ * e x 0, _, hU, ?_, fun x hx y hy h => ?_, fun x hx hxp => ?_⟩
  · exact contMDiffOn_const.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contMDiff.comp_contMDiffOn hes).mono
        inter_subset_left)
  · have hτ0 : τ ≠ 0 := fun h0 => by simp [h0] at hτ2
    refine e.injOn hx.2.1 hy.2.1 ?_
    rw [hcoord x hx, hcoord y hy, mul_left_cancel₀ hτ0 h]
  · have hlt : |e x 0| < ρ := by
      rw [← hvn, ← hcoord x hx]
      exact mem_ball_zero_iff.1 hx.2.2
    have hθx : θ (e x 0) = x := by
      show e.symm (v (k (e x 0))) = x
      rw [hk' _ (hlt.le.trans (min_le_right _ _)), ← hcoord x hx, e.left_inv hx.2.1]
    rcases lt_trichotomy (e x 0) 0 with h0 | h0 | h0
    · have h1 := hl (e x 0) ⟨by linarith [(abs_lt.1 hlt).1, min_le_left κ (δ / 2)], h0⟩
      rw [hθx] at h1
      nlinarith
    · refine absurd ?_ hxp
      rw [← hθx, h0, hθ0]
    · have h1 := hr (e x 0) ⟨h0, by linarith [(abs_lt.1 hlt).2, min_le_left κ (δ / 2)]⟩
      rw [hθx] at h1
      nlinarith

end Arc

end Surface
