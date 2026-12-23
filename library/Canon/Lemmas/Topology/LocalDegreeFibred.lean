/-
The local degree of a fibred map of a product.
-/
import Canon.Lemmas.Topology.LocalDegreeNormed
import Canon.Lemmas.Topology.OrientationPreservingProd
import Canon.Lemmas.Topology.PlanarSign
import Mathlib.Analysis.Complex.Basic

/-!
# The local degree of a fibred map of a product

Let `f : E × F → E × F` take, near `(x, y)`, its first value at `(x, y)` only on the slice over
`x`.  If the two partial maps `x' ↦ (f (x', y)).1` and `y' ↦ (f (x, y')).2` have local degree one,
then so has `f`: it is deformed to their product by shrinking `y'` to `y` in the first component
and `x'` to `x` in the second.  For `ℂ × ℝ` the signs of the two partial maps then decide whether
`f` or its composite with `(conj, id)` has local degree one.

## Main results

* `IsOrientationPreservingAt.prodMap`
* `isOrientationPreservingAt_of_fibred`
* `isOrientationPreservingAt_of_fibred_of_reversing`,
  `isOrientationPreservingAt_conj_comp_of_fibred`
* `IsOrientationPreservingAt.signs_of_fibred`: conversely, a fibred map of local degree one has
  partial maps of one sign.
-/

open Metric Set Filter Topology unitInterval ComplexConjugate

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A product of maps of local degree one has local degree one. -/
theorem IsOrientationPreservingAt.prodMap {g : E → E} {h : F → F} {x : E} {y : F}
    (hg : IsOrientationPreservingAt g x) (hh : IsOrientationPreservingAt h y) :
    IsOrientationPreservingAt (Prod.map g h) (x, y) := by
  have h1 : IsOrientationPreservingAt (Prod.map id h) (x, y) :=
    (hh.prodMap_id x).conj (ContinuousLinearEquiv.prodComm ℝ F E)
  exact IsOrientationPreservingAt.comp
    (g := Prod.map id h) (k := Prod.map g id) (x := (x, y)) (hg.prodMap_id (h y)) h1

/-- **Local degree of a fibred map.**  If near `p` the map `f` takes the first value of `f p` only
on the slice over `p.1`, and the two partial maps through `p` have local degree one, then `f` has
local degree one at `p`. -/
theorem isOrientationPreservingAt_of_fibred {f : E × F → E × F} {p : E × F}
    (hf : ∀ᶠ q in 𝓝 p, ContinuousAt f q)
    (hfib : ∀ᶠ q in 𝓝 p, (f q).1 = (f p).1 → q.1 = p.1)
    (hg : IsOrientationPreservingAt (fun x => (f (x, p.2)).1) p.1)
    (hh : IsOrientationPreservingAt (fun y => (f (p.1, y)).2) p.2) :
    IsOrientationPreservingAt f p := by
  obtain ⟨x₀, y₀⟩ := p
  dsimp only at hfib hg hh ⊢
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hf.and hfib)
  obtain ⟨δ', hδ', hinj⟩ :=
    Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hh.eventually_ne)
  obtain ⟨ε, hε, hεδ, hεδ', φ, ψ, hφ, hψ, hom⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ε ≤ δ' ∧
      ∃ φ ψ : C({q : E × F // q ∈ ball (x₀, y₀) ε \ {(x₀, y₀)}}, {z : E × F // z ≠ 0}),
        (∀ q, (φ q : E × F) = ((f (q.1.1, y₀)).1 - (f (x₀, y₀)).1,
          (f (x₀, q.1.2)).2 - (f (x₀, y₀)).2)) ∧
        (∀ q, (ψ q : E × F) = q.1 - (x₀, y₀)) ∧ φ.Homotopic ψ := by
    obtain ⟨-, ε₀, hε₀, φ₀, ψ₀, hφ₀, hψ₀, hom₀⟩ := hg.prodMap hh
    obtain ⟨φ, ψ, hφ, hψ, hom⟩ :=
      IsOrientationPreservingAt.exists_homotopic_of_le hφ₀ hψ₀ hom₀ (min_le_left ε₀ (min δ δ'))
    exact ⟨_, lt_min hε₀ (lt_min hδ hδ'), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _), φ, ψ, hφ, hψ, hom⟩
  -- the two contracted points
  let a : I × {q : E × F // q ∈ ball (x₀, y₀) ε \ {(x₀, y₀)}} → E × F := fun z =>
      (z.2.1.1, (1 - (z.1 : ℝ)) • z.2.1.2 + (z.1 : ℝ) • y₀)
  let b : I × {q : E × F // q ∈ ball (x₀, y₀) ε \ {(x₀, y₀)}} → E × F := fun z =>
      ((1 - (z.1 : ℝ)) • z.2.1.1 + (z.1 : ℝ) • x₀, z.2.1.2)
  have hfst : ∀ z : I × {q : E × F // q ∈ ball (x₀, y₀) ε \ {(x₀, y₀)}}, z.2.1.1 ∈ ball x₀ ε ∧
      z.2.1.2 ∈ ball y₀ ε := fun z => by
    have := mem_ball.1 z.2.2.1
    rw [Prod.dist_eq, max_lt_iff] at this
    exact ⟨mem_ball.2 this.1, mem_ball.2 this.2⟩
  have ha : ∀ z, a z ∈ ball (x₀, y₀) ε := fun z => by
    rw [← ball_prod_same]
    exact ⟨(hfst z).1, convex_ball y₀ ε (hfst z).2 (mem_ball_self hε)
      (sub_nonneg.2 z.1.2.2) z.1.2.1 (sub_add_cancel _ _)⟩
  have hb : ∀ z, b z ∈ ball (x₀, y₀) ε := fun z => by
    rw [← ball_prod_same]
    exact ⟨convex_ball x₀ ε (hfst z).1 (mem_ball_self hε)
      (sub_nonneg.2 z.1.2.2) z.1.2.1 (sub_add_cancel _ _), (hfst z).2⟩
  have hfc : ContinuousOn f (ball (x₀, y₀) ε) := fun q hq =>
    (hball (lt_of_lt_of_le (mem_ball.1 hq) hεδ)).1.continuousWithinAt
  let H : I × {q : E × F // q ∈ ball (x₀, y₀) ε \ {(x₀, y₀)}} → E × F := fun z =>
    ((f (a z)).1 - (f (x₀, y₀)).1, (f (b z)).2 - (f (x₀, y₀)).2)
  have hHc : Continuous H := by
    have h1 : Continuous fun z => f (a z) := hfc.comp_continuous (by fun_prop) ha
    have h2 : Continuous fun z => f (b z) := hfc.comp_continuous (by fun_prop) hb
    exact (h1.fst.sub continuous_const).prodMk (h2.snd.sub continuous_const)
  have hHne : ∀ z, H z ≠ 0 := fun z h0 => by
    have h1 : (f (a z)).1 = (f (x₀, y₀)).1 := sub_eq_zero.1 (congrArg Prod.fst h0)
    have h2 : (f (b z)).2 = (f (x₀, y₀)).2 := sub_eq_zero.1 (congrArg Prod.snd h0)
    have hx : z.2.1.1 = x₀ := (hball (lt_of_lt_of_le (mem_ball.1 (ha z)) hεδ)).2 h1
    have hbz : b z = (x₀, z.2.1.2) := by
      simp only [b, hx, ← add_smul, sub_add_cancel, one_smul]
    rw [hbz] at h2
    by_cases hy : z.2.1.2 = y₀
    · exact z.2.2.2 (Prod.ext hx hy)
    · exact hinj (lt_of_lt_of_le (mem_ball.1 (hfst z).2) hεδ') hy h2
  obtain ⟨φ₁, ψ₁, hφ₁, hψ₁, hom₁⟩ := ContinuousMap.exists_homotopic_of_ne_zero H hHc hHne
  refine ⟨hf.self_of_nhds, ε, hε, φ₁, ψ, fun q => ?_, hψ, hom₁.trans ?_⟩
  · rw [hφ₁]
    simp [H, a, b, Prod.sub_def]
  · have hmid : ψ₁ = φ := by
      ext1 q
      refine Subtype.ext ?_
      rw [hψ₁, hφ]
      simp [H, a, b]
    rwa [hmid]

/-- The linear map `(conj, -id)` of `ℂ × ℝ` has local degree one at every point. -/
theorem isOrientationPreservingAt_conj_neg (q : ℂ × ℝ) :
    IsOrientationPreservingAt (Prod.map conj Neg.neg) q := by
  let L : ℂ × ℝ →L[ℝ] ℂ × ℝ :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).prodMap (-ContinuousLinearMap.id ℝ ℝ)
  have hL : L.det = 1 := by
    show LinearMap.det
      ((Complex.conjAe.toLinearMap : ℂ →ₗ[ℝ] ℂ).prodMap (-(LinearMap.id : ℝ →ₗ[ℝ] ℝ))) = 1
    rw [LinearMap.det_prodMap, Complex.det_conjAe]
    rw [← neg_one_smul ℝ (LinearMap.id : ℝ →ₗ[ℝ] ℝ), LinearMap.det_smul]
    simp
  exact L.isOrientationPreservingAt_of_det_pos (by rw [hL]; exact one_pos) q

variable {f : ℂ × ℝ → ℂ × ℝ} {p : ℂ × ℝ}

/-- A fibred map of `ℂ × ℝ` both of whose partial maps reverse orientation has local degree
one. -/
theorem isOrientationPreservingAt_of_fibred_of_reversing (hf : ∀ᶠ q in 𝓝 p, ContinuousAt f q)
    (hfib : ∀ᶠ q in 𝓝 p, (f q).1 = (f p).1 → q.1 = p.1)
    (hg : IsOrientationPreservingAt (fun z => conj (f (z, p.2)).1) p.1)
    (hh : IsOrientationPreservingAt (fun u => -(f (p.1, u)).2) p.2) :
    IsOrientationPreservingAt f p := by
  have h1 : IsOrientationPreservingAt (Prod.map conj Neg.neg ∘ f) p := by
    refine isOrientationPreservingAt_of_fibred ?_ ?_ hg hh
    · filter_upwards [hf] with q hq
      exact (Continuous.prodMap (by fun_prop) continuous_neg).continuousAt.comp hq
    · filter_upwards [hfib] with q hq h
      exact hq ((starRingEnd ℂ).injective h)
  have h2 := (isOrientationPreservingAt_conj_neg ((Prod.map conj Neg.neg ∘ f) p)).comp h1
  refine h2.congr (Filter.Eventually.of_forall fun q => ?_)
  exact Prod.ext (Complex.conj_conj _) (neg_neg _)

/-- If exactly one of the two partial maps of a fibred map of `ℂ × ℝ` reverses orientation, the
composite of the map with `(conj, id)` has local degree one. -/
theorem isOrientationPreservingAt_conj_comp_of_fibred (hf : ∀ᶠ q in 𝓝 p, ContinuousAt f q)
    (hfib : ∀ᶠ q in 𝓝 p, (f q).1 = (f p).1 → q.1 = p.1)
    (h : IsOrientationPreservingAt (fun z => conj (f (z, p.2)).1) p.1 ∧
        IsOrientationPreservingAt (fun u => (f (p.1, u)).2) p.2 ∨
      IsOrientationPreservingAt (fun z => (f (z, p.2)).1) p.1 ∧
        IsOrientationPreservingAt (fun u => -(f (p.1, u)).2) p.2) :
    IsOrientationPreservingAt (Prod.map conj id ∘ f) p := by
  have hfc : ∀ᶠ q in 𝓝 p, ContinuousAt (Prod.map conj id ∘ f) q := by
    filter_upwards [hf] with q hq
    exact (Continuous.prodMap (by fun_prop) continuous_id).continuousAt.comp hq
  have hfc' : ∀ᶠ q in 𝓝 p,
      ((Prod.map conj id ∘ f) q).1 = ((Prod.map conj id ∘ f) p).1 → q.1 = p.1 := by
    filter_upwards [hfib] with q hq e
    exact hq ((starRingEnd ℂ).injective e)
  rcases h with ⟨hg, hh⟩ | ⟨hg, hh⟩
  · exact isOrientationPreservingAt_of_fibred hfc hfc' hg hh
  · refine isOrientationPreservingAt_of_fibred_of_reversing hfc hfc' ?_ hh
    simpa [Function.comp_def] using hg

/-- A strictly increasing continuous function on a neighbourhood of a point has local degree one
there. -/
theorem StrictMonoOn.isOrientationPreservingAt {w : ℝ → ℝ} {s : Set ℝ} {u : ℝ}
    (hw : StrictMonoOn w s) (hc : ContinuousOn w s) (hs : s ∈ 𝓝 u) :
    IsOrientationPreservingAt w u := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hs
  refine isOrientationPreservingAt_real_iff.2 ⟨ε, hε, hc.mono hball, fun v hv => ?_⟩
  have hu : u ∈ s := hball (mem_ball_self hε)
  rcases lt_or_gt_of_ne hv.2 with hlt | hgt
  · exact mul_pos_of_neg_of_neg (sub_neg.2 (hw (hball hv.1) hu hlt)) (sub_neg.2 hlt)
  · exact mul_pos (sub_pos.2 (hw hu (hball hv.1) hgt)) (sub_pos.2 hgt)

/-- A map of `ℂ × ℝ` of local degree one does not have it after the reflection `(conj, id)`. -/
theorem IsOrientationPreservingAt.not_prodMap_conj_comp {f : ℂ × ℝ → ℂ × ℝ} {p : ℂ × ℝ}
    (h : IsOrientationPreservingAt f p) :
    ¬ IsOrientationPreservingAt (Prod.map conj id ∘ f) p := by
  intro h'
  let L : ℂ × ℝ →L[ℝ] ℂ × ℝ :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).prodMap (ContinuousLinearMap.id ℝ ℝ)
  have hdet : L.det < 0 := by
    show LinearMap.det
      ((Complex.conjAe.toLinearMap : ℂ →ₗ[ℝ] ℂ).prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) < 0
    rw [LinearMap.det_prodMap, Complex.det_conjAe, LinearMap.det_id]
    norm_num
  refine not_isOrientationPreservingAt_of_hasFDerivAt_of_det_neg (L.hasFDerivAt (x := p)) hdet ?_
  obtain ⟨-, ε₁, hε₁, φ₁, ψ₁, hφ₁, hψ₁, hom₁⟩ := h
  obtain ⟨-, ε₂, hε₂, φ₂, ψ₂, hφ₂, hψ₂, hom₂⟩ := h'
  obtain ⟨φ₁', ψ₁', hφ₁', hψ₁', hom₁'⟩ := IsOrientationPreservingAt.exists_homotopic_of_le
    hφ₁ hψ₁ hom₁ (min_le_left ε₁ ε₂)
  obtain ⟨φ₂', ψ₂', hφ₂', hψ₂', hom₂'⟩ := IsOrientationPreservingAt.exists_homotopic_of_le
    hφ₂ hψ₂ hom₂ (min_le_right ε₁ ε₂)
  let K : C({z : ℂ × ℝ // z ≠ 0}, {z : ℂ × ℝ // z ≠ 0}) :=
    ⟨fun z => ⟨L z.1, fun h0 => z.2 <| Prod.ext
      ((starRingEnd ℂ).injective ((congrArg Prod.fst h0).trans (map_zero (starRingEnd ℂ)).symm))
      (congrArg Prod.snd h0 : (z.1).2 = 0)⟩, by fun_prop⟩
  refine ⟨L.continuous.continuousAt, min ε₁ ε₂, lt_min hε₁ hε₂, K.comp ψ₁', ψ₂', fun y => ?_,
    hψ₂', ((ContinuousMap.Homotopic.refl K).comp hom₁'.symm).trans ?_⟩
  · show L (ψ₁' y : ℂ × ℝ) = _
    rw [hψ₁', map_sub]
  · refine (ContinuousMap.ext fun y => Subtype.ext ?_ : K.comp φ₁' = φ₂') ▸ hom₂'
    show L (φ₁' y : ℂ × ℝ) = _
    rw [hφ₁', hφ₂', map_sub]
    rfl

/-- **Signs of a fibred map.**  Let a map of `ℂ × ℝ` of local degree one be fibred, with a first
partial map continuous and injective near the point and a second one that is strictly monotone in
the direction `d = ±1`.  Then the first has local degree one if `d = 1`, and after conjugation if
`d = -1`. -/
theorem IsOrientationPreservingAt.signs_of_fibred {f : ℂ × ℝ → ℂ × ℝ} {p : ℂ × ℝ}
    (h : IsOrientationPreservingAt f p)
    (hfib : ∀ᶠ q in 𝓝 p, (f q).1 = (f p).1 → q.1 = p.1) {d : ℤ} (hd : d = 1 ∨ d = -1)
    {U : Set ℂ} (hU : IsOpen U) (hp : p.1 ∈ U)
    (hc : ContinuousOn (fun z => (f (z, p.2)).1) U)
    (hi : InjOn (fun z => (f (z, p.2)).1) U) {s : Set ℝ} (hs : s ∈ 𝓝 p.2)
    (hsc : ContinuousOn (fun u => (f (p.1, u)).2) s)
    (hm : StrictMonoOn (fun u => (d : ℝ) * (f (p.1, u)).2) s) :
    (d = 1 ∧ IsOrientationPreservingAt (fun z => (f (z, p.2)).1) p.1) ∨
      (d = -1 ∧ IsOrientationPreservingAt (fun z => conj (f (z, p.2)).1) p.1) := by
  have hh := hm.isOrientationPreservingAt (continuousOn_const.mul hsc) hs
  rcases Complex.isOrientationPreservingAt_or_conj hU hc hi hp with hg | hg <;>
    rcases hd with rfl | rfl
  · exact Or.inl ⟨rfl, hg⟩
  · exact absurd (isOrientationPreservingAt_conj_comp_of_fibred h.eventually_continuousAt hfib
      (Or.inr ⟨hg, by simpa using hh⟩)) h.not_prodMap_conj_comp
  · exact absurd (isOrientationPreservingAt_conj_comp_of_fibred h.eventually_continuousAt hfib
      (Or.inl ⟨hg, by simpa using hh⟩)) h.not_prodMap_conj_comp
  · exact Or.inr ⟨rfl, hg⟩
