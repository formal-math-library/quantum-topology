/-
The two sides of the seam of an edge gluing: a function that defines the seam is non-negative
near the point of one edge and non-positive near its partner on the other edge.
-/
import Canon.Lemmas.Surface.EdgeGluingSection

/-!
# The two sides of the seam of an edge gluing

Let `pr : S₀ → S` glue the boundary edges `a` and `b` of a surface `S₀`
(`Surface.IsEdgeGluing`), and let `x` on `a` and `y` on `b` be the two points over a point `p` of
the seam.  Near `p` the seam is the zero set of a smooth function `g` with nonzero differential,
and `pr` carries the points near `x` to one side of the seam and the points near `y` to the other
side: `g ∘ pr` is non-negative near `x` and non-positive near `y`.  So the two pieces of `S₀` at
`x` and at `y` lie on opposite sides of the seam in `S`.

## Main results

* `eventually_apply_apply_ne_of_continuousWithinAt`: a map `s` that is continuous within a set
  at `f x` and does not send `f x` to `x` fixes no point near `x` whose image lies in the set.
* `Surface.IsEdgeGluing.exists_wallFunction_nonneg_nonpos`: the function `g`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

universe u

/-- Let `f` be continuous at `x` and let `s` be continuous within the set `A` at `f x`, with
`s (f x) ≠ x`, in a Hausdorff space.  Then for every point `w` near `x` whose image lies in `A`,
the point `s (f w)` is not `w`. -/
theorem eventually_apply_apply_ne_of_continuousWithinAt {X Y : Type*} [TopologicalSpace X]
    [T2Space X] [TopologicalSpace Y] {f : X → Y} {s : Y → X} {A : Set Y} {x : X}
    (hf : ContinuousAt f x) (hs : ContinuousWithinAt s A (f x)) (hne : s (f x) ≠ x) :
    ∀ᶠ w in 𝓝 x, f w ∈ A → s (f w) ≠ w := by
  by_contra hcon
  rw [not_eventually] at hcon
  set W : Set X := {w | f w ∈ A ∧ s (f w) = w} with hW
  have hfreq : ∃ᶠ w in 𝓝 x, w ∈ W := hcon.mono fun w hw => by
    rw [Classical.not_imp, not_not] at hw
    exact hw
  have hbot : (𝓝[W] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_iff_frequently.2 hfreq)
  have h1 : Tendsto f (𝓝[W] x) (𝓝[A] (f x)) :=
    tendsto_nhdsWithin_iff.2 ⟨hf.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun w hw => hw.1⟩
  have h2 : Tendsto (fun w => s (f w)) (𝓝[W] x) (𝓝 (s (f x))) := hs.tendsto.comp h1
  have h3 : Tendsto (fun w : X => w) (𝓝[W] x) (𝓝 (s (f x))) :=
    h2.congr' (eventually_nhdsWithin_of_forall fun w hw => hw.2)
  exact hne (tendsto_nhds_unique h3 (tendsto_id.mono_left nhdsWithin_le_nhds))

namespace Surface.IsEdgeGluing

variable {n : ℕ} [NeZero n] {S₀ : Type u} [TopologicalSpace S₀]
  [ChartedSpace (EuclideanHalfSpace n) S₀] [IsManifold (𝓡∂ n) ∞ S₀] {S : Type*}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace n) S] [IsManifold (𝓡∂ n) ∞ S]
  {o₀ : Manifold.Orientation (𝓡∂ n) S₀} {o : Manifold.Orientation (𝓡∂ n) S} {a b : Set S₀}
  {pr : S₀ → S}

/-- **The two sides of the seam.**  Let `x` on the edge `a` and `y` on the edge `b` be the two
points over a point of the seam of an edge gluing.  Near that point the seam is the zero set of
a smooth function `g` whose differential at the point is not zero, such that `g ∘ pr` is
non-negative near `x` and non-positive near `y`: the gluing carries the surface near `x` and the
surface near `y` to opposite sides of the seam. -/
theorem exists_wallFunction_nonneg_nonpos (h : IsEdgeGluing o₀ o a b pr) {x y : S₀}
    (hx : x ∈ a) (hy : y ∈ b) (hxy : pr x = pr y) :
    ∃ (V : Set S) (g : S → ℝ), IsOpen V ∧ pr x ∈ V ∧ ContMDiffOn (𝓡∂ n) 𝓘(ℝ) ∞ g V ∧
      pr '' a ∩ V = {z ∈ V | g z = 0} ∧ mfderiv (𝓡∂ n) 𝓘(ℝ) g (pr x) ≠ 0 ∧
      (∀ᶠ w in 𝓝 x, 0 ≤ g (pr w)) ∧ ∀ᶠ w in 𝓝 y, g (pr w) ≤ 0 := by
  have := h.t2Space_source
  have hc : Continuous pr := h.isQuotientMap.continuous
  have hdis := Set.disjoint_left.1 h.disjoint
  have hxb : x ∉ b := hdis hx
  have hya : y ∉ a := fun ha => hdis ha hy
  have hne : x ≠ y := fun e => hxb (e ▸ hy)
  obtain ⟨sa, sb, hsa, hsb, -, -, hseam⟩ := h.exists_sections
  obtain ⟨V, g, hVo, hpV, hg, hzero, hdg, hsaV, hsbV⟩ := hseam (pr x) ⟨x, hx, rfl⟩
  have hgp : g (pr x) = 0 := by
    have h1 : pr x ∈ {z ∈ V | g z = 0} := hzero ▸ (⟨⟨x, hx, rfl⟩, hpV⟩ : pr x ∈ pr '' a ∩ V)
    exact h1.2
  -- the two sections at the point of the seam
  have hsax : sa (pr x) = x := h.eq_of_notMem_right (hsa _).2 hxb (hsa _).1
  have hsby : sb (pr x) = y :=
    h.symm.eq_of_notMem_right (hsb _).2 hya ((hsb _).1.trans hxy)
  -- off the seam a section gives the point back
  have hoff : ∀ w, pr w ∈ V → g (pr w) ≠ 0 → sa (pr w) = w ∧ sb (pr w) = w := by
    intro w hwV hw0
    have hw : w ∉ a ∪ b := by
      rw [← h.preimage_image_left]
      intro hw
      have h1 : pr w ∈ {z ∈ V | g z = 0} := hzero ▸ (⟨hw, hwV⟩ : pr w ∈ pr '' a ∩ V)
      exact hw0 h1.2
    exact ⟨h.eq_of_notMem_right (hsa _).2 (fun hb => hw (Or.inr hb)) (hsa _).1,
      h.symm.eq_of_notMem_right (hsb _).2 (fun ha => hw (Or.inl ha)) (hsb _).1⟩
  have hVx : ∀ᶠ w in 𝓝 x, pr w ∈ V := hc.continuousAt.preimage_mem_nhds (hVo.mem_nhds hpV)
  have hVy : ∀ᶠ w in 𝓝 y, pr w ∈ V :=
    hc.continuousAt.preimage_mem_nhds (hVo.mem_nhds (hxy ▸ hpV))
  refine ⟨V, g, hVo, hpV, hg, hzero, hdg (pr x) ⟨⟨x, hx, rfl⟩, hpV⟩, ?_, ?_⟩
  · have hcont : ContinuousWithinAt sb {z ∈ V | g z ≤ 0} (pr x) :=
      hsbV.continuousOn (pr x) ⟨hpV, hgp.le⟩
    filter_upwards [hVx, eventually_apply_apply_ne_of_continuousWithinAt hc.continuousAt hcont
      (by rw [hsby]; exact hne.symm)] with w hwV hw
    by_contra hlt
    rw [not_le] at hlt
    exact hw ⟨hwV, hlt.le⟩ (hoff w hwV hlt.ne).2
  · have hcont : ContinuousWithinAt sa {z ∈ V | 0 ≤ g z} (pr y) := by
      rw [← hxy]
      exact hsaV.continuousOn (pr x) ⟨hpV, hgp.ge⟩
    filter_upwards [hVy, eventually_apply_apply_ne_of_continuousWithinAt hc.continuousAt hcont
      (by rw [← hxy, hsax]; exact hne)] with w hwV hw
    by_contra hlt
    rw [not_le] at hlt
    exact hw ⟨hwV, hlt.le⟩ (hoff w hwV hlt.ne').1

end Surface.IsEdgeGluing
