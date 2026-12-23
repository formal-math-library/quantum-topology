/-
Charts at the points of a closed curve on a surface that is given in a chart by strands with
strict derivatives: the chart records which strand goes to which axis.
-/
import Canon.Lemmas.MarkedSurface.PlanarLocal
import Canon.Lemmas.MarkedSurface.ResolutionCharts
import Canon.Lemmas.MarkedSurface.Crossings
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Charts along strands

`MarkedSurface.planarAt_of_parametrisation` turns a parametrisation of a neighbourhood of a
point `p` into a planar chart at `p`.  Here the chart is returned together with the fact that it
inverts the parametrisation, and the parametrisation is composed with a chart `F` of the
surface.  For two transverse strands `α`, `β` through a point of the source of `F` the resulting
chart sends the strand `F ∘ α` into the real axis and the strand `F ∘ β` into the imaginary axis.

* `MarkedSurface.exists_chart_of_parametrisation`: the chart, with its inverse.
* `MarkedSurface.exists_chart_cross_of_strands`: two transverse strands in a chart make a cross,
  the first strand along the real axis.
* `MarkedSurface.planarAt_line_of_strand`: one strand in a chart makes a line.
* `MarkedSurface.eventually_exists_near_of_periodic_of_t2`: a closed curve in a Hausdorff space
  returns to a point only near its parameters.
-/

open Set Filter Topology Complex

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- A parametrisation gives a chart that inverts it: let `e₀` be a homeomorphism from an open
neighbourhood of `0` in the plane onto an open subset of `S` with `e₀ 0 = p`.  If `e₀` sends the
points of `A` near `0` into `K`, and every point of `K` near `p` is the image of a point of `A`
as close to `0` as we wish, then a planar chart `e` at `p` carries `K` to `A`, and
`e (e₀ z) = z` for `z` near `0`. -/
theorem exists_chart_of_parametrisation {K : Set S} {p : S} {A : Set ℂ}
    (e₀ : OpenPartialHomeomorph ℂ S) (h0 : (0 : ℂ) ∈ e₀.source) (hp : e₀ 0 = p)
    (h₁ : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ A → e₀ z ∈ K)
    (h₂ : ∀ V ∈ 𝓝 (0 : ℂ), ∀ᶠ x in 𝓝 p, x ∈ K → ∃ z ∈ A ∩ V, e₀ z = x) :
    ∃ e : OpenPartialHomeomorph S ℂ, p ∈ e.source ∧ e p = 0 ∧
      e '' (K ∩ e.source) = A ∩ e.target ∧ ∀ᶠ z in 𝓝 (0 : ℂ), e (e₀ z) = z := by
  obtain ⟨V₁, hV₁sub, hV₁o, hV₁0⟩ :=
    mem_nhds_iff.1 (inter_mem (e₀.open_source.mem_nhds h0) h₁)
  obtain ⟨U, hUsub, hUo, hUp⟩ := mem_nhds_iff.1 (h₂ V₁ (hV₁o.mem_nhds hV₁0))
  have hs : IsOpen (V₁ ∩ e₀ ⁻¹' U) := by
    have h : V₁ ∩ e₀ ⁻¹' U = V₁ ∩ (e₀.source ∩ e₀ ⁻¹' U) := by
      ext z
      exact ⟨fun hz => ⟨hz.1, (hV₁sub hz.1).1, hz.2⟩, fun hz => ⟨hz.1, hz.2.2⟩⟩
    rw [h]
    exact hV₁o.inter (e₀.continuousOn.isOpen_inter_preimage e₀.open_source hUo)
  have h0s : (0 : ℂ) ∈ V₁ ∩ e₀ ⁻¹' U := ⟨hV₁0, by rw [mem_preimage, hp]; exact hUp⟩
  refine ⟨(e₀.restrOpen _ hs).symm, ?_, ?_, ?_, ?_⟩
  · refine ⟨hp ▸ e₀.map_source h0, ?_⟩
    change e₀.symm p ∈ V₁ ∩ e₀ ⁻¹' U
    rw [← hp, e₀.left_inv h0]
    exact ⟨hV₁0, by rw [mem_preimage, hp]; exact hUp⟩
  · change e₀.symm p = 0
    rw [← hp, e₀.left_inv h0]
  · ext z
    constructor
    · rintro ⟨x, ⟨hxK, hxt, hxs⟩, rfl⟩
      change e₀.symm x ∈ V₁ ∩ e₀ ⁻¹' U at hxs
      have hxU : x ∈ U := by
        have := hxs.2
        rwa [mem_preimage, e₀.right_inv hxt] at this
      obtain ⟨z', ⟨hz'A, hz'V⟩, hz'⟩ := hUsub hxU hxK
      have hzz : z' = e₀.symm x := by
        rw [← hz', e₀.left_inv (hV₁sub hz'V).1]
      exact ⟨hzz ▸ hz'A, e₀.map_target hxt, hxs⟩
    · rintro ⟨hzA, hzs, hzV⟩
      exact ⟨e₀ z, ⟨(hV₁sub hzV.1).2 hzA, e₀.map_source hzs, by
        change e₀.symm (e₀ z) ∈ V₁ ∩ e₀ ⁻¹' U
        rw [e₀.left_inv hzs]
        exact hzV⟩, e₀.left_inv hzs⟩
  · filter_upwards [hs.mem_nhds h0s] with z hz
    change e₀.symm (e₀ z) = z
    exact e₀.left_inv (hV₁sub hz.1).1

/-- Two transverse strands in a chart make a cross: let `F` be a homeomorphism from an open
subset of the plane onto an open subset of `S`, and let `α`, `β` be curves in the plane through
the point `w₀` of the source of `F` at the parameter `0`, with independent velocities there,
whose images under `F` near `0` stay in `K`.  If every point of `K` near `F w₀` lies on the image
of one of the two curves, at a parameter as close to `0` as we wish, then a planar chart `e` at
`F w₀` carries `K` to the cross, the strand `F ∘ α` to the real axis and the strand `F ∘ β` to
the imaginary axis: `e (F (α t)) = t` and `e (F (β t)) = t i` for `t` near `0`. -/
theorem exists_chart_cross_of_strands (F : OpenPartialHomeomorph ℂ S) {K : Set S}
    {α β : ℝ → ℂ} {a b w₀ : ℂ} (hw₀ : w₀ ∈ F.source)
    (hα : HasStrictDerivAt α a 0) (hβ : HasStrictDerivAt β b 0) (hα0 : α 0 = w₀) (hβ0 : β 0 = w₀)
    (hab : (a * (starRingEnd ℂ) b).im ≠ 0)
    (hαK : ∀ᶠ t in 𝓝 (0 : ℝ), F (α t) ∈ K) (hβK : ∀ᶠ t in 𝓝 (0 : ℝ), F (β t) ∈ K)
    (hK : ∀ δ > 0, ∀ᶠ x in 𝓝 (F w₀), x ∈ K → ∃ t : ℝ, |t| < δ ∧ (F (α t) = x ∨ F (β t) = x)) :
    ∃ e : OpenPartialHomeomorph S ℂ, F w₀ ∈ e.source ∧ e (F w₀) = 0 ∧
      e '' (K ∩ e.source) = cross ∩ e.target ∧ (∀ᶠ t in 𝓝 (0 : ℝ), e (F (α t)) = t) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), e (F (β t)) = t * I := by
  obtain ⟨e₁, h0, he₁⟩ := exists_parametrisation_of_transverse w₀ hα hβ hab
  have he₁0 : e₁ 0 = w₀ := by simp [he₁, hα0, hβ0]
  have hre : ∀ t : ℝ, (e₁.trans F) (t : ℂ) = F (α t) := fun t => by
    change F (e₁ (t : ℂ)) = _
    rw [he₁, ofReal_re, ofReal_im, hβ0, add_sub_cancel_right]
  have him : ∀ t : ℝ, (e₁.trans F) ((t : ℂ) * I) = F (β t) := fun t => by
    change F (e₁ ((t : ℂ) * I)) = _
    rw [he₁]
    simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, mul_im,
      add_zero]
    rw [hα0, add_sub_cancel_left]
  have h0' : (0 : ℂ) ∈ (e₁.trans F).source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨h0, by rw [mem_preimage, he₁0]; exact hw₀⟩
  have key : ∃ e : OpenPartialHomeomorph S ℂ, F w₀ ∈ e.source ∧ e (F w₀) = 0 ∧
      e '' (K ∩ e.source) = cross ∩ e.target ∧ ∀ᶠ z in 𝓝 (0 : ℂ), e ((e₁.trans F) z) = z := by
    refine exists_chart_of_parametrisation (e₁.trans F) h0'
      (by change F (e₁ 0) = _; rw [he₁0]) ?_ ?_
    · have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), F (α z.re) ∈ K := (continuous_re.tendsto 0).eventually hαK
      have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), F (β z.im) ∈ K := (continuous_im.tendsto 0).eventually hβK
      filter_upwards [h1, h2] with z hz1 hz2 hz
      change F (e₁ z) ∈ K
      rcases hz with hz | hz
      · rw [he₁, hz, hα0, add_sub_cancel_left]
        exact hz2
      · rw [he₁, hz, hβ0, add_sub_cancel_right]
        exact hz1
    · intro V hV
      obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hV
      filter_upwards [hK δ hδ] with x hx hxK
      obtain ⟨t, ht, h | h⟩ := hx hxK
      · refine ⟨(t : ℂ), ⟨Or.inr (ofReal_im t), hδV ?_⟩, ?_⟩
        · rw [mem_ball_zero_iff, norm_real]
          exact ht
        · rw [hre, h]
      · refine ⟨(t : ℂ) * I, ⟨Or.inl (by simp), hδV ?_⟩, ?_⟩
        · rw [mem_ball_zero_iff, norm_mul, norm_I, mul_one, norm_real]
          exact ht
        · rw [him, h]
  obtain ⟨e, hpe, hpe0, hKe, hinv⟩ := key
  refine ⟨e, hpe, hpe0, hKe, ?_, ?_⟩
  · have h1 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 0) (𝓝 0) :=
      continuous_ofReal.tendsto' 0 0 ofReal_zero
    filter_upwards [h1.eventually hinv] with t ht
    rw [← hre, ht]
  · have h1 : Tendsto (fun t : ℝ => (t : ℂ) * I) (𝓝 0) (𝓝 0) :=
      (show Continuous fun t : ℝ => (t : ℂ) * I by fun_prop).tendsto' 0 0 (by simp)
    filter_upwards [h1.eventually hinv] with t ht
    rw [← him, ht]

/-- One strand in a chart makes a line: let `F` be a homeomorphism from an open subset of the
plane onto an open subset of `S`, and let `α` be a curve in the plane through the point `w₀` of
the source of `F` at the parameter `0`, with nonzero velocity there, whose image under `F` near
`0` stays in `K`.  If every point of `K` near `F w₀` lies on the image of the curve, at a
parameter as close to `0` as we wish, then near `F w₀` the set `K` looks like the real axis. -/
theorem planarAt_line_of_strand (F : OpenPartialHomeomorph ℂ S) {K : Set S} {α : ℝ → ℂ}
    {a w₀ : ℂ} (hw₀ : w₀ ∈ F.source) (hα : HasStrictDerivAt α a 0) (hα0 : α 0 = w₀) (ha : a ≠ 0)
    (hαK : ∀ᶠ t in 𝓝 (0 : ℝ), F (α t) ∈ K)
    (hK : ∀ δ > 0, ∀ᶠ x in 𝓝 (F w₀), x ∈ K → ∃ t : ℝ, |t| < δ ∧ F (α t) = x) :
    PlanarAt K (F w₀) {z | z.im = 0} := by
  obtain ⟨e₁, h0, he₁⟩ := exists_parametrisation_of_transverse w₀ hα
    (hasStrictDerivAt_add_smul w₀ (I * a)) (im_mul_conj_I_mul_ne_zero ha)
  have he₁0 : e₁ 0 = w₀ := by simp [he₁, hα0]
  have hre : ∀ t : ℝ, (e₁.trans F) (t : ℂ) = F (α t) := fun t => by
    change F (e₁ (t : ℂ)) = _
    rw [he₁, ofReal_re, ofReal_im, zero_smul, add_zero, add_sub_cancel_right]
  have h0' : (0 : ℂ) ∈ (e₁.trans F).source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨h0, by rw [mem_preimage, he₁0]; exact hw₀⟩
  refine planarAt_of_parametrisation (e₁.trans F) h0' (by change F (e₁ 0) = _; rw [he₁0]) ?_ ?_
  · have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), F (α z.re) ∈ K := (continuous_re.tendsto 0).eventually hαK
    filter_upwards [h1] with z hz1 hz
    change F (e₁ z) ∈ K
    rw [he₁, show z.im = 0 from hz, zero_smul, add_zero, add_sub_cancel_right]
    exact hz1
  · intro V hV
    obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hV
    filter_upwards [hK δ hδ] with x hx hxK
    obtain ⟨t, ht, h⟩ := hx hxK
    refine ⟨(t : ℂ), ⟨ofReal_im t, hδV ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff, norm_real]
      exact ht
    · rw [hre, h]

/-- A closed curve returns to a point only near its parameters: let `Γ` be a continuous curve
of period `T > 0` in a Hausdorff space and let every parameter of the point `p` differ by a
multiple of `T` from a member of the finite set `P`.  Then every point of the curve near `p` has
a parameter within `δ` of a member of `P`. -/
theorem eventually_exists_near_of_periodic_of_t2 {X : Type*} [TopologicalSpace X] [T2Space X]
    {Γ : ℝ → X} (hΓ : Continuous Γ) {T : ℝ} (hT : 0 < T) (hper : Function.Periodic Γ T) {p : X}
    (P : Finset ℝ) (hP : ∀ s, Γ s = p → ∃ τ ∈ P, ∃ n : ℤ, s - τ = n * T) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in 𝓝 p, x ∈ range Γ → ∃ τ ∈ P, ∃ t : ℝ, |t| < δ ∧ Γ (τ + t) = x := by
  have hclosed : IsClosed {s : ℝ | ∀ τ ∈ P, ∀ n : ℤ, δ ≤ |s - τ - n * T|} := by
    have h : {s : ℝ | ∀ τ ∈ P, ∀ n : ℤ, δ ≤ |s - τ - n * T|} =
        ⋂ τ ∈ P, ⋂ n : ℤ, {s : ℝ | δ ≤ |s - τ - n * T|} := by
      ext s
      simp only [mem_ofPred_eq, mem_iInter]
    rw [h]
    exact isClosed_biInter fun τ _ => isClosed_iInter fun n =>
      isClosed_le continuous_const (by fun_prop)
  have hcomp : IsCompact (Γ '' (Icc 0 T ∩ {s : ℝ | ∀ τ ∈ P, ∀ n : ℤ, δ ≤ |s - τ - n * T|})) :=
    (isCompact_Icc.inter_right hclosed).image hΓ
  have hp : p ∉ Γ '' (Icc 0 T ∩ {s : ℝ | ∀ τ ∈ P, ∀ n : ℤ, δ ≤ |s - τ - n * T|}) := by
    rintro ⟨s, ⟨_, hs⟩, hsp⟩
    obtain ⟨τ, hτ, n, hn⟩ := hP s hsp
    have := hs τ hτ n
    rw [hn, sub_self, abs_zero] at this
    exact absurd hδ (not_lt.2 this)
  filter_upwards [hcomp.isClosed.isOpen_compl.mem_nhds hp] with x hx hxΓ
  obtain ⟨s, hs, rfl⟩ : x ∈ Γ '' Icc 0 (0 + T) := by
    rw [Function.Periodic.image_Icc hper hT 0]
    exact hxΓ
  rw [zero_add] at hs
  by_contra hcon
  refine hx ⟨s, ⟨hs, fun τ hτ n => ?_⟩, rfl⟩
  by_contra hlt
  refine hcon ⟨τ, hτ, s - τ - n * T, not_le.1 hlt, ?_⟩
  have h := hper.sub_int_mul_eq (x := s) n
  rw [← h]
  congr 1
  ring

end MarkedSurface
