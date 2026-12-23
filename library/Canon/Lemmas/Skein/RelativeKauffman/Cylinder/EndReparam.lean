/-
The relative Kauffman skein module of the cylinder: two parametrisations of a relative link
near its ends.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Defs
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.RectIsotopy
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Two parametrisations of a relative link near its ends

If two relative links of the cylinder agree near the framed points, a parametrisation of the
first is joined, through parametrisations of the same rectangles, to one whose rectangles agree
near their ends with the rectangles of a given parametrisation of the second
(`Skein.RelKauffmanCylinder.exists_reparam_family`).

The proof has three parts.

* The transition germ: two smooth maps of the plane that embed the rectangle `[0, 1] × [-1, 1]`,
  agree on the end edge `s = 0` and have the same image near it differ near that edge by a smooth
  map `Θ` of the plane that fixes the end edge and maps the side edges into the side lines.  The
  map `Θ` is, locally, the composition of the second map, a linear projection and a local
  inverse given by the inverse function theorem; it is extended to the plane by Seeley's
  theorem.
* `Θ` is the last member, near the end edge, of an isotopy of the rectangle that does not move
  the points away from the end edge (`Skein.RelKauffmanCylinder.exists_rect_isotopy`).
* The rectangles of the first link, extended to smooth maps of the plane, are composed with the
  isotopies at their two ends.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-! ## The transition germ between two rectangles with a common end -/

/-- The closed rectangle `[0, 1] × [-1, 1]`. -/
private abbrev rect : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1

/-- The inverse of an injective continuous map on a compact set is uniformly continuous: points
with close images are close. -/
private theorem exists_dist_lt_of_injOn {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {K : Set X} (hK : IsCompact K) {G : X → Y} (hG : ContinuousOn G K) (hi : InjOn G K) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ K, ∀ p' ∈ K, dist (G p) (G p') < δ → dist p p' < ε := by
  set K' : Set (X × X) := (K ×ˢ K) ∩ {x | ε ≤ dist x.1 x.2} with hK'
  have hK'c : IsCompact K' :=
    (hK.prod hK).inter_right (isClosed_le continuous_const (by fun_prop))
  have hf : ContinuousOn (fun x : X × X => dist (G x.1) (G x.2)) K' := by
    exact continuous_dist.comp_continuousOn
      ((hG.comp continuousOn_fst fun x hx => hx.1.1).prodMk
        (hG.comp continuousOn_snd fun x hx => hx.1.2))
  rcases K'.eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, one_pos, fun p hp p' hp' _ => ?_⟩
    by_contra hcon
    have : (p, p') ∈ K' := ⟨⟨hp, hp'⟩, not_lt.1 hcon⟩
    rw [hemp] at this
    exact this
  · obtain ⟨x₀, hx₀, hmin⟩ := hK'c.exists_isMinOn hne hf
    have hne' : x₀.1 ≠ x₀.2 := by
      intro heq
      have h1 : ε ≤ dist x₀.1 x₀.2 := hx₀.2
      rw [heq, dist_self] at h1
      linarith
    have hpos : 0 < dist (G x₀.1) (G x₀.2) :=
      dist_pos.2 fun heq => hne' (hi hx₀.1.1 hx₀.1.2 heq)
    refine ⟨_, hpos, fun p hp p' hp' hlt => ?_⟩
    by_contra hcon
    have hmem : (p, p') ∈ K' := ⟨⟨hp, hp'⟩, not_lt.1 hcon⟩
    have := hmin hmem
    simp only [mem_ofPred_eq] at this
    linarith

/-- If `G ∘ H` agrees with `G'` near a point of a set of unique differentiability and the
derivative of `G'` at the point is injective, so is the derivative of `H`. -/
private theorem injective_fderiv_of_comp_eventuallyEq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G G' : ℝ × ℝ → E} {H : ℝ × ℝ → ℝ × ℝ} {S : Set (ℝ × ℝ)} {q : ℝ × ℝ}
    (hS : UniqueDiffWithinAt ℝ S q) (hq : q ∈ S) (hG : DifferentiableAt ℝ G (H q))
    (hG' : DifferentiableAt ℝ G' q) (hH : DifferentiableAt ℝ H q)
    (heq : ∀ᶠ x in 𝓝[S] q, G (H x) = G' x)
    (hinj : Function.Injective (fderiv ℝ G' q)) : Function.Injective (fderiv ℝ H q) := by
  have h1 : HasFDerivWithinAt (fun x => G (H x)) ((fderiv ℝ G (H q)).comp (fderiv ℝ H q)) S q :=
    (hG.hasFDerivAt.comp q hH.hasFDerivAt).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun x => G (H x)) (fderiv ℝ G' q) S q :=
    hG'.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin hq)
  have h3 := hS.eq h1 h2
  have h4 : Function.Injective ((fderiv ℝ G (H q)).comp (fderiv ℝ H q)) := by
    rw [h3]
    exact hinj
  exact Function.Injective.of_comp (f := fderiv ℝ G (H q)) h4

/-- The rectangle is compact. -/
private theorem isCompact_rect : IsCompact rect := isCompact_Icc.prod isCompact_Icc

/-- A map into the rectangle that lifts a continuous map through an injective continuous map of
the rectangle is continuous. -/
private theorem continuousOn_of_comp_eq {E : Type*} [NormedAddCommGroup E] {G G' : ℝ × ℝ → E}
    (hG : ContinuousOn G rect) (hGi : InjOn G rect) (hG' : Continuous G') {Z : Set (ℝ × ℝ)}
    {Θ₀ : ℝ × ℝ → ℝ × ℝ} (hΘ : ∀ q ∈ Z, Θ₀ q ∈ rect ∧ G (Θ₀ q) = G' q) : ContinuousOn Θ₀ Z := by
  intro q₀ hq₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := exists_dist_lt_of_injOn isCompact_rect hG hGi hε
  have h1 : ∀ᶠ q in 𝓝[Z] q₀, dist (G' q) (G' q₀) < δ :=
    hG'.continuousAt.continuousWithinAt.eventually (Metric.ball_mem_nhds _ hδ)
  filter_upwards [h1, self_mem_nhdsWithin] with q hq hqZ
  refine hδ' _ (hΘ q hqZ).1 _ (hΘ q₀ hq₀).1 ?_
  rw [(hΘ q hqZ).2, (hΘ q₀ hq₀).2]
  exact hq

/-- A continuous lift of a smooth map through a smooth map of the plane with injective
derivative agrees near each point, within its domain, with a smooth map: the composition of
the given map, a linear projection and a local inverse from the inverse function theorem. -/
private theorem exists_contDiffAt_eventuallyEq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {G G' : ℝ × ℝ → E} (hG : ContDiff ℝ ∞ G)
    (hG' : ContDiff ℝ ∞ G') {Z : Set (ℝ × ℝ)} {Θ₀ : ℝ × ℝ → ℝ × ℝ} {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ Z)
    (hGd : Function.Injective (fderiv ℝ G (Θ₀ q₀))) (hΘ : ∀ q ∈ Z, G (Θ₀ q) = G' q)
    (hc : ContinuousWithinAt Θ₀ Z q₀) :
    ∃ H : ℝ × ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ H q₀ ∧ ∀ᶠ q in 𝓝[Z] q₀, Θ₀ q = H q := by
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective
    (fderiv ℝ G (Θ₀ q₀) : ℝ × ℝ →ₗ[ℝ] E) (LinearMap.ker_eq_bot.2 hGd)
  set π : E →L[ℝ] ℝ × ℝ := LinearMap.toContinuousLinearMap π₀ with hπ
  have hπL : π.comp (fderiv ℝ G (Θ₀ q₀)) =
      ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ) := by
    apply ContinuousLinearMap.ext
    intro x
    exact LinearMap.congr_fun hπ₀ x
  have hF : ContDiffAt ℝ ∞ (fun p => π (G p)) (Θ₀ q₀) := (π.contDiff.comp hG).contDiffAt
  have hF' : HasFDerivAt (fun p => π (G p))
      ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ)
      (Θ₀ q₀) := by
    rw [← hπL]
    exact π.hasFDerivAt.comp (Θ₀ q₀) (hG.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set e := hF.toOpenPartialHomeomorph _ hF' hn with he
  refine ⟨fun q => e.symm (π (G' q)), ?_, ?_⟩
  · have h1 : ContDiffAt ℝ ∞ e.symm (π (G (Θ₀ q₀))) := hF.to_localInverse hF' hn
    rw [hΘ q₀ hq₀] at h1
    have h2 : ContDiffAt ℝ ∞ (fun q => π (G' q)) q₀ := (π.contDiff.comp hG').contDiffAt
    exact ContDiffAt.fun_comp q₀ h1 h2
  · have hsrc : e.source ∈ 𝓝 (Θ₀ q₀) :=
      e.open_source.mem_nhds (hF.mem_toOpenPartialHomeomorph_source hF' hn)
    filter_upwards [hc hsrc, self_mem_nhdsWithin] with q hq hqZ
    rw [← hΘ q hqZ]
    exact (e.left_inv hq).symm

/-- **Side edges go to the frontier.**  Let `Θ₀` lift `G'` through `G` on the strip
`[0, η₂] × [-1, 1]`, and let the two rectangles agree in an open set containing `G' q₁`.  If
`Θ₀ q₁` is an interior point of the rectangle, so is `q₁`: otherwise the local diffeomorphism
that `Θ₀` is near `q₁` would take two values twice, at a point outside the rectangle and at a
point of it. -/
private theorem mem_interior_of_transition {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {G G' : ℝ × ℝ → E} (hG : ContDiff ℝ ∞ G)
    (hG' : ContDiff ℝ ∞ G') (hGi : InjOn G rect) (hGi' : InjOn G' rect)
    (hGd : ∀ p ∈ rect, Function.Injective (fderiv ℝ G p))
    (hGd' : ∀ p ∈ rect, Function.Injective (fderiv ℝ G' p)) {W : Set E} (hW : IsOpen W)
    (hGW : G '' rect ∩ W ⊆ G' '' rect) {η₂ : ℝ} (hη₂ : 0 < η₂) (hη₂1 : η₂ ≤ 1)
    {Θ₀ : ℝ × ℝ → ℝ × ℝ}
    (hΘ : ∀ q ∈ Icc (0 : ℝ) η₂ ×ˢ Icc (-1 : ℝ) 1, Θ₀ q ∈ rect ∧ G (Θ₀ q) = G' q) {q₁ : ℝ × ℝ}
    (hq₁ : q₁ ∈ Icc (0 : ℝ) η₂ ×ˢ Icc (-1 : ℝ) 1) (hlt : q₁.1 < η₂) (hW₁ : G' q₁ ∈ W)
    (hint : Θ₀ q₁ ∈ interior rect) : q₁ ∈ interior rect := by
  by_contra hq₁int
  set Z : Set (ℝ × ℝ) := Icc (0 : ℝ) η₂ ×ˢ Icc (-1 : ℝ) 1 with hZ
  have hZsub : Z ⊆ rect := fun q hq => ⟨⟨hq.1.1, hq.1.2.trans hη₂1⟩, hq.2⟩
  have hcont : ContinuousOn Θ₀ Z :=
    continuousOn_of_comp_eq hG.continuous.continuousOn hGi hG'.continuous hΘ
  obtain ⟨H, hH, hHeq⟩ := exists_contDiffAt_eventuallyEq hG hG' hq₁ (hGd _ (hΘ q₁ hq₁).1)
    (fun q hq => (hΘ q hq).2) (hcont q₁ hq₁)
  have hHq₁ : Θ₀ q₁ = H q₁ := hHeq.self_of_nhdsWithin hq₁
  have hZu : UniqueDiffWithinAt ℝ Z q₁ :=
    ((uniqueDiffOn_Icc hη₂).prod (uniqueDiffOn_Icc (by norm_num))) q₁ hq₁
  have hHd : DifferentiableAt ℝ H q₁ := hH.differentiableAt (by simp)
  have hinj : Function.Injective (fderiv ℝ H q₁) := by
    refine injective_fderiv_of_comp_eventuallyEq hZu hq₁
      (hG.differentiable (by simp)).differentiableAt
      (hG'.differentiable (by simp)).differentiableAt hHd ?_ (hGd' q₁ (hZsub hq₁))
    filter_upwards [hHeq, self_mem_nhdsWithin] with q hq hqZ
    rw [← hq]
    exact (hΘ q hqZ).2
  -- the local diffeomorphism
  have hA : HasFDerivAt H (((LinearEquiv.ofInjectiveEndo
      (fderiv ℝ H q₁ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) hinj).toContinuousLinearEquiv :
        (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ) q₁ := by
    have hcoe : (((LinearEquiv.ofInjectiveEndo (fderiv ℝ H q₁ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)
        hinj).toContinuousLinearEquiv : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ) =
        fderiv ℝ H q₁ := by
      apply ContinuousLinearMap.ext
      intro x
      rfl
    rw [hcoe]
    exact hHd.hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set e := hH.toOpenPartialHomeomorph H hA hn with he
  have hsrc : e.source ∈ 𝓝 q₁ :=
    e.open_source.mem_nhds (hH.mem_toOpenPartialHomeomorph_source hA hn)
  -- a radius within which the lift is the local diffeomorphism
  have hev : ∀ᶠ q in 𝓝 q₁, (q ∈ Z → Θ₀ q = H q) ∧ q ∈ e.source ∧ q.1 < η₂ := by
    have h1 : ∀ᶠ q in 𝓝 q₁, q ∈ Z → Θ₀ q = H q := eventually_nhdsWithin_iff.1 hHeq
    have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 q₁, q.1 < η₂ :=
      continuous_fst.continuousAt.eventually (Iio_mem_nhds hlt)
    filter_upwards [h1, hsrc, h2] with q a b c using ⟨a, b, c⟩
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨δ, hδ, hδ'⟩ :=
    exists_dist_lt_of_injOn isCompact_rect hG'.continuous.continuousOn hGi' hρ
  have hHc : ContinuousAt H q₁ := hH.continuousAt
  have hGHc : ContinuousAt (fun x => G (H x)) q₁ :=
    ContinuousAt.comp (g := G) hG.continuous.continuousAt hHc
  have hGH₁ : G (H q₁) = G' q₁ := by
    rw [← hHq₁]
    exact (hΘ q₁ hq₁).2
  have hN : ∀ᶠ x in 𝓝 q₁, x ∈ e.source ∧ H x ∈ interior rect ∧ G (H x) ∈ W ∧
      dist (G (H x)) (G' q₁) < δ := by
    have h1 : ∀ᶠ x in 𝓝 q₁, H x ∈ interior rect :=
      hHc.eventually (isOpen_interior.mem_nhds (hHq₁ ▸ hint))
    have hW₂ : W ∈ 𝓝 (G (H q₁)) := hW.mem_nhds (by rw [hGH₁]; exact hW₁)
    have hball : Metric.ball (G' q₁) δ ∈ 𝓝 (G (H q₁)) := by
      rw [hGH₁]
      exact Metric.ball_mem_nhds _ hδ
    have h2 : ∀ᶠ x in 𝓝 q₁, G (H x) ∈ W := hGHc hW₂
    have h3 : ∀ᶠ x in 𝓝 q₁, dist (G (H x)) (G' q₁) < δ := hGHc hball
    filter_upwards [hsrc, h1, h2, h3] with x a b c d using ⟨a, b, c, d⟩
  -- a point outside the rectangle in that neighbourhood
  obtain ⟨x, hx, hxR⟩ : ∃ x, (x ∈ e.source ∧ H x ∈ interior rect ∧ G (H x) ∈ W ∧
      dist (G (H x)) (G' q₁) < δ) ∧ x ∉ rect := by
    by_contra hcon
    push Not at hcon
    exact hq₁int (mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset hN fun x hx => hcon x hx))
  obtain ⟨hxs, hxi, hxW, hxd⟩ := hx
  obtain ⟨x', hx'R, hx'⟩ := hGW ⟨⟨H x, interior_subset hxi, rfl⟩, hxW⟩
  have hx'd : dist x' q₁ < ρ := hδ' x' hx'R q₁ (hZsub hq₁) (by rw [hx']; exact hxd)
  obtain ⟨hx'eq, hx's, hx'lt⟩ := hρ' hx'd
  have hx'Z : x' ∈ Z := ⟨⟨hx'R.1.1, hx'lt.le⟩, hx'R.2⟩
  have h5 : Θ₀ x' = H x :=
    hGi (hΘ x' hx'Z).1 (interior_subset hxi) (by rw [(hΘ x' hx'Z).2, hx'])
  have h6 : H x' = H x := by rw [← hx'eq hx'Z, h5]
  have h7 : x' = x := e.injOn hx's hxs h6
  exact hxR (h7 ▸ hx'R)

/-- **The transition germ.**  Two smooth maps of the plane that embed the
rectangle with injective derivative, agree along the end edge `s = 0` and have the same image
in an open set containing that edge differ near it by a smooth map `Θ` of the plane that fixes
the end edge, maps the side edges into the side lines, maps a strip along the end edge into the
rectangle and has injective derivative along the end edge. -/
private theorem exists_transition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G G' : ℝ × ℝ → E} (hG : ContDiff ℝ ∞ G) (hG' : ContDiff ℝ ∞ G')
    (hGi : InjOn G rect) (hGi' : InjOn G' rect)
    (hGd : ∀ p ∈ rect, Function.Injective (fderiv ℝ G p))
    (hGd' : ∀ p ∈ rect, Function.Injective (fderiv ℝ G' p))
    (h0 : ∀ t ∈ Icc (-1 : ℝ) 1, G (0, t) = G' (0, t)) {W : Set E} (hW : IsOpen W)
    (hW0 : ∀ t ∈ Icc (-1 : ℝ) 1, G (0, t) ∈ W) (hGW : G '' rect ∩ W = G' '' rect ∩ W) :
    ∃ (η₁ : ℝ) (Θ : ℝ × ℝ → ℝ × ℝ), 0 < η₁ ∧ ContDiff ℝ ∞ Θ ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, Θ (0, t) = (0, t)) ∧
      (∀ s ∈ Icc (0 : ℝ) η₁, (Θ (s, 1)).2 = 1) ∧
      (∀ s ∈ Icc (0 : ℝ) η₁, (Θ (s, -1)).2 = -1) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, Function.Injective (fderiv ℝ Θ (0, t))) ∧
      ∀ s ∈ Icc (0 : ℝ) η₁, ∀ t ∈ Icc (-1 : ℝ) 1,
        Θ (s, t) ∈ rect ∧ G (Θ (s, t)) = G' (s, t) := by
  -- the modulus of the inverse of `G`, the uniform continuity of `G'`, a tube inside `W`
  obtain ⟨δG, hδG, hδG'⟩ := exists_dist_lt_of_injOn isCompact_rect hG.continuous.continuousOn
    hGi (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨δ', hδ', hδ''⟩ : ∃ δ' : ℝ, 0 < δ' ∧ ∀ p ∈ rect, ∀ p' ∈ rect, dist p p' < δ' →
      dist (G' p) (G' p') < δG := by
    have h1 := isCompact_rect.uniformContinuousOn_of_continuous hG'.continuous.continuousOn
    rw [Metric.uniformContinuousOn_iff] at h1
    obtain ⟨δ', h2, h3⟩ := h1 δG hδG
    exact ⟨δ', h2, fun p hp p' hp' h => h3 p hp p' hp' h⟩
  have hedge : IsCompact (({0} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) :=
    isCompact_singleton.prod isCompact_Icc
  obtain ⟨δ₃, hδ₃, hδ₃'⟩ := hedge.exists_thickening_subset_open (hW.preimage hG'.continuous)
    (by
      rintro ⟨s, t⟩ ⟨hs, ht⟩
      have hs0 : s = 0 := hs
      subst hs0
      show G' (0, t) ∈ W
      rw [← h0 t ht]
      exact hW0 t ht)
  set η₂ : ℝ := min (min δ' δ₃) 1 / 2 with hη₂def
  have hη₂ : 0 < η₂ := by positivity
  have hη₂1 : η₂ ≤ 1 := by
    have := min_le_right (min δ' δ₃) 1
    rw [hη₂def]
    linarith
  have hη₂δ' : η₂ < δ' := by
    have h1 := min_le_left (min δ' δ₃) 1
    have h2 := min_le_left δ' δ₃
    have h3 : 0 < min (min δ' δ₃) 1 := by positivity
    rw [hη₂def]
    linarith
  have hη₂δ₃ : η₂ < δ₃ := by
    have h1 := min_le_left (min δ' δ₃) 1
    have h2 := min_le_right δ' δ₃
    have h3 : 0 < min (min δ' δ₃) 1 := by positivity
    rw [hη₂def]
    linarith
  set Z : Set (ℝ × ℝ) := Icc (0 : ℝ) η₂ ×ˢ Icc (-1 : ℝ) 1 with hZ
  have hZsub : Z ⊆ rect := fun q hq => ⟨⟨hq.1.1, hq.1.2.trans hη₂1⟩, hq.2⟩
  have hdist0 : ∀ q ∈ Z, dist q (0, q.2) ≤ η₂ := by
    intro q hq
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg hq.1.1,
      max_eq_left hq.1.1]
    exact hq.1.2
  have hZW : ∀ q ∈ Z, G' q ∈ W := fun q hq =>
    hδ₃' (Metric.mem_thickening_iff.2
      ⟨(0, q.2), ⟨rfl, hq.2⟩, (hdist0 q hq).trans_lt hη₂δ₃⟩)
  have hex : ∀ q ∈ Z, G' q ∈ G '' rect := fun q hq => by
    have h1 : G' q ∈ G' '' rect ∩ W := ⟨⟨q, hZsub hq, rfl⟩, hZW q hq⟩
    rw [← hGW] at h1
    exact h1.1
  -- the lift
  set Θ₀ : ℝ × ℝ → ℝ × ℝ := fun q => Function.invFunOn G rect (G' q) with hΘ₀
  have hΘ : ∀ q ∈ Z, Θ₀ q ∈ rect ∧ G (Θ₀ q) = G' q := fun q hq =>
    ⟨Function.invFunOn_mem (hex q hq), Function.invFunOn_eq (hex q hq)⟩
  have huniq : ∀ q ∈ Z, ∀ p ∈ rect, G p = G' q → Θ₀ q = p := fun q hq p hp h =>
    hGi (hΘ q hq).1 hp ((hΘ q hq).2.trans h.symm)
  have hΘ0 : ∀ t ∈ Icc (-1 : ℝ) 1, Θ₀ (0, t) = (0, t) := fun t ht =>
    huniq _ ⟨⟨le_rfl, hη₂.le⟩, ht⟩ _ ⟨⟨le_rfl, zero_le_one⟩, ht⟩ (h0 t ht)
  have hnear : ∀ q ∈ Z, dist (Θ₀ q) (0, q.2) < 1 / 2 := by
    intro q hq
    have hq0 : ((0 : ℝ), q.2) ∈ rect := ⟨⟨le_rfl, zero_le_one⟩, hq.2⟩
    refine hδG' _ (hΘ q hq).1 _ hq0 ?_
    rw [(hΘ q hq).2, h0 q.2 hq.2]
    exact hδ'' q (hZsub hq) _ hq0 ((hdist0 q hq).trans_lt hη₂δ')
  have hcont : ContinuousOn Θ₀ Z :=
    continuousOn_of_comp_eq hG.continuous.continuousOn hGi hG'.continuous hΘ
  have hsmooth : ContDiffOn ℝ ∞ Θ₀ Z := by
    intro q₀ hq₀
    obtain ⟨H, hH, hHeq⟩ := exists_contDiffAt_eventuallyEq hG hG' hq₀ (hGd _ (hΘ q₀ hq₀).1)
      (fun q hq => (hΘ q hq).2) (hcont q₀ hq₀)
    exact hH.contDiffWithinAt.congr_of_eventuallyEq hHeq (hHeq.self_of_nhdsWithin hq₀)
  -- the side edges
  have hside : ∀ s ∈ Ioo (0 : ℝ) η₂, ∀ t : ℝ, t = 1 ∨ t = -1 → (Θ₀ (s, t)).2 = t := by
    intro s hs t ht
    have hq : ((s, t) : ℝ × ℝ) ∈ Z :=
      ⟨⟨hs.1.le, hs.2.le⟩, by rcases ht with rfl | rfl <;> norm_num⟩
    have hnot : ((s, t) : ℝ × ℝ) ∉ interior rect := by
      rw [interior_prod_eq, interior_Icc, interior_Icc]
      rintro ⟨-, h2⟩
      rcases ht with rfl | rfl
      · exact lt_irrefl _ h2.2
      · exact lt_irrefl _ h2.1
    have hnot' : Θ₀ (s, t) ∉ interior rect := fun hint =>
      hnot (mem_interior_of_transition hG hG' hGi hGi' hGd hGd' hW
        (hGW ▸ inter_subset_left) hη₂ hη₂1 hΘ hq hs.2 (hZW _ hq) hint)
    have hmem := (hΘ _ hq).1
    have hne0 : (Θ₀ (s, t)).1 ≠ 0 := by
      intro h1
      have h2 : G' (s, t) = G' (0, (Θ₀ (s, t)).2) := by
        rw [← (hΘ _ hq).2, ← h0 _ hmem.2]
        exact congrArg G (Prod.ext h1 rfl)
      have h3 := hGi' (hZsub hq)
        (show ((0 : ℝ), (Θ₀ (s, t)).2) ∈ rect from ⟨⟨le_rfl, zero_le_one⟩, hmem.2⟩) h2
      exact hs.1.ne' (congrArg Prod.fst h3)
    have hd := hnear _ hq
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero] at hd
    have hd1 := abs_lt.1 hd.1
    have hd2 := abs_lt.1 hd.2
    rw [interior_prod_eq, interior_Icc, interior_Icc] at hnot'
    by_contra hne
    apply hnot'
    refine ⟨⟨lt_of_le_of_ne hmem.1.1 (Ne.symm hne0), by linarith⟩, ?_⟩
    rcases ht with rfl | rfl
    · exact ⟨by linarith, lt_of_le_of_ne hmem.2.2 hne⟩
    · exact ⟨lt_of_le_of_ne hmem.2.1 (Ne.symm hne), by linarith⟩
  -- the extension to the plane
  set η₁ : ℝ := η₂ / 2 with hη₁def
  have hη₁ : 0 < η₁ := by positivity
  have hη₁₂ : η₁ < η₂ := by rw [hη₁def]; linarith
  have hscale : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (η₁ * p.1, p.2)) := by fun_prop
  have hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Θ₀ (η₁ * p.1, p.2)) rect :=
    hsmooth.comp hscale.contDiffOn fun p hp =>
      ⟨⟨mul_nonneg hη₁.le hp.1.1, by nlinarith [hp.1.1, hp.1.2]⟩, hp.2⟩
  obtain ⟨g, hg, hgf⟩ := SeeleyExtension.exists_contDiff_extension_rect_of_contDiffOn _ hf
  have hZ₁ : ∀ q ∈ Icc (0 : ℝ) η₁ ×ˢ Icc (-1 : ℝ) 1, q ∈ Z ∧ g (q.1 / η₁, q.2) = Θ₀ q := by
    intro q hq
    have hmem : ((q.1 / η₁, q.2) : ℝ × ℝ) ∈ rect :=
      ⟨⟨div_nonneg hq.1.1 hη₁.le, (div_le_one hη₁).2 hq.1.2⟩, hq.2⟩
    refine ⟨⟨⟨hq.1.1, hq.1.2.trans hη₁₂.le⟩, hq.2⟩, ?_⟩
    rw [hgf _ hmem]
    simp only
    rw [mul_div_cancel₀ _ hη₁.ne']
  have hΘs : ContDiff ℝ ∞ (fun p : ℝ × ℝ => g (p.1 / η₁, p.2)) := hg.comp (by fun_prop)
  refine ⟨η₁, fun p => g (p.1 / η₁, p.2), hη₁, hΘs, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have h1 := hZ₁ (0, t) ⟨⟨le_rfl, hη₁.le⟩, ht⟩
    exact h1.2.trans (hΘ0 t ht)
  · intro s hs
    have h1 := hZ₁ (s, 1) ⟨hs, by norm_num⟩
    show (g (s / η₁, 1)).2 = 1
    rw [h1.2]
    rcases hs.1.eq_or_lt with h2 | h2
    · rw [← h2, hΘ0 1 (by norm_num)]
    · exact hside s ⟨h2, hs.2.trans_lt hη₁₂⟩ 1 (Or.inl rfl)
  · intro s hs
    have h1 := hZ₁ (s, -1) ⟨hs, by norm_num⟩
    show (g (s / η₁, -1)).2 = -1
    rw [h1.2]
    rcases hs.1.eq_or_lt with h2 | h2
    · rw [← h2, hΘ0 (-1) (by norm_num)]
    · exact hside s ⟨h2, hs.2.trans_lt hη₁₂⟩ (-1) (Or.inr rfl)
  · intro t ht
    have hq : ((0 : ℝ), t) ∈ Icc (0 : ℝ) η₁ ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨le_rfl, hη₁.le⟩, ht⟩
    have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) η₁ ×ˢ Icc (-1 : ℝ) 1) (0, t) :=
      ((uniqueDiffOn_Icc hη₁).prod (uniqueDiffOn_Icc (by norm_num))) _ hq
    refine injective_fderiv_of_comp_eventuallyEq (G := G) (G' := G') hu hq
      (hG.differentiable (by simp)).differentiableAt
      (hG'.differentiable (by simp)).differentiableAt
      (hΘs.differentiable (by simp)).differentiableAt ?_
      (hGd' _ ⟨⟨le_rfl, zero_le_one⟩, ht⟩)
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [(hZ₁ x hx).2]
    exact (hΘ x (hZ₁ x hx).1).2
  · intro s hs t ht
    have h1 := hZ₁ (s, t) ⟨hs, ht⟩
    show g (s / η₁, t) ∈ rect ∧ G (g (s / η₁, t)) = G' (s, t)
    rw [h1.2]
    exact hΘ _ h1.1

/-! ## Diffeomorphisms of the rectangle -/

/-- The rectangle has unique derivatives. -/
private theorem uniqueDiffOn_rect : UniqueDiffOn ℝ rect :=
  (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))

/-- The turn of the rectangle that exchanges its two ends. -/
private def flip (p : ℝ × ℝ) : ℝ × ℝ := (1 - p.1, -p.2)

/-- The turn is an involution. -/
private theorem flip_flip (p : ℝ × ℝ) : flip (flip p) = p := by simp [flip]

/-- The turn maps the rectangle into itself. -/
private theorem flip_mem {p : ℝ × ℝ} (hp : p ∈ rect) : flip p ∈ rect :=
  ⟨⟨sub_nonneg.2 hp.1.2, sub_le_self _ hp.1.1⟩, ⟨neg_le_neg hp.2.2, neg_le.2 hp.2.1⟩⟩

/-- The turn is smooth. -/
private theorem contDiff_flip : ContDiff ℝ ∞ flip := by
  unfold flip
  fun_prop

/-- The derivative of the turn is minus the identity. -/
private theorem hasFDerivAt_flip (p : ℝ × ℝ) :
    HasFDerivAt flip (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) p := by
  have h : flip = fun q : ℝ × ℝ => ((1 : ℝ), (0 : ℝ)) - q := by
    funext q
    exact Prod.ext (by simp [flip]) (by simp [flip])
  rw [h]
  exact (hasFDerivAt_id p).const_sub _

/-- A smooth bijection of the rectangle onto itself with injective derivative. -/
private structure IsRectDiffeo (φ : ℝ × ℝ → ℝ × ℝ) : Prop where
  /-- A bijection of the rectangle. -/
  bijOn : BijOn φ rect rect
  /-- Smooth on the rectangle. -/
  contDiffOn : ContDiffOn ℝ ∞ φ rect
  /-- With injective derivative. -/
  injective : ∀ p ∈ rect, Function.Injective (fderivWithin ℝ φ rect p)

/-- Diffeomorphisms of the rectangle compose. -/
private theorem IsRectDiffeo.comp {φ ψ : ℝ × ℝ → ℝ × ℝ} (hφ : IsRectDiffeo φ)
    (hψ : IsRectDiffeo ψ) : IsRectDiffeo (fun p => φ (ψ p)) where
  bijOn := hφ.bijOn.comp hψ.bijOn
  contDiffOn := hφ.contDiffOn.comp hψ.contDiffOn hψ.bijOn.mapsTo
  injective p hp := by
    have h1 := ((hφ.contDiffOn.differentiableOn (by simp)) _
      (hψ.bijOn.mapsTo hp)).hasFDerivWithinAt
    have h2 := ((hψ.contDiffOn.differentiableOn (by simp)) _ hp).hasFDerivWithinAt
    have h3 := (h1.comp p h2 hψ.bijOn.mapsTo).fderivWithin (uniqueDiffOn_rect p hp)
    change Function.Injective (fderivWithin ℝ (φ ∘ ψ) rect p)
    rw [h3]
    exact (hφ.injective _ (hψ.bijOn.mapsTo hp)).comp (hψ.injective p hp)

/-- The turn is a diffeomorphism of the rectangle. -/
private theorem isRectDiffeo_flip : IsRectDiffeo flip where
  bijOn := ⟨fun p hp => flip_mem hp, fun p _ q _ h => by rw [← flip_flip p, h, flip_flip],
    fun p hp => ⟨flip p, flip_mem hp, flip_flip p⟩⟩
  contDiffOn := contDiff_flip.contDiffOn
  injective p hp := by
    rw [(hasFDerivAt_flip p).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_rect p hp)]
    intro x y hxy
    simpa using hxy

/-- The conclusion of `exists_rect_isotopy`: a smooth family of diffeomorphisms of the rectangle
that starts at
the identity, fixes the end edge `s = 0` and does not move the points with `s ≥ η₀` or
`s ≥ 1/2`. -/
private structure IsRectIsotopy (η₀ : ℝ) (Φ : ℝ → ℝ × ℝ → ℝ × ℝ) : Prop where
  /-- Smooth in the time jointly with the point. -/
  contDiffOn : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Φ q.1 q.2) (univ ×ˢ rect)
  /-- It starts at the identity. -/
  zero : ∀ p ∈ rect, Φ 0 p = p
  /-- Its members are diffeomorphisms of the rectangle. -/
  diffeo : ∀ u ∈ Icc (0 : ℝ) 1, IsRectDiffeo (Φ u)
  /-- The end edge is fixed. -/
  edge : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, Φ u (0, t) = (0, t)
  /-- Nothing moves away from the end edge. -/
  fix : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
    η₀ ≤ s ∨ 1 / 2 ≤ s → Φ u (s, t) = (s, t)

/-- A member of such a family keeps the half `s ≤ 1/2` of the rectangle. -/
private theorem IsRectIsotopy.fst_le_half {η₀ : ℝ} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ}
    (h : IsRectIsotopy η₀ Φ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ} (hp : p ∈ rect)
    (h2 : p.1 ≤ 1 / 2) : (Φ u p).1 ≤ 1 / 2 := by
  by_contra hlt
  have hm := (h.diffeo u hu).bijOn.mapsTo hp
  have h3 : Φ u (Φ u p) = Φ u p :=
    h.fix u hu (Φ u p).1 hm.1 (Φ u p).2 hm.2 (Or.inr (not_le.1 hlt).le)
  have h4 : Φ u p = p := (h.diffeo u hu).bijOn.injOn hm hp h3
  rw [h4] at hlt
  exact hlt h2

/-- The values of the smooth step lie in `[0, 1]`. -/
private theorem smoothTransition_mem (u : ℝ) : Real.smoothTransition u ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩

/-- The reparametrisation of the rectangle made of two isotopies, the first acting near the end
`s = 0` and the second, conjugated by the turn, near the end `s = 1`; the time is clamped by a
smooth step. -/
private def twoEnd (Φ₀ Φ₁ : ℝ → ℝ × ℝ → ℝ × ℝ) (u : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  Φ₀ (Real.smoothTransition u) (flip (Φ₁ (Real.smoothTransition u) (flip p)))

section twoEnd

variable {η₀ : ℝ} {Φ₀ Φ₁ : ℝ → ℝ × ℝ → ℝ × ℝ}

/-- The two-ended reparametrisation is a diffeomorphism of the rectangle at every time. -/
private theorem isRectDiffeo_twoEnd (h₀ : IsRectIsotopy η₀ Φ₀) (h₁ : IsRectIsotopy η₀ Φ₁)
    (u : ℝ) : IsRectDiffeo (twoEnd Φ₀ Φ₁ u) :=
  (h₀.diffeo _ (smoothTransition_mem u)).comp
    (isRectDiffeo_flip.comp ((h₁.diffeo _ (smoothTransition_mem u)).comp isRectDiffeo_flip))

/-- The two-ended reparametrisation is smooth in the time jointly with the point. -/
private theorem contDiffOn_twoEnd (h₀ : IsRectIsotopy η₀ Φ₀) (h₁ : IsRectIsotopy η₀ Φ₁) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => twoEnd Φ₀ Φ₁ q.1 q.2) (univ ×ˢ rect) := by
  have hc : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => Real.smoothTransition q.1) :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => (Real.smoothTransition q.1, flip q.2))
      (univ ×ˢ rect) := (hc.prodMk (contDiff_flip.comp contDiff_snd)).contDiffOn
  have h2 : ContDiffOn ℝ ∞
      (fun q : ℝ × ℝ × ℝ => Φ₁ (Real.smoothTransition q.1) (flip q.2)) (univ ×ˢ rect) :=
    h₁.contDiffOn.comp h1 fun q hq => ⟨mem_univ _, flip_mem hq.2⟩
  have h3 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ =>
      (Real.smoothTransition q.1, flip (Φ₁ (Real.smoothTransition q.1) (flip q.2))))
      (univ ×ˢ rect) := hc.contDiffOn.prodMk (contDiff_flip.comp_contDiffOn h2)
  exact h₀.contDiffOn.comp h3 fun q hq => ⟨mem_univ _,
    flip_mem ((h₁.diffeo _ (smoothTransition_mem _)).bijOn.mapsTo (flip_mem hq.2))⟩

/-- At time `0` the two-ended reparametrisation is the identity. -/
private theorem twoEnd_zero (h₀ : IsRectIsotopy η₀ Φ₀) (h₁ : IsRectIsotopy η₀ Φ₁) {p : ℝ × ℝ}
    (hp : p ∈ rect) : twoEnd Φ₀ Φ₁ 0 p = p := by
  rw [twoEnd, Real.smoothTransition.zero, h₁.zero _ (flip_mem hp), flip_flip, h₀.zero _ hp]

/-- In the half `s ≤ 1/2` the two-ended reparametrisation is the first isotopy. -/
private theorem twoEnd_of_le_half (h₁ : IsRectIsotopy η₀ Φ₁) (u : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ rect) (h2 : p.1 ≤ 1 / 2) :
    twoEnd Φ₀ Φ₁ u p = Φ₀ (Real.smoothTransition u) p := by
  have hm := flip_mem hp
  have h3 : Φ₁ (Real.smoothTransition u) (flip p) = flip p :=
    h₁.fix _ (smoothTransition_mem u) (flip p).1 hm.1 (flip p).2 hm.2
      (Or.inr (by simp only [flip]; linarith))
  rw [twoEnd, h3, flip_flip]

/-- In the half `s ≥ 1/2` the two-ended reparametrisation is the second isotopy conjugated by
the turn. -/
private theorem twoEnd_of_half_le (h₀ : IsRectIsotopy η₀ Φ₀) (h₁ : IsRectIsotopy η₀ Φ₁) (u : ℝ)
    {p : ℝ × ℝ} (hp : p ∈ rect) (h2 : 1 / 2 ≤ p.1) :
    twoEnd Φ₀ Φ₁ u p = flip (Φ₁ (Real.smoothTransition u) (flip p)) := by
  have hu := smoothTransition_mem u
  have hm := flip_mem hp
  have hm' := (h₁.diffeo _ hu).bijOn.mapsTo hm
  have h3 : (Φ₁ (Real.smoothTransition u) (flip p)).1 ≤ 1 / 2 :=
    h₁.fst_le_half hu hm (by simp only [flip]; linarith)
  have hm'' := flip_mem hm'
  have h4 : (flip (Φ₁ (Real.smoothTransition u) (flip p))).1 =
      1 - (Φ₁ (Real.smoothTransition u) (flip p)).1 := rfl
  exact h₀.fix _ hu (flip (Φ₁ (Real.smoothTransition u) (flip p))).1 hm''.1
    (flip (Φ₁ (Real.smoothTransition u) (flip p))).2 hm''.2 (Or.inr (by rw [h4]; linarith))

/-- The two-ended reparametrisation does not move the points away from the two ends. -/
private theorem twoEnd_fix (h₀ : IsRectIsotopy η₀ Φ₀) (h₁ : IsRectIsotopy η₀ Φ₁) (hη₀ : 0 < η₀)
    (u : ℝ) {s t : ℝ} (hs : η₀ ≤ s) (hs' : s ≤ 1 - η₀) (ht : t ∈ Icc (-1 : ℝ) 1) :
    twoEnd Φ₀ Φ₁ u (s, t) = (s, t) := by
  have hu := smoothTransition_mem u
  have hp : ((s, t) : ℝ × ℝ) ∈ rect := ⟨⟨by linarith, by linarith⟩, ht⟩
  have hm := flip_mem hp
  have h3 : Φ₁ (Real.smoothTransition u) (flip (s, t)) = flip (s, t) :=
    h₁.fix _ hu (flip (s, t)).1 hm.1 (flip (s, t)).2 hm.2
      (Or.inl (by simp only [flip]; linarith))
  rw [twoEnd, h3, flip_flip]
  exact h₀.fix _ hu s hp.1 t ht (Or.inl hs)

/-- The two-ended reparametrisation fixes the end edge `s = 0`. -/
private theorem twoEnd_edge_zero (h₀ : IsRectIsotopy η₀ Φ₀) (h₁ : IsRectIsotopy η₀ Φ₁) (u : ℝ)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : twoEnd Φ₀ Φ₁ u (0, t) = (0, t) := by
  rw [twoEnd_of_le_half h₁ u ⟨⟨le_rfl, zero_le_one⟩, ht⟩ (by norm_num)]
  exact h₀.edge _ (smoothTransition_mem u) t ht

/-- The two-ended reparametrisation fixes the end edge `s = 1`. -/
private theorem twoEnd_edge_one (h₀ : IsRectIsotopy η₀ Φ₀) (h₁ : IsRectIsotopy η₀ Φ₁) (u : ℝ)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : twoEnd Φ₀ Φ₁ u (1, t) = (1, t) := by
  rw [twoEnd_of_half_le h₀ h₁ u ⟨⟨zero_le_one, le_rfl⟩, ht⟩ (by norm_num)]
  have h3 : flip ((1 : ℝ), t) = (0, -t) := by simp [flip]
  rw [h3, h₁.edge _ (smoothTransition_mem u) (-t) ⟨neg_le_neg ht.2, neg_le.2 ht.1⟩]
  simp [flip]

end twoEnd

/-! ## The ends of the rectangles of a relative link -/

section link

variable {k n m : ℕ} {ξ : Fin k → ℝ → E3} {b : Fin n → ℝ × ℝ → E3} {a : Fin m → ℝ × ℝ → E3}

/-- The rectangles of a relative link are smooth on the closed rectangle. -/
private theorem contDiffOn_arc (h : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a) (j : Fin m) :
    ContDiffOn ℝ ∞ (a j) rect :=
  contMDiffOn_iff_contDiffOn.1 (h.2.2.1 j)

/-- The derivative of a smooth map of the plane that agrees on the rectangle with a rectangle of
a relative link is injective at the points of the rectangle. -/
private theorem injective_fderiv_ext (h : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a) (j : Fin m)
    {f : ℝ × ℝ → E3} (hf : ContDiff ℝ ∞ f) (heq : ∀ p ∈ rect, f p = a j p) {q : ℝ × ℝ}
    (hq : q ∈ rect) : Function.Injective (fderiv ℝ f q) := by
  have h1 : fderivWithin ℝ f rect q = fderiv ℝ f q :=
    (hf.differentiable (by simp)).differentiableAt.fderivWithin (uniqueDiffOn_rect q hq)
  have h2 : fderivWithin ℝ f rect q = fderivWithin ℝ (a j) rect q :=
    fderivWithin_congr heq (heq q hq)
  have h3 := h.2.2.2.1 j q hq
  rw [mfderivWithin_eq_fderivWithin] at h3
  rw [← h1, h2]
  exact h3

/-- The rectangle read from one of its ends is the rectangle after the turn, or as it is. -/
private def turn (e : Bool) (p : ℝ × ℝ) : ℝ × ℝ := if e then flip p else p

/-- The rectangle read from one of its ends. -/
private theorem endGerm_eq (a : Fin m → ℝ × ℝ → E3) (j : Fin m) (e : Bool) (p : ℝ × ℝ) :
    endGerm a j e p = a j (turn e p) := by
  cases e <;> rfl

/-- Reading from an end twice gives the rectangle back. -/
private theorem turn_turn (e : Bool) (p : ℝ × ℝ) : turn e (turn e p) = p := by
  cases e
  · rfl
  · exact flip_flip p

/-- Reading from an end keeps the rectangle. -/
private theorem turn_mem (e : Bool) {p : ℝ × ℝ} (hp : p ∈ rect) : turn e p ∈ rect := by
  cases e
  · exact hp
  · exact flip_mem hp

/-- Reading from an end is smooth. -/
private theorem contDiff_turn (e : Bool) : ContDiff ℝ ∞ (turn e) := by
  cases e
  · exact contDiff_id
  · exact contDiff_flip

/-- Reading from an end has injective derivative. -/
private theorem injective_fderiv_turn (e : Bool) (p : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (turn e) p) := by
  cases e
  · rw [show turn false = id from rfl, fderiv_id]
    exact Function.injective_id
  · rw [show turn true = flip from rfl, (hasFDerivAt_flip p).fderiv]
    intro x y hxy
    simpa using hxy

/-- Every end of a rectangle of a relative link runs through a framed point against its
direction. -/
private theorem exists_endGerm_eq (h : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a) (j : Fin m)
    (e : Bool) : ∃ i, ∀ t ∈ Icc (-1 : ℝ) 1, endGerm a j e (0, t) = ξ i (-t) := by
  obtain ⟨i, i', hii⟩ := h.2.2.2.2.2.2.2.1 j
  cases e
  · exact ⟨i, fun t ht => (hii t ht).1⟩
  · refine ⟨i', fun t ht => ?_⟩
    have h1 := (hii (-t) ⟨neg_le_neg ht.2, neg_le.2 ht.1⟩).2
    simpa [endGerm] using h1

/-- Every framed point is run through by an end of a rectangle of a relative link. -/
private theorem exists_end_of_framedPoint (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    (h : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a) (i : Fin k) :
    ∃ j e, ∀ t ∈ Icc (-1 : ℝ) 1, endGerm a j e (0, t) = ξ i (-t) := by
  have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have h00' : (-0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  obtain ⟨j, hj⟩ := h.2.2.2.2.2.2.2.2 i
  rcases hj with hj | hj
  · obtain ⟨i₀, hi₀⟩ := exists_endGerm_eq h j false
    have h1 : ξ i₀ (-0) = ξ i 0 := by
      rw [← hi₀ 0 h00]
      exact hj
    have h2 := (hξ.2.2.1 i₀ i (-0) h00' 0 h00 h1).1
    subst h2
    exact ⟨j, false, hi₀⟩
  · obtain ⟨i₀, hi₀⟩ := exists_endGerm_eq h j true
    have h1 : ξ i₀ (-0) = ξ i 0 := by
      rw [← hi₀ 0 h00, ← hj]
      simp [endGerm]
    have h2 := (hξ.2.2.1 i₀ i (-0) h00' 0 h00 h1).1
    subst h2
    exact ⟨j, true, hi₀⟩

/-- Two ends of rectangles of a relative link with the same centre are the same end. -/
private theorem end_unique (h : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a) {j₁ j₂ : Fin m}
    {e₁ e₂ : Bool} (heq : endGerm a j₁ e₁ (0, 0) = endGerm a j₂ e₂ (0, 0)) :
    j₁ = j₂ ∧ e₁ = e₂ := by
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ rect := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_, ?_⟩ <;> norm_num
  rw [endGerm_eq, endGerm_eq] at heq
  obtain ⟨hj, hp⟩ := h.2.2.2.2.1 j₁ j₂ _ (turn_mem e₁ h00) _ (turn_mem e₂ h00) heq
  refine ⟨hj, ?_⟩
  have h1 : ∀ e : Bool, (turn e (0, 0)).1 = if e then 1 else 0 := by
    intro e
    cases e <;> simp [turn, flip]
  have h2 := congrArg Prod.fst hp
  rw [h1, h1] at h2
  cases e₁ <;> cases e₂ <;> simp_all

/-- The rest of a relative link: its annuli and all its rectangles but the `j`-th. -/
private def restSet (b : Fin n → ℝ × ℝ → E3) (a : Fin m → ℝ × ℝ → E3) (j : Fin m) : Set E3 :=
  bandSet b ∪ ⋃ j₁ ∈ {j₁ : Fin m | j₁ ≠ j}, a j₁ '' rect

/-- The rest of a relative link is closed. -/
private theorem isClosed_restSet (h : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a) (j : Fin m) :
    IsClosed (restSet b a j) := by
  refine IsClosed.union ?_ ?_
  · rw [bandSet_eq_iUnion]
    exact isClosed_iUnion_of_finite fun i => (h.1.isCompact_band i).isClosed
  · exact (Set.toFinite _).isClosed_biUnion fun j' _ =>
      (isCompact_rect.image_of_continuousOn (contDiffOn_arc h j').continuousOn).isClosed

/-- A rectangle of a relative link does not meet the rest of the link. -/
private theorem notMem_restSet (h : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a) {j : Fin m} {x : E3}
    (hx : x ∈ a j '' rect) : x ∉ restSet b a j := by
  obtain ⟨p, hp, rfl⟩ := hx
  rintro (hx | hx)
  · obtain ⟨i, s, t, ht, hbx⟩ := hx
    exact h.2.2.2.2.2.1 i j s t ht p hp hbx
  · obtain ⟨j₁, hj₁, p', hp', heq⟩ := mem_iUnion₂.1 hx
    exact hj₁ (h.2.2.2.2.1 j₁ j p' hp' p hp heq).1

/-- A point of a relative link lies on a given rectangle or in the rest of the link. -/
private theorem mem_or_mem_restSet (b : Fin n → ℝ × ℝ → E3) (a : Fin m → ℝ × ℝ → E3)
    (j : Fin m) {x : E3} (hx : x ∈ bandSet b ∪ arcSet a) :
    x ∈ a j '' rect ∨ x ∈ restSet b a j := by
  rcases hx with hx | ⟨j₁, s, t, hs0, hs1, ht, rfl⟩
  · exact Or.inr (Or.inl hx)
  · have hp : ((s, t) : ℝ × ℝ) ∈ rect := ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩
    by_cases hj : j₁ = j
    · subst hj
      exact Or.inl ⟨_, hp, rfl⟩
    · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨j₁, hj, _, hp, rfl⟩))

/-- A rectangle of a family lies in the set swept out by the family. -/
private theorem image_subset_arcSet (a : Fin m → ℝ × ℝ → E3) (j : Fin m) :
    a j '' rect ⊆ arcSet a := by
  rintro x ⟨p, hp, rfl⟩
  exact ⟨j, p.1, p.2, hp.1.1, hp.1.2, abs_le.2 hp.2, rfl⟩

/-- **One end.**  For an end of a rectangle of the first link and an end of a rectangle of the
second link that run through the same framed point there is an isotopy of the rectangle whose
last member carries, near the end edge, the second rectangle to the first. -/
private theorem exists_end_isotopy {n' m' : ℕ} {b' : Fin n' → ℝ × ℝ → E3}
    {a' : Fin m' → ℝ × ℝ → E3} (h : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a)
    (h' : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b' a') {U : Set E3} (hU : IsOpen U)
    (hagree : (bandSet b ∪ arcSet a) ∩ U = (bandSet b' ∪ arcSet a') ∩ U) {η₀ : ℝ}
    (hη₀ : 0 < η₀) (j : Fin m) (e : Bool) (j' : Fin m') (e' : Bool)
    (hmatch : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm a j e (0, t) = endGerm a' j' e' (0, t))
    (hedgeU : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm a j e (0, t) ∈ U) :
    ∃ (η : ℝ) (Φ : ℝ → ℝ × ℝ → ℝ × ℝ), 0 < η ∧ η ≤ η₀ ∧ 2 * η ≤ 1 ∧ IsRectIsotopy η₀ Φ ∧
      ∀ s ∈ Icc (0 : ℝ) η, ∀ t ∈ Icc (-1 : ℝ) 1,
        Φ 1 (s, t) ∈ rect ∧ endGerm a j e (Φ 1 (s, t)) = endGerm a' j' e' (s, t) := by
  obtain ⟨f, hf, hfeq⟩ :=
    SeeleyExtension.exists_contDiff_extension_rect_of_contDiffOn _ (contDiffOn_arc h j)
  obtain ⟨f', hf', hfeq'⟩ :=
    SeeleyExtension.exists_contDiff_extension_rect_of_contDiffOn _ (contDiffOn_arc h' j')
  -- the two rectangles read from their ends, as smooth maps of the plane
  have key : ∀ {m₁ n₁ : ℕ} {b₁ : Fin n₁ → ℝ × ℝ → E3} {a₁ : Fin m₁ → ℝ × ℝ → E3}
      (_ : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b₁ a₁) (j₁ : Fin m₁) (e₁ : Bool) {f₁ : ℝ × ℝ → E3}
      (_ : ContDiff ℝ ∞ f₁) (_ : ∀ p ∈ rect, f₁ p = a₁ j₁ p),
      ContDiff ℝ ∞ (fun p => f₁ (turn e₁ p)) ∧
      (∀ p ∈ rect, f₁ (turn e₁ p) = endGerm a₁ j₁ e₁ p) ∧
      InjOn (fun p => f₁ (turn e₁ p)) rect ∧
      (∀ p ∈ rect, Function.Injective (fderiv ℝ (fun p => f₁ (turn e₁ p)) p)) ∧
      (fun p => f₁ (turn e₁ p)) '' rect = a₁ j₁ '' rect := by
    intro m₁ n₁ b₁ a₁ h₁ j₁ e₁ f₁ hf₁ hfeq₁
    have hval : ∀ p ∈ rect, f₁ (turn e₁ p) = a₁ j₁ (turn e₁ p) := fun p hp =>
      hfeq₁ _ (turn_mem e₁ hp)
    refine ⟨hf₁.comp (contDiff_turn e₁), fun p hp => ?_, fun p hp p' hp' heq => ?_,
      fun p hp => ?_, ?_⟩
    · rw [endGerm_eq]
      exact hval p hp
    · have h2 : a₁ j₁ (turn e₁ p) = a₁ j₁ (turn e₁ p') := by
        rw [← hval p hp, ← hval p' hp']
        exact heq
      have h3 := (h₁.2.2.2.2.1 j₁ j₁ _ (turn_mem e₁ hp) _ (turn_mem e₁ hp') h2).2
      rw [← turn_turn e₁ p, h3, turn_turn]
    · have h2 : fderiv ℝ (fun p => f₁ (turn e₁ p)) p =
          (fderiv ℝ f₁ (turn e₁ p)).comp (fderiv ℝ (turn e₁) p) :=
        fderiv_comp p (hf₁.differentiable (by simp)).differentiableAt
          ((contDiff_turn e₁).differentiable (by simp)).differentiableAt
      rw [h2]
      exact (injective_fderiv_ext h₁ j₁ hf₁ hfeq₁ (turn_mem e₁ hp)).comp
        (injective_fderiv_turn e₁ p)
    · ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨turn e₁ p, turn_mem e₁ hp, (hval p hp).symm⟩
      · rintro ⟨p, hp, rfl⟩
        refine ⟨turn e₁ p, turn_mem e₁ hp, ?_⟩
        show f₁ (turn e₁ (turn e₁ p)) = a₁ j₁ p
        rw [hval _ (turn_mem e₁ hp), turn_turn]
  obtain ⟨hG, hGa, hGi, hGd, hGimg⟩ := key h j e hf hfeq
  obtain ⟨hG', hGa', hGi', hGd', hGimg'⟩ := key h' j' e' hf' hfeq'
  have hedge : ∀ t ∈ Icc (-1 : ℝ) 1, ((0 : ℝ), t) ∈ rect := fun t ht =>
    ⟨⟨le_rfl, zero_le_one⟩, ht⟩
  have h0 : ∀ t ∈ Icc (-1 : ℝ) 1, f (turn e (0, t)) = f' (turn e' (0, t)) := fun t ht => by
    rw [hGa _ (hedge t ht), hGa' _ (hedge t ht)]
    exact hmatch t ht
  -- the open set in which the two rectangles agree
  have hWo : IsOpen (U ∩ (restSet b a j ∪ restSet b' a' j')ᶜ) :=
    hU.inter ((isClosed_restSet h j).union (isClosed_restSet h' j')).isOpen_compl
  have hW0 : ∀ t ∈ Icc (-1 : ℝ) 1,
      f (turn e (0, t)) ∈ U ∩ (restSet b a j ∪ restSet b' a' j')ᶜ := by
    intro t ht
    have h1 : f (turn e (0, t)) ∈ a j '' rect := hGimg ▸ mem_image_of_mem _ (hedge t ht)
    have h2 : f (turn e (0, t)) ∈ a' j' '' rect := by
      rw [h0 t ht]
      exact hGimg' ▸ mem_image_of_mem _ (hedge t ht)
    refine ⟨?_, ?_⟩
    · rw [hGa _ (hedge t ht)]
      exact hedgeU t ht
    · rintro (h3 | h3)
      · exact notMem_restSet h h1 h3
      · exact notMem_restSet h' h2 h3
  have hGW : (fun p => f (turn e p)) '' rect ∩ (U ∩ (restSet b a j ∪ restSet b' a' j')ᶜ) =
      (fun p => f' (turn e' p)) '' rect ∩ (U ∩ (restSet b a j ∪ restSet b' a' j')ᶜ) := by
    rw [hGimg, hGimg']
    ext x
    constructor
    · rintro ⟨hx, hxW⟩
      have hxL : x ∈ (bandSet b ∪ arcSet a) ∩ U := ⟨Or.inr (image_subset_arcSet a j hx), hxW.1⟩
      rw [hagree] at hxL
      rcases mem_or_mem_restSet b' a' j' hxL.1 with h1 | h1
      · exact ⟨h1, hxW⟩
      · exact absurd (Or.inr h1) hxW.2
    · rintro ⟨hx, hxW⟩
      have hxL : x ∈ (bandSet b' ∪ arcSet a') ∩ U :=
        ⟨Or.inr (image_subset_arcSet a' j' hx), hxW.1⟩
      rw [← hagree] at hxL
      rcases mem_or_mem_restSet b a j hxL.1 with h1 | h1
      · exact ⟨h1, hxW⟩
      · exact absurd (Or.inl h1) hxW.2
  obtain ⟨η₁, Θ, hη₁, hΘ, hΘ0, htop, hbot, hder, hΘR⟩ :=
    exists_transition hG hG' hGi hGi' hGd hGd' h0 hWo hW0 hGW
  obtain ⟨η, Φ, hη, hηη₀, hηη₁, h2η, hsm, hzero, hone, hall⟩ :=
    exists_rect_isotopy hη₁ hΘ hΘ0 htop hbot hder (fun s hs t ht => (hΘR s hs t ht).1.1.1) hη₀
  refine ⟨η, Φ, hη, hηη₀, h2η, ⟨hsm, hzero, fun u hu => ⟨?_, ?_, (hall u hu).2.2.1⟩,
    fun u hu => (hall u hu).2.2.2.1, fun u hu => (hall u hu).2.2.2.2⟩, fun s hs t ht => ?_⟩
  · refine ⟨fun p hp => ?_, (hall u hu).2.1, fun p hp => ?_⟩
    · have h1 := mem_image_of_mem (Φ u) hp
      rw [(hall u hu).1] at h1
      exact h1
    · rw [(hall u hu).1]
      exact hp
  · exact hsm.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun p hp => ⟨mem_univ _, hp⟩
  · have hs₁ : s ∈ Icc (0 : ℝ) η₁ := ⟨hs.1, hs.2.trans hηη₁⟩
    have hp : ((s, t) : ℝ × ℝ) ∈ rect := ⟨⟨hs.1, by linarith [hs.2]⟩, ht⟩
    rw [hone s hs t ht, ← hGa _ (hΘR s hs₁ t ht).1, ← hGa' _ hp]
    exact hΘR s hs₁ t ht

/-- A parametrisation of a relative link composed with diffeomorphisms of the rectangle that fix
the two end edges is again a parametrisation of a relative link. -/
private theorem isRelLinkParam_comp (h : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a)
    {f : Fin m → ℝ × ℝ → E3} (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hfeq : ∀ j, ∀ p ∈ rect, f j p = a j p) {ρ : Fin m → ℝ × ℝ → ℝ × ℝ}
    (hρ : ∀ j, IsRectDiffeo (ρ j)) (hρ0 : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, ρ j (0, t) = (0, t))
    (hρ1 : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, ρ j (1, t) = (1, t)) :
    IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b (fun j p => f j (ρ j p)) := by
  have hval : ∀ j, ∀ p ∈ rect, f j (ρ j p) = a j (ρ j p) := fun j p hp =>
    hfeq j _ ((hρ j).bijOn.mapsTo hp)
  have hedge0 : ∀ t ∈ Icc (-1 : ℝ) 1, ((0 : ℝ), t) ∈ rect := fun t ht =>
    ⟨⟨le_rfl, zero_le_one⟩, ht⟩
  have hedge1 : ∀ t ∈ Icc (-1 : ℝ) 1, ((1 : ℝ), t) ∈ rect := fun t ht =>
    ⟨⟨zero_le_one, le_rfl⟩, ht⟩
  obtain ⟨hb, hbi, -, -, hinj, hba, hN, hends, hall⟩ := id h
  refine ⟨hb, hbi, fun j => ?_, fun j p hp => ?_, fun j j' p hp p' hp' heq => ?_,
    fun i j s t ht p hp => ?_, fun j p hp => ?_, fun j => ?_, fun i => ?_⟩
  · exact contMDiffOn_iff_contDiffOn.2 ((hf j).comp_contDiffOn (hρ j).contDiffOn)
  · rw [mfderivWithin_eq_fderivWithin]
    have h1 : HasFDerivWithinAt (fun p => f j (ρ j p))
        ((fderiv ℝ (f j) (ρ j p)).comp (fderivWithin ℝ (ρ j) rect p)) rect p :=
      ((hf j).differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasFDerivWithinAt p
        (((hρ j).contDiffOn.differentiableOn (by simp)) p hp).hasFDerivWithinAt
    rw [h1.fderivWithin (uniqueDiffOn_rect p hp)]
    exact (injective_fderiv_ext h j (hf j) (hfeq j) ((hρ j).bijOn.mapsTo hp)).comp
      ((hρ j).injective p hp)
  · have h2 : a j (ρ j p) = a j' (ρ j' p') := by
      rw [← hval j p hp, ← hval j' p' hp']
      exact heq
    obtain ⟨hj, h3⟩ :=
      hinj j j' _ ((hρ j).bijOn.mapsTo hp) _ ((hρ j').bijOn.mapsTo hp') h2
    subst hj
    exact ⟨rfl, (hρ j).bijOn.injOn hp hp' h3⟩
  · show b i (s, t) ≠ f j (ρ j p)
    rw [hval j p hp]
    exact hba i j s t ht _ ((hρ j).bijOn.mapsTo hp)
  · have hq := (hρ j).bijOn.mapsTo hp
    show f j (ρ j p) ∈ cyl ∧ (f j (ρ j p) ∈ regionBoundary 𝓘(ℝ, E3) cyl ↔ p.1 = 0 ∨ p.1 = 1)
    rw [hval j p hp]
    refine ⟨(hN j _ hq).1, (hN j _ hq).2.trans ⟨?_, ?_⟩⟩
    · rintro (h0 | h1)
      · left
        have h2 : ρ j p = ρ j (0, (ρ j p).2) := by
          rw [hρ0 j _ hq.2]
          exact Prod.ext h0 rfl
        exact congrArg Prod.fst ((hρ j).bijOn.injOn hp (hedge0 _ hq.2) h2)
      · right
        have h2 : ρ j p = ρ j (1, (ρ j p).2) := by
          rw [hρ1 j _ hq.2]
          exact Prod.ext h1 rfl
        exact congrArg Prod.fst ((hρ j).bijOn.injOn hp (hedge1 _ hq.2) h2)
    · rintro (h0 | h1)
      · left
        have h2 : p = (0, p.2) := Prod.ext h0 rfl
        rw [h2, hρ0 j _ hp.2]
      · right
        have h2 : p = (1, p.2) := Prod.ext h1 rfl
        rw [h2, hρ1 j _ hp.2]
  · obtain ⟨i, i', hii⟩ := hends j
    refine ⟨i, i', fun t ht => ?_⟩
    show f j (ρ j (0, t)) = ξ i (-t) ∧ f j (ρ j (1, t)) = ξ i' t
    rw [hρ0 j t ht, hρ1 j t ht, hfeq j _ (hedge0 t ht), hfeq j _ (hedge1 t ht)]
    exact hii t ht
  · obtain ⟨j, hj⟩ := hall i
    have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    refine ⟨j, ?_⟩
    show f j (ρ j (0, 0)) = ξ i 0 ∨ f j (ρ j (1, 0)) = ξ i 0
    rw [hρ0 j 0 h00, hρ1 j 0 h00, hfeq j _ (hedge0 0 h00), hfeq j _ (hedge1 0 h00)]
    exact hj

end link

/-- Finitely many positive numbers have a common positive lower bound below a given one. -/
private theorem exists_pos_le_of_finite {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i)
    {c : ℝ} (hc : 0 < c) : ∃ η : ℝ, 0 < η ∧ η ≤ c ∧ ∀ i, η ≤ f i := by
  cases nonempty_fintype ι
  have hne : (insert c (Finset.univ.image f)).Nonempty := Finset.insert_nonempty _ _
  refine ⟨(insert c (Finset.univ.image f)).min' hne, ?_,
    Finset.min'_le _ _ (Finset.mem_insert_self _ _),
    fun i => Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f
      (Finset.mem_univ i)))⟩
  rcases Finset.mem_insert.1 (Finset.min'_mem _ hne) with h1 | h1
  · rw [h1]
    exact hc
  · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h1
    rw [← hi]
    exact hf i

/-- **Two parametrisations near the ends.**  If two relative links agree near the framed
points, every parametrisation of the first is joined, through parametrisations of the same
rectangles that do not change away from the ends, to one whose rectangles agree near their ends
with the rectangles of a given parametrisation of the second, end by end. -/
theorem exists_reparam_family {k n m n' m' : ℕ} (ξ : Fin k → ℝ → E3)
    (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    {b : Fin n → ℝ × ℝ → E3} {a : Fin m → ℝ × ℝ → E3} {b' : Fin n' → ℝ × ℝ → E3}
    {a' : Fin m' → ℝ × ℝ → E3} (h : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a)
    (h' : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b' a') {U : Set E3} (hU : IsOpen U)
    (hξU : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ U)
    (hagree : (bandSet b ∪ arcSet a) ∩ U = (bandSet b' ∪ arcSet a') ∩ U) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ (η : ℝ) (A : ℝ → Fin m → ℝ × ℝ → E3), 0 < η ∧ η ≤ η₀ ∧
      IsRelFamily ξ (fun _ => b) A ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ j,
        A u j '' (Icc 0 1 ×ˢ Icc (-1) 1) = a j '' (Icc 0 1 ×ˢ Icc (-1) 1)) ∧
      (∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, A 0 j p = a j p) ∧
      (∀ u j s t, η₀ ≤ s → s ≤ 1 - η₀ → |t| ≤ 1 → A u j (s, t) = a j (s, t)) ∧
      (∀ j e, ∃ j' e', ∀ s ∈ Icc (0 : ℝ) η, ∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (A 1) j e (s, t) = endGerm a' j' e' (s, t)) ∧
      ∀ j' e', ∃ j e, ∀ s ∈ Icc (0 : ℝ) η, ∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (A 1) j e (s, t) = endGerm a' j' e' (s, t) := by
  -- smooth extensions of the rectangles
  have hext : ∀ j, ∃ g : ℝ × ℝ → E3, ContDiff ℝ ∞ g ∧ ∀ q ∈ rect, g q = a j q := fun j =>
    SeeleyExtension.exists_contDiff_extension_rect_of_contDiffOn _ (contDiffOn_arc h j)
  choose f hf hfeq using hext
  -- the partner of every end and the isotopy of the rectangle at that end
  have hend : ∀ (j : Fin m) (e : Bool), ∃ (j' : Fin m') (e' : Bool) (η : ℝ)
      (Φ : ℝ → ℝ × ℝ → ℝ × ℝ),
      (∀ t ∈ Icc (-1 : ℝ) 1, endGerm a j e (0, t) = endGerm a' j' e' (0, t)) ∧ 0 < η ∧
      2 * η ≤ 1 ∧ IsRectIsotopy η₀ Φ ∧ ∀ s ∈ Icc (0 : ℝ) η, ∀ t ∈ Icc (-1 : ℝ) 1,
        Φ 1 (s, t) ∈ rect ∧ endGerm a j e (Φ 1 (s, t)) = endGerm a' j' e' (s, t) := by
    intro j e
    obtain ⟨i, hi⟩ := exists_endGerm_eq h j e
    obtain ⟨j', e', hi'⟩ := exists_end_of_framedPoint hξ h' i
    have hmatch : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm a j e (0, t) = endGerm a' j' e' (0, t) :=
      fun t ht => (hi t ht).trans (hi' t ht).symm
    obtain ⟨η, Φ, h1, -, h3, h4, h5⟩ := exists_end_isotopy h h' hU hagree hη₀ j e j' e' hmatch
      fun t ht => by
        rw [hi t ht]
        exact hξU i (-t) ⟨neg_le_neg ht.2, neg_le.2 ht.1⟩
    exact ⟨j', e', η, Φ, hmatch, h1, h3, h4, h5⟩
  choose J' E' ηs Φs hmatch hηpos hη2 hiso hgerm using hend
  obtain ⟨η, hη, hηη₀, hηs⟩ := exists_pos_le_of_finite (fun je : Fin m × Bool => ηs je.1 je.2)
    (fun je => hηpos je.1 je.2) hη₀
  -- the germs of the new rectangles at their ends
  have hgermA : ∀ (j : Fin m) (e : Bool), ∀ s ∈ Icc (0 : ℝ) η, ∀ t ∈ Icc (-1 : ℝ) 1,
      endGerm (fun j p => f j (twoEnd (Φs j false) (Φs j true) 1 p)) j e (s, t) =
        endGerm a' (J' j e) (E' j e) (s, t) := by
    intro j e s hs t ht
    have hs' : s ∈ Icc (0 : ℝ) (ηs j e) := ⟨hs.1, hs.2.trans (hηs (j, e))⟩
    have hs2 : s ≤ 1 / 2 := by linarith [hs'.2, hη2 j e]
    have hp : ((s, t) : ℝ × ℝ) ∈ rect := ⟨⟨hs.1, by linarith⟩, ht⟩
    obtain ⟨hmem, hval⟩ := hgerm j e s hs' t ht
    rw [← hval]
    cases e
    · show f j (twoEnd (Φs j false) (Φs j true) 1 (s, t)) = a j (Φs j false 1 (s, t))
      rw [twoEnd_of_le_half (hiso j true) 1 hp hs2, Real.smoothTransition.one, hfeq j _ hmem]
    · show f j (twoEnd (Φs j false) (Φs j true) 1 (flip (s, t))) =
        a j (flip (Φs j true 1 (s, t)))
      rw [twoEnd_of_half_le (hiso j false) (hiso j true) 1 (flip_mem hp)
        (by simp only [flip]; linarith), Real.smoothTransition.one, flip_flip,
        hfeq j _ (flip_mem hmem)]
  refine ⟨η, fun u j p => f j (twoEnd (Φs j false) (Φs j true) u p), hη, hηη₀,
    ⟨fun i => ?_, fun j => ?_, fun u _ => ?_⟩, fun u _ j => ?_, fun j p hp => ?_,
    fun u j s t hs hs' ht => ?_, fun j e => ⟨J' j e, E' j e, hgermA j e⟩, fun j' e' => ?_⟩
  · exact (contMDiff_iff_contDiff.1 (h.1.1 i)).comp contDiff_snd
  · exact (hf j).comp_contDiffOn (contDiffOn_twoEnd (hiso j false) (hiso j true))
  · exact isRelLinkParam_comp h hf hfeq
      (fun j => isRectDiffeo_twoEnd (hiso j false) (hiso j true) u)
      (fun j t ht => twoEnd_edge_zero (hiso j false) (hiso j true) u ht)
      (fun j t ht => twoEnd_edge_one (hiso j false) (hiso j true) u ht)
  · have hρ := isRectDiffeo_twoEnd (hiso j false) (hiso j true) u
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, hρ.bijOn.mapsTo hp, (hfeq j _ (hρ.bijOn.mapsTo hp)).symm⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨p, hp, rfl⟩ := hρ.bijOn.surjOn hq
      exact ⟨p, hp, hfeq j _ hq⟩
  · show f j (twoEnd (Φs j false) (Φs j true) 0 p) = a j p
    rw [twoEnd_zero (hiso j false) (hiso j true) hp, hfeq j p hp]
  · show f j (twoEnd (Φs j false) (Φs j true) u (s, t)) = a j (s, t)
    rw [twoEnd_fix (hiso j false) (hiso j true) hη₀ u hs hs' (abs_le.1 ht)]
    exact hfeq j _ ⟨⟨by linarith, by linarith⟩, abs_le.1 ht⟩
  · obtain ⟨i, hi⟩ := exists_endGerm_eq h' j' e'
    obtain ⟨j, e, hje⟩ := exists_end_of_framedPoint hξ h i
    have h00 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    have h1 : endGerm a' j' e' (0, 0) = endGerm a' (J' j e) (E' j e) (0, 0) := by
      rw [hi 0 h00, ← hje 0 h00]
      exact hmatch j e 0 h00
    obtain ⟨h2, h3⟩ := end_unique h' h1
    refine ⟨j, e, ?_⟩
    rw [h2, h3]
    exact hgermA j e

end RelKauffmanCylinder

end Skein
