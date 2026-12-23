/-
The crossing of a ray of a diagram with the lens of a sweep, in a chart.
-/
import Canon.Lemmas.MarkedSurface.StateSum.DiskTangle
import Canon.Lemmas.MarkedSurface.DiskTangle.Arcs
import Canon.Lemmas.MarkedSurface.DiskTangle.Crosscut
import Canon.Lemmas.MarkedSurface.DiskTangle.LoopCrossed
import Canon.Lemmas.Jordan.Ladder

/-!
# The ray of a diagram across the lens of a sweep

In a sweep (`MarkedSurface.IsSweep`) let an arc `ρ` of the rest `K₀` of the diagram run inside the
lens `B` from the corner `p` to a point `y` of the arc `β`, and let `K₀` meet the lens in nothing
else, except possibly in the other corner `b`.  The point `y` cuts `β` into two arcs `β₁`, `β₂`,
the crosscut `ρ` cuts the lens into two discs `E₁`, `E₂`, and
`MarkedSurface.IsSweep.exists_chart_of_ray` gives a planar chart at `y` in which all of these are
coordinate half axes and quadrants.

The chart comes from the chart of the crossing of `K₀` with `β` at `y`, in which the lens is a
half-plane (`MarkedSurface.IsDisk.exists_side`), restricted to a small disc off `α` and the marked
points and followed by a linear map of the plane.  Each open half of the axis of `β` is connected
and lies in `β₁` or in `β₂`, and not both halves in the same arc, because `y` is a limit point of
either arc.  Each of the two quarter discs in the lens off `K₀` is connected and lies in `E₁` or
in `E₂`, namely in the disc of the arc of `β` on its boundary.
-/

open Topology Metric Set

namespace MarkedSurface

/-- The part of the open disc of radius `r` about the origin cut out by a convex condition on a
multiple of the real part and one on a multiple of the imaginary part is connected. -/
private theorem isPreconnected_ball_inter (r a b : ℝ) {A A' : Set ℝ} (hA : Convex ℝ A)
    (hA' : Convex ℝ A') :
    IsPreconnected {z : ℂ | z ∈ ball (0 : ℂ) r ∧ a * z.re ∈ A ∧ b * z.im ∈ A'} := by
  have h1 : {z : ℂ | a * z.re ∈ A} = (a • Complex.reLm) ⁻¹' A := by
    ext z
    simp
  have h2 : {z : ℂ | b * z.im ∈ A'} = (b • Complex.imLm) ⁻¹' A' := by
    ext z
    simp
  have h3 : Convex ℝ {z : ℂ | a * z.re ∈ A} := h1 ▸ hA.linear_preimage _
  have h4 : Convex ℝ {z : ℂ | b * z.im ∈ A'} := h2 ▸ hA'.linear_preimage _
  exact ((convex_ball (0 : ℂ) r).inter (h3.inter h4)).isPreconnected

/-- A linear homeomorphism of the plane that exchanges the two axes, up to the signs `s`, `t`
and the scale `c`. -/
private theorem exists_homeomorph_axes {c s t : ℝ} (hc : 0 < c) (hs : s = 1 ∨ s = -1)
    (ht : t = 1 ∨ t = -1) :
    ∃ ψ : ℂ ≃ₜ ℂ, ∀ z, (ψ z).re = c * (t * z.im) ∧ (ψ z).im = -(c * (s * z.re)) ∧
      ‖ψ z‖ = c * ‖z‖ := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have ht2 : t * t = 1 := by rcases ht with rfl | rfl <;> norm_num
  have hc0 : c ≠ 0 := hc.ne'
  refine ⟨
    { toFun := fun z => ((c * (t * z.im) : ℝ) : ℂ) + ((-(c * (s * z.re)) : ℝ) : ℂ) * Complex.I
      invFun := fun w => ((-(s * w.im / c) : ℝ) : ℂ) + ((t * w.re / c : ℝ) : ℂ) * Complex.I
      left_inv := fun z => ?_
      right_inv := fun w => ?_
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }, fun z => ⟨?_, ?_, ?_⟩⟩
  · apply Complex.ext
    · simp
      field_simp
      linear_combination z.re * hs2
    · simp
      field_simp
      linear_combination z.im * ht2
  · apply Complex.ext
    · simp
      field_simp
      linear_combination w.re * ht2
    · simp
      field_simp
      linear_combination w.im * hs2
  · simp
  · simp
  · have h1 : ‖(((c * (t * z.im) : ℝ) : ℂ) + ((-(c * (s * z.re)) : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
        (c * ‖z‖) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, Complex.sq_norm, Complex.normSq_apply]
      simp
      linear_combination (c ^ 2 * z.im ^ 2) * ht2 + (c ^ 2 * z.re ^ 2) * hs2
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h1

variable {S : Type*} [TopologicalSpace S]

/-- A chart restricted to the preimage of the disc of radius `r` about the origin and followed by
the linear map of the plane that exchanges the axes, up to the signs `s`, `t`, and stretches the
disc to radius `5`. -/
private theorem exists_chart_axes (e₀ : OpenPartialHomeomorph S ℂ) {r s t : ℝ} (hr : 0 < r)
    (hrt : ball (0 : ℂ) r ⊆ e₀.target) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    ∃ e : OpenPartialHomeomorph S ℂ, e.source = e₀.source ∩ e₀ ⁻¹' ball (0 : ℂ) r ∧
      closedBall (0 : ℂ) 4 ⊆ e.target ∧
      ∀ x, (e x).re = 5 / r * (t * (e₀ x).im) ∧ (e x).im = -(5 / r * (s * (e₀ x).re)) := by
  have hc : (0 : ℝ) < 5 / r := div_pos (by norm_num) hr
  obtain ⟨ψ, hψ⟩ := exists_homeomorph_axes hc hs ht
  refine ⟨(e₀.trans (OpenPartialHomeomorph.ofSet (ball (0 : ℂ) r) isOpen_ball)).transHomeomorph ψ,
    ?_, ?_, fun x => ⟨(hψ _).1, (hψ _).2.1⟩⟩
  · simp
  · intro w hw
    have h1 : ‖ψ.symm w‖ < r := by
      have h2 := (hψ (ψ.symm w)).2.2
      rw [ψ.apply_symm_apply] at h2
      have h3 : ‖w‖ ≤ 4 := mem_closedBall_zero_iff.1 hw
      have h4 : ‖ψ.symm w‖ = r * ‖w‖ / 5 := by
        rw [h2]
        field_simp
      rw [h4]
      nlinarith
    have h5 : ψ.symm w ∈ ball (0 : ℂ) r := mem_ball_zero_iff.2 h1
    simp
    exact ⟨h1, hrt h5⟩

variable [T2Space S] {M : Set S}

/-- **STAR-CHART** (the crossing of the ray with the lens, in a chart).  In a sweep let the arc
`ρ` of `K₀` run inside the lens from the corner `p` to the point `y` of `β`, and let `K₀` meet
the lens in nothing else (except possibly the corner `b`).  Then `y` cuts `β` into two arcs
`β₁` (from `p`) and `β₂` (to `b`), the arc `ρ` cuts the lens into two discs `E₁` (bounded by
`ρ ∪ β₁`) and `E₂` (bounded by `ρ ∪ α ∪ β₂`) with open interiors, and there is a planar chart at
`y`, onto a set containing the closed disc of radius `4`, off the marked points and off `α`, in
which `K₀` is the imaginary axis, `β₁` and `β₂` are the negative and the positive real half
axis, and `E₁`, `E₂` are the third and the fourth closed quadrant (so the lens is the lower
half-plane and `ρ` the negative imaginary half axis). -/
theorem IsSweep.exists_chart_of_ray (hM : M.Finite) {B K₀ α β ρ : Set S} {p b y : S}
    (h : IsSweep M B K₀ α β p b) (hρ : Jordan.IsArc ρ p y) (hρK : ρ ⊆ K₀) (hρB : ρ ⊆ B)
    (hρβ : ρ ∩ (α ∪ β) = {p, y}) (hy : y ∈ β) (hyb : y ≠ b) (hKB : K₀ ∩ B ⊆ ρ ∪ {b}) :
    ∃ (β₁ β₂ E₁ E₂ : Set S) (e : OpenPartialHomeomorph S ℂ),
      Jordan.IsArc β₁ p y ∧ Jordan.IsArc β₂ y b ∧ β₁ ∪ β₂ = β ∧ β₁ ∩ β₂ = {y} ∧
      IsDisk E₁ (ρ ∪ β₁) ∧ IsDisk E₂ (ρ ∪ (α ∪ β₂)) ∧ E₁ ∪ E₂ = B ∧ E₁ ∩ E₂ = ρ ∧
      IsOpen (E₁ \ (ρ ∪ β₁)) ∧ IsOpen (E₂ \ (ρ ∪ (α ∪ β₂))) ∧
      y ∈ e.source ∧ e y = 0 ∧ closedBall (0 : ℂ) 4 ⊆ e.target ∧
      e.source ∩ M = ∅ ∧ e.source ∩ α = ∅ ∧
      (∀ x ∈ e.source, x ∈ K₀ ↔ (e x).re = 0) ∧
      (∀ x ∈ e.source, x ∈ β₁ ↔ (e x).im = 0 ∧ (e x).re ≤ 0) ∧
      (∀ x ∈ e.source, x ∈ β₂ ↔ (e x).im = 0 ∧ 0 ≤ (e x).re) ∧
      (∀ x ∈ e.source, x ∈ E₁ ↔ (e x).re ≤ 0 ∧ (e x).im ≤ 0) ∧
      (∀ x ∈ e.source, x ∈ E₂ ↔ 0 ≤ (e x).re ∧ (e x).im ≤ 0) := by
  have hyp : y ≠ p := hρ.ne.symm
  have hΓB : α ∪ β ⊆ B := h.disk.circle_subset_disc
  have hcorner : ∀ x, x ∈ α → x ∈ β → x = p ∨ x = b := fun x hxα hxβ =>
    (h.inter ▸ (⟨hxα, hxβ⟩ : x ∈ α ∩ β) : x ∈ ({p, b} : Set S))
  have hyα : y ∉ α := fun hyα => (hcorner y hyα hy).elim hyp hyb
  have hyM : y ∉ M := fun hyM => (h.marked ⟨hΓB (Or.inr hy), hyM⟩).elim hyp hyb
  -- the two arcs of `β`
  obtain ⟨β₁, β₂, hβ₁, hβ₂, hβu, hβi⟩ := h.right.exists_split hy hyp hyb
  have hβ₁β : β₁ ⊆ β := hβu ▸ subset_union_left
  have hβ₂β : β₂ ⊆ β := hβu ▸ subset_union_right
  have hmeet : ∀ x, x ∈ β₁ → x ∈ β₂ → x = y := fun x hx₁ hx₂ =>
    (hβi ▸ (⟨hx₁, hx₂⟩ : x ∈ β₁ ∩ β₂) : x ∈ ({y} : Set S))
  have hpβ₂ : p ∉ β₂ := fun hp => hyp (hmeet p hβ₁.left_mem hp).symm
  have hbβ₁ : b ∉ β₁ := fun hb => hyb (hmeet b hb hβ₂.right_mem).symm
  -- the two discs
  have hαβ₂ : α ∩ β₂ = {b} := by
    refine Subset.antisymm (fun x hx => ?_)
      (singleton_subset_iff.2 ⟨h.left.right_mem, hβ₂.right_mem⟩)
    rcases hcorner x hx.1 (hβ₂β hx.2) with h1 | h1
    · exact absurd (h1 ▸ hx.2) hpβ₂
    · exact h1
  have hA₂ : Jordan.IsArc (α ∪ β₂) p y := h.left.union hβ₂.symm hαβ₂
  have hA : β₁ ∩ (α ∪ β₂) = {p, y} := by
    ext x
    constructor
    · rintro ⟨hx₁, hxα | hx₂⟩
      · rcases hcorner x hxα (hβ₁β hx₁) with h1 | h1
        · exact Or.inl h1
        · exact absurd (h1 ▸ hx₁) hbβ₁
      · exact Or.inr (hmeet x hx₁ hx₂)
    · rintro (rfl | rfl)
      · exact ⟨hβ₁.left_mem, Or.inl h.left.left_mem⟩
      · exact ⟨hβ₁.right_mem, Or.inr hβ₂.left_mem⟩
  have hAu : β₁ ∪ (α ∪ β₂) = α ∪ β := by
    rw [← hβu, union_left_comm]
  obtain ⟨E₁, E₂, hE₁, hE₂, hEu, hEi, hE₁o, hE₂o⟩ : ∃ E₁ E₂ : Set S, IsDisk E₁ (ρ ∪ β₁) ∧
      IsDisk E₂ (ρ ∪ (α ∪ β₂)) ∧ E₁ ∪ E₂ = B ∧ E₁ ∩ E₂ = ρ ∧ IsOpen (E₁ \ (ρ ∪ β₁)) ∧
      IsOpen (E₂ \ (ρ ∪ (α ∪ β₂))) := by
    obtain ⟨Γ₁, Γ₂, F₁, F₂, hΓ₁, hΓ₂, hΓu, hΓi, hF₁, hF₂, hFu, hFi, hF₁o, hF₂o⟩ :=
      h.disk.exists_isDisk_of_crosscut h.isOpen hρ hρB hρβ
    have hne : Γ₁ ≠ Γ₂ := by
      rintro rfl
      rw [inter_self] at hΓi
      rw [union_self] at hΓu
      have hb : b ∈ ({p, y} : Set S) := by
        rw [← hΓi, hΓu]
        exact Or.inl h.left.right_mem
      exact hb.elim (fun hb => h.left.ne hb.symm) fun hb => hyb hb.symm
    have hsub₁ : Γ₁ ⊆ β₁ ∪ (α ∪ β₂) := hAu ▸ hΓu ▸ subset_union_left
    have hsub₂ : Γ₂ ⊆ β₁ ∪ (α ∪ β₂) := hAu ▸ hΓu ▸ subset_union_right
    rcases hβ₁.eq_or_eq_of_subset_union hA₂ hA hΓ₁ hsub₁ with h1 | h1 <;>
      rcases hβ₁.eq_or_eq_of_subset_union hA₂ hA hΓ₂ hsub₂ with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · subst h1 h2
      exact ⟨F₁, F₂, hF₁, hF₂, hFu, hFi, hF₁o, hF₂o⟩
    · subst h1 h2
      exact ⟨F₂, F₁, hF₂, hF₁, (union_comm _ _).trans hFu, (inter_comm _ _).trans hFi, hF₂o,
        hF₁o⟩
    · exact absurd (h1.trans h2.symm) hne
  -- the chart of the crossing at `y`, in which the lens is a half-plane
  obtain ⟨e₀, hye, hy0, hK, hΓ⟩ := h.crosses y ⟨hρK hρ.right_mem, Or.inr hy⟩ hyp hyb
  have hK' : ∀ x ∈ e₀.source, (x ∈ K₀ ↔ (e₀ x).im = 0) := (image_inter_source_eq_iff e₀).1 hK
  have hΓ' : ∀ x ∈ e₀.source, (x ∈ α ∪ β ↔ (e₀ x).re = 0) :=
    (image_inter_source_eq_iff e₀).1 hΓ
  obtain ⟨r₀, hr₀, s, hs, hr₀t, hside⟩ := h.disk.exists_side h.isOpen e₀ hye hy0 hΓ
  -- a smaller disc of the chart off `α` and the marked points
  have hopen : IsOpen (e₀.target ∩ e₀.symm ⁻¹' (αᶜ ∩ Mᶜ)) :=
    e₀.isOpen_inter_preimage_symm (h.left.isClosed.isOpen_compl.inter hM.isClosed.isOpen_compl)
  have h0mem : (0 : ℂ) ∈ e₀.target ∩ e₀.symm ⁻¹' (αᶜ ∩ Mᶜ) := by
    rw [← hy0]
    refine ⟨e₀.map_source hye, ?_⟩
    rw [mem_preimage, e₀.left_inv hye]
    exact ⟨hyα, hyM⟩
  obtain ⟨r₁, hr₁, hr₁sub⟩ := Metric.isOpen_iff.1 hopen 0 h0mem
  obtain ⟨r, hr, hrr₀, hrr₁⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧ r ≤ r₁ :=
    ⟨min r₀ r₁, lt_min hr₀ hr₁, min_le_left _ _, min_le_right _ _⟩
  have hrt : ball (0 : ℂ) r ⊆ e₀.target := (ball_subset_ball hrr₀).trans hr₀t
  have hoff : ∀ x ∈ e₀.source, e₀ x ∈ ball (0 : ℂ) r → x ∉ α ∧ x ∉ M := fun x hx hxr => by
    have h1 := (hr₁sub (ball_subset_ball hrr₁ hxr)).2
    rwa [mem_preimage, e₀.left_inv hx] at h1
  have hβ' : ∀ x ∈ e₀.source, e₀ x ∈ ball (0 : ℂ) r → (x ∈ β ↔ (e₀ x).re = 0) :=
    fun x hx hxr => ⟨fun hxβ => (hΓ' x hx).1 (Or.inr hxβ), fun h1 =>
      ((hΓ' x hx).2 h1).resolve_left (hoff x hx hxr).1⟩
  have hB' : ∀ x ∈ e₀.source, e₀ x ∈ ball (0 : ℂ) r → (x ∈ B ↔ 0 ≤ s * (e₀ x).re) :=
    fun x hx hxr => hside x hx (ball_subset_ball hrr₀ hxr)
  have hzero : ∀ x ∈ e₀.source, (e₀ x = 0 ↔ x = y) := fun x hx =>
    ⟨fun h1 => e₀.injOn hx hye (h1.trans hy0.symm), fun h1 => h1 ▸ hy0⟩
  have hρ' : ∀ x ∈ e₀.source, e₀ x ∈ ball (0 : ℂ) r →
      (x ∈ ρ ↔ (e₀ x).im = 0 ∧ 0 ≤ s * (e₀ x).re) := by
    intro x hx hxr
    rw [← hK' x hx, ← hB' x hx hxr]
    refine ⟨fun hxρ => ⟨hρK hxρ, hρB hxρ⟩, fun hxKB => (hKB hxKB).resolve_right fun hxb => ?_⟩
    exact (hoff x hx hxr).1 (hxb ▸ h.left.right_mem)
  -- a connected part of the disc of the chart lies in one of two closed sets that cover it
  -- and do not meet in it
  have hsplit : ∀ C : Set ℂ, C ⊆ ball (0 : ℂ) r → IsPreconnected C → ∀ X₁ X₂ : Set S,
      IsClosed X₁ → IsClosed X₂ → (∀ x ∈ e₀.source, e₀ x ∈ C → x ∈ X₁ ∪ X₂) →
      (∀ x ∈ e₀.source, e₀ x ∈ C → x ∉ X₁ ∩ X₂) →
      (∀ x ∈ e₀.source, e₀ x ∈ C → x ∈ X₁) ∨ (∀ x ∈ e₀.source, e₀ x ∈ C → x ∈ X₂) := by
    intro C hC hCc X₁ X₂ h1 h2 hcov hdis
    have hQ : IsPreconnected (e₀.symm '' C) :=
      hCc.image _ (e₀.continuousOn_symm.mono (hC.trans hrt))
    have hsub : e₀.symm '' C ⊆ X₁ ∪ X₂ := by
      rintro _ ⟨z, hz, rfl⟩
      exact hcov _ (e₀.map_target (hrt (hC hz))) (by rwa [e₀.right_inv (hrt (hC hz))])
    have hdisj : e₀.symm '' C ∩ (X₁ ∩ X₂) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro _ ⟨⟨z, hz, rfl⟩, hz'⟩
      exact hdis _ (e₀.map_target (hrt (hC hz))) (by rwa [e₀.right_inv (hrt (hC hz))]) hz'
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hQ X₁ X₂ h1 h2 hsub hdisj with h3 | h3
    · exact Or.inl fun x hx hxC => h3 ⟨e₀ x, hxC, e₀.left_inv hx⟩
    · exact Or.inr fun x hx hxC => h3 ⟨e₀ x, hxC, e₀.left_inv hx⟩
  -- each open half of the axis of `β` lies in one of the two arcs
  have hax : ∀ u : ℝ,
      (∀ x ∈ e₀.source, e₀ x ∈ ball (0 : ℂ) r → (e₀ x).re = 0 → 0 < u * (e₀ x).im → x ∈ β₁) ∨
      (∀ x ∈ e₀.source, e₀ x ∈ ball (0 : ℂ) r → (e₀ x).re = 0 → 0 < u * (e₀ x).im →
        x ∈ β₂) := by
    intro u
    refine (hsplit {z : ℂ | z ∈ ball (0 : ℂ) r ∧ 1 * z.re ∈ ({0} : Set ℝ) ∧
      u * z.im ∈ Ioi (0 : ℝ)} (fun z hz => hz.1)
      (isPreconnected_ball_inter r 1 u (convex_singleton 0) (convex_Ioi 0)) β₁ β₂ hβ₁.isClosed
      hβ₂.isClosed (fun x hx hxC => ?_) (fun x hx hxC hx12 => ?_)).imp
      (fun h1 x hx hxr h2 h3 => h1 x hx ⟨hxr, by simpa using h2, h3⟩)
      (fun h1 x hx hxr h2 h3 => h1 x hx ⟨hxr, by simpa using h2, h3⟩)
    · rw [hβu]
      exact (hβ' x hx hxC.1).2 (by simpa using hxC.2.1)
    · have h1 : e₀ x = 0 := (hzero x hx).2 (hmeet x hx12.1 hx12.2)
      have h2 : 0 < u * (e₀ x).im := hxC.2.2
      rw [h1] at h2
      simp at h2
  -- the two halves do not lie in the same arc, because `y` is a limit point of the other one
  have hnot : ∀ A A' : Set S, A ⊆ β → (∀ x, x ∈ A → x ∈ A' → x = y) → y ∈ closure (A \ {y}) →
      ¬ ((∀ x ∈ e₀.source, e₀ x ∈ ball (0 : ℂ) r → (e₀ x).re = 0 → 0 < 1 * (e₀ x).im →
          x ∈ A') ∧
        (∀ x ∈ e₀.source, e₀ x ∈ ball (0 : ℂ) r → (e₀ x).re = 0 → 0 < -1 * (e₀ x).im →
          x ∈ A')) := by
    rintro A A' hAβ hAA' hcl ⟨h1, h2⟩
    obtain ⟨x, ⟨hx, hxr⟩, hxA, hxy⟩ := _root_.mem_closure_iff.1 hcl _
      (e₀.isOpen_inter_preimage isOpen_ball)
      ⟨hye, by rw [mem_preimage, hy0]; exact mem_ball_self hr⟩
    have hre : (e₀ x).re = 0 := (hβ' x hx hxr).1 (hAβ hxA)
    have him : (e₀ x).im ≠ 0 := fun him => hxy ((hzero x hx).1 (Complex.ext hre him))
    refine hxy (hAA' x hxA ?_)
    rcases lt_or_gt_of_ne him with h3 | h3
    · exact h2 x hx hxr hre (by linarith)
    · exact h1 x hx hxr hre (by linarith)
  obtain ⟨t, ht, hP₂, hP₁⟩ : ∃ t : ℝ, (t = 1 ∨ t = -1) ∧
      (∀ x ∈ e₀.source, e₀ x ∈ ball (0 : ℂ) r → (e₀ x).re = 0 → 0 < t * (e₀ x).im → x ∈ β₂) ∧
      (∀ x ∈ e₀.source, e₀ x ∈ ball (0 : ℂ) r → (e₀ x).re = 0 → 0 < -t * (e₀ x).im →
        x ∈ β₁) := by
    have hsub₁ : β₁ \ {p, y} ⊆ β₁ \ {y} := fun x hx => ⟨hx.1, fun hxy => hx.2 (Or.inr hxy)⟩
    have hsub₂ : β₂ \ {y, b} ⊆ β₂ \ {y} := fun x hx => ⟨hx.1, fun hxy => hx.2 (Or.inl hxy)⟩
    have hcl₁ : y ∈ closure (β₁ \ {y}) := closure_mono hsub₁ hβ₁.right_mem_closure_diff
    have hcl₂ : y ∈ closure (β₂ \ {y}) := closure_mono hsub₂ hβ₂.left_mem_closure_diff
    rcases hax 1 with h1 | h1 <;> rcases hax (-1) with h2 | h2
    · exact absurd ⟨h1, h2⟩ (hnot β₂ β₁ hβ₂β (fun x hx₂ hx₁ => hmeet x hx₁ hx₂) hcl₂)
    · exact ⟨-1, Or.inr rfl, h2, fun x hx hxr h3 h4 => h1 x hx hxr h3 (by simpa using h4)⟩
    · exact ⟨1, Or.inl rfl, h1, h2⟩
    · exact absurd ⟨h1, h2⟩ (hnot β₁ β₂ hβ₁β hmeet hcl₁)
  have hβ₁' : ∀ x ∈ e₀.source, e₀ x ∈ ball (0 : ℂ) r →
      (x ∈ β₁ ↔ (e₀ x).re = 0 ∧ t * (e₀ x).im ≤ 0) := by
    intro x hx hxr
    constructor
    · intro hx₁
      have hre : (e₀ x).re = 0 := (hβ' x hx hxr).1 (hβ₁β hx₁)
      refine ⟨hre, not_lt.1 fun hpos => ?_⟩
      have h1 : e₀ x = 0 := (hzero x hx).2 (hmeet x hx₁ (hP₂ x hx hxr hre hpos))
      rw [h1] at hpos
      simp at hpos
    · rintro ⟨hre, him⟩
      rcases him.lt_or_eq with h1 | h1
      · exact hP₁ x hx hxr hre (by linarith)
      · have h2 : (e₀ x).im = 0 := by rcases ht with rfl | rfl <;> linarith
        exact ((hzero x hx).1 (Complex.ext hre h2)) ▸ hβ₁.right_mem
  have hβ₂' : ∀ x ∈ e₀.source, e₀ x ∈ ball (0 : ℂ) r →
      (x ∈ β₂ ↔ (e₀ x).re = 0 ∧ 0 ≤ t * (e₀ x).im) := by
    intro x hx hxr
    constructor
    · intro hx₂
      have hre : (e₀ x).re = 0 := (hβ' x hx hxr).1 (hβ₂β hx₂)
      refine ⟨hre, not_lt.1 fun hneg => ?_⟩
      have h1 : e₀ x = 0 := (hzero x hx).2 (hmeet x (hP₁ x hx hxr hre (by linarith)) hx₂)
      rw [h1] at hneg
      simp at hneg
    · rintro ⟨hre, him⟩
      rcases him.lt_or_eq with h1 | h1
      · exact hP₂ x hx hxr hre h1
      · have h2 : (e₀ x).im = 0 := by rcases ht with rfl | rfl <;> linarith
        exact ((hzero x hx).1 (Complex.ext hre h2)) ▸ hβ₂.left_mem
  -- each quarter disc in the lens off `K₀` lies in one of the two discs
  have hq : ∀ u : ℝ,
      (∀ x ∈ e₀.source, e₀ x ∈ ball (0 : ℂ) r → 0 ≤ s * (e₀ x).re → 0 < u * (e₀ x).im →
        x ∈ E₁) ∨
      (∀ x ∈ e₀.source, e₀ x ∈ ball (0 : ℂ) r → 0 ≤ s * (e₀ x).re → 0 < u * (e₀ x).im →
        x ∈ E₂) := by
    intro u
    refine (hsplit {z : ℂ | z ∈ ball (0 : ℂ) r ∧ s * z.re ∈ Ici (0 : ℝ) ∧
      u * z.im ∈ Ioi (0 : ℝ)} (fun z hz => hz.1)
      (isPreconnected_ball_inter r s u (convex_Ici 0) (convex_Ioi 0)) E₁ E₂ hE₁.isClosed_disc
      hE₂.isClosed_disc (fun x hx hxC => ?_) (fun x hx hxC hx12 => ?_)).imp
      (fun h1 x hx hxr h2 h3 => h1 x hx ⟨hxr, h2, h3⟩)
      (fun h1 x hx hxr h2 h3 => h1 x hx ⟨hxr, h2, h3⟩)
    · rw [hEu]
      exact (hB' x hx hxC.1).2 hxC.2.1
    · rw [hEi] at hx12
      have h1 := ((hρ' x hx hxC.1).1 hx12).1
      have h2 : 0 < u * (e₀ x).im := hxC.2.2
      rw [h1] at h2
      simp at h2
  -- a point on each open half of the axis of `β`
  have hpt : ∀ u : ℝ, u = 1 ∨ u = -1 →
      ∃ x ∈ e₀.source, e₀ x ∈ ball (0 : ℂ) r ∧ (e₀ x).re = 0 ∧ 0 < u * (e₀ x).im := by
    intro u hu
    have hz : ((u * (r / 2) : ℝ) : ℂ) * Complex.I ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hr)]
      rcases hu with rfl | rfl
      · rw [abs_one]
        linarith
      · rw [abs_neg, abs_one]
        linarith
    refine ⟨e₀.symm (((u * (r / 2) : ℝ) : ℂ) * Complex.I), e₀.map_target (hrt hz), ?_, ?_, ?_⟩
    · rwa [e₀.right_inv (hrt hz)]
    · rw [e₀.right_inv (hrt hz)]
      simp
    · rw [e₀.right_inv (hrt hz)]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero]
      rcases hu with rfl | rfl <;> linarith
  have hinρ : ∀ x ∈ e₀.source, e₀ x ∈ ball (0 : ℂ) r → x ∈ E₁ → x ∈ E₂ → (e₀ x).im = 0 :=
    fun x hx hxr hx₁ hx₂ => ((hρ' x hx hxr).1 (hEi ▸ (⟨hx₁, hx₂⟩ : x ∈ E₁ ∩ E₂))).1
  have hD₁ : ∀ x ∈ e₀.source, e₀ x ∈ ball (0 : ℂ) r → 0 ≤ s * (e₀ x).re →
      0 < -t * (e₀ x).im → x ∈ E₁ := by
    rcases hq (-t) with h1 | h1
    · exact h1
    · exfalso
      obtain ⟨x, hx, hxr, hre, him⟩ := hpt (-t) (by rcases ht with rfl | rfl <;> simp)
      have h2 := hinρ x hx hxr (hE₁.circle_subset_disc (Or.inr (hP₁ x hx hxr hre him)))
        (h1 x hx hxr (by rw [hre, mul_zero]) him)
      rw [h2] at him
      simp at him
  have hD₂ : ∀ x ∈ e₀.source, e₀ x ∈ ball (0 : ℂ) r → 0 ≤ s * (e₀ x).re →
      0 < t * (e₀ x).im → x ∈ E₂ := by
    rcases hq t with h1 | h1
    · exfalso
      obtain ⟨x, hx, hxr, hre, him⟩ := hpt t ht
      have h2 := hinρ x hx hxr (h1 x hx hxr (by rw [hre, mul_zero]) him)
        (hE₂.circle_subset_disc (Or.inr (Or.inr (hP₂ x hx hxr hre him))))
      rw [h2] at him
      simp at him
    · exact h1
  have hE₁' : ∀ x ∈ e₀.source, e₀ x ∈ ball (0 : ℂ) r →
      (x ∈ E₁ ↔ t * (e₀ x).im ≤ 0 ∧ 0 ≤ s * (e₀ x).re) := by
    intro x hx hxr
    constructor
    · intro hx₁
      have hsre : 0 ≤ s * (e₀ x).re := (hB' x hx hxr).1 (hEu ▸ Or.inl hx₁)
      refine ⟨not_lt.1 fun hpos => ?_, hsre⟩
      have h2 := hinρ x hx hxr hx₁ (hD₂ x hx hxr hsre hpos)
      rw [h2] at hpos
      simp at hpos
    · rintro ⟨him, hsre⟩
      rcases him.lt_or_eq with h1 | h1
      · exact hD₁ x hx hxr hsre (by linarith)
      · have h2 : (e₀ x).im = 0 := by rcases ht with rfl | rfl <;> linarith
        exact (hEi.ge ((hρ' x hx hxr).2 ⟨h2, hsre⟩)).1
  have hE₂' : ∀ x ∈ e₀.source, e₀ x ∈ ball (0 : ℂ) r →
      (x ∈ E₂ ↔ 0 ≤ t * (e₀ x).im ∧ 0 ≤ s * (e₀ x).re) := by
    intro x hx hxr
    constructor
    · intro hx₂
      have hsre : 0 ≤ s * (e₀ x).re := (hB' x hx hxr).1 (hEu ▸ Or.inr hx₂)
      refine ⟨not_lt.1 fun hneg => ?_, hsre⟩
      have h2 := hinρ x hx hxr (hD₁ x hx hxr hsre (by linarith)) hx₂
      rw [h2] at hneg
      simp at hneg
    · rintro ⟨him, hsre⟩
      rcases him.lt_or_eq with h1 | h1
      · exact hD₂ x hx hxr hsre h1
      · have h2 : (e₀ x).im = 0 := by rcases ht with rfl | rfl <;> linarith
        exact (hEi.ge ((hρ' x hx hxr).2 ⟨h2, hsre⟩)).2
  -- the chart
  obtain ⟨e, hes, het, he⟩ := exists_chart_axes e₀ hr hrt hs ht
  have hc : (0 : ℝ) < 5 / r := div_pos (by norm_num) hr
  have hsrc : ∀ x ∈ e.source, x ∈ e₀.source ∧ e₀ x ∈ ball (0 : ℂ) r := fun x hx => by
    rwa [hes] at hx
  have hre0 : ∀ x, (e x).re = 0 ↔ (e₀ x).im = 0 := fun x => by
    rw [(he x).1]
    constructor
    · intro h1
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 hc.ne'
      · rcases ht with rfl | rfl <;> linarith
    · intro h1
      rw [h1, mul_zero, mul_zero]
  have him0 : ∀ x, (e x).im = 0 ↔ (e₀ x).re = 0 := fun x => by
    rw [(he x).2, neg_eq_zero]
    constructor
    · intro h1
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 hc.ne'
      · rcases hs with rfl | rfl <;> linarith
    · intro h1
      rw [h1, mul_zero, mul_zero]
  have hre_ge : ∀ x, 0 ≤ (e x).re ↔ 0 ≤ t * (e₀ x).im := fun x => by
    rw [(he x).1]
    exact mul_nonneg_iff_of_pos_left hc
  have hre_le : ∀ x, (e x).re ≤ 0 ↔ t * (e₀ x).im ≤ 0 := fun x => by
    rw [(he x).1, ← neg_nonneg, ← mul_neg, mul_nonneg_iff_of_pos_left hc, neg_nonneg]
  have him_le : ∀ x, (e x).im ≤ 0 ↔ 0 ≤ s * (e₀ x).re := fun x => by
    rw [(he x).2, neg_nonpos]
    exact mul_nonneg_iff_of_pos_left hc
  refine ⟨β₁, β₂, E₁, E₂, e, hβ₁, hβ₂, hβu, hβi, hE₁, hE₂, hEu, hEi, hE₁o, hE₂o, ?_, ?_, het,
    ?_, ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hes]
    exact ⟨hye, by rw [mem_preimage, hy0]; exact mem_ball_self hr⟩
  · apply Complex.ext
    · rw [(he y).1, hy0]
      simp
    · rw [(he y).2, hy0]
      simp
  · rw [eq_empty_iff_forall_notMem]
    rintro x ⟨hx, hxM⟩
    exact (hoff x (hsrc x hx).1 (hsrc x hx).2).2 hxM
  · rw [eq_empty_iff_forall_notMem]
    rintro x ⟨hx, hxα⟩
    exact (hoff x (hsrc x hx).1 (hsrc x hx).2).1 hxα
  · rw [hre0, hK' x (hsrc x hx).1]
  · rw [him0, hre_le]
    exact hβ₁' x (hsrc x hx).1 (hsrc x hx).2
  · rw [him0, hre_ge]
    exact hβ₂' x (hsrc x hx).1 (hsrc x hx).2
  · rw [hre_le, him_le]
    exact hE₁' x (hsrc x hx).1 (hsrc x hx).2
  · rw [hre_ge, him_le]
    exact hE₂' x (hsrc x hx).1 (hsrc x hx).2

end MarkedSurface
