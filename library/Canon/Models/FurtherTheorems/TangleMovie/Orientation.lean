/-
The orientation of a connected surface is determined at one point.
-/
import Canon.FurtherTheorems.TangleMovie
import Canon.Lemmas.Knot.Cobordism.Symm

/-!
# Orientations that agree

Two fields of pairs of forms that orient one surface have the same positive parametrizations near
every point of a connected part of the surface as soon as they do so near one of its points.

## Main results

* `FurtherTheorems.TangleMovie.OrientsAlike.of_isPreconnected`
* `FurtherTheorems.TangleMovie.isPositiveChart_of_orientsAlike`
-/

open Set Filter
open scoped ContDiff Topology

namespace FurtherTheorems.TangleMovie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
  {c c' : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)}

/-- The coordinate change between two parametrizations is continuous. -/
theorem eventually_exists_mem {V W : Set (ℝ × ℝ)} {φ ξ : ℝ × ℝ → E}
    (hφ : Knot.IsPositiveChart S c V φ) (hξ : Knot.IsPositiveChart S c' W ξ) {q r : ℝ × ℝ}
    (hq : q ∈ V) (hqr : φ q = ξ r) {N : Set (ℝ × ℝ)} (hN : IsOpen N) (hNW : N ⊆ W)
    (hr : r ∈ N) : ∀ᶠ x in 𝓝 q, ∃ w ∈ N, ξ w = φ x := by
  obtain ⟨U, hU, hNU⟩ := hξ.exists_isOpen_image hNW hN
  have hrU : φ q ∈ U := by
    have : ξ r ∈ ξ '' N := ⟨r, hr, rfl⟩
    rw [hNU, ← hqr] at this
    exact this.2
  filter_upwards [hφ.isOpen.mem_nhds hq,
    (hφ.differentiableAt hq).continuousAt.preimage_mem_nhds (hU.mem_nhds hrU)] with x hx hxU
  have : φ x ∈ ξ '' N := by
    rw [hNU]
    exact ⟨hφ.mapsTo hx, hxU⟩
  exact this

/-- Near the point `p` the two fields of pairs of forms orient the surface alike. -/
def OrientsAlike (S : Set E) (c c' : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)) (p : E) : Prop :=
  ∃ V φ, Knot.IsPositiveChart S c V φ ∧ Knot.IsPositiveChart S c' V φ ∧ p ∈ φ '' V

/-- If two fields orient the surface alike at the point of a parametrization that is positive for
the first field, then the second field is positive on it there. -/
theorem OrientsAlike.wedge_pos {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → E}
    (hφ : Knot.IsPositiveChart S c V φ) {q : ℝ × ℝ} (hq : q ∈ V) (h : OrientsAlike S c c' (φ q)) :
    0 < Knot.wedge (c' (φ q)) (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1)) := by
  obtain ⟨W, ξ, hξ, hξ', r, hr, hrq⟩ := h
  obtain ⟨a, b, c₀, d, hdet, h1, h2⟩ := hφ.exists_fderiv_eq hξ hq hr hrq.symm
  have := hξ'.wedge_pos hr
  rw [← hrq, h1, h2]
  simp only [Knot.wedge, map_add, map_smul, smul_eq_mul] at this ⊢
  nlinarith [mul_pos hdet this]

/-- Fields that orient a surface alike everywhere have the same positive parametrizations. -/
theorem isPositiveChart_of_orientsAlike (h : ∀ p ∈ S, OrientsAlike S c c' p) {V : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → E} (hφ : Knot.IsPositiveChart S c V φ) : Knot.IsPositiveChart S c' V φ :=
  ⟨hφ.isOpen, hφ.contDiffOn, hφ.injOn, fun _ hV hVo => hφ.exists_isOpen_image hV hVo,
    fun _ hq => (h _ (hφ.mapsTo hq)).wedge_pos hφ hq⟩

/-- Near a point, the sign of a parametrization for the second field is constant. -/
theorem exists_sign {V W : Set (ℝ × ℝ)} {φ ξ : ℝ × ℝ → E} (hφ : Knot.IsPositiveChart S c V φ)
    (hξ : Knot.IsPositiveChart S c' W ξ) {q r : ℝ × ℝ} (hq : q ∈ V) (hr : r ∈ W)
    (hqr : φ q = ξ r) :
    (∀ᶠ x in 𝓝 q, 0 < Knot.wedge (c' (φ x)) (fderiv ℝ φ x (1, 0)) (fderiv ℝ φ x (0, 1))) ∨
      ∀ᶠ x in 𝓝 q, Knot.wedge (c' (φ x)) (fderiv ℝ φ x (1, 0)) (fderiv ℝ φ x (0, 1)) < 0 := by
  have hcont : ∀ {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → E} {c : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)},
      Knot.IsPositiveChart S c V φ → ContinuousOn (fun x => Knot.wedge (c' (ξ r))
        (fderiv ℝ φ x (1, 0)) (fderiv ℝ φ x (0, 1))) V := by
    intro V φ c h
    have h1 : ContinuousOn (fderiv ℝ φ) V :=
      h.contDiffOn.continuousOn_fderiv_of_isOpen h.isOpen (by simp)
    have h2 : ∀ (L : E →L[ℝ] ℝ) (v : ℝ × ℝ), ContinuousOn (fun x => L (fderiv ℝ φ x v)) V :=
      fun L v => L.continuous.comp_continuousOn (h1.clm_apply continuousOn_const)
    exact ((h2 _ _).mul (h2 _ _)).sub ((h2 _ _).mul (h2 _ _))
  -- near `r` the fixed pair of forms is positive on the second parametrization
  have hN : IsOpen (W ∩ (fun x => Knot.wedge (c' (ξ r)) (fderiv ℝ ξ x (1, 0))
      (fderiv ℝ ξ x (0, 1))) ⁻¹' Ioi 0) := (hcont hξ).isOpen_inter_preimage hξ.isOpen isOpen_Ioi
  have hev := eventually_exists_mem hφ hξ hq hqr hN inter_subset_left ⟨hr, hξ.wedge_pos hr⟩
  have hkey : ∀ᶠ x in 𝓝 q, ∃ m : ℝ, m ≠ 0 ∧
      (0 < Knot.wedge (c' (φ x)) (fderiv ℝ φ x (1, 0)) (fderiv ℝ φ x (0, 1)) ↔ 0 < m) ∧
      (0 < Knot.wedge (c' (ξ r)) (fderiv ℝ φ x (1, 0)) (fderiv ℝ φ x (0, 1)) ↔ 0 < m) ∧
      (Knot.wedge (c' (φ x)) (fderiv ℝ φ x (1, 0)) (fderiv ℝ φ x (0, 1)) < 0 ↔ m < 0) ∧
      (Knot.wedge (c' (ξ r)) (fderiv ℝ φ x (1, 0)) (fderiv ℝ φ x (0, 1)) < 0 ↔ m < 0) := by
    filter_upwards [hev, hφ.isOpen.mem_nhds hq] with x ⟨w, ⟨hw, hwpos⟩, hwx⟩ hx
    obtain ⟨m, hm⟩ := hξ.exists_wedge_eq_mul (hφ.differentiableAt hx)
      (by filter_upwards [hφ.isOpen.mem_nhds hx] with y hy using hφ.mapsTo hy) hw hwx.symm
    have h1 := hξ.wedge_pos hw
    rw [hwx] at h1
    have h2 : 0 < Knot.wedge (c' (ξ r)) (fderiv ℝ ξ w (1, 0)) (fderiv ℝ ξ w (0, 1)) := hwpos
    refine ⟨m, ?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl
      have := hφ.wedge_pos hx
      rw [hm, zero_mul] at this
      exact this.ne rfl
    · rw [hm, mul_pos_iff_of_pos_right h1]
    · rw [hm, mul_pos_iff_of_pos_right h2]
    · rw [hm, mul_neg_iff]
      exact ⟨fun h => h.elim (fun h => absurd h.2 h1.not_gt) fun h => h.1, fun h => Or.inr ⟨h, h1⟩⟩
    · rw [hm, mul_neg_iff]
      exact ⟨fun h => h.elim (fun h => absurd h.2 h2.not_gt) fun h => h.1, fun h => Or.inr ⟨h, h2⟩⟩
  have hc := (hcont hφ).continuousAt (hφ.isOpen.mem_nhds hq)
  obtain ⟨m, hm0, -, hm1, -, hm2⟩ := hkey.self_of_nhds
  rcases lt_or_gt_of_ne hm0 with hm | hm
  · right
    filter_upwards [hkey, hc.eventually_lt_const (hm2.2 hm)] with x ⟨_, _, _, _, h3, h4⟩ hx
    exact h3.2 (h4.1 hx)
  · left
    filter_upwards [hkey, hc.eventually_const_lt (hm1.2 hm)] with x ⟨_, _, h3, h4, _, _⟩ hx
    exact h3.2 (h4.1 hx)

/-- Two fields that orient a surface, and orient it alike at one point of a connected part, orient
it alike on this part. -/
theorem OrientsAlike.of_isPreconnected
    (hc : ∀ p ∈ S, ∃ V φ, Knot.IsPositiveChart S c V φ ∧ p ∈ φ '' V)
    (hc' : ∀ p ∈ S, ∃ V φ, Knot.IsPositiveChart S c' V φ ∧ p ∈ φ '' V) {X : Set E}
    (hX : IsPreconnected X) (hXS : X ⊆ S) {p p' : E} (hp : p ∈ X) (hp' : p' ∈ X)
    (h : OrientsAlike S c c' p) : OrientsAlike S c c' p' := by
  -- near every point the two fields orient the surface alike, or nowhere
  have key : ∀ x ∈ S, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ((∀ y ∈ S ∩ U, OrientsAlike S c c' y) ∨ ∀ y ∈ S ∩ U, ¬ OrientsAlike S c c' y) := by
    intro x hx
    obtain ⟨V, φ, hφ, q, hq, rfl⟩ := hc x hx
    obtain ⟨W, ξ, hξ, r, hr, hrq⟩ := hc' _ hx
    rcases exists_sign hφ hξ hq hr hrq.symm with hs | hs
    all_goals
      obtain ⟨N, hN, hNo, hqN⟩ := eventually_nhds_iff.1 (hs.and (hφ.isOpen.mem_nhds hq))
      obtain ⟨U, hU, hNU⟩ := hφ.exists_isOpen_image (fun y hy => (hN y hy).2) hNo
      have hqU : φ q ∈ U := by
        have : φ q ∈ φ '' N := ⟨q, hqN, rfl⟩
        rw [hNU] at this
        exact this.2
    · refine ⟨U, hU, hqU, Or.inl fun y hy => ?_⟩
      have hφN := hφ.mono (fun y hy => (hN y hy).2) hNo
      exact ⟨N, φ, hφN, ⟨hNo, hφN.contDiffOn, hφN.injOn,
        fun _ h1 h2 => hφN.exists_isOpen_image h1 h2, fun z hz => (hN z hz).1⟩, hNU ▸ hy⟩
    · refine ⟨U, hU, hqU, Or.inr fun y hy hya => ?_⟩
      rw [← hNU] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact ((hya.wedge_pos hφ (hN z hz).2).trans (hN z hz).1).false
  choose! U hUo hxU hU using key
  by_contra hn
  have hcov : X ⊆ (⋃ x ∈ {x ∈ S | OrientsAlike S c c' x}, U x) ∪
      ⋃ x ∈ {x ∈ S | ¬ OrientsAlike S c c' x}, U x := by
    intro x hx
    by_cases hxa : OrientsAlike S c c' x
    · exact Or.inl (mem_biUnion (x := x) ⟨hXS hx, hxa⟩ (hxU x (hXS hx)))
    · exact Or.inr (mem_biUnion (x := x) ⟨hXS hx, hxa⟩ (hxU x (hXS hx)))
  obtain ⟨y, hyX, hy1, hy2⟩ := hX _ _ (isOpen_biUnion fun x hx => hUo x hx.1)
    (isOpen_biUnion fun x hx => hUo x hx.1) hcov
    ⟨p, hp, mem_biUnion (x := p) ⟨hXS hp, h⟩ (hxU p (hXS hp))⟩
    ⟨p', hp', mem_biUnion (x := p') ⟨hXS hp', hn⟩ (hxU p' (hXS hp'))⟩
  obtain ⟨x, ⟨hx, hxa⟩, hxy⟩ := mem_iUnion₂.1 hy1
  obtain ⟨x', ⟨hx', hxa'⟩, hxy'⟩ := mem_iUnion₂.1 hy2
  have h1 := (hU x hx).resolve_right fun h => h x ⟨hx, hxU x hx⟩ hxa
  have h2 := (hU x' hx').resolve_left fun h => hxa' (h x' ⟨hx', hxU x' hx'⟩)
  exact h2 y ⟨hXS hyX, hxy'⟩ (h1 y ⟨hXS hyX, hxy⟩)

end FurtherTheorems.TangleMovie
