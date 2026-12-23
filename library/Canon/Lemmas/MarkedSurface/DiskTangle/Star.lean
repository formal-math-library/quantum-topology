/-
The star move of a state sum: a ray of the diagram across a lens at a marked corner.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.RayChart
import Canon.Lemmas.MarkedSurface.DiskTangle.RoomExists
import Canon.Lemmas.MarkedSurface.DiskTangle.Slide
import Canon.Lemmas.MarkedSurface.DiskTangle.StarChart
import Canon.Lemmas.MarkedSurface.DiskTangle.StarCorner
import Canon.Lemmas.MarkedSurface.DiskTangle.StarMonogon
import Canon.Lemmas.MarkedSurface.DiskTangle.SweepEnds

/-!
# The star move

In a sweep of the arc `α` to the arc `β` across a lens with a marked corner `p`, let one ray `ρ`
of the rest `K₀` of the diagram start into the lens at `p` and leave it through `β` at `y`.
The crossing `y` of the diagram `K₀ ∪ β` is resolved in the chart of `IsRayChart`.  One
resolution has a monogon at `p`.  The other one is carried to `K₀ ∪ α` by two sweeps across
lenses that the rest of the diagram does not enter: the strand from `p` through the lens to the
corner `b` is swept to `α`, and then the strand that leaves `p` along `β` and turns at `y` is
swept to the ray `ρ`.  All discs and arcs are images of the two halves of the lens and of their
boundary arcs under the tent pushes implanted through the chart.

The intermediate diagram of the two sweeps is a curve diagram because at `p` the rays of `K₀`
outside the open lens and the two arcs form a star (the common star chart of a sweep at a marked
corner); the sweeps across lenses that the diagram does not enter are ambient isotopies.

## Main statements

* `MarkedSurface.IsRayChart.stateSum_through_eq`, `MarkedSurface.IsRayChart.stateSum_middle_eq`:
  the two sweeps.
* `MarkedSurface.IsRayChart.isCurveDiagram_middle`: the intermediate diagram.
* `MarkedSurface.IsStateSum.star`: the star move.
-/

open Set Topology Metric

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- The picture of the strand of the through resolution that leaves the corner along `β₁`: the
tent over the nonpositive real half axis, and the imaginary axis from `i` upwards. -/
def leftStrand : Set ℂ := {z | z.re ≤ 0 ∧ z.im = max 0 (1 - |z.re|) ∨ z.re = 0 ∧ 1 ≤ z.im}

theorem mem_leftStrand_iff {z : ℂ} :
    z ∈ leftStrand ↔ z.re ≤ 0 ∧ z.im = max 0 (1 - |z.re|) ∨ z.re = 0 ∧ 1 ≤ z.im :=
  Iff.rfl

theorem isClosed_leftStrand : IsClosed leftStrand := by
  unfold leftStrand
  simp only [ofPred_or, ofPred_and]
  exact ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop)
    (by fun_prop))).union ((isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_le (by fun_prop) (by fun_prop)))

/-- The local conditions of a curve diagram at a point pass to every set that agrees with the
diagram near the point. -/
theorem IsCurveDiagram.local_of_inter_eq {M K K' U : Set S} (hK : IsCurveDiagram M K)
    (hU : IsOpen U) {x : S} (hxU : x ∈ U) (h : K ∩ U = K' ∩ U) (hx : x ∈ K') :
    (x ∉ M → PlanarAt K' x {z | z.im = 0} ∨ PlanarAt K' x cross) ∧
      (x ∈ M → ∃ dirs : Finset ℂ, dirs.Nonempty ∧ (∀ u ∈ dirs, ‖u‖ = 1) ∧
        (PlanarAt K' x (star dirs) ∨
          ((∀ u ∈ dirs, 0 < u.im) ∧ HalfPlanarAt K' x (star dirs)))) := by
  have hxK : x ∈ K := (h ▸ (⟨hx, hxU⟩ : x ∈ K' ∩ U) : x ∈ K ∩ U).1
  refine ⟨fun hxM => (hK.unmarked x hxK hxM).imp (fun h' => h'.of_inter_eq hU hxU h)
    fun h' => h'.of_inter_eq hU hxU h, fun hxM => ?_⟩
  obtain ⟨dirs, hne, hnorm, hch⟩ := hK.marked x hxK hxM
  exact ⟨dirs, hne, hnorm, hch.imp (fun h' => h'.of_inter_eq hU hxU h)
    fun h' => ⟨h'.1, h'.2.of_inter_eq hU hxU h⟩⟩

namespace IsRayChart

variable {M B K₀ α β ρ β₁ β₂ E₁ E₂ : Set S} {p b y : S} {e : OpenPartialHomeomorph S ℂ}
  {N : Set S → StateModule M}


/-! ### The rest of the through resolution -/

section rest

variable (hR : IsRayChart M B K₀ α β ρ β₁ β₂ E₁ E₂ p b y e)
include hR

/-- Far from the crossing, the picture of the rest of the through resolution is that of the
rest of the diagram outside the open lens together with `β₁`. -/
theorem mem_rest_iff_of_lt {x : S} (hx : x ∈ e.source) (hr : 4 < ‖e x‖) :
    x ∈ K₀ \ (B \ (α ∪ β)) ∪ β₁ ↔ e x ∈ leftStrand := by
  rw [mem_union, hR.mem_diff_iff hx, hR.mem_left_iff x hx, mem_leftStrand_iff]
  have hn := (Complex.norm_le_abs_re_add_abs_im (e x))
  constructor
  · rintro (⟨a1, a2⟩ | ⟨a1, a2⟩)
    · rw [a1, abs_zero, zero_add, abs_of_nonneg a2] at hn
      exact Or.inr ⟨a1, by linarith⟩
    · rw [a1, abs_zero, add_zero] at hn
      exact Or.inl ⟨a2, by rw [a1, max_eq_left (by linarith)]⟩
  · rintro (⟨a1, a2⟩ | ⟨a1, a2⟩)
    · rcases le_total 0 (1 - |(e x).re|) with h3 | h3
      · rw [max_eq_right h3] at a2
        rw [a2, abs_of_nonneg h3] at hn
        linarith
      · rw [max_eq_left h3] at a2
        exact Or.inr ⟨a2, a1⟩
    · exact Or.inl ⟨a1, by linarith⟩

/-- The rest of the through resolution, without the strand through the lens, is closed. -/
theorem isClosed_rest [T2Space S] : IsClosed (implant e (K₀ \ (B \ (α ∪ β)) ∪ β₁) leftStrand) :=
  isClosed_implant (hR.isClosed_diff.union hR.left.isClosed) isClosed_leftStrand
    hR.subset_target fun _ hx hr => hR.mem_rest_iff_of_lt hx hr

/-- The rest of the through resolution together with `α` is the intermediate diagram. -/
theorem rest_union_arc : implant e (K₀ \ (B \ (α ∪ β)) ∪ β₁) leftStrand ∪ α =
    implant e (K₀ \ (B \ (α ∪ β)) ∪ β₁ ∪ α) leftStrand := by
  ext x
  by_cases hx : x ∈ e.source
  · rw [mem_union, mem_implant_iff_of_mem hx, mem_implant_iff_of_mem hx]
    exact or_iff_left (hR.notMem_arc_of_mem_source hx)
  · rw [mem_union, mem_implant_iff_of_notMem hx, mem_implant_iff_of_notMem hx]
    simp only [mem_union]

/-- The rest of the through resolution meets `α` in the corners only. -/
theorem eq_of_mem_rest_of_mem_arc {x : S}
    (hx : x ∈ implant e (K₀ \ (B \ (α ∪ β)) ∪ β₁) leftStrand) (hxα : x ∈ α) :
    x = p ∨ x = b := by
  have hxs : x ∉ e.source := fun h => hR.notMem_arc_of_mem_source h hxα
  rcases (mem_implant_iff_of_notMem hxs).1 hx with h | h
  · exact hR.eq_of_mem_of_mem_arc h.1 hxα
  · exact Or.inl (hR.eq_of_mem_arc_of_mem_left hxα h)

variable {g : S ≃ₜ S} (hg : ∀ x, x ∉ e.source → g x = x)
  (hd : ∀ x ∈ e.source, g x ∈ e.source ∧ e (g x) = tentDown (e x))
include hg hd

/-- The rest of the through resolution together with the strand through the lens is the
through resolution. -/
theorem rest_union_strand : implant e (K₀ \ (B \ (α ∪ β)) ∪ β₁) leftStrand ∪ g '' (ρ ∪ β₂) =
    implant e (K₀ ∪ β) (smoothing (-1)) := by
  ext x
  by_cases hx : x ∈ e.source
  · rw [mem_union, mem_implant_iff_of_mem hx, image_union, mem_union,
      hR.mem_down_ray_iff hg hd hx, hR.mem_down_right_iff hg hd hx, mem_implant_iff_of_mem hx,
      mem_smoothing_neg_one_iff_tent, mem_leftStrand_iff]
    tauto
  · rw [mem_union, mem_implant_iff_of_notMem hx, mem_image_iff_of_notMem_source hg hd _ hx,
      mem_implant_iff_of_notMem hx]
    constructor
    · rintro ((h | h) | (h | h))
      · exact Or.inl h.1
      · exact Or.inr (hR.left_subset h)
      · exact Or.inl (hR.ray_subset h)
      · exact Or.inr (hR.right_subset h)
    · rintro (h | h)
      · by_cases hxi : x ∈ B \ (α ∪ β)
        · exact Or.inr (Or.inl (hR.mem_ray_of_mem_of_mem_interior h hxi))
        · exact Or.inl (Or.inl ⟨h, hxi⟩)
      · rw [← hR.union] at h
        exact h.elim (fun h => Or.inl (Or.inr h)) fun h => Or.inr (Or.inr h)

/-- The rest of the through resolution meets the strand through the lens in the corners
only. -/
theorem eq_of_mem_rest_of_mem_strand {x : S}
    (hxR : x ∈ implant e (K₀ \ (B \ (α ∪ β)) ∪ β₁) leftStrand) (hxγ : x ∈ g '' (ρ ∪ β₂)) :
    x = p ∨ x = b := by
  by_cases hx : x ∈ e.source
  · exfalso
    have h0 : 0 ≤ max 0 (1 - |(e x).re|) := le_max_left _ _
    have h1' : (e x).re = 0 → max 0 (1 - |(e x).re|) = 1 := fun h => by
      rw [h, abs_zero, sub_zero, max_eq_right zero_le_one]
    rw [image_union, mem_union, hR.mem_down_ray_iff hg hd hx,
      hR.mem_down_right_iff hg hd hx] at hxγ
    rcases (mem_implant_iff_of_mem hx).1 hxR with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases hxγ with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · linarith [h1' c1]
    · linarith [h1' (le_antisymm a1 c2)]
    · linarith
    · linarith [h1' a1]
  · rcases (mem_implant_iff_of_notMem hx).1 hxR with h | h <;>
      rcases (mem_image_iff_of_notMem_source hg hd _ hx).1 hxγ with h' | h'
    · have hxΓ : x ∈ α ∪ β := by
        by_contra hxΓ
        exact h.2 ⟨hR.disk_left_subset (hR.ray_subset_left h'), hxΓ⟩
      rcases hR.eq_of_mem_ray_of_mem_boundary h' hxΓ with h3 | h3
      · exact Or.inl h3
      · exact absurd (h3 ▸ hR.mem_source) hx
    · rcases hR.eq_of_mem_of_mem_boundary h.1 (Or.inr (hR.right_subset h')) with
        h3 | h3 | h3
      · exact Or.inl h3
      · exact absurd (h3 ▸ hR.mem_source) hx
      · exact Or.inr h3
    · rcases hR.eq_of_mem_ray_of_mem_boundary h' (Or.inr (hR.left_subset h)) with h3 | h3
      · exact Or.inl h3
      · exact absurd (h3 ▸ hR.mem_source) hx
    · have h3 : x ∈ β₁ ∩ β₂ := ⟨h, h'⟩
      rw [hR.inter] at h3
      exact absurd (h3 ▸ hR.mem_source) hx

end rest

/-! ### The intermediate diagram -/

/-- The intermediate diagram of the two sweeps is a curve diagram.  Off the strand through the
lens it agrees with the through resolution, near `α` with `K₀ ∪ α`; at the marked corner `p` it
is the star of the rays of `K₀` outside the open lens and of the two arcs. -/
theorem isCurveDiagram_middle [T2Space S] (hR : IsRayChart M B K₀ α β ρ β₁ β₂ E₁ E₂ p b y e)
    (hp : p ∈ M) (hKt : IsCurveDiagram M (implant e (K₀ ∪ β) (smoothing (-1))))
    (hcorner : ∃ dirs : Finset ℂ, dirs.Nonempty ∧ (∀ u ∈ dirs, ‖u‖ = 1) ∧
      (PlanarAt (K₀ \ (B \ (α ∪ β)) ∪ (α ∪ β)) p (star dirs) ∨
        ((∀ u ∈ dirs, 0 < u.im) ∧
          HalfPlanarAt (K₀ \ (B \ (α ∪ β)) ∪ (α ∪ β)) p (star dirs)))) :
    IsCurveDiagram M (implant e (K₀ \ (B \ (α ∪ β)) ∪ β₁ ∪ α) leftStrand) := by
  obtain ⟨g, hg, hd⟩ := hR.exists_pushDown
  rw [← hR.rest_union_arc]
  rw [← hR.rest_union_strand hg hd] at hKt
  have hstrand : ∀ {x : S}, x ∈ implant e (K₀ \ (B \ (α ∪ β)) ∪ β₁) leftStrand →
      x ∈ g '' (ρ ∪ β₂) → x = p ∨ x = b := fun h h' =>
    hR.eq_of_mem_rest_of_mem_strand hg hd h h'
  have harc : ∀ {x : S}, x ∈ implant e (K₀ \ (B \ (α ∪ β)) ∪ β₁) leftStrand → x ∈ α →
      x = p ∨ x = b := fun h h' => hR.eq_of_mem_rest_of_mem_arc h h'
  have hRc := hR.isClosed_rest
  have hoff : ∀ x, x ∉ e.symm '' closedBall (0 : ℂ) 4 →
      (x ∈ implant e (K₀ \ (B \ (α ∪ β)) ∪ β₁) leftStrand ↔
        x ∈ K₀ \ (B \ (α ∪ β)) ∪ β₁) := by
    intro x hxQ
    by_cases hx : x ∈ e.source
    · have hr : 4 < ‖e x‖ := by
        by_contra hle
        exact hxQ ⟨e x, mem_closedBall_zero_iff.2 (not_lt.1 hle), e.left_inv hx⟩
      rw [mem_implant_iff_of_mem hx, hR.mem_rest_iff_of_lt hx hr]
    · exact mem_implant_iff_of_notMem hx
  generalize implant e (K₀ \ (B \ (α ∪ β)) ∪ β₁) leftStrand = R at hKt hstrand harc hRc hoff ⊢
  have hQ : IsClosed (e.symm '' closedBall (0 : ℂ) 4) :=
    ((isCompact_closedBall 0 4).image_of_continuousOn
      (e.continuousOn_symm.mono hR.subset_target)).isClosed
  have hQs : ∀ x, x ∉ e.source → x ∉ e.symm '' closedBall (0 : ℂ) 4 := by
    rintro x hx ⟨z, hz, rfl⟩
    exact hx (e.map_target (hR.subset_target hz))
  have hγc : IsClosed (g '' (ρ ∪ β₂)) :=
    ((hR.ray.isCompact.union hR.right.isCompact).image g.continuous).isClosed
  have hαc : IsClosed α := hR.sweep.left.isClosed
  have key : ∀ x ∈ R ∪ α, (x ∉ M → PlanarAt (R ∪ α) x {z | z.im = 0} ∨
      PlanarAt (R ∪ α) x cross) ∧
      (x ∈ M → ∃ dirs : Finset ℂ, dirs.Nonempty ∧ (∀ u ∈ dirs, ‖u‖ = 1) ∧
        (PlanarAt (R ∪ α) x (star dirs) ∨
          ((∀ u ∈ dirs, 0 < u.im) ∧ HalfPlanarAt (R ∪ α) x (star dirs)))) := by
    intro x hx
    by_cases hxp : x = p
    · -- the marked corner
      rw [hxp]
      refine ⟨fun hpM => absurd hp hpM, fun _ => ?_⟩
      obtain ⟨dirs, hne, hnorm, hch⟩ := hcorner
      have hU : IsOpen (e.symm '' closedBall (0 : ℂ) 4 ∪ β₂)ᶜ :=
        (hQ.union hR.right.isClosed).isOpen_compl
      have hpU : p ∈ (e.symm '' closedBall (0 : ℂ) 4 ∪ β₂)ᶜ := fun h =>
        h.elim (hQs p hR.left_notMem_source) hR.left_notMem_right
      have heq : (K₀ \ (B \ (α ∪ β)) ∪ (α ∪ β)) ∩ (e.symm '' closedBall (0 : ℂ) 4 ∪ β₂)ᶜ =
          (R ∪ α) ∩ (e.symm '' closedBall (0 : ℂ) 4 ∪ β₂)ᶜ := by
        ext x'
        refine and_congr_left fun hx' => ?_
        rw [mem_union, mem_union x' R, hoff x' fun h => hx' (Or.inl h), ← hR.union]
        have hx'β : x' ∉ β₂ := fun h => hx' (Or.inr h)
        simp only [mem_union]
        tauto
      exact ⟨dirs, hne, hnorm, hch.imp (fun h' => h'.of_inter_eq hU hpU heq)
        fun h' => ⟨h'.1, h'.2.of_inter_eq hU hpU heq⟩⟩
    by_cases hxb : x = b
    · -- the other corner
      have hU : IsOpen (e.symm '' closedBall (0 : ℂ) 4 ∪ β₁ ∪ ρ)ᶜ :=
        ((hQ.union hR.left.isClosed).union hR.ray.isClosed).isOpen_compl
      have hbU : x ∈ (e.symm '' closedBall (0 : ℂ) 4 ∪ β₁ ∪ ρ)ᶜ := by
        rw [hxb]
        rintro ((h | h) | h)
        · exact hQs b hR.right_notMem_source h
        · exact hR.right_notMem_left h
        · exact hR.right_notMem_ray h
      have heq : (K₀ ∪ α) ∩ (e.symm '' closedBall (0 : ℂ) 4 ∪ β₁ ∪ ρ)ᶜ =
          (R ∪ α) ∩ (e.symm '' closedBall (0 : ℂ) 4 ∪ β₁ ∪ ρ)ᶜ := by
        ext x'
        refine and_congr_left fun hx' => ?_
        rw [mem_union, mem_union x' R, hoff x' fun h => hx' (Or.inl (Or.inl h))]
        refine or_congr_left ?_
        constructor
        · intro h
          refine Or.inl ⟨h, fun hxi => hx' (Or.inr ?_)⟩
          exact hR.mem_ray_of_mem_of_mem_interior h hxi
        · rintro (h | h)
          · exact h.1
          · exact absurd (Or.inl (Or.inr h)) hx'
      exact hR.sweep.diagram_left.local_of_inter_eq hU hbU heq hx
    by_cases hxα : x ∈ α
    · -- an inner point of `α`
      have hU : IsOpen (R ∪ K₀)ᶜ := (hRc.union hR.sweep.closed).isOpen_compl
      have hxU : x ∈ (R ∪ K₀)ᶜ := by
        rintro (h | h)
        · exact (harc h hxα).elim hxp hxb
        · exact (hR.eq_of_mem_of_mem_arc h hxα).elim hxp hxb
      have heq : (K₀ ∪ α) ∩ (R ∪ K₀)ᶜ = (R ∪ α) ∩ (R ∪ K₀)ᶜ := by
        ext x'
        refine and_congr_left fun hx' => ?_
        rw [mem_union, mem_union x' R]
        exact ⟨fun h => h.elim (fun h => absurd (Or.inr h) hx') Or.inr,
          fun h => h.elim (fun h => absurd (Or.inl h) hx') Or.inr⟩
      exact hR.sweep.diagram_left.local_of_inter_eq hU hxU heq hx
    · -- a point of the through resolution off the strand through the lens
      have hxR : x ∈ R := hx.resolve_right hxα
      have hU : IsOpen (g '' (ρ ∪ β₂) ∪ α)ᶜ := (hγc.union hαc).isOpen_compl
      have hxU : x ∈ (g '' (ρ ∪ β₂) ∪ α)ᶜ := by
        rintro (h | h)
        · exact (hstrand hxR h).elim hxp hxb
        · exact hxα h
      have heq : (R ∪ g '' (ρ ∪ β₂)) ∩ (g '' (ρ ∪ β₂) ∪ α)ᶜ =
          (R ∪ α) ∩ (g '' (ρ ∪ β₂) ∪ α)ᶜ := by
        ext x'
        refine and_congr_left fun hx' => ?_
        rw [mem_union, mem_union x' R]
        exact ⟨fun h => h.elim Or.inl fun h => absurd (Or.inl h) hx',
          fun h => h.elim Or.inl fun h => absurd (Or.inr h) hx'⟩
      exact hKt.local_of_inter_eq hU hxU heq hx
  refine ⟨(hKt.isCompact.of_isClosed_subset hRc subset_union_left).union
    hR.sweep.left.isCompact, fun x hx hxM => (key x hx).1 hxM, fun x hx hxM => (key x hx).2 hxM,
    (hKt.finite_marked.union hR.sweep.diagram_left.finite_marked).subset ?_⟩
  rintro x ⟨hx | hx, hxM⟩
  · exact Or.inl ⟨Or.inl hx, hxM⟩
  · exact Or.inr ⟨Or.inr hx, hxM⟩

/-! ### The two sweeps -/

/-- The first sweep.  The resolution of the crossing `y` that joins the ray to the part `β₂` of
`β` has a strand from `p` through the lens to the corner `b`; sweeping it to `α` gives the
intermediate diagram: `K₀` without the ray, the strand that leaves `p` along `β₁` and turns at
`y`, and `α`. -/
theorem stateSum_through_eq [T2Space S] (hR : IsRayChart M B K₀ α β ρ β₁ β₂ E₁ E₂ p b y e)
    (hslide : ∀ {B K α β : Set S} {a b : S}, IsSweep M B K α β a b → K ∩ B ⊆ {a, b} →
      N (K ∪ α) = N (K ∪ β))
    (hKt : IsCurveDiagram M (implant e (K₀ ∪ β) (smoothing (-1))))
    (hX : IsCurveDiagram M (implant e (K₀ \ (B \ (α ∪ β)) ∪ β₁ ∪ α) leftStrand)) :
    N (implant e (K₀ ∪ β) (smoothing (-1))) =
      N (implant e (K₀ \ (B \ (α ∪ β)) ∪ β₁ ∪ α) leftStrand) := by
  obtain ⟨g, hg, hd⟩ := hR.exists_pushDown
  have hRout : ∀ x, x ∉ e.source → (x ∈ implant e (K₀ \ (B \ (α ∪ β)) ∪ β₁) leftStrand ↔
      x ∈ K₀ \ (B \ (α ∪ β)) ∪ β₁) := fun x hx => mem_implant_iff_of_notMem hx
  have hγout : ∀ x, x ∉ e.source → (x ∈ g '' (ρ ∪ β₂) ↔ x ∈ ρ ∪ β₂) := fun x hx =>
    mem_image_iff_of_notMem_source hg hd _ hx
  have hαg : g '' α = α := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      rwa [hg a fun h => hR.notMem_arc_of_mem_source h ha]
    · exact fun h => ⟨x, h, hg x fun h' => hR.notMem_arc_of_mem_source h' h⟩
  have h1 := hR.rest_union_strand hg hd
  have h2 := hR.rest_union_arc
  -- the rest of the diagram meets the new lens in the corners only
  have hRT : ∀ x ∈ implant e (K₀ \ (B \ (α ∪ β)) ∪ β₁) leftStrand, x ∈ g '' E₂ →
      x = p ∨ x = b := by
    intro x hxR hxT
    by_cases hx : x ∈ e.source
    · exfalso
      have h0 : 0 ≤ max 0 (1 - |(e x).re|) := le_max_left _ _
      have h1' : (e x).re = 0 → max 0 (1 - |(e x).re|) = 1 := fun h => by
        rw [h, abs_zero, sub_zero, max_eq_right zero_le_one]
      obtain ⟨c1, c2⟩ := (hR.mem_down_disk_right_iff hg hd hx).1 hxT
      rcases (mem_implant_iff_of_mem hx).1 hxR with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · linarith [h1' (le_antisymm a1 c1)]
      · linarith [h1' a1]
    · have hxE : x ∈ E₂ := (mem_image_iff_of_notMem_source hg hd _ hx).1 hxT
      rcases (hRout x hx).1 hxR with h | h
      · have hxΓ : x ∈ α ∪ β := by
          by_contra hxΓ
          exact h.2 ⟨hR.disk_right_subset hxE, hxΓ⟩
        rcases hR.eq_of_mem_of_mem_boundary h.1 hxΓ with h3 | h3 | h3
        · exact Or.inl h3
        · exact absurd (h3 ▸ hR.mem_source) hx
        · exact Or.inr h3
      · rcases hR.eq_of_mem_left_of_mem_disk_right h hxE with h3 | h3
        · exact Or.inl h3
        · exact absurd (h3 ▸ hR.mem_source) hx
  have hρβ₂ : ρ ∩ β₂ = {y} := by
    ext x
    constructor
    · rintro ⟨h, h'⟩
      rcases hR.eq_of_mem_ray_of_mem_boundary h (Or.inr (hR.right_subset h')) with h3 | h3
      · exact absurd (h3 ▸ h') hR.left_notMem_right
      · exact h3
    · rintro rfl
      exact ⟨hR.ray.right_mem, hR.right.left_mem⟩
  have hbd : g '' (ρ ∪ (α ∪ β₂)) = g '' (ρ ∪ β₂) ∪ α := by
    rw [image_union, image_union, image_union, hαg]
    ext x
    simp only [mem_union]
    tauto
  have hsweep : IsSweep M (g '' E₂) (implant e (K₀ \ (B \ (α ∪ β)) ∪ β₁) leftStrand)
      (g '' (ρ ∪ β₂)) α p b :=
    { disk := hbd ▸ hR.disk_right.image g
      isOpen := by
        rw [← hbd, ← image_sdiff g.injective]
        exact g.isOpenMap _ hR.isOpen_right
      marked := by
        rintro x ⟨hxT, hxM⟩
        have hx : x ∉ e.source := fun h => hR.notMem_marked_of_mem_source h hxM
        exact hR.sweep.marked
          ⟨hR.disk_right_subset ((mem_image_iff_of_notMem_source hg hd _ hx).1 hxT), hxM⟩
      left := by
        have h := (hR.ray.union hR.right hρβ₂).image (f := g) g.continuous.continuousOn
          g.injective.injOn
        rwa [hg p hR.left_notMem_source, hg b hR.right_notMem_source] at h
      right := hR.sweep.left
      inter := by
        ext x
        constructor
        · rintro ⟨hxγ, hxα⟩
          have hx : x ∉ e.source := fun h => hR.notMem_arc_of_mem_source h hxα
          rcases (hγout x hx).1 hxγ with h | h
          · exact Or.inl (hR.eq_of_mem_ray_of_mem_arc h hxα)
          · exact Or.inr (hR.eq_of_mem_arc_of_mem_right hxα h)
        · rintro (h | h)
          · rw [h]
            exact ⟨(hγout p hR.left_notMem_source).2 (Or.inl hR.ray.left_mem),
              hR.sweep.left.left_mem⟩
          · rw [mem_singleton_iff.1 h]
            exact ⟨(hγout b hR.right_notMem_source).2 (Or.inr hR.right.right_mem),
              hR.sweep.left.right_mem⟩
      closed := hR.isClosed_rest
      crosses := fun x hx hxp hxb =>
        (hx.2.elim (hR.eq_of_mem_rest_of_mem_strand hg hd hx.1)
          (hR.eq_of_mem_rest_of_mem_arc hx.1)).elim (fun h => absurd h hxp) fun h => absurd h hxb
      diagram_left := h1 ▸ hKt
      diagram_right := h2 ▸ hX }
  have h := hslide hsweep fun x hx => hRT x hx.1 hx.2
  rwa [h1, h2] at h

/-- The second sweep.  In the intermediate diagram the strand that leaves `p` along `β₁` and
turns at `y` is swept to the ray `ρ`, across the half `E₁` of the lens and a triangle beyond `y`;
the result is `K₀ ∪ α`. -/
theorem stateSum_middle_eq [T2Space S] (hR : IsRayChart M B K₀ α β ρ β₁ β₂ E₁ E₂ p b y e)
    (hslide : ∀ {B K α β : Set S} {a b : S}, IsSweep M B K α β a b → K ∩ B ⊆ {a, b} →
      N (K ∪ α) = N (K ∪ β))
    (hX : IsCurveDiagram M (implant e (K₀ \ (B \ (α ∪ β)) ∪ β₁ ∪ α) leftStrand)) :
    N (implant e (K₀ \ (B \ (α ∪ β)) ∪ β₁ ∪ α) leftStrand) = N (K₀ ∪ α) := by
  obtain ⟨g, hg, hu⟩ := hR.exists_pushUp
  have hRin : ∀ x ∈ e.source, (x ∈ implant e (K₀ \ (B \ (α ∪ β)) ∪ α)
      {z | z.re = 0 ∧ 1 ≤ z.im} ↔ (e x).re = 0 ∧ 1 ≤ (e x).im) :=
    fun x hx => mem_implant_iff_of_mem hx
  have hRout : ∀ x, x ∉ e.source → (x ∈ implant e (K₀ \ (B \ (α ∪ β)) ∪ α)
      {z | z.re = 0 ∧ 1 ≤ z.im} ↔ x ∈ K₀ \ (B \ (α ∪ β)) ∪ α) :=
    fun x hx => mem_implant_iff_of_notMem hx
  have hτout : ∀ (A : Set S) (x : S), x ∉ e.source → (x ∈ g '' A ↔ x ∈ A) := fun A x hx =>
    mem_image_iff_of_notMem_source hg hu A hx
  have hm1 : ∀ x : S, (e x).re = 0 → max 0 (1 - |(e x).re|) = 1 := fun x h => by
    rw [h, abs_zero, sub_zero, max_eq_right zero_le_one]
  -- the corner beyond `y`
  have ho : g y ∈ e.source ∧ e (g y) = Complex.I := by
    have h := hu y hR.mem_source
    rw [hR.map_eq_zero, tentUp_zero] at h
    exact h
  have hoeq : ∀ x ∈ e.source, (e x).re = 0 → (e x).im = 1 → x = g y := fun x hx h1 h2 =>
    e.injOn hx ho.1 (by rw [ho.2]; exact Complex.ext (by simpa using h1) (by simpa using h2))
  -- the rest of the diagram together with the strand is the intermediate diagram
  have h1 : implant e (K₀ \ (B \ (α ∪ β)) ∪ α) {z | z.re = 0 ∧ 1 ≤ z.im} ∪ g '' β₁ =
      implant e (K₀ \ (B \ (α ∪ β)) ∪ β₁ ∪ α) leftStrand := by
    ext x
    by_cases hx : x ∈ e.source
    · rw [mem_union, hRin x hx, hR.mem_up_left_iff hg hu hx, mem_implant_iff_of_mem hx,
        mem_leftStrand_iff]
      tauto
    · rw [mem_union, hRout x hx, hτout _ x hx, mem_implant_iff_of_notMem hx]
      simp only [mem_union]
      tauto
  -- the rest of the diagram together with the ray is `K₀ ∪ α`
  have h2 : implant e (K₀ \ (B \ (α ∪ β)) ∪ α) {z | z.re = 0 ∧ 1 ≤ z.im} ∪ g '' ρ =
      K₀ ∪ α := by
    ext x
    by_cases hx : x ∈ e.source
    · rw [mem_union, hRin x hx, hR.mem_up_ray_iff hg hu hx, mem_union, hR.mem_iff x hx]
      constructor
      · rintro (h | h)
        · exact Or.inl h.1
        · exact Or.inl h.1
      · rintro (h | h)
        · rcases le_total 1 (e x).im with h3 | h3
          · exact Or.inl ⟨h, h3⟩
          · exact Or.inr ⟨h, h3⟩
        · exact absurd h (hR.notMem_arc_of_mem_source hx)
    · rw [mem_union, hRout x hx, hτout _ x hx]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h.1
        · exact Or.inr h
        · exact Or.inl (hR.ray_subset h)
      · rintro (h | h)
        · by_cases hxi : x ∈ B \ (α ∪ β)
          · exact Or.inr (hR.mem_ray_of_mem_of_mem_interior h hxi)
          · exact Or.inl (Or.inl ⟨h, hxi⟩)
        · exact Or.inl (Or.inr h)
  -- the rest of the diagram meets the two arcs and the lens in the corners only
  have hRτ : ∀ x ∈ implant e (K₀ \ (B \ (α ∪ β)) ∪ α) {z | z.re = 0 ∧ 1 ≤ z.im},
      x ∈ g '' β₁ → x = p ∨ x = g y := by
    intro x hxR hxτ
    by_cases hx : x ∈ e.source
    · obtain ⟨a1, a2⟩ := (hRin x hx).1 hxR
      obtain ⟨c1, -⟩ := (hR.mem_up_left_iff hg hu hx).1 hxτ
      exact Or.inr (hoeq x hx a1 (by rw [c1, hm1 x a1]))
    · have hxβ : x ∈ β₁ := (hτout _ x hx).1 hxτ
      rcases (hRout x hx).1 hxR with h | h
      · rcases hR.eq_of_mem_of_mem_boundary h.1 (Or.inr (hR.left_subset hxβ)) with
          h3 | h3 | h3
        · exact Or.inl h3
        · exact absurd (h3 ▸ hR.mem_source) hx
        · exact absurd (h3 ▸ hxβ) hR.right_notMem_left
      · exact Or.inl (hR.eq_of_mem_arc_of_mem_left h hxβ)
  have hRτ' : ∀ x ∈ implant e (K₀ \ (B \ (α ∪ β)) ∪ α) {z | z.re = 0 ∧ 1 ≤ z.im},
      x ∈ g '' ρ → x = p ∨ x = g y := by
    intro x hxR hxτ
    by_cases hx : x ∈ e.source
    · obtain ⟨a1, a2⟩ := (hRin x hx).1 hxR
      obtain ⟨-, c2⟩ := (hR.mem_up_ray_iff hg hu hx).1 hxτ
      exact Or.inr (hoeq x hx a1 (le_antisymm c2 a2))
    · have hxρ : x ∈ ρ := (hτout _ x hx).1 hxτ
      rcases (hRout x hx).1 hxR with h | h
      · have hxΓ : x ∈ α ∪ β := by
          by_contra hxΓ
          exact h.2 ⟨hR.disk_left_subset (hR.ray_subset_left hxρ), hxΓ⟩
        rcases hR.eq_of_mem_ray_of_mem_boundary hxρ hxΓ with h3 | h3
        · exact Or.inl h3
        · exact absurd (h3 ▸ hR.mem_source) hx
      · exact Or.inl (hR.eq_of_mem_ray_of_mem_arc hxρ h)
  have hRT : ∀ x ∈ implant e (K₀ \ (B \ (α ∪ β)) ∪ α) {z | z.re = 0 ∧ 1 ≤ z.im},
      x ∈ g '' E₁ → x = p ∨ x = g y := by
    intro x hxR hxT
    by_cases hx : x ∈ e.source
    · obtain ⟨a1, a2⟩ := (hRin x hx).1 hxR
      obtain ⟨-, c2⟩ := (hR.mem_up_disk_left_iff hg hu hx).1 hxT
      rw [hm1 x a1] at c2
      exact Or.inr (hoeq x hx a1 (le_antisymm c2 a2))
    · have hxE : x ∈ E₁ := (hτout _ x hx).1 hxT
      rcases (hRout x hx).1 hxR with h | h
      · have hxΓ : x ∈ α ∪ β := by
          by_contra hxΓ
          exact h.2 ⟨hR.disk_left_subset hxE, hxΓ⟩
        rcases hR.eq_of_mem_of_mem_boundary h.1 hxΓ with h3 | h3 | h3
        · exact Or.inl h3
        · exact absurd (h3 ▸ hR.mem_source) hx
        · exact absurd (h3 ▸ hxE) hR.right_notMem_disk_left
      · exact Or.inl (hR.eq_of_mem_arc_of_mem_disk_left h hxE)
  have hβ₁ρ : β₁ ∩ ρ = {p, y} := by
    ext x
    constructor
    · rintro ⟨h, h'⟩
      exact hR.eq_of_mem_ray_of_mem_boundary h' (Or.inr (hR.left_subset h))
    · rintro (h | h)
      · rw [h]
        exact ⟨hR.left.left_mem, hR.ray.left_mem⟩
      · rw [mem_singleton_iff.1 h]
        exact ⟨hR.left.right_mem, hR.ray.right_mem⟩
  have hbd : g '' (ρ ∪ β₁) = g '' β₁ ∪ g '' ρ := by
    rw [image_union, union_comm]
  have hclosed : IsClosed (implant e (K₀ \ (B \ (α ∪ β)) ∪ α) {z | z.re = 0 ∧ 1 ≤ z.im}) := by
    refine isClosed_implant (hR.isClosed_diff.union hR.sweep.left.isClosed) ?_
      hR.subset_target ?_
    · simp only [ofPred_and]
      exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
        (isClosed_le (by fun_prop) (by fun_prop))
    · intro x hx hr
      rw [mem_union, hR.mem_diff_iff hx, mem_ofPred_eq]
      have hn := (Complex.norm_le_abs_re_add_abs_im (e x))
      constructor
      · rintro (⟨a1, a2⟩ | h)
        · rw [a1, abs_zero, zero_add, abs_of_nonneg a2] at hn
          exact ⟨a1, by linarith⟩
        · exact absurd h (hR.notMem_arc_of_mem_source hx)
      · rintro ⟨a1, a2⟩
        exact Or.inl ⟨a1, by linarith⟩
  have hsweep : IsSweep M (g '' E₁) (implant e (K₀ \ (B \ (α ∪ β)) ∪ α)
      {z | z.re = 0 ∧ 1 ≤ z.im}) (g '' β₁) (g '' ρ) p (g y) :=
    { disk := hbd ▸ hR.disk_left.image g
      isOpen := by
        rw [← hbd, ← image_sdiff g.injective]
        exact g.isOpenMap _ hR.isOpen_left
      marked := by
        rintro x ⟨hxT, hxM⟩
        have hx : x ∉ e.source := fun h => hR.notMem_marked_of_mem_source h hxM
        have hxE : x ∈ E₁ := (hτout _ x hx).1 hxT
        rcases hR.sweep.marked ⟨hR.disk_left_subset hxE, hxM⟩ with h | h
        · exact Or.inl h
        · exact absurd (mem_singleton_iff.1 h ▸ hxE) hR.right_notMem_disk_left
      left := by
        have h := hR.left.image (f := g) g.continuous.continuousOn g.injective.injOn
        rwa [hg p hR.left_notMem_source] at h
      right := by
        have h := hR.ray.image (f := g) g.continuous.continuousOn g.injective.injOn
        rwa [hg p hR.left_notMem_source] at h
      inter := by
        rw [← image_inter g.injective, hβ₁ρ, image_pair, hg p hR.left_notMem_source]
      closed := hclosed
      crosses := fun x hx hxp hxb =>
        (hx.2.elim (hRτ x hx.1) (hRτ' x hx.1)).elim (fun h => absurd h hxp) fun h => absurd h hxb
      diagram_left := h1 ▸ hX
      diagram_right := h2 ▸ hR.sweep.diagram_left }
  have h := hslide hsweep fun x hx => hRT x hx.1 hx.2
  rwa [h1, h2] at h

/-! ### The resolution of the crossing -/

/-- The two smoothings of the cross in the chart are the two resolutions of the diagram `K₀ ∪ β`
at the crossing `y`. -/
theorem isResolution (hR : IsRayChart M B K₀ α β ρ β₁ β₂ E₁ E₂ p b y e) :
    IsResolution M (K₀ ∪ β) y (implant e (K₀ ∪ β) (smoothing 1))
      (implant e (K₀ ∪ β) (smoothing (-1))) := by
  have hout : ∀ P : Set ℂ, implant e (K₀ ∪ β) P \ e.source = (K₀ ∪ β) \ e.source := fun P => by
    ext x
    exact and_congr_left fun hx => mem_implant_iff_of_notMem hx
  refine ⟨e, hR.mem_source, hR.map_eq_zero, fun z hz => hR.subset_target ?_, fun x hx => ?_, ?_,
    ?_, ?_, hout _, hout _⟩
  · rw [mem_closedBall_zero_iff]
    have hz' : |z.re| + |z.im| ≤ 1 := hz
    linarith [Complex.norm_le_abs_re_add_abs_im z]
  · exact absurd hx.2 (hR.notMem_marked_of_mem_source hx.1)
  · refine (image_inter_source_eq_iff e).2 fun x hx => ?_
    rw [mem_union, hR.mem_iff x hx, hR.mem_arc_iff hx]
    rfl
  · exact (image_inter_source_eq_iff e).2 fun x hx => mem_implant_iff_of_mem hx
  · exact (image_inter_source_eq_iff e).2 fun x hx => mem_implant_iff_of_mem hx

/-- **The star move**, in the chart of a ray across a lens.  Let a state sum be invariant under
sweeps across lenses that the rest of the diagram does not enter, let the resolution of the
crossing `y` that joins the ray to `β₁` have a monogon, and let the rest of the diagram outside
the open lens be, with the two arcs, a star at the marked corner `p`.  Then the state sum takes
the same value on `K₀ ∪ α` and on `K₀ ∪ β`. -/
theorem stateSum_eq [T2Space S] (hN : IsStateSum M N)
    (hR : IsRayChart M B K₀ α β ρ β₁ β₂ E₁ E₂ p b y e) (hp : p ∈ M)
    (hslide : ∀ {B K α β : Set S} {a b : S}, IsSweep M B K α β a b → K ∩ B ⊆ {a, b} →
      N (K ∪ α) = N (K ∪ β))
    (hcorner : ∃ dirs : Finset ℂ, dirs.Nonempty ∧ (∀ u ∈ dirs, ‖u‖ = 1) ∧
      (PlanarAt (K₀ \ (B \ (α ∪ β)) ∪ (α ∪ β)) p (star dirs) ∨
        ((∀ u ∈ dirs, 0 < u.im) ∧
          HalfPlanarAt (K₀ \ (B \ (α ∪ β)) ∪ (α ∪ β)) p (star dirs))))
    (hmono : HasMonogon M (implant e (K₀ ∪ β) (smoothing 1))) :
    N (K₀ ∪ α) = N (K₀ ∪ β) := by
  have hres := hR.isResolution
  have hKm := hres.isCurveDiagram_left hR.sweep.diagram_right
  have hKt := hres.isCurveDiagram_right hR.sweep.diagram_right
  have hX := hR.isCurveDiagram_middle hp hKt hcorner
  rw [hN.resolution _ _ _ y hR.sweep.diagram_right hKm hKt hres, hN.monogon _ hKm hmono,
    zero_add, hR.stateSum_through_eq hslide hKt hX, hR.stateSum_middle_eq hslide hX]

end IsRayChart

/-! ### The star move -/

variable [T2Space S] {M : Set S} {N : Set S → StateModule M}

/-- **STAR**, in the form of a sweep.  At a marked corner `p` of a lens let exactly one ray `ρ`
of `K₀` start into the lens and leave it through `β` at `y`, nothing else of `K₀` meeting the
lens (except possibly the other corner).  Then `N (K₀ ∪ α) = N (K₀ ∪ β)`: the crossing `y` of
the two rays `ρ`, `β` at `p` can be removed.  (One resolution at `y` has a monogon at `p`, the
other is carried to `K₀ ∪ α` by two sweeps across lenses that the diagram does not enter.) -/
theorem IsStateSum.star (hN : IsStateSum M N) (hM : M.Finite) {B K₀ α β ρ : Set S} {p b y : S}
    (h : IsSweep M B K₀ α β p b) (hp : p ∈ M)
    (hρ : Jordan.IsArc ρ p y) (hρK : ρ ⊆ K₀) (hρB : ρ ⊆ B) (hρβ : ρ ∩ (α ∪ β) = {p, y})
    (hy : y ∈ β) (hyb : y ≠ b) (hKB : K₀ ∩ B ⊆ ρ ∪ {b}) :
    N (K₀ ∪ α) = N (K₀ ∪ β) := by
  obtain ⟨β₁, β₂, E₁, E₂, e, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20⟩ := h.exists_chart_of_ray hM hρ hρK hρB hρβ hy hyb hKB
  have hR : IsRayChart M B K₀ α β ρ β₁ β₂ E₁ E₂ p b y e :=
    ⟨h, hρ, hρK, hρβ, hKB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      h16, h17, h18, h19, h20⟩
  exact hR.stateSum_eq hN hp (fun h' hK => hN.sweep_of_inter_subset hM h' hK)
    (exists_star_diff_of_star_chart (h.exists_star_chart hp)) (hR.hasMonogon hp)

end MarkedSurface
