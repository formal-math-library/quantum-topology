/-
Corner charts: a marked corner of a lens in slope coordinates.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.CornerPlane
import Canon.MarkedSurface.CurveDiagram

/-!
# Corner charts

`MarkedSurface.IsCornerChart B K₀ α β a dirs W f g s₀` is the form in which the chain of star
moves at a marked corner `a` of a lens uses a chart at `a`: the lens is the cone `|re z| ≤ im z`,
its two arcs are the two rays that bound the cone, and the rest of the diagram is a star.  It
holds for a planar and for a half-planar chart with these properties alike, and the chain is
built from it without distinguishing the two.
-/

open Set Topology Complex

namespace MarkedSurface

open CornerChain

variable {S : Type*} [TopologicalSpace S]

/-- A *corner chart* of the lens `B` between the arcs `α` and `β` at their common end `a`,
where `K₀` is the rest of the diagram: a map `f` from an open neighbourhood `W` of `a` into the
plane, continuous and injective, with `f a = 0`, in which `K₀` is the star with directions
`dirs`, none of them along `α` or `β`, the arcs `α` and `β` are the rays `re z = im z ≥ 0` and
`re z = -im z ≥ 0`, and `B` is the cone `|re z| ≤ im z` between them; `g` inverts `f` over the
cone up to the height `s₀`; over the open upper half-plane `f` is a planar chart of `S`; and a
set that near `a` is the star with one more ray into the open upper half-plane satisfies at `a`
the condition on a curve diagram at a marked point.  (Both a planar chart and a half-planar
chart at `a` in which the sets are as described give such data.) -/
structure IsCornerChart (B K₀ α β : Set S) (a : S) (dirs : Finset ℂ) (W : Set S) (f : S → ℂ)
    (g : ℂ → S) (s₀ : ℝ) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen W
  /-- The corner lies in the domain. -/
  mem : a ∈ W
  /-- The corner is mapped to the origin. -/
  map_corner : f a = 0
  /-- The chart is continuous. -/
  continuousOn : ContinuousOn f W
  /-- The chart is injective. -/
  injOn : InjOn f W
  /-- The height of the cone is positive. -/
  pos : 0 < s₀
  /-- The inverse is continuous on the cone. -/
  continuousOn_symm : ContinuousOn g (cone s₀)
  /-- The inverse maps the cone into the domain. -/
  mapsTo_symm : MapsTo g (cone s₀) W
  /-- The inverse is a right inverse on the cone. -/
  right_inv : ∀ z ∈ cone s₀, f (g z) = z
  /-- Over the open upper half-plane the chart is a planar chart. -/
  chart : ∃ e : OpenPartialHomeomorph S ℂ, e.source = {x | x ∈ W ∧ 0 < (f x).im} ∧
    ∀ x ∈ e.source, e x = f x
  /-- No direction of the star is along the two arcs. -/
  off_cone : ∀ w ∈ dirs, |w.re| ≠ w.im
  /-- The rest of the diagram is the star. -/
  diagram : ∀ x ∈ W, (x ∈ K₀ ↔ f x ∈ star dirs)
  /-- The first arc is the ray `re z = im z ≥ 0`. -/
  left : ∀ x ∈ W, (x ∈ α ↔ (f x).re = (f x).im ∧ 0 ≤ (f x).im)
  /-- The second arc is the ray `re z = -im z ≥ 0`. -/
  right : ∀ x ∈ W, (x ∈ β ↔ (f x).re = -(f x).im ∧ 0 ≤ (f x).im)
  /-- The lens is the cone. -/
  lens : ∀ x ∈ W, (x ∈ B ↔ |(f x).re| ≤ (f x).im)
  /-- A star with one more ray is a star at the corner. -/
  star : ∀ (K' : Set S) (u : ℂ) (s : ℝ), 0 < s → ‖u‖ = 1 → 0 < u.im →
    (∀ x ∈ W, (f x).im < s → (x ∈ K' ↔ f x ∈ star dirs ∨ f x ∈ star {u})) →
    ∃ D : Finset ℂ, D.Nonempty ∧ (∀ v ∈ D, ‖v‖ = 1) ∧
      (PlanarAt K' a (star D) ∨ ((∀ v ∈ D, 0 < v.im) ∧ HalfPlanarAt K' a (star D)))

namespace IsCornerChart

variable {B K₀ α β : Set S} {a : S} {dirs : Finset ℂ} {W : Set S} {f : S → ℂ} {g : ℂ → S}
  {s₀ : ℝ}

theorem zero_mem_cone (hC : IsCornerChart B K₀ α β a dirs W f g s₀) : (0 : ℂ) ∈ cone s₀ :=
  ⟨by simp, by simpa using hC.pos.le⟩

/-- The inverse is a left inverse over the cone. -/
theorem left_inv (hC : IsCornerChart B K₀ α β a dirs W f g s₀) {x : S} (hx : x ∈ W)
    (hfx : f x ∈ cone s₀) : g (f x) = x :=
  hC.injOn (hC.mapsTo_symm hfx) hx (hC.right_inv _ hfx)

theorem symm_zero (hC : IsCornerChart B K₀ α β a dirs W f g s₀) : g 0 = a := by
  have h := hC.left_inv hC.mem (by rw [hC.map_corner]; exact hC.zero_mem_cone)
  rwa [hC.map_corner] at h

theorem injOn_symm (hC : IsCornerChart B K₀ α β a dirs W f g s₀) : InjOn g (cone s₀) :=
  fun z hz w hw h => by rw [← hC.right_inv z hz, ← hC.right_inv w hw, h]

/-- Membership in the image of a part of the cone, in the chart. -/
theorem mem_image_iff (hC : IsCornerChart B K₀ α β a dirs W f g s₀) {E : Set ℂ}
    (hE : E ⊆ cone s₀) {x : S} (hx : x ∈ W) : x ∈ g '' E ↔ f x ∈ E := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    rwa [hC.right_inv z (hE hz)]
  · intro h
    exact ⟨f x, h, hC.left_inv hx (hE h)⟩

theorem image_subset (hC : IsCornerChart B K₀ α β a dirs W f g s₀) {E : Set ℂ}
    (hE : E ⊆ cone s₀) : g '' E ⊆ W := by
  rintro _ ⟨z, hz, rfl⟩
  exact hC.mapsTo_symm (hE hz)

/-- The part of the domain below a height is open. -/
theorem isOpen_below (hC : IsCornerChart B K₀ α β a dirs W f g s₀) (s : ℝ) :
    IsOpen {x | x ∈ W ∧ (f x).im < s} :=
  hC.continuousOn.isOpen_inter_preimage hC.isOpen
    (t := {z : ℂ | z.im < s}) (isOpen_lt continuous_im continuous_const)

/-- Over the open upper half-plane the rest of the diagram is given by the slopes. -/
theorem mem_diagram_iff (hC : IsCornerChart B K₀ α β a dirs W f g s₀) {x : S} (hx : x ∈ W)
    (him : 0 < (f x).im) : x ∈ K₀ ↔ f x ∈ slopeStar (slopes dirs) := by
  rw [hC.diagram x hx, mem_star_iff_mem_slopeStar him]

/-- The other end of the arcs is not in the domain. -/
theorem notMem_of_mem_inter (hC : IsCornerChart B K₀ α β a dirs W f g s₀) {b : S}
    (hb : b ∈ α ∩ β) (hab : a ≠ b) : b ∉ W := by
  intro hbW
  have h1 := (hC.left b hbW).1 hb.1
  have h2 := (hC.right b hbW).1 hb.2
  have h3 : (f b).im = 0 := by linarith [h1.1, h2.1]
  have h4 : f b = 0 := Complex.ext (by rw [h1.1, h3]; rfl) h3
  exact hab (hC.injOn hC.mem hbW (by rw [hC.map_corner, h4]))

end IsCornerChart

end MarkedSurface
