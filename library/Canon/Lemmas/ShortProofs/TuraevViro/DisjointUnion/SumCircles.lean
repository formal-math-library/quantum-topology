/-
The circles of a disjoint union of triangulated surfaces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.CircleKey
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.SumSurface

/-!
# The circles of a disjoint union

The points of the circles of a disjoint union of triangulated surfaces are those of the two, so a
union of chord-free surfaces is chord-free.  When the labels of the circles increase along the
vertices, the union merged by the keys of the labels has them increasing too, and it agrees on
the circles with every such surface whose parts agree with the two.

## Main definitions

* `ShortProofs.TuraevViro.IsOrderedBy`: the labels increase along the vertices on the circles.

## Main results

* `ShortProofs.TuraevViro.IsSumSurface.isChordFree`: the union is chord-free.
* `ShortProofs.TuraevViro.IsSumSurface.isOrderedBy`: the labels increase on the union.
* `ShortProofs.TuraevViro.IsSumSurface.agreeOnCircles`: agreement from that of the parts.
-/

open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViro

open Function Set BordismB
open _root_.TuraevViro SurfaceTriangulation

variable {N N₁ N₂ : ClosedOrientedManifold 1} {reversed : Bool}
  {S S' : BordismB (ClosedOrientedManifold.empty 1) N}
  {S₁ : BordismB (ClosedOrientedManifold.empty 1) N₁}
  {S₂ : BordismB (ClosedOrientedManifold.empty 1) N₂} {ι ι₁ ι₂ : Type} {p : ι → N.carrier}
  {p₁ : ι₁ → N₁.carrier} {p₂ : ι₂ → N₂.carrier}

/-- The labels `π` increase along the vertices on the circles. -/
def IsOrderedBy (T : SurfaceTriangulation reversed S p) (π : N.carrier → ℕ) : Prop :=
  ∀ (a b : Fin T.triangulation.numVertices) (ya yb : N.carrier),
    T.IsCirclePoint (stdSimplex.vertex a) ya → T.IsCirclePoint (stdSimplex.vertex b) yb →
      a ≤ b → π ya ≤ π yb

/-- The key of a vertex on the circles is its label, when the labels increase. -/
theorem IsOrderedBy.circleKey_eq {T : SurfaceTriangulation reversed S p} {π : N.carrier → ℕ}
    (hT : IsOrderedBy T π) {v : Fin T.triangulation.numVertices} {y : N.carrier}
    (h : T.IsCirclePoint (stdSimplex.vertex v) y) : circleKey T π v = π y :=
  circleKey_of_isCirclePoint π h fun c y' hc hy' => hT c v y' y hy' h hc

namespace IsSumSurface

variable {T : SurfaceTriangulation reversed S p} {T₁ : SurfaceTriangulation reversed S₁ p₁}
  {T₂ : SurfaceTriangulation reversed S₂ p₂}
  {q : (S₁.carrier ⊕ S₂.carrier) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier}
  {i₁ : Fin T₁.triangulation.numVertices → Fin T.triangulation.numVertices}
  {i₂ : Fin T₂.triangulation.numVertices → Fin T.triangulation.numVertices}
  {j₁ : ι₁ → ι} {j₂ : ι₂ → ι} {ν₁ : N₁.carrier → N.carrier} {ν₂ : N₂.carrier → N.carrier}
  (h : IsSumSurface T T₁ T₂ q i₁ i₂ j₁ j₂)
  (hν₁ : ∀ y, q (Sum.inl (S₁.outCollar (⟨0, le_rfl⟩, y))) = S.outCollar (⟨0, le_rfl⟩, ν₁ y))
  (hν₂ : ∀ y, q (Sum.inr (S₂.outCollar (⟨0, le_rfl⟩, y))) = S.outCollar (⟨0, le_rfl⟩, ν₂ y))
  (hν : Surjective (Sum.elim ν₁ ν₂))

include h hν₁ in
/-- A point of the circles of the first part in the union. -/
theorem isCirclePoint_left {x : stdSimplex ℝ (Fin T₁.triangulation.numVertices)}
    {y : N₁.carrier} (hx : T₁.IsCirclePoint x y) :
    T.IsCirclePoint (stdSimplex.map i₁ x) (ν₁ y) := by
  obtain ⟨hm, he⟩ := hx
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hm
  refine ⟨mem_iUnion₂.2 ⟨_, (h.triangulation.faces_iff _).2 (Or.inl ⟨t, ht, rfl⟩),
    map_mem_closedFace h.triangulation.strictMono_left.injective hxt⟩, ?_⟩
  refine (h.triangulation.point_left x hm _).trans ?_
  rw [he]
  exact hν₁ y

include h hν₂ in
/-- A point of the circles of the second part in the union. -/
theorem isCirclePoint_right {x : stdSimplex ℝ (Fin T₂.triangulation.numVertices)}
    {y : N₂.carrier} (hx : T₂.IsCirclePoint x y) :
    T.IsCirclePoint (stdSimplex.map i₂ x) (ν₂ y) := by
  obtain ⟨hm, he⟩ := hx
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hm
  refine ⟨mem_iUnion₂.2 ⟨_, (h.triangulation.faces_iff _).2 (Or.inr ⟨t, ht, rfl⟩),
    map_mem_closedFace h.triangulation.strictMono_right.injective hxt⟩, ?_⟩
  refine (h.triangulation.point_right x hm _).trans ?_
  rw [he]
  exact hν₂ y

include h hν₁ hν₂ hν in
/-- The points of the circles of the union are those of the parts. -/
theorem exists_of_isCirclePoint {z : stdSimplex ℝ (Fin T.triangulation.numVertices)}
    {y : N.carrier} (hz : T.IsCirclePoint z y) :
    (∃ x y₁, T₁.IsCirclePoint x y₁ ∧ stdSimplex.map i₁ x = z ∧ ν₁ y₁ = y) ∨
      ∃ x y₂, T₂.IsCirclePoint x y₂ ∧ stdSimplex.map i₂ x = z ∧ ν₂ y₂ = y := by
  obtain ⟨y₁ | y₂, rfl⟩ := hν y
  · obtain ⟨x, hx⟩ := T₁.exists_isCirclePoint y₁
    exact Or.inl ⟨x, y₁, hx, (h.isCirclePoint_left hν₁ hx).unique hz, rfl⟩
  · obtain ⟨x, hx⟩ := T₂.exists_isCirclePoint y₂
    exact Or.inr ⟨x, y₂, hx, (h.isCirclePoint_right hν₂ hx).unique hz, rfl⟩

include h hν₁ hν₂ hν in
/-- A simplex of the first part on the circles of the union is on its circles. -/
theorem onCircles_of_left {a : Finset (Fin T₁.triangulation.numVertices)} (hne : a.Nonempty)
    (ha : T.OnCircles (a.image i₁)) : T₁.OnCircles a := by
  obtain ⟨z, y, hz, hpos⟩ := ha
  rcases h.exists_of_isCirclePoint hν₁ hν₂ hν hz with ⟨x, y₁, hx, rfl, -⟩ | ⟨x, y₂, -, rfl, -⟩
  · refine ⟨x, y₁, hx, fun v hv => ?_⟩
    have := hpos _ (Finset.mem_image_of_mem i₁ hv)
    rwa [map_coordinate h.triangulation.strictMono_left.injective] at this
  · obtain ⟨v, hv⟩ := hne
    refine absurd (map_coordinate_eq_zero x ?_) (hpos _ (Finset.mem_image_of_mem i₁ hv)).ne'
    rintro ⟨w, hw⟩
    exact h.triangulation.ne v w hw.symm

include h hν₁ hν₂ hν in
/-- A simplex of the second part on the circles of the union is on its circles. -/
theorem onCircles_of_right {a : Finset (Fin T₂.triangulation.numVertices)} (hne : a.Nonempty)
    (ha : T.OnCircles (a.image i₂)) : T₂.OnCircles a := by
  obtain ⟨z, y, hz, hpos⟩ := ha
  rcases h.exists_of_isCirclePoint hν₁ hν₂ hν hz with ⟨x, y₁, -, rfl, -⟩ | ⟨x, y₂, hx, rfl, -⟩
  · obtain ⟨v, hv⟩ := hne
    refine absurd (map_coordinate_eq_zero x ?_) (hpos _ (Finset.mem_image_of_mem i₂ hv)).ne'
    rintro ⟨w, hw⟩
    exact h.triangulation.ne w v hw
  · refine ⟨x, y₂, hx, fun v hv => ?_⟩
    have := hpos _ (Finset.mem_image_of_mem i₂ hv)
    rwa [map_coordinate h.triangulation.strictMono_right.injective] at this

include h hν₁ hν₂ hν in
/-- **A union of chord-free surfaces is chord-free.** -/
theorem isChordFree (h₁ : T₁.IsChordFree) (h₂ : T₂.IsChordFree) : T.IsChordFree := by
  intro a ha hv
  rcases (h.triangulation.faces_iff a).1 ha with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · have ht' : T₁.OnCircles t := h₁ t ht fun v hvt =>
      h.onCircles_of_left hν₁ hν₂ hν (Finset.singleton_nonempty v)
        (by simpa using hv _ (Finset.mem_image_of_mem i₁ hvt))
    obtain ⟨x, y, hx, hpos⟩ := ht'
    exact ⟨_, _, h.isCirclePoint_left hν₁ hx, fun w hw => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
      exact map_pos i₁ x (hpos v hv)⟩
  · have ht' : T₂.OnCircles t := h₂ t ht fun v hvt =>
      h.onCircles_of_right hν₁ hν₂ hν (Finset.singleton_nonempty v)
        (by simpa using hv _ (Finset.mem_image_of_mem i₂ hvt))
    obtain ⟨x, y, hx, hpos⟩ := ht'
    exact ⟨_, _, h.isCirclePoint_right hν₂ hx, fun w hw => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
      exact map_pos i₂ x (hpos v hv)⟩

include h hν₁ hν₂ hν in
/-- A vertex of the union at a point of the circles is one of a part at a point of its circles. -/
theorem exists_of_vertex {v : Fin T.triangulation.numVertices} {y : N.carrier}
    (hv : T.IsCirclePoint (stdSimplex.vertex v) y) :
    (∃ a ya, T₁.IsCirclePoint (stdSimplex.vertex a) ya ∧ i₁ a = v ∧ ν₁ ya = y) ∨
      ∃ b yb, T₂.IsCirclePoint (stdSimplex.vertex b) yb ∧ i₂ b = v ∧ ν₂ yb = y := by
  have hc : T.OnCircles {v} := hv.onCircles_singleton (by simp [stdSimplex.vertex])
  rcases h.triangulation.cover v with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · obtain ⟨ya, hya⟩ := exists_isCirclePoint_vertex (h.onCircles_of_left hν₁ hν₂ hν
      (Finset.singleton_nonempty a) (by rwa [Finset.image_singleton]))
    have := h.isCirclePoint_left hν₁ hya
    rw [stdSimplex.map_vertex] at this
    exact Or.inl ⟨a, ya, hya, rfl, eq_of_isCirclePoint this hv⟩
  · obtain ⟨yb, hyb⟩ := exists_isCirclePoint_vertex (h.onCircles_of_right hν₁ hν₂ hν
      (Finset.singleton_nonempty b) (by rwa [Finset.image_singleton]))
    have := h.isCirclePoint_right hν₂ hyb
    rw [stdSimplex.map_vertex] at this
    exact Or.inr ⟨b, yb, hyb, rfl, eq_of_isCirclePoint this hv⟩

variable {π : N.carrier → ℕ}

include h hν₁ hν₂ hν in
/-- **The labels increase on the union merged by their keys.** -/
theorem isOrderedBy (h₁ : IsOrderedBy T₁ (π ∘ ν₁)) (h₂ : IsOrderedBy T₂ (π ∘ ν₂))
    (hord : ∀ x y, i₁ x < i₂ y ↔ circleKey T₁ (π ∘ ν₁) x ≤ circleKey T₂ (π ∘ ν₂) y) :
    IsOrderedBy T π := by
  intro u v yu yv hu hv huv
  rcases h.exists_of_vertex hν₁ hν₂ hν hu with ⟨a, ya, ha, rfl, rfl⟩ | ⟨a, ya, ha, rfl, rfl⟩ <;>
    rcases h.exists_of_vertex hν₁ hν₂ hν hv with ⟨b, yb, hb, rfl, rfl⟩ | ⟨b, yb, hb, rfl, rfl⟩
  · exact h₁ a b ya yb ha hb (h.triangulation.strictMono_left.le_iff_le.1 huv)
  · have := (hord a b).1 (huv.lt_of_ne (h.triangulation.ne a b))
    rwa [h₁.circleKey_eq ha, h₂.circleKey_eq hb] at this
  · have := (hord b a).not.1 huv.not_gt
    rw [h₁.circleKey_eq hb, h₂.circleKey_eq ha] at this
    exact (not_le.1 this).le
  · exact h₂ a b ya yb ha hb (h.triangulation.strictMono_right.le_iff_le.1 huv)

variable {T' : SurfaceTriangulation reversed S' p}

include h hν₁ hν₂ hν in
/-- **Agreement from that of the parts.**  The union merged by the keys of increasing labels that
tell the parts apart agrees on the circles with a surface on which the labels increase and the
parts agree. -/
theorem agreeOnCircles (h₁ : IsOrderedBy T₁ (π ∘ ν₁)) (h₂ : IsOrderedBy T₂ (π ∘ ν₂))
    (hT' : IsOrderedBy T' π) (hsep : ∀ y y', π (ν₁ y) ≠ π (ν₂ y'))
    (hord : ∀ x y, i₁ x < i₂ y ↔ circleKey T₁ (π ∘ ν₁) x ≤ circleKey T₂ (π ∘ ν₂) y)
    {φ₁ : Fin T₁.triangulation.numVertices → Fin T'.triangulation.numVertices}
    {φ₂ : Fin T₂.triangulation.numVertices → Fin T'.triangulation.numVertices}
    (hφ₁ : StrictMonoOn φ₁ {v | T₁.OnCircles {v}}) (hφ₂ : StrictMonoOn φ₂ {v | T₂.OnCircles {v}})
    (hp₁ : ∀ x y, T₁.IsCirclePoint x y → T'.IsCirclePoint (stdSimplex.map φ₁ x) (ν₁ y))
    (hp₂ : ∀ x y, T₂.IsCirclePoint x y → T'.IsCirclePoint (stdSimplex.map φ₂ x) (ν₂ y)) :
    T.AgreeOnCircles T' := by
  classical
  intro _
  have hbij : Bijective (Sum.elim i₁ i₂) :=
    ⟨h.triangulation.strictMono_left.injective.sumElim h.triangulation.strictMono_right.injective
      h.triangulation.ne, fun v => (h.triangulation.cover v).elim
        (fun ⟨a, ha⟩ => ⟨Sum.inl a, ha⟩) fun ⟨b, hb⟩ => ⟨Sum.inr b, hb⟩⟩
  let e := Equiv.ofBijective _ hbij
  let φ : Fin T.triangulation.numVertices → Fin T'.triangulation.numVertices :=
    fun v => Sum.elim φ₁ φ₂ (e.symm v)
  have hl : ∀ a, φ (i₁ a) = φ₁ a := fun a =>
    congrArg (Sum.elim φ₁ φ₂) (e.symm_apply_apply (Sum.inl a))
  have hr : ∀ b, φ (i₂ b) = φ₂ b := fun b =>
    congrArg (Sum.elim φ₁ φ₂) (e.symm_apply_apply (Sum.inr b))
  -- across the parts the labels decide
  have hcross : ∀ a b ya yb, T₁.IsCirclePoint (stdSimplex.vertex a) ya →
      T₂.IsCirclePoint (stdSimplex.vertex b) yb →
      (i₁ a < i₂ b → φ₁ a < φ₂ b) ∧ (i₂ b < i₁ a → φ₂ b < φ₁ a) := by
    intro a b ya yb ha hb
    have ha' := hp₁ _ _ ha
    have hb' := hp₂ _ _ hb
    rw [stdSimplex.map_vertex] at ha' hb'
    have hk := hord a b
    rw [h₁.circleKey_eq ha, h₂.circleKey_eq hb] at hk
    refine ⟨fun hlt => lt_of_not_ge fun hge => ?_, fun hlt => lt_of_not_ge fun hge => ?_⟩
    · exact hsep ya yb ((hk.1 hlt).antisymm (hT' _ _ _ _ hb' ha' hge))
    · exact hlt.asymm (hk.2 (hT' _ _ _ _ ha' hb' hge))
  refine ⟨φ, ?_, fun z y hz => ?_⟩
  · intro v hv w hw hvw
    obtain ⟨yv, hyv⟩ := exists_isCirclePoint_vertex hv
    obtain ⟨yw, hyw⟩ := exists_isCirclePoint_vertex hw
    rcases h.exists_of_vertex hν₁ hν₂ hν hyv with ⟨a, ya, ha, rfl, -⟩ | ⟨a, ya, ha, rfl, -⟩ <;>
      rcases h.exists_of_vertex hν₁ hν₂ hν hyw with ⟨b, yb, hb, rfl, -⟩ | ⟨b, yb, hb, rfl, -⟩
    · rw [hl, hl]
      exact hφ₁ (ha.onCircles_singleton (by simp [stdSimplex.vertex]))
        (hb.onCircles_singleton (by simp [stdSimplex.vertex]))
        (h.triangulation.strictMono_left.lt_iff_lt.1 hvw)
    · rw [hl, hr]
      exact (hcross a b ya yb ha hb).1 hvw
    · rw [hr, hl]
      exact (hcross b a yb ya hb ha).2 hvw
    · rw [hr, hr]
      exact hφ₂ (ha.onCircles_singleton (by simp [stdSimplex.vertex]))
        (hb.onCircles_singleton (by simp [stdSimplex.vertex]))
        (h.triangulation.strictMono_right.lt_iff_lt.1 hvw)
  · rcases h.exists_of_isCirclePoint hν₁ hν₂ hν hz with ⟨x, y₁, hx, rfl, rfl⟩ |
      ⟨x, y₂, hx, rfl, rfl⟩
    · rw [stdSimplex.map_comp_apply, show φ ∘ i₁ = φ₁ from funext hl]
      exact hp₁ x y₁ hx
    · rw [stdSimplex.map_comp_apply, show φ ∘ i₂ = φ₂ from funext hr]
      exact hp₂ x y₂ hx

end IsSumSurface

end ShortProofs.TuraevViro
