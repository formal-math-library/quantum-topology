/-
Cusps of a lifted triangulation of a punctured surface and the vertices of the surface under it.
-/
import Canon.Lemmas.FareySet.CornerFan
import Canon.Lemmas.FareySet.LiftedCusp
import Canon.QuantumTeichmuller.InnerChekhovFock
import Canon.Lemmas.FareySet.SurfaceLiftCorners
import Canon.Lemmas.Surface.IdealTriangulationCount
import Canon.Lemmas.Surface.VertexCycle

/-!
# The surface under a lifted triangulation of a punctured surface

An ideal triangulation `T` on the Farey set of a surface of type `(g, 0, p)` is the lift of an
ideal triangulation `T₀` of the surface through a map `π` of corners.  All edges are inner, the
cusps modulo the group are the vertices of `T₀`, and the corners round a cusp `v` are an infinite
chain `(v, w i, w (i + 1))` whose images run periodically round the vertex, one period being
carried to the next by an element of the group fixing `v`.

## Main results

* `FareySet.IdealTriangulation.exists_isPatternUnder`: the surface pattern.
* `FareySet.IdealTriangulation.IsPatternUnder.isInnerEdge`: every edge is inner.
* `FareySet.IdealTriangulation.IsPatternUnder.exists_vertexMap`: cusps modulo the group are the
  vertices.
* `FareySet.IdealTriangulation.IsPatternUnder.exists_periodic_fan`: the corners round a cusp.
-/

namespace FareySet

namespace IdealTriangulation

open Surface (CornerGlued IsOfType)
open Surface.IdealRealization

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {g₀ p₀ n : ℕ}

/-- The triangulation `T₀` of the surface lies under `T` through the map `π` of the corners, and
has no boundary side. -/
structure IsPatternUnder (T : IdealTriangulation G p cusp ι)
    (T₀ : Surface.IdealTriangulation S (Fin n) ι) (π : C × C × C → Fin n × Fin 3) : Prop where
  /-- The first side of a corner lies over the first side of its image. -/
  label_eq : ∀ v x y : C, IsCorner T.label v x y →
    T.label s(v, x) = some (T₀.side (π (v, x, y)).1 (π (v, x, y)).2)
  /-- The corners of a face go to the corners of a face in order. -/
  map_rotate : ∀ v x y : C, IsCorner T.label v x y →
    π (x, y, v) = ((π (v, x, y)).1, (π (v, x, y)).2 + 1)
  /-- Every corner of the surface pattern is an image. -/
  surjective : ∀ c : Fin n × Fin 3, ∃ v x y : C, IsCorner T.label v x y ∧ π (v, x, y) = c
  /-- Two corners have the same image exactly when they differ by the group. -/
  map_eq_iff : ∀ v x y v' x' y' : C, IsCorner T.label v x y → IsCorner T.label v' x' y' →
    (π (v, x, y) = π (v', x', y') ↔ ∃ g : G, g • (v, x, y) = (v', x', y'))
  /-- There is no boundary side. -/
  not_isBoundarySide : ∀ f k, ¬ IsBoundarySide T₀.side f k

/-- A triangulation of a surface of type `(g, 0, p)` on its Farey set lies over a triangulation
of the surface without boundary sides. -/
theorem exists_isPatternUnder (T : IdealTriangulation G p cusp ι) (hS : IsOfType S g₀ 0 p₀) :
    ∃ (n : ℕ) (T₀ : Surface.IdealTriangulation S (Fin n) ι) (π : C × C × C → Fin n × Fin 3),
      T.IsPatternUnder T₀ π := by
  obtain ⟨n, T₀, π, h1, h2, h3, h4⟩ := T.hasCornerMap
  exact ⟨n, T₀, π, h1, h2, h3, h4, T₀.not_isBoundarySide_of_isOfType hS⟩

variable {T : IdealTriangulation G p cusp ι} {T₀ : Surface.IdealTriangulation S (Fin n) ι}
  {π : C × C × C → Fin n × Fin 3}

/-- Every lift of an edge has cusps on both sides. -/
theorem IsPatternUnder.isInnerEdge (h : T.IsPatternUnder T₀ π) (i : ι) : T.IsInnerEdge i := by
  intro a b
  refine (T.forall_exists_sbtw_iff_not_isBoundaryEdge_of_corner_map T₀ π h.label_eq h.map_rotate
    h.surjective h.map_eq_iff i).2 ?_ a b
  rintro ⟨q, hq, huniq⟩
  exact h.not_isBoundarySide q.1 q.2 fun r hr => huniq r (hr.trans hq)

/-- The adjacency matrix is the matrix of the edge form of the pattern. -/
theorem IsPatternUnder.adjacency_eq [DecidableEq ι] (h : T.IsPatternUnder T₀ π) (i j : ι) :
    T.adjacency i j = Surface.edgeForm T₀.side (Pi.single i 1) (Pi.single j 1) :=
  T.adjacency_eq_edgeForm_of_corner_map T₀ π h.label_eq h.map_rotate h.surjective h.map_eq_iff i j

/-- Round every corner there is a next one across its second side. -/
theorem IsPatternUnder.exists_next (h : T.IsPatternUnder T₀ π) {v x y : C}
    (hc : IsCorner T.label v x y) : ∃ z, IsCorner T.label v y z := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hc.2.2.2
  have hedge : T.IsEdge s(y, v) := Option.isSome_iff_exists.2 ⟨i, hi⟩
  obtain ⟨c, hc'⟩ := h.isInnerEdge i y v hi
  obtain ⟨z, hz, h1, h2⟩ := T.exists_face hedge hc'
  refine ⟨z, hz.cyclic_right, ?_, h1, h2⟩
  rw [Sym2.eq_swap]
  exact hedge

/-- **The next corner round a cusp lies over the next corner round the vertex.** -/
theorem IsPatternUnder.map_next (h : T.IsPatternUnder T₀ π) {v x y z : C}
    (hc : IsCorner T.label v x y) (hc' : IsCorner T.label v y z) :
    cornerPerm T₀.side_le_two h.not_isBoundarySide (π (v, x, y)) = π (v, y, z) := by
  have hr : IsCorner T.label y v x := hc.rotate.rotate
  have e : π (y, v, x) = ((π (v, x, y)).1, (π (v, x, y)).2 + 2) := by
    rw [h.map_rotate x y v hc.rotate, h.map_rotate v x y hc, add_assoc]
    rfl
  refine (cornerGlued_iff T₀.side_le_two h.not_isBoundarySide _ _).1 ⟨fun heq => ?_, ?_⟩
  · obtain ⟨g, hg⟩ := (h.map_eq_iff _ _ _ _ _ _ hc' hr).1 (heq.trans e.symm)
    simp only [Prod.smul_mk, Prod.mk.injEq] at hg
    obtain ⟨hgv, hgy, -⟩ := hg
    have hne : v ≠ y := fun hvy => by
      have h1 := T.label_eq_none_of_isDiag s(y, v) (by simp [hvy])
      have h2 := hc.2.2.2
      rw [h1] at h2
      cases h2
    have hg2 : g ^ 2 = 1 := T.eq_one_of_smul_eq (g ^ 2) v y hne
      (by rw [sq, mul_smul, hgv, hgy]) (by rw [sq, mul_smul, hgy, hgv])
    rw [T.eq_one_of_pow_eq_one g 2 two_ne_zero hg2, one_smul] at hgv
    exact hne hgv
  · have h1 := h.label_eq y v x hr
    rw [e, Sym2.eq_swap, h.label_eq v y z hc'] at h1
    exact Option.some_injective _ h1

/-- **Cusps modulo the group are the vertices.**  There is a map from the cusps onto the
vertices which sends a cusp to the vertex of the image of each of its corners, and identifies two
cusps exactly when they differ by the group. -/
theorem IsPatternUnder.exists_vertexMap (h : T.IsPatternUnder T₀ π) :
    ∃ vtx : C → Quot (CornerGlued T₀.side),
      (∀ v x y, IsCorner T.label v x y → vtx v = Quot.mk _ (π (v, x, y))) ∧
      Function.Surjective vtx ∧ ∀ v v', vtx v = vtx v' ↔ ∃ g : G, g • v = v' := by
  classical
  have := T.isFareyAction
  have hex : ∀ v : C, ∃ x y, IsCorner T.label v x y := by
    intro v
    obtain ⟨a, b, c, hc, hv⟩ := exists_isCorner_of_cusp T.not_crosses T.finite_crosses
      T.exists_crosses T.exists_three v
    rcases hv with rfl | rfl | rfl
    exacts [⟨_, _, hc⟩, ⟨_, _, hc.rotate⟩, ⟨_, _, hc.rotate.rotate⟩]
  choose x₁ y₁ h₁ using hex
  let vtx : C → Quot (CornerGlued T₀.side) := fun v => Quot.mk _ (π (v, x₁ v, y₁ v))
  have hwd : ∀ v x y, IsCorner T.label v x y → vtx v = Quot.mk _ (π (v, x, y)) := by
    intro v x y hc
    have hchain := reflTransGen_isCorner T.not_crosses T.finite_crosses T.exists_crosses
      (h₁ v) hc
    change Quot.mk _ (π (v, x₁ v, y₁ v)) = _
    obtain ⟨b, hb⟩ : ∃ b : C × C, b = (x, y) := ⟨_, rfl⟩
    rw [← hb] at hchain
    rw [show (v, x, y) = (v, b.1, b.2) by rw [hb]]
    clear hb hc x y
    induction hchain with
    | refl => rfl
    | @tail a b _ hab ih =>
      rw [ih]
      obtain ⟨ha, hb', heq | heq⟩ := hab
      · rw [← heq] at hb' ⊢
        have h1 := h.map_next ha hb'
        exact (Quot.sound ((cornerGlued_iff T₀.side_le_two h.not_isBoundarySide _ _).2 h1)).symm
      · rw [← heq] at ha ⊢
        have h1 := h.map_next hb' ha
        exact Quot.sound ((cornerGlued_iff T₀.side_le_two h.not_isBoundarySide _ _).2 h1)
  have hinv : ∀ (g : G) v, vtx (g • v) = vtx v := by
    intro g v
    have hc := h₁ v
    have hgc := isCorner_smul T.label_smul g hc
    rw [hwd _ _ _ hgc, hwd _ _ _ hc, (h.map_eq_iff _ _ _ _ _ _ hc hgc).2 ⟨g, rfl⟩]
  refine ⟨vtx, hwd, fun w => ?_, fun v v' => ⟨fun hvv => ?_, ?_⟩⟩
  · obtain ⟨c, rfl⟩ := Quot.exists_rep w
    obtain ⟨v, x, y, hc, rfl⟩ := h.surjective c
    exact ⟨v, hwd v x y hc⟩
  · -- the orbit of the cusp is constant on the corners of a vertex
    choose lv lx ly hl hπ using h.surjective
    let orb : Fin n × Fin 3 → Quotient (MulAction.orbitRel G C) := fun c => ⟦lv c⟧
    have horb : ∀ {v x y : C}, IsCorner T.label v x y → orb (π (v, x, y)) = ⟦v⟧ := by
      intro v x y hc
      obtain ⟨g, hg⟩ := (h.map_eq_iff _ _ _ _ _ _ hc (hl (π (v, x, y)))).1 (hπ _).symm
      exact Quotient.sound ⟨g, (Prod.ext_iff.1 hg).1⟩
    have hstep : ∀ a b, CornerGlued T₀.side a b → orb a = orb b := by
      intro a b hab
      obtain ⟨z, hz⟩ := h.exists_next (hl b)
      have h1 := h.map_next (hl b) hz
      rw [hπ, (cornerGlued_iff T₀.side_le_two h.not_isBoundarySide a b).1 hab] at h1
      rw [h1, horb hz]
    have h2 := congrArg (Quot.lift orb hstep) hvv
    change orb _ = orb _ at h2
    rw [horb (h₁ v), horb (h₁ v')] at h2
    obtain ⟨g, hg⟩ := Quotient.exact h2
    exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
  · rintro ⟨g, rfl⟩
    exact (hinv g v).symm

/-- **The periodic fan round a cusp.**  Starting from a corner `(v, x, y)` the corners round `v`
are `(v, w i, w (i + 1))`, with images the iterates of the passage to the next corner; after a
period `m` of the image, an element of the group fixing `v` carries `w i` to `w (i + m)`. -/
theorem IsPatternUnder.exists_periodic_fan (h : T.IsPatternUnder T₀ π) {v x y : C}
    (hc : IsCorner T.label v x y) :
    ∃ (w : ℕ → C) (g : G), w 0 = x ∧ w 1 = y ∧ g • v = v ∧
      (∀ i, IsCorner T.label v (w i) (w (i + 1))) ∧
      (∀ i, π (v, w i, w (i + 1)) =
        (cornerPerm T₀.side_le_two h.not_isBoundarySide)^[i] (π (v, x, y))) ∧
      ∀ i, i ≤ 1 → w (i + Function.minimalPeriod
        (cornerPerm T₀.side_le_two h.not_isBoundarySide) (π (v, x, y))) = g • w i := by
  set σ := cornerPerm T₀.side_le_two h.not_isBoundarySide
  let β := {q : C × C // IsCorner T.label v q.1 q.2}
  have hnext : ∀ q : β, ∃ q' : β, q'.1.1 = q.1.2 := fun q => by
    obtain ⟨z, hz⟩ := h.exists_next q.2
    exact ⟨⟨(q.1.2, z), hz⟩, rfl⟩
  choose nx hnx using hnext
  let u : ℕ → β := fun i => nx^[i] ⟨(x, y), hc⟩
  have hu : ∀ i, (u (i + 1)).1.1 = (u i).1.2 := fun i => by
    simp only [u, Function.iterate_succ', Function.comp_apply]
    exact hnx _
  let w : ℕ → C := fun i => (u i).1.1
  have hw : ∀ i, IsCorner T.label v (w i) (w (i + 1)) := fun i => by
    simp only [w, hu]
    exact (u i).2
  have hπ : ∀ i, π (v, w i, w (i + 1)) = σ^[i] (π (v, x, y)) := by
    intro i
    induction i with
    | zero => simp only [w, hu]; rfl
    | succ i ih =>
      rw [Function.iterate_succ', Function.comp_apply, ← ih]
      exact (h.map_next (hw i) (hw (i + 1))).symm
  set m := Function.minimalPeriod σ (π (v, x, y)) with hm
  have hend : π (v, w m, w (m + 1)) = π (v, w 0, w 1) := by
    rw [hπ, hπ 0, hm, Function.iterate_minimalPeriod]
    rfl
  obtain ⟨g, hg⟩ := (h.map_eq_iff _ _ _ _ _ _ (hw 0) (hw m)).1 hend.symm
  simp only [Prod.smul_mk, Prod.mk.injEq] at hg
  refine ⟨w, g, rfl, ?_, hg.1, hw, hπ, fun i hi => ?_⟩
  · exact hu 0
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
    · rw [zero_add]
      exact hg.2.1.symm
    · rw [add_comm]
      exact hg.2.2.symm

end IdealTriangulation

end FareySet
