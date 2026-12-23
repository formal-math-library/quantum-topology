/-
Tests of the crossings of arcs: a square, the pentagon, an annulus, self-folded triangles.
-/
import Canon.MarkedSurface.SnakeGraph.CrossingPath
import Canon.Lemmas.MarkedSurface.SnakeGraph.CrossingArc
import Canon.Lemmas.MarkedSurface.SnakeGraph.TestPaths
import Canon.Lemmas.MarkedSurface.SnakeGraph.RadiusCrossing
import Canon.Lemmas.MarkedSurface.SnakeGraph.RealisationChart

/-!
# The crossings of arcs on small triangulations

One diagonal of a square crosses the other in the middle. In the pentagon cut by two chords an arc
joins the outer triangles through the middle one, in either direction, and none goes from one of
them to the other in one step, stays in a triangle or turns back. Around an annulus an arc meets an
arc of the triangulation again after the others. The inner side of a self-folded triangle is crossed
from one copy to the other, also twice in a row. Where every arc lies on one side only nothing can
be crossed.

A curve has one record only. It has its crossings at the times `1, …, d`, on the sides left and
entered, and is on no side in between. It comes from the vertex opposite to the first side and goes
to the one opposite to the last. If there are any crossings, then they determine it up to homotopy.

Every ordinary arc outside an ideal triangulation has its crossings recorded in this way. There the
recorded arcs of neighbouring crossings differ, and an inner side of a self-folded triangle is
crossed between two crossings of its loop, so that winding about a puncture is met only by arcs that
cross themselves; an arc that ends in such a triangle, at the puncture, has come through its loop.
-/

noncomputable section

namespace MarkedSurface.CrossingPathTest

open Set Surface TestTriangles Manifold Filter
open scoped Manifold Topology

/-- The sides of the pentagon cut by the arcs `0` and `1`, and of the self-folded triangle with the
radius `0`: its second and its third side. -/
theorem side_tables :
    pentagonSides = ![![.inr 0, .inl 1, .inr 1], ![.inl 0, .inr 2, .inl 1],
        ![.inr 3, .inr 4, .inl 0]] ∧
      foldedSides = ![![.inr 0, .inl 0, .inl 0]] :=
  ⟨rfl, funext fun f => by rw [Subsingleton.elim f 0]; rfl⟩

/-- The diagonal of a square, run through at constant speed from corner to corner: it meets the
other diagonal in the middle. -/
theorem exists_diagonal : ∀ side : Fin 2 → Fin 3 → Fin 1 ⊕ Fin 4,
    side = ![![.inl 0, .inr 0, .inr 1], ![.inl 0, .inr 2, .inr 3]] →
      ∃ c : CrossingPath side 1, ∃ γ ∈ recordedArcs side c.face c.exit c.entry, ∀ t,
        (t.1 ≤ 1 → ∃ x : idealTriangle, x.1 = ![t.1 / 2, t.1 / 2, 1 - t.1] ∧
          γ t = IdealRealization.mk side 0 x) ∧
        (1 ≤ t.1 → ∃ x : idealTriangle, x.1 = ![(2 - t.1) / 2, (2 - t.1) / 2, t.1 - 1] ∧
          γ t = IdealRealization.mk side 1 x) := by
  intro side hside
  obtain ⟨x, hx⟩ : ∃ x : Fin 2 → C(unitInterval, stdSimplex ℝ (Fin 3)), ∀ s,
      (x 0 s).1 = ![s.1 / 2, s.1 / 2, 1 - s.1] ∧
        (x 1 s).1 = ![(1 - s.1) / 2, (1 - s.1) / 2, s.1] := by
    let q : C(unitInterval, stdSimplex ℝ (Fin 3)) :=
      ⟨fun m => ⟨![m / 2, m / 2, 1 - m], fun i => by
        have h0 := m.2.1
        have h1 := sub_nonneg.2 m.2.2
        fin_cases i <;> simp <;> linarith, by simp [Fin.sum_univ_three]⟩,
        Continuous.subtype_mk (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop) _⟩
    exact ⟨![q, q.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩], fun s => ⟨rfl, by
      simp [q]⟩⟩
  have hp : ∀ j s, s ≠ 0 → s ≠ 1 → ∀ i, 0 < (x j s).1 i := by
    intro j s h h' i
    have h0 := unitInterval.pos_iff_ne_zero.2 h
    have h1 := unitInterval.lt_one_iff_ne_one.2 h'
    fin_cases j <;> fin_cases i <;> simp [hx] <;> first | exact h0 | exact h1
  have h1 : x 0 1 = sideMiddle 0 := Subtype.ext (funext fun i => by
    fin_cases i <;> simp [hx, sideMiddle])
  have h0 : x 1 0 = sideMiddle 0 := Subtype.ext (funext fun i => by
    fin_cases i <;> simp [hx, sideMiddle])
  obtain ⟨γ, hγ⟩ : ∃ γ : C(Ioo (0 : ℝ) ((1 : ℕ) + 1), IdealRealization side),
      ∀ (j : Fin 2) (s : unitInterval) (h : ((j : ℕ) + s : ℝ) ∈ Ioo (0 : ℝ) ((1 : ℕ) + 1)),
        ∃ hx, γ ⟨(j : ℕ) + s, h⟩ = IdealRealization.mk side j ⟨(x j s).1, hx⟩ := by
    obtain ⟨H, hH⟩ := exists_glued_curve (side := side) (face := id) (U := Unit) (d := 1)
      (fun j => (x j).comp ⟨Prod.snd, continuous_snd⟩)
      (fun j _ s h => mem_idealTriangle_of_piece (hp j)
        (fun e => by
          subst e
          fin_cases j
          · simp at h
          · exact h0 ▸ sideMiddle_mem 0)
        (fun e => by
          subst e
          fin_cases j
          · exact h1 ▸ sideMiddle_mem 0
          · norm_num at h))
      fun j _ h h' => by
        fin_cases j
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, Fin.zero_eta, Fin.castSucc_zero,
          Fin.succ_zero_eq_one, h0, h1]
        exact mk_sideMiddle (by simp [hside])
    exact ⟨H.comp ⟨fun t => ((), t), by fun_prop⟩, fun j s h => ⟨_, hH j () s h⟩⟩
  refine ⟨{ exists_triangulation := hside ▸ exists_idealTriangulation_side (by decide +kernel)
              (by decide +kernel)
            face := id
            exit := fun _ => 0
            entry := fun _ => 0
            label := fun _ => 0
            side_exit := hside ▸ by decide
            side_entry := hside ▸ by decide
            exit_ne_entry := by decide
            entry_ne_exit := fun j j' e => absurd e (by omega)
            eq_of_side_inr := hside ▸ by decide +kernel }, γ,
    ⟨x, ⟨2, by simp [hx]⟩, ⟨2, by simp [hx]⟩, fun j => by fin_cases j; simp [h0, h1, sideMiddle],
      fun j k => by fin_cases j <;> fin_cases k <;> simp [hx], hp, hγ⟩,
    fun t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · obtain ⟨hx', h⟩ := hγ 0 ⟨t.1, t.2.1.le, ht⟩ (by simpa using t.2)
    exact ⟨⟨_, hx'⟩, (hx _).1, by simpa using h⟩
  · have h2 : t.1 - 1 ≤ 1 := by have := t.2.2; push_cast at this; linarith
    obtain ⟨hx', h⟩ := hγ 1 ⟨t.1 - 1, sub_nonneg.2 ht, h2⟩ (by simpa using t.2)
    refine ⟨⟨_, hx'⟩, (hx _).2.trans ?_, by simpa using h⟩
    simp only [sub_sub_eq_add_sub, one_add_one_eq_two]

/-- Through the pentagon: the three triangles in order, and in the opposite order, crossing the
two arcs in the two orders. -/
theorem exists_paths_pentagon :
    (∃ c : CrossingPath pentagonSides 2,
        c.face 0 = 0 ∧ c.face 1 = 1 ∧ c.face 2 = 2 ∧ c.label 0 = 1 ∧ c.label 1 = 0) ∧
      ∃ c : CrossingPath pentagonSides 2,
        c.face 0 = 2 ∧ c.face 1 = 1 ∧ c.face 2 = 0 ∧ c.label 0 = 0 ∧ c.label 1 = 1 :=
  ⟨⟨forwardPath, rfl, rfl, rfl, rfl, rfl⟩, ⟨backwardPath, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The sides that lie on the arcs of the pentagon: two for each arc. -/
theorem pentagon_sides_on_arcs : ∀ (f : Fin 3) (i : Fin 3) (l : Fin 2),
    pentagonSides f i = Sum.inl l ↔
      (l = 1 ∧ (f = 0 ∧ i = 1 ∨ f = 1 ∧ i = 2)) ∨ (l = 0 ∧ (f = 1 ∧ i = 0 ∨ f = 2 ∧ i = 2)) := by
  decide

/-- One crossing of the pentagon joins the middle triangle with one of the outer ones. -/
theorem face_of_one_crossing : ∀ c : CrossingPath pentagonSides 1,
    c.face 0 = 1 ∧ c.face 1 ≠ 1 ∨ c.face 0 ≠ 1 ∧ c.face 1 = 1 := by
  intro c
  have key : ∀ (f g i j : Fin 3) (l : Fin 2), pentagonSides f i = Sum.inl l →
      pentagonSides g j = Sum.inl l → (f, i) ≠ (g, j) →
      f = 1 ∧ g ≠ 1 ∨ f ≠ 1 ∧ g = 1 := by decide
  exact key _ _ _ _ _ (c.side_exit 0) (c.side_entry 0) (c.exit_ne_entry 0)

/-- No path of the pentagon turns back: with two crossings it ends away from its first
triangle. -/
theorem face_two_ne_face_zero : ∀ c : CrossingPath pentagonSides 2, c.face 2 ≠ c.face 0 := by
  intro c
  have key : ∀ (f g i j : Fin 3) (l : Fin 2), pentagonSides f i = Sum.inl l →
      pentagonSides g j = Sum.inl l → (f, i) ≠ (g, j) →
      f = 0 ∧ i = 1 ∧ g = 1 ∧ j = 2 ∨ f = 1 ∧ i = 2 ∧ g = 0 ∧ j = 1 ∨
        f = 1 ∧ i = 0 ∧ g = 2 ∧ j = 2 ∨ f = 2 ∧ i = 2 ∧ g = 1 ∧ j = 0 := by decide
  have hb := c.entry_ne_exit 0 1 rfl
  have k0 := key _ _ _ _ _ (c.side_exit 0) (c.side_entry 0) (c.exit_ne_entry 0)
  have k1 := key _ _ _ _ _ (c.side_exit 1) (c.side_entry 1) (c.exit_ne_entry 1)
  have e1 : Fin.succ (0 : Fin 2) = (1 : Fin 3) := rfl
  have e2 : Fin.castSucc (1 : Fin 2) = (1 : Fin 3) := rfl
  have e3 : Fin.succ (1 : Fin 2) = (2 : Fin 3) := rfl
  have e4 : Fin.castSucc (0 : Fin 2) = (0 : Fin 3) := rfl
  rw [e1, e4] at k0
  rw [e2, e3] at k1
  omega

/-- The inner side of a self-folded triangle is crossed from one copy to the other, staying in
the triangle. -/
theorem exists_path_folded :
    ∃ c : CrossingPath foldedSides 1, c.face 0 = c.face 1 ∧ c.exit 0 ≠ c.entry 0 :=
  ⟨{ exists_triangulation := Surface.exists_idealTriangulation_side (by decide +kernel)
       (by decide +kernel),
     face := fun _ => 0, exit := fun _ => 1, entry := fun _ => 2, label := fun _ => 0,
     side_exit := fun _ => rfl, side_entry := fun _ => rfl,
     exit_ne_entry := fun _ => by decide, entry_ne_exit := fun _ _ _ => by decide }, rfl, by decide⟩

/-- One arc may be crossed twice in a row: twice around the inner side of a self-folded triangle,
leaving each time by the same side and never by the side just entered. -/
theorem exists_path_winding :
    ∃ c : CrossingPath foldedSides 2,
      c.label 0 = c.label 1 ∧ c.exit 0 = c.exit 1 ∧ c.entry 0 ≠ c.exit 1 :=
  ⟨windingPath, rfl, rfl, windingPath.entry_ne_exit 0 1 rfl⟩

/-- Every side of an arc that lies on one side only leads nowhere. -/
theorem isEmpty_of_single_side :
    ∀ (side : Fin 1 → Fin 3 → Fin 3 ⊕ Fin 0), (∀ i, side 0 i = Sum.inl i) →
      IsEmpty (CrossingPath side 1) := by
  intro side h
  refine ⟨fun c => c.exit_ne_entry 0 (Prod.ext (Subsingleton.elim _ _) ?_)⟩
  have h1 := c.side_exit 0
  have h2 := c.side_entry 0
  rw [Subsingleton.elim (c.face (Fin.castSucc 0)) 0, h] at h1
  rw [Subsingleton.elim (c.face (Fin.succ 0)) 0, h] at h2
  exact (Sum.inl.inj h1).trans (Sum.inl.inj h2).symm

/-- In two triangles with their sides glued in order, each crossing leads from a side to the side
with the same number in the other triangle; a path that crosses two different sides comes back to
its first triangle. -/
theorem exists_path_glued :
    ∀ (side : Fin 2 → Fin 3 → Fin 3 ⊕ Fin 0), (∀ f i, side f i = Sum.inl i) →
      ∃ c : CrossingPath side 2, c.face 2 = c.face 0 ∧ ∀ j, c.exit j = c.entry j :=
  fun side h =>
    ⟨{ exists_triangulation := by
         obtain rfl : side = fun _ i => Sum.inl i := funext fun f => funext (h f)
         exact Surface.exists_idealTriangulation_side (by decide +kernel) (by decide +kernel),
       face := ![0, 1, 0], exit := ![0, 1], entry := ![0, 1], label := ![0, 1],
       side_exit := fun j => (h _ _).trans (by fin_cases j <;> rfl),
       side_entry := fun j => (h _ _).trans (by fin_cases j <;> rfl),
       exit_ne_entry := fun j => by fin_cases j <;> simp,
       entry_ne_exit := fun j j' e => by fin_cases j <;> fin_cases j' <;> simp_all,
       eq_of_side_inr := fun e => e.elim0 },
      rfl, fun _ => rfl⟩

/-- Around an annulus cut by four arcs from circle to circle: an arc with five crossings, which
crosses the four in turn and then the first one again, so that this one counts twice in the product
over the crossings. -/
theorem exists_path_annulus :
    ∃ c : CrossingPath (![![.inl 0, .inr 0, .inl 1], ![.inl 1, .inl 2, .inr 1],
        ![.inl 2, .inr 2, .inl 3], ![.inl 3, .inl 0, .inr 3]] : Fin 4 → Fin 3 → Fin 4 ⊕ Fin 4) 5,
      c.label = ![0, 1, 2, 3, 0] ∧
        ∀ x : Fin 4 → ℤ, ∏ j, x (c.label j) = x 0 ^ 2 * x 1 * x 2 * x 3 :=
  ⟨{ exists_triangulation := exists_idealTriangulation_side (by decide +kernel)
       (by decide +kernel),
     face := ![3, 0, 1, 2, 3, 0], exit := ![1, 2, 1, 2, 1], entry := fun _ => 0,
     label := ![0, 1, 2, 3, 0], side_exit := by decide, side_entry := by decide,
     exit_ne_entry := by decide, entry_ne_exit := by decide }, rfl, fun x => by
    simp only [Fin.prod_univ_five]
    show x 0 * x 1 * x 2 * x 3 * x 0 = _
    ring⟩

/-- Round a puncture in a bigon with the sides `2`, `3`, which lies inside the loop `1` with the
radius `0`: one arc crosses the bigon and meets the loop, the radius and the loop again in between;
another one comes through the loop and ends at the puncture. -/
theorem exists_paths_bigon :
    ∀ side : Fin 4 → Fin 3 → Fin 4 ⊕ Fin 4,
      side = ![![.inl 1, .inl 0, .inl 0], ![.inl 2, .inl 3, .inl 1], ![.inl 2, .inr 0, .inr 1],
        ![.inl 3, .inr 2, .inr 3]] →
      (∃ c : CrossingPath side 5, c.label = ![2, 1, 0, 1, 3] ∧ c.face 2 = 0 ∧ c.face 3 = 0) ∧
        ∃ c : CrossingPath side 2, c.label = ![2, 1] ∧ c.face 2 = 0 := by
  rintro side rfl
  exact ⟨⟨tripleTilePath, rfl, rfl, rfl⟩,
    { exists_triangulation := exists_idealTriangulation_side (by decide +kernel)
        (by decide +kernel),
      face := ![2, 1, 0], exit := ![0, 2], entry := ![0, 0], label := ![2, 1],
      side_exit := by decide, side_entry := by decide, exit_ne_entry := by decide,
      entry_ne_exit := by decide }, rfl, rfl⟩

/-- Boundary segments are not crossed: a triangle with three of them has no path with a
crossing. -/
theorem isEmpty_of_boundary :
    ∀ (d : ℕ) (side : Fin 1 → Fin 3 → Fin 1 ⊕ Fin 3), (∀ i, side 0 i = Sum.inr i) → 0 < d →
      IsEmpty (CrossingPath side d) := by
  intro d side h hd
  refine ⟨fun c => ?_⟩
  have h1 := c.side_exit ⟨0, hd⟩
  rw [Subsingleton.elim (c.face _) 0, h] at h1
  simp at h1

/-- Two triangles that share an arc have four more sides, on boundary segments of their own: they
do not fit on three. -/
theorem isEmpty_of_three_segments :
    ∀ side : Fin 2 → Fin 3 → Fin 1 ⊕ Fin 3, IsEmpty (CrossingPath side 1) := by
  refine fun side => ⟨fun c => ?_⟩
  let A : Finset (Fin 2 × Fin 3) :=
    {(c.face (Fin.castSucc 0), c.exit 0), (c.face (Fin.succ 0), c.entry 0)}
  have key : ∀ p ∈ Aᶜ, ∃ e, side p.1 p.2 = Sum.inr e := fun p hp => by
    cases h : side p.1 p.2 with
    | inr e => exact ⟨e, rfl⟩
    | inl l =>
      rw [Subsingleton.elim l (c.label 0)] at h
      exact absurd (by simpa [A] using c.sides_label 0 p.1 p.2 h) (Finset.mem_compl.1 hp)
  choose! e he using key
  have h2 : A.card ≤ 2 := Finset.card_le_two
  have h4 := Finset.card_compl A
  have h3 := Finset.card_le_card_of_injOn e (fun _ _ => Finset.mem_univ _) fun p hp q hq h =>
    c.eq_of_side_inr (e p) p q (he p hp) (h ▸ he q hq)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h3 h4
  omega

/-- Without crossings a path is a triangle. -/
theorem existsUnique_path_zero :
    ∀ f : Fin 3, ∃! c : CrossingPath pentagonSides 0, c.face 0 = f := by
  intro f
  refine ⟨{ exists_triangulation := Surface.exists_idealTriangulation_side (by decide +kernel)
              (by decide +kernel),
            face := fun _ => f, exit := Fin.elim0, entry := Fin.elim0, label := Fin.elim0,
            side_exit := fun j => j.elim0, side_entry := fun j => j.elim0,
            exit_ne_entry := fun j => j.elim0, entry_ne_exit := fun j => j.elim0 }, rfl,
    fun c hc => ?_⟩
  obtain ⟨_, face, exit, entry, label, _, _, _, _⟩ := c
  obtain rfl : exit = Fin.elim0 := funext fun j => j.elim0
  obtain rfl : entry = Fin.elim0 := funext fun j => j.elim0
  obtain rfl : label = Fin.elim0 := funext fun j => j.elim0
  obtain rfl : face = fun _ => f := funext fun j => by
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    exact hc
  rfl

/-- An arc on one side only is not crossed into another triangle. -/
theorem isEmpty_of_one_sided :
    ∀ (side : Fin 2 → Fin 3 → Fin 1 ⊕ Fin 5),
      (∀ f i, side f i = Sum.inl 0 ↔ f = 0 ∧ i = 0) → IsEmpty (CrossingPath side 1) := by
  intro side h
  refine ⟨fun c => c.exit_ne_entry 0 ?_⟩
  have h1 := c.side_exit 0
  have h2 := c.side_entry 0
  rw [Subsingleton.elim (c.label 0) 0, h] at h1 h2
  exact Prod.ext (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm)

/-- An arc has a triangle on either side and no third one, so a side labelling with one label on
three different sides has no path with a crossing. -/
theorem isEmpty_of_three_sides :
    ∀ (side : Fin 3 → Fin 3 → Fin 1 ⊕ Fin 6),
      (∀ f i, side f i = Sum.inl 0 ↔ i = 0) → IsEmpty (CrossingPath side 1) := by
  intro side h
  refine ⟨fun c => ?_⟩
  have key : ∀ a b : Fin 3 × Fin 3,
      ∃ f : Fin 3, (f, (0 : Fin 3)) ≠ a ∧ (f, (0 : Fin 3)) ≠ b := by
    decide
  obtain ⟨f, h1, h2⟩ := key (c.face (Fin.castSucc 0), c.exit 0) (c.face (Fin.succ 0), c.entry 0)
  exact (c.sides_label 0 f 0 (by rw [(h f 0).2 rfl, Subsingleton.elim (c.label 0) 0])).elim h1 h2

/-- A path is determined by its first triangle and the sides by which it leaves: at each crossing
the side entered is the other side of the arc. -/
theorem path_unique {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E} {d : ℕ}
    (c c' : CrossingPath side d) (h0 : c.face 0 = c'.face 0) (hexit : c.exit = c'.exit) :
    c = c' := by
  have hstep : ∀ j : Fin d, c.face j.castSucc = c'.face j.castSucc →
      c.label j = c'.label j ∧ c.face j.succ = c'.face j.succ ∧ c.entry j = c'.entry j := by
    intro j hj
    have hl : c.label j = c'.label j :=
      Sum.inl_injective ((c.side_exit j).symm.trans
        ((by rw [hj, hexit] : side (c.face j.castSucc) (c.exit j) = _).trans (c'.side_exit j)))
    refine ⟨hl, ?_⟩
    rcases c'.sides_label j (c.face j.succ) (c.entry j) (hl ▸ c.side_entry j) with e | e
    · exact absurd (e.trans (by rw [hj, hexit])) (c.exit_ne_entry j).symm
    · exact Prod.mk.inj e
  have hface : c.face = c'.face := funext fun i => Fin.induction h0 (fun j hj => (hstep j hj).2.1) i
  have hentry : c.entry = c'.entry := funext fun j => (hstep j (congrFun hface _)).2.2
  have hlabel : c.label = c'.label := funext fun j => (hstep j (congrFun hface _)).1
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := c
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := c'
  subst hface hexit hentry hlabel
  rfl

/-- The same arc is crossed twice in a row only through a self-folded triangle: the triangle in
between has that arc on two different sides. -/
theorem folded_of_label_eq {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E} {d : ℕ}
    (c : CrossingPath side d) (j j' : Fin d) (hj : (j : ℕ) + 1 = j')
    (hl : c.label j = c.label j') :
    c.entry j ≠ c.exit j' ∧
      side (c.face j.succ) (c.exit j') = side (c.face j.succ) (c.entry j) := by
  refine ⟨c.entry_ne_exit j j' hj, ?_⟩
  have e : j'.castSucc = j.succ := Fin.ext (by simp; omega)
  rw [c.side_entry j, hl, ← c.side_exit j', e]

/-- **The third side.** A triangle between two crossings has exactly one side by which it is neither
entered nor left. -/
theorem existsUnique_third_side {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E} {d : ℕ}
    (c : CrossingPath side d) (j j' : Fin d) (hj : (j : ℕ) + 1 = j') :
    ∃! k, k ≠ c.entry j ∧ k ≠ c.exit j' :=
  (by decide : ∀ a b : Fin 3, a ≠ b → ∃ k, (k ≠ a ∧ k ≠ b) ∧ ∀ l, l ≠ a ∧ l ≠ b → l = k) _ _
    (c.entry_ne_exit j j' hj)

/-- The crossings of a path can be read backwards. -/
theorem exists_reverse {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E} {d : ℕ}
    (c : CrossingPath side d) : ∃ c' : CrossingPath side d,
      (∀ i, c'.face i = c.face i.rev) ∧ ∀ j, c'.label j = c.label j.rev := by
  have e1 : ∀ j : Fin d, (Fin.castSucc j).rev = j.rev.succ := fun j => Fin.ext (by simp; omega)
  have e2 : ∀ j : Fin d, (Fin.succ j).rev = j.rev.castSucc := fun j => Fin.ext (by simp)
  refine ⟨{ exists_triangulation := c.exists_triangulation, face := fun i => c.face i.rev,
            exit := fun j => c.entry j.rev, entry := fun j => c.exit j.rev,
            label := fun j => c.label j.rev,
            side_exit := fun j => by rw [e1]; exact c.side_entry _,
            side_entry := fun j => by rw [e2]; exact c.side_exit _,
            exit_ne_entry := fun j => by rw [e1, e2]; exact (c.exit_ne_entry _).symm,
            entry_ne_exit := fun j j' h => (c.entry_ne_exit j'.rev j.rev
              (by simp only [Fin.val_rev]; omega)).symm,
            eq_of_side_inr := c.eq_of_side_inr },
    fun _ => rfl, fun _ => rfl⟩

/-- **The crossing points.** At the time `j + 1` of a crossing an arc with a given record is on the
side left and on the side entered, and on no other side. So it is there on the recorded arc. -/
theorem crossing_point_iff {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E} {d : ℕ}
    (c : CrossingPath side d) {γ : C(Ioo (0 : ℝ) (d + 1), IdealRealization side)}
    (hγ : γ ∈ recordedArcs side c.face c.exit c.entry) (j : Fin d)
    (h : (j : ℝ) + 1 ∈ Ioo (0 : ℝ) (d + 1)) (f : F) (k : Fin 3) :
    (∃ x : idealTriangle, x.1 (k + 2) = 0 ∧ IdealRealization.mk side f x = γ ⟨j + 1, h⟩) ↔
      (f, k) = (c.face j.castSucc, c.exit j) ∨ (f, k) = (c.face j.succ, c.entry j) := by
  obtain ⟨T, hT⟩ := c.exists_triangulation
  obtain ⟨x, -, -, hs, -, -, hx⟩ := hγ
  obtain ⟨h1, e1⟩ := hx j.castSucc 1 (by simpa using h)
  obtain ⟨h2, e2⟩ := hx j.succ 0 (by simpa using h)
  have t1 : γ ⟨j + 1, h⟩ = IdealRealization.mk side (c.face j.castSucc) ⟨_, h1⟩ := by
    rw [← e1]; simp
  have t2 : γ ⟨j + 1, h⟩ = IdealRealization.mk side (c.face j.succ) ⟨_, h2⟩ := by
    rw [← e2]; simp
  constructor
  · rintro ⟨y, hy, e⟩
    rcases (IdealRealization.mk_eq_mk_iff (hT ▸ T.sideLeTwo)).1 (e.trans t1) with
      ⟨rfl, h⟩ | ⟨k', l, -, h, hk', hl, -⟩
    · exact Or.inl (by rw [side_unique y.2 hy (by rw [h]; exact (hs j).1)])
    · obtain rfl := side_unique y.2 hy hk'
      obtain rfl := side_unique h1 hl (hs j).1
      exact c.sides_label j f k (h.trans (c.side_exit j))
  · rintro (e | e) <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    · exact ⟨⟨_, h1⟩, (hs j).1, t1.symm⟩
    · exact ⟨⟨_, h2⟩, (hs j).2, t2.symm⟩

/-- Between the times `j` and `j + 1` the arc is inside the triangle `face j`. -/
theorem exists_inside_face {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E} {d : ℕ}
    (c : CrossingPath side d) {γ : C(Ioo (0 : ℝ) (d + 1), IdealRealization side)}
    (hγ : γ ∈ recordedArcs side c.face c.exit c.entry) (j : Fin (d + 1)) (t : Ioo (0 : ℝ) (d + 1))
    (ht : t.1 ∈ Ioo (j : ℝ) (j + 1)) :
    ∃ x : idealTriangle, (∀ i, 0 < x.1 i) ∧ IdealRealization.mk side (c.face j) x = γ t := by
  obtain ⟨x, -, -, -, -, hp, hx⟩ := hγ
  let s : unitInterval := ⟨t.1 - j, sub_nonneg.2 ht.1.le, sub_le_iff_le_add'.2 ht.2.le⟩
  have e : ((j : ℕ) + s : ℝ) = t.1 := add_sub_cancel _ _
  obtain ⟨h, h'⟩ := hx j s (e ▸ t.2)
  refine ⟨⟨_, h⟩, hp j s (fun h => ?_) fun h => ?_, ?_⟩
  · exact (sub_pos.2 ht.1).ne' (congrArg Subtype.val h)
  · exact (sub_lt_iff_lt_add'.2 ht.2).ne (congrArg Subtype.val h)
  · rw [← h']
    congr 1
    exact Subtype.ext e

/-- **The crossings.** The arc is on a side of a triangle at the times `1, …, d` only. -/
theorem on_side_iff {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E} {d : ℕ}
    (c : CrossingPath side d) {γ : C(Ioo (0 : ℝ) (d + 1), IdealRealization side)}
    (hγ : γ ∈ recordedArcs side c.face c.exit c.entry) (t : Ioo (0 : ℝ) (d + 1)) :
    (∃ f k, ∃ x : idealTriangle, x.1 k = 0 ∧ IdealRealization.mk side f x = γ t) ↔
      ∃ j : Fin d, t.1 = j + 1 := by
  constructor
  · rintro ⟨f, k, y, hy, e⟩
    by_contra! hno
    obtain ⟨T, hT⟩ := c.exists_triangulation
    have hfl : ⌊t.1⌋₊ < d + 1 := (Nat.floor_lt t.2.1.le).2 (by exact_mod_cast t.2.2)
    have h1 : (⌊t.1⌋₊ : ℝ) ≠ t.1 := fun h => by
      have hpos : 0 < ⌊t.1⌋₊ := by exact_mod_cast h.symm ▸ t.2.1
      refine hno ⟨⌊t.1⌋₊ - 1, by omega⟩ ?_
      have : ((⌊t.1⌋₊ - 1 : ℕ) : ℝ) + 1 = ⌊t.1⌋₊ := by
        rw [Nat.cast_sub hpos]; push_cast; ring
      exact (this.trans h).symm
    obtain ⟨x, hx, e'⟩ := exists_inside_face c hγ ⟨_, hfl⟩ t
      ⟨lt_of_le_of_ne (Nat.floor_le t.2.1.le) h1, Nat.lt_floor_add_one _⟩
    rcases (IdealRealization.mk_eq_mk_iff (hT ▸ T.sideLeTwo)).1 (e'.trans e.symm) with
      ⟨-, h⟩ | ⟨l, m, -, -, h, -⟩
    · exact (hx k).ne' (h ▸ hy)
    · exact (hx _).ne' h
  · rintro ⟨j, hj⟩
    have h : (j : ℝ) + 1 ∈ Ioo (0 : ℝ) (d + 1) := hj ▸ t.2
    obtain ⟨x, hx, e⟩ := (crossing_point_iff c hγ j h _ _).2 (Or.inl rfl)
    exact ⟨_, _, x, hx, e.trans (congrArg _ (Subtype.ext hj.symm))⟩

/-- **The end points.** The arc comes from a vertex `v` of its first triangle and goes to a vertex
`w` of its last one. They are opposite to the sides that are crossed there. If nothing is crossed,
then they are two vertices of the triangle. -/
theorem exists_ends {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E} {d : ℕ}
    (c : CrossingPath side d) {γ : C(Ioo (0 : ℝ) (d + 1), IdealRealization side)}
    (hγ : γ ∈ recordedArcs side c.face c.exit c.entry) : ∃ v w : Fin 3, (d = 0 → v ≠ w) ∧
      (∀ j : Fin d, (j.1 = 0 → v = c.exit j + 2) ∧ (j.1 + 1 = d → w = c.entry j + 2)) ∧
      ∀ r < (1 : ℝ),
        (∀ᶠ t : Ioo (0 : ℝ) (d + 1) in comap Subtype.val (𝓝 0),
          ∃ x : idealTriangle, r < x.1 v ∧ IdealRealization.mk side (c.face 0) x = γ t) ∧
        ∀ᶠ t : Ioo (0 : ℝ) (d + 1) in comap Subtype.val (𝓝 (d + 1)),
          ∃ x : idealTriangle, r < x.1 w ∧
            IdealRealization.mk side (c.face (Fin.last d)) x = γ t := by
  obtain ⟨x, ⟨v, hv⟩, ⟨w, hw⟩, hs, hn, -, hx⟩ := hγ
  -- near one of its ends a piece is near the vertex there
  have near : ∀ (j : Fin (d + 1)) (p : unitInterval) (i : Fin 3), (x j p).1 i = 1 → ∀ r < (1 : ℝ),
      (∀ᶠ t : Ioo (0 : ℝ) (d + 1) in comap Subtype.val (𝓝 (j + p : ℝ)), t.1 - j ∈ Icc (0 : ℝ) 1) →
      ∀ᶠ t : Ioo (0 : ℝ) (d + 1) in comap Subtype.val (𝓝 (j + p : ℝ)),
        ∃ y : idealTriangle, r < y.1 i ∧ IdealRealization.mk side (c.face j) y = γ t := by
    intro j p i hi r hr hnear
    have hg : Continuous fun u : ℝ => (x j (projIcc 0 1 zero_le_one (u - j))).1 i :=
      (continuous_apply i).comp (continuous_subtype_val.comp ((x j).continuous.comp
        (continuous_projIcc.comp (continuous_id.sub continuous_const))))
    have h1 := (hg.tendsto (j + p)).eventually (lt_mem_nhds (a := r) (by simpa [hi] using hr))
    filter_upwards [hnear, h1.comap Subtype.val] with t ht ht'
    have e : ((j : ℕ) + (⟨t.1 - j, ht⟩ : unitInterval) : ℝ) = t.1 := add_sub_cancel _ _
    obtain ⟨hy, h2⟩ := hx j ⟨t.1 - j, ht⟩ (by rw [e]; exact t.2)
    refine ⟨⟨_, hy⟩, by simpa [projIcc_of_mem _ ht] using ht', ?_⟩
    rw [← h2]
    exact congrArg γ (Subtype.ext e)
  refine ⟨v, w, ?_, fun j => ⟨fun hj => ?_, fun hj => ?_⟩, fun r hr => ⟨?_, ?_⟩⟩
  · rintro rfl rfl
    obtain ⟨k, hk⟩ : ∃ k, v ≠ k := ⟨v + 1, by simp⟩
    have h0 := by_contra fun h => hk (eq_of_vertex hv h)
    have h1 := by_contra fun h => hk (eq_of_vertex hw h)
    refine (hn 0 k h0 h1).2 (Subtype.ext (funext fun i => ?_))
    by_cases hi : v = i
    · exact hi ▸ hv.trans hw.symm
    · exact (by_contra fun h => hi (eq_of_vertex hv h) : (x 0 0).1 i = 0).trans
        (by_contra fun h => hi (eq_of_vertex hw h) : (x 0 1).1 i = 0).symm
  · have e : j.castSucc = 0 := Fin.ext hj
    exact eq_of_vertex hv fun h => j.pos.ne' (hn 0 _ h (e ▸ (hs j).1)).1
  · have e : j.succ = Fin.last d := Fin.ext hj
    exact eq_of_vertex hw fun h => j.pos.ne' (hn (Fin.last d) _ (e ▸ (hs j).2) h).1
  · have h1 : Iio (1 : ℝ) ∈ 𝓝 (((0 : Fin (d + 1)) : ℕ) + (0 : unitInterval) : ℝ) :=
      Iio_mem_nhds (by simp)
    simpa using near 0 0 v hv r hr (by
      filter_upwards [preimage_mem_comap h1] with t ht
      exact ⟨by simpa using t.2.1.le, by simpa using (mem_Iio.1 ht).le⟩)
  · have h1 : Ioi (d : ℝ) ∈ 𝓝 ((Fin.last d : ℕ) + (1 : unitInterval) : ℝ) :=
      Ioi_mem_nhds (by simp)
    simpa using near (Fin.last d) 1 w hw r hr (by
      filter_upwards [preimage_mem_comap h1] with t ht
      exact ⟨by simpa using (mem_Ioi.1 ht).le, by simpa [add_comm] using t.2.2.le⟩)

/-- **One arc, one record.** An arc determines the triangles and sides that it runs through. -/
theorem eq_of_mem_recordedArcs {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E} {d : ℕ}
    (c c' : CrossingPath side d) {γ : C(Ioo (0 : ℝ) (d + 1), IdealRealization side)}
    (hγ : γ ∈ recordedArcs side c.face c.exit c.entry)
    (hγ' : γ ∈ recordedArcs side c'.face c'.exit c'.entry) : c = c' := by
  obtain ⟨T, hT⟩ := c.exists_triangulation
  obtain ⟨x, -, -, hs, -, hp, hx⟩ := hγ
  obtain ⟨x', -, -, hs', -, -, hx'⟩ := hγ'
  have key : ∀ (j : Fin (d + 1)) (s : unitInterval), s ≠ 0 → s ≠ 1 →
      c.face j = c'.face j ∧ x j s = x' j s := by
    intro j s h0 h1
    have h : ((j : ℕ) + s : ℝ) ∈ Ioo (0 : ℝ) (d + 1) :=
      ⟨add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (unitInterval.pos_iff_ne_zero.2 h0),
        add_lt_add_of_le_of_lt (by exact_mod_cast Nat.lt_succ_iff.1 j.2)
          (unitInterval.lt_one_iff_ne_one.2 h1)⟩
    obtain ⟨h1', e1⟩ := hx j s h
    obtain ⟨h2', e2⟩ := hx' j s h
    rcases (IdealRealization.mk_eq_mk_iff (hT ▸ T.sideLeTwo)).1 (e1.symm.trans e2) with
      ⟨h, h'⟩ | ⟨k, l, -, h, hk, -⟩
    · exact ⟨h, Subtype.ext (Subtype.mk.inj h')⟩
    · exact absurd hk (hp j s h0 h1 _).ne'
  have hd : Dense (Ioo (0 : unitInterval) 1) := by
    rw [dense_iff_closure_eq, closure_Ioo zero_ne_one]
    exact eq_univ_of_forall fun s => ⟨s.2.1, s.2.2⟩
  obtain ⟨s, hs0⟩ := hd.nonempty
  refine path_unique c c' (key 0 s hs0.1.ne' hs0.2.ne).1 (funext fun j => ?_)
  have e : x j.castSucc = x' j.castSucc := DFunLike.coe_injective <|
    (x _).continuous.ext_on hd (x' _).continuous fun s h => (key _ s h.1.ne' h.2.ne).2
  have h : ((j.castSucc : ℕ) + (1 : unitInterval) : ℝ) ∈ Ioo (0 : ℝ) (d + 1) :=
    ⟨by simp; positivity, by simp⟩
  exact side_unique (hx _ _ h).choose (hs j).1 (e ▸ (hs' j).1)

/-- **The record of an arc.** The arcs with the same crossings, at least one, are deformed into each
other through such arcs. -/
theorem isPathConnected_arcs {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E} {d : ℕ}
    (c : CrossingPath side d) (hd : 0 < d) :
    IsPathConnected (recordedArcs side c.face c.exit c.entry) :=
  isPathConnected_recordedArcs (fun j => (c.side_exit j).trans (c.side_entry j).symm)
    c.entry_ne_exit hd

/-- **Back to ordinary arcs.** An ordinary arc outside an ideal triangulation has a crossing
sequence, with at least one crossing, and a curve with these crossings that does not cross itself
and runs along a representative of the arc, from its one end to the other. -/
theorem exists_of_arc {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*} [Finite ι]
    {T : ι → Arc (𝓡∂ 2) M} (R : Realisation o T) (γ : Arc (𝓡∂ 2) M) (hγ : γ ∉ Set.range T) :
    ∃ (d : ℕ) (c : CrossingPath R.triangulation.side d), 1 ≤ d ∧ c.IsCrossingSequence γ ∧
      ∃ a ∈ recordedArcs R.triangulation.side c.face c.exit c.entry, Function.Injective a ∧
        ∃ K, γ.IsRepresentative K ∧
          (Set.range fun t => (R.triangulation.toHomeomorph (a t)).1) = K \ (↑M : Set S) :=
  let ⟨d, c, hc⟩ := exists_isCrossingSequence hγ
  ⟨d, c, hc.one_le hγ, hc, hc.exists_mem_recordedArcs hγ⟩

/-- **Back to ordinary arcs.** In the crossing sequence of an arc outside the triangulation of a
connected surface, self-folded triangles allowed, neighbouring crossings lie on different arcs. So
repeats such as the path winding about a puncture are no crossing sequences of arcs. -/
theorem label_ne_of_isCrossingSequence {S : Type*} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) 1 S] {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
    [Finite ι] {T : ι → Arc (𝓡∂ 2) M} (R : Realisation o T) {γ : Arc (𝓡∂ 2) M}
    (hγ : γ ∉ Set.range T) {d : ℕ} (c : CrossingPath R.triangulation.side d)
    (hc : c.IsCrossingSequence γ) (j j' : Fin d) (hj : (j : ℕ) + 1 = j') :
    c.label j ≠ c.label j' := by
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, L, π, -, hπ, hL, -, -⟩ := R.exists_lift_arcsAt
  have := L.isFareyAction
  intro hl
  have e : j'.castSucc = j.succ := Fin.ext (by simp; omega)
  rcases c.sides_label j (c.face j.succ) (c.exit j') (by rw [hl, ← e, c.side_exit j']) with h | h
  · obtain ⟨-, i, hi, hne⟩ := hc.exists_prev_next hγ hπ hL (Prod.mk.inj h).1.symm
    obtain rfl : i = j' := Fin.ext (by omega)
    exact hne (Prod.mk.inj h).2
  · exact c.entry_ne_exit j j' hj (Prod.mk.inj h).2.symm

/-- **The third side of a self-folded triangle.** If the crossing sequence of an arc runs through a
triangle with one arc, the radius, on two different sides, then the third side is on the radius. -/
theorem third_side_on_radius {S : Type*} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) 1 S] {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
    [Finite ι] {T : ι → Arc (𝓡∂ 2) M} (R : Realisation o T) {γ : Arc (𝓡∂ 2) M}
    (hγ : γ ∉ Set.range T) {d : ℕ} (c : CrossingPath R.triangulation.side d)
    (hc : c.IsCrossingSequence γ) (j j' : Fin d) (hj : (j : ℕ) + 1 = j') (k k' : Fin 3)
    (hk : k ≠ k') (h : R.triangulation.side (c.face j.succ) k =
      R.triangulation.side (c.face j.succ) k') (i : Fin 3) (hi : i ≠ c.entry j)
    (hi' : i ≠ c.exit j') :
    R.triangulation.side (c.face j.succ) i = R.triangulation.side (c.face j.succ) k := by
  have e : j'.castSucc = j.succ := Fin.ext (by simp; omega)
  have h1 := c.side_entry j
  have h2 := c.side_exit j'
  rw [e] at h2
  have hne : R.triangulation.side (c.face j.succ) (c.entry j) ≠
      R.triangulation.side (c.face j.succ) (c.exit j') := by
    rw [h1, h2]
    exact fun e => label_ne_of_isCrossingSequence R hγ c hc j j' hj (Sum.inl_injective e)
  have key : ∀ a b i k k' : Fin 3, a ≠ b → i ≠ a → i ≠ b → k ≠ k' →
      i = k ∨ i = k' ∨ k = a ∧ k' = b ∨ k = b ∧ k' = a := by decide
  rcases key _ _ i k k' (c.entry_ne_exit j j' hj) hi hi' hk with
    rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact h.symm
  · exact absurd h hne
  · exact absurd h.symm hne

/-- **The triple tile.** Where the crossing sequence of an arc stays in one triangle, it crosses
an inner side, and the crossings before and after it are on one other arc, the loop. -/
theorem inner_side_between_loop {S : Type*} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) 1 S] {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
    [Finite ι] {T : ι → Arc (𝓡∂ 2) M} (R : Realisation o T) {γ : Arc (𝓡∂ 2) M}
    (hγ : γ ∉ Set.range T) {d : ℕ} (c : CrossingPath R.triangulation.side d)
    (hc : c.IsCrossingSequence γ) (j : Fin d) (hf : c.face j.castSucc = c.face j.succ) :
    ∃ i k : Fin d, (i : ℕ) + 1 = j ∧ (j : ℕ) + 1 = k ∧ c.label i = c.label k ∧
      c.label i ≠ c.label j := by
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, L, π, -, hπ, hL, -, -⟩ := R.exists_lift_arcsAt
  have := L.isFareyAction
  obtain ⟨⟨i, hi, hin⟩, k, hk, hkx⟩ := hc.exists_prev_next hγ hπ hL hf
  refine ⟨i, k, hi, hk, ?_, label_ne_of_isCrossingSequence R hγ c hc i j hi⟩
  have third : ∀ a b x y : Fin 3, a ≠ b → x ≠ a → x ≠ b → y ≠ a → y ≠ b → x = y := by decide
  have e : c.entry i = c.exit k := third (c.exit j) (c.entry j) _ _
    (fun e => c.exit_ne_entry j (Prod.ext hf e)) (c.entry_ne_exit i j hi) hin hkx
    (c.entry_ne_exit j k hk).symm
  have h1 := c.side_entry i
  have h2 := c.side_exit k
  rw [show i.succ = j.castSucc from Fin.ext (by simp; omega), hf, e] at h1
  rw [show k.castSucc = j.succ from Fin.ext (by simp; omega), h1] at h2
  exact Sum.inl_injective h2

/-- **Ends at a puncture.** An arc that begins or ends in a self-folded triangle, with the inner
arc on the sides `k` and `k'`, crosses the third side there, the loop: its end is opposite to the
loop, at the puncture. -/
theorem loop_crossed_at_end {S : Type*} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) 1 S] {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
    [Finite ι] {T : ι → Arc (𝓡∂ 2) M} (R : Realisation o T) {γ : Arc (𝓡∂ 2) M}
    (hγ : γ ∉ Set.range T) {d : ℕ} (c : CrossingPath R.triangulation.side (d + 1))
    (hc : c.IsCrossingSequence γ) (k k' : Fin 3) (hk : k ≠ k') :
    (R.triangulation.side (c.face 0) k = R.triangulation.side (c.face 0) k' →
      c.exit 0 ≠ k ∧ c.exit 0 ≠ k') ∧
    (R.triangulation.side (c.face (Fin.last _)) k = R.triangulation.side (c.face (Fin.last _)) k' →
      c.entry (Fin.last d) ≠ k ∧ c.entry (Fin.last d) ≠ k') := by
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, L, π, -, hπ, hL, -, -⟩ := R.exists_lift_arcsAt
  have := L.isFareyAction
  have first : ∀ k k' : Fin 3, k ≠ k' →
      R.triangulation.side (c.face 0) k = R.triangulation.side (c.face 0) k' → c.exit 0 ≠ k := by
    rintro k k' hk h rfl
    rcases c.sides_label 0 (c.face 0) k' (h.symm.trans (c.side_exit 0)) with e | e
    · exact hk (Prod.mk.inj e).2.symm
    · obtain ⟨⟨i, hi, -⟩, -⟩ := hc.exists_prev_next hγ hπ hL (j := 0) (Prod.mk.inj e).1
      simp at hi
  have last : ∀ k k' : Fin 3, k ≠ k' → R.triangulation.side (c.face (Fin.last _)) k =
      R.triangulation.side (c.face (Fin.last _)) k' → c.entry (Fin.last d) ≠ k := by
    rintro k k' hk h rfl
    rcases c.sides_label (Fin.last d) (c.face (Fin.last _)) k'
      (h.symm.trans (c.side_entry (Fin.last d))) with e | e
    · obtain ⟨-, i, hi, -⟩ := hc.exists_prev_next hγ hπ hL (j := Fin.last d) (Prod.mk.inj e).1.symm
      have := i.isLt
      simp only [Fin.val_last] at hi
      omega
    · exact hk (Prod.mk.inj e).2.symm
  exact ⟨fun h => ⟨first k k' hk h, first k' k hk.symm h.symm⟩,
    fun h => ⟨last k k' hk h, last k' k hk.symm h.symm⟩⟩

/-- **The sides that are crossed.** In an ideal triangulation of a surface a path can leave a
triangle by any side that is not a boundary segment, and by no other. -/
theorem exists_path_iff_not_isBoundaryEdge {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*} {T : ι → Arc (𝓡∂ 2) M}
    (R : Realisation o T) (f : Fin R.faceCount) (k : Fin 3) :
    (∃ c : CrossingPath R.triangulation.side 1, c.face 0 = f ∧ c.exit 0 = k) ↔
      ¬ R.triangulation.IsBoundaryEdge (R.triangulation.side f k) := by
  rw [R.isBoundaryEdge_iff]
  constructor
  · rintro ⟨c, rfl, rfl⟩
    exact (c.side_exit 0).symm ▸ Bool.false_ne_true
  · intro h
    obtain ⟨l, hl⟩ : ∃ l, R.triangulation.side f k = Sum.inl l := by
      cases e : R.triangulation.side f k with
      | inl l => exact ⟨l, rfl⟩
      | inr l => exact absurd (e ▸ rfl) h
    have hb : ¬ R.triangulation.IsBoundaryEdge (R.triangulation.side f k) := fun hb =>
      h ((R.isBoundaryEdge_iff _).1 hb)
    obtain ⟨⟨g, m⟩, hg, hne⟩ : ∃ q : Fin R.faceCount × Fin 3,
        R.triangulation.side q.1 q.2 = R.triangulation.side f k ∧ q ≠ (f, k) := by
      by_contra hno
      push Not at hno
      exact hb ⟨(f, k), rfl, fun q hq => hno q hq⟩
    exact ⟨{ exists_triangulation := R.triangulation.exists_side_eq, face := ![f, g],
             exit := fun _ => k, entry := fun _ => m, label := fun _ => l,
             side_exit := fun j => by fin_cases j; exact hl,
             side_entry := fun j => by fin_cases j; exact hg.trans hl,
             exit_ne_entry := fun j => by fin_cases j; exact hne.symm,
             entry_ne_exit := fun j j' e => absurd e (by omega) }, rfl, rfl⟩

/-- **The crossing points in the surface.** Where an arc of a triangulated surface makes its
crossings, it is on representatives of the recorded arcs. -/
theorem exists_crossing_points {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
    {T : ι → Arc (𝓡∂ 2) M} (R : Realisation o T) (d : ℕ)
    (c : CrossingPath R.triangulation.side d)
    {γ : C(Ioo (0 : ℝ) (d + 1), IdealRealization R.triangulation.side)}
    (hγ : γ ∈ recordedArcs R.triangulation.side c.face c.exit c.entry) (j : Fin d)
    (h : (j : ℝ) + 1 ∈ Ioo (0 : ℝ) (d + 1)) :
    ∃ K, (T (c.label j)).IsRepresentative K ∧
      (R.triangulation.toHomeomorph (γ ⟨j + 1, h⟩)).1 ∈ K := by
  obtain ⟨x, hx, e⟩ := (crossing_point_iff c hγ j h _ _).2 (Or.inl rfl)
  refine ⟨_, R.isRepresentative _, subset_closure ⟨_, ?_, rfl⟩⟩
  exact ⟨_, _, x, c.side_exit j, hx, congrArg R.triangulation.toHomeomorph e⟩

end MarkedSurface.CrossingPathTest

end
