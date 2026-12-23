/-
States of the stages of a sweep over a subdivided gluing.
-/
import Canon.Lemmas.NormalSurfaces.Pattern.Restrict
import Canon.Lemmas.NormalSurfaces.Sweep.ExactGraph
import Mathlib.Analysis.Convex.StdSimplex

/-!
# States of the stages of a sweep

A subdivision of a gluing is recorded by its graph: in each tetrahedron the edges of the
subdivision between points given by barycentric coordinates, the vertex of the subdivision that
each such point stands for, and the vertices at the points of order `N` on the edges, in their
order, repeated where there are fewer.  A stage is a set of the edges of the subdivision with a
colouring of its vertices.  It gives a state: the coloured points, and in each face the points
joined by the edges of the stage inside that face.

When mod 2 cocycles on a stage are exact, two points on the boundary of a tetrahedron that are
joined inside it and also through the skeleton are joined on its boundary.

## Main definitions

* `NormalSurfaces.SweptSkeleton`: the graph of a subdivision, read in the tetrahedra.
* `NormalSurfaces.SweepStage`: a stage, and `NormalSurfaces.SweepStage.state` its state.

## Main results

* `NormalSurfaces.SweepStage.reachable_boundaryGraph`: a detour inside and one through the
  skeleton give one on the boundary.
-/

namespace NormalSurfaces

variable {τ : Type} {V : Type*}

/-- The coordinates of a point of a face read on the partner face. -/
def relabel (σ : Equiv.Perm (Fin 4)) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun c => y (σ.symm c)

/-- Both points lie on the face opposite `a`. -/
def BothOnFace (a : Fin 4) (y y' : Fin 4 → ℝ) : Prop :=
  y a = 0 ∧ y' a = 0

/-- The graph of a subdivision of the gluing `g` with vertices `V`, read in each tetrahedron by
barycentric coordinates, with the vertices at the points of order `N` on the edges. -/
structure SweptSkeleton (g : TetrahedralGluing τ) (N : ℕ) (V : Type*) where
  /-- The edges of the subdivision. -/
  graph : SimpleGraph V
  /-- The triangles of the subdivision. -/
  Tri : V → V → V → Prop
  /-- The edges in a tetrahedron. -/
  cell : τ → SimpleGraph (Fin 4 → ℝ)
  /-- The vertex at a point. -/
  proj : τ → (Fin 4 → ℝ) → V
  /-- The position of a point of order `N`. -/
  pos : τ → Point N → Fin 4 → ℝ
  /-- Ends of edges have nonnegative coordinates of sum one. -/
  mem_stdSimplex : ∀ t y y', (cell t).Adj y y' → y ∈ stdSimplex ℝ (Fin 4)
  /-- A position has the zero weights of its point, and no others. -/
  pos_eq_zero_iff : ∀ t (p : Point N) c, pos t p c = 0 ↔ p.1 c = 0
  /-- Glued points have glued positions. -/
  pos_map : ∀ (f : τ × Fin 4) (p : Point N), p.OnFace f.2 →
    pos (g.partner f).1 (p.map (g.vertexMap f)) = relabel (g.vertexMap f) (pos f.1 p)
  /-- An edge in a face appears on the partner face. -/
  cell_map : ∀ (f : τ × Fin 4) y y', BothOnFace f.2 y y' → (cell f.1).Adj y y' →
    (cell (g.partner f).1).Adj (relabel (g.vertexMap f) y) (relabel (g.vertexMap f) y')
  /-- Glued ends stand for one vertex. -/
  proj_map : ∀ (f : τ × Fin 4) y y', BothOnFace f.2 y y' → (cell f.1).Adj y y' →
    proj (g.partner f).1 (relabel (g.vertexMap f) y) = proj f.1 y
  /-- Glued positions stand for one vertex. -/
  proj_pos_map : ∀ (f : τ × Fin 4) (p : Point N), p.OnFace f.2 →
    proj (g.partner f).1 (pos (g.partner f).1 (p.map (g.vertexMap f))) = proj f.1 (pos f.1 p)
  /-- An edge in a tetrahedron is an edge of the subdivision. -/
  adj_proj : ∀ t y y', (cell t).Adj y y' → graph.Adj (proj t y) (proj t y')
  /-- Neighbouring points stand at one place or at the ends of an edge. -/
  pos_adj : ∀ t (p q : Point N), p.Adj q → pos t p = pos t q ∨ (cell t).Adj (pos t p) (pos t q)
  /-- A triangle lies in a tetrahedron. -/
  tri_lift : ∀ a b c, Tri a b c → ∃ t y y' y'', (cell t).Adj y y' ∧ (cell t).Adj y' y'' ∧
    (cell t).Adj y y'' ∧ proj t y = a ∧ proj t y' = b ∧ proj t y'' = c
  /-- An edge through the inside of a tetrahedron is read there alone. -/
  interior_unique : ∀ t y y', (cell t).Adj y y' → (∀ a, ¬BothOnFace a y y') →
    ∀ t' z z', (cell t').Adj z z' → proj t' z = proj t y → proj t' z' = proj t y' →
      t' = t ∧ z = y ∧ z' = y'
  /-- An edge through the inside of a face is read there and on the partner face alone. -/
  face_unique : ∀ (f : τ × Fin 4) y y', (cell f.1).Adj y y' → BothOnFace f.2 y y' →
    (∀ b, BothOnFace b y y' → b = f.2) →
    ∀ t' z z', (cell t').Adj z z' → proj t' z = proj f.1 y → proj t' z' = proj f.1 y' →
      t' = f.1 ∧ z = y ∧ z' = y' ∨
        t' = (g.partner f).1 ∧ z = relabel (g.vertexMap f) y ∧ z' = relabel (g.vertexMap f) y'
  /-- An end of an edge on two faces of its tetrahedron, or at the vertex of some point, is the
  position of a point. -/
  exists_pos : ∀ t y y', (cell t).Adj y y' →
    ((∃ a b, a ≠ b ∧ y a = 0 ∧ y b = 0) ∨ ∃ t' q, proj t y = proj t' (pos t' q)) →
      ∃ p, pos t p = y
  /-- An edge along an edge of the tetrahedron, or between the vertices of neighbouring points, is
  read between neighbouring points. -/
  edge_lift : ∀ t y y', (cell t).Adj y y' →
    ((∃ a b, a ≠ b ∧ BothOnFace a y y' ∧ BothOnFace b y y') ∨
      ∃ t' p q, p.Adj q ∧ proj t' (pos t' p) = proj t y ∧ proj t' (pos t' q) = proj t y') →
      ∃ p q, p.Adj q ∧ pos t p = y ∧ pos t q = y'
  /-- The points at one place follow one another. -/
  pos_connected : ∀ t p q, pos t p = pos t q →
    Relation.ReflTransGen (fun a b => a.Adj b ∧ pos t b = pos t a) p q
  /-- Points with one vertex, not at corners, are glued up to places. -/
  proj_eq : ∀ t t' (p q : Point N), (∀ c, p.1 c ≠ N + 1) → proj t (pos t p) = proj t' (pos t' q) →
    ∃ p', pos t p' = pos t p ∧ q ∈ pointClass g (t, p') t'
  /-- The vertex at a place between two others on an edge has their vertices, which differ, as its
  only neighbours along the edges. -/
  two_neighbours : ∀ t (p q r : Point N), Point.Between p q r → pos t p ≠ pos t q →
    pos t q ≠ pos t r →
    (∀ x, Point.Between p x r → pos t x = pos t p ∨ pos t x = pos t q ∨ pos t x = pos t r) →
    proj t (pos t p) ≠ proj t (pos t r) ∧
      ∀ t' (a b : Point N), a.Adj b → proj t' (pos t' a) = proj t (pos t q) →
        proj t' (pos t' b) ≠ proj t (pos t q) →
          proj t' (pos t' b) = proj t (pos t p) ∨ proj t' (pos t' b) = proj t (pos t r)
  /-- Two walks in a face whose ends are inner points alternating round its rim meet. -/
  walks_meet : ∀ (f : τ × Fin 4) (p q r s : Point N) (G : SimpleGraph (Fin 4 → ℝ)),
    (∀ y y', G.Adj y y' → (cell f.1).Adj y y' ∧ BothOnFace f.2 y y') →
    (∀ x ∈ ({p, q, r, s} : Set (Point N)), x.OnFace f.2 ∧ ∀ c, x.1 c ≠ N + 1) →
    ¬SameSide (p.key f.2) (q.key f.2) (r.key f.2) (s.key f.2) →
    ∀ (P : G.Walk (pos f.1 p) (pos f.1 q)) (R : G.Walk (pos f.1 r) (pos f.1 s)),
      ∃ y, y ∈ P.support ∧ y ∈ R.support

variable {g : TetrahedralGluing τ} {N : ℕ}

/-- A stage of a sweep: edges of the subdivision and a colouring of its vertices. -/
structure SweepStage (D : SweptSkeleton g N V) where
  /-- The edges of the stage. -/
  edges : SimpleGraph V
  /-- The coloured vertices. -/
  coloured : Set V
  /-- The edges are edges of the subdivision. -/
  edges_le : edges ≤ D.graph
  /-- The corners are not coloured. -/
  corner_notMem : ∀ t a, D.proj t (D.pos t (Point.corner N a)) ∉ coloured
  /-- The edge between coloured neighbours belongs to the stage. -/
  pos_mem : ∀ t (p q : Point N), p.Adj q → D.proj t (D.pos t p) ∈ coloured →
    D.proj t (D.pos t q) ∈ coloured → D.pos t p ≠ D.pos t q →
      edges.Adj (D.proj t (D.pos t p)) (D.proj t (D.pos t q))

namespace SweepStage

variable {D : SweptSkeleton g N V} (S : SweepStage D)

/-- The edges of the stage in a tetrahedron. -/
def cellGraph (t : τ) : SimpleGraph (Fin 4 → ℝ) where
  Adj y y' := (D.cell t).Adj y y' ∧ S.edges.Adj (D.proj t y) (D.proj t y')
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun y h => (D.cell t).loopless.irrefl y h.1⟩

/-- The edges of the stage in a face. -/
def faceGraph (f : τ × Fin 4) : SimpleGraph (Fin 4 → ℝ) where
  Adj y y' := (S.cellGraph f.1).Adj y y' ∧ BothOnFace f.2 y y'
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun y h => (S.cellGraph f.1).loopless.irrefl y h.1⟩

/-- The edges of the stage on the boundary of a tetrahedron. -/
def boundaryGraph (t : τ) : SimpleGraph (Fin 4 → ℝ) where
  Adj y y' := (S.cellGraph t).Adj y y' ∧ ∃ a, BothOnFace a y y'
  symm := ⟨fun _ _ ⟨h, a, ha⟩ => ⟨h.symm, a, ha.2, ha.1⟩⟩
  loopless := ⟨fun y h => (S.cellGraph t).loopless.irrefl y h.1⟩

/-- The edges of the stage in the skeleton. -/
def skeletonGraph : SimpleGraph V where
  Adj u w := ∃ t y y', (S.boundaryGraph t).Adj y y' ∧ D.proj t y = u ∧ D.proj t y' = w
  symm := ⟨fun _ _ ⟨t, y, y', h, hy, hy'⟩ => ⟨t, y', y, h.symm, hy', hy⟩⟩
  loopless := ⟨fun _ ⟨_, _, _, h, hy, hy'⟩ => h.1.2.ne (hy.trans hy'.symm)⟩

/-- An edge in a face is one on the boundary. -/
theorem faceGraph_le_boundaryGraph (f : τ × Fin 4) : S.faceGraph f ≤ S.boundaryGraph f.1 :=
  fun _ _ h => ⟨h.1, f.2, h.2⟩

/-- An edge of a face read on the partner face. -/
theorem faceGraph_map {f : τ × Fin 4} {y y' : Fin 4 → ℝ} (h : (S.faceGraph f).Adj y y') :
    (S.faceGraph (g.partner f)).Adj (relabel (g.vertexMap f) y) (relabel (g.vertexMap f) y') := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨D.cell_map f y y' h3 h1, ?_⟩, ?_⟩
  · rw [D.proj_map f y y' h3 h1, D.proj_map f y' y ⟨h3.2, h3.1⟩ h1.symm]
    exact h2
  · constructor <;> rw [← g.vertexMap_self f] <;> simp [relabel, h3.1, h3.2]

/-- A path in a face read on the partner face. -/
theorem reachable_map {f : τ × Fin 4} {y y' : Fin 4 → ℝ}
    (h : (S.faceGraph f).Reachable y y') :
    (S.faceGraph (g.partner f)).Reachable (relabel (g.vertexMap f) y)
      (relabel (g.vertexMap f) y') :=
  h.map ⟨relabel (g.vertexMap f), S.faceGraph_map⟩

/-- The state of a stage: the coloured points, joined where edges of the stage join them in a
face. -/
def state : State g N where
  pts t := {p | D.proj t (D.pos t p) ∈ S.coloured}
  rel f p q := p.OnFace f.2 ∧ q.OnFace f.2 ∧ D.proj f.1 (D.pos f.1 p) ∈ S.coloured ∧
    D.proj f.1 (D.pos f.1 q) ∈ S.coloured ∧ (S.faceGraph f).Reachable (D.pos f.1 p) (D.pos f.1 q)
  mem_map f p hp := by simp [D.proj_pos_map f p hp]
  rel_map f p q := by
    rintro ⟨hp, hq, hpC, hqC, h⟩
    refine ⟨g.vertexMap_self f ▸ Point.onFace_map_iff.2 hp,
      g.vertexMap_self f ▸ Point.onFace_map_iff.2 hq, ?_, ?_, ?_⟩
    · rwa [D.proj_pos_map f p hp]
    · rwa [D.proj_pos_map f q hq]
    · rw [D.pos_map f p hp, D.pos_map f q hq]
      exact S.reachable_map h
  rel_mem f p q h := ⟨h.1, h.2.2.1⟩
  rel_refl f p hp hC := ⟨hp, hp, hC, hC, SimpleGraph.Reachable.refl _⟩
  rel_symm f p q h := ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.symm⟩
  rel_trans f p q r h h' := ⟨h.1, h'.2.1, h.2.2.1, h'.2.2.2.1, h.2.2.2.2.trans h'.2.2.2.2⟩
  rel_adj f p q hp hq ha hpC hqC := by
    refine ⟨hp, hq, hpC, hqC, ?_⟩
    by_cases he : D.pos f.1 p = D.pos f.1 q
    · rw [he]
    · exact SimpleGraph.Adj.reachable ⟨⟨(D.pos_adj f.1 p q ha).resolve_left he,
        S.pos_mem f.1 p q ha hpC hqC he⟩, (D.pos_eq_zero_iff _ _ _).2 hp,
        (D.pos_eq_zero_iff _ _ _).2 hq⟩
  noncrossing f p q r s := by
    rintro ⟨hp, hq, hpC, hqC, h⟩ ⟨hr, hs, hrC, hsC, h'⟩ hside
    obtain ⟨P⟩ := h
    obtain ⟨R⟩ := h'
    have inner : ∀ x : Point N, D.proj f.1 (D.pos f.1 x) ∈ S.coloured → ∀ c, x.1 c ≠ N + 1 :=
      fun x hx c hc => S.corner_notMem f.1 c (Point.eq_corner hc ▸ hx)
    obtain ⟨y, hy, hy'⟩ := D.walks_meet f p q r s (S.faceGraph f)
      (fun a b hab => ⟨hab.1.1, hab.2⟩)
      (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
        exact ⟨⟨hp, inner p hpC⟩, ⟨hq, inner q hqC⟩, ⟨hr, inner r hrC⟩, hs, inner s hsC⟩)
      hside P R
    classical
    exact ⟨hp, hr, hpC, hrC, (P.takeUntil y hy).reachable.trans
      (R.takeUntil y hy').reachable.symm⟩

/-- The coloured points of the state of a stage. -/
@[simp]
theorem mem_state_pts {t : τ} {p : Point N} :
    p ∈ S.state.pts t ↔ D.proj t (D.pos t p) ∈ S.coloured :=
  Iff.rfl

/-- **Detours.**  On a stage with exact mod 2 cocycles, two points of a tetrahedron joined inside
it and through the skeleton are joined on its boundary, the first lying on the boundary. -/
theorem reachable_boundaryGraph (hex : IsExactGraph S.edges D.Tri) {t : τ} {x y : Fin 4 → ℝ}
    (hin : (S.cellGraph t).Reachable x y)
    (hskel : S.skeletonGraph.Reachable (D.proj t x) (D.proj t y)) :
    (S.boundaryGraph t).Reachable x y := by
  classical
  by_contra hne
  let A : (Fin 4 → ℝ) → ZMod 2 := fun z => if (S.boundaryGraph t).Reachable x z then 1 else 0
  have hA : ∀ z z', (S.boundaryGraph t).Adj z z' → A z = A z' := fun z z' h => by
    simp only [A]
    have : (S.boundaryGraph t).Reachable x z ↔ (S.boundaryGraph t).Reachable x z' :=
      ⟨fun hz => hz.trans h.reachable, fun hz => hz.trans h.reachable.symm⟩
    rw [this]
  let Jump : V → V → Prop := fun a b => ∃ z z', (S.cellGraph t).Adj z z' ∧ A z ≠ A z' ∧
    D.proj t z = a ∧ D.proj t z' = b
  let z : V → V → ZMod 2 := fun a b => if Jump a b then 1 else 0
  -- an edge with a change is read in the one tetrahedron alone
  have uniq : ∀ {a b}, Jump a b → ∀ t' w w', (D.cell t').Adj w w' → D.proj t' w = a →
      D.proj t' w' = b → t' = t ∧ A w ≠ A w' ∧ ∀ c, ¬BothOnFace c w w' := by
    rintro a b ⟨u, u', hu, hne', rfl, rfl⟩ t' w w' hw hwa hwb
    have hint : ∀ c, ¬BothOnFace c u u' := fun c hc => hne' (hA _ _ ⟨hu, c, hc⟩)
    obtain ⟨rfl, rfl, rfl⟩ := D.interior_unique t u u' hu.1 hint t' w w' hw hwa hwb
    exact ⟨rfl, hne', hint⟩
  -- in the tetrahedron the change is the change of the colouring
  have val : ∀ {w w'}, (S.cellGraph t).Adj w w' →
      z (D.proj t w) (D.proj t w') = A w + A w' := by
    intro w w' hw
    by_cases h : A w = A w'
    · rw [h, CharTwo.add_self_eq_zero]
      exact if_neg fun hj => (uniq hj t w w' hw.1 rfl rfl).2.1 h
    · rw [show z (D.proj t w) (D.proj t w') = 1 from if_pos ⟨w, w', hw, h, rfl, rfl⟩]
      generalize A w = p, A w' = q at h ⊢
      revert h p q
      decide
  obtain ⟨f, hf⟩ := hex z (fun a b => by
      have : Jump a b ↔ Jump b a := ⟨fun ⟨w, w', h, h', ha, hb⟩ => ⟨w', w, h.symm, h'.symm, hb, ha⟩,
        fun ⟨w, w', h, h', ha, hb⟩ => ⟨w', w, h.symm, h'.symm, hb, ha⟩⟩
      simp only [z, this])
    (fun a b c ht hab hbc hac => by
      obtain ⟨t', w, w', w'', h1, h2, h3, rfl, rfl, rfl⟩ := D.tri_lift a b c ht
      by_cases he : t' = t
      · subst he
        rw [val (w := w) ⟨h1, hab⟩, val (w := w') ⟨h2, hbc⟩, val (w := w) ⟨h3, hac⟩]
        generalize A w = p, A w' = q, A w'' = r
        revert p q r
        decide
      · have hz : ∀ {u u'}, (D.cell t').Adj u u' → z (D.proj t' u) (D.proj t' u') = 0 :=
          fun {u u'} hu => if_neg fun hj => he (uniq hj t' u u' hu rfl rfl).1
        rw [hz h1, hz h2, hz h3]
        simp)
  have hfo : f (D.proj t x) = f (D.proj t y) := apply_eq_of_reachable (fun a b hab => by
    obtain ⟨t', w, w', hw, rfl, rfl⟩ := hab
    have h0 : z (D.proj t' w) (D.proj t' w') = 0 := if_neg fun hj => by
      obtain ⟨rfl, -, hint⟩ := uniq hj t' w w' hw.1.1 rfl rfl
      obtain ⟨c, hc⟩ := hw.2
      exact hint c hc
    rw [hf _ _ hw.1.2] at h0
    exact CharTwo.add_eq_zero.1 h0) hskel
  have hfi : f (D.proj t x) + A x = f (D.proj t y) + A y :=
    apply_eq_of_reachable (f := fun w => f (D.proj t w) + A w) (fun w w' hw => by
      have := (hf _ _ hw.2).symm.trans (val hw)
      generalize f (D.proj t w) = p, f (D.proj t w') = q, A w = r, A w' = s at this ⊢
      revert this p q r s
      decide) hin
  rw [hfo] at hfi
  exact absurd (add_left_cancel hfi) (by simp [A, hne])

end SweepStage

end NormalSurfaces
