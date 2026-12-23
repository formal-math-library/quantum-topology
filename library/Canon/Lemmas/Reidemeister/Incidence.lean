/-
Incidences of the projected edges of a polygonal configuration: vertices on edges, triple points,
and slides that meet them one at a time.
-/
import Canon.Lemmas.Reidemeister.Polygon

/-!
# Incidences of a polygonal configuration

A configuration `x : ι → P` with successor map `next` (see `Canon.Lemmas.Reidemeister.Polygon`) is
read here as a picture: the union of the closed straight edges from `x a` to `x (next a)`.  For
polygons in space, `x` is the family of the projected vertices.  The picture can fail to be a
link diagram in two elementary ways:

* `Reidemeister.VertexOnEdge`: a vertex lies on an edge of which it is not an end point;
* `Reidemeister.TriplePoint`: three different edges have a common point.

A configuration without such incidences is `Reidemeister.IncidenceFree`; for embedded polygons in
space this is regular position of the projection.  `Reidemeister.SingleEvent` describes the
pictures met at the exceptional times of a slide in general position: exactly one vertex lies on
an edge, or exactly three edges pass through one point, and there are no further incidences
besides the ones this forces.  `Reidemeister.NiceSlide` is a slide all of whose pictures are free
of incidences except at finitely many times, where they are single events.
-/

open Set

namespace Reidemeister

variable {ι : Type*} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The vertex `c` of the configuration `x` lies on the closed edge `e`, of which it is not an
end point. -/
def VertexOnEdge (next : ι → ι) (x : ι → P) (c e : ι) : Prop :=
  c ≠ e ∧ c ≠ next e ∧ x c ∈ segment ℝ (x e) (x (next e))

/-- The three different closed edges `a`, `b`, `c` of the configuration `x` have a common
point. -/
def TriplePoint (next : ι → ι) (x : ι → P) (a b c : ι) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ p, p ∈ segment ℝ (x a) (x (next a)) ∧
    p ∈ segment ℝ (x b) (x (next b)) ∧ p ∈ segment ℝ (x c) (x (next c))

/-- The configuration `x` has no incidences: no vertex lies on an edge of which it is not an end
point, and no three different edges have a common point. -/
def IncidenceFree (next : ι → ι) (x : ι → P) : Prop :=
  (∀ c e, ¬ VertexOnEdge next x c e) ∧ ∀ a b c, ¬ TriplePoint next x a b c

/-- The configuration `x` has exactly one elementary incidence.  Either exactly one vertex `c`
lies on an edge `e` of which it is not an end point, and every triple of edges with a common point
consists of `e`, one of the two edges at `c`, and a third edge; or no vertex lies on such an edge
and exactly one triple of edges has a common point. -/
def SingleEvent (next : ι → ι) (x : ι → P) : Prop :=
  (∃ c e, VertexOnEdge next x c e ∧ (∀ c' e', VertexOnEdge next x c' e' → c' = c ∧ e' = e) ∧
      ∀ a b d, TriplePoint next x a b d → (a = e ∨ b = e ∨ d = e) ∧
        (a = c ∨ next a = c ∨ b = c ∨ next b = c ∨ d = c ∨ next d = c)) ∨
    ((∀ c e, ¬ VertexOnEdge next x c e) ∧ ∃ a b d, TriplePoint next x a b d ∧
      ∀ a' b' d', TriplePoint next x a' b' d' →
        (a' = a ∨ a' = b ∨ a' = d) ∧ (b' = a ∨ b' = b ∨ b' = d) ∧ (d' = a ∨ d' = b ∨ d' = d))

/-- The configuration at time `τ` of the slide that moves the vertex `m` of `v` along the straight
segment to the point `p`. -/
def slideAt [DecidableEq ι] (v : ι → E) (m : ι) (p : E) (τ : ℝ) : ι → E :=
  Function.update v m ((1 - τ) • v m + τ • p)

/-- A nice slide of polygons in space, seen through the projection `π`: one vertex moves along a
straight segment through embedded configurations, the projected configuration is free of
incidences at all times but finitely many, and at each of these exceptional times, which are
neither the beginning nor the end of the slide, it has exactly one elementary incidence. -/
def NiceSlide [DecidableEq ι] (π : E →L[ℝ] P) (next : ι → ι) (v w : ι → E) : Prop :=
  ∃ (m : ι) (p : E), w = Function.update v m p ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, IsEmbedded next (slideAt v m p τ)) ∧
    ∃ T : Finset ℝ,
      (∀ τ ∈ Icc (0 : ℝ) 1, τ ∉ T → IncidenceFree next fun a => π (slideAt v m p τ a)) ∧
      ∀ τ ∈ T, τ ∈ Ioo (0 : ℝ) 1 ∧ SingleEvent next fun a => π (slideAt v m p τ a)

/-- At time zero the slide leaves the family unchanged. -/
theorem slideAt_zero [DecidableEq ι] (v : ι → E) (m : ι) (p : E) : slideAt v m p 0 = v := by
  simp [slideAt]

/-- At time one the slide has moved vertex `m` to `p`. -/
theorem slideAt_one [DecidableEq ι] (v : ι → E) (m : ι) (p : E) :
    slideAt v m p 1 = Function.update v m p := by
  simp [slideAt]

/-- During the slide vertex `m` moves linearly towards `p`. -/
theorem slideAt_self [DecidableEq ι] (v : ι → E) (m : ι) (p : E) (τ : ℝ) :
    slideAt v m p τ m = (1 - τ) • v m + τ • p := by
  simp [slideAt]

/-- The slide does not move the other vertices. -/
theorem slideAt_of_ne [DecidableEq ι] (v : ι → E) {m a : ι} (h : a ≠ m) (p : E) (τ : ℝ) :
    slideAt v m p τ a = v a := by
  simp [slideAt, h]

/-- A nice slide is a slide. -/
theorem NiceSlide.slide [DecidableEq ι] {π : E →L[ℝ] P} {next : ι → ι} {v w : ι → E}
    (h : NiceSlide π next v w) : Slide next v w := by
  obtain ⟨m, p, rfl, hemb, -⟩ := h
  exact ⟨m, p, rfl, hemb⟩

/-- The incidence of a vertex with an edge depends only on the three vertices involved. -/
theorem VertexOnEdge.congr {next : ι → ι} {x y : ι → P} {c e : ι} (h : VertexOnEdge next x c e)
    (hc : y c = x c) (he : y e = x e) (hn : y (next e) = x (next e)) : VertexOnEdge next y c e := by
  refine ⟨h.1, h.2.1, ?_⟩
  rw [hc, he, hn]
  exact h.2.2

/-- A triple point depends only on the six vertices involved. -/
theorem TriplePoint.congr {next : ι → ι} {x y : ι → P} {a b c : ι} (h : TriplePoint next x a b c)
    (ha : y a = x a) (ha' : y (next a) = x (next a)) (hb : y b = x b)
    (hb' : y (next b) = x (next b)) (hc : y c = x c) (hc' : y (next c) = x (next c)) :
    TriplePoint next y a b c := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  rw [ha, ha', hb, hb', hc, hc']
  exact h.2.2.2

/-- A triple point may be listed with its first two edges exchanged. -/
theorem TriplePoint.swap₁₂ {next : ι → ι} {x : ι → P} {a b c : ι} (h : TriplePoint next x a b c) :
    TriplePoint next x b a c := by
  obtain ⟨hab, hac, hbc, p, hpa, hpb, hpc⟩ := h
  exact ⟨hab.symm, hbc, hac, p, hpb, hpa, hpc⟩

/-- A triple point may be listed with its last two edges exchanged. -/
theorem TriplePoint.swap₂₃ {next : ι → ι} {x : ι → P} {a b c : ι} (h : TriplePoint next x a b c) :
    TriplePoint next x a c b := by
  obtain ⟨hab, hac, hbc, p, hpa, hpb, hpc⟩ := h
  exact ⟨hac, hab, hbc.symm, p, hpa, hpc, hpb⟩

/-- A triple point may be listed with its edges rotated. -/
theorem TriplePoint.rotate {next : ι → ι} {x : ι → P} {a b c : ι} (h : TriplePoint next x a b c) :
    TriplePoint next x b c a :=
  h.swap₁₂.swap₂₃

end Reidemeister
