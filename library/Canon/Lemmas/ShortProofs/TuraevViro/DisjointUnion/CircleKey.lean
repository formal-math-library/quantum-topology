/-
The keys of vertices given by labels of the circles.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.CircleSimplices
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Converse
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Merge

/-!
# Keys from the circles

A label of the points of the circles gives every vertex of a triangulated surface the greatest
label of a vertex on the circles up to it.  The two ends of a triangulated cobordism share these
vertices in the same order, so their keys are those of one key on the vertices of the cobordism:
the disjoint unions of surfaces merged by these keys are joined by disjoint unions of cobordisms.

## Main definitions

* `ShortProofs.TuraevViro.circleLabel`, `circleKey`: the label and the key of a vertex.

## Main results

* `ShortProofs.TuraevViro.exists_cobordismKey`: the key on a cobordism.
* `ShortProofs.TuraevViro.circleKey_of_isCirclePoint`: the key on the circles, when the labels
  increase there.
-/

noncomputable section

namespace ShortProofs.TuraevViro

open Function Set BordismB
open _root_.TuraevViro SurfaceTriangulation

variable {N : ClosedOrientedManifold 1} {reversed : Bool} {ι : Type} {p : ι → N.carrier}
  {S S' : BordismB (ClosedOrientedManifold.empty 1) N}
  {T : SurfaceTriangulation reversed S p} {T' : SurfaceTriangulation reversed S' p}

/-- One point of the coordinates is one point of the circles. -/
theorem eq_of_isCirclePoint {x : stdSimplex ℝ (Fin T.triangulation.numVertices)}
    {y y' : N.carrier} (h : T.IsCirclePoint x y) (h' : T.IsCirclePoint x y') : y = y' := by
  obtain ⟨_, he⟩ := h
  obtain ⟨_, he'⟩ := h'
  exact (Prod.ext_iff.1 (S.injective_outCollar (he.symm.trans he'))).2

open Classical in
/-- The label of a vertex on the circles is that of its point; elsewhere it is zero. -/
def circleLabel (T : SurfaceTriangulation reversed S p) (π : N.carrier → ℕ)
    (v : Fin T.triangulation.numVertices) : ℕ :=
  if h : ∃ y, T.IsCirclePoint (stdSimplex.vertex v) y then π h.choose else 0

/-- The key of a vertex: the greatest label up to it. -/
def circleKey (T : SurfaceTriangulation reversed S p) (π : N.carrier → ℕ) :
    Fin T.triangulation.numVertices → ℕ :=
  prefixKey (circleLabel T π)

/-- The key increases. -/
theorem circleKey_monotone (T : SurfaceTriangulation reversed S p) (π : N.carrier → ℕ) :
    Monotone (circleKey T π) :=
  prefixKey_monotone _

variable (π : N.carrier → ℕ)

/-- The label of a vertex on the circles. -/
theorem circleLabel_of_isCirclePoint {v : Fin T.triangulation.numVertices} {y : N.carrier}
    (h : T.IsCirclePoint (stdSimplex.vertex v) y) : circleLabel T π v = π y := by
  rw [circleLabel, dif_pos ⟨y, h⟩]
  exact congrArg π (eq_of_isCirclePoint (Exists.choose_spec ⟨y, h⟩) h)

/-- A vertex with a nonzero label is at a point of the circles. -/
theorem exists_isCirclePoint_of_circleLabel_ne_zero {v : Fin T.triangulation.numVertices}
    (h : circleLabel T π v ≠ 0) : ∃ y, T.IsCirclePoint (stdSimplex.vertex v) y :=
  by_contra fun hn => h (by rw [circleLabel, dif_neg hn])

/-- The vertices on the circles are at points of the circles. -/
theorem exists_isCirclePoint_vertex {v : Fin T.triangulation.numVertices}
    (h : T.OnCircles {v}) : ∃ y, T.IsCirclePoint (stdSimplex.vertex v) y :=
  ShortProofs.TuraevViroExtended.exists_isCirclePoint_of_onCircles h _ fun w hw => by
    simp [stdSimplex.vertex, (Finset.mem_singleton.not.1 hw)]

/-- **The key on the circles**, when the labels increase there. -/
theorem circleKey_of_isCirclePoint {v : Fin T.triangulation.numVertices} {y : N.carrier}
    (h : T.IsCirclePoint (stdSimplex.vertex v) y)
    (hmono : ∀ (c : Fin T.triangulation.numVertices) (y' : N.carrier), c ≤ v →
      T.IsCirclePoint (stdSimplex.vertex c) y' → π y' ≤ π y) :
    circleKey T π v = π y := by
  refine (prefixKey_eq_self fun c hc => ?_).trans (circleLabel_of_isCirclePoint π h)
  rcases eq_or_ne (circleLabel T π c) 0 with h0 | h0
  · exact h0.le.trans (Nat.zero_le _)
  obtain ⟨y', hy'⟩ := exists_isCirclePoint_of_circleLabel_ne_zero π h0
  rw [circleLabel_of_isCirclePoint π hy', circleLabel_of_isCirclePoint π h]
  exact hmono c y' hc hy'

variable {W : TwoBordism S S'}

/-- **The keys of the two ends of a cobordism are those of one key on it.** -/
theorem exists_cobordismKey (K : CobordismTriangulation W T T') :
    ∃ μ : Fin K.triangulation.numVertices → ℕ, Monotone μ ∧
      (∀ x, μ (K.relative.source x) = circleKey T π x) ∧
      ∀ x, μ (K.relative.target x) = circleKey T' π x := by
  classical
  let L : Fin K.triangulation.numVertices → ℕ :=
    Function.extend K.relative.source (circleLabel T π) fun _ => 0
  have hLs : ∀ c, L (K.relative.source c) = circleLabel T π c := fun c =>
    K.relative.source_strictMono.injective.extend_apply _ _ c
  have hL0 : ∀ z, z ∉ range K.relative.source → L z = 0 := fun z hz =>
    Function.extend_apply' _ _ _ hz
  -- the vertices of both ends at one point of the circles
  have hmatch : ∀ c y, T.IsCirclePoint (stdSimplex.vertex c) y →
      ∃ c', T'.IsCirclePoint (stdSimplex.vertex c') y ∧
        K.relative.target c' = K.relative.source c := fun c y hy => by
    have := T'.nonempty_vertices y
    obtain ⟨φ, hφ, hφe⟩ := K.exists_isCircleMap
    refine ⟨φ c, ?_, hφe c (hy.onCircles_singleton (by simp [stdSimplex.vertex]))⟩
    have h := hφ.2 _ y hy
    rwa [stdSimplex.map_vertex] at h
  refine ⟨prefixKey L, prefixKey_monotone L, fun x => ?_, fun x => ?_⟩
  · rw [prefixKey_comp K.relative.source_strictMono
      (fun z hz => by_contra fun hn => hz (hL0 z hn))]
    exact congrArg (fun g => prefixKey g x) (funext hLs)
  · rw [prefixKey_comp K.relative.target_strictMono fun z hz => ?_]
    swap
    · obtain ⟨c, rfl⟩ := by_contra fun hn => hz (hL0 z hn)
      obtain ⟨y, hy⟩ := exists_isCirclePoint_of_circleLabel_ne_zero π ((hLs c).symm.trans_ne hz)
      obtain ⟨c', -, hc'⟩ := hmatch c y hy
      exact ⟨c', hc'⟩
    refine congrArg (fun g => prefixKey g x) (funext fun c' => ?_)
    show L (K.relative.target c') = circleLabel T' π c'
    by_cases hc' : ∃ y, T'.IsCirclePoint (stdSimplex.vertex c') y
    · obtain ⟨y, hy⟩ := hc'
      have := T'.nonempty_vertices y
      obtain ⟨φ, hφ, hφe⟩ := K.exists_isCircleMap
      obtain ⟨c, hc, hcc⟩ := hφ.surjOn
        (hy.onCircles_singleton (v := c') (by simp [stdSimplex.vertex]))
      subst hcc
      obtain ⟨y₀, hy₀⟩ := exists_isCirclePoint_vertex hc
      have h := hφ.2 _ y₀ hy₀
      rw [stdSimplex.map_vertex] at h
      rw [hφe c hc, hLs, circleLabel_of_isCirclePoint π hy₀, circleLabel_of_isCirclePoint π hy,
        eq_of_isCirclePoint h hy]
    · rw [circleLabel, dif_neg hc']
      by_contra hne
      obtain ⟨c, hc⟩ := by_contra fun hn => hne (hL0 _ hn)
      rw [← hc, hLs] at hne
      obtain ⟨y, hy⟩ := exists_isCirclePoint_of_circleLabel_ne_zero π hne
      obtain ⟨c'', hc'', he⟩ := hmatch c y hy
      exact hc' ⟨y, K.relative.target_strictMono.injective (he.trans hc) ▸ hc''⟩

end ShortProofs.TuraevViro
