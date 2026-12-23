/-
Lens families and marked families of polygonal links.
-/
import Canon.Lemmas.PLAlexander.MapVertices

/-!
# Lens families and marked families of polygonal links

The polygonal side of the singular Alexander theorem: a singular knot with `k` double points is
replaced by a polygonal knot with `k` lenses, pieces that are shifted vertically through another
piece of the knot, so that the `2 ^ k` choices of shifted lenses are the resolutions of the
double points.

## Main definitions

* `PolyLink.lensShift D ε`: the vertical shift of the vertices in the corner `ε` of a family
  with the lenses `D`.
* `PolyLink.curtain P D l`: the set swept out by the lens `l`.
* `PolyLink.IsLensFamily P D X c up`: the link `P` with the lenses `D` is a lens family with
  the marked crossings `X l` over `c l`.
* `PolyLink.IsMarkedFamily P S X c up`: a family of `2 ^ k` polygonal closed braids with the
  same projection that differ only by the heights at the `k` marked crossings.

## Main results

* `PolyLink.mem_edges_mapVertices`: the edges of a variant of a polygonal link are the images of
  the edges.
* `PolyLink.IsMarkedFamily.pos_corner`: all edges of the corners of a marked family run
  counterclockwise.
-/

namespace PolyLink

variable {n k : ℕ}

/-- The vertical shift of the vertices of the corner `ε` of a family of polygonal links with `k`
lenses: a point `p` is raised by `D l p` for every lens `l` with `ε l` false. -/
noncomputable def lensShift (D : Fin k → R3 → ℝ) (ε : Fin k → Bool) (p : R3) : R3 :=
  withHeight p (p 2 + ∑ l, if ε l then 0 else D l p)

/-- The curtain of the lens `l`: the points vertically between a point of an edge of `P` with an
end point moved by the lens `l` and the corresponding point of the moved edge. -/
def curtain (P : PolyLink n) (D : Fin k → R3 → ℝ) (l : Fin k) : Set R3 :=
  {q | ∃ e ∈ P.edges, (D l e.1 ≠ 0 ∨ D l e.2 ≠ 0) ∧ ∃ s ∈ Set.Icc (0 : ℝ) 1,
    ∃ τ ∈ Set.Icc (0 : ℝ) 1, q = withHeight (AffineMap.lineMap e.1 e.2 s)
      ((AffineMap.lineMap e.1 e.2 s : R3) 2 + τ * ((1 - s) * D l e.1 + s * D l e.2))}

/-- **Lens family**.  The polygonal link `P`, in general position,
with the vertical vertex shifts `D l` of `k` lenses: all `2 ^ k` corners
`P.mapVertices (lensShift D ε)` are embedded; the lenses move vertices only, an edge meets at
most one lens; every edge on a vertical line with a point of a curtain runs counterclockwise;
`P` meets the curtain of the lens `l` only in the edges of the lens and in the point `c l`;
the vertical projection is injective on the union of the lens edges; the point `X l` of a lens
edge lies over `c l`, which is strictly between `X l` and its shifted copy, `X l` being the
upper one if `up l`; the edges through `X l` and `c l` cross with the sign `up l`; the points
`c l` are at pairwise different angles. -/
structure IsLensFamily (P : PolyLink n) (D : Fin k → R3 → ℝ) (X c : Fin k → R3)
    (up : Fin k → Bool) : Prop where
  /-- All corners are embedded. -/
  embedded : ∀ ε, (P.mapVertices (lensShift D ε)).Embedded
  /-- The link is in general position. -/
  generic : P.Generic
  /-- Only vertices are moved. -/
  mem_of_ne : ∀ l p, D l p ≠ 0 → ∃ i, p ∈ P i
  /-- An edge meets at most one lens. -/
  eq_of_ne : ∀ l l', ∀ e ∈ P.edges, (D l e.1 ≠ 0 ∨ D l e.2 ≠ 0) →
    (D l' e.1 ≠ 0 ∨ D l' e.2 ≠ 0) → l = l'
  /-- An edge with a point on a vertical line through a curtain runs counterclockwise. -/
  pos_of_sameProj : ∀ l, ∀ q ∈ P.curtain D l, ∀ e ∈ P.edges, ∀ x ∈ segment ℝ e.1 e.2,
    SameProj x q → 0 < cross2 e.1 e.2
  /-- The link meets a curtain only in the lens and in the point `c l`. -/
  mem_curtain : ∀ l, ∀ y ∈ P.carrier, y ∈ P.curtain D l →
    y = c l ∨ ∃ e ∈ P.edges, (D l e.1 ≠ 0 ∨ D l e.2 ≠ 0) ∧ y ∈ segment ℝ e.1 e.2
  /-- The vertical projection is injective on the union of the lens edges. -/
  eq_of_sameProj : ∀ l l', ∀ e ∈ P.edges, (D l e.1 ≠ 0 ∨ D l e.2 ≠ 0) → ∀ e' ∈ P.edges,
    (D l' e'.1 ≠ 0 ∨ D l' e'.2 ≠ 0) → ∀ x ∈ segment ℝ e.1 e.2, ∀ y ∈ segment ℝ e'.1 e'.2,
    SameProj x y → x = y
  /-- The point `X l` of the lens lies over `c l`, which is strictly between `X l` and the
  shifted copy of `X l`. -/
  center : ∀ l, c l ∈ P.carrier ∧ SameProj (X l) (c l) ∧ ∃ e ∈ P.edges,
    (D l e.1 ≠ 0 ∨ D l e.2 ≠ 0) ∧ ∃ s ∈ Set.Icc (0 : ℝ) 1, X l = AffineMap.lineMap e.1 e.2 s ∧
      if up l then (c l) 2 < (X l) 2 ∧ (X l) 2 + ((1 - s) * D l e.1 + s * D l e.2) < (c l) 2
      else (X l) 2 < (c l) 2 ∧ (c l) 2 < (X l) 2 + ((1 - s) * D l e.1 + s * D l e.2)
  /-- The edges through `X l` cross the edges through `c l` with the sign `up l`. -/
  det : ∀ l, ∀ e ∈ P.edges, X l ∈ segment ℝ e.1 e.2 → ∀ e' ∈ P.edges,
    c l ∈ segment ℝ e'.1 e'.2 →
      0 < (if up l then 1 else -1 : ℝ) * cross2 (e.2 - e.1) (e'.2 - e'.1)
  /-- The marked crossings are at pairwise different angles. -/
  angle : ∀ l l', l ≠ l' → cross2 (c l) (c l') ≠ 0

/-- **Marked family**.  The polygonal link `P`, embedded with all
edges counterclockwise, and the vertical vertex maps `S ε` of `2 ^ k` corners: the corners
`P.mapVertices (S ε)` are embedded; `X l` and `c l` are the two points of `P` over the `l`-th
marked crossing, whose edges cross with the sign `up l`; in the corner `ε` the image of `X l` is
above the image of `c l` exactly if `ε l = up l`; at all other crossings of the projection the
heights are in the same strict order in all corners. -/
structure IsMarkedFamily (P : PolyLink n) (S : (Fin k → Bool) → R3 → R3) (X c : Fin k → R3)
    (up : Fin k → Bool) : Prop where
  /-- The link is embedded. -/
  embedded : P.Embedded
  /-- All edges run counterclockwise. -/
  pos : ∀ e ∈ P.edges, 0 < cross2 e.1 e.2
  /-- The vertex maps are vertical. -/
  sameProj : ∀ ε p, SameProj (S ε p) p
  /-- All corners are embedded. -/
  embedded_corner : ∀ ε, (P.mapVertices (S ε)).Embedded
  /-- The upper point of a marked crossing is on the link. -/
  mem_X : ∀ l, X l ∈ P.carrier
  /-- The lower point of a marked crossing is on the link. -/
  mem_c : ∀ l, c l ∈ P.carrier
  /-- The two points of a marked crossing are on one vertical line. -/
  sameProj_X : ∀ l, SameProj (X l) (c l)
  /-- The two points of a marked crossing are distinct. -/
  ne : ∀ l, X l ≠ c l
  /-- No third point of the link is on the vertical line of a marked crossing. -/
  eq_or_eq : ∀ l, ∀ y ∈ P.carrier, SameProj y (X l) → y = X l ∨ y = c l
  /-- The edges through `X l` cross the edges through `c l` with the sign `up l`. -/
  det : ∀ l, ∀ e ∈ P.edges, X l ∈ segment ℝ e.1 e.2 → ∀ e' ∈ P.edges,
    c l ∈ segment ℝ e'.1 e'.2 →
      0 < (if up l then 1 else -1 : ℝ) * cross2 (e.2 - e.1) (e'.2 - e'.1)
  /-- In the corner `ε` the image of `X l` is above the image of `c l` exactly if
  `ε l = up l`. -/
  height : ∀ ε l, ∀ e ∈ P.edges, ∀ s ∈ Set.Icc (0 : ℝ) 1, AffineMap.lineMap e.1 e.2 s = X l →
    ∀ e' ∈ P.edges, ∀ s' ∈ Set.Icc (0 : ℝ) 1, AffineMap.lineMap e'.1 e'.2 s' = c l →
      if ε l = up l then
        (AffineMap.lineMap (S ε e'.1) (S ε e'.2) s' : R3) 2 <
          (AffineMap.lineMap (S ε e.1) (S ε e.2) s : R3) 2
      else
        (AffineMap.lineMap (S ε e.1) (S ε e.2) s : R3) 2 <
          (AffineMap.lineMap (S ε e'.1) (S ε e'.2) s' : R3) 2
  /-- The marked crossings are at pairwise different angles. -/
  angle : ∀ l l', l ≠ l' → cross2 (c l) (c l') ≠ 0
  /-- At the crossings of the projection that are not marked, the heights of the two points are
  in the same strict order in all corners. -/
  tie : ∀ ε ε', ∀ e ∈ P.edges, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ e' ∈ P.edges,
    ∀ s' ∈ Set.Icc (0 : ℝ) 1,
    SameProj (AffineMap.lineMap e.1 e.2 s : R3) (AffineMap.lineMap e'.1 e'.2 s') →
    (AffineMap.lineMap e.1 e.2 s : R3) ≠ AffineMap.lineMap e'.1 e'.2 s' →
    (∀ l, ¬ SameProj (AffineMap.lineMap e.1 e.2 s : R3) (X l)) →
    0 < ((AffineMap.lineMap (S ε e.1) (S ε e.2) s : R3) 2 -
          (AffineMap.lineMap (S ε e'.1) (S ε e'.2) s' : R3) 2) *
        ((AffineMap.lineMap (S ε' e.1) (S ε' e.2) s : R3) 2 -
          (AffineMap.lineMap (S ε' e'.1) (S ε' e'.2) s' : R3) 2)

/-- The variant of a polygonal link under the identity is the link. -/
theorem mapVertices_id (P : PolyLink n) : P.mapVertices id = P := by
  funext i
  simp [mapVertices]

/-- The edges of a variant of a polygonal link are the images of the edges. -/
theorem mem_edges_mapVertices {S : R3 → R3} {P : PolyLink n} {e : R3 × R3} :
    e ∈ (P.mapVertices S).edges ↔ ∃ e₀ ∈ P.edges, e = (S e₀.1, S e₀.2) := by
  have hmap : ∀ l : List R3, edgeList (l.map S) = (edgeList l).map (Prod.map S S) := by
    intro l
    rw [edgeList, edgeList, ← List.map_rotate, List.zip_map]
  constructor
  · rintro ⟨i, hi⟩
    rw [mapVertices_apply, hmap] at hi
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 hi
    exact ⟨e₀, ⟨i, he₀⟩, rfl⟩
  · rintro ⟨e₀, ⟨i, hi⟩, rfl⟩
    refine ⟨i, ?_⟩
    rw [mapVertices_apply, hmap]
    exact List.mem_map.2 ⟨e₀, hi, rfl⟩

/-- The points at the same place of two segments whose end points are on the same vertical
lines are on one vertical line. -/
theorem SameProj.lineMap {a a' b b' : R3} (ha : SameProj a a') (hb : SameProj b b') (s : ℝ) :
    SameProj (AffineMap.lineMap a b s) (AffineMap.lineMap a' b' s) := by
  constructor <;>
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul, ha.1, ha.2, hb.1, hb.2]

/-- The edges of a corner of a marked family run counterclockwise. -/
theorem IsMarkedFamily.pos_corner {P : PolyLink n} {S : (Fin k → Bool) → R3 → R3}
    {X c : Fin k → R3} {up : Fin k → Bool} (h : P.IsMarkedFamily S X c up) (ε : Fin k → Bool) :
    ∀ e ∈ (P.mapVertices (S ε)).edges, 0 < cross2 e.1 e.2 := by
  intro e he
  obtain ⟨e₀, he₀, rfl⟩ := mem_edges_mapVertices.1 he
  rw [cross2_congr (h.sameProj ε e₀.1) (h.sameProj ε e₀.2)]
  exact h.pos e₀ he₀

end PolyLink
