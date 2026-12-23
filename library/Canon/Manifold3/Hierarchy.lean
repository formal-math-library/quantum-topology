/-
Hierarchies of 3-manifolds and their finite descriptions.
-/
import Canon.Manifold3.CutAlong
import Canon.Manifold3.SphereRecognition
import Canon.Manifold3.TopologicalHaken
import Canon.NormalSurface.Basic
import Canon.Triangulation.PLEncoding
import Canon.Triangulation.Listed

/-!
# Hierarchies

A hierarchy of a 3-manifold cuts it along incompressible surfaces, one after another, until only
balls are left.  All pieces are kept as subsets of the manifold.  An algorithm describes a
hierarchy by triangulations of the successive manifolds, each written as a list of simplices, by the
normal coordinates of the surfaces, and by the piecewise linear inclusion of each manifold in the one
before.

## Main definitions

* `Manifold3.IsHierarchy X S`: the manifolds `X 0 = M, X 1, …, X n` and the surfaces
  `S 0, …, S (n - 1)` form a hierarchy of `M`.
* `Manifold3.IsRecordedMap m f`: the finite data `m` give the piecewise linear map `f`.
* `Manifold3.IsRecordedHierarchy c out X S`: the finite data `out` record the manifolds and surfaces.
* `Manifold3.IsHierarchyDescription c out`: the finite data `out` describe a hierarchy of the
  space that `c` triangulates, by triangulations, normal coordinates and inclusions.
-/

open Set Metric

namespace Manifold3

/-- The subsets `X 0, …, X n` and `S 0, …, S (n - 1)` of the space `M` form a *hierarchy* of
`M`: the space `M` is a compact orientable 3-manifold, possibly with boundary and possibly
disconnected; the manifold `X 0` is all of `M`; each `S i` is a compact, orientable, incompressible surface
properly embedded in `X i` (an admitted surface `Manifold3.IsTopologicalHaken.IsWitness` of this
manifold); each `X (i + 1)` is `X i` cut along `S i`, that is, minus an open product
neighbourhood of `S i`; and every component of `X n` is a closed 3-ball.  The case `n = 0` is
that of a manifold all of whose components are balls.

See more: lackenby-algorithms-3-manifold-theory p.27
Convention: orientable is read as two-sided, the same in an orientable manifold; a disc is excluded when isotopic into the boundary (`Manifold3.IsIncompressible`), which in an irreducible manifold says that its boundary bounds a disc there; the cut manifolds are subsets of M. -/
def IsHierarchy {M : Type*} [TopologicalSpace M] {n : ℕ} (X : Fin (n + 1) → Set M)
    (S : Fin n → Set M) : Prop :=
  (CompactSpace M ∧ TopManifold.IsTopologicalManifold 3 M ∧
      Nonempty (TopManifold.Orientation 3 M)) ∧
    X 0 = univ ∧
    (∀ i : Fin n, S i ⊆ X i.castSucc ∧ X i.succ ⊆ X i.castSucc ∧ IsCompact (S i) ∧
      IsTopologicalHaken.IsWitness (Subtype.val ⁻¹' S i : Set (X i.castSucc)) ∧
      IsCutAlong (Subtype.val ⁻¹' S i : Set (X i.castSucc)) (Subtype.val ⁻¹' X i.succ)) ∧
    ∀ x ∈ X (Fin.last n), Nonempty (connectedComponentIn (X (Fin.last n)) x ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The number of discs of type `k` in the tetrahedron with labels `s` that the list `w` records:
the sum of the third entries of its members `(l, k, m)` with `l` a list of the labels `s`. -/
def discWeight (w : List (List ℕ × ℕ × ℕ)) (s : Finset ℕ) (k : ℕ) : ℕ :=
  ((w.filter fun e => e.1.toFinset = s ∧ e.2.1 = k).map fun e => e.2.2).sum

/-- The list `w` records the surface `S` as a normal surface of the triangulation `T`, whose
vertices carry the labels `ι`: `S` is normal, and for every tetrahedron and each of the seven
disc types `w` gives the number of discs of `S` of that type. -/
def IsRecordedBy {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    (ι : Fin T.numVertices → ℕ) (w : List (List ℕ × ℕ × ℕ)) (S : Set X) : Prop :=
  T.IsNormalSurface S ∧
    ∀ (s : {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4}) (k : Fin 7),
      T.normalCoord S (s, k) = discWeight w (s.1.image ι) k

/-- The list `w` records the surface `S` in the space of the list `d` of simplices: it gives the normal
coordinates of `S` with respect to the triangulation that `d` writes, whose simplices are those of
the space. -/
def IsRecordedIn (d : ℕ × List (List ℕ)) (w : List (List ℕ × ℕ × ℕ)) (S : Set (tetrahedraSpace d)) :
    Prop :=
  ∃ (T : TriangulationB (tetrahedraSpace d)) (ι : Fin T.numVertices → ℕ), T.IsListedVia d ι ∧
    (∀ p v (a : Fin (d.1 + 1)), (a : ℕ) = ι v →
      (T.toHomeomorph p : Fin (d.1 + 1) → ℝ) a = (p : Fin T.numVertices → ℝ) v) ∧
    IsRecordedBy T ι w S

/-- The data `m = (P, Q, L)` give the map `f` between the spaces of two lists of simplices: the
simplices `L` with corners in the list `P` of points cover the first space, and `f` is linear on each
of them and takes the point with the number `j` in `P` to the one with the number `j` in `Q`.

See more: standard textbooks
Convention: points are written as in `PLEncoding.IsEncodingOf`, by natural numerators of their barycentric coordinates. -/
def IsRecordedMap {d c : ℕ × List (List ℕ)} (m : List (List ℕ) × List (List ℕ) × List (List ℕ))
    (f : tetrahedraSpace d → tetrahedraSpace c) : Prop :=
  (∀ x : tetrahedraSpace d, ∃ l ∈ m.2.2, ∃ r : ℕ → ℝ, (∀ j, 0 ≤ r j) ∧ ∑ j ∈ l.toFinset, r j = 1 ∧
    (x : Fin (d.1 + 1) → ℝ) = ∑ j ∈ l.toFinset, r j • PLEncoding.point d.1 m.1 j) ∧
  ∀ l ∈ m.2.2, ∀ r : ℕ → ℝ, (∀ j, 0 ≤ r j) → ∑ j ∈ l.toFinset, r j = 1 →
    ∀ x : tetrahedraSpace d,
      (x : Fin (d.1 + 1) → ℝ) = ∑ j ∈ l.toFinset, r j • PLEncoding.point d.1 m.1 j →
      (f x : Fin (c.1 + 1) → ℝ) = ∑ j ∈ l.toFinset, r j • PLEncoding.point c.1 m.2.1 j

/-- The finite data `out = (cs, ws, ms)` record the subsets `X 0, …, X n` and `S 0, …, S (n - 1)` of the
space `M = Manifold3.tetrahedraSpace c`. The list `cs` has `n + 1` members, the first of which is `c`,
and each writes a triangulation of `X i`, the first one that of `M` itself. The member `i` of `ws` gives
the normal coordinates of `S i` in the triangulation of `X i`. The member `i` of `ms` gives the inclusion
of `X (i + 1)` in `X i`, a piecewise linear map between their triangulations.

So the data determine the subsets `X i` of `M` (`Manifold3.IsRecordedHierarchy.eq`), and the surfaces up
to normal isotopy.

See more: lackenby-algorithms-3-manifold-theory p.30
Convention: triangulations are written as lists of simplices (`TriangulationB.IsListedBy`) and a normal surface as a list of entries (tetrahedron, disc type, number), the numbers of equal entries being added; coordinates determine a normal surface up to normal isotopy. -/
def IsRecordedHierarchy (c : ℕ × List (List ℕ))
    (out : List (ℕ × List (List ℕ)) × List (List (List ℕ × ℕ × ℕ)) ×
      List (List (List ℕ) × List (List ℕ) × List (List ℕ))) {n : ℕ}
    (X : Fin (n + 1) → Set (tetrahedraSpace c)) (S : Fin n → Set (tetrahedraSpace c)) : Prop :=
  ∃ (d : Fin (n + 1) → ℕ × List (List ℕ)) (e : ∀ i, tetrahedraSpace (d i) ≃ₜ X i),
    out.1 = List.ofFn d ∧ out.2.1.length = n ∧ out.2.2.length = n ∧
    (d 0 = c ∧ ∀ x, HEq x (e 0 x : tetrahedraSpace c)) ∧
    ∀ i : Fin n,
      (∀ w ∈ out.2.1[(i : ℕ)]?,
        IsRecordedIn (d i.castSucc) w {x | (e i.castSucc x : tetrahedraSpace c) ∈ S i}) ∧
      ∀ m ∈ out.2.2[(i : ℕ)]?, ∃ f : tetrahedraSpace (d i.succ) → tetrahedraSpace (d i.castSucc),
        IsRecordedMap m f ∧
          ∀ x, (e i.succ x : tetrahedraSpace c) = (e i.castSucc (f x) : tetrahedraSpace c)

/-- The finite data `out = (cs, ws, ms)` describe a hierarchy of the space triangulated by `c`: they
record (`Manifold3.IsRecordedHierarchy`) the manifolds and surfaces of a hierarchy of
`Manifold3.tetrahedraSpace c`, by triangulations, normal coordinates and inclusions.

See more: lackenby-algorithms-3-manifold-theory p.30 -/
def IsHierarchyDescription (c : ℕ × List (List ℕ))
    (out : List (ℕ × List (List ℕ)) × List (List (List ℕ × ℕ × ℕ)) ×
      List (List (List ℕ) × List (List ℕ) × List (List ℕ))) : Prop :=
  ∃ (n : ℕ) (X : Fin (n + 1) → Set (tetrahedraSpace c)) (S : Fin n → Set (tetrahedraSpace c)),
    IsHierarchy X S ∧ IsRecordedHierarchy c out X S

/-- A recorded map is determined by its data. -/
theorem IsRecordedMap.eq {d c : ℕ × List (List ℕ)}
    {m : List (List ℕ) × List (List ℕ) × List (List ℕ)} {f g : tetrahedraSpace d → tetrahedraSpace c}
    (hf : IsRecordedMap m f) (hg : IsRecordedMap m g) : f = g :=
  funext fun x =>
    have ⟨l, hl, r, h0, h1, hx⟩ := hf.1 x
    Subtype.ext ((hf.2 l hl r h0 h1 x hx).trans (hg.2 l hl r h0 h1 x hx).symm)

/-- **The recorded manifolds are determined by the data**, as subsets of the space. -/
theorem IsRecordedHierarchy.eq {c : ℕ × List (List ℕ)}
    {out : List (ℕ × List (List ℕ)) × List (List (List ℕ × ℕ × ℕ)) ×
      List (List (List ℕ) × List (List ℕ) × List (List ℕ))} {n : ℕ}
    {X X' : Fin (n + 1) → Set (tetrahedraSpace c)} {S S' : Fin n → Set (tetrahedraSpace c)}
    (h : IsRecordedHierarchy c out X S) (h' : IsRecordedHierarchy c out X' S') : X = X' := by
  obtain ⟨d, e, hd, -, hlen, ⟨-, h0⟩, hm⟩ := h
  obtain ⟨d', e', hd', -, -, ⟨-, h0'⟩, hm'⟩ := h'
  obtain rfl : d = d' := List.ofFn_injective (hd.symm.trans hd')
  have key (i : Fin (n + 1)) (x : tetrahedraSpace (d i)) :
      (e i x : tetrahedraSpace c) = (e' i x : tetrahedraSpace c) := by
    induction i using Fin.induction with
    | zero => exact eq_of_heq ((h0 x).symm.trans (h0' x))
    | succ i hi =>
      have hi' : out.2.2[(i : ℕ)]? = some out.2.2[(i : ℕ)] :=
        List.getElem?_eq_getElem (i.isLt.trans_eq hlen.symm)
      obtain ⟨f, hf, he⟩ := (hm i).2 _ hi'
      obtain ⟨f', hf', he'⟩ := (hm' i).2 _ hi'
      rw [he, he', hf.eq hf', hi]
  funext i
  ext p
  constructor
  · intro hp
    have h := key i ((e i).symm ⟨p, hp⟩)
    rw [(e i).apply_symm_apply] at h
    rw [show p = _ from h]
    exact (e' i _).2
  · intro hp
    have h := key i ((e' i).symm ⟨p, hp⟩)
    rw [(e' i).apply_symm_apply] at h
    rw [show p = _ from h.symm]
    exact (e i _).2

end Manifold3
