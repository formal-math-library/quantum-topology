/-
Parts of triangulated surfaces closed by discs, with the directions of their edges.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Closure
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelClosure
import Canon.TuraevViro.Extended.TriangulatedBordism

/-!
# Parts of surfaces with the directions of their edges

A map of vertices carries a triangulated surface closed by discs to a part of another one.  It need
not be increasing: only the directions of the edges matter for the cell decompositions.  The unions
of components and the renumberings that keep the directions are such maps.

## Main definitions

* `StatementNotions.StateSums.IsDirectedPart`: the parts.
* `StatementNotions.StateSums.IsDirectedPart.embedding`: the map of the cell decompositions.
* `StatementNotions.StateSums.IsPartAlong`: a part of a triangulated surface under a map of surfaces.

## Main results

* `ShortProofs.TuraevViro.IsPart.isDirectedPart`: the unions of components.
* `ShortProofs.TuraevViroExtended.Pieces.IsRelabelling.isDirectedPart`: the renumberings.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex TuraevViro
open ShortProofs.TuraevViro (CellEmbedding IsPart)
open ShortProofs.TuraevViroExtended.Pieces (IsRelabelling)

noncomputable section

namespace StatementNotions.StateSums

variable {n n₁ : ℕ} {ι ι₁ : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K₁ : PreAbstractSimplicialComplex (Fin n₁)}
  {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}

/-- The map `i` of vertices carries the surface `S₁` into `S`, with the directions of the edges, the
orientation, the rotation and the marked sides of the discs, which `j` numbers among those of
`S`. -/
structure IsDirectedPart (S : DiscClosure K P v) (S₁ : DiscClosure K₁ P₁ v₁)
    (i : Fin n₁ → Fin n) (j : ι₁ → ι) : Prop where
  injective : Function.Injective i
  lt : ∀ a b, {a, b} ∈ K₁.faces → a < b → i a < i b
  image_mem : ∀ s ∈ K₁.faces, s.image i ∈ K.faces
  orientation : ∀ t : K₁.OrdTriangle,
    ![i t.1.1, i t.1.2.1, i t.1.2.2] ∈ P ↔ ![t.1.1, t.1.2.1, t.1.2.2] ∈ P₁
  rot : ∀ (d : K₁.Dart) (d' : K.Dart), d'.1 = (i d.1.1, i d.1.2) →
    (S.rot d').1 = (i (S₁.rot d).1.1, i (S₁.rot d).1.2)
  discBase : ∀ a : ι₁, (S.discBase (j a)).1 = (i (S₁.discBase a).1.1, i (S₁.discBase a).1.2)

/-- A union of components is a part with the directions of its edges. -/
theorem _root_.ShortProofs.TuraevViro.IsPart.isDirectedPart {S : DiscClosure K P v}
    {S₁ : DiscClosure K₁ P₁ v₁} {i : Fin n₁ → Fin n} {j : ι₁ → ι} (h : IsPart S S₁ i j) :
    IsDirectedPart S S₁ i j :=
  ⟨h.strictMono.injective, fun _ _ _ hab => h.strictMono hab, h.image_mem, h.orientation, h.rot,
    h.discBase⟩

/-- A renumbering that keeps the directions of the edges. -/
theorem _root_.ShortProofs.TuraevViroExtended.Pieces.IsRelabelling.isDirectedPart
    {S : DiscClosure K P v} {S₁ : DiscClosure K₁ P₁ v₁} {σ : Fin n₁ ≃ Fin n} {j : ι₁ ≃ ι}
    (h : IsRelabelling S₁ S σ j) (hlt : ∀ a b, {a, b} ∈ K₁.faces → a < b → σ a < σ b)
    (hmem : ∀ s ∈ K₁.faces, s.image σ ∈ K.faces)
    (hpos : ∀ a b c, ![σ a, σ b, σ c] ∈ P ↔ ![a, b, c] ∈ P₁) : IsDirectedPart S S₁ σ j :=
  ⟨σ.injective, hlt, hmem, fun _ => hpos _ _ _, h.rot, h.discBase⟩

namespace IsDirectedPart

variable {S : DiscClosure K P v} {S₁ : DiscClosure K₁ P₁ v₁} {i : Fin n₁ → Fin n} {j : ι₁ → ι}
  (h : IsDirectedPart S S₁ i j)

/-- An edge of the part in the whole. -/
def mapEdge (a : K₁.OrdEdge) : K.OrdEdge :=
  ⟨(i a.1.1, i a.1.2), h.lt _ _ a.2.2 a.2.1, by simpa using h.image_mem _ a.2.2⟩

/-- A triangle of the part in the whole. -/
def mapTriangle (t : K₁.OrdTriangle) : K.OrdTriangle :=
  ⟨(i t.1.1, i t.1.2.1, i t.1.2.2), h.lt _ _ t.edge2.2.2 t.2.1, h.lt _ _ t.edge0.2.2 t.2.2.1,
    by simpa using h.image_mem _ t.2.2.2⟩

/-- A directed edge of the part in the whole. -/
def mapDart (d : K₁.Dart) : K.Dart :=
  ⟨(i d.1.1, i d.1.2), fun e => d.2.1 (h.injective e), by simpa using h.image_mem _ d.2.2⟩

theorem mapDart_side (t : K₁.OrdTriangle) (b : Bool) (a : Fin 3) :
    h.mapDart (t.side b a) = (h.mapTriangle t).side b a := by
  cases b <;> fin_cases a <;> rfl

include h in
/-- The directions of the edges are kept. -/
theorem lt_iff (d : K₁.Dart) : i d.1.1 < i d.1.2 ↔ d.1.1 < d.1.2 := by
  refine ⟨fun hd => ?_, h.lt _ _ d.2.2⟩
  rcases lt_or_gt_of_ne d.2.1 with h' | h'
  · exact h'
  · exact absurd hd (h.lt _ _ (Finset.pair_comm d.1.1 d.1.2 ▸ d.2.2) h').asymm

/-- The cell decomposition of the part inside that of the whole. -/
def embedding : CellEmbedding S₁.toMap S₁.orientation S₁.base.1 S.toMap S.orientation S.base.1 where
  dart := h.mapDart
  vert := i
  edge := h.mapEdge
  face := Sum.map h.mapTriangle j
  dart_injective d d' e := Subtype.ext (Prod.ext
    (h.injective (congrArg (fun x : K.Dart => x.1.1) e))
    (h.injective (congrArg (fun x : K.Dart => x.1.2) e)))
  map_rot d := Subtype.ext (h.rot d (h.mapDart d) rfl).symm
  map_flip _ := rfl
  map_vert _ := rfl
  map_edge d := by
    show h.mapEdge d.edge = (h.mapDart d).edge
    by_cases hd : d.1.1 < d.1.2
    · simp [Dart.edge, mapDart, hd, h.lt_iff]
      rfl
    · simp [Dart.edge, Dart.swap, mapDart, hd, h.lt_iff]
      rfl
  map_base f := by
    classical
    rcases f with t | a
    · show h.mapDart (t.side _ 0) = (h.mapTriangle t).side _ 0
      rw [h.mapDart_side]
      exact congrArg (fun b => (h.mapTriangle t).side b 0)
        (decide_eq_decide.2 (h.orientation t).symm)
    · exact Subtype.ext (h.discBase a).symm
  map_orientation d := decide_eq_decide.2 (h.lt_iff d.swap).symm

theorem colours_eq {C : Type*} [Category* C] [MonoidalCategory C] (Y : ι → Center C)
    (f : K₁.OrdTriangle ⊕ ι₁) :
    S₁.colours (Y ∘ j) f = S.colours Y (h.embedding.face f) := by
  rcases f with t | a <;> rfl

/-- A part with all vertices, simplices and discs has all edges and 2-cells. -/
theorem bijective_embedding (hi : Function.Bijective i)
    (hK : ∀ s : Finset (Fin n₁), s.image i ∈ K.faces → s ∈ K₁.faces)
    (hj : Function.Bijective j) :
    Function.Bijective h.embedding.edge ∧ Function.Bijective h.embedding.face := by
  have hlt : ∀ a b, {i a, i b} ∈ K.faces → i a < i b → a < b := fun a b hf hab => by
    have hf' : ({a, b} : Finset (Fin n₁)) ∈ K₁.faces := hK _ (by simpa using hf)
    exact (h.lt_iff ⟨(a, b), fun e => hab.ne (congrArg i e), hf'⟩).1 hab
  refine ⟨⟨fun a b e => ?_, fun a => ?_⟩, Sum.map_bijective.2 ⟨⟨fun a b e => ?_, fun a => ?_⟩, hj⟩⟩
  · exact Subtype.ext (Prod.ext (hi.1 (congrArg (fun x : K.OrdEdge => x.1.1) e))
      (hi.1 (congrArg (fun x : K.OrdEdge => x.1.2) e)))
  · obtain ⟨⟨x, y⟩, hxy, hf⟩ := a
    obtain ⟨x, rfl⟩ := hi.2 x
    obtain ⟨y, rfl⟩ := hi.2 y
    exact ⟨⟨(x, y), hlt x y hf hxy, hK _ (by simpa using hf)⟩, rfl⟩
  · exact Subtype.ext (Prod.ext (hi.1 (congrArg (fun x : K.OrdTriangle => x.1.1) e))
      (Prod.ext (hi.1 (congrArg (fun x : K.OrdTriangle => x.1.2.1) e))
        (hi.1 (congrArg (fun x : K.OrdTriangle => x.1.2.2) e))))
  · have h₁ := a.edge2.2.2
    have h₂ := a.edge0.2.2
    obtain ⟨⟨x, y, z⟩, hxy, hyz, hf⟩ := a
    obtain ⟨x, rfl⟩ := hi.2 x
    obtain ⟨y, rfl⟩ := hi.2 y
    obtain ⟨z, rfl⟩ := hi.2 z
    exact ⟨⟨(x, y, z), hlt x y h₁ hxy, hlt y z h₂ hyz, hK _ (by simpa using hf)⟩, rfl⟩

end IsDirectedPart

/-- The map `e` of surfaces carries the triangulation `T` to a part of `U`, by the map `i` of
vertices, and `σ` numbers its circles among those of the whole. -/
structure IsPartAlong {N N' : BordismB.ClosedOrientedManifold 1}
    {f : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
    {g : BordismB (BordismB.ClosedOrientedManifold.empty 1) N'} {p : ι → N.carrier}
    {p' : ι₁ → N'.carrier} (U : SurfaceTriangulation false f p)
    (T : SurfaceTriangulation false g p') (e : g.carrier → f.carrier)
    (i : Fin T.triangulation.numVertices → Fin U.triangulation.numVertices) (σ : ι₁ → ι) :
    Prop where
  part : IsDirectedPart U.closure T.closure i σ
  point : ∀ x hx, ∃ hy, U.triangulation.toHomeomorph ⟨stdSimplex.map i x, hy⟩ =
    e (T.triangulation.toHomeomorph ⟨x, hx⟩)

end StatementNotions.StateSums
