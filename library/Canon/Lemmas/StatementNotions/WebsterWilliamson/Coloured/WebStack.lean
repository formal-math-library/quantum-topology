import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Equivalence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Puncture
import Canon.StatementNotions.WebsterWilliamson.BraidStack

/-!
# The quotient stack of a coloured web

A web has vertices and edges, and every vertex lies between two edges. Every vertex and every edge
has a partition of the same finite set of indices, and the partition of an edge is finer than those
of its vertices. The space of the web is the product of the groups of block diagonal matrices of the
vertices. The product of those of the edges acts at both ends of the edges.

The blocks of an edge are the strands between two levels of a coloured diagram, their sizes are the
colours, and the blocks of a vertex are the places where strands merge and split. If all strands
have the colour one, and every vertex has at most one block of size two, this is the quotient stack
of a closed braid.

## Main definitions

* `WebsterWilliamson.Web N`: webs of partitions of `N` indices.
* `WebsterWilliamson.Web.stack W k`: the quotient stack.
* `WebsterWilliamson.Web.Hom`: maps to webs with coarser partitions and fewer common edges.
* `WebsterWilliamson.Web.Hom.map`: the map of quotient stacks.
* `WebsterWilliamson.Web.strandCharacter`: the character of a strand of colour one.

## Main results

* `WebsterWilliamson.Web.Hom.isSmooth_map`: a map that only changes the edges and leaves out
  vertices is smooth.
* `WebsterWilliamson.isEquivalence_braidWebMap`: the quotient stack of a closed braid.
-/

open CategoryTheory Matrix

noncomputable section

namespace WebsterWilliamson

variable {N : ℕ}

namespace QuotientStack.Map

variable {k : Type} [CommRing k] {S T : QuotientStack k} {φ : Map S T}

/-- A map of quotient stacks that is bijective on the points is an equivalence. -/
theorem IsEquivalence.of_bijective
    (hφ : ∀ (A : Type) [CommRing A] [Algebra k A], Function.Bijective (φ.onPoints (A := A)))
    (h : ∀ (A : Type) [CommRing A] [Algebra k A], Function.Bijective (φ.onGroup A)) :
    φ.IsEquivalence := by
  refine fun A _ _ ↦ ⟨fun x y t hxy ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := (h A).2 t
    exact ⟨g, ⟨(hφ A).1 ((φ.onPoints_smul g x).trans hxy), rfl⟩, fun u hu ↦ (h A).1 hu.2⟩
  · obtain ⟨x, rfl⟩ := (hφ A).2 y
    exact ⟨x, 1, one_smul _ _⟩

/-- A map of quotient stacks is smooth, if the map of the spaces is, and the group of the target
is. -/
theorem IsSmooth.of_exists_lift
    (hφ : ∀ (A : Type) [CommRing A] [Algebra k A] (I : Ideal A), I ^ 2 = ⊥ →
      ∀ (x : S.Points (A ⧸ I)) (y : T.Points A),
        φ.onPoints x = mapPoint (Ideal.Quotient.mkₐ k I) y →
          ∃ z : S.Points A, mapPoint (Ideal.Quotient.mkₐ k I) z = x ∧ φ.onPoints z = y)
    (hT : ∀ (A : Type) [CommRing A] [Algebra k A] (I : Ideal A), I ^ 2 = ⊥ →
      Function.Surjective (mapGroup (S := T) (Ideal.Quotient.mkₐ k I))) : φ.IsSmooth := by
  intro A _ _ x hx B _ _ I hI y f g hg
  obtain ⟨t, rfl⟩ := hT B I hI g
  obtain ⟨z, hz, hz'⟩ := hφ B I hI (mapPoint f x) (t⁻¹ • y) (by
    rw [φ.onPoints_mapPoint, mapPoint_smul, ← hg, map_inv, inv_smul_smul])
  obtain ⟨f', t', h₁, h₂, h₃⟩ := hx B I hI z f 1 (by rw [one_smul, hz])
  refine ⟨f', t * φ.onGroup B t', h₁, ?_, ?_⟩
  · rw [map_mul, ← φ.onGroup_mapGroup, h₂, map_one, mul_one]
  · rw [mul_smul, ← φ.onPoints_mapPoint, ← φ.onPoints_smul, h₃, hz', smul_inv_smul]

end QuotientStack.Map

/-- A matrix is invertible, if it is invertible modulo an ideal with square zero. -/
theorem isUnit_of_map_eq {A : Type*} [CommRing A] {I : Ideal A} (hI : I ^ 2 = ⊥)
    {M : Matrix (Fin N) (Fin N) A} {g : GL (Fin N) (A ⧸ I)}
    (hM : M.map (Ideal.Quotient.mk I) = g.1) : IsUnit M := by
  rw [isUnit_iff_isUnit_det, ← IsNilpotent.isUnit_quotient_mk_iff (I := I) ⟨2, hI⟩,
    RingHom.map_det, RingHom.mapMatrix_apply, hM]
  exact (isUnit_iff_isUnit_det _).1 g.isUnit

namespace blockSubgroup

variable {b c : Fin N → Fin N} {A B : Type*} [CommRing A] [CommRing B]

variable (A) in
/-- Block diagonal matrices are block diagonal for every coarser partition. -/
def inclusion (h : ∀ p q, b p = b q → c p = c q) : blockSubgroup b A →* blockSubgroup c A :=
  Subgroup.inclusion fun _ hg p q hpq ↦ hg p q fun he ↦ hpq (h p q he)

/-- A matrix is an invertible block diagonal matrix, if it is one modulo an ideal with square zero,
and its entries outside the blocks are zero. -/
theorem exists_map_eq {I : Ideal A} (hI : I ^ 2 = ⊥) {M : Matrix (Fin N) (Fin N) A}
    {g : blockSubgroup b (A ⧸ I)} (hM : M.map (Ideal.Quotient.mk I) = g.1.1)
    (h : ∀ p q, b p ≠ b q → M p q = 0) :
    ∃ g' : blockSubgroup b A, g'.1.1 = M ∧ map b (Ideal.Quotient.mk I) g' = g := by
  obtain ⟨g', rfl⟩ := isUnit_of_map_eq hI hM
  exact ⟨⟨g', h⟩, rfl, Subtype.ext (Units.ext hM)⟩

variable (b) in
/-- Block diagonal matrices lift along ideals with square zero. -/
theorem surjective_map {I : Ideal A} (hI : I ^ 2 = ⊥) :
    Function.Surjective (map b (Ideal.Quotient.mk I)) := by
  intro g
  choose c hc using fun p q ↦ Ideal.Quotient.mk_surjective (g.1.1 p q)
  obtain ⟨g', -, hg'⟩ := exists_map_eq hI (M := fun p q ↦ if b p = b q then c p q else 0) (g := g)
    (by
      ext p q
      change Ideal.Quotient.mk I (if b p = b q then c p q else 0) = _
      split_ifs with h
      · exact hc p q
      · rw [map_zero, g.2 p q h]) fun p q h ↦ if_neg h
  exact ⟨g', hg'⟩

variable (A) in
/-- The entry of a block of size one. -/
def entry (p : Fin N) (hp : ∀ q, b q = b p → q = p) : blockSubgroup b A →* Aˣ :=
  MonoidHom.toHomUnits
    { toFun g := g.1.1 p p
      map_one' := one_apply_eq p
      map_mul' g g' := (mul_apply ..).trans <| Finset.sum_eq_single p
        (fun q _ hq ↦ by rw [g.2 p q fun h ↦ hq (hp q h.symm), zero_mul])
        fun h ↦ (h (Finset.mem_univ p)).elim }

theorem bijective_diagonal : Function.Bijective (diagonal (A := A) (id : Fin N → Fin N)) := by
  refine ⟨fun t u h ↦ funext fun p ↦ Units.ext ?_, fun g ↦
    ⟨fun p ↦ entry A p (fun _ ↦ id) g, Subtype.ext (Units.ext (Matrix.ext fun p q ↦ ?_))⟩⟩
  · simpa [diagonal] using congr($(h).1.1 p p)
  · by_cases h : p = q
    · subst h
      exact diagonal_apply_eq _ _
    · exact (diagonal_apply_ne _ h).trans (g.2 p q h).symm

end blockSubgroup

/-- A web of partitions of `N` indices. Every vertex lies between two edges. The indices with the
same value belong to the same block of a partition, and the blocks of an edge are contained in those
of its vertices. -/
structure Web (N : ℕ) where
  /-- The vertices. -/
  Vertex : Type
  /-- The edges. -/
  Edge : Type
  /-- The edge on the left of a vertex. -/
  left : Vertex → Edge
  /-- The edge on the right of a vertex. -/
  right : Vertex → Edge
  /-- The partition of a vertex. -/
  vertex : Vertex → Fin N → Fin N
  /-- The partition of an edge. -/
  edge : Edge → Fin N → Fin N
  vertex_eq_of_left (a : Vertex) (p q : Fin N) :
    edge (left a) p = edge (left a) q → vertex a p = vertex a q
  vertex_eq_of_right (a : Vertex) (p q : Fin N) :
    edge (right a) p = edge (right a) q → vertex a p = vertex a q

namespace Web

variable (W W' : Web N)

section Action

variable (A : Type*) [CommRing A]

/-- The points of the product of the groups of the edges. -/
abbrev EdgeMatrices : Type _ := ∀ x : W.Edge, blockSubgroup (W.edge x) A

/-- The points of the product of the groups of the vertices. -/
abbrev VertexMatrices : Type _ := ∀ a : W.Vertex, blockSubgroup (W.vertex a) A

/-- The matrix of the edge on the left of a vertex, as a matrix of the vertex. -/
def leftMatrix (a : W.Vertex) : W.EdgeMatrices A →* blockSubgroup (W.vertex a) A :=
  (blockSubgroup.inclusion A (W.vertex_eq_of_left a)).comp (Pi.evalMonoidHom _ (W.left a))

/-- The matrix of the edge on the right of a vertex, as a matrix of the vertex. -/
def rightMatrix (a : W.Vertex) : W.EdgeMatrices A →* blockSubgroup (W.vertex a) A :=
  (blockSubgroup.inclusion A (W.vertex_eq_of_right a)).comp (Pi.evalMonoidHom _ (W.right a))

/-- The matrices of the edges act from the left on the vertex on their right, and from the right on
the vertex on their left. -/
abbrev action : MulAction (W.EdgeMatrices A) (W.VertexMatrices A) where
  smul t g a := W.leftMatrix A a t * g a * (W.rightMatrix A a t)⁻¹
  one_smul g := funext fun a ↦ by
    change W.leftMatrix A a 1 * g a * (W.rightMatrix A a 1)⁻¹ = g a
    rw [map_one, map_one, inv_one, one_mul, mul_one]
  mul_smul t u g := funext fun a ↦ by
    change W.leftMatrix A a (t * u) * g a * (W.rightMatrix A a (t * u))⁻¹ =
      W.leftMatrix A a t * (W.leftMatrix A a u * g a * (W.rightMatrix A a u)⁻¹) *
        (W.rightMatrix A a t)⁻¹
    rw [map_mul, map_mul, _root_.mul_inv_rev]
    simp only [mul_assoc]

end Action

variable (k : Type) [CommRing k]

/-- The quotient stack of a web: the product of the groups of the vertices, modulo the product of
the groups of the edges. -/
def stack : QuotientStack k :=
  QuotientStack.mk
    { obj A := .of (W.EdgeMatrices A)
      map f := GrpCat.ofHom (MonoidHom.pi fun x ↦
        (blockSubgroup.map _ f.hom.toRingHom).comp (Pi.evalMonoidHom _ x)) }
    { obj A := W.VertexMatrices A
      map f := ↾fun g a ↦ blockSubgroup.map _ f.hom.toRingHom (g a) }
    (fun A ↦ W.action A)
    (fun {A B} f t x ↦ funext fun a ↦ by
      let u : W.EdgeMatrices A := t
      let y : W.VertexMatrices A := x
      let φ := blockSubgroup.map (W.vertex a) f.hom.toRingHom
      change φ (W.leftMatrix A a u * y a * (W.rightMatrix A a u)⁻¹) = _
      rw [map_mul, map_mul, map_inv]
      rfl)

section Points

variable {k} (A : Type) [CommRing A] [Algebra k A]

/-- The points of the space of a web are families of matrices. -/
def points : (W.stack k).Points A ≃ W.VertexMatrices A := .refl _

/-- The points of the group of a web are families of matrices. -/
def group : (W.stack k).Group A ≃* W.EdgeMatrices A := .refl _

variable {A}

theorem points_smul (t : (W.stack k).Group A) (x : (W.stack k).Points A) (a : W.Vertex) :
    W.points A (t • x) a = W.leftMatrix A a (W.group A t) * W.points A x a *
      (W.rightMatrix A a (W.group A t))⁻¹ := rfl

theorem points_mapPoint {B : Type} [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
    (x : (W.stack k).Points A) (a : W.Vertex) : W.points B (QuotientStack.mapPoint f x) a =
      blockSubgroup.map (W.vertex a) f.toRingHom (W.points A x a) := rfl

theorem group_mapGroup {B : Type} [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
    (t : (W.stack k).Group A) (x : W.Edge) : W.group B (QuotientStack.mapGroup f t) x =
      blockSubgroup.map (W.edge x) f.toRingHom (W.group A t x) := rfl

/-- The matrices of the edges lift along ideals with square zero. -/
theorem surjective_mapGroup {I : Ideal A} (hI : I ^ 2 = ⊥) :
    Function.Surjective (QuotientStack.mapGroup (S := W.stack k) (Ideal.Quotient.mkₐ k I)) := by
  intro g
  choose t ht using fun x ↦ blockSubgroup.surjective_map (W.edge x) hI (W.group _ g x)
  exact ⟨(W.group A).symm t, (W.group _).injective (funext ht)⟩

end Points

/-- A map from a web to a web with coarser partitions, in which fewer vertices may have a common
edge. -/
structure Hom where
  /-- The vertices of the target come from those of the source. -/
  vertex : W'.Vertex → W.Vertex
  /-- The edges of the target come from those of the source. -/
  edge : W'.Edge → W.Edge
  left_vertex (a : W'.Vertex) : W.left (vertex a) = edge (W'.left a)
  right_vertex (a : W'.Vertex) : W.right (vertex a) = edge (W'.right a)
  vertex_eq (a : W'.Vertex) (p q : Fin N) :
    W.vertex (vertex a) p = W.vertex (vertex a) q → W'.vertex a p = W'.vertex a q
  edge_eq (x : W'.Edge) (p q : Fin N) :
    W.edge (edge x) p = W.edge (edge x) q → W'.edge x p = W'.edge x q

variable {W W'}

namespace Hom

variable (f : W.Hom W')

section

variable (A : Type*) [CommRing A]

/-- The map of the products of the groups of the edges. -/
def onEdges : W.EdgeMatrices A →* W'.EdgeMatrices A :=
  MonoidHom.pi fun x ↦
    (blockSubgroup.inclusion A (f.edge_eq x)).comp (Pi.evalMonoidHom _ (f.edge x))

variable {A}

theorem inclusion_leftMatrix (a : W'.Vertex) (t : W.EdgeMatrices A) :
    blockSubgroup.inclusion A (f.vertex_eq a) (W.leftMatrix A (f.vertex a) t) =
      W'.leftMatrix A a (f.onEdges A t) :=
  Subtype.ext congr((t $(f.left_vertex a)).1)

theorem inclusion_rightMatrix (a : W'.Vertex) (t : W.EdgeMatrices A) :
    blockSubgroup.inclusion A (f.vertex_eq a) (W.rightMatrix A (f.vertex a) t) =
      W'.rightMatrix A a (f.onEdges A t) :=
  Subtype.ext congr((t $(f.right_vertex a)).1)

end

/-- The map of quotient stacks that a map of webs gives. -/
def map : QuotientStack.Map (W.stack k) (W'.stack k) where
  onGroup A _ _ := (W'.group A).symm.toMonoidHom.comp ((f.onEdges A).comp (W.group A).toMonoidHom)
  onPoints {A} _ _ x := (W'.points A).symm fun a ↦
    blockSubgroup.inclusion A (f.vertex_eq a) (W.points A x (f.vertex a))
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint _ _ := rfl
  onPoints_smul {A} _ _ t x := (W'.points A).injective <| funext fun a ↦ by
    rw [points_smul, Equiv.apply_symm_apply, Equiv.apply_symm_apply, points_smul, map_mul, map_mul,
      map_inv, inclusion_leftMatrix, inclusion_rightMatrix]
    rfl

/-- A map of webs gives a smooth map, if it only changes the edges and leaves out vertices. -/
theorem isSmooth_map (h : Function.Injective f.vertex) (h' : ∀ a p q,
    W'.vertex a p = W'.vertex a q → W.vertex (f.vertex a) p = W.vertex (f.vertex a) q) :
    (f.map k).IsSmooth := by
  classical
  refine QuotientStack.Map.IsSmooth.of_exists_lift (fun A _ _ I hI x y hxy ↦ ?_)
    fun A _ _ I ↦ W'.surjective_mapGroup
  have hxy' (a) : (W.points _ x (f.vertex a)).1 =
    (blockSubgroup.map _ (Ideal.Quotient.mk I) (W'.points A y a)).1 := congr(($hxy a).1)
  choose z hz using fun a ↦ blockSubgroup.surjective_map (W.vertex a) hI (W.points _ x a)
  have key (b : W.Vertex) : ∃ z' : blockSubgroup (W.vertex b) A,
      blockSubgroup.map _ (Ideal.Quotient.mk I) z' = W.points _ x b ∧
        ∀ a, f.vertex a = b → z'.1 = (W'.points A y a).1 := by
    by_cases hb : ∃ a, f.vertex a = b
    · obtain ⟨a, rfl⟩ := hb
      refine ⟨⟨(W'.points A y a).1, fun p q hpq ↦ (W'.points A y a).2 p q fun hv ↦
        hpq (h' _ p q hv)⟩, Subtype.ext (hxy' a).symm, fun a' ha ↦ by rw [h ha]⟩
    · exact ⟨z b, hz b, fun a ha ↦ (hb ⟨a, ha⟩).elim⟩
  choose z' hz' hz'' using key
  exact ⟨(W.points A).symm z', (W.points _).injective (funext hz'),
    (W'.points A).injective (funext fun a ↦ Subtype.ext (hz'' _ a rfl))⟩

end Hom

/-- The character of a strand of colour one: a block of size one of the partition of an edge. -/
def strandCharacter (x : W.Edge) (p : Fin N) (hp : ∀ q, W.edge x q = W.edge x p → q = p) :
    QuotientStack.Character (W.stack k) where
  value A _ _ := (blockSubgroup.entry A p hp).comp ((Pi.evalMonoidHom _ x).comp
    (W.group A).toMonoidHom)
  map_value _ _ := Units.ext rfl

end Web

/-! ### The quotient stack of a closed braid -/

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) (k : Type) [CommRing k]

/-- The web of a closed braid: all strands have the colour one. -/
def braidWeb : Web n where
  Vertex := Fin (w.length + 1)
  Edge := Fin (w.length + 1)
  left := id
  right := (· + 1)
  vertex := levelBlocks w
  edge _ := id
  vertex_eq_of_left a _ _ := congrArg (levelBlocks w a)
  vertex_eq_of_right a _ _ := congrArg (levelBlocks w a)

/-- The map from the quotient stack of a closed braid to that of its web. -/
def braidWebMap : QuotientStack.Map (braidStack w k) ((braidWeb w).stack k) where
  onGroup A _ _ := ((braidWeb w).group A).symm.toMonoidHom.comp <|
    MonoidHom.pi fun x ↦ (blockSubgroup.diagonal id).comp
      (MonoidHom.pi fun q ↦ Pi.evalMonoidHom (fun _ : Fin (w.length + 1) × Fin n ↦ Aˣ) (x, q))
  onPoints {A} _ _ x := ((braidWeb w).points A).symm x
  onGroup_mapGroup f _ := funext fun _ ↦ (blockSubgroup.map_diagonal id f.toRingHom _).symm
  onPoints_mapPoint _ _ := rfl
  onPoints_smul _ _ := rfl

/-- The quotient stack of a closed braid is that of its web. -/
theorem isEquivalence_braidWebMap : (braidWebMap w k).IsEquivalence := by
  refine .of_bijective (fun A _ _ ↦ Function.bijective_id) fun A _ _ ↦ ⟨fun t u h ↦ ?_, fun t ↦ ?_⟩
  · exact funext fun p ↦ congrFun (blockSubgroup.bijective_diagonal.1 (congrFun h p.1)) p.2
  · choose u hu using fun x ↦ (blockSubgroup.bijective_diagonal (A := A)).2
      ((braidWeb w).group A t x)
    exact ⟨fun p ↦ u p.1 p.2, funext hu⟩

end WebsterWilliamson
