import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.Elimination
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.SplitWeb
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.AffineBundle
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenInclusion

/-!
# Pivots of webs

Let an index be a strand of colour one on both sides of a vertex of a web. Then its diagonal entry
in the matrix of the vertex is a semi-invariant function. Where it is invertible, the other entries
of its row and its column can be eliminated. The result is a point of the web in which the index is
also split off the vertex.

## Main definitions

* `WebsterWilliamson.Web.Pivot W`: an index that is a strand of colour one on both sides of a
  vertex.
* `WebsterWilliamson.Web.Pivot.entry`: its diagonal entry.
* `WebsterWilliamson.Web.Pivot.cell`: the open substack where the entry is invertible.
* `WebsterWilliamson.Web.Pivot.web`: the web in which the index is split off the vertex.
* `WebsterWilliamson.Web.Pivot.elimination`: the map between them.

## Main results

* `WebsterWilliamson.Web.Pivot.isAffineBundle_elimination`: the eliminated entries are coordinates
  of the fibres.
-/

open Matrix
open scoped Ring

noncomputable section

namespace WebsterWilliamson

open QuotientStack

variable {N : ℕ}

/-- After the elimination, an index is split off its block. -/
theorem eliminate_eq_zero {A : Type*} [CommRing A] {g : GL (Fin N) A} {q : Fin N}
    (hq : IsUnit (g.1 q q)) {b : Fin N → Fin N} (hg : g ∈ blockSubgroup b A) {i j : Fin N}
    (h : ¬ (i = j ∨ i ≠ q ∧ j ≠ q ∧ b i = b j)) : eliminate g.1 q i j = 0 := by
  rw [not_or] at h
  rw [eliminate_apply, single_apply, if_neg fun h' ↦ h.1 (h'.1.symm.trans h'.2), add_zero]
  obtain rfl | hi := eq_or_ne i q
  · rw [Ring.mul_inverse_cancel _ hq, one_mul, sub_self]
  obtain rfl | hj := eq_or_ne j q
  · rw [mul_assoc, Ring.inverse_mul_cancel _ hq, mul_one, sub_self]
  have hij : b i ≠ b j := fun h' ↦ h.2 ⟨hi, hj, h'⟩
  rw [hg i j hij, zero_sub, neg_eq_zero]
  by_cases hiq : b i = b q
  · rw [hg q j fun h' ↦ hij (hiq.trans h'), mul_zero]
  · rw [hg i q hiq, zero_mul, zero_mul]

namespace Web

variable (W : Web N)

/-- An index that is a strand of colour one on both sides of a vertex. -/
structure Pivot where
  /-- The vertex. -/
  vertex : W.Vertex
  /-- The index. -/
  index : Fin N
  eq_of_left (i : Fin N) : W.edge (W.left vertex) i = W.edge (W.left vertex) index → i = index
  eq_of_right (i : Fin N) : W.edge (W.right vertex) i = W.edge (W.right vertex) index → i = index

namespace Pivot

variable {W} (p : W.Pivot)

section

variable {A : Type*} [CommRing A] (t : W.EdgeMatrices A)

theorem leftMatrix_eq_zero (i : Fin N) (hi : i ≠ p.index) :
    (W.leftMatrix A p.vertex t).1.1 i p.index = 0 ∧
      (W.leftMatrix A p.vertex t).1.1 p.index i = 0 :=
  ⟨(t _).2 _ _ fun h ↦ hi (p.eq_of_left i h), (t _).2 _ _ fun h ↦ hi (p.eq_of_left i h.symm)⟩

theorem rightMatrix_eq_zero (i : Fin N) (hi : i ≠ p.index) :
    (W.rightMatrix A p.vertex t)⁻¹.1.1 i p.index = 0 ∧
      (W.rightMatrix A p.vertex t)⁻¹.1.1 p.index i = 0 :=
  ⟨(t _)⁻¹.2 _ _ fun h ↦ hi (p.eq_of_right i h), (t _)⁻¹.2 _ _ fun h ↦ hi (p.eq_of_right i h.symm)⟩

theorem isUnit_leftMatrix : IsUnit ((W.leftMatrix A p.vertex t).1.1 p.index p.index) :=
  (blockSubgroup.entry A p.index p.eq_of_left (t _)).isUnit

theorem isUnit_rightMatrix : IsUnit ((W.rightMatrix A p.vertex t)⁻¹.1.1 p.index p.index) :=
  (blockSubgroup.entry A p.index p.eq_of_right (t _)⁻¹).isUnit

end

variable (k : Type) [CommRing k]

/-- The diagonal entry of the index in the matrix of the vertex, a semi-invariant function. -/
def entry : SemiInvariant (W.stack k) :=
  ⟨fun A _ _ x ↦ (W.points A x p.vertex).1.1 p.index p.index, fun _ _ _ _ _ _ _ _ ↦ rfl,
    fun A _ _ t x ↦ by
      let t' := W.group A t
      have h : (W.points A (t • x) p.vertex).1.1 p.index p.index =
          (W.leftMatrix A p.vertex t').1.1 p.index p.index *
            (W.points A x p.vertex).1.1 p.index p.index *
              (W.rightMatrix A p.vertex t')⁻¹.1.1 p.index p.index :=
        mul_mul_apply_of_eq_zero _ _ (fun i hi ↦ (p.leftMatrix_eq_zero t' i hi).2)
          fun i hi ↦ (p.rightMatrix_eq_zero t' i hi).1
      refine .trans (.of_eq (h.trans (mul_right_comm ..))) ?_
      exact associated_unit_mul_left _ _ ((p.isUnit_leftMatrix t').mul (p.isUnit_rightMatrix t'))⟩

/-- The open substack where the diagonal entry of the index is invertible. -/
abbrev cell : QuotientStack k :=
  Weil.openSubstack (p.entry k).openPart

open scoped Classical in
/-- The partitions of the vertices after the index is split off. -/
def blocks : W.Vertex → Fin N → Fin N :=
  Function.update W.vertex p.vertex (splitBlocks (W.vertex p.vertex) p.index)

theorem blocks_vertex_eq_iff {i j : Fin N} : p.blocks p.vertex i = p.blocks p.vertex j ↔
    i = j ∨ i ≠ p.index ∧ j ≠ p.index ∧ W.vertex p.vertex i = W.vertex p.vertex j := by
  classical
  rw [blocks, Function.update_self, splitBlocks_eq_iff]

theorem blocks_of_ne {a : W.Vertex} (ha : a ≠ p.vertex) : p.blocks a = W.vertex a := by
  classical
  rw [blocks, Function.update_of_ne ha]

theorem blocks_eq_of_eq {a : W.Vertex} {b : Fin N → Fin N} (h : ∀ i j, b i = b j →
    W.vertex a i = W.vertex a j) (h' : a = p.vertex → ∀ i, b i = b p.index → i = p.index)
    {i j : Fin N} (hij : b i = b j) : p.blocks a i = p.blocks a j := by
  obtain rfl | ha := eq_or_ne a p.vertex
  · rw [blocks_vertex_eq_iff, or_iff_not_imp_left]
    intro hne
    refine ⟨?_, ?_, h i j hij⟩
    · rintro rfl
      exact hne (h' rfl j hij.symm).symm
    · rintro rfl
      exact hne (h' rfl i hij)
  · rw [p.blocks_of_ne ha, h i j hij]

/-- The web in which the index is also split off the vertex. -/
def web : Web N where
  Vertex := W.Vertex
  Edge := W.Edge
  left := W.left
  right := W.right
  vertex := p.blocks
  edge := W.edge
  vertex_eq_of_left a _ _ := p.blocks_eq_of_eq (W.vertex_eq_of_left a) fun h ↦ h ▸ p.eq_of_left
  vertex_eq_of_right a _ _ := p.blocks_eq_of_eq (W.vertex_eq_of_right a) fun h ↦ h ▸ p.eq_of_right

section

variable {k} {A : Type} [CommRing A] [Algebra k A] (x : (p.cell k).Points A)

open scoped Classical in
/-- The matrices of the vertices after the elimination. -/
def eliminated : W.Vertex → GL (Fin N) A :=
  Function.update (fun a ↦ (W.points A x.1 a).1) p.vertex
    ((isUnit_eliminate_iff x.2).2 (W.points A x.1 p.vertex).1.isUnit).unit

theorem eliminated_vertex :
    (p.eliminated x p.vertex).1 = eliminate (W.points A x.1 p.vertex).1.1 p.index := by
  classical
  rw [eliminated, Function.update_self, IsUnit.unit_spec]

theorem eliminated_of_ne {a : W.Vertex} (ha : a ≠ p.vertex) :
    p.eliminated x a = (W.points A x.1 a).1 := by
  classical
  rw [eliminated, Function.update_of_ne ha]

theorem eliminated_mem (a : W.Vertex) : p.eliminated x a ∈ blockSubgroup (p.blocks a) A := by
  intro i j hij
  obtain rfl | ha := eq_or_ne a p.vertex
  · rw [eliminated_vertex]
    refine eliminate_eq_zero x.2 (W.points A x.1 p.vertex).2 fun h ↦ hij ?_
    exact p.blocks_vertex_eq_iff.2 h
  · rw [p.eliminated_of_ne x ha]
    exact (W.points A x.1 a).2 i j fun h ↦ hij ((p.blocks_of_ne ha).symm ▸ h)

end

/-- The elimination of the other entries of the row and the column of the index. -/
def elimination : Map (p.cell k) (p.web.stack k) where
  onGroup A _ _ := .id _
  onPoints {A} _ _ x := (p.web.points A).symm fun a ↦ ⟨p.eliminated x a, p.eliminated_mem x a⟩
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint {A B} _ _ _ _ f x := (p.web.points B).injective <| funext fun a ↦
    Subtype.ext <| Units.ext <| by
      obtain rfl | ha := eq_or_ne a p.vertex
      · exact (p.eliminated_vertex _).trans ((map_eliminate x.2 f.toRingHom).symm.trans
          (congrArg (·.map f.toRingHom) (p.eliminated_vertex x).symm))
      · exact (congrArg Units.val (p.eliminated_of_ne _ ha)).trans
          (congrArg (fun g : GL (Fin N) A ↦ g.1.map f.toRingHom) (p.eliminated_of_ne x ha).symm)
  onPoints_smul {A} _ _ t x := (p.web.points A).injective <| funext fun a ↦
    Subtype.ext <| Units.ext <| by
      obtain rfl | ha := eq_or_ne a p.vertex
      · refine (p.eliminated_vertex _).trans (.trans ?_ (congrArg (_ * · * _)
          (p.eliminated_vertex x).symm))
        exact eliminate_mul_mul x.2 (p.leftMatrix_eq_zero _) (p.rightMatrix_eq_zero _)
          (p.isUnit_leftMatrix _) (p.isUnit_rightMatrix _)
      · exact (congrArg Units.val (p.eliminated_of_ne _ ha)).trans
          (congrArg (fun g : GL (Fin N) A ↦ _ * g.1 * _) (p.eliminated_of_ne x ha).symm)

/-- The other indices of the block of the index at the vertex. -/
abbrev Rest : Type :=
  {i : Fin N // i ≠ p.index ∧ W.vertex p.vertex i = W.vertex p.vertex p.index}

section

variable {A : Type} [CommRing A]

/-- The entries of a row or a column of the block, divided by the diagonal entry of the index. -/
def extend (v : p.Rest → A) (i : Fin N) : A :=
  if h : i ≠ p.index ∧ W.vertex p.vertex i = W.vertex p.vertex p.index then v ⟨i, h⟩
  else Pi.single (M := fun _ ↦ A) p.index 1 i

theorem extend_index (v : p.Rest → A) : p.extend v p.index = 1 := by
  rw [extend, dif_neg fun h ↦ h.1 rfl, Pi.single_eq_same]

theorem extend_eq_zero (v : p.Rest → A) {i : Fin N}
    (hi : W.vertex p.vertex i ≠ W.vertex p.vertex p.index) : p.extend v i = 0 := by
  rw [extend, dif_neg fun h ↦ hi h.2, Pi.single_eq_of_ne]
  rintro rfl
  exact hi rfl

theorem extend_eq {t : Fin N → A} (ht : t p.index = 1)
    (ht' : ∀ i, W.vertex p.vertex i ≠ W.vertex p.vertex p.index → t i = 0) :
    (p.extend fun i ↦ t i) = t := by
  funext i
  rw [extend]
  split_ifs with h
  · rfl
  · obtain rfl | hi := eq_or_ne i p.index
    · rw [ht, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hi, ht' i fun h' ↦ h ⟨hi, h'⟩]

theorem comp_extend {B : Type} [CommRing B] (f : A →+* B) (v : p.Rest → A) :
    f ∘ p.extend v = p.extend (f ∘ v) := by
  funext i
  rw [Function.comp_apply, extend, extend]
  split_ifs
  · rfl
  · exact (Pi.apply_single (fun _ ↦ f) (fun _ ↦ map_zero f) _ _ _).trans (by rw [map_one])

end

section

variable {k} {A : Type} [CommRing A] [Algebra k A] (y : (p.web.stack k).Points A)
  (v : p.Rest ⊕ p.Rest → A)

theorem apply_eq_zero (i : Fin N) (hi : i ≠ p.index) :
    (p.web.points A y p.vertex).1.1 i p.index = 0 ∧
      (p.web.points A y p.vertex).1.1 p.index i = 0 :=
  ⟨(p.web.points A y p.vertex).2 _ _ fun h ↦ (p.blocks_vertex_eq_iff.1 h).elim hi fun h ↦ h.2.1 rfl,
    (p.web.points A y p.vertex).2 _ _ fun h ↦ (p.blocks_vertex_eq_iff.1 h).elim (hi ·.symm)
      fun h ↦ h.1 rfl⟩

theorem isUnit_apply : IsUnit ((p.web.points A y p.vertex).1.1 p.index p.index) :=
  (blockSubgroup.entry A p.index (fun _ h ↦ (p.blocks_vertex_eq_iff.1 h).resolve_right
    fun h ↦ h.2.1 rfl) (p.web.points A y p.vertex)).isUnit

/-- The matrix of the vertex with given entries in the row and the column of the index. -/
def filledMatrix : Matrix (Fin N) (Fin N) A :=
  insertEntries (p.web.points A y p.vertex).1.1 p.index (p.extend (v ∘ .inl)) (p.extend (v ∘ .inr))

theorem filledMatrix_index :
    p.filledMatrix y v p.index p.index = (p.web.points A y p.vertex).1.1 p.index p.index :=
  insertEntries_apply_same (p.apply_eq_zero y) (p.extend_index _) (p.extend_index _)

theorem eliminate_filledMatrix :
    eliminate (p.filledMatrix y v) p.index = (p.web.points A y p.vertex).1.1 :=
  eliminate_insertEntries (p.apply_eq_zero y) (p.extend_index _) (p.extend_index _)
    (p.isUnit_apply y)

theorem isUnit_filledMatrix : IsUnit (p.filledMatrix y v) := by
  rw [← isUnit_eliminate_iff (q := p.index), eliminate_filledMatrix]
  · exact (p.web.points A y p.vertex).1.isUnit
  · rw [filledMatrix_index]
    exact p.isUnit_apply y

open scoped Classical in
/-- The point of the web with given entries in the row and the column of the index. -/
def filled : W.Vertex → GL (Fin N) A :=
  Function.update (fun a ↦ (p.web.points A y a).1) p.vertex (p.isUnit_filledMatrix y v).unit

theorem filled_vertex : (p.filled y v p.vertex).1 = p.filledMatrix y v := by
  classical
  rw [filled, Function.update_self, IsUnit.unit_spec]

theorem filled_of_ne {a : W.Vertex} (ha : a ≠ p.vertex) :
    p.filled y v a = (p.web.points A y a).1 := by
  classical
  rw [filled, Function.update_of_ne ha]

theorem filled_mem (a : W.Vertex) : p.filled y v a ∈ blockSubgroup (W.vertex a) A := by
  intro i j hij
  obtain rfl | ha := eq_or_ne a p.vertex
  · rw [filled_vertex, filledMatrix, insertEntries_apply,
      (p.web.points A y p.vertex).2 i j fun h ↦ hij ((p.blocks_vertex_eq_iff.1 h).elim
        (fun h ↦ congrArg _ h) fun h ↦ h.2.2), single_apply, if_neg fun h' ↦
          hij (congrArg _ (h'.1.symm.trans h'.2)), sub_zero, zero_add]
    by_cases hi : W.vertex p.vertex i = W.vertex p.vertex p.index
    · rw [p.extend_eq_zero (v ∘ .inr) fun hj ↦ hij (hi.trans hj.symm), mul_zero, mul_zero]
    · rw [p.extend_eq_zero _ hi, zero_mul]
  · rw [p.filled_of_ne y v ha]
    exact (p.web.points A y a).2 i j fun h ↦ hij (p.blocks_of_ne ha ▸ h)

/-- The point of the open substack with given entries in the row and the column of the index. -/
def fill : (p.cell k).Points A :=
  ⟨(W.points A).symm fun a ↦ ⟨p.filled y v a, p.filled_mem y v a⟩, by
    change IsUnit ((p.filled y v p.vertex).1 p.index p.index)
    rw [filled_vertex, filledMatrix_index]
    exact p.isUnit_apply y⟩

theorem elimination_fill : (p.elimination k).onPoints (p.fill y v) = y := by
  refine (p.web.points A).injective <| funext fun a ↦ Subtype.ext <| Units.ext ?_
  obtain rfl | ha := eq_or_ne a p.vertex
  · refine (p.eliminated_vertex _).trans ?_
    change eliminate (p.filled y v p.vertex).1 p.index = _
    rw [filled_vertex, eliminate_filledMatrix]
  · exact congrArg Units.val ((p.eliminated_of_ne _ ha).trans (p.filled_of_ne y v ha))

end

section

variable {k} {A : Type} [CommRing A] [Algebra k A] {y : (p.web.stack k).Points A}

theorem mapPoint_fill {B : Type} [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
    (v : p.Rest ⊕ p.Rest → A) : mapPoint f (p.fill y v) = p.fill (mapPoint f y) (f ∘ v) := by
  refine Subtype.ext ((W.points B).injective <| funext fun a ↦ Subtype.ext <| Units.ext ?_)
  change (p.filled y v a).1.map f.toRingHom = (p.filled (mapPoint f y) (f ∘ v) a).1
  obtain rfl | ha := eq_or_ne a p.vertex
  · rw [filled_vertex, filled_vertex, filledMatrix, map_insertEntries]
    exact congrArg₂ _ (p.comp_extend f.toRingHom _) (p.comp_extend f.toRingHom _)
  · rw [p.filled_of_ne y v ha, p.filled_of_ne _ _ ha]
    rfl

/-- The entries in the row and the column of the index, divided by the diagonal entry. -/
def entries (x : (p.cell k).Points A) : p.Rest ⊕ p.Rest → A :=
  let g := (W.points A x.1 p.vertex).1.1
  Sum.elim (fun i ↦ g i p.index * (g p.index p.index)⁻¹ʳ)
    fun i ↦ (g p.index p.index)⁻¹ʳ * g p.index i

theorem fill_entries (x : (p.cell k).Points A) :
    p.fill ((p.elimination k).onPoints x) (p.entries x) = x := by
  refine Subtype.ext ((W.points A).injective <| funext fun a ↦ Subtype.ext <| Units.ext ?_)
  change (p.filled _ _ a).1 = _
  obtain rfl | ha := eq_or_ne a p.vertex
  · let g := W.points A x.1 p.vertex
    have h₀ {i} (hi : W.vertex p.vertex i ≠ W.vertex p.vertex p.index) :
      g.1.1 i p.index = 0 ∧ g.1.1 p.index i = 0 := ⟨g.2 _ _ hi, g.2 _ _ hi.symm⟩
    let l (i : Fin N) : A := g.1.1 i p.index * (g.1.1 p.index p.index)⁻¹ʳ
    let r (i : Fin N) : A := (g.1.1 p.index p.index)⁻¹ʳ * g.1.1 p.index i
    have hl : p.extend (p.entries x ∘ .inl) = l :=
      p.extend_eq (t := l) (Ring.mul_inverse_cancel _ x.2) fun i hi ↦
        (congrArg (· * _) (h₀ hi).1).trans (zero_mul _)
    have hr : p.extend (p.entries x ∘ .inr) = r :=
      p.extend_eq (t := r) (Ring.inverse_mul_cancel _ x.2) fun i hi ↦
        (congrArg (_ * ·) (h₀ hi).2).trans (mul_zero _)
    rw [filled_vertex, filledMatrix, hl, hr]
    refine .trans ?_ (insertEntries_eliminate g.1.1 p.index x.2)
    exact congrArg (insertEntries · _ _ _) (p.eliminated_vertex x)
  · exact congrArg Units.val ((p.filled_of_ne _ _ ha).trans (p.eliminated_of_ne _ ha))

theorem entries_fill (v : p.Rest ⊕ p.Rest → A) : p.entries (p.fill y v) = v := by
  have h : (W.points A (p.fill y v).1 p.vertex).1.1 = p.filledMatrix y v := p.filled_vertex y v
  have hu := p.isUnit_apply y
  funext i
  rw [entries, h]
  obtain i | i := i
  · rw [Sum.elim_inl, filledMatrix_index, filledMatrix,
      insertEntries_apply_col (p.apply_eq_zero y) (p.extend_index _), mul_assoc,
      Ring.mul_inverse_cancel _ hu, mul_one, extend, dif_pos i.2]
    rfl
  · rw [Sum.elim_inr, filledMatrix_index, filledMatrix,
      insertEntries_apply_row (p.apply_eq_zero y) (p.extend_index _), ← mul_assoc,
      Ring.inverse_mul_cancel _ hu, one_mul, extend, dif_pos i.2]
    rfl

end

/-- The elimination is an affine bundle. -/
theorem isAffineBundle_elimination : (p.elimination k).IsAffineBundle (p.Rest ⊕ p.Rest) :=
  fun A _ _ y ↦ ⟨_, _, .of_bijective (x := fun f v ↦ p.fill (mapPoint f y) v)
    (fun _ _ _ ↦ Function.bijective_id)
    (fun g f v ↦ (p.mapPoint_fill g v).trans (by rw [mapPoint_comp]))
    (fun _ _ ↦ p.elimination_fill _ _)
    fun f x' hx' ↦ ⟨p.entries x', hx' ▸ p.fill_entries x', fun v hv ↦ by
      rw [← hv, entries_fill]⟩⟩

end Pivot

end Web

end WebsterWilliamson
