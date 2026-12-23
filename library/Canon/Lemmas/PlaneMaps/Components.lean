/-
The edges of a drawing as components of its picture.
-/
import Canon.Lemmas.PlaneMaps.Parts
import Canon.Lemmas.PlaneMaps.Rename
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.PathConnected

/-!
# Edges as components of a picture

Names that are constant on the connected parts of a picture less its vertices are names for the
edges of the drawing.

## Main definitions and results

* `CategoryTheory.PivotalCategoryB.exists_hasNames_of_picture`: these names.
-/

open CategoryTheory MonoidalCategory StringDiagram Set

universe w t v u z

namespace CategoryTheory.PivotalCategoryB

/-- A layer lies between its heights. -/
theorem im_of_mem_layerPicture {h p m n a b : ℕ} {x : ℂ} (hx : x ∈ layerPicture h p m n a b) :
    h ≤ x.im ∧ x.im ≤ h + 1 := by
  rcases hx with (rfl | hx) | hx
  · exact ⟨by simp, by simp only; linarith⟩
  · obtain ⟨i, -, hx⟩ := mem_iUnion₂.1 hx
    obtain ⟨t, ht, rfl⟩ := mem_lower_iff.1 hx
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · obtain ⟨i, -, hx⟩ := mem_iUnion₂.1 hx
    obtain ⟨t, ht, rfl⟩ := mem_upper_iff.1 hx
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C} {X : Type w} {K : X → SignedCoupon obj} {E : Type z}

/-- The picture ends at the last row. -/
theorem im_le_of_mem_picture {a : Drawings K} : ∀ {b : Drawings K} (d : a ⟶ b) {x : ℂ},
    x ∈ picture K d → x.im ≤ d.length
  | _, .nil, _, hx => absurd hx (Set.notMem_empty _)
  | _, .cons d l, x, hx => by
    rcases hx with hx | hx
    · exact (im_le_of_mem_picture d hx).trans (Nat.cast_le.2 (Nat.le_succ _))
    · exact (im_of_mem_layerPicture hx).2.trans (Nat.cast_succ d.length).symm.le

/-- Names are constant along the connected parts of a picture less its vertices. -/
def IsConstantName (name : ℂ → E) {a b : Drawings K} (d : a ⟶ b) : Prop :=
  ∀ S ⊆ picture K d \ vertexPoints K d, _root_.IsPreconnected S → ∀ x ∈ S, ∀ y ∈ S, name x = name y

section Layer

variable {a b c p q : List (L × Bool)} {d : drawingRow K a ⟶ drawingRow K b}
  {x : DrawingPiece obj X} {ha : p ++ (pieceDom K x ++ q) = b} {hb : p ++ (pieceCod K x ++ q) = c}

variable (d) in
/-- The vertices of a drawing with one layer more. -/
theorem vertexPoints_comp_layer : vertexPoints K (d ≫ drawingLayer K p x q b c ha hb) =
    vertexPoints K d ∪ {y | x.isLeft ∧ y = ⟨p.length, d.length + 1 / 2⟩} :=
  rfl

/-- Names that are constant on the edges of a drawing are so below its last layer. -/
theorem IsConstantName.of_comp {name : ℂ → E}
    (H : IsConstantName name (d ≫ drawingLayer K p x q b c ha hb)) : IsConstantName name d := by
  intro S hS
  refine H S fun y hy => ?_
  obtain ⟨h1, h2⟩ := hS hy
  refine ⟨.inl h1, ?_⟩
  rw [vertexPoints_comp_layer]
  rintro (h3 | ⟨-, rfl⟩)
  · exact h2 h3
  · have := im_le_of_mem_picture d h1
    simp only at this
    linarith

/-- A half strand of the last layer has no vertex, if it does not lead to one. -/
theorem subset_of_mid {S : Set ℂ}
    (hS : S ⊆ layerPicture d.length p.length (pieceDom K x).length (pieceCod K x).length b.length
      c.length)
    (hi : ∀ y ∈ S, x.isLeft → y ≠ ⟨p.length, d.length + 1 / 2⟩) :
    S ⊆ picture K (d ≫ drawingLayer K p x q b c ha hb) \
      vertexPoints K (d ≫ drawingLayer K p x q b c ha hb) := by
  intro y hy
  refine ⟨.inr (hS hy), ?_⟩
  rw [vertexPoints_comp_layer]
  rintro (h3 | ⟨h3, rfl⟩)
  · obtain ⟨k, hk, h4⟩ := exists_im_of_mem_vertexPoints d h3
    have h5 := (im_of_mem_layerPicture (hS hy)).1
    have h6 : (k : ℝ) + 1 ≤ d.length := by exact_mod_cast hk
    linarith
  · exact hi _ hy h3 rfl

/-- `S` is half a strand of the last layer, between the point `y` of a row and the point `o` half
way. -/
def IsHalfStrand (d : drawingRow K a ⟶ drawingRow K b) (x : DrawingPiece obj X)
    (p c : List (L × Bool)) (o y : ℂ) (S : Set ℂ) : Prop :=
  S ⊆ layerPicture d.length p.length (pieceDom K x).length (pieceCod K x).length b.length c.length ∧
    _root_.IsPreconnected S ∧ o ∈ S ∧ y ∈ S ∧ ∀ z ∈ S, z.im = d.length + 1 / 2 → z = o

/-- The lower half of a strand. -/
theorem exists_isHalfStrand_lower {i : ℕ} (hi : i < b.length) :
    ∃ S, IsHalfStrand d x p c ⟨midPlace p.length (pieceDom K x).length i, d.length + 1 / 2⟩
      ⟨i, d.length⟩ S := by
  refine ⟨segment ℝ _ _, fun y hy => .inl (.inr (mem_biUnion hi hy)),
    (convex_segment _ _).isPreconnected, right_mem_segment _ _ _, left_mem_segment _ _ _, ?_⟩
  intro z hz hz'
  obtain ⟨t, ht, rfl⟩ := mem_lower_iff.1 hz
  have : t = 1 := by
    simp only at hz'
    linarith
  subst this
  exact Complex.ext (by simp) (by simp)

/-- The upper half of a strand. -/
theorem exists_isHalfStrand_upper {i : ℕ} (hi : i < c.length) :
    ∃ S, IsHalfStrand d x p c ⟨midPlace p.length (pieceCod K x).length i, d.length + 1 / 2⟩
      ⟨i, d.length + 1⟩ S := by
  refine ⟨segment ℝ _ _, fun y hy => .inr (mem_biUnion hi hy),
    (convex_segment _ _).isPreconnected, left_mem_segment _ _ _, right_mem_segment _ _ _, ?_⟩
  intro z hz hz'
  obtain ⟨t, ht, rfl⟩ := mem_upper_iff.1 hz
  have : t = 1 := by
    simp only at hz'
    linarith
  subst this
  refine Complex.ext (by simp) ?_
  simp only
  ring

/-- Two half strands that meet half way, at no vertex, have the same name. -/
theorem IsConstantName.eq_of_isHalfStrand {name : ℂ → E}
    (H : IsConstantName name (d ≫ drawingLayer K p x q b c ha hb)) {o o' y y' : ℂ} {S S' : Set ℂ}
    (hS : IsHalfStrand d x p c o y S) (hS' : IsHalfStrand d x p c o' y' S') (ho : o = o')
    (hx : x.isLeft → o ≠ ⟨p.length, d.length + 1 / 2⟩) : name y = name y' := by
  subst ho
  obtain ⟨h1, h2, h3, h4, h5⟩ := hS
  obtain ⟨h1', h2', h3', h4', h5'⟩ := hS'
  refine H (S ∪ S') (subset_of_mid (union_subset h1 h1') ?_) (h2.union o h3 h3' h2') y (.inl h4) y'
    (.inr h4')
  rintro z (hz | hz) hl rfl
  · exact hx hl (h5 _ hz rfl).symm
  · exact hx hl (h5' _ hz rfl).symm

end Layer

/-- The ends of a row with the names of their points at the height `h`. -/
def rowWithNames (name : ℂ → E) (h : ℝ) (k : ℕ) (b : List (L × Bool)) : List ((L × Bool) × E) :=
  b.mapIdx fun i x => (x, name ⟨k + i, h⟩)

/-- The named ends of two rows side by side. -/
theorem rowWithNames_append (name : ℂ → E) (h : ℝ) (k : ℕ) (b c : List (L × Bool)) :
    rowWithNames name h k (b ++ c) =
      rowWithNames name h k b ++ rowWithNames name h (k + b.length) c := by
  simp only [rowWithNames, List.mapIdx_append]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [add_comm, add_left_comm]

/-- The named ends of a row at a piece. -/
theorem rowWithNames_split (name : ℂ → E) (h : ℝ) {p m q b : List (L × Bool)}
    (hb : p ++ (m ++ q) = b) : rowWithNames name h 0 b = rowWithNames name h 0 p ++
      (rowWithNames name h p.length m ++ rowWithNames name h (p.length + m.length) q) := by
  rw [← hb, rowWithNames_append, rowWithNames_append, zero_add]

/-- Equal names at other points. -/
theorem rowWithNames_congr {name : ℂ → E} {h h' : ℝ} {k k' : ℕ} {b : List (L × Bool)}
    (H : ∀ i < b.length, name ⟨k + i, h⟩ = name ⟨k' + i, h'⟩) :
    rowWithNames name h k b = rowWithNames name h' k' b :=
  List.ext_getElem (by simp [rowWithNames]) fun i h1 _ => by
    simpa [rowWithNames] using H i (by simpa [rowWithNames] using h1)

/-- The ends of a row with names. -/
theorem map_fst_rowWithNames (name : ℂ → E) (h : ℝ) (k : ℕ) (b : List (L × Bool)) :
    (rowWithNames name h k b).map _root_.Prod.fst = b :=
  map_fst_mapIdx b _

/-- One layer more with names from the picture. -/
theorem exists_hasNames_layer [IsEmpty X] {name : ℂ → E} {a b c p q : List (L × Bool)}
    {d : drawingRow K a ⟶ drawingRow K b} {x : DrawingPiece obj X}
    {ha : p ++ (pieceDom K x ++ q) = b} {hb : p ++ (pieceCod K x ++ q) = c}
    (H : IsConstantName name (d ≫ drawingLayer K p x q b c ha hb)) {r : List ((L × Bool) × E)}
    {T : List (NamedVertex obj E ⊕ E)}
    (hT : HasNames K d r (rowWithNames name d.length 0 b) T)
    (hv : verticesOf T = drawnVertices K name d) :
    ∃ T', HasNames K (d ≫ drawingLayer K p x q b c ha hb) r
        (rowWithNames name (d.length + 1) 0 c) T' ∧
      verticesOf T' = drawnVertices K name (d ≫ drawingLayer K p x q b c ha hb) := by
  have hbl : b.length = p.length + ((pieceDom K x).length + q.length) := by simp [← ha]
  have hcl : c.length = p.length + ((pieceCod K x).length + q.length) := by simp [← hb]
  have through : ∀ {i j : ℕ}, i < b.length → j < c.length →
      midPlace p.length (pieceDom K x).length i = midPlace p.length (pieceCod K x).length j →
      midPlace p.length (pieceDom K x).length i ≠ p.length →
      name ⟨i, d.length⟩ = name ⟨j, d.length + 1⟩ := by
    intro i j hi hj hij hne
    obtain ⟨S, hS⟩ := exists_isHalfStrand_lower (d := d) (x := x) (p := p) (c := c) hi
    obtain ⟨S', hS'⟩ := exists_isHalfStrand_upper (d := d) (x := x) (p := p) (c := c) hj
    refine H.eq_of_isHalfStrand hS hS' (by rw [hij]) fun _ h => hne ?_
    simpa using congrArg Complex.re h
  have hp : rowWithNames name d.length 0 p = rowWithNames name (d.length + 1) 0 p := by
    refine rowWithNames_congr fun i hi => ?_
    have h1 : ∀ m, midPlace p.length m i = i := fun m => by simp [midPlace, hi]
    simpa using through (i := i) (j := i) (by omega) (by omega) (by rw [h1, h1])
      (by rw [h1]; omega)
  have hq : rowWithNames name d.length (p.length + (pieceDom K x).length) q =
      rowWithNames name (d.length + 1) (p.length + (pieceCod K x).length) q := by
    refine rowWithNames_congr fun i hi => ?_
    have h1 : ∀ m, midPlace p.length m (p.length + m + i) = p.length + 1 + i := fun m => by
      unfold midPlace
      split_ifs <;> omega
    have := through (i := p.length + (pieceDom K x).length + i)
      (j := p.length + (pieceCod K x).length + i) (by omega) (by omega) (by rw [h1, h1])
      (by rw [h1]; omega)
    push_cast at this ⊢
    exact this
  have hb' : rowWithNames name d.length 0 b = rowWithNames name d.length 0 p ++
      (rowWithNames name d.length p.length (pieceDom K x) ++
        rowWithNames name d.length (p.length + (pieceDom K x).length) q) :=
    rowWithNames_split name _ ha
  have hc' : rowWithNames name (d.length + 1) 0 c = rowWithNames name d.length 0 p ++
      (rowWithNames name (d.length + 1) p.length (pieceCod K x) ++
        rowWithNames name d.length (p.length + (pieceDom K x).length) q) := by
    rw [rowWithNames_split name _ hb, hp, hq]
  rw [hb'] at hT
  have hp' := map_fst_rowWithNames name d.length 0 p
  have hq' := map_fst_rowWithNames name d.length (p.length + (pieceDom K x).length) q
  rcases x with v | ⟨y, i, _ | _⟩ | x
  · refine ⟨_, hc' ▸ hT.vertex_of_eq (v := ⟨rowWithNames name (d.length + 1) p.length v.1,
      v.2 ≫ eqToHom (congrArg (fun a => rowObj (endRow obj a)) (map_fst_mapIdx _ _).symm)⟩) hp' hq'
        (mk_comp_eqToHom (map_fst_mapIdx _ _) _ _) ha hb, ?_⟩
    rw [verticesOf_append, hv]
    rfl
  · obtain ⟨S, hS⟩ := exists_isHalfStrand_upper (d := d) (x := .inr (.inl (y, i, false))) (p := p)
      (c := c) (i := p.length) (by simp [hcl, pieceCod])
    obtain ⟨S', hS'⟩ := exists_isHalfStrand_upper (d := d) (x := .inr (.inl (y, i, false))) (p := p)
      (c := c) (i := p.length + 1) (by simp [hcl, pieceCod]; omega)
    have he := H.eq_of_isHalfStrand hS hS' (by simp [midPlace, pieceCod]) (by simp)
    push_cast at he
    have hN : rowWithNames name (d.length + 1) p.length (pieceCod K (.inr (.inl (y, i, false)))) =
        [((y, i), name ⟨p.length, d.length + 1⟩), ((y, !i), name ⟨p.length, d.length + 1⟩)] := by
      simpa [rowWithNames, pieceCod] using he.symm
    rw [hc', hN]
    exact ⟨_, hT.cup_of_eq hp' hq' y i _ ha hb,
      (verticesOf_append _ _).trans ((List.append_nil _).trans hv)⟩
  · obtain ⟨S, hS⟩ := exists_isHalfStrand_lower (d := d) (x := .inr (.inl (y, i, true))) (p := p)
      (c := c) (i := p.length) (by simp [hbl, pieceDom])
    obtain ⟨S', hS'⟩ := exists_isHalfStrand_lower (d := d) (x := .inr (.inl (y, i, true))) (p := p)
      (c := c) (i := p.length + 1) (by simp [hbl, pieceDom]; omega)
    have he := H.eq_of_isHalfStrand hS hS' (by simp [midPlace, pieceDom]) (by simp)
    push_cast at he
    have hM : rowWithNames name d.length p.length (pieceDom K (.inr (.inl (y, i, true)))) =
        [((y, i), name ⟨p.length, d.length⟩), ((y, !i), name ⟨p.length, d.length⟩)] := by
      simpa [rowWithNames, pieceDom] using he.symm
    rw [hM] at hT
    rw [hc']
    exact ⟨_, hT.cap_of_eq hp' hq' ha hb,
      (verticesOf_append _ _).trans ((List.append_nil _).trans hv)⟩
  · exact (IsEmpty.false x).elim

/-- **Names that are constant on the edges of the picture name the edges of the drawing.** -/
theorem exists_hasNames_of_picture [IsEmpty X] {name : ℂ → E} : ∀ {b : Drawings K}
    (d : drawingRow K [] ⟶ b), IsConstantName name d →
      ∃ T, HasNames K d [] (rowWithNames name d.length 0 b) T ∧
        verticesOf T = drawnVertices K name d
  | _, .nil, _ => ⟨[], HasNames.id [], rfl⟩
  | c, .cons (b := b) d ⟨(p, x, q), ha, hb⟩, H => by
    obtain ⟨T, hT, hv⟩ := exists_hasNames_of_picture d (H.of_comp (ha := ha) (hb := hb))
    obtain ⟨T', hT', hv'⟩ := exists_hasNames_layer (ha := ha) (hb := hb) H hT hv
    refine ⟨T', ?_, hv'⟩
    have : ((Quiver.Path.cons d ⟨(p, x, q), ha, hb⟩).length : ℝ) = d.length + 1 :=
      Nat.cast_succ _
    rw [this]
    exact hT'

end CategoryTheory.PivotalCategoryB
