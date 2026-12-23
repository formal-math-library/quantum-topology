/-
Square complexes as cube complexes.
-/
import Canon.Lemmas.Topology.CubeComplex.SquareTable
import Canon.Published3.Topology.SquareComplex
import Canon.Topology.SpecialCubeComplex

/-!
# The cube complex of a square complex

A square complex is a table of vertices, edges and squares, and the table has a realisation, which
is a cube complex.  The two notions of nonpositive curvature agree.
-/

namespace Published3.SquareComplex

variable {P E Q : Type} (X : SquareComplex P E Q)

/-- The table of the square complex: the first two sides of a square are run through in the
direction of their coordinate, the last two against it. -/
abbrev table : SquareTable where
  V := P
  E := E
  Q := Q
  vert := X.ends
  side q i b :=
    if i = 0 then (if b then X.side q 1 else ((X.side q 3).1, !(X.side q 3).2)) else
      if b then ((X.side q 2).1, !(X.side q 2).2) else X.side q 0
  compat q b b' := by
    have h0 := X.ends_side q 0
    have h1 := X.ends_side q 1
    have h2 := X.ends_side q 2
    have h3 := X.ends_side q 3
    rw [show (3 : ZMod 4) + 1 = 0 from rfl] at h3
    rw [show (2 : ZMod 4) + 1 = 3 from rfl] at h2
    rw [show (1 : ZMod 4) + 1 = 2 from rfl] at h1
    rw [zero_add] at h0
    cases b <;> cases b' <;> simp [h0, h1, h2, h3]

/-- The number of the corner of a square with the coordinates `c`. -/
def cornerIndex (c : Fin 2 → Bool) : ZMod 4 :=
  if c 0 then (if c 1 then 1 else 0) else if c 1 then 2 else 3

/-- The corners of a square are numbered in turn. -/
theorem bijective_cornerIndex : Function.Bijective cornerIndex := by
  decide

/-- The end at an end of an edge. -/
theorem table_endsAt_edge (e : E) (c : Fin 1 → Bool) :
    X.table.complex.endsAt (n := 1) e c = ({(e, c 0)} : Set (E × Bool)) :=
  Set.ext fun a => ⟨fun ⟨i, hi⟩ => (X.table.isEdgeAt_edge e c i a).1 hi,
    fun h => ⟨0, (X.table.isEdgeAt_edge e c 0 a).2 h⟩⟩

/-- The ends at a corner of a square. -/
theorem table_endsAt_square (q : Q) (c : Fin 2 → Bool) : X.table.complex.endsAt (n := 2) q c =
    ({X.table.squareEnd q c 0, X.table.squareEnd q c 1} : Set (E × Bool)) :=
  Set.ext fun d => Fin.exists_fin_two.trans
    (or_congr (X.table.isEdgeAt_square q c 0 d) (X.table.isEdgeAt_square q c 1 d))

/-- The edges of the link are the corners of the squares, with the two ends there. -/
theorem isLink_iff_endsAt (q : Q) (c : Fin 2 → Bool) (a b : E × Bool) :
    X.link.IsLink (q, cornerIndex c) a b ↔
      X.table.complex.endsAt (n := 2) q c = ({a, b} : Set (E × Bool)) := by
  have hs : s(((X.side q (cornerIndex c)).1, !(X.side q (cornerIndex c)).2),
      X.side q (cornerIndex c + 1)) =
        s(X.table.squareEnd q c 0, X.table.squareEnd q c 1) := by
    have h3 : (3 : ZMod 4) + 1 = 0 := rfl
    have h2 : (2 : ZMod 4) + 1 = 3 := rfl
    have h1 : (1 : ZMod 4) + 1 = 2 := rfl
    cases h : c 0 <;> cases h' : c 1 <;>
      simp [cornerIndex, SquareTable.squareEnd, h, h', h1, h2, h3]
  refine ((Eq.congr_right hs).trans Sym2.eq_iff).trans (Set.pair_eq_pair_iff.symm.trans ?_)
  exact eq_comm.trans (Eq.congr_left (X.table_endsAt_square q c).symm)

/-- Two different ends are adjacent in the cube complex exactly when an edge of the link joins
them. -/
theorem table_adjacent_iff (a b : E × Bool) :
    X.table.complex.Adjacent a b ↔ a ≠ b ∧ ∃ c, X.link.IsLink c a b := by
  refine and_congr_right fun _ => ⟨fun ⟨q, c, h⟩ =>
    ⟨(q, cornerIndex c), (X.isLink_iff_endsAt q c a b).2 h⟩, fun ⟨⟨q, i⟩, h⟩ => ?_⟩
  obtain ⟨c, rfl⟩ := bijective_cornerIndex.2 i
  exact ⟨q, c, (X.isLink_iff_endsAt q c a b).1 h⟩

/-- **Link.**  The square complex is nonpositively curved exactly when the cube complex of its
table is. -/
theorem isNonpositivelyCurved_iff_table :
    X.IsNonpositivelyCurved ↔ X.table.complex.IsNonpositivelyCurved := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun n e c i j a hi hj => ?_, fun n e e' c c' h => ?_, fun s hs hp => ?_⟩
    · match n, e with
      | 0, _ => exact i.elim0
      | 1, _ => exact (Fin.fin_one_eq_zero i).trans (Fin.fin_one_eq_zero j).symm
      | 2, e =>
        by_contra hij
        have hl : X.link.IsLink (e, cornerIndex c) a a := by
          refine (X.isLink_iff_endsAt e c a a).2 (Set.ext fun d => ⟨fun ⟨k, hk⟩ => ?_, ?_⟩)
          · rcases (by omega : k = i ∨ k = j) with rfl | rfl
            · exact .inl (CubeComplex.IsEdgeAt.unique _ hk hi)
            · exact .inl (CubeComplex.IsEdgeAt.unique _ hk hj)
          · rintro (rfl | rfl) <;> exact ⟨i, hi⟩
        exact h2 _ _ _ _ _ _ hl hl hl
      | (_ + 3), e => exact (e : Empty).elim
    · match n, e, e' with
      | 0, e, e' =>
        have h' : ((e, c 0) : E × Bool) = (e', c' 0) := Set.singleton_eq_singleton_iff.1
          ((X.table_endsAt_edge e c).symm.trans (h.trans (X.table_endsAt_edge e' c')))
        exact ⟨congrArg Prod.fst h', funext fun i => by
          rw [Fin.fin_one_eq_zero i]; exact congrArg Prod.snd h'⟩
      | 1, e, e' =>
        have h' := h1 _ _ _ _ ((X.isLink_iff_endsAt e c _ _).2 (X.table_endsAt_square e c))
          ((X.isLink_iff_endsAt e' c' _ _).2 (h.symm.trans (X.table_endsAt_square e c)))
        exact ⟨congrArg Prod.fst h', bijective_cornerIndex.1 (congrArg Prod.snd h')⟩
      | (_ + 2), e, _ => exact (e : Empty).elim
    · obtain ⟨a, ha⟩ := hs
      by_cases hb : ∃ b ∈ s, b ≠ a
      · obtain ⟨b, hb, hba⟩ := hb
        obtain ⟨hne, q, c, hqc⟩ := hp ha hb hba.symm
        refine ⟨2, q, c, hqc.trans (Set.Subset.antisymm ?_ fun d hd => ?_)⟩
        · rintro d (rfl | rfl) <;> assumption
        · by_contra hd'
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hd'
          obtain ⟨-, k, hk⟩ := (X.table_adjacent_iff a b).1 ⟨hne, q, c, hqc⟩
          obtain ⟨-, l, hl⟩ := (X.table_adjacent_iff b d).1 (hp hb hd (Ne.symm hd'.2))
          obtain ⟨-, m, hm⟩ := (X.table_adjacent_iff d a).1 (hp hd ha hd'.1)
          exact h2 _ _ _ _ _ _ hk hl hm
      · push Not at hb
        exact ⟨1, a.1, fun _ => a.2, (X.table_endsAt_edge a.1 _).trans
          (Set.Subset.antisymm (fun d hd => Set.mem_singleton_iff.1 hd ▸ ha) fun d hd => hb d hd)⟩
  · rintro ⟨h0, h1, h2⟩
    have hne : ∀ c a b, X.link.IsLink c a b → a ≠ b := by
      rintro ⟨q, i⟩ a _ h rfl
      obtain ⟨c, rfl⟩ := bijective_cornerIndex.2 i
      have h' := (X.isLink_iff_endsAt q c a a).1 h
      rw [Set.pair_eq_singleton] at h'
      have hk : ∀ k, X.table.complex.IsEdgeAt (n := 2) q c k a := fun k => by
        have hm : X.table.squareEnd q c k ∈ X.table.complex.endsAt (n := 2) q c :=
          ⟨k, (X.table.isEdgeAt_square q c k _).2 rfl⟩
        exact (X.table.isEdgeAt_square q c k a).2 (h' ▸ hm : _ ∈ ({a} : Set (E × Bool))).symm
      exact absurd (h0 2 q c 0 1 a (hk 0) (hk 1)) (by decide)
    refine ⟨fun c c' a b hc hc' => ?_, fun c c' c'' x y z hc hc' hc'' => ?_⟩
    · obtain ⟨q, i⟩ := c
      obtain ⟨q', i'⟩ := c'
      obtain ⟨k, rfl⟩ := bijective_cornerIndex.2 i
      obtain ⟨k', rfl⟩ := bijective_cornerIndex.2 i'
      obtain ⟨h, h'⟩ := h1 1 q q' k k' (((X.isLink_iff_endsAt q k a b).1 hc).trans
        ((X.isLink_iff_endsAt q' k' a b).1 hc').symm)
      exact Prod.ext h (congrArg cornerIndex h')
    · classical
      have hxy := hne _ _ _ hc
      have hyz := hne _ _ _ hc'
      have hzx := hne _ _ _ hc''
      have hadj : ∀ a b : E × Bool, a ∈ ({x, y, z} : Finset (E × Bool)) →
          b ∈ ({x, y, z} : Finset (E × Bool)) → a ≠ b → ∃ c, X.link.IsLink c a b := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro a b (rfl | rfl | rfl) (rfl | rfl | rfl) hab
        all_goals first
          | exact absurd rfl hab
          | exact ⟨_, hc⟩
          | exact ⟨_, hc.symm⟩
          | exact ⟨_, hc'⟩
          | exact ⟨_, hc'.symm⟩
          | exact ⟨_, hc''⟩
          | exact ⟨_, hc''.symm⟩
      obtain ⟨n, e, k, h⟩ := h2 ({x, y, z} : Finset (E × Bool)) ⟨x, Finset.mem_insert_self _ _⟩
        fun a ha b hb hab => (X.table_adjacent_iff a b).2 ⟨hab, hadj a b ha hb hab⟩
      have hm : ∀ a ∈ ({x, y, z} : Finset (E × Bool)), a ∈ X.table.complex.endsAt e k :=
        fun a ha => h ▸ ha
      have hx := hm x (by simp)
      have hy := hm y (by simp)
      have hz := hm z (by simp)
      match n, e with
      | 0, _ => exact hx.choose.elim0
      | 1, e =>
        rw [X.table_endsAt_edge e k] at hx hy
        exact hxy (hx.trans hy.symm)
      | 2, e =>
        rw [X.table_endsAt_square e k] at hx hy hz
        rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz
        all_goals first
          | exact hxy (hx.trans hy.symm)
          | exact hyz (hy.trans hz.symm)
          | exact hzx (hz.trans hx.symm)
      | (_ + 3), e => exact (e : Empty).elim

end Published3.SquareComplex
