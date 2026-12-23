/-
The triangles at an edge of a triangulated surface closed by discs.
-/
import Canon.TuraevViro.Extended.DiscClosure

/-!
# The triangles at an edge

In a triangulated surface closed by discs every edge lies in a triangle, a triangle that contains
an edge is on the left of one of its two darts, and the two triangles at an edge are different.
So an edge lies in one triangle exactly when it is a side of a disc.

## Main results

* `ShortProofs.TuraevViroExtended.exists_side_of_subset`: a pair of vertices of a triangle is one
  of its sides.
* `ShortProofs.TuraevViroExtended.exists_triangle_of_dart`: every edge lies in a triangle.
* `ShortProofs.TuraevViroExtended.card_linkEdges_filter`: at most two triangles lie at an edge,
  and exactly one at a side of a disc.
-/

noncomputable section

open PreAbstractSimplicialComplex

namespace ShortProofs.TuraevViroExtended

variable {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} (S : TuraevViro.DiscClosure K P v)

/-- The three vertices of an ordered triangle. -/
def triangleVertices (t : K.OrdTriangle) : Finset (Fin n) := {t.1.1, t.1.2.1, t.1.2.2}

/-- The vertices of a side and the end of the next one are those of the triangle. -/
theorem triangleVertices_eq_side (t : K.OrdTriangle) (b : Bool) (i : Fin 3) :
    triangleVertices t = {(t.side b i).1.1, (t.side b i).1.2, (t.side b (i + 1)).1.2} := by
  cases b <;> fin_cases i <;>
    (ext a; simp [triangleVertices, OrdTriangle.side, Dart.swap]; try tauto)

/-- The vertices of a triangle determine it. -/
theorem triangleVertices_injective :
    Function.Injective (triangleVertices : K.OrdTriangle → Finset (Fin n)) := by
  intro t t' heq
  have h1 : ∀ p, p ∈ triangleVertices t ↔ p ∈ triangleVertices t' := Finset.ext_iff.1 heq
  clear heq
  simp only [triangleVertices, Finset.mem_insert, Finset.mem_singleton] at h1
  obtain ⟨⟨a, b, c⟩, hab, hbc, hf⟩ := t
  obtain ⟨⟨a', b', c'⟩, hab', hbc', hf'⟩ := t'
  dsimp only at h1 hab hbc hab' hbc'
  have ha := (h1 a).1 (Or.inl rfl)
  have hb := (h1 b).1 (Or.inr (Or.inl rfl))
  have hc := (h1 c).1 (Or.inr (Or.inr rfl))
  refine Subtype.ext ?_
  simp only [Prod.ext_iff]
  omega

/-- A triangle is a simplex with three vertices. -/
theorem triangleVertices_mem (t : K.OrdTriangle) :
    triangleVertices t ∈ K.faces ∧ (triangleVertices t).card = 3 := by
  refine ⟨t.2.2.2, ?_⟩
  obtain ⟨⟨a, b, c⟩, hab, hbc, -⟩ := t
  exact Finset.card_eq_three.2 ⟨a, b, c, hab.ne, (hab.trans hbc).ne, hbc.ne, rfl⟩

/-- A pair of vertices of a triangle is one of its sides, in one of the two directions. -/
theorem exists_side_of_subset {t : K.OrdTriangle} (b : Bool) {d : K.Dart}
    (hd : ({d.1.1, d.1.2} : Finset (Fin n)) ⊆ triangleVertices t) :
    ∃ i, t.side b i = d ∨ t.side b i = d.swap := by
  obtain ⟨⟨x, y⟩, hne, hf⟩ := d
  simp only [triangleVertices, Finset.insert_subset_iff, Finset.singleton_subset_iff,
    Finset.mem_insert, Finset.mem_singleton] at hd
  obtain ⟨hx | hx | hx, hy | hy | hy⟩ := hd <;> subst hx hy <;>
    first
    | exact absurd rfl hne
    | (cases b
       all_goals
        first
        | exact ⟨0, Or.inl rfl⟩
        | exact ⟨1, Or.inl rfl⟩
        | exact ⟨2, Or.inl rfl⟩
        | exact ⟨0, Or.inr rfl⟩
        | exact ⟨1, Or.inr rfl⟩
        | exact ⟨2, Or.inr rfl⟩)

/-- The sides of a triangle run one way round it: no two are opposite. -/
theorem side_ne_swap_side (t : K.OrdTriangle) (b : Bool) (i i' : Fin 3) :
    t.side b i ≠ (t.side b i').swap := by
  obtain ⟨⟨x, y, z⟩, hxy, hyz, -⟩ := t
  simp only at hxy hyz
  intro h
  cases b <;> fin_cases i <;> fin_cases i' <;>
    (simp [OrdTriangle.side, Dart.swap] at h; omega)

section Next

open Classical in
/-- The face of every side of a triangle is the triangle. -/
theorem face_side' (t : K.OrdTriangle) (i : Fin 3) :
    S.face (t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) i) = Sum.inl t := by
  set b := decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P) with hb
  have hstep : ∀ i, S.face (t.side b (i + 1)) = S.face (t.side b i) := fun i =>
    ((S.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]; exact S.next_side t i⟩).symm
  have h0 : S.face (t.side b 0) = Sum.inl t := S.face_side t
  fin_cases i
  · exact h0
  · exact (hstep 0).trans h0
  · exact (hstep 1).trans ((hstep 0).trans h0)

open Classical in
/-- A dart with a triangle on its left is a side of that triangle. -/
theorem exists_eq_side {d : K.Dart} {t : K.OrdTriangle} (h : S.face d = Sum.inl t) :
    ∃ i, d = t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) i := by
  obtain ⟨k, -, hk⟩ := ((S.face_eq_iff _ _).1 ((S.face_side t).trans h.symm)).exists_pow_eq'
  subst hk
  clear h
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨i, hi⟩ := ih
    exact ⟨i + 1, by rw [pow_succ', Equiv.Perm.mul_apply, hi, S.next_side]⟩

/-- A triangle on the left of a dart contains it. -/
theorem pair_subset_of_face {d : K.Dart} {t : K.OrdTriangle} (h : S.face d = Sum.inl t) :
    ({d.1.1, d.1.2} : Finset (Fin n)) ⊆ triangleVertices t := by
  classical
  obtain ⟨i, rfl⟩ := exists_eq_side S h
  rw [triangleVertices_eq_side t _ i]
  intro a ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
  tauto

include S in
/-- Every edge lies in a triangle. -/
theorem exists_triangle_of_dart (d : K.Dart) :
    ∃ t : K.OrdTriangle, ({d.1.1, d.1.2} : Finset (Fin n)) ⊆ triangleVertices t := by
  rcases h : S.face d with t | j
  · exact ⟨t, pair_subset_of_face S h⟩
  · obtain ⟨t, ht⟩ := S.disc_opposite d j h
    have := pair_subset_of_face S ht
    exact ⟨t, (Finset.pair_comm d.1.1 d.1.2).le.trans this⟩

/-- A triangle that contains an edge is on the left of one of its two darts. -/
theorem face_eq_or_face_swap_eq {d : K.Dart} {t : K.OrdTriangle}
    (h : ({d.1.1, d.1.2} : Finset (Fin n)) ⊆ triangleVertices t) :
    S.face d = Sum.inl t ∨ S.face d.swap = Sum.inl t := by
  classical
  obtain ⟨i, hi | hi⟩ :=
    exists_side_of_subset (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) h
  · exact Or.inl (hi ▸ face_side' S t i)
  · exact Or.inr (hi ▸ face_side' S t i)

/-- The two triangles at an edge are different. -/
theorem face_ne_face_swap {d : K.Dart} {t : K.OrdTriangle} (h : S.face d = Sum.inl t) :
    S.face d.swap ≠ Sum.inl t := by
  classical
  intro h'
  obtain ⟨i, hi⟩ := exists_eq_side S h
  obtain ⟨i', hi'⟩ := exists_eq_side S h'
  exact side_ne_swap_side t _ i i' (by rw [← hi, ← hi', Dart.swap_swap])

/-- The edges at a vertex that follow one another across a triangle span it. -/
theorem triangleVertices_eq_rot {d : K.Dart} {t : K.OrdTriangle} (h : S.face d = Sum.inl t) :
    triangleVertices t = {d.1.1, d.1.2, (S.rot d).1.2} := by
  classical
  obtain ⟨i, rfl⟩ := exists_eq_side S h
  set b := decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)
  have hn : S.rot⁻¹ (t.side b (i + 2)).swap = t.side b i := by
    have := S.next_side t (i + 2)
    rwa [show i + 2 + 1 = i by fin_cases i <;> rfl] at this
  have hrot : S.rot (t.side b i) = (t.side b (i + 2)).swap := by
    rw [← hn, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  have hthird : (t.side b (i + 2)).1.1 = (t.side b (i + 1)).1.2 := by
    cases b <;> fin_cases i <;> rfl
  rw [hrot]
  show triangleVertices t = {(t.side b i).1.1, (t.side b i).1.2, (t.side b (i + 2)).1.1}
  rw [hthird]
  exact triangleVertices_eq_side t b i

end Next

/-- `w` is a neighbour of `x` along a circle. -/
def IsCircleNeighbour (x w : Fin n) : Prop :=
  ∃ d : K.Dart, (∃ j, S.face d = Sum.inr j) ∧
    (d.1.1 = x ∧ d.1.2 = w ∨ d.1.2 = x ∧ d.1.1 = w)

/-- The opposite edges at `x` of the triangles at `x`. -/
def linkEdges (K : PreAbstractSimplicialComplex (Fin n)) (x : Fin n) :
    Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun e => e.card = 2 ∧ x ∉ e ∧ insert x e ∈ K.faces

/-- An edge opposite to `x` is recognised by its three properties. -/
theorem mem_linkEdges {x : Fin n} {e : Finset (Fin n)} :
    e ∈ linkEdges K x ↔ e.card = 2 ∧ x ∉ e ∧ insert x e ∈ K.faces := by
  classical
  simp [linkEdges]

/-- An edge opposite to `x` spans a triangle with it. -/
theorem exists_triangle_of_mem_linkEdges {x : Fin n} {e : Finset (Fin n)}
    (he : e ∈ linkEdges K x) : ∃ t : K.OrdTriangle, triangleVertices t = insert x e := by
  obtain ⟨hc, hx, hm⟩ := mem_linkEdges.1 he
  have h3 : (insert x e).card = 3 := by rw [Finset.card_insert_of_notMem hx, hc]
  let o := (insert x e).orderEmbOfFin h3
  have himg : ({o 0, o 1, o 2} : Finset (Fin n)) = insert x e := by
    conv_rhs => rw [← Finset.image_orderEmbOfFin_univ (insert x e) h3]
    ext a
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and, Fin.exists_fin_succ, Fin.exists_fin_zero, or_false]
    exact or_congr eq_comm (or_congr eq_comm eq_comm)
  exact ⟨⟨(o 0, o 1, o 2), o.strictMono (by decide), o.strictMono (by decide), himg ▸ hm⟩, himg⟩

/-- A triangle at `x` has an opposite edge there. -/
theorem erase_mem_linkEdges {x : Fin n} {t : K.OrdTriangle} (hx : x ∈ triangleVertices t) :
    (triangleVertices t).erase x ∈ linkEdges K x :=
  mem_linkEdges.2 ⟨by rw [Finset.card_erase_of_mem hx, (triangleVertices_mem t).2],
    Finset.notMem_erase x _, by rw [Finset.insert_erase hx]; exact (triangleVertices_mem t).1⟩

/-- An opposite edge through `w` comes from a triangle on one side of the edge from `x` to
`w`. -/
theorem eq_erase_of_mem_linkEdges {x : Fin n} {d : K.Dart} (hd : d.1.1 = x)
    {e : Finset (Fin n)} (he : e ∈ linkEdges K x) (hw : d.1.2 ∈ e) :
    ∃ t, (S.face d = Sum.inl t ∨ S.face d.swap = Sum.inl t) ∧
      e = (triangleVertices t).erase x := by
  obtain ⟨t, ht⟩ := exists_triangle_of_mem_linkEdges he
  refine ⟨t, face_eq_or_face_swap_eq S ?_, ?_⟩
  · rw [ht, hd, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨Finset.mem_insert_self x e, Finset.mem_insert_of_mem hw⟩
  · rw [ht, Finset.erase_insert (mem_linkEdges.1 he).2.1]

/-- At most two opposite edges pass through a vertex, and exactly one exactly when the vertex is
a neighbour along a circle. -/
theorem card_linkEdges_filter (x w : Fin n) :
    ((linkEdges K x).filter (w ∈ ·)).card ≤ 2 ∧
      (((linkEdges K x).filter (w ∈ ·)).card = 1 ↔ IsCircleNeighbour S x w) := by
  classical
  have : Finite K.OrdTriangle := Subtype.finite
  have := Fintype.ofFinite K.OrdTriangle
  by_cases hxw : x ≠ w ∧ ({x, w} : Finset (Fin n)) ∈ K.faces
  swap
  · have h0 : (linkEdges K x).filter (w ∈ ·) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun e he hw => hxw ⟨?_, ?_⟩
      · exact fun h => (mem_linkEdges.1 he).2.1 (h ▸ hw)
      · exact (K.isRelLowerSet_faces (mem_linkEdges.1 he).2.2).2
          (Finset.insert_subset (Finset.mem_insert_self x e)
            (Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem hw))) (by simp)
    rw [h0]
    refine ⟨by simp, iff_of_false (by simp) ?_⟩
    rintro ⟨d, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hxw d.2
    · exact hxw d.swap.2
  let d : K.Dart := ⟨(x, w), hxw⟩
  let T : Finset K.OrdTriangle :=
    Finset.univ.filter fun t => S.face d = Sum.inl t ∨ S.face d.swap = Sum.inl t
  have hmem : ∀ t ∈ T, x ∈ triangleVertices t ∧ w ∈ triangleVertices t := by
    intro t ht
    rcases (Finset.mem_filter.1 ht).2 with h | h <;>
      exact ⟨pair_subset_of_face S h (by simp [d, Dart.swap]),
        pair_subset_of_face S h (by simp [d, Dart.swap])⟩
  have hbij : ((linkEdges K x).filter (w ∈ ·)).card = T.card := by
    refine (Finset.card_bij (fun t _ => (triangleVertices t).erase x) ?_ ?_ ?_).symm
    · exact fun t ht => Finset.mem_filter.2 ⟨erase_mem_linkEdges (hmem t ht).1,
        Finset.mem_erase.2 ⟨hxw.1.symm, (hmem t ht).2⟩⟩
    · intro t ht t' ht' h
      exact triangleVertices_injective ((Finset.insert_erase (hmem t ht).1).symm.trans
        ((congrArg (insert x) h).trans (Finset.insert_erase (hmem t' ht').1)))
    · intro e he
      obtain ⟨t, ht, rfl⟩ := eq_erase_of_mem_linkEdges S (d := d) rfl (Finset.mem_filter.1 he).1
        (Finset.mem_filter.1 he).2
      exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ t, ht⟩, rfl⟩
  rw [hbij]
  rcases h1 : S.face d with t | j
  · rcases h2 : S.face d.swap with t' | j
    · have hne : t ≠ t' := fun h => face_ne_face_swap S h1 (h ▸ h2)
      have hT : T = {t, t'} := by ext u; simp [T, h1, h2, eq_comm]
      rw [hT, Finset.card_pair hne]
      refine ⟨le_rfl, iff_of_false (by decide) ?_⟩
      rintro ⟨d', ⟨j, hj⟩, h⟩
      have hd' : d' = d ∨ d' = d.swap := by
        rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl (Subtype.ext (Prod.ext ha hb))
        · exact Or.inr (Subtype.ext (Prod.ext hb ha))
      rcases hd' with rfl | rfl
      · simp [h1] at hj
      · simp [h2] at hj
    · have hT : T = {t} := by ext u; simp [T, h1, h2, eq_comm]
      rw [hT, Finset.card_singleton]
      exact ⟨by decide, iff_of_true rfl ⟨d.swap, ⟨j, h2⟩, Or.inr ⟨rfl, rfl⟩⟩⟩
  · obtain ⟨t, ht⟩ := S.disc_opposite d j h1
    have hT : T = {t} := by ext u; simp [T, h1, ht, eq_comm]
    rw [hT, Finset.card_singleton]
    exact ⟨by decide, iff_of_true rfl ⟨d, ⟨j, h1⟩, Or.inl ⟨rfl, rfl⟩⟩⟩

end ShortProofs.TuraevViroExtended
