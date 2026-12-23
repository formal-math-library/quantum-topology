/-
The edges and vertices of a split complex are those that the gluings make.
-/
import Canon.Lemmas.Links3.Proofs.StateSum.SplitGluing

/-!
# The edges and vertices of a split complex

When the sides by which a set of tetrahedra looks out at a vertex form one circle around it, the
split there has just the edges and vertices that its gluings make.  The proof follows each pair of
corners and its copy at the new vertex through the gluings of the old complex.

## Main definitions

* `Published3.Links.VertexSplits.Meets`: two sides that look out have an edge at the vertex in
  common.

## Main results

* `Published3.Links.VertexSplits.edge_inr_eq`: the new edge is one edge.
* `Published3.Links.VertexSplits.isGlued_split`: the edges and vertices are those the gluings make.
-/

open Equiv SpineCalculus SpineCalculus.TetComplex
open scoped Classical

noncomputable section

namespace Published3.Links.VertexSplits

open LinkedComplexes

variable {K : TetComplex} {v : K.Vertex} {X : Finset K.Tet} (hX : K.IsSplitSet v X) (eS : K.Edge)

/-- The glued tetrahedra after the split. -/
abbrev splitGluing : TetrahedralGluing (K.SplitTet v X) := LinkedComplexes.gluing (split hX eS)

variable {hX eS}

/-- Two sides by which the set looks out have an edge at the vertex in common. -/
def Meets (p q : K.CutSide v X) : Prop :=
  ∃ a b, a ≠ p.1.2.1 ∧ a ≠ p.1.2.2 ∧ b ≠ q.1.2.1 ∧ b ≠ q.1.2.2 ∧
    K.edge p.1.1 p.1.2.2 a = K.edge q.1.1 q.1.2.2 b

/-- The new tetrahedra over two sides with an edge in common are glued along a face at it. -/
theorem endPair_of_meets {p q : K.CutSide v X} {a b : Fin 4} (haj : a ≠ p.1.2.1)
    (hai : a ≠ p.1.2.2) (hbj : b ≠ q.1.2.1) (hbi : b ≠ q.1.2.2)
    (h : K.edge p.1.1 p.1.2.2 a = K.edge q.1.1 q.1.2.2 b) :
    ∃ ρ : Perm (Fin 4), ρ p.1.2.2 = q.1.2.2 ∧ ρ p.1.2.1 = q.1.2.1 ∧ ρ a = b ∧
      ∀ x y, (x = p.1.2.2 ∨ x = p.1.2.1 ∨ x = a) → (y = p.1.2.2 ∨ y = p.1.2.1 ∨ y = a) →
        (splitGluing hX eS).endPair (.inr p, x, y) =
          (splitGluing hX eS).endPair (.inr q, ρ x, ρ y) := by
  have key : ∀ a j i : Fin 4, a ≠ j → a ≠ i → i ≠ j → 2 - a - j - i ≠ a ∧ 2 - a - j - i ≠ j ∧
      2 - a - j - i ≠ i ∧ 2 - (2 - a - j - i) - j - i = a := by decide
  obtain ⟨hca, hcj, hci, hc⟩ := key a _ _ haj hai p.2.2.2.1
  obtain ⟨hdb, hdj, hdi, hd⟩ := key b _ _ hbj hbi q.2.2.2.1
  set c := 2 - a - p.1.2.1 - p.1.2.2
  set d := 2 - b - q.1.2.1 - q.1.2.2
  have hcell : splitCell (.inr q, d) = splitCell (.inr p, c) := by
    simp [splitCell, hcj, hci, hc, hdj, hdi, hd, h]
  by_cases hpq : (Sum.inr q, d) = ((Sum.inr p, c) : K.SplitTet v X × Fin 4)
  · obtain ⟨h1, h2⟩ := Prod.mk.inj hpq
    obtain rfl := Sum.inr_injective h1
    obtain rfl : b = a := by rw [← hd, ← hc, h2]
    exact ⟨1, rfl, rfl, rfl, fun _ _ _ _ => rfl⟩
  · have hm := mate_eq (hX := hX) (eS := eS) hpq hcell
    obtain ⟨q', hq', hi, hj⟩ := mate_around (hX := hX) (eS := eS) p hci hcj
    rw [hm] at hq'
    obtain rfl := Sum.inr_injective hq'
    have hc' : (split hX eS).gluing (.inr p, c) c = d := by
      rw [(split hX eS).gluing_apex (.inr p, c), hm]
    have hρ : ∀ ρ : Perm (Fin 4), ∀ a j i : Fin 4, a ≠ j → a ≠ i → i ≠ j →
        ρ a = 2 - ρ (2 - a - j - i) - ρ j - ρ i := by
      decide
    refine ⟨(split hX eS).gluing (.inr p, c), hi, hj, ?_, fun x y hx hy => ?_⟩
    · rw [hρ _ a _ _ haj hai p.2.2.2.1, hc', hi, hj, hd]
    · have h0 : ∀ x, (x = p.1.2.2 ∨ x = p.1.2.1 ∨ x = a) → c ≠ x := fun x hx => by
        rcases hx with rfl | rfl | rfl
        exacts [hci, hcj, hca]
      rw [← (splitGluing hX eS).endPair_map (h0 x hx) (h0 y hy)]
      congr 2
      exact congrArg Prod.fst hm

/-- The pair of corners in a new tetrahedron that stands for one in the old tetrahedron, where the
new vertex takes the place of the old one or not. -/
def newPair (m : Bool) (p : K.CutSide v X) (x y : Fin 4) : K.SplitTet v X × Fin 4 × Fin 4 :=
  (.inr p, if m then (swap p.1.2.2 p.1.2.1 x, swap p.1.2.2 p.1.2.1 y) else (x, y))

variable (hC : ∀ p q : K.CutSide v X, Relation.EqvGen Meets p q)

include hC in
/-- The new tetrahedra at one edge or vertex are glued there. -/
theorem endPair_newPair {m : Bool} {p q : K.CutSide v X} {x y x' y' : Fin 4} (hx : x ≠ p.1.2.1)
    (hy : y ≠ p.1.2.1) (hx' : x' ≠ q.1.2.1) (hy' : y' ≠ q.1.2.1) (hp : x = p.1.2.2 ∨ y = p.1.2.2)
    (h : (LinkedComplexes.gluing K).endPair (p.1.1, x, y) =
      (LinkedComplexes.gluing K).endPair (q.1.1, x', y')) :
    (splitGluing hX eS).endPair (newPair m p x y) =
      (splitGluing hX eS).endPair (newPair m q x' y') := by
  have hv : ∀ (r : K.CutSide v X) c, K.vertex r.1.1 c = v ↔ c = r.1.2.2 := fun r c =>
    ⟨fun h => K.vertex_injective _ (h.trans r.2.2.1.symm), fun h => h ▸ r.2.2.1⟩
  have h1 : K.vertex p.1.1 x = K.vertex q.1.1 x' :=
    eq_of_endPair_eq (F := fun t a _ => K.vertex t a)
      (fun t a b c ha _ => (K.vertex_gluing (t, c) a ha).1) h
  have h2 : K.vertex p.1.1 y = K.vertex q.1.1 y' :=
    eq_of_endPair_eq (F := fun t _ b => K.vertex t b)
      (fun t a b c _ hb => (K.vertex_gluing (t, c) b hb).1) h
  by_cases hxi : x = p.1.2.2 <;> by_cases hyi : y = p.1.2.2
  · obtain rfl : x' = q.1.2.2 := (hv q x').1 (h1.symm.trans ((hv p x).2 hxi))
    obtain rfl : y' = q.1.2.2 := (hv q y').1 (h2.symm.trans ((hv p y).2 hyi))
    subst hxi
    rw [hyi]
    clear hyi h hp h1 h2 hx hy hx' hy'
    induction hC p q with
    | rel p q hpq =>
      obtain ⟨a, b, haj, hai, hbj, hbi, h⟩ := hpq
      obtain ⟨ρ, hi, hj, -, h⟩ := endPair_of_meets (hX := hX) (eS := eS) haj hai hbj hbi h
      cases m
      · simpa [newPair, hi] using h p.1.2.2 p.1.2.2 (.inl rfl) (.inl rfl)
      · simpa [newPair, hj] using h p.1.2.1 p.1.2.1 (.inr (.inl rfl)) (.inr (.inl rfl))
    | refl p => rfl
    | symm p q _ h => exact h.symm
    | trans p q r _ _ h h' => exact h.trans h'
  · obtain rfl : x' = q.1.2.2 := (hv q x').1 (h1.symm.trans ((hv p x).2 hxi))
    have hyi' : y' ≠ q.1.2.2 := fun h => hyi ((hv p y).1 (h2.trans ((hv q y').2 h)))
    subst hxi
    obtain ⟨ρ, hi, hj, hρ, h⟩ := endPair_of_meets (hX := hX) (eS := eS) hy hyi hy' hyi'
      (edge_eq_of_eq (edge_eq_iff (h := Ne.symm hyi) (h' := Ne.symm hyi').2 (.inl h)))
    cases m
    · simpa [newPair, hi, hρ] using h p.1.2.2 y (.inl rfl) (.inr (.inr rfl))
    · simpa [newPair, hj, hρ, swap_apply_of_ne_of_ne hyi hy, swap_apply_of_ne_of_ne hyi' hy'] using
        h p.1.2.1 y (.inr (.inl rfl)) (.inr (.inr rfl))
  · obtain rfl : y' = q.1.2.2 := (hv q y').1 (h2.symm.trans ((hv p y).2 hyi))
    have hxi' : x' ≠ q.1.2.2 := fun h => hxi ((hv p x).1 (h1.trans ((hv q x').2 h)))
    subst hyi
    have h := edge_eq_of_eq (edge_eq_iff (h := hxi) (h' := hxi').2 (.inl h))
    rw [K.edge_symm, K.edge_symm q.1.1] at h
    obtain ⟨ρ, hi, hj, hρ, h⟩ := endPair_of_meets (hX := hX) (eS := eS) hx hxi hx' hxi' h
    cases m
    · simpa [newPair, hi, hρ] using h x p.1.2.2 (.inr (.inr rfl)) (.inl rfl)
    · simpa [newPair, hj, hρ, swap_apply_of_ne_of_ne hxi hx, swap_apply_of_ne_of_ne hxi' hx'] using
        h x p.1.2.1 (.inr (.inr rfl)) (.inr (.inl rfl))
  · exact absurd hp (by tauto)

variable (hX eS) in
/-- The class of the pairs of corners in new tetrahedra that stand for those of a given class. -/
def newClass (m : Bool) (z : (LinkedComplexes.gluing K).EndPair) :
    Option (splitGluing hX eS).EndPair :=
  if h : ∃ x : K.CutSide v X × Fin 4 × Fin 4, x.2.1 ≠ x.1.1.2.1 ∧ x.2.2 ≠ x.1.1.2.1 ∧
      (x.2.1 = x.1.1.2.2 ∨ x.2.2 = x.1.1.2.2) ∧
      (LinkedComplexes.gluing K).endPair (x.1.1.1, x.2.1, x.2.2) = z then
    some ((splitGluing hX eS).endPair (newPair m h.choose.1 h.choose.2.1 h.choose.2.2))
  else none

include hC in
/-- The class of a pair of corners in a new tetrahedron. -/
theorem newClass_endPair (m : Bool) (p : K.CutSide v X) {x y : Fin 4} (hx : x ≠ p.1.2.1)
    (hy : y ≠ p.1.2.1) (hp : x = p.1.2.2 ∨ y = p.1.2.2) :
    newClass hX eS m ((LinkedComplexes.gluing K).endPair (p.1.1, x, y)) =
      some ((splitGluing hX eS).endPair (newPair m p x y)) := by
  have h : ∃ z : K.CutSide v X × Fin 4 × Fin 4, z.2.1 ≠ z.1.1.2.1 ∧ z.2.2 ≠ z.1.1.2.1 ∧
      (z.2.1 = z.1.1.2.2 ∨ z.2.2 = z.1.1.2.2) ∧
      (LinkedComplexes.gluing K).endPair (z.1.1.1, z.2.1, z.2.2) =
        (LinkedComplexes.gluing K).endPair (p.1.1, x, y) := ⟨(p, x, y), hx, hy, hp, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := h.choose_spec
  rw [newClass, dif_pos h]
  exact congrArg some (endPair_newPair hC h1 h2 hx hy h3 h4)

variable (hX eS) in
/-- The class of the copy at the new vertex, or of that at the old one, of a pair of corners. -/
def copyClass (m : Bool) (t : K.Tet) (a b : Fin 4) : Option (splitGluing hX eS).EndPair :=
  if decide (t ∈ X ∧ (K.vertex t a = v ∨ K.vertex t b = v)) = m then
    some ((splitGluing hX eS).endPair (.inl t, a, b))
  else newClass hX eS m ((LinkedComplexes.gluing K).endPair (t, a, b))

include hC in
/-- The class of a copy is the same across a side that looks out. -/
theorem copyClass_cut (m : Bool) (p : K.CutSide v X) {a b : Fin 4} (ha : a ≠ p.1.2.1)
    (hb : b ≠ p.1.2.1) :
    copyClass hX eS m (K.mate (p.1.1, p.1.2.1)).1 (K.gluing (p.1.1, p.1.2.1) a)
      (K.gluing (p.1.1, p.1.2.1) b) = copyClass hX eS m p.1.1 a b := by
  have hz : (LinkedComplexes.gluing K).endPair ((K.mate (p.1.1, p.1.2.1)).1,
      K.gluing (p.1.1, p.1.2.1) a, K.gluing (p.1.1, p.1.2.1) b) =
        (LinkedComplexes.gluing K).endPair (p.1.1, a, b) := endPair_across ha hb rfl rfl
  have ho := endPair_across (g := splitGluing hX eS) ha hb (congrArg Prod.fst (mate_outer p))
    (gluing_outer p)
  have hi := fun {x y : Fin 4} (hx : x ≠ p.1.2.2) (hy : y ≠ p.1.2.2) =>
    endPair_across (g := splitGluing hX eS) hx hy (congrArg Prod.fst (mate_inner p))
    (gluing_inner p)
  have hv : ∀ c, K.vertex p.1.1 c = v ↔ c = p.1.2.2 := fun c =>
    ⟨fun h => K.vertex_injective _ (h.trans p.2.2.1.symm), fun h => h ▸ p.2.2.1⟩
  unfold copyClass
  rw [hz]
  simp only [p.2.2.2.2, p.2.1, false_and, true_and, hv, decide_false]
  by_cases hat : a = p.1.2.2 ∨ b = p.1.2.2
  · have hn := fun m => newClass_endPair (hX := hX) (eS := eS) hC m p ha hb hat
    cases m
    · simp only [hat, hn]
      simpa [newPair] using ho
    · have hs : ∀ c, c ≠ p.1.2.1 → swap p.1.2.2 p.1.2.1 c ≠ p.1.2.2 := fun c hc h =>
        hc ((swap_apply_eq_iff.1 h).trans (swap_apply_left _ _))
      simp only [hat, hn]
      simpa [newPair] using (hi (hs a ha) (hs b hb)).symm
  · obtain ⟨hai, hbi⟩ := not_or.1 hat
    cases m
    · simp only [hat, decide_false, if_pos]
      rw [ho, ← hi hai hbi, swap_apply_of_ne_of_ne hai ha, swap_apply_of_ne_of_ne hbi hb]
    · simp [hat]

include hC in
/-- The class of a copy is the same across every face. -/
theorem copyClass_across (m : Bool) {t : K.Tet} {a b c : Fin 4} (ha : a ≠ c) (hb : b ≠ c) :
    copyClass hX eS m (K.mate (t, c)).1 (K.gluing (t, c) a) (K.gluing (t, c) b) =
      copyClass hX eS m t a b := by
  by_cases h1 : ∃ p : K.CutSide v X, (p.1.1, p.1.2.1) = (t, c)
  · obtain ⟨p, hp⟩ := h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    exact copyClass_cut hC m p ha hb
  by_cases h2 : ∃ p : K.CutSide v X, K.mate (t, c) = (p.1.1, p.1.2.1)
  · obtain ⟨p, hp⟩ := h2
    have hg := K.gluing_mate_mul (t, c)
    have hm := K.mate_mate (t, c)
    have h3 := K.gluing_apex (t, c)
    rw [hp] at hg hm h3
    have hg' : ∀ x, K.gluing (p.1.1, p.1.2.1) (K.gluing (t, c) x) = x := fun x =>
      congrArg (fun ρ : Perm (Fin 4) => ρ x) hg
    have hne : ∀ x, x ≠ c → K.gluing (t, c) x ≠ p.1.2.1 := fun x hx h =>
      hx ((K.gluing (t, c)).injective (h.trans h3.symm))
    have h4 := copyClass_cut (hX := hX) (eS := eS) hC m p (hne a ha) (hne b hb)
    rw [hg', hg', hm] at h4
    rw [hp, h4]
  · have hold := mate_old (hX := hX) (eS := eS) (t := t) (a := c) fun p =>
      ⟨fun h => h1 ⟨p, h⟩, fun h => h2 ⟨p, by rw [← h, K.mate_mate]⟩⟩
    have hM := endPair_across (g := splitGluing hX eS) ha hb (congrArg Prod.fst hold.1) hold.2
    have hz : (LinkedComplexes.gluing K).endPair ((K.mate (t, c)).1, K.gluing (t, c) a,
      K.gluing (t, c) b) = (LinkedComplexes.gluing K).endPair (t, a, b) :=
      endPair_across ha hb rfl rfl
    have hv := fun x hx => (K.vertex_gluing (t, c) x hx).1
    have hmark : (K.mate (t, c)).1 ∈ X ∧ (K.vertex t a = v ∨ K.vertex t b = v) ↔
        t ∈ X ∧ (K.vertex t a = v ∨ K.vertex t b = v) := by
      refine and_congr_left fun hat => ?_
      obtain ⟨i, hi, hiv⟩ : ∃ i, i ≠ c ∧ K.vertex t i = v :=
        hat.elim (fun h => ⟨a, ha, h⟩) fun h => ⟨b, hb, h⟩
      by_contra hX'
      rcases not_iff.1 hX' with h
      by_cases ht : t ∈ X
      · exact h1 ⟨⟨(t, c, i), ht, hiv, hi, fun h' => h.2 ht h'⟩, rfl⟩
      · refine h2 ⟨⟨((K.mate (t, c)).1, (K.mate (t, c)).2, K.gluing (t, c) i), ?_,
          (hv i hi).trans hiv, fun h' => hi ((K.gluing (t, c)).injective
            (h'.trans (K.gluing_apex (t, c)).symm)), ?_⟩, rfl⟩
        · by_contra h'
          exact ht (h.1 h')
        · rwa [Prod.mk.eta, K.mate_mate]
    unfold copyClass
    rw [hz, hv a ha, hv b hb]
    simp only [hmark]
    rw [hM]

include hC in
/-- Pairs of corners of old tetrahedra are glued after the split when they were before and both or
none went over. -/
theorem endPair_inl_eq {t t' : K.Tet} {a b a' b' : Fin 4}
    (h : (LinkedComplexes.gluing K).endPair (t, a, b) =
      (LinkedComplexes.gluing K).endPair (t', a', b'))
    (hm : t ∈ X ∧ (K.vertex t a = v ∨ K.vertex t b = v) ↔
      t' ∈ X ∧ (K.vertex t' a' = v ∨ K.vertex t' b' = v)) :
    (splitGluing hX eS).endPair (.inl t, a, b) = (splitGluing hX eS).endPair (.inl t', a', b') := by
  have h' := eq_of_endPair_eq
    (F := copyClass hX eS (decide (t ∈ X ∧ (K.vertex t a = v ∨ K.vertex t b = v))))
    (fun t a b c ha hb => copyClass_across hC _ ha hb) h
  unfold copyClass at h'
  rw [if_pos rfl, if_pos (decide_eq_decide.2 hm.symm)] at h'
  exact Option.some_injective _ h'

/-- Every corner is glued to one of an old tetrahedron. -/
theorem exists_vertex_inl (T : K.SplitTet v X) (a : Fin 4) :
    ∃ t x, (splitGluing hX eS).vertex (.inl t) x = (splitGluing hX eS).vertex T a := by
  rcases T with t | p
  · exact ⟨t, a, rfl⟩
  · by_cases hj : a = p.1.2.1
    · exact ⟨_, _, vertex_across _ (hj.trans_ne p.2.2.2.1.symm) (congrArg Prod.fst (mate_inner p))
        (gluing_inner p)⟩
    · exact ⟨_, _, vertex_across _ hj (congrArg Prod.fst (mate_outer p)) (gluing_outer p)⟩

/-- Every edge but the new one is glued to one of an old tetrahedron. -/
theorem exists_edge_inl (T : K.SplitTet v X) (a b : Fin 4) (h : a ≠ b) :
    (∃ t x y hxy, (splitGluing hX eS).edge (.inl t) x y hxy = (splitGluing hX eS).edge T a b h) ∨
      ∃ p : K.CutSide v X, (splitGluing hX eS).edge (.inr p) p.1.2.2 p.1.2.1 p.2.2.2.1 =
        (splitGluing hX eS).edge T a b h := by
  rcases T with t | p
  · exact .inl ⟨t, a, b, h, rfl⟩
  by_cases ho : a ≠ p.1.2.1 ∧ b ≠ p.1.2.1
  · exact .inl ⟨_, _, _, _, edge_across _ h ho.1 ho.2 (congrArg Prod.fst (mate_outer p))
      (gluing_outer p)⟩
  by_cases hi : a ≠ p.1.2.2 ∧ b ≠ p.1.2.2
  · exact .inl ⟨_, _, _, _, edge_across _ h hi.1 hi.2 (congrArg Prod.fst (mate_inner p))
      (gluing_inner p)⟩
  right
  refine ⟨p, ?_⟩
  rcases not_and_or.1 ho with ha | hb
  · obtain rfl := not_not.1 ha
    obtain rfl := not_not.1 ((not_and_or.1 hi).resolve_left (not_not.2 p.2.2.2.1.symm))
    exact edge_comm _ _ _ _ _
  · obtain rfl := not_not.1 hb
    obtain rfl := not_not.1 ((not_and_or.1 hi).resolve_right (not_not.2 p.2.2.2.1.symm))
    rfl

include hC in
/-- The new edge is one edge. -/
theorem edge_inr_eq (p q : K.CutSide v X) :
    (splitGluing hX eS).edge (.inr p) p.1.2.2 p.1.2.1 p.2.2.2.1 =
      (splitGluing hX eS).edge (.inr q) q.1.2.2 q.1.2.1 q.2.2.2.1 := by
  induction hC p q with
  | rel p q hpq =>
    obtain ⟨a, b, haj, hai, hbj, hbi, h⟩ := hpq
    obtain ⟨ρ, hi, hj, -, h⟩ := endPair_of_meets (hX := hX) (eS := eS) haj hai hbj hbi h
    have := h p.1.2.2 p.1.2.1 (.inl rfl) (.inr (.inl rfl))
    rw [hi, hj] at this
    exact edge_eq_iff.2 (.inl this)
  | refl p => rfl
  | symm p q _ h => exact h.symm
  | trans p q r _ _ h h' => exact h.trans h'

/-- An old corner is at the new vertex when its tetrahedron went over. -/
theorem splitVertex_inl_eq_none {t : K.Tet} {a : Fin 4} :
    splitVertex (.inl t : K.SplitTet v X) a = none ↔ t ∈ X ∧ K.vertex t a = v := by
  change (if t ∈ X ∧ K.vertex t a = v then none else some (K.vertex t a)) = none ↔ _
  simp

/-- Edges after the split are known by their names. -/
theorem splitEdge_eq_iff {T T' : K.SplitTet v X} {a b a' b' : Fin 4} (h : a ≠ b) (h' : a' ≠ b') :
    (split hX eS).edge T a b = (split hX eS).edge T' a' b' ↔
      splitEdge T a b = splitEdge T' a' b' := by
  simp only [split, splitData, dif_neg h, dif_neg h', Subtype.mk.injEq]

/-- The name of the new edge. -/
theorem splitEdge_inr (p : K.CutSide v X) : splitEdge (.inr p) p.1.2.2 p.1.2.1 = .inr () := by
  simp [splitEdge, p.2.2.2.1]

include hC in
/-- **The split complex** has the edges and vertices that its gluings make, when the complex has
and the sides by which the set looks out form one circle. -/
theorem isGlued_split (hK : IsGlued K) : IsGlued (split hX eS) where
  edge_eq T a b h T' a' b' h' e := by
    rcases exists_edge_inl (hX := hX) (eS := eS) T a b h with ⟨t, x, y, hxy, hx⟩ | ⟨p, hp⟩ <;>
      rcases exists_edge_inl (hX := hX) (eS := eS) T' a' b' h' with
        ⟨t', x', y', hxy', hx'⟩ | ⟨p', hp'⟩
    · have he := (splitEdge_eq_iff hxy hxy').1
        ((edge_eq_of_eq hx).trans (e.trans (edge_eq_of_eq hx').symm))
      obtain ⟨h1, h2⟩ := Prod.mk.inj (Sum.inl_injective he)
      refine hx.symm.trans (Eq.trans (edge_eq_iff.2 ?_) hx')
      exact (edge_eq_iff.1 (hK.edge_eq _ _ _ hxy _ _ _ hxy' h1)).imp
        (endPair_inl_eq hC · (decide_eq_decide.1 h2))
        (endPair_inl_eq hC · ((decide_eq_decide.1 h2).trans (by rw [or_comm])))
    · have he := (splitEdge_eq_iff hxy p'.2.2.2.1).1
        ((edge_eq_of_eq hx).trans (e.trans (edge_eq_of_eq hp').symm))
      rw [splitEdge_inr] at he
      exact absurd he Sum.inl_ne_inr
    · have he := (splitEdge_eq_iff p.2.2.2.1 hxy').1
        ((edge_eq_of_eq hp).trans (e.trans (edge_eq_of_eq hx').symm))
      rw [splitEdge_inr] at he
      exact absurd he Sum.inr_ne_inl
    · exact hp.symm.trans ((edge_inr_eq hC p p').trans hp')
  vertex_eq T a T' a' e := by
    obtain ⟨t, x, hx⟩ := exists_vertex_inl (hX := hX) (eS := eS) T a
    obtain ⟨t', x', hx'⟩ := exists_vertex_inl (hX := hX) (eS := eS) T' a'
    have hv : splitVertex (.inl t) x = splitVertex (.inl t') x' :=
      (vertex_eq_of_eq hx).trans (e.trans (vertex_eq_of_eq hx').symm)
    rw [← hx, ← hx']
    have h1 : K.vertex t x = K.vertex t' x' := by
      rw [← getD_splitVertex (v := v) (X := X), hv, getD_splitVertex]
    refine ((splitGluing hX eS).vertex_eq_vertex_iff (.inl t, x) (.inl t', x')).2
      (endPair_inl_eq hC (((LinkedComplexes.gluing K).vertex_eq_vertex_iff (t, x) (t', x')).1
        (hK.vertex_eq _ _ _ _ h1)) ?_)
    rw [or_self, or_self, ← splitVertex_inl_eq_none, hv, splitVertex_inl_eq_none]

end Published3.Links.VertexSplits
