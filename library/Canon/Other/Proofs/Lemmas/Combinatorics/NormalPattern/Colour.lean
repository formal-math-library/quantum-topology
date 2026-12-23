import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.DeleteAcyclic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort

/-!
# Two-colourings of the boundary of a tetrahedron by closed curves of a pattern

A set of points of one tetrahedron closed under the arcs of its triangles meets every rim evenly,
so it divides the boundary sphere into two colours. Arcs outside the set keep the colour; along
the arcs of all points together the colour fixes an orientation of every closed curve.
-/

namespace Canon.TetraComplex

variable {V : Type*} [LinearOrder V] {K : TetraComplex V}

/-- A set of points of a tetrahedron that is closed under the arcs in its triangles. -/
structure Pattern.IsClosedIn (P : K.Pattern) (s : Finset V) (C : Finset (Finset V × ℤ)) : Prop where
  mem_pts : ∀ x ∈ C, x ∈ P.pts
  subset : ∀ x ∈ C, x.1 ⊆ s
  partner_mem : ∀ x ∈ C, ∀ F ∈ K.trianglesAt x.1, F ⊆ s → P.partner F x ∈ C

/-- The colour of a vertex: the points met on the edge from the least vertex, mod 2. -/
def vertexColour (s : Finset V) (C : Finset (Finset V × ℤ)) (v : V) : ZMod 2 :=
  if h : s.Nonempty then (({c ∈ C | c.1 = {s.min' h, v}}.card : ℕ) : ZMod 2) else 0

/-- The colour just before a point, going up along its edge. -/
def pointColour (s : Finset V) (C : Finset (Finset V × ℤ)) (x : Finset V × ℤ) : ZMod 2 :=
  (if h : x.1.Nonempty then vertexColour s C (x.1.min' h) else 0) +
    (({c ∈ C | c.1 = x.1 ∧ c.2 < x.2}.card : ℕ) : ZMod 2)

/-- Mod 2, how many ends of a side lie below the opposite vertex: one exactly when the rim runs
down along that side. -/
def descent (F e : Finset V) : ZMod 2 :=
  ∑ r ∈ F \ e, ∑ u ∈ e, if u < r then 1 else 0

/-- The sign of a triangle on the boundary of a tetrahedron, mod 2. -/
def faceSign (s F : Finset V) : ZMod 2 := ∑ r ∈ s \ F, ∑ u ∈ F, if u < r then 1 else 0

/-- Two triangles of a tetrahedron induce opposite directions on their common side. -/
theorem faceSign_add_descent {s e F G : Finset V} (hs : s.card = 4) (he : e.card = 2)
    (hF : e ⊆ F ∧ F ⊆ s ∧ F.card = 3) (hG : e ⊆ G ∧ G ⊆ s ∧ G.card = 3) (hne : F ≠ G) :
    faceSign s F + descent F e + (faceSign s G + descent G e) = 1 := by
  obtain ⟨r, hr⟩ := Finset.card_eq_one.1 (show (F \ e).card = 1 by
    rw [Finset.card_sdiff_of_subset hF.1]; omega)
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 (show (G \ e).card = 1 by
    rw [Finset.card_sdiff_of_subset hG.1]; omega)
  have hr' : r ∈ F \ e := by simp [hr]
  have ht' : t ∈ G \ e := by simp [ht]
  rw [Finset.mem_sdiff] at hr' ht'
  have hFe : F = insert r e := by
    rw [Finset.insert_eq, ← hr, Finset.sdiff_union_of_subset hF.1]
  have hGe : G = insert t e := by
    rw [Finset.insert_eq, ← ht, Finset.sdiff_union_of_subset hG.1]
  have hrt : r ≠ t := fun h => hne (by rw [hFe, hGe, h])
  have hsF : s \ F = {t} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · simp [hG.2.1 ht'.1, hFe, Ne.symm hrt, ht'.2]
    · rw [Finset.card_sdiff_of_subset hF.2.1]; simp; omega
  have hsG : s \ G = {r} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · simp [hF.2.1 hr'.1, hGe, hrt, hr'.2]
    · rw [Finset.card_sdiff_of_subset hG.2.1]; simp; omega
  simp only [faceSign, descent, hsF, hsG, hr, ht, Finset.sum_singleton]
  rw [hFe, hGe, Finset.sum_insert hr'.2, Finset.sum_insert ht'.2]
  have hone : (if r < t then (1 : ZMod 2) else 0) + (if t < r then 1 else 0) = 1 := by
    rcases hrt.lt_or_gt with h | h <;> simp [h, h.not_gt]
  have hcancel : ∀ A B c d : ZMod 2, c + A + B + (d + B + A) = c + d := by decide
  rw [hcancel]
  exact hone

namespace Pattern

variable {P : K.Pattern} {s : Finset V} {C : Finset (Finset V × ℤ)}

/-- Closed sets meet every rim of their tetrahedron evenly. -/
theorem IsClosedIn.even_rim (hC : P.IsClosedIn s C) {F : Finset V} (hF : F ∈ K.triangles)
    (hFs : F ⊆ s) : (({c ∈ C | c.1 ⊆ F}.card : ℕ) : ZMod 2) = 0 := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  refine Finset.sum_involution (fun c _ => P.partner F c) (fun _ _ => CharTwo.add_self_eq_zero _)
    ?_ ?_ ?_
  · intro c hc _
    rw [Finset.mem_filter] at hc
    exact P.partner_ne F hF c (hC.mem_pts c hc.1) hc.2
  · intro c hc
    rw [Finset.mem_filter] at hc ⊢
    exact ⟨hC.partner_mem c hc.1 F (Finset.mem_filter.2 ⟨hF, hc.2⟩) hFs,
      P.partner_subset F hF c (hC.mem_pts c hc.1) hc.2⟩
  · intro c hc
    rw [Finset.mem_filter] at hc
    exact P.partner_partner F hF c (hC.mem_pts c hc.1) hc.2

omit [LinearOrder V] in
/-- The pairs in a set of three are the three sides. -/
theorem subset_three_iff [DecidableEq V] {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {e : Finset V} (he : e.card = 2) :
    e ⊆ {a, b, c} ↔ e = {a, b} ∨ e = {b, c} ∨ e = {a, c} := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 he
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
      Finset.mem_singleton] at h
    rcases h with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;>
      simp_all [Finset.pair_comm]
  · rintro (rfl | rfl | rfl) <;> simp [Finset.insert_subset_iff]

/-- The count on a rim splits over the three sides. -/
theorem card_filter_rim (hC : ∀ x ∈ C, x ∈ P.pts) {a b c : V} (hab : a < b) (hbc : b < c) :
    {x ∈ C | x.1 ⊆ {a, b, c}}.card =
      {x ∈ C | x.1 = {a, b}}.card + {x ∈ C | x.1 = {b, c}}.card + {x ∈ C | x.1 = {a, c}}.card := by
  have hac := hab.trans hbc
  rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hx, h⟩
      rcases (subset_three_iff hab.ne hac.ne hbc.ne (P.card_fst (hC x hx))).1 h with h | h | h <;>
        simp [hx, h]
    · rintro ((⟨hx, h⟩ | ⟨hx, h⟩) | ⟨hx, h⟩) <;>
        simp [hx, h, Finset.insert_subset_iff]
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter, Finset.mem_union] at hx hx'
    rcases hx with ⟨-, h⟩ | ⟨-, h⟩
    · have : b ∈ ({a, c} : Finset V) := hx'.2 ▸ h ▸ by simp
      simp [hab.ne', hbc.ne] at this
    · have : b ∈ ({a, c} : Finset V) := hx'.2 ▸ h ▸ by simp
      simp [hab.ne', hbc.ne] at this
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter] at hx hx'
    have : c ∈ ({a, b} : Finset V) := hx.2 ▸ hx'.2 ▸ by simp
    simp [hac.ne', hbc.ne'] at this

/-- Along an edge the colour changes once at every point of the set. -/
theorem IsClosedIn.vertexColour_add (hC : P.IsClosedIn s C) (hs : s ∈ K.tets) {p q : V}
    (hp : p ∈ s) (hq : q ∈ s) (hpq : p < q) :
    vertexColour s C p + (({c ∈ C | c.1 = {p, q}}.card : ℕ) : ZMod 2) = vertexColour s C q := by
  have hne : s.Nonempty := ⟨p, hp⟩
  simp only [vertexColour, dif_pos hne]
  generalize hm : s.min' hne = m
  have hmp : m ≤ p := hm ▸ Finset.min'_le _ _ hp
  have hms : m ∈ s := hm ▸ Finset.min'_mem _ _
  rcases hmp.eq_or_lt with rfl | hlt
  · have : {c ∈ C | c.1 = ({m, m} : Finset V)} = ∅ := Finset.filter_eq_empty_iff.2 fun c hc h => by
      have := P.card_fst (hC.mem_pts c hc)
      simp [h] at this
    simp only [this, Finset.card_empty, Nat.cast_zero, zero_add]
  · have hsub : ({m, p, q} : Finset V) ⊆ s := by simp [Finset.insert_subset_iff, hms, hp, hq]
    have htri : ({m, p, q} : Finset V) ∈ K.triangles := K.mem_triangles.2 ⟨s, hs, hsub,
      Finset.card_eq_three.2 ⟨m, p, q, hlt.ne, (hlt.trans hpq).ne, hpq.ne, rfl⟩⟩
    have h := hC.even_rim htri hsub
    rw [card_filter_rim hC.mem_pts hlt hpq, Nat.cast_add, Nat.cast_add] at h
    exact CharTwo.add_eq_zero.1 h

/-- The points of a set before a given one on a rim through it, mod 2. -/
theorem IsClosedIn.sum_before (hC : P.IsClosedIn s C) (hs : s ∈ K.tets) {F : Finset V}
    (hF : F ∈ K.triangles) (hFs : F ⊆ s) {x : Finset V × ℤ} (hx : x ∈ P.pts) (hxF : x.1 ⊆ F) :
    ∑ c ∈ C with c.1 ⊆ F, before F c x + (if h : F.Nonempty then vertexColour s C (F.min' h) else 0)
      = pointColour s C x + (if x ∈ C then descent F x.1 else 0) := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hbc, hF'⟩ : ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a < b ∧ b < c ∧
      F = {a, b, c} := by
    have h3 := card_of_mem_triangles hF
    obtain ⟨f, hf⟩ : ∃ f : Fin 3 ≃o F, f = F.orderIsoOfFin h3 := ⟨_, rfl⟩
    refine ⟨f 0, hFs (f 0).2, f 1, hFs (f 1).2, f 2, hFs (f 2).2, f.strictMono (by decide),
      f.strictMono (by decide), ?_⟩
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hv => ?_, ?_⟩
    · obtain ⟨i, hi⟩ := f.surjective ⟨v, hv⟩
      have hv' : (f i : V) = v := by rw [hi]
      fin_cases i <;> simp_all
    · rintro (rfl | rfl | rfl) <;> exact Subtype.property _
  subst hF'
  have hac := hab.trans hbc
  have hmin : (if h : ({a, b, c} : Finset V).Nonempty then
      vertexColour s C (({a, b, c} : Finset V).min' h) else 0) = vertexColour s C a := by
    rw [dif_pos (by simp)]
    congr 1
    refine le_antisymm (Finset.min'_le _ _ (by simp)) (Finset.le_min' _ _ _ ?_)
    simp [hab.le, hac.le]
  have vab := hC.vertexColour_add hs ha hb hab
  have vbc := hC.vertexColour_add hs hb hc hbc
  have hrim := hC.even_rim hF hFs
  rw [card_filter_rim hC.mem_pts hab hbc, Nat.cast_add, Nat.cast_add] at hrim
  have hsum : ∑ c' ∈ C with c'.1 ⊆ ({a, b, c} : Finset V), before {a, b, c} c' x =
      (({c' ∈ C | c'.1 ⊆ ({a, b, c} : Finset V) ∧
        rimKey {a, b, c} c' < rimKey {a, b, c} x}.card : ℕ) : ZMod 2) := by
    simp only [before]
    rw [Finset.sum_boole, Finset.filter_filter]
  rw [hsum, hmin]
  have dab : descent ({a, b, c} : Finset V) {a, b} = 0 := by
    have : ({a, b, c} : Finset V) \ {a, b} = {c} := by ext v; aesop
    simp [descent, this, Finset.sum_pair hab.ne, hac, hbc, CharTwo.add_self_eq_zero]
  have dbc : descent ({a, b, c} : Finset V) {b, c} = 0 := by
    have : ({a, b, c} : Finset V) \ {b, c} = {a} := by ext v; aesop
    simp [descent, this, Finset.sum_pair hbc.ne, hab.not_gt, hac.not_gt]
  have dac : descent ({a, b, c} : Finset V) {a, c} = 1 := by
    have : ({a, b, c} : Finset V) \ {a, c} = {b} := by ext v; aesop
    simp [descent, this, Finset.sum_pair hac.ne, hab, hbc.not_gt]
  have key : ∀ c' : Finset V × ℤ, (c'.1 = {a, b} → rimKey {a, b, c} c' = toLex (0, c'.2)) ∧
      (c'.1 = {b, c} → rimKey {a, b, c} c' = toLex (1, c'.2)) ∧
      (c'.1 = {a, c} → rimKey {a, b, c} c' = toLex (2, -c'.2)) := by
    intro c'
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      simp [rimKey, h, hab.ne, hac.ne, hbc.ne, hab.ne', hac.ne', hbc.ne', hab.le, hac.le, hbc.le,
        hab.not_ge, hac.not_ge, hbc.not_ge]
  have hpc : ∀ p q : V, p < q → x.1 = {p, q} → pointColour s C x =
      vertexColour s C p + (({c' ∈ C | c'.1 = {p, q} ∧ c'.2 < x.2}.card : ℕ) : ZMod 2) := by
    intro p q hpq h
    obtain ⟨e, i⟩ := x
    obtain rfl : e = {p, q} := h
    rw [pointColour, dif_pos (by simp)]
    congr 2
    exact le_antisymm (Finset.min'_le _ _ (by simp)) (Finset.le_min' _ _ _ (by simp [hpq.le]))
  rcases (subset_three_iff hab.ne hac.ne hbc.ne (P.card_fst hx)).1 hxF with h | h | h
  · rw [hpc a b hab h, h, dab, ite_self, add_zero, add_comm]
    congr 2
    refine congrArg Finset.card (Finset.filter_congr fun c' hc' => ?_)
    constructor
    · rintro ⟨hsub, hlt⟩
      rcases (subset_three_iff hab.ne hac.ne hbc.ne
        (P.card_fst (hC.mem_pts c' hc'))).1 hsub with h' | h' | h' <;>
        simp [(key c').1, (key c').2.1, (key c').2.2, (key x).1 h, h', Prod.Lex.lt_iff] at hlt ⊢ <;>
        omega
    · rintro ⟨h', hlt⟩
      exact ⟨by simp [h', Finset.insert_subset_iff],
        by simp [(key c').1 h', (key x).1 h, Prod.Lex.lt_iff, hlt]⟩
  · rw [hpc b c hbc h, h, dbc, ite_self, add_zero, ← vab, add_comm, add_assoc, ← Nat.cast_add]
    congr 2
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun y hy hy' => by
      simp only [Finset.mem_filter] at hy hy'
      have : c ∈ ({a, b} : Finset V) := hy.2 ▸ hy'.2.1 ▸ by simp
      simp [hac.ne', hbc.ne'] at this), ← Finset.filter_or]
    refine congrArg Finset.card (Finset.filter_congr fun c' hc' => ?_)
    constructor
    · rintro ⟨hsub, hlt⟩
      rcases (subset_three_iff hab.ne hac.ne hbc.ne
        (P.card_fst (hC.mem_pts c' hc'))).1 hsub with h' | h' | h' <;>
        simp [(key c').1, (key c').2.1, (key c').2.2, (key x).2.1 h, h',
          Prod.Lex.lt_iff] at hlt ⊢ <;>
        omega
    · rintro (h' | ⟨h', hlt⟩)
      · exact ⟨by simp [h', Finset.insert_subset_iff],
          by simp [(key c').1 h', (key x).2.1 h, Prod.Lex.lt_iff]⟩
      · exact ⟨by simp [h', Finset.insert_subset_iff],
          by simp [(key c').2.1 h', (key x).2.1 h, Prod.Lex.lt_iff, hlt]⟩
  · rw [hpc a c hac h, h, dac]
    let lo := {c' ∈ C | c'.1 = ({a, c} : Finset V) ∧ c'.2 < x.2}
    let hi := {c' ∈ C | c'.1 = ({a, c} : Finset V) ∧ x.2 < c'.2}
    have hall : ({c' ∈ C | c'.1 = ({a, c} : Finset V)}.card : ℕ) =
        lo.card + hi.card + (if x ∈ C then 1 else 0) := by
      rw [show (if x ∈ C then 1 else 0) = {c' ∈ C | c' = x}.card by
        simp [Finset.filter_eq', apply_ite Finset.card], ← Finset.card_union_of_disjoint,
        ← Finset.card_union_of_disjoint]
      · refine congrArg Finset.card ?_
        ext y
        simp only [lo, hi, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hy, hy'⟩
          rcases lt_trichotomy y.2 x.2 with hl | hl | hl
          · exact Or.inl (Or.inl ⟨hy, hy', hl⟩)
          · exact Or.inr ⟨hy, Prod.ext (hy'.trans h.symm) hl⟩
          · exact Or.inl (Or.inr ⟨hy, hy', hl⟩)
        · rintro ((⟨hy, hy', -⟩ | ⟨hy, hy', -⟩) | ⟨hy, rfl⟩)
          exacts [⟨hy, hy'⟩, ⟨hy, hy'⟩, ⟨hy, h⟩]
      · simp only [lo, hi, Finset.disjoint_left, Finset.mem_union, Finset.mem_filter]
        rintro y (⟨-, -, hl⟩ | ⟨-, -, hl⟩) ⟨-, rfl⟩ <;> omega
      · simp only [lo, hi, Finset.disjoint_left, Finset.mem_filter]
        rintro y ⟨-, -, hl⟩ ⟨-, -, hl'⟩
        omega
    rw [hall] at hrim
    have hlhs : {c' ∈ C | c'.1 ⊆ ({a, b, c} : Finset V) ∧
        rimKey {a, b, c} c' < rimKey {a, b, c} x}.card =
        {c' ∈ C | c'.1 = {a, b}}.card + {c' ∈ C | c'.1 = {b, c}}.card + hi.card := by
      rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
      · refine congrArg Finset.card ?_
        ext y
        simp only [hi, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hy, hsub, hlt⟩
          rcases (subset_three_iff hab.ne hac.ne hbc.ne
            (P.card_fst (hC.mem_pts y hy))).1 hsub with h' | h' | h' <;>
            simp [(key y).2.2, (key x).2.2 h, hy, h', Prod.Lex.lt_iff] at hlt ⊢ <;> omega
        · rintro ((⟨hy, h'⟩ | ⟨hy, h'⟩) | ⟨hy, h', hlt⟩)
          · exact ⟨hy, by simp [h', Finset.insert_subset_iff],
              by simp [(key y).1 h', (key x).2.2 h, Prod.Lex.lt_iff]⟩
          · exact ⟨hy, by simp [h', Finset.insert_subset_iff],
              by simp [(key y).2.1 h', (key x).2.2 h, Prod.Lex.lt_iff]⟩
          · exact ⟨hy, by simp [h', Finset.insert_subset_iff],
              by simp [(key y).2.2 h', (key x).2.2 h, Prod.Lex.lt_iff, hlt]⟩
      · simp only [hi, Finset.disjoint_left, Finset.mem_union, Finset.mem_filter]
        rintro y (⟨-, hy⟩ | ⟨-, hy⟩) ⟨-, hy', -⟩
        · have : b ∈ ({a, c} : Finset V) := hy' ▸ hy ▸ by simp
          simp [hab.ne', hbc.ne] at this
        · have : b ∈ ({a, c} : Finset V) := hy' ▸ hy ▸ by simp
          simp [hab.ne', hbc.ne] at this
      · simp only [Finset.disjoint_left, Finset.mem_filter]
        rintro y ⟨-, hy⟩ ⟨-, hy'⟩
        have : c ∈ ({a, b} : Finset V) := hy ▸ hy' ▸ by simp
        simp [hac.ne', hbc.ne'] at this
    rw [hlhs]
    simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hrim ⊢
    have solve : ∀ A B L H u v : ZMod 2, A + B + (L + H + u) = 0 →
        A + B + H + v = v + L + u := by decide
    exact solve _ _ _ _ _ _ hrim

/-- Outside a closed set an arc keeps the colour. -/
theorem IsClosedIn.pointColour_partner (hC : P.IsClosedIn s C) (hs : s ∈ K.tets) {F : Finset V}
    {x : Finset V × ℤ} (hi : P.IsIncidence F x) (hFs : F ⊆ s) (hx : x ∉ C) :
    pointColour s C (P.partner F x) = pointColour s C x := by
  have hy : P.partner F x ∉ C := fun h => hx <| by
    simpa [hi.partner_partner] using hC.partner_mem _ h F
      (Finset.mem_filter.2 ⟨hi.1, hi.partner.2.2⟩) hFs
  have h₁ := hC.sum_before hs hi.1 hFs hi.2.1 hi.2.2
  have h₂ := hC.sum_before hs hi.1 hFs hi.partner.2.1 hi.partner.2.2
  rw [if_neg hx, add_zero] at h₁
  rw [if_neg hy, add_zero] at h₂
  rw [← h₁, ← h₂]
  refine congrArg (· + _) (CharTwo.add_eq_zero.1 ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_involution (fun c _ => P.partner F c) ?_ ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_filter] at hc
    have h := P.noncrossing F hi.1 c (hC.mem_pts c hc.1) hc.2 x hi.2.1 hi.2.2
      (fun e => hx (e ▸ hc.1)) (fun e => hx (e ▸ hC.partner_mem c hc.1 F
        (Finset.mem_filter.2 ⟨hi.1, hc.2⟩) hFs))
    have solve : ∀ A B C D : ZMod 2, A + B + C + D = 0 → C + A + (D + B) = 0 := by decide
    exact solve _ _ _ _ h
  · intro c hc _
    rw [Finset.mem_filter] at hc
    exact P.partner_ne F hi.1 c (hC.mem_pts c hc.1) hc.2
  · intro c hc
    rw [Finset.mem_filter] at hc ⊢
    exact ⟨hC.partner_mem c hc.1 F (Finset.mem_filter.2 ⟨hi.1, hc.2⟩) hFs,
      P.partner_subset F hi.1 c (hC.mem_pts c hc.1) hc.2⟩
  · intro c hc
    rw [Finset.mem_filter] at hc
    exact P.partner_partner F hi.1 c (hC.mem_pts c hc.1) hc.2

/-- Inside a closed set an arc exchanges the two sides. -/
theorem IsClosedIn.side_partner (hC : P.IsClosedIn s C) (hs : s ∈ K.tets) {F : Finset V}
    {x : Finset V × ℤ} (hi : P.IsIncidence F x) (hFs : F ⊆ s) (hx : x ∈ C) :
    pointColour s C (P.partner F x) + descent F (P.partner F x).1 =
      pointColour s C x + descent F x.1 + 1 := by
  have hy : P.partner F x ∈ C := hC.partner_mem x hx F (Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩) hFs
  have h₁ := hC.sum_before hs hi.1 hFs hi.2.1 hi.2.2
  have h₂ := hC.sum_before hs hi.1 hFs hi.partner.2.1 hi.partner.2.2
  rw [if_pos hx] at h₁
  rw [if_pos hy] at h₂
  rw [← h₁, ← h₂]
  let y := P.partner F x
  have hsub : ({x, y} : Finset _) ⊆ {c ∈ C | c.1 ⊆ F} := by
    simp [Finset.insert_subset_iff, hx, hi.2.2, hy, hi.partner.2.2, y]
  have hrest : ∑ c ∈ {c ∈ C | c.1 ⊆ F} \ {x, y}, (before F c x + before F c y) = 0 := by
    refine Finset.sum_involution (fun c _ => P.partner F c) ?_ ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        not_or] at hc
      have h := P.noncrossing F hi.1 c (hC.mem_pts c hc.1.1) hc.1.2 x hi.2.1 hi.2.2
        (fun e => hc.2.1 e.symm) (fun e => hc.2.2 (by
          simp only [y, e, P.partner_partner F hi.1 c (hC.mem_pts c hc.1.1) hc.1.2]))
      have solve : ∀ A B C D : ZMod 2, A + B + C + D = 0 → A + C + (B + D) = 0 := by decide
      exact solve _ _ _ _ h
    · intro c hc _
      simp only [Finset.mem_sdiff, Finset.mem_filter] at hc
      exact P.partner_ne F hi.1 c (hC.mem_pts c hc.1.1) hc.1.2
    · intro c hc
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        not_or] at hc ⊢
      have hci : P.IsIncidence F c := ⟨hi.1, hC.mem_pts c hc.1.1, hc.1.2⟩
      exact ⟨⟨hC.partner_mem c hc.1.1 F (Finset.mem_filter.2 ⟨hi.1, hc.1.2⟩) hFs,
        hci.partner.2.2⟩, fun e => hc.2.2 (by simp only [y, ← e, hci.partner_partner]),
        fun e => hc.2.1 (hci.partner_inj hi e)⟩
    · intro c hc
      simp only [Finset.mem_sdiff, Finset.mem_filter] at hc
      exact P.partner_partner F hi.1 c (hC.mem_pts c hc.1.1) hc.1.2
  rw [← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub, Finset.sum_pair hi.partner_ne.symm,
    Finset.sum_pair hi.partner_ne.symm]
  have hself : ∀ z, before F z z = 0 := fun z => by simp [before]
  have hxy := before_add_before (card_of_mem_triangles hi.1) hi.2.2 (P.card_fst hi.2.1)
    hi.partner.2.2 (P.card_fst hi.partner.2.1) hi.partner_ne.symm
  rw [Finset.sum_add_distrib] at hrest
  simp only [hself, add_zero, zero_add]
  have solve : ∀ A B p q k : ZMod 2, A + B = 0 → p + q = 1 →
      B + p + k = A + q + k + 1 := by decide
  exact solve _ _ _ _ _ hrest hxy

end Pattern

end Canon.TetraComplex
