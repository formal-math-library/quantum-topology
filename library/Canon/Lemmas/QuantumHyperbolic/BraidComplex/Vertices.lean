/-
The vertices of the complex of a closed braid glued to a space.
-/
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Gluing
import Canon.QuantumHyperbolic.DTriangulation
import Canon.Lemmas.TuraevViro.GluedTetrahedra

/-!
# The vertices of the glued complex of a closed braid

A homeomorphism of the glued complex with a space `M` makes it a triangulation of `M`.  Its
vertices are the two poles and the two points of each crossing, so there are `2 + 2 L` of them
when every two neighbouring strands cross, and the two ends of every edge are distinct.

## Main definitions

* `QuantumHyperbolic.BraidComplex.tri`: the triangulation.
* `QuantumHyperbolic.BraidComplex.interpolate`: the affine extension of a function of the
  numbers of the vertices.

## Main results

* `QuantumHyperbolic.BraidComplex.meetsSlot_induction`: going along a slot from edge to edge.
* `QuantumHyperbolic.BraidComplex.card_vertex`: the number of vertices.
-/

noncomputable section

open TuraevViro
open scoped Classical

namespace QuantumHyperbolic.BraidComplex

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The corner at an end with the bit `b`. -/
def cornerOf (h : End w) (b : Bool) : Fin w.length × Bool × Bool :=
  (h.1, b, bif b then h.2.2 else h.2.1)

/-- A property of crossings which passes along the edges of a slot reaches every crossing at the
slot. -/
theorem meetsSlot_induction {K : ℕ} {P : Fin w.length → Prop} {c c' : Fin w.length}
    (hc : MeetsSlot w c K) (hc' : MeetsSlot w c' K) (h0 : P c)
    (hstep : ∀ e : Edge w, slot w (source w e) = K → P e.1 → P (target w e).1) : P c' := by
  have main : ∀ d c, MeetsSlot w c K → later w c d = c' → P c → P c' := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro c hc hd h
      rcases Nat.eq_zero_or_pos d with rfl | hd0
      · rw [later_zero] at hd; exact hd ▸ h
      obtain ⟨i, hi⟩ : ∃ i, slot w (source w (c, i)) = K := by
        rcases hc with hg | hg
        · exact ⟨false, by simp [slot, source, hg]⟩
        · exact ⟨true, by simp [slot, source, hg]⟩
      have hle : offset w (c, i) ≤ d := by
        by_contra hlt
        exact not_meetsSlot_of_lt w (c, i) hd0 (not_le.1 hlt) (hd.symm ▸ hi.symm ▸ hc')
      have hpos := one_le_offset w (c, i)
      refine ih (d - offset w (c, i)) (by omega) (target w (c, i)).1
        (hi ▸ meetsSlot_later_offset w (c, i)) ?_ (hstep _ hi h)
      rw [target_fst, later_later, Nat.add_sub_cancel' hle, hd]
  refine main (c'.val + w.length - c.val) c hc (Fin.ext ?_) h0
  show (c.val + (c'.val + w.length - c.val)) % w.length = c'.val
  rw [Nat.add_sub_cancel' (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt c'.isLt]

/-- A property of crossings which passes along all edges reaches every crossing, if neighbouring
strands cross. -/
theorem crossing_induction (hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k) {P : Fin w.length → Prop}
    (hstep : ∀ e : Edge w, P e.1 ↔ P (target w e).1) (c c' : Fin w.length) (h : P c) : P c' := by
  have share : ∀ K c c', MeetsSlot w c K → MeetsSlot w c' K → P c → P c' := fun K c c' hc hc' hP =>
    meetsSlot_induction w hc hc' hP fun e _ he => (hstep e).1 he
  have hlt : ∀ c : Fin w.length, gen w c + 1 < n := gen_succ_lt
  obtain ⟨c₀, h₀⟩ := hgen 0 (by have := hlt c; omega)
  have key : ∀ k c, gen w c = k → (P c ↔ P c₀) := by
    intro k
    induction k with
    | zero =>
      exact fun c hc => ⟨share 0 c c₀ (Or.inl hc) (Or.inl h₀), share 0 c₀ c (Or.inl h₀) (Or.inl hc)⟩
    | succ k ih =>
      intro c hc
      obtain ⟨c', hc'⟩ := hgen k (by have := hlt c; omega)
      rw [← ih c' hc']
      exact ⟨share (k + 1) c c' (Or.inl hc) (Or.inr (by omega)),
        share (k + 1) c' c (Or.inr (by omega)) (Or.inl hc)⟩
  exact (key _ c' rfl).2 ((key _ c rfl).1 h)

variable {M : Type*} [TopologicalSpace M]
  (φ : GluedSpace (side w) (perm w) (fun _ _ => False) ≃ₜ M)

/-- The complex as a triangulation of the space onto which it is glued. -/
def tri : GluedTetrahedra M where
  Tet := Tet w
  Face := Face w
  side := side w
  perm := perm w
  perm_apex := perm_apex w
  ideal _ _ := False
  ideal_perm _ _ _ := Iff.rfl
  homeo := φ

/-- No vertex is ideal. -/
theorem not_ideal : ∀ t a, ¬ (tri w φ).ideal t a := fun _ _ => id

/-- The affine extension of a function of the numbers of the vertices to the glued complex. -/
def interpolate (g : ℕ → ℂ) : M → ℂ := fun p =>
  Quot.lift (fun q : Σ _ : Tet w, truncatedTetrahedron (fun _ => False) =>
      ∑ k, ((q.2.1 k : ℝ) : ℂ) * g (code w q.1 k))
    (fun p q ⟨f, hp, h0, hq, he⟩ => by
      rw [← Equiv.sum_comp (perm w f) fun k => ((q.2.1 k : ℝ) : ℂ) * g (code w q.1 k)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [show q.2.1 (perm w f b) = p.2.1 b by rw [he]; simp]
      by_cases hb : b = (side w (f, false)).2
      · subst hb; simp [h0]
      · rw [hp, hq, code_perm w f hb])
    (φ.symm p)

/-- The extension takes at a vertex the value at its number. -/
theorem interpolate_corner (g : ℕ → ℂ) (t : Tet w) (a : Fin 4) :
    interpolate w φ g (corner (tri w φ) (not_ideal w φ) t a) = g (code w t a) := by
  have e : φ.symm (corner (tri w φ) (not_ideal w φ) t a) = Quot.mk _ ⟨t, ⟨Pi.single a 1,
      single_mem_stdSimplex ℝ a, fun _ h => h.elim⟩⟩ := φ.symm_apply_apply _
  rw [interpolate, e]
  show ∑ k, ((Pi.single a 1 : Fin 4 → ℝ) k : ℂ) * g (code w t k) = _
  simp [Pi.single_apply, apply_ite Complex.ofReal, ite_mul, Finset.sum_ite_eq']

/-- Vertices with different numbers are different points. -/
theorem code_eq_of_corner_eq {t t' : Tet w} {a a' : Fin 4}
    (h : corner (tri w φ) (not_ideal w φ) t a = corner (tri w φ) (not_ideal w φ) t' a') :
    code w t a = code w t' a' := by
  have h' := congrArg (interpolate w φ fun k => (k : ℂ)) h
  rw [interpolate_corner, interpolate_corner] at h'
  exact_mod_cast h'

/-- The two ends of every edge are different points. -/
theorem corner_ne (t : Tet w) (a b : Fin 4) (hab : a ≠ b) :
    corner (tri w φ) (not_ideal w φ) t a ≠ corner (tri w φ) (not_ideal w φ) t b := fun h =>
  hab ((strictMono_code w t).injective (code_eq_of_corner_eq w φ h))

/-- The vertex of a place of a tetrahedron. -/
def vertexAt (t : Tet w) (a : Fin 4) : (tri w φ).Vertex := Quot.mk _ ⟨(t, a), id⟩

/-- Places with one number on the two sides of a face are one vertex. -/
theorem vertexAt_eq_of_side (f : Face w) {b b' : Fin 4} (hb : b ≠ (side w (f, false)).2)
    (hc : code w (side w (f, true)).1 b' = code w (side w (f, false)).1 b) :
    vertexAt w φ (side w (f, false)).1 b = vertexAt w φ (side w (f, true)).1 b' := by
  obtain rfl : b' = perm w f b :=
    (strictMono_code w _).injective (hc.trans (code_perm w f hb).symm)
  exact Quot.sound ⟨f, rfl, hb, rfl⟩

/-- The place among the last two of the point over or under of a crossing. -/
def pointPlace (o : Bool) : Fin 4 := bif o then 3 else 2

/-- A pole of a corner is that of the tetrahedron of the edge beside it. -/
theorem vertexAt_pole_corner (h : End w) (i : Bool) {a : Fin 4} (ha : a = 0 ∨ a = 1) :
    vertexAt w φ (.inl (cornerOf w h (i == h.2.2))) a =
      vertexAt w φ (.inr (edgeAt w h, i)) a := by
  refine vertexAt_eq_of_side w φ (.atPoles h i) ?_ ?_
  · rcases ha with rfl | rfl <;> cases ho : isOver w h <;> simp [side, toSide, ho]
  · obtain ⟨h0, h1⟩ := code_zero_one w (side w (Face.atPoles h i, true)).1
    obtain ⟨h0', h1'⟩ := code_zero_one w (side w (Face.atPoles h i, false)).1
    rcases ha with rfl | rfl
    exacts [h0.trans h0'.symm, h1.trans h1'.symm]

/-- The poles of the two sides of an edge are one. -/
theorem vertexAt_pole_edge (e : Edge w) {a : Fin 4} (ha : a = 0 ∨ a = 1) (s : Bool) :
    vertexAt w φ (.inr (e, s)) a = vertexAt w φ (.inr (e, false)) a := by
  cases s
  · rfl
  refine (vertexAt_eq_of_side w φ (.atEdge e (decide (a = 0))) ?_ ?_).symm
  · rcases ha with rfl | rfl <;> simp [side, toSide]
  · rfl

/-- The corners at a crossing share the poles. -/
theorem vertexAt_pole_cornerOf (h : End w) (b : Bool) {a : Fin 4} (ha : a = 0 ∨ a = 1) :
    vertexAt w φ (.inl (cornerOf w h b)) a = vertexAt w φ (.inr (edgeAt w h, false)) a := by
  have h1 := vertexAt_pole_corner w φ h (b == h.2.2) ha
  rw [show ((b == h.2.2) == h.2.2) = b by cases b <;> cases h.2.2 <;> rfl] at h1
  rw [h1, vertexAt_pole_edge w φ _ ha]

/-- All corners at a crossing have one upper and one lower pole. -/
theorem vertexAt_pole_crossing (k : Fin w.length × Bool × Bool) {a : Fin 4}
    (ha : a = 0 ∨ a = 1) :
    vertexAt w φ (.inl k) a = vertexAt w φ (.inl (k.1, false, false)) a := by
  obtain ⟨c, b, v⟩ := k
  have key : ∀ l i, vertexAt w φ (.inl (c, false, l)) a = vertexAt w φ (.inl (c, true, i)) a :=
    fun l i => (vertexAt_pole_cornerOf w φ (c, l, i) false ha).trans
      (vertexAt_pole_cornerOf w φ (c, l, i) true ha).symm
  cases b
  · exact (key v false).trans (key false false).symm
  · exact (key false v).symm

/-- All tetrahedra share the poles. -/
theorem vertexAt_pole (hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k) (c₀ : Fin w.length) (t : Tet w)
    {a : Fin 4} (ha : a = 0 ∨ a = 1) :
    vertexAt w φ t a = vertexAt w φ (.inl (c₀, false, false)) a := by
  have hend : ∀ h : End w, vertexAt w φ (.inr (edgeAt w h, false)) a =
      vertexAt w φ (.inl (h.1, false, false)) a := fun h =>
    (vertexAt_pole_cornerOf w φ h false ha).symm.trans (vertexAt_pole_crossing w φ _ ha)
  have hc : ∀ c, vertexAt w φ (.inl (c, false, false)) a =
      vertexAt w φ (.inl (c₀, false, false)) a := fun c => by
    refine crossing_induction w hgen (P := fun c => vertexAt w φ (.inl (c, false, false)) a =
      vertexAt w φ (.inl (c₀, false, false)) a) (fun e => ?_) c₀ c rfl
    rw [← hend (target w e), edgeAt_target, ← edgeAt_source w e, hend (source w e)]
    rfl
  rcases t with k | ⟨e, s⟩
  · exact (vertexAt_pole_crossing w φ k ha).trans (hc _)
  · rw [vertexAt_pole_edge w φ e ha, ← edgeAt_source w e, hend]
    exact hc _

/-- The corners at a crossing share its two points. -/
theorem vertexAt_point_crossing (k : Fin w.length × Bool × Bool) (o : Bool) :
    vertexAt w φ (.inl k) (pointPlace o) =
      vertexAt w φ (.inl (k.1, false, false)) (pointPlace o) := by
  obtain ⟨c, b, v⟩ := k
  have key : ∀ l i, vertexAt w φ (.inl (c, false, l)) (pointPlace o) =
      vertexAt w φ (.inl (c, true, i)) (pointPlace o) := fun l i => by
    refine vertexAt_eq_of_side w φ (.atCrossing (c, l, i)) ?_ rfl
    cases o <;> cases ho : isOver w (c, l, i) <;> simp [side, toSide, pointPlace, ho]
  cases b
  · exact (key v false).trans (key false false).symm
  · exact (key false v).symm

/-- A point of a tetrahedron of an edge is the point of a crossing. -/
theorem vertexAt_point_edge (h : End w) (i : Bool) :
    vertexAt w φ (.inr (edgeAt w h, i)) (bif h.2.1 == reversed w (edgeAt w h) then 3 else 2) =
      vertexAt w φ (.inl (h.1, false, false)) (pointPlace (isOver w h)) := by
  refine Eq.trans ?_ (vertexAt_point_crossing w φ (cornerOf w h (i == h.2.2)) (isOver w h))
  refine (vertexAt_eq_of_side w φ (.atPoles h i) ?_ ?_).symm
  · cases ho : isOver w h <;> simp [side, toSide, pointPlace, ho]
  · show code w (.inr (edgeAt w h, i)) _ = code w (.inl (cornerOf w h (i == h.2.2))) _
    rw [code_edgeAt]
    cases ho : isOver w h <;> simp [pointPlace, code, endCode, cornerOf, ho]; omega

/-- The standard place of a number. -/
def standardVertex (c₀ : Fin w.length) (v : Fin (2 + 2 * w.length)) : Tet w × Fin 4 :=
  if h : v.val < 2 then (.inl (c₀, false, false), ⟨v.val % 2, by omega⟩)
  else (.inl (⟨(v.val - 2) / 2, by omega⟩, false, false), pointPlace (v.val % 2 == 1))

/-- The standard place has its number. -/
theorem code_standardVertex (c₀ : Fin w.length) (v : Fin (2 + 2 * w.length)) :
    code w (standardVertex w c₀ v).1 (standardVertex w c₀ v).2 = v.val := by
  unfold standardVertex
  split_ifs with h
  · obtain ⟨v, hv⟩ := v
    interval_cases v <;> rfl
  · rcases Nat.mod_two_eq_zero_or_one v.val with h2 | h2 <;> simp [code, pointPlace, h2] <;> omega

/-- Every place is the vertex of the standard place of its number. -/
theorem vertexAt_eq_standard (hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k) (c₀ : Fin w.length)
    (t : Tet w) (a : Fin 4) :
    vertexAt w φ t a = vertexAt w φ (standardVertex w c₀ ⟨code w t a, code_lt w t a⟩).1
      (standardVertex w c₀ ⟨code w t a, code_lt w t a⟩).2 := by
  set s := standardVertex w c₀ ⟨code w t a, code_lt w t a⟩ with hs
  by_cases hp : a = 0 ∨ a = 1
  · rw [vertexAt_pole w φ hgen c₀ t hp]
    obtain ⟨h0, h1⟩ := code_zero_one w t
    rcases hp with rfl | rfl <;> simp [hs, standardVertex, h0, h1]
  have key : ∀ (c : Fin w.length) (o : Bool), code w t a = 2 + 2 * c.val + o.toNat →
      s = (.inl (c, false, false), pointPlace o) := fun c o hc => by
    rw [hs, standardVertex, dif_neg (by simp only; omega)]
    cases o <;> simp only [Bool.toNat_false, Bool.toNat_true] at hc <;>
      simp [hc, pointPlace, Nat.add_mod]
    exact Fin.ext (by simp; omega)
  have ha : a = 2 ∨ a = 3 := by
    fin_cases a <;> simp_all
  rcases t with k | ⟨e, i⟩
  · obtain ⟨o, rfl⟩ : ∃ o, a = pointPlace o := by
      rcases ha with rfl | rfl
      exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
    rw [key k.1 o (by cases o <;> simp [code, pointPlace]; omega), vertexAt_point_crossing]
  · obtain ⟨h, he, hplace⟩ : ∃ h : End w, edgeAt w h = e ∧
        a = bif h.2.1 == reversed w (edgeAt w h) then 3 else 2 := by
      rcases ha with rfl | rfl <;> cases hr : reversed w e
      exacts [⟨source w e, rfl, by simp [source, edgeAt, hr]⟩,
        ⟨target w e, edgeAt_target w e, by simp [edgeAt_target, hr]⟩,
        ⟨target w e, edgeAt_target w e, by simp [edgeAt_target, hr]⟩,
        ⟨source w e, rfl, by simp [source, edgeAt, hr]⟩]
    subst he
    subst hplace
    rw [key h.1 (isOver w h) (code_edgeAt w h i), vertexAt_point_edge]

/-- There are two poles and two points at every crossing. -/
theorem card_vertex (hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k) (c₀ : Fin w.length) :
    Nat.card (tri w φ).Vertex = 2 + 2 * w.length := by
  let num : (tri w φ).Vertex → Fin (2 + 2 * w.length) :=
    Quot.lift (fun x => ⟨code w x.1.1 x.1.2, code_lt w _ _⟩) fun x y ⟨f, h1, h2, h3⟩ =>
      Fin.ext (by
        show code w x.1.1 x.1.2 = code w y.1.1 y.1.2
        rw [h3, h1]
        exact (code_perm w f h2).symm)
  refine (Nat.card_congr (Equiv.ofBijective num ⟨?_, fun v => ?_⟩)).trans (Nat.card_fin _)
  · rintro ⟨⟨⟨t, a⟩, h⟩⟩ ⟨⟨⟨t', a'⟩, h'⟩⟩ e
    show vertexAt w φ t a = vertexAt w φ t' a'
    rw [vertexAt_eq_standard w φ hgen c₀ t a, vertexAt_eq_standard w φ hgen c₀ t' a']
    rw [show (⟨code w t a, code_lt w t a⟩ : Fin _) = ⟨code w t' a', code_lt w t' a'⟩ from e]
  · exact ⟨vertexAt w φ (standardVertex w c₀ v).1 (standardVertex w c₀ v).2,
      Fin.ext (code_standardVertex w c₀ v)⟩

end QuantumHyperbolic.BraidComplex

end
