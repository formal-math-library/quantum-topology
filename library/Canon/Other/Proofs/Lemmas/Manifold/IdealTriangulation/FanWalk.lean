import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.CornerWalk
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.CuspFan
import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.EdgeVectors

/-!
# The path of an edge through the fans at its ends

Walking clockwise round a vertex from a boundary side one meets the corners of a fan from the
last one on, and crosses their sides. So a path through the faces between two boundary sides
whose lift joins the cusps at the two ends of an edge, entering and leaving at the vertices that
follow the two sides, runs through one fan, crosses the edge and runs through the other fan. Its
numbers of crossings are the exponents of the shifted edge.

## Main results

* `Canon.IdealTriangulation.CornerWalk.ncard_reachable`
* `Canon.IdealTriangulation.CrossesAlong.ncard_and_turn_of_edge_cusps`
-/

noncomputable section

open Set Filter Relation
open scoped Topology

namespace Canon.IdealTriangulation

variable {S : MarkedSurface} {T : IdealTriangulation S}

/-- A side of one face only is glued to no other side. -/
lemma eq_of_side_eq_of_isBoundary {p q : Fin T.numFaces × Fin 3}
    (hq : (T.edge (T.side q.1 q.2)).IsBoundary) (h : T.side p.1 p.2 = T.side q.1 q.2) : p = q := by
  obtain ⟨r, hr⟩ := ncard_eq_one.1 ((T.gluing_isBoundaryEdge_iff _).2 hq)
  exact (hr.subset (show p ∈ T.gluing.incidences (T.side q.1 q.2) from h) : p = r).trans
    (hr.subset (show q ∈ T.gluing.incidences (T.side q.1 q.2) from rfl) : q = r).symm

/-- Joined lists of sides multiply their words in the opposite order. -/
lemma sidesWord_append (T : IdealTriangulation S) (H K : List (Fin T.numFaces × Fin 3)) :
    T.sidesWord (H ++ K) = T.sidesWord K * T.sidesWord H := by
  simp [sidesWord]

namespace CornerWalk

variable {d : Bool} {s t u s' : Fin T.numFaces × Fin 3} {H K : List (Fin T.numFaces × Fin 3)}

/-- A walk followed by a path through the faces is such a path. -/
lemma crossesTo_append (h : T.CornerWalk d s H u)
    (he : T.side s'.1 s'.2 = T.side (cornerExit d u).1 (cornerExit d u).2)
    (hne : s' ≠ cornerExit d u) (hK : T.CrossesTo (fun _ => 1) s' K t) :
    T.CrossesTo (fun _ => 1) s (H ++ cornerExit d u :: K) t := by
  induction h with
  | refl s => exact .cross rfl (cornerExit_ne d s).symm Nat.one_pos he hne hK
  | @cross s s'' H u he' hne' _ ih =>
    exact .cross rfl (cornerExit_ne d s).symm Nat.one_pos he' hne' (ih he hne)

/-- A walk that ends in a boundary side has no step. -/
lemma eq_nil_of_isBoundary (h : T.CornerWalk d s H u)
    (hu : (T.edge (T.side u.1 u.2)).IsBoundary) : H = [] ∧ u = s := by
  rcases h.eq_nil_or_snoc with h | ⟨H', t', -, -, he, hne⟩
  · exact h
  · exact absurd (eq_of_side_eq_of_isBoundary hu he.symm).symm hne

/-- A walk run backwards turns the other way round the same vertex. -/
lemma exists_reverse (h : T.CornerWalk true s H u) :
    ∃ H' u', T.CornerWalk false (cornerExit true u) H' u' ∧ cornerExit false u' = s ∧
      T.sidesWord H' = (T.sidesWord H)⁻¹ ∧
      H'.map (fun p => T.side p.1 p.2) = (H.map fun p => T.side p.1 p.2).reverse := by
  have hback : ∀ p : Fin T.numFaces × Fin 3, cornerExit false (cornerExit true p) = p :=
    fun p => Prod.ext rfl ((show ∀ k : Fin 3, k + 1 + 2 = k by decide) p.2)
  induction h with
  | refl s => exact ⟨[], cornerExit true s, .refl _, hback s, by simp [sidesWord,
      ← FreeGroup.one_eq_mk], rfl⟩
  | @cross s s' H u he hne _ ih =>
    obtain ⟨H', u', hw, hu', hword, hmap⟩ := ih
    refine ⟨H' ++ [cornerExit false u'], cornerExit true s,
      hw.snoc (u := cornerExit true s) (by rw [hu']; exact he.symm) (by rw [hu']; exact hne.symm),
      hback s, ?_, ?_⟩
    · rw [hu', sidesWord, List.reverse_append, List.map_append, List.reverse_singleton,
        List.map_singleton, ← FreeGroup.mul_mk, ← T.inv_sideWeight_mul_sideWeight hne.symm he.symm]
      rw [show FreeGroup.mk (H'.reverse.map T.exitLetter) = T.sidesWord H' from rfl, hword,
        T.sidesWord_cons, ← T.inv_sideWeight_mul_sideWeight hne he, mul_inv_rev, mul_inv_rev,
        inv_inv]
    · simp [hmap, hu', he]

/-- The corners reached from the end of a walk round a vertex in the clockwise sense are those of
the walk and those reached from its start, so the sides ending them count as its crossed sides. -/
theorem ncard_reachable (hc : ∀ c, ¬TransGen T.gluing.NextCorner c c)
    (h : T.CornerWalk true s H u) (e : Fin T.numEdges) :
    {q | ReflTransGen T.gluing.NextCorner u q ∧ T.side q.1 q.2 = e}.ncard =
      {q | ReflTransGen T.gluing.NextCorner s q ∧ T.side q.1 q.2 = e}.ncard +
        (H.map fun p => T.side p.1 p.2).count e := by
  classical
  induction h with
  | refl s => simp
  | @cross s s' H u he hne _ ih =>
    have hn : T.gluing.NextCorner s' s := ⟨he.symm, Ne.symm hne⟩
    rw [ih]
    have key : ∀ q, ReflTransGen T.gluing.NextCorner s' q ↔
        q = s' ∨ ReflTransGen T.gluing.NextCorner s q := fun q => by
      refine ⟨fun hq => ?_, ?_⟩
      · rcases hq.cases_head with rfl | ⟨b, hb, hbq⟩
        · exact .inl rfl
        · exact .inr (T.gluing.nextCorner_rightUnique hb hn ▸ hbq)
      · rintro (rfl | hq)
        exacts [.refl, hq.head hn]
    have hnot : ¬ReflTransGen T.gluing.NextCorner s s' := fun h' => hc s' (.head' hn h')
    have hes : T.side s'.1 s'.2 = T.side (cornerExit true s).1 (cornerExit true s).2 := he
    by_cases hse : T.side s'.1 s'.2 = e
    · have : {q | ReflTransGen T.gluing.NextCorner s' q ∧ T.side q.1 q.2 = e} =
          insert s' {q | ReflTransGen T.gluing.NextCorner s q ∧ T.side q.1 q.2 = e} := by
        ext q
        simp only [mem_ofPred_eq, mem_insert_iff, key]
        refine ⟨fun ⟨a, b⟩ => a.imp_right fun a => ⟨a, b⟩, ?_⟩
        rintro (rfl | ⟨a, b⟩)
        exacts [⟨.inl rfl, hse⟩, ⟨.inr a, b⟩]
      rw [this, ncard_insert_of_notMem (fun h' => hnot h'.1) (toFinite _), List.map_cons,
        ← hes, hse, List.count_cons_self]
      omega
    · have : {q | ReflTransGen T.gluing.NextCorner s' q ∧ T.side q.1 q.2 = e} =
          {q | ReflTransGen T.gluing.NextCorner s q ∧ T.side q.1 q.2 = e} := by
        ext q
        simp only [mem_ofPred_eq, key]
        refine and_congr_left fun hq => or_iff_right ?_
        rintro rfl
        exact hse hq
      rw [this, List.map_cons, ← hes, List.count_cons_of_ne hse]

/-- From the end of a walk round a vertex that starts at a boundary side one reaches the corners of
the walk, and their last sides count as the boundary side and the crossed sides. -/
theorem ncard_reachable_of_isBoundary (hc : ∀ c, ¬TransGen T.gluing.NextCorner c c)
    (hs : (T.edge (T.side s.1 s.2)).IsBoundary) (h : T.CornerWalk true s H u)
    (e : Fin T.numEdges) :
    {q | ReflTransGen T.gluing.NextCorner u q ∧ T.side q.1 q.2 = e}.ncard =
      ((T.side s.1 s.2) :: H.map fun p => T.side p.1 p.2).count e := by
  classical
  rw [h.ncard_reachable hc e]
  have key : ∀ q, ReflTransGen T.gluing.NextCorner s q ↔ q = s := fun q => by
    refine ⟨fun hq => ?_, fun hq => hq ▸ .refl⟩
    rcases hq.cases_head with rfl | ⟨b, hb, -⟩
    · rfl
    · exact absurd (eq_of_side_eq_of_isBoundary hs (p := (b.1, b.2 + 1)) hb.1) hb.2
  by_cases hse : T.side s.1 s.2 = e
  · have : {q | ReflTransGen T.gluing.NextCorner s q ∧ T.side q.1 q.2 = e} = {s} := by
      ext q
      simp only [mem_ofPred_eq, key, mem_singleton_iff]
      exact and_iff_left_of_imp fun hq => hq ▸ hse
    rw [this, ncard_singleton, hse, List.count_cons_self]
    omega
  · have : {q | ReflTransGen T.gluing.NextCorner s q ∧ T.side q.1 q.2 = e} = ∅ := by
      ext q
      simp only [mem_ofPred_eq, key, mem_empty_iff_false, iff_false, not_and]
      rintro rfl
      exact hse
    rw [this, ncard_empty, List.count_cons_of_ne hse, zero_add]

end CornerWalk

namespace CrossesAlong

variable {γ : ℝ → S.carrier} {c : Fin T.numFaces × Fin 3 → ℕ} {a e : ℝ}
  {s t : Fin T.numFaces × Fin 3} {H H₁ H₂ : List (Fin T.numFaces × Fin 3)}

/-- A path through the faces is cut at a side it crosses. -/
lemma exists_split {x : Fin T.numFaces × Fin 3} (h : T.CrossesAlong γ c a s (H₁ ++ x :: H₂) e t) :
    ∃ b y, T.CrossesAlong γ c a s H₁ b x ∧ T.side y.1 y.2 = T.side x.1 x.2 ∧ y ≠ x ∧
      T.CrossesAlong γ c b y H₂ e t ∧ γ b ∈ T.skeleton := by
  induction H₁ generalizing a s with
  | nil =>
    cases h with
    | cross hr hc he hne h' =>
      exact ⟨_, _, .last hr hc, he, hne, h', .inr (mem_iUnion.2 ⟨_, hr.right_mem⟩)⟩
  | cons g H₁ ih =>
    cases h with
    | cross hr hc he hne h' =>
      obtain ⟨b, y, h₁, he', hne', h₂, hb⟩ := ih h'
      exact ⟨b, y, .cross hr hc he hne h₁, he', hne', h₂, hb⟩

/-- A path through the faces meets an edge as often as its list of sides contains it. -/
lemma ncard_times (h : T.CrossesAlong γ c a s H e t) (i : Fin T.numEdges) :
    {x | x ∈ Icc a e ∧ γ x ∈ (T.edge i).inner}.ncard =
      (T.side s.1 s.2 :: H.map (fun p => T.side p.1 p.2) ++ [T.side t.1 t.2]).count i := by
  classical
  have hedge : ∀ {x : ℝ} {j : Fin T.numEdges}, γ x ∈ (T.edge j).inner →
      (γ x ∈ (T.edge i).inner ↔ j = i) := fun {x j} hj =>
    ⟨fun hi => by_contra fun hne => (T.edge_disjoint hne).notMem_of_mem_left hj hi,
      fun hji => hji ▸ hj⟩
  have hin : ∀ {x : ℝ} {a b : ℝ} {s h : Fin T.numFaces × Fin 3}, T.TurnsAcross γ a b s h →
      x ∈ Ioo a b → γ x ∉ (T.edge i).inner := fun hr hx hi =>
    (T.disjoint_openFace_skeleton _).notMem_of_mem_left (hr.mapsTo hx)
      (.inr (mem_iUnion.2 ⟨i, hi⟩))
  suffices key : {x | x ∈ Icc a e ∧ γ x ∈ (T.edge i).inner}.Finite ∧
      {x | x ∈ Icc a e ∧ γ x ∈ (T.edge i).inner}.ncard =
        (T.side s.1 s.2 :: H.map (fun p => T.side p.1 p.2) ++ [T.side t.1 t.2]).count i from key.2
  induction h with
  | @last a e s t hr _ =>
    have : {x | x ∈ Icc a e ∧ γ x ∈ (T.edge i).inner} =
        {x | x = a ∧ T.side s.1 s.2 = i} ∪ {x | x = e ∧ T.side t.1 t.2 = i} := by
      ext x
      simp only [mem_ofPred_eq, mem_union]
      constructor
      · rintro ⟨hx, hxi⟩
        rcases hx.1.eq_or_lt with rfl | hax
        · exact .inl ⟨rfl, (hedge hr.left_mem).1 hxi⟩
        rcases hx.2.eq_or_lt with rfl | hxe
        · exact .inr ⟨rfl, (hedge hr.right_mem).1 hxi⟩
        exact absurd hxi (hin hr ⟨hax, hxe⟩)
      · rintro (⟨rfl, h'⟩ | ⟨rfl, h'⟩)
        · exact ⟨left_mem_Icc.2 hr.lt.le, (hedge hr.left_mem).2 h'⟩
        · exact ⟨right_mem_Icc.2 hr.lt.le, (hedge hr.right_mem).2 h'⟩
    rw [this]
    refine ⟨((finite_singleton a).subset fun x hx => hx.1).union
      ((finite_singleton e).subset fun x hx => hx.1), ?_⟩
    by_cases h₁ : T.side s.1 s.2 = i <;> by_cases h₂ : T.side t.1 t.2 = i <;>
      simp [h₁, h₂, ncard_pair hr.lt.ne']
  | @cross a b e s h s' H t hr _ he _ h' ih =>
    have : {x | x ∈ Icc a e ∧ γ x ∈ (T.edge i).inner} =
        {x | x = a ∧ T.side s.1 s.2 = i} ∪ {x | x ∈ Icc b e ∧ γ x ∈ (T.edge i).inner} := by
      ext x
      simp only [mem_ofPred_eq, mem_union]
      constructor
      · rintro ⟨hx, hxi⟩
        rcases hx.1.eq_or_lt with rfl | hax
        · exact .inl ⟨rfl, (hedge hr.left_mem).1 hxi⟩
        by_cases hxb : b ≤ x
        · exact .inr ⟨⟨hxb, hx.2⟩, hxi⟩
        exact absurd hxi (hin hr ⟨hax, not_le.1 hxb⟩)
      · rintro (⟨rfl, h''⟩ | ⟨hx, h''⟩)
        · exact ⟨left_mem_Icc.2 (hr.lt.trans h'.lt).le, (hedge hr.left_mem).2 h''⟩
        · exact ⟨⟨hr.lt.le.trans hx.1, hx.2⟩, h''⟩
    have ha : {x | x = a ∧ T.side s.1 s.2 = i}.Finite :=
      (finite_singleton a).subset fun x hx => hx.1
    rw [this]
    refine ⟨ha.union ih.1, ?_⟩
    rw [ncard_union_eq (by
      refine disjoint_left.2 fun x ⟨hxa, _⟩ hx => ?_
      subst hxa
      linarith [hx.1.1, hr.lt]) ha ih.1, ih.2, he]
    by_cases h₁ : T.side s.1 s.2 = i <;> simp [h₁, List.count_cons]; omega

end CrossesAlong

/-- A path through the faces turns round the vertex after the entering side up to a time and round
the vertex before it from then on. -/
def TurnsTwice (T : IdealTriangulation S) (γ : ℝ → S.carrier) (τ : ℝ) : Prop :=
  τ ∈ Icc (0 : ℝ) 1 ∧ γ τ ∈ T.skeleton ∧
    ∀ {x y : ℝ}, 0 ≤ x → x < y → y ≤ 1 → γ x ∈ T.skeleton → γ y ∈ T.skeleton →
      (∀ z ∈ Ioo x y, γ z ∉ T.skeleton) → ∀ {f g : Fin T.numFaces} {m n : Fin 3},
      (∀ᶠ z in 𝓝[>] x, γ z ∈ T.face f '' stdTriangleSector m) →
      (∀ᶠ z in 𝓝[<] y, γ z ∈ T.face g '' stdTriangleSector n) →
      (y ≤ τ → (g, n) = cornerExit true (f, m)) ∧ (τ ≤ x → (g, n) = cornerExit false (f, m))

/-- **A path through the faces between boundary sides, whose lift with the two pieces of the sides
after it joins the cusps at the ends of an edge, turns twice and crosses the edges as often as the
shifted edge.** -/
theorem CrossesAlong.ncard_and_turn_of_edge_cusps
    (hc : ∀ c, ¬TransGen T.gluing.NextCorner c c) {γ : ℝ → S.carrier}
    {c : Fin T.numFaces × Fin 3 → ℕ} {s t : Fin T.numFaces × Fin 3}
    {H : List (Fin T.numFaces × Fin 3)} (h : T.CrossesAlong γ c 0 s H 1 t)
    (hs : (T.edge (T.side s.1 s.2)).IsBoundary) (ht : (T.edge (T.side t.1 t.2)).IsBoundary)
    {f : Fin T.numFaces} {k : Fin 3} {x y : FreeGroup (Fin T.numEdges)}
    (hcusp : s(T.cuspMk T.freeSheets f k y, T.cuspMk T.freeSheets f (k + 1) y) =
      s(T.cuspMk T.freeSheets s.1 (s.2 + 1) x,
        T.cuspMk T.freeSheets t.1 (t.2 + 1) (T.sidesWord H * x))) :
    (∀ e, ({u | u ∈ Icc (0 : ℝ) 1 ∧ γ u ∈ (T.edge e).inner}.ncard : ℤ) =
      T.gluing.edgeVector (T.side f k) e) ∧ ∃ τ, T.TurnsTwice γ τ := by
  classical
  -- the walk from a boundary side to the corner before the end of a side
  have walk : ∀ {l : Fin T.numFaces × Fin 3} {g : Fin T.numFaces} {m : Fin 3}
      {x y : FreeGroup (Fin T.numEdges)}, (T.edge (T.side l.1 l.2)).IsBoundary →
      T.cuspMk T.freeSheets g m y = T.cuspMk T.freeSheets l.1 (l.2 + 1) x →
      ∃ K, T.CornerWalk true l K (g, m + 2) ∧ cornerExit true (g, m + 2) = (g, m) ∧
        y = T.sidesWord K * x := by
    intro l g m x y hl hm
    obtain ⟨K, ⟨u₁, u₂⟩, hw, rfl, hu, hy⟩ := exists_cornerWalk_of_cuspMk_eq (d := true) hl
      (show T.cuspMk T.freeSheets g m y =
        T.cuspMk T.freeSheets l.1 (cornerVertex true l) x from hm)
    obtain rfl : u₂ = m + 2 := by
      have := (show ∀ a b : Fin 3, a + 1 = b → a = b + 2 by decide) u₂ m hu
      exact this
    exact ⟨K, hw, Prod.ext rfl ((show ∀ a : Fin 3, a + 2 + 1 = a by decide) m), hy⟩
  have hfan : ∀ (i e : Fin T.numEdges) (A : Finset (Fin T.numFaces × Fin 3)),
      (∀ p : Fin T.numFaces × Fin 3, p ∈ A ↔ T.side p.1 (p.2 + 1) = i) →
      T.gluing.fanCount i e =
        ∑ p ∈ A, {q | ReflTransGen T.gluing.NextCorner p q ∧ T.side q.1 q.2 = e}.ncard := by
    intro i e A hA
    rw [TriangleGluing.fanCount, Finset.sum_congr rfl fun p _ => ncard_eq_toFinset_card' _,
      ← Finset.card_sigma, ncard_eq_toFinset_card']
    refine Finset.card_nbij' (fun p => ⟨p.1, p.2⟩) (fun p => (p.1, p.2)) ?_ ?_ (fun _ _ => rfl)
      fun _ _ => rfl
    · intro p hp
      simp only [coe_toFinset, mem_ofPred_eq] at hp
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, hA, coe_toFinset,
        mem_ofPred_eq]
      exact ⟨hp.2.1, hp.1, hp.2.2⟩
    · intro p hp
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, hA, coe_toFinset,
        mem_ofPred_eq] at hp
      simp only [coe_toFinset, mem_ofPred_eq]
      exact ⟨hp.2.1, hp.1, hp.2.2⟩
  have hbegins : ∀ {g : Fin T.numFaces} {m : Fin 3} {p : Fin T.numFaces × Fin 3},
      (p.1, p.2 + 1) = (g, m) ↔ p = (g, m + 2) := fun {g m p} => by
    obtain ⟨p₁, p₂⟩ := p
    simp only [Prod.mk.injEq]
    exact and_congr_right fun _ => (show ∀ a b : Fin 3, a + 1 = b ↔ a = b + 2 by decide) p₂ m
  have hskel : γ 0 ∈ T.skeleton ∧ γ 1 ∈ T.skeleton := by
    have first : ∀ {a e : ℝ} {s t : Fin T.numFaces × Fin 3} {H},
        T.CrossesAlong γ c a s H e t → γ a ∈ T.skeleton ∧ γ e ∈ T.skeleton := fun hp => by
      induction hp with
      | last hr =>
        exact ⟨.inr (mem_iUnion.2 ⟨_, hr.left_mem⟩), .inr (mem_iUnion.2 ⟨_, hr.right_mem⟩)⟩
      | cross hr _ _ _ _ ih => exact ⟨.inr (mem_iUnion.2 ⟨_, hr.left_mem⟩), ih.2⟩
    exact first h
  by_cases hi : (T.edge (T.side f k)).IsBoundary
  · -- one fan
    have hone : ∀ p, T.side p.1 p.2 = T.side f k ↔ p = (f, k) := fun p =>
      ⟨fun hp => eq_of_side_eq_of_isBoundary (q := (f, k)) hi hp, fun hp => hp ▸ rfl⟩
    have hA : ∀ p : Fin T.numFaces × Fin 3,
        p ∈ ({(f, k + 2)} : Finset (Fin T.numFaces × Fin 3)) ↔
          T.side p.1 (p.2 + 1) = T.side f k := fun p => by
      rw [Finset.mem_singleton, ← hbegins, ← hone (p.1, p.2 + 1)]
    have hlast : ∀ {l : Fin T.numFaces × Fin 3} {x y : FreeGroup (Fin T.numEdges)},
        (T.edge (T.side l.1 l.2)).IsBoundary →
        T.cuspMk T.freeSheets f (k + 1) y = T.cuspMk T.freeSheets l.1 (l.2 + 1) x →
        l = (f, k) ∧ y = x := by
      intro l x y hl hm
      obtain ⟨K, hw, -, hy⟩ := walk hl hm
      have hk : k + 1 + 2 = k := (show ∀ a : Fin 3, a + 1 + 2 = a by decide) k
      rw [hk] at hw
      obtain ⟨rfl, rfl⟩ := hw.eq_nil_of_isBoundary (u := (f, k)) hi
      exact ⟨rfl, by simpa [sidesWord, ← FreeGroup.one_eq_mk] using hy⟩
    rcases Sym2.eq_iff.1 hcusp with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · obtain ⟨K, hw, hx, hy⟩ := walk hs e₁
      obtain ⟨rfl, hyx⟩ := hlast ht e₂
      have hto : T.CrossesTo (fun _ => 1) s K (f, k) := hx ▸ hw.crossesTo
      obtain rfl := h.crossesTo.eq_of_sidesWord_eq hto
        (mul_right_cancel (hy.symm.trans hyx).symm)
      refine ⟨fun e => ?_, 1, ⟨zero_le_one, le_rfl⟩, hskel.2,
        fun hx' hxy hy' h₁ h₂ hoff _ _ _ _ hm hn =>
        ⟨fun _ => h.eq_cornerExit hw (.inl ((show ∀ a : Fin 3, a + 2 + 1 = a by decide) k)) hx' hxy
          hy' h₁ h₂ hoff hm hn, fun h' => absurd (hxy.trans_le hy') h'.not_gt⟩⟩
      rw [h.ncard_times, TriangleGluing.edgeVector, hfan _ _ _ hA, Finset.sum_singleton,
        hw.ncard_reachable_of_isBoundary hc hs, List.count_append]
      push_cast
      simp [List.count_singleton]
    · obtain ⟨rfl, hyx⟩ := hlast hs e₂
      obtain ⟨K, hw, hx, hy⟩ := walk ht e₁
      obtain ⟨K', u', hw', hu', hword, hmap⟩ := hw.exists_reverse
      rw [hx] at hw'
      have hto : T.CrossesTo (fun _ => 1) (f, k) K' t := hu' ▸ hw'.crossesTo
      obtain rfl := h.crossesTo.eq_of_sidesWord_eq hto (by
        rw [hword, eq_inv_iff_mul_eq_one]
        rw [hyx, ← mul_assoc] at hy
        exact mul_eq_one_comm.1 (mul_eq_right.1 hy.symm))
      refine ⟨fun e => ?_, 0, ⟨le_rfl, zero_le_one⟩, hskel.1,
        fun hx' hxy hy' h₁ h₂ hoff _ _ _ _ hm hn =>
        ⟨fun h' => absurd (hx'.trans_lt hxy) h'.not_gt, fun _ =>
          h.eq_cornerExit hw' (.inr ?_) hx' hxy hy' h₁ h₂ hoff hm hn⟩⟩
      · rw [h.ncard_times, TriangleGluing.edgeVector, hfan _ _ _ hA, Finset.sum_singleton,
          hw.ncard_reachable_of_isBoundary hc ht, List.count_append, hmap]
        simp only [List.count_cons, List.count_reverse, List.count_nil]
        push_cast
        simp
        ring_nf
      · rw [← hu']
        exact ((show ∀ a : Fin 3, a + 2 + 1 = a by decide) u'.2).symm
  · -- two fans, one on each side of the edge
    obtain ⟨q, hq, hqe⟩ : ∃ q, q ≠ (f, k) ∧ T.side q.1 q.2 = T.side f k := by
      by_contra hno
      push Not at hno
      exact hi ((T.gluing_isBoundaryEdge_iff _).1 (ncard_eq_one.2 ⟨(f, k), Set.ext fun p =>
        ⟨fun hp => by_contra fun hne => hno p hne hp, fun hp => hp ▸ rfl⟩⟩))
    -- orient the edge from the start
    obtain ⟨⟨g₁, k₁⟩, ⟨g₂, k₂⟩, z₁, z₂, hside, hne, e₁, e₂, hz, hik⟩ :
        ∃ (p₁ p₂ : Fin T.numFaces × Fin 3) (z₁ z₂ : FreeGroup (Fin T.numEdges)),
          T.side p₂.1 p₂.2 = T.side p₁.1 p₁.2 ∧ p₂ ≠ p₁ ∧
          T.cuspMk T.freeSheets p₁.1 p₁.2 z₁ = T.cuspMk T.freeSheets s.1 (s.2 + 1) x ∧
          T.cuspMk T.freeSheets p₂.1 p₂.2 z₂ =
            T.cuspMk T.freeSheets t.1 (t.2 + 1) (T.sidesWord H * x) ∧
          z₂ = (T.sideWeight p₂)⁻¹ * (T.sideWeight p₁ * z₁) ∧
          T.side p₁.1 p₁.2 = T.side f k := by
      set y' := (T.sideWeight q)⁻¹ * (T.sideWeight (f, k) * y) with hy'
      have hw : T.sideWeight (f, k) * y = T.sideWeight q * y' := by
        rw [hy', mul_inv_cancel_left]
      have hstart : T.cuspMk T.freeSheets f (k + 1) y = T.cuspMk T.freeSheets q.1 q.2 y' :=
        Quot.sound ⟨k, q.2, .inr rfl, .inl rfl, hqe.symm, (T.sideEnd_eq_of_side_eq hq hqe).symm,
          hw⟩
      rcases Sym2.eq_iff.1 hcusp with ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨(f, k), q, y, y', hqe, hq, a, hstart ▸ b, hy', rfl⟩
      · refine ⟨q, (f, k), y', y, hqe.symm, hq.symm, hstart ▸ b, a, ?_, hqe⟩
        rw [← hw, inv_mul_cancel_left]
    dsimp only at e₁ e₂ hside hik hz
    obtain ⟨K₁, hw₁, hx₁, hy₁⟩ := walk hs e₁
    obtain ⟨K₂, hw₂, hx₂, hy₂⟩ := walk ht e₂
    obtain ⟨K₂', u', hw₂', hu', hword, hmap⟩ := hw₂.exists_reverse
    rw [hx₂] at hw₂'
    have hto : T.CrossesTo (fun _ => 1) s (K₁ ++ (g₁, k₁) :: K₂') t :=
      hx₁ ▸ hw₁.crossesTo_append (by rw [hx₁]; exact hside) (by rw [hx₁]; exact hne)
        (hu' ▸ hw₂'.crossesTo)
    obtain rfl := h.crossesTo.eq_of_sidesWord_eq hto (by
      rw [sidesWord_append, sidesWord_cons, hword,
        ← T.inv_sideWeight_mul_sideWeight (h := (g₁, k₁)) (s := (g₂, k₂)) hne hside,
        mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq]
      refine mul_right_cancel (b := x) ?_
      rw [mul_assoc, ← hy₂, hz, hy₁, mul_assoc, mul_assoc])
    obtain ⟨b, ⟨y₁, y₂⟩, hfst, hye, hyne, hsnd, hb⟩ := h.exists_split
    obtain ⟨rfl, rfl⟩ : y₁ = g₂ ∧ y₂ = k₂ := Prod.mk.inj
      ((T.eq_or_eq_of_sides_eq hne hside hye).resolve_right hyne)
    refine ⟨fun e => ?_, b, ⟨hfst.lt.le, hsnd.lt.le⟩, hb,
      fun {x' y'} hx' hxy hy' h₁ h₂ hoff _ _ _ _ hm hn => ?_⟩
    · have hA : ∀ p : Fin T.numFaces × Fin 3,
          p ∈ ({(g₁, k₁ + 2), (y₁, y₂ + 2)} : Finset (Fin T.numFaces × Fin 3)) ↔
            T.side p.1 (p.2 + 1) = T.side f k := fun p => by
        rw [Finset.mem_insert, Finset.mem_singleton, ← hbegins, ← hbegins, ← hik]
        refine ⟨?_, fun hp => (T.eq_or_eq_of_sides_eq hne hside
          (r := (p.1, p.2 + 1)) hp).symm⟩
        rintro (e | e)
        · exact congrArg (fun r : Fin T.numFaces × Fin 3 => T.side r.1 r.2) e
        · exact (congrArg (fun r : Fin T.numFaces × Fin 3 => T.side r.1 r.2) e).trans hside
      rw [h.ncard_times, TriangleGluing.edgeVector, hfan _ _ _ hA,
        Finset.sum_pair (fun e' => hne.symm (Prod.ext (Prod.mk.inj e').1
          (add_right_cancel (Prod.mk.inj e').2))),
        hw₁.ncard_reachable_of_isBoundary hc hs, hw₂.ncard_reachable_of_isBoundary hc ht]
      simp only [List.map_append, List.map_cons, List.count_append, List.count_cons, hmap,
        List.count_reverse, List.count_nil, hik]
      push_cast
      simp
      ring_nf
    · refine ⟨fun hyb => hfst.eq_cornerExit hw₁ (.inl ?_) hx' hxy hyb h₁ h₂ hoff hm hn,
        fun hbx => hsnd.eq_cornerExit hw₂' (.inr ?_) hbx hxy hy' h₁ h₂ hoff hm hn⟩
      · exact (show ∀ a : Fin 3, a + 2 + 1 = a by decide) k₁
      · rw [← hu']
        exact ((show ∀ a : Fin 3, a + 2 + 1 = a by decide) u'.2).symm

end Canon.IdealTriangulation

end
