/-
Marks on two sides of one triangle.
-/
import Canon.Lemmas.Topology.TriangleGluing.Inner
import Canon.Lemmas.Topology.TriangleGluing.LowDegree

/-!
# Marks on two sides of a triangle

In a sphere of at least four triangles, marks on two sides of a triangle are related when the
smaller spheres have all their marks related.  The vertex to be removed is found outside the
triangle, and inside a loop if need be.
-/

open Equiv

namespace ClosedTriangleGluing

variable {α : Type} {L : ClosedTriangleGluing α}

/-- The sides have the same ends. -/
def SameEnds (L : ClosedTriangleGluing α) (s f : α × Fin 3) : Prop :=
  ∀ v, L.IsEnd v s ↔ L.IsEnd v f

/-- Sides on one edge have the same ends. -/
theorem OnEdge.sameEnds {s f : α × Fin 3} (h : L.OnEdge s f) : L.SameEnds s f :=
  fun _ => h.isEnd_iff.symm

/-- A loop-free vertex has positive degree. -/
theorem degree_pos [Finite α] (v : L.Vertex) : 0 < L.degree v := by
  obtain ⟨c, hc⟩ := L.exists_vertexAt v
  exact Nat.card_pos_iff.2 ⟨⟨⟨c, hc⟩⟩, inferInstance⟩

/-- The sides opposite a vertex of degree two have the same ends and are different edges. -/
theorem IsLoopFree.sameEnds_of_degree_eq_two [Finite α] {v : L.Vertex} (hv : L.IsLoopFree v)
    (hL : L.IsSphere) (h4 : 4 ≤ Nat.card α) (hd : L.degree v = 2) {c c' : α × Fin 3}
    (hc : L.vertexAt c = v) (hc' : L.vertexAt c' = v) (hne : c ≠ c') :
    L.SameEnds c c' ∧ ¬L.OnEdge c c' := by
  have key : ∀ c c', L.vertexAt c = v → L.vertexAt c' = v → c ≠ c' →
      ∀ w, L.IsEnd w c → L.IsEnd w c' := by
    rintro ⟨t, b⟩ ⟨u, b'⟩ hc hc' hne w ⟨x, hx, rfl⟩
    obtain ⟨a, hab, hax⟩ : ∃ a, a ≠ b ∧ a ≠ x := by
      have k : ∀ b x : Fin 3, ∃ a, a ≠ b ∧ a ≠ x := by decide
      exact k b x
    have hh := (L.vertexAt_map (t := t) hab).trans hc
    rcases eq_or_eq_of_degree_eq_two hd hc hc' hne hh with e | e
    · exact absurd (congrArg Prod.fst e) (hv.partner_ne_self hab hc (by omega))
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      simp only at e1 e2 hx
      refine ⟨L.map (t, a) x, fun h => ?_, ?_⟩
      · rw [← e2] at h
        exact hx ((L.map (t, a)).injective h)
      · simp only
        rw [← e1]
        exact L.vertexAt_map hax
  refine ⟨fun w => ⟨key c c' hc hc' hne w, key c' c hc' hc hne.symm w⟩, ?_⟩
  rintro (h | h)
  · exact hne h.symm
  · exact hv.opposite_ne_of_degree_eq_two hL h4 hd (t := c.1) (b := c.2) hc (h ▸ hc')

/-- The side opposite a vertex of degree one is a loop, and the two further sides of the triangle
across it have the same ends and are different edges. -/
theorem IsLoopFree.loop_of_degree_eq_one [Finite α] {v : L.Vertex}
    (hL : L.IsSphere) (h4 : 4 ≤ Nat.card α) (hd : L.degree v = 1) {t : α} {b : Fin 3}
    (hb : L.vertexAt (t, b) = v) :
    L.IsLoop (t, b) ∧ ∀ g g', g ≠ (L.partner (t, b)).2 → g' ≠ (L.partner (t, b)).2 → g ≠ g' →
      L.SameEnds ((L.partner (t, b)).1, g) ((L.partner (t, b)).1, g') ∧
      ¬L.OnEdge ((L.partner (t, b)).1, g) ((L.partner (t, b)).1, g') := by
  have huniq : ∀ c, L.vertexAt c = v → c = (t, b) := fun c hc => by
    rw [degree, Nat.card_eq_one_iff_unique] at hd
    exact congrArg Subtype.val (hd.1.elim ⟨c, hc⟩ ⟨(t, b), hb⟩)
  have hfold : ∀ a, a ≠ b → (L.partner (t, a)).1 = t ∧ L.map (t, a) b = b := fun a ha =>
    Prod.ext_iff.1 (huniq _ ((L.vertexAt_map ha).trans hb))
  obtain ⟨x, y, hxb, hyb, hxy⟩ : ∃ x y, x ≠ b ∧ y ≠ b ∧ x ≠ y := by
    have k : ∀ b : Fin 3, ∃ x y, x ≠ b ∧ y ≠ b ∧ x ≠ y := by decide
    exact k b
  have hloop : L.IsLoop (t, b) := by
    obtain ⟨h1, h2⟩ := hfold x hxb
    have hlab : (L.partner (t, x)).2 ≠ b := by
      have := L.map_ne (t := t) hxb
      rwa [h2] at this
    have hne : (L.partner (t, x)).2 ≠ x := fun h => L.partner_ne (t, x) (Prod.ext h1 h)
    have hy : L.map (t, x) y ≠ y := fun h => by
      have hself : L.map (t, x) x = y := by
        rw [L.map_self]
        have k : ∀ b x y l : Fin 3, x ≠ b → y ≠ b → x ≠ y → l ≠ b → l ≠ x → l = y := by decide
        exact k b x y _ hxb hyb hxy hlab hne
      exact hxy ((L.map (t, x)).injective (hself.trans h.symm))
    have hyb' : L.map (t, x) y ≠ b := fun h => hyb ((L.map (t, x)).injective (h.trans h2.symm))
    have hyx : L.map (t, x) y = x := by
      have k : ∀ b x y m : Fin 3, x ≠ b → y ≠ b → x ≠ y → m ≠ b → m ≠ y → m = x := by decide
      exact k b x y _ hxb hyb hxy hyb' hy
    have := L.vertexAt_map (t := t) hxy
    rw [h1, hyx] at this
    exact (isLoop_iff hxb.symm hyb.symm hxy).2 this
  refine ⟨hloop, fun g g' hg hg' hgg => ⟨?_, ?_⟩⟩
  · have hgv : L.vertexAt ((L.partner (t, b)).1, g) = L.vertexAt ((L.partner (t, b)).1, g') :=
      isLoop_partner.2 hloop _ _ ⟨g, hg.symm, rfl⟩ ⟨g', hg'.symm, rfl⟩
    have key : ∀ g g', g ≠ g' → L.vertexAt ((L.partner (t, b)).1, g) =
        L.vertexAt ((L.partner (t, b)).1, g') →
        ∀ w, L.IsEnd w ((L.partner (t, b)).1, g) → L.IsEnd w ((L.partner (t, b)).1, g') := by
      rintro g g' hne he w ⟨z, hz, rfl⟩
      by_cases hzg : z = g'
      · subst hzg
        exact ⟨g, hne.symm, he⟩
      · exact ⟨z, fun h => hzg h.symm, rfl⟩
    exact fun w => ⟨key g g' hgg hgv w, key g' g hgg.symm hgv.symm w⟩
  · intro h
    rcases h with h | h
    · exact hgg (congrArg Prod.snd h).symm
    · have hback : L.partner (L.partner (t, b)) = (t, b) := L.partner_partner _
      have := hL.card_le_two (t := t) (u := (L.partner (t, b)).1)
        (fun a => if ha : a = b then Or.inr (by rw [ha]) else Or.inl (hfold a ha).1)
        fun a => by
          have k : ∀ p g g' a : Fin 3, g ≠ p → g' ≠ p → g ≠ g' → a = p ∨ a = g ∨ a = g' := by decide
          rcases k _ g g' a hg hg' hgg with rfl | rfl | rfl
          · left
            rw [Prod.mk.eta, hback]
          · right
            rw [← h]
          · right
            rw [h, L.partner_partner]
      omega

variable {R : ∀ ⦃α : Type⦄, ClosedTriangleGluing α → Mark α → Mark α → Prop} {n : ℕ}

/-- Marks are related when a loop-free vertex is off their edges and has a free opposite side. -/
theorem IsMarkRelation.of_vertex (hR : IsMarkRelation R) (IH : SmallerRelated R n) (h4 : 4 ≤ n)
    [Finite α] (hL : L.IsSphere) (hn : Nat.card α = n) {v : L.Vertex} {m m' : Mark α}
    (hm : m.Valid) (hm' : m'.Valid) (hv : L.IsLoopFree v) (he : ¬L.IsEnd v m.1)
    (he' : ¬L.IsEnd v m'.1)
    (h2 : L.degree v = 2 → ∃ c, L.vertexAt c = v ∧ L.IsFree m m' c)
    (h1 : L.degree v = 1 → ∀ c, L.vertexAt c = v → L.IsFree m m' c ∧
      ∃ g, g ≠ (L.partner c).2 ∧ L.IsFree m m' ((L.partner c).1, g)) : R L m m' := by
  rcases Nat.lt_or_ge (L.degree v) 3 with hlt | hge
  · obtain h | h : L.degree v = 1 ∨ L.degree v = 2 := by
      have := degree_pos (L := L) v
      omega
    · obtain ⟨⟨t, b⟩, hb⟩ := L.exists_vertexAt v
      obtain ⟨hf, g, hg, hg'⟩ := h1 h _ hb
      exact hR.of_degree_eq_one IH h4 hL hn hv h hm hm' he he' hb hf hg hg'
    · obtain ⟨⟨t, b⟩, hb, hf⟩ := h2 h
      exact hR.of_degree_eq_two IH h4 hL hn hv h hm hm' he he' hb hf
  · exact hR.of_three_le_degree IH _ hL hn hv rfl hge hm hm' he he'

/-- A sphere of at least four triangles has a fourth vertex. -/
theorem IsSphere.exists_vertex_ne [Finite α] (hL : L.IsSphere) (h4 : 4 ≤ Nat.card α)
    (x y z : L.Vertex) : ∃ r, r ≠ x ∧ r ≠ y ∧ r ≠ z := by
  by_contra h
  push Not at h
  have hsub : (Set.univ : Set L.Vertex) ⊆ {x, y, z} := fun r _ => by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases h1 : r = x
    · exact Or.inl h1
    by_cases h2 : r = y
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (h r h1 h2))
  have h3 : ({x, y, z} : Set L.Vertex).ncard ≤ 3 :=
    (Set.ncard_insert_le _ _).trans (by
      have := Set.ncard_insert_le y ({z} : Set L.Vertex)
      rw [Set.ncard_singleton] at this
      omega)
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_univ] at this
  have := hL.euler
  omega

/-- Marks on two sides of a triangle with different ends, the second no loop, are related. -/
theorem IsMarkRelation.of_not_sameEnds (hR : IsMarkRelation R) (IH : SmallerRelated R n)
    (h4 : 4 ≤ n) [Finite α] (hL : L.IsSphere) (hn : Nat.card α = n) {t : α} {a a' : Fin 3}
    {b b' : Fin 3} (hb : b ≠ a) (hb' : b' ≠ a') (hnl : ¬L.IsLoop (t, a'))
    (hends : ¬L.SameEnds (t, a) (t, a')) : R L ((t, a), b) ((t, a'), b') := by
  classical
  have haa : a ≠ a' := fun h => hends (h ▸ fun _ => Iff.rfl)
  obtain ⟨a'', h3, h3'⟩ : ∃ a'' : Fin 3, a'' ≠ a ∧ a'' ≠ a' := by
    have k : ∀ a a' : Fin 3, ∃ x : Fin 3, x ≠ a ∧ x ≠ a' := by decide
    exact k a a'
  have hcases : ∀ x : Fin 3, x = a ∨ x = a' ∨ x = a'' := by
    have k : ∀ a a' a'' x : Fin 3, a ≠ a' → a'' ≠ a → a'' ≠ a' → x = a ∨ x = a' ∨ x = a'' := by
      decide
    exact fun x => k a a' a'' x haa h3 h3'
  obtain ⟨r, hr1, hr2, hr3⟩ := hL.exists_vertex_ne (hn ▸ h4) (L.vertexAt (t, a))
    (L.vertexAt (t, a'))
    (if L.IsLoop (t, a) then L.vertexAt (L.partner (t, a)) else L.vertexAt (t, a''))
  have hrt : ∀ x, L.vertexAt (t, x) ≠ r := by
    intro x
    rcases hcases x with rfl | rfl | rfl
    · exact hr1.symm
    · exact hr2.symm
    · by_cases hl : L.IsLoop (t, a)
      · rw [← (isLoop_iff haa h3.symm h3'.symm).1 hl]
        exact hr2.symm
      · rw [if_neg hl] at hr3
        exact hr3.symm
  suffices hw : ∃ w, L.IsLoopFree w ∧ (∀ x, L.vertexAt (t, x) ≠ w) ∧
      (L.IsLoop (t, a) → L.vertexAt (L.partner (t, a)) ≠ w) by
    obtain ⟨w, hw, hwt, hwd⟩ := hw
    have hne : ∀ x, ¬L.IsEnd w (t, x) := by
      rintro x ⟨y, -, hy⟩
      exact hwt y hy
    have hsame : ∀ f f', L.SameEnds f f' → ¬L.OnEdge f f' →
        ¬L.IsFree ((t, a), b) ((t, a'), b') f → ¬L.IsFree ((t, a), b) ((t, a'), b') f' → False := by
      intro f f' hs hne' hf hf'
      simp only [IsFree, not_and_or, not_not] at hf hf'
      rcases hf with hf | hf <;> rcases hf' with hf' | hf'
      · refine hne' ?_
        rcases hf with rfl | rfl
        exacts [hf', (onEdge_partner.2 hf'.symm).symm]
      · exact hends fun v => (hf.sameEnds v).trans ((hs v).trans (hf'.sameEnds v).symm)
      · exact hends fun v => (hf'.sameEnds v).trans ((hs v).symm.trans (hf.sameEnds v).symm)
      · refine hne' ?_
        rcases hf with rfl | rfl
        exacts [hf', (onEdge_partner.2 hf'.symm).symm]
    refine hR.of_vertex IH h4 hL hn hb hb' hw (hne a) (hne a') (fun hd => ?_) fun hd c hc => ?_
    · obtain ⟨x, y, hxy, -⟩ := Nat.card_eq_two_iff.1 hd
      have hne' : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
      by_contra hno
      push Not at hno
      obtain ⟨hs, he⟩ := hw.sameEnds_of_degree_eq_two hL (hn ▸ h4) hd x.2 y.2 hne'
      exact hsame _ _ hs he (hno _ x.2) (hno _ y.2)
    · obtain ⟨u, z⟩ := c
      obtain ⟨hloop, hfar⟩ := IsLoopFree.loop_of_degree_eq_one hL (hn ▸ h4) hd hc
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro h
        simp only [OnEdge] at h
        have hl : L.IsLoop (t, a) := by
          rcases h with h | h
          · exact h ▸ hloop
          · exact isLoop_partner.1 (h ▸ hloop)
        rcases h with h | h
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
          exact hwt _ hc
        · exact hwd hl (h ▸ hc)
      · intro h
        simp only [OnEdge] at h
        rcases h with h | h
        · exact hnl (h ▸ hloop)
        · exact hnl (isLoop_partner.1 (h ▸ hloop))
      · obtain ⟨g, g', hg, hg', hgg⟩ : ∃ g g', g ≠ (L.partner (u, z)).2 ∧
            g' ≠ (L.partner (u, z)).2 ∧ g ≠ g' := by
          have k : ∀ p : Fin 3, ∃ x y, x ≠ p ∧ y ≠ p ∧ x ≠ y := by decide
          exact k _
        by_contra hno
        push Not at hno
        obtain ⟨hs, he⟩ := hfar g g' hg hg' hgg
        exact hsame _ _ hs he (hno g hg) (hno g' hg')
  by_cases hfree : L.IsLoopFree r
  · refine ⟨r, hfree, hrt, fun hl h => ?_⟩
    rw [if_pos hl] at hr3
    exact hr3 h.symm
  · simp only [IsLoopFree, not_forall] at hfree
    obtain ⟨u, c, c', hc, hc', hne⟩ := hfree
    obtain ⟨z, hz, hz'⟩ : ∃ z : Fin 3, z ≠ c ∧ z ≠ c' := by
      have k : ∀ c c' : Fin 3, ∃ x : Fin 3, x ≠ c ∧ x ≠ c' := by decide
      exact k c c'
    have hf : L.IsLoop (u, z) := (isLoop_iff hz hz' hne).2 (hc.trans hc'.symm)
    have hend : ∀ f, L.OnEdge (u, z) f → L.IsEnd r f := fun f h => h.isEnd_iff.2 ⟨c, hz, hc⟩
    obtain ⟨S, hfS, hpS, hbS⟩ := hL.exists_side_set hf
    obtain ⟨S', f', hl', hf'S, hb', hedge, htS⟩ : ∃ S' : Set α, ∃ f', L.IsLoop f' ∧ f'.1 ∉ S' ∧
        (∀ g, ¬(g.1 ∈ S' ↔ (L.partner g).1 ∈ S') ↔ L.OnEdge f' g) ∧
        (∀ g, L.OnEdge f' g → L.OnEdge (u, z) g) ∧ t ∉ S' := by
      by_cases ht : t ∈ S
      · refine ⟨Sᶜ, L.partner (u, z), isLoop_partner.2 hf, by simpa using hpS, fun g => ?_,
          fun g hg => by simpa [OnEdge, L.partner_partner, or_comm] using hg, by simpa using ht⟩
        rw [Set.mem_compl_iff, Set.mem_compl_iff, not_iff_not, hbS g]
        simp [OnEdge, L.partner_partner, or_comm]
      · exact ⟨S, (u, z), hf, hfS, hbS, fun _ h => h, ht⟩
    obtain ⟨w, hw, hwS⟩ := hL.exists_inner S' hl' hf'S hb'
    refine ⟨w, hw, fun x h => htS (hwS (t, x) h), fun _ h => ?_⟩
    have hin := hwS _ h
    obtain ⟨y, hy, hyv⟩ := hend _ (hedge _ ((hb' (t, a)).1 fun i => htS (i.2 hin)))
    exact hrt y hyv

end ClosedTriangleGluing
