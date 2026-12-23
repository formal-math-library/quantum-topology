/-
All marks of a sphere made of triangles are related.
-/
import Canon.Lemmas.Topology.TriangleGluing.Atom

/-!
# All marks of a sphere are related

A mark relation relates any two marks of any sphere made of triangles.  Marks on two sides of one
triangle are related, also when its three corners are one vertex, and triangles are joined through
their sides.
-/

open Equiv

namespace ClosedTriangleGluing

variable {α : Type} {L : ClosedTriangleGluing α}
variable {R : ∀ ⦃α : Type⦄, ClosedTriangleGluing α → Mark α → Mark α → Prop} {n : ℕ}

/-- A loop and a side of its triangle that is no loop have different ends. -/
theorem not_sameEnds_loop {s f : α × Fin 3} (hs : L.IsLoop s) (hf : ¬L.IsLoop f) :
    ¬L.SameEnds s f :=
  fun h => hf fun v v' hv hv' => hs v v' ((h v).2 hv) ((h v').2 hv')

/-- Marks on two sides of a triangle with one vertex are related when the triangle across the
third side has the same single vertex. -/
theorem IsMarkRelation.of_all_one_vertex_of_eq (hR : IsMarkRelation R) (IH : SmallerRelated R n)
    (h4 : 4 ≤ n) [Finite α] (hL : L.IsSphere) (hn : Nat.card α = n) {t : α} {a a' o : Fin 3}
    {b b' : Fin 3} (hb : b ≠ a) (hb' : b' ≠ a') (haa : a ≠ a') (ho : o ≠ a) (ho' : o ≠ a')
    (hall : ∀ x y, L.vertexAt (t, x) = L.vertexAt (t, y))
    (hd : L.vertexAt (L.partner (t, o)) = L.vertexAt (t, o)) :
    R L ((t, a), b) ((t, a'), b') := by
  have hloop : ∀ x, L.IsLoop (t, x) := by
    rintro x _ _ ⟨y, -, rfl⟩ ⟨y', -, rfl⟩
    exact hall y y'
  have hTne : (L.partner (t, o)).1 ≠ t := hL.loop_ne_self (hloop o)
  have hT : ∀ y, L.vertexAt ((L.partner (t, o)).1, y) = L.vertexAt (t, o) := by
    intro y
    by_cases hy : y = (L.partner (t, o)).2
    · rw [hy]
      exact hd
    · obtain ⟨x, rfl⟩ := (L.map (t, o)).surjective y
      have hx : o ≠ x := fun h => hy (by rw [← L.map_self (t, o), ← h])
      exact (L.vertexAt_map hx).trans (hall x o)
  obtain ⟨p, hp⟩ : ∃ p, p ≠ (L.partner (t, o)).2 :=
    ⟨(L.partner (t, o)).2 + 1, by generalize (L.partner (t, o)).2 = x; revert x; decide⟩
  have hploop : L.IsLoop ((L.partner (t, o)).1, p) := by
    rintro _ _ ⟨y, -, rfl⟩ ⟨y', -, rfl⟩
    exact (hT y).trans (hT y').symm
  obtain ⟨S, hTS, -, hbS⟩ := hL.exists_side_set hploop
  have htS : t ∉ S := by
    intro h
    have hpo : L.OnEdge ((L.partner (t, o)).1, p) (L.partner (t, o)) := by
      refine (hbS (L.partner (t, o))).1 fun i => hTS (i.2 ?_)
      rwa [L.partner_partner]
    rcases hpo with e | e
    · exact hp (congrArg Prod.snd e).symm
    · refine hp ?_
      have h2 := congrArg L.partner e
      rw [L.partner_partner, L.partner_partner] at h2
      exact absurd (congrArg Prod.fst h2).symm hTne
  obtain ⟨w, hw, hwS⟩ := hL.exists_inner S hploop hTS hbS
  have hne : ∀ x, ¬L.IsEnd w (t, x) := by
    rintro x ⟨y, -, hy⟩
    exact htS (hwS _ hy)
  have hfree : ∀ c : α × Fin 3, L.vertexAt c = w → ∀ x, ¬L.OnEdge (t, x) c := by
    intro c hc x h
    rcases h with h | h
    · exact htS (by have := hwS c hc; rwa [h] at this)
    · have hcS := hwS c hc
      rw [h] at hcS
      rcases (hbS (t, x)).1 fun i => htS (i.2 hcS) with e | e
      · exact hTne (congrArg Prod.fst e).symm
      · have h2 := congrArg L.partner e
        rw [L.partner_partner] at h2
        rw [h2] at hcS
        exact hTS hcS
  refine hR.of_vertex IH h4 hL hn hb hb' hw (hne a) (hne a') (fun _ => ?_) fun hd1 c hc => ?_
  · obtain ⟨c, hc⟩ := L.exists_vertexAt w
    exact ⟨c, hc, hfree c hc a, hfree c hc a'⟩
  · refine ⟨⟨hfree c hc a, hfree c hc a'⟩, ?_⟩
    obtain ⟨g, g', hg, hg', hgg⟩ : ∃ g g', g ≠ (L.partner c).2 ∧ g' ≠ (L.partner c).2 ∧ g ≠ g' := by
      have k : ∀ p : Fin 3, ∃ x y, x ≠ p ∧ y ≠ p ∧ x ≠ y := by decide
      exact k _
    by_contra hno
    push Not at hno
    have hU : (L.partner c).1 ≠ t := by
      intro e
      have hcS := hwS c hc
      rcases (hbS c).1 fun i => htS (e ▸ i.1 hcS) with e' | e'
      · exact hTS (by rw [← congrArg Prod.fst e']; exact hwS c hc)
      · have h2 := congrArg L.partner e'
        rw [L.partner_partner] at h2
        exact hTne ((congrArg Prod.fst h2).symm.trans e)
    have key : ∀ g, g ≠ (L.partner c).2 → L.partner (t, a) = ((L.partner c).1, g) ∨
        L.partner (t, a') = ((L.partner c).1, g) := by
      intro g hg
      have h := hno g hg
      simp only [IsFree, not_and_or, not_not] at h
      rcases h with h | h <;> rcases h with h | h
      · exact absurd (congrArg Prod.fst h) hU
      · exact Or.inl h.symm
      · exact absurd (congrArg Prod.fst h) hU
      · exact Or.inr h.symm
    have hp12 : L.partner (t, a) = L.partner (t, a') → False := fun h => haa <| by
      have h2 := congrArg L.partner h
      rw [L.partner_partner, L.partner_partner] at h2
      exact congrArg Prod.snd h2
    rcases key g hg with e | e <;> rcases key g' hg' with e' | e'
    · exact hgg (congrArg Prod.snd (e.symm.trans e'))
    · obtain ⟨S1, ht1, hU1, hb1⟩ := hL.exists_side_set (hloop a)
      rcases (hb1 (t, a')).1 fun i => ht1 (i.2 (by rw [e'] ; rw [e] at hU1; exact hU1)) with h | h
      · exact haa (congrArg Prod.snd h).symm
      · exact hL.loop_ne_self (hloop a) (congrArg Prod.fst h).symm
    · obtain ⟨S1, ht1, hU1, hb1⟩ := hL.exists_side_set (hloop a)
      rcases (hb1 (t, a')).1 fun i => ht1 (i.2 (by rw [e] ; rw [e'] at hU1; exact hU1)) with h | h
      · exact haa (congrArg Prod.snd h).symm
      · exact hL.loop_ne_self (hloop a) (congrArg Prod.fst h).symm
    · exact hgg (congrArg Prod.snd (e.symm.trans e'))

/-- Marks on two sides of a triangle with one vertex are related, by a flip at the third side when
a further vertex is across it. -/
theorem IsMarkRelation.of_all_one_vertex_of_ne (hR : IsMarkRelation R) (IH : SmallerRelated R n)
    (h4 : 4 ≤ n) [Finite α] (hL : L.IsSphere) (hn : Nat.card α = n) {t : α} {a a' o : Fin 3}
    {b b' : Fin 3} (hb : b ≠ a) (hb' : b' ≠ a') (haa : a ≠ a') (ho : o ≠ a) (ho' : o ≠ a')
    (hall : ∀ x y, L.vertexAt (t, x) = L.vertexAt (t, y))
    (hd : L.vertexAt (L.partner (t, o)) ≠ L.vertexAt (t, o)) :
    R L ((t, a), b) ((t, a'), b') := by
  obtain ⟨σ, h0, h1, h2⟩ : ∃ σ : Perm (Fin 3), σ 0 = a ∧ σ 1 = a' ∧ σ 2 = o := by
    have k : ∀ a a' o : Fin 3, a ≠ a' → o ≠ a → o ≠ a' →
        ∃ σ : Perm (Fin 3), σ 0 = a ∧ σ 1 = a' ∧ σ 2 = o := by decide
    exact k a a' o haa ho ho'
  subst h0 h1 h2
  have hloop : L.IsLoop (t, σ 2) := by
    rintro _ _ ⟨y, -, rfl⟩ ⟨y', -, rfl⟩
    exact hall y y'
  obtain ⟨τ, _, e, π, hc, he0, hπ0, he1, hπ1⟩ := exists_canFlip (hL.loop_ne_self hloop)
  set x := (L.vertexEquiv e π).symm (L.vertexAt (t, σ 2))
  have hx : ∀ k, (L.relabel e π).vertexAt (.inr 0, k) = x := fun k => by
    rw [Equiv.eq_symm_apply, vertexEquiv_vertexAt, he0, hπ0]
    exact hall _ _
  have hd' : (L.relabel e π).vertexAt (.inr 1, 2) ≠ x := by
    rw [ne_eq, Equiv.eq_symm_apply, vertexEquiv_vertexAt, he1, hπ1, Perm.mul_apply]
    have := L.map_self (t, σ 2)
    simp only at this
    rw [this]
    exact hd
  have hnew : ∀ k, hc.flip.vertexAt k = hc.vertexEquiv x ↔
      (L.relabel e π).vertexAt (cornerBack k) = x := fun k => by
    rw [← hc.vertexEquiv_symm_vertexAt, Equiv.symm_apply_eq]
  have hsym : e.symm t = .inr 0 := e.symm_apply_eq.2 he0.symm
  have hmark : ∀ (k : Fin 3) (c : Fin 3), newMark e π ((t, σ k), c) = ((.inr 0, k), σ⁻¹ c) :=
    fun k c => by simp [newMark, hsym, hπ0]
  have ho0 : IsOuter ((.inr 0, 0) : (τ ⊕ Fin 2) × Fin 3) := fun _ => show (0 : Fin 3) ≠ 2 by decide
  have ho1 : IsOuter ((.inr 0, 1) : (τ ⊕ Fin 2) × Fin 3) := fun _ => show (1 : Fin 3) ≠ 2 by decide
  refine hR.relabel L e π _ _ hb hb' ?_
  rw [hmark, hmark]
  have hn' : Nat.card (τ ⊕ Fin 2) = n := by rw [Nat.card_congr e, hn]
  have hflip := hc.isSphere_flip (hL.relabel e π)
  have vb : σ⁻¹ b ≠ 0 := fun h => hb (by rw [← h, Perm.coe_inv, σ.apply_symm_apply])
  have vb' : σ⁻¹ b' ≠ 1 := fun h => hb' (by rw [← h, Perm.coe_inv, σ.apply_symm_apply])
  refine hR.flip hc _ _ ho0 ho1 vb vb' ?_
  have hl0 : hc.flip.IsLoop (.inr 0, 0) := by
    refine (isLoop_iff (b := 1) (b' := 2) (by decide) (by decide) (by decide)).2 ?_
    rw [((hnew _).2 (hx 1) : hc.flip.vertexAt (.inr 0, 1) = _),
      ((hnew _).2 (hx 2) : hc.flip.vertexAt (.inr 0, 2) = _)]
  have hl1 : hc.flip.IsLoop (.inr 1, 1) := by
    refine (isLoop_iff (b := 0) (b' := 2) (by decide) (by decide) (by decide)).2 ?_
    rw [((hnew _).2 (hx 0) : hc.flip.vertexAt (.inr 1, 0) = _),
      ((hnew _).2 (hx 2) : hc.flip.vertexAt (.inr 1, 2) = _)]
  have hn0 : ¬hc.flip.IsLoop (.inr 0, 1) := fun h => by
    have := (isLoop_iff (b := 0) (b' := 2) (by decide) (by decide) (by decide)).1 h
    exact hd' ((hnew (.inr 0, 0)).1 (this.trans ((hnew (.inr 0, 2)).2 (hx 2))))
  have hn1 : ¬hc.flip.IsLoop (.inr 1, 0) := fun h => by
    have := (isLoop_iff (b := 1) (b' := 2) (by decide) (by decide) (by decide)).1 h
    exact hd' ((hnew (.inr 1, 1)).1 (this.trans ((hnew (.inr 1, 2)).2 (hx 2))))
  have e0 : moveMark (τ := τ) ((.inr 0, 0), σ⁻¹ b) = ((.inr 0, 0), σ⁻¹ b) := rfl
  have e1 : moveMark (τ := τ) ((.inr 0, 1), σ⁻¹ b') = ((.inr 1, 1), σ⁻¹ b') := rfl
  rw [e0, e1]
  have g1 := hR.glue hc.flip ((.inr 0, 1), 0) (show (0 : Fin 3) ≠ 1 by decide)
  have e2 : hc.flip.flipSide ((.inr 0, 1), (0 : Fin 3)) = ((.inr 1, 0), 1) := by
    simp [flipSide, hc.flip_diagonal.1, hc.flip_diagonal.2.1]
  rw [e2] at g1
  refine hR.trans (hR.trans (hR.of_not_sameEnds IH h4 hflip hn' vb (show (0 : Fin 3) ≠ 1 by decide)
    hn0 (not_sameEnds_loop hl0 hn0)) g1) ?_
  exact hR.symm (hR.of_not_sameEnds IH h4 hflip hn' vb' (show (1 : Fin 3) ≠ 0 by decide)
    hn1 (not_sameEnds_loop hl1 hn1))

/-- Marks on two different sides of a triangle are related. -/
theorem IsMarkRelation.of_triangle (hR : IsMarkRelation R) (IH : SmallerRelated R n)
    (h4 : 4 ≤ n) [Finite α] (hL : L.IsSphere) (hn : Nat.card α = n) {t : α} {a a' : Fin 3}
    {b b' : Fin 3} (hb : b ≠ a) (hb' : b' ≠ a') (haa : a ≠ a') :
    R L ((t, a), b) ((t, a'), b') := by
  obtain ⟨o, ho, ho'⟩ : ∃ o : Fin 3, o ≠ a ∧ o ≠ a' := by
    have k : ∀ a a' : Fin 3, ∃ x : Fin 3, x ≠ a ∧ x ≠ a' := by decide
    exact k a a'
  have hcases : ∀ x : Fin 3, x = a ∨ x = a' ∨ x = o := by
    have k : ∀ a a' o x : Fin 3, a ≠ a' → o ≠ a → o ≠ a' → x = a ∨ x = a' ∨ x = o := by decide
    exact fun x => k a a' o x haa ho ho'
  have iA := isLoop_iff (L := L) (t := t) haa ho.symm ho'.symm
  have iA' := isLoop_iff (L := L) (t := t) haa.symm ho'.symm ho.symm
  have iO := isLoop_iff (L := L) (t := t) ho ho' haa
  by_cases h1 : L.IsLoop (t, a) <;> by_cases h2 : L.IsLoop (t, a')
  · have hall : ∀ x, L.vertexAt (t, x) = L.vertexAt (t, o) := by
      intro x
      rcases hcases x with rfl | rfl | rfl
      exacts [iA'.1 h2, iA.1 h1, rfl]
    by_cases hd : L.vertexAt (L.partner (t, o)) = L.vertexAt (t, o)
    · exact hR.of_all_one_vertex_of_eq IH h4 hL hn hb hb' haa ho ho'
        (fun x y => (hall x).trans (hall y).symm) hd
    · exact hR.of_all_one_vertex_of_ne IH h4 hL hn hb hb' haa ho ho'
        (fun x y => (hall x).trans (hall y).symm) hd
  · exact hR.of_not_sameEnds IH h4 hL hn hb hb' h2 (not_sameEnds_loop h1 h2)
  · exact hR.symm (hR.of_not_sameEnds IH h4 hL hn hb' hb h1 (not_sameEnds_loop h2 h1))
  · by_cases h3 : L.IsLoop (t, o)
    · obtain ⟨c, hc⟩ : ∃ c : Fin 3, c ≠ o := ⟨a, ho.symm⟩
      exact hR.trans
        (hR.symm (hR.of_not_sameEnds IH h4 hL hn hc hb h1 (not_sameEnds_loop h3 h1)))
        (hR.of_not_sameEnds IH h4 hL hn hc hb' h2 (not_sameEnds_loop h3 h2))
    · refine hR.of_not_sameEnds IH h4 hL hn hb hb' h2 fun h => ?_
      obtain ⟨y, hy, hyv⟩ := (h (L.vertexAt (t, a'))).1 ⟨a', haa, rfl⟩
      rcases hcases y with rfl | rfl | rfl
      · exact h3 (iO.2 hyv)
      · exact hy rfl
      · exact h1 (iA.2 hyv.symm)

/-- Any two marks of any sphere made of triangles are related. -/
theorem IsMarkRelation.allRelated (hR : IsMarkRelation R) [Finite α] (hL : L.IsSphere) :
    L.AllRelated R := by
  induction hn : Nat.card α using Nat.strong_induction_on generalizing α with
  | _ n IH =>
    rintro ⟨⟨t, a⟩, b⟩ ⟨⟨t', a'⟩, b'⟩ hb hb'
    have heuler := hL.euler
    have hpos : 0 < Nat.card α := Nat.card_pos_iff.2 ⟨⟨t⟩, inferInstance⟩
    by_cases h2 : Nat.card α = 2
    · exact hR.base L hL h2 _ _ hb hb'
    have h4 : 4 ≤ n := by omega
    have IH' : SmallerRelated R n := fun β _ M hM hlt => IH _ hlt hM rfl
    have key : ∀ t a a' b b', b ≠ a → b' ≠ a' → R L ((t, a), b) ((t, a'), b') := by
      intro t a a' b b' hb hb'
      by_cases haa : a = a'
      · subst haa
        obtain ⟨o, ho⟩ : ∃ o : Fin 3, o ≠ a := ⟨b, hb⟩
        obtain ⟨c, hc⟩ : ∃ c : Fin 3, c ≠ o := ⟨a, ho.symm⟩
        exact hR.trans (hR.of_triangle IH' h4 hL hn hb hc ho.symm)
          (hR.of_triangle IH' h4 hL hn hc hb' ho)
      · exact hR.of_triangle IH' h4 hL hn hb hb' haa
    suffices h : ∀ u, Relation.ReflTransGen L.Adjacent t u → ∀ a' b', b' ≠ a' →
        R L ((t, a), b) ((u, a'), b') from h t' (hL.connected t t') a' b' hb'
    intro u hu
    induction hu with
    | refl => exact fun a' b' hb' => key t a a' b b' hb hb'
    | @tail x y _ hxy ih =>
      intro a' b' hb'
      obtain ⟨c, rfl⟩ := hxy
      obtain ⟨d, hd⟩ : ∃ d : Fin 3, d ≠ c := ⟨c + 1, by revert c; decide⟩
      refine hR.trans (ih c d hd) (hR.trans (hR.glue L ((x, c), d) hd) ?_)
      exact key _ _ a' _ b' (L.map_ne hd.symm).symm hb'

end ClosedTriangleGluing
