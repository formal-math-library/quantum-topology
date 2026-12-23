import Canon.Other.Proofs.LinkHomology.BarNatan.Cobordism

/-!
# Glued components and labellings of the atoms

A component of a glued surface is a union of whole pieces, and any labelling of the atoms that is
constant on each piece is constant on it.
-/

namespace Canon.BarNatan

open ComponentData

variable {A : Type*} [DecidableEq A] {X : Multiset (ComponentData A)} {Q : ComponentData A}

/-- In a separated family two members with a common atom are equal. -/
theorem IsSeparated.eq_of_mem {F : Multiset (ComponentData A)} (hF : IsSeparated F)
    {p q : ComponentData A}
    (hp : p ∈ F) (hq : q ∈ F) {a : A} (ha : a ∈ p.boundary) (ha' : a ∈ q.boundary) : p = q := by
  by_contra h
  obtain ⟨G, rfl⟩ := Multiset.exists_cons_of_mem hp
  have hq' : q ∈ G := (Multiset.mem_cons.1 hq).resolve_left (Ne.symm h)
  have h' := hF a
  rw [Multiset.countP_cons, if_pos ha] at h'
  have := Multiset.countP_pos_of_mem (p := fun r => a ∈ r.boundary) hq' ha'
  omega

/-- A separated family without empty members has no repetitions. -/
theorem IsSeparated.nodup {F : Multiset (ComponentData A)} (hF : IsSeparated F)
    (hne : ∀ p ∈ F, p.boundary.Nonempty) : F.Nodup := by
  classical
  refine Multiset.nodup_iff_count_le_one.2 fun p => ?_
  by_cases hp : p ∈ F
  · obtain ⟨a, ha⟩ := hne p hp
    refine le_trans ?_ (hF a)
    rw [Multiset.count_eq_card_filter_eq, Multiset.countP_eq_card_filter]
    exact Multiset.card_le_card (Multiset.monotone_filter_right _ fun q h => h ▸ ha)
  · simp [Multiset.count_eq_zero_of_notMem hp]

/-- A family of non-empty members that cover every atom once is determined by any such family
that it is contained in. -/
theorem eq_of_forall_mem {F G : Multiset (ComponentData A)}
    (hF : ∀ a, F.countP (fun p => a ∈ p.boundary) = 1)
    (hG : ∀ a, G.countP (fun p => a ∈ p.boundary) = 1)
    (hF' : ∀ p ∈ F, p.boundary.Nonempty) (hG' : ∀ p ∈ G, p.boundary.Nonempty)
    (h : ∀ p ∈ F, p ∈ G) : F = G := by
  have hFs : IsSeparated F := fun a => (hF a).le
  have hGs : IsSeparated G := fun a => (hG a).le
  refine (Multiset.Nodup.ext (hFs.nodup hF') (hGs.nodup hG')).2 fun q => ⟨h q, fun hq => ?_⟩
  obtain ⟨a, ha⟩ := hG' q hq
  obtain ⟨p, hp, hap⟩ := Multiset.countP_pos.1 (by rw [hF a]; exact Nat.one_pos)
  exact hGs.eq_of_mem (h p hp) hq hap ha ▸ hp

theorem nonempty_of_mem_amalgamate (hX : ∀ p ∈ X, p.boundary.Nonempty) (hQ : Q ∈ amalgamate X) :
    Q.boundary.Nonempty := by
  induction X using Multiset.induction generalizing Q with
  | empty => simp [amalgamate] at hQ
  | cons p X ih =>
    rw [amalgamate, Multiset.foldr_cons, ← amalgamate, insertComponent, Multiset.mem_cons] at hQ
    rcases hQ with rfl | hQ
    · exact (hX p (Multiset.mem_cons_self _ _)).mono Finset.subset_union_left
    · exact ih (fun r hr => hX r (Multiset.mem_cons_of_mem hr)) (Multiset.mem_of_mem_filter hQ)

/-- A glued component contains every piece that it meets. -/
theorem mem_boundary_of_share (hQ : Q ∈ amalgamate X) {p : ComponentData A} (hp : p ∈ X) {a a' : A}
    (ha : a ∈ p.boundary) (ha' : a' ∈ p.boundary) (haQ : a ∈ Q.boundary) : a' ∈ Q.boundary := by
  obtain ⟨P, hP, rfl, hcount, -⟩ := exists_pieces_of_mem_amalgamate hQ
  suffices p ∈ P from mem_boundary_sum.2 ⟨p, this, ha'⟩
  have h := hcount a haQ
  rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter] at h
  have := Multiset.eq_of_le_of_card_le (Multiset.filter_le_filter _ hP) h.ge
  exact Multiset.mem_of_mem_filter (this ▸ Multiset.mem_filter.2 ⟨hp, ha⟩ :)

/-- A labelling that is constant on each piece is constant on each glued component. -/
theorem label_eq_of_mem_amalgamate {N : Type} [DecidableEq N] (L : A → N)
    (hL : ∀ p ∈ X, ∀ a ∈ p.boundary, ∀ a' ∈ p.boundary, L a = L a') (hQ : Q ∈ amalgamate X)
    {a a' : A} (ha : a ∈ Q.boundary) (ha' : a' ∈ Q.boundary) : L a = L a' := by
  obtain ⟨P, hP, -, -, hconn⟩ := exists_pieces_of_mem_amalgamate hQ
  have h₁ : (P.map fun p => (p.boundary.image L).card).sum ≤ Multiset.card P := by
    refine (Multiset.sum_map_le_sum_map _ (fun _ => 1) fun p hp =>
      Finset.card_le_one.2 ?_).trans (by simp)
    simp only [Finset.mem_image]
    rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩
    exact hL p (Multiset.mem_of_le hP hp) b hb c hc
  have h₂ := hconn L
  exact Finset.card_le_one.1 (by omega) _ (Finset.mem_image_of_mem L ha) _
    (Finset.mem_image_of_mem L ha')

/-- A glued component is the sum of the pieces that meet it. -/
theorem eq_sum_filter_meets (hX : ∀ p ∈ X, p.boundary.Nonempty) (hQ : Q ∈ amalgamate X) :
    Q = (X.filter fun p => Meets p Q).sum := by
  classical
  obtain ⟨P, hP, rfl, hcount, -⟩ := exists_pieces_of_mem_amalgamate hQ
  congr 1
  conv_rhs => rw [← add_tsub_cancel_of_le hP, Multiset.filter_add]
  rw [Multiset.filter_eq_self.2 fun p hp => meets_iff.2 ?_, left_eq_add, Multiset.filter_eq_nil]
  · rintro r hr hm
    obtain ⟨a, ha, haQ⟩ := meets_iff.1 hm
    have h := hcount a haQ
    conv_rhs at h => rw [← add_tsub_cancel_of_le hP, Multiset.countP_add]
    have := Multiset.countP_pos_of_mem (p := fun q => a ∈ q.boundary) hr ha
    omega
  · obtain ⟨a, ha⟩ := hX p (Multiset.mem_of_le hP hp)
    exact ⟨a, ha, mem_boundary_sum.2 ⟨p, hp, ha⟩⟩

end Canon.BarNatan
