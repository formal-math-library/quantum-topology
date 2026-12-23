import Canon.Other.Proofs.Lemmas.FiniteType.ChordResolution.Stable

/-!
# The resolution of vertices respects the relations of Jacobi diagrams

The resolution depends neither on where the cyclic orders at the vertices and on the circles begin,
changes sign with the order at a vertex and satisfies IHX: after one step at a vertex of the IHX
relation this is the Jacobi identity of the commutator of words.
-/

noncomputable section

namespace Canon.FiniteType

namespace ChordResolution

variable {R : Type*} [CommRing R] {X : Skeleton} {n : ℕ}

/-- A resolution keeps the vertices that are not resolved. -/
theorem Attach.cons {W : Words X} {V V' : Multiset Triple} {t : Triple} (h : Attach W V t V')
    (u : Triple) : Attach W (u ::ₘ V) t (u ::ₘ V') := by
  obtain ⟨hw, t₀, rfl, hr⟩ := h
  exact ⟨hw, t₀, Multiset.cons_swap u t₀ V', hr⟩

/-- A vertex to resolve is the first one or one of the others. -/
theorem Attach.cases_cons {W : Words X} {V V' : Multiset Triple} {t u : Triple}
    (h : Attach W (u ::ₘ V) t V') :
    (u.IsRotation t ∧ V' = V) ∨ ∃ U, V' = u ::ₘ U ∧ Attach W V t U := by
  obtain ⟨hw, t₀, he, hr⟩ := h
  rcases Multiset.cons_eq_cons.1 he with ⟨rfl, rfl⟩ | ⟨-, U, e₁, e₂⟩
  · exact .inl ⟨hr, rfl⟩
  · exact .inr ⟨U, e₂, hw, t₀, e₁, hr⟩

/-- The number of uses depends on the vertices through their names alone. -/
theorem IsState.of_names {W : Words X} {V V' : Multiset Triple} (h : IsState W V)
    (e : vertexNames V' = vertexNames V) : IsState W V' := fun a => by
  simpa [occ, e] using h a

/-- The entry to start from at a vertex does not matter. -/
theorem eval_rotation (V : Multiset Triple) :
    ∀ (W : Words X) (t t' : Triple), t.IsRotation t' → IsState W (t ::ₘ V) →
      eval R n W (t ::ₘ V) = eval R n W (t' ::ₘ V) := by
  induction hc : Multiset.card V generalizing V with
  | zero =>
    intro W t t' hr hS
    obtain rfl := Multiset.card_eq_zero.1 hc
    have hS' := hS.cons_rotate hr
    by_cases h : ∃ p : Triple × Multiset Triple, Attach W (t ::ₘ 0) p.1 p.2
    · obtain ⟨⟨u, V'⟩, hA⟩ := h
      rcases hA.cases_cons with ⟨hu, rfl⟩ | ⟨U, -, hU⟩
      · rw [eval_eq_step hS hA, eval_eq_step hS' ⟨hA.1, t', rfl, hr.symm.trans hu⟩]
      · simpa using hU.card
    · refine (eval_of_not_attach Multiset.cons_ne_zero h).trans
        (eval_of_not_attach Multiset.cons_ne_zero fun ⟨p, hp⟩ => ?_).symm
      rcases hp.cases_cons with ⟨hu, -⟩ | ⟨U, -, hU⟩
      · exact h ⟨(p.1, 0), hp.1, t, rfl, hr.trans hu⟩
      · simpa using hU.card
  | succ m ih =>
    intro W t t' hr hS
    have hS' := hS.cons_rotate hr
    by_cases h : ∃ p : Triple × Multiset Triple, Attach W (t ::ₘ V) p.1 p.2
    · obtain ⟨⟨u, V'⟩, hA⟩ := h
      dsimp only at hA
      rcases hA.cases_cons with ⟨hu, rfl⟩ | ⟨U, rfl, hU⟩
      · rw [eval_eq_step hS hA, eval_eq_step hS' ⟨hA.1, t', rfl, hr.symm.trans hu⟩]
      · have hS₁ := hA.isState hS
        have hm : Multiset.card U = m := by have := hU.card; omega
        obtain ⟨a, p, q⟩ := u
        rw [eval_eq_step hS hA, eval_eq_step hS' (hU.cons t'), step, step,
          ih U hm _ t t' hr (hS₁.subst_pair hA.1 (List.Perm.refl _)),
          ih U hm _ t t' hr (hS₁.subst_pair hA.1 (List.Perm.swap q p []))]
    · refine (eval_of_not_attach Multiset.cons_ne_zero h).trans
        (eval_of_not_attach Multiset.cons_ne_zero fun ⟨p, hp⟩ => ?_).symm
      rcases hp.cases_cons with ⟨hu, rfl⟩ | ⟨U, -, hU⟩
      · exact h ⟨(p.1, p.2), hp.1, t, rfl, hr.trans hu⟩
      · exact h ⟨(p.1, t ::ₘ U), hU.cons t⟩

/-- The first entries of all vertices do not matter. -/
theorem eval_rotate_all {ι : Type*} (r t : ι → Triple) (h : ∀ i, (t i).IsRotation (r i)) :
    ∀ (S : Multiset ι) (W : Words X) (V : Multiset Triple), IsState W (S.map t + V) →
      eval R n W (S.map t + V) = eval R n W (S.map r + V) := by
  intro S
  induction S using Multiset.induction with
  | empty => intros; rfl
  | cons i S ih =>
    intro W V hS
    rw [Multiset.map_cons, Multiset.cons_add] at hS ⊢
    rw [Multiset.map_cons, Multiset.cons_add, eval_rotation _ W _ _ (h i) hS,
      ← Multiset.add_cons, ih W _ ?_, Multiset.add_cons]
    rw [Multiset.add_cons]
    exact hS.cons_rotate (h i)

/-- Rotating a word commutes with substitution. -/
theorem sameOrder_subst {a : ℕ} {l : List ℕ} {W W' : Words X} {c : X.Component}
    (h : X.SameOrder c (W c) (W' c)) : X.SameOrder c (subst a l W c) (subst a l W' c) := by
  cases c with
  | inr i => exact congrArg (List.flatMap fun x => if x = a then l else [x]) h
  | inl i =>
    obtain ⟨r, hr⟩ := h
    show _ ~r _
    simp only [subst, ← hr, List.rotate_eq_drop_append_take_mod, List.flatMap_append]
    conv_lhs => rw [← List.take_append_drop (r % (W (.inl i)).length) (W (.inl i)),
      List.flatMap_append]
    exact List.isRotated_append

/-- The class of a word does not depend on where the circles begin. -/
theorem wordClass_congr_order {W W' : Words X} (h : ∀ c, X.SameOrder c (W c) (W' c)) :
    wordClass R n W = wordClass R n W' := by
  let w' : X.Component → List {x // x ∈ wordNames W} := fun c => (W' c).attach.map fun x =>
    ⟨x.1, mem_wordNames ((h c).perm.mem_iff.2 x.2)⟩
  have hw' : (fun c => (w' c).map Subtype.val) = W' := funext fun c => by
    simp [w', List.map_map, Function.comp_def]
  conv_rhs => rw [← hw', wordClass_map Subtype.val_injective w' fun x => by
    obtain ⟨c, hc⟩ : ∃ c, (x : ℕ) ∈ W c := by simpa [wordNames] using x.2
    exact ⟨c, List.mem_map.2 ⟨⟨x, (h c).perm.mem_iff.1 hc⟩, List.mem_attach _ _, rfl⟩⟩]
  refine ChordWord.classOf_congr_order fun c => ?_
  have hval : ((W c).attach.map fun x => (⟨x.1, mem_wordNames x.2⟩ : {x // x ∈ wordNames W})).map
      Subtype.val = W c := by simp [List.map_map, Function.comp_def]
  have hval' : (w' c).map Subtype.val = W' c := congrFun hw' c
  have hc := h c
  rw [← hval, ← hval'] at hc
  cases c with
  | inr i => exact List.map_injective_iff.2 Subtype.val_injective hc
  | inl i =>
    obtain ⟨r, hr⟩ := hc
    exact ⟨r, List.map_injective_iff.2 Subtype.val_injective (by rwa [List.map_rotate])⟩

/-- Where the circles begin does not matter. -/
theorem eval_congr_order (V : Multiset Triple) :
    ∀ W W' : Words X, (∀ c, X.SameOrder c (W c) (W' c)) → IsState W V →
      eval R n W V = eval R n W' V := by
  induction hc : Multiset.card V generalizing V with
  | zero =>
    intro W W' h _
    obtain rfl := Multiset.card_eq_zero.1 hc
    exact wordClass_congr_order h
  | succ m ih =>
    intro W W' h hS
    have hmem : ∀ x, (∃ c, x ∈ W c) ↔ ∃ c, x ∈ W' c := fun x =>
      exists_congr fun c => (h c).perm.mem_iff
    have hS' : IsState W' V := fun a => by
      have := hS a
      simpa [occ, wordCount, fun c => (h c).perm.count_eq a] using this
    have hV : V ≠ 0 := fun e => by simp [e] at hc
    by_cases hA : ∃ p : Triple × Multiset Triple, Attach W V p.1 p.2
    · obtain ⟨⟨⟨a, p, q⟩, V'⟩, hA⟩ := hA
      dsimp only at hA
      have hA' := hA.of_mem fun x => (hmem x).1
      have hS₁ := hA.isState hS
      have hm : Multiset.card V' = m := by have := hA.card; omega
      rw [eval_eq_step hS hA, eval_eq_step hS' hA', step, step,
        ih V' hm _ _ (fun c => sameOrder_subst (h c)) (hS₁.subst_pair hA.1 (List.Perm.refl _)),
        ih V' hm _ _ (fun c => sameOrder_subst (h c)) (hS₁.subst_pair hA.1 (List.Perm.swap q p []))]
    · rw [eval_of_not_attach hV hA,
        eval_of_not_attach hV fun ⟨p, hp⟩ => hA ⟨p, hp.of_mem fun x => (hmem x).2⟩]

/-- A flipped vertex has the same names. -/
theorem Triple.names_flip (t : Triple) : t.flip.names = t.names :=
  Multiset.coe_eq_coe.2 ((List.Perm.swap t.2.1 t.2.2 []).cons t.1)

/-- A rotation of a flip is a flip of a rotation. -/
theorem Triple.IsRotation.flip {t t' : Triple} (h : t.IsRotation t') :
    t.flip.IsRotation t'.flip := by
  rcases h with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inr rfl)
  · exact .inr (.inl rfl)

/-- AS: reversing the order at a vertex changes the sign. -/
theorem eval_add_flip (V : Multiset Triple) :
    ∀ (W : Words X) (t : Triple), IsState W (t ::ₘ V) →
      eval R n W (t ::ₘ V) + eval R n W (t.flip ::ₘ V) = 0 := by
  induction hc : Multiset.card V using Nat.strong_induction_on generalizing V with
  | _ j ih =>
    intro W t hS
    subst hc
    have hS' : IsState W (t.flip ::ₘ V) :=
      hS.of_names (by rw [vertexNames_cons, vertexNames_cons, t.names_flip])
    by_cases hv : ∃ p : Triple × Multiset Triple, Attach W V p.1 p.2
    · obtain ⟨⟨⟨a, p, q⟩, U⟩, hU⟩ := hv
      dsimp only at hU
      have hS₁ := (hU.cons t).isState hS
      have hlt : Multiset.card U < Multiset.card V := by have := hU.card; omega
      rw [eval_eq_step hS (hU.cons t), eval_eq_step hS' (hU.cons t.flip), step, step,
        sub_add_sub_comm, ih _ hlt U rfl _ t (hS₁.subst_pair hU.1 (List.Perm.refl _)),
        ih _ hlt U rfl _ t (hS₁.subst_pair hU.1 (List.Perm.swap q p [])), sub_zero]
    · by_cases ht : ∃ u, t.IsRotation u ∧ ∃ c, u.1 ∈ W c
      · obtain ⟨u, hu, hw⟩ := ht
        rw [eval_eq_step hS ⟨hw, t, rfl, hu⟩,
          eval_eq_step hS' (show Attach W (t.flip ::ₘ V) u.flip V from ⟨hw, t.flip, rfl, hu.flip⟩),
          step, step]
        exact (congrArg (_ + ·) (neg_sub _ _).symm).trans (add_neg_cancel _)
      · refine (congrArg₂ (· + ·) (eval_of_not_attach Multiset.cons_ne_zero fun ⟨p, hp⟩ => ?_)
          (eval_of_not_attach Multiset.cons_ne_zero fun ⟨p, hp⟩ => ?_)).trans (add_zero _)
        · rcases hp.cases_cons with ⟨hu, -⟩ | ⟨U, -, hU⟩
          · exact ht ⟨p.1, hu, hp.1⟩
          · exact hv ⟨(p.1, U), hU⟩
        · rcases hp.cases_cons with ⟨hu, -⟩ | ⟨U, -, hU⟩
          · exact ht ⟨p.1.flip, hu.flip, hp.1⟩
          · exact hv ⟨(p.1, U), hU⟩

/-- The vertices of one term of IHX: the edge `e` between vertices with the further edges
`a`, `b` and `c`, `d`. -/
def ihxTerm (e a b c d : ℕ) (V : Multiset Triple) : Multiset Triple :=
  (e, a, b) ::ₘ (e, c, d) ::ₘ V

/-- The IHX sum of three resolved terms. -/
def ihxSum (R : Type*) [CommRing R] (n : ℕ) (W : Words X) (e a b c d : ℕ) (V : Multiset Triple) :
    FramedChordSpace R X n :=
  eval R n W (ihxTerm e a b c d V) + eval R n W (ihxTerm e c a b d V) +
    eval R n W (ihxTerm e b c a d V)

/-- The three terms of IHX use the same names. -/
theorem IsState.ihxTerm_perm {W : Words X} {V : Multiset Triple} {e a b c d : ℕ}
    (h : IsState W (ihxTerm e a b c d V)) {a' b' c' d' : ℕ}
    (hp : [a', b', c', d'].Perm [a, b, c, d]) : IsState W (ihxTerm e a' b' c' d' V) := fun x => by
  have hx := h x
  have := hp.count_eq x
  simp only [ihxTerm, occ_cons, Triple.names, Multiset.coe_count, List.count_cons, List.count_nil,
    beq_iff_eq] at hx this ⊢
  omega

/-- IHX when the edge `a` ends on the skeleton: the Jacobi identity. -/
theorem ihxSum_eq_zero_of_mem {W : Words X} {V : Multiset Triple} {e a b c d : ℕ}
    (hS : IsState W (ihxTerm e a b c d V)) (ha : ∃ i, a ∈ W i) :
    ihxSum R n W e a b c d V = 0 := by
  have he : occ W V e = 0 ∧ e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d := by
    have h := hS e
    simp only [ihxTerm, occ_cons, Triple.names, Multiset.coe_count, List.count_cons,
      List.count_nil, beq_iff_eq, if_true] at h
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp at h <;> omega
  obtain ⟨he0, hea, heb, hec, hed⟩ := he
  have heW : ∀ i, e ∉ W i := wordCount_eq_zero.1 (by simp only [occ] at he0; omega)
  have two : ∀ (u w : Triple) (p q x y : ℕ), IsState W (u ::ₘ w ::ₘ V) →
      u.IsRotation (a, p, q) → w.IsRotation (e, x, y) → (p = e ∨ q = e) →
      eval R n W (u ::ₘ w ::ₘ V) =
        (eval R n (subst a ([q, p].flatMap fun z => if z = e then [y, x] else [z]) W) V -
          eval R n (subst a ([q, p].flatMap fun z => if z = e then [x, y] else [z]) W) V) -
        (eval R n (subst a ([p, q].flatMap fun z => if z = e then [y, x] else [z]) W) V -
          eval R n (subst a ([p, q].flatMap fun z => if z = e then [x, y] else [z]) W) V) := by
    intro u w p q x y hSt hu hw hpq
    have hA : Attach W (u ::ₘ w ::ₘ V) (a, p, q) (w ::ₘ V) := ⟨ha, u, rfl, hu⟩
    have hS₁ := hA.isState hSt
    have one : ∀ l : List ℕ, l.Perm [q, p] → eval R n (subst a l W) (w ::ₘ V) =
        eval R n (subst a (l.flatMap fun z => if z = e then [y, x] else [z]) W) V -
          eval R n (subst a (l.flatMap fun z => if z = e then [x, y] else [z]) W) V := by
      intro l hl
      have hel : e ∈ l := hl.mem_iff.2 (by rcases hpq with rfl | rfl <;> simp)
      rw [eval_eq_step (hS₁.subst_pair ha hl)
        (show Attach (subst a l W) (w ::ₘ V) (e, x, y) V from
          ⟨(exists_mem_subst ha).2 (.inr hel), w, rfl, hw⟩), step]
      simp only [subst_subst heW]
    rw [eval_eq_step hSt hA, step]
    exact congrArg₂ (· - ·) (one [q, p] (List.Perm.refl _)) (one [p, q] (List.Perm.swap q p []))
  have h2 : IsState W (ihxTerm e c a b d V) :=
    hS.ihxTerm_perm ((List.perm_append_comm (l₁ := [c]) (l₂ := [a, b])).append_right [d])
  have h3 : IsState W (ihxTerm e b c a d V) :=
    hS.ihxTerm_perm ((List.perm_append_comm (l₁ := [b, c]) (l₂ := [a])).append_right [d])
  simp only [ihxSum, ihxTerm] at hS h2 h3 ⊢
  rw [Multiset.cons_swap (e, b, c) (e, a, d)] at h3 ⊢
  rw [two _ _ b e c d hS (.inr (.inl rfl)) (.inl rfl) (.inr rfl),
    two _ _ e c b d h2 (.inr (.inr rfl)) (.inl rfl) (.inl rfl),
    two _ _ d e b c h3 (.inr (.inl rfl)) (.inl rfl) (.inr rfl)]
  simp only [List.flatMap_cons, List.flatMap_nil, if_true, if_neg (Ne.symm heb),
    if_neg (Ne.symm hec), if_neg (Ne.symm hed), List.append_nil, List.cons_append, List.nil_append]
  abel

/-- Both vertices of a term flipped. -/
theorem eval_ihxTerm_flip {W : Words X} {V : Multiset Triple} {e a b c d : ℕ}
    (hS : IsState W (ihxTerm e a b c d V)) :
    eval R n W (ihxTerm e b a d c V) = eval R n W (ihxTerm e a b c d V) := by
  have h₁ := eval_add_flip (R := R) (n := n) _ W (e, a, b) hS
  have h₂ := eval_add_flip (R := R) (n := n) ((e, b, a) ::ₘ V) W (e, c, d) (by
    rw [Multiset.cons_swap]
    exact hS.ihxTerm_perm ((List.Perm.swap a b []).append_right [c, d]))
  simp only [Triple.flip, ihxTerm] at h₁ h₂ ⊢
  rw [Multiset.cons_swap (e, c, d), Multiset.cons_swap (e, d, c)] at h₂
  rw [eq_neg_of_add_eq_zero_right h₂, ← eq_neg_of_add_eq_zero_left h₁]

/-- IHX. -/
theorem ihxSum_eq_zero (V : Multiset Triple) :
    ∀ (W : Words X) (e a b c d : ℕ), IsState W (ihxTerm e a b c d V) →
      ihxSum R n W e a b c d V = 0 := by
  induction hc : Multiset.card V using Nat.strong_induction_on generalizing V with
  | _ j ih =>
    intro W e a b c d hS
    subst hc
    have hrot : ihxSum R n W e b c a d V = ihxSum R n W e a b c d V := by
      simp only [ihxSum]; abel
    have hrot' : ihxSum R n W e c a b d V = ihxSum R n W e a b c d V := by
      simp only [ihxSum]; abel
    have hb' : IsState W (ihxTerm e b c a d V) :=
      hS.ihxTerm_perm ((List.perm_append_comm (l₁ := [b, c]) (l₂ := [a])).append_right [d])
    have hc' : IsState W (ihxTerm e c a b d V) :=
      hS.ihxTerm_perm ((List.perm_append_comm (l₁ := [c]) (l₂ := [a, b])).append_right [d])
    by_cases hv : ∃ p : Triple × Multiset Triple, Attach W V p.1 p.2
    · obtain ⟨⟨⟨x, p, q⟩, U⟩, hU⟩ := hv
      dsimp only at hU
      have hlt : Multiset.card U < Multiset.card V := by have := hU.card; omega
      have red : ∀ a b c : ℕ, IsState W (ihxTerm e a b c d V) →
          eval R n W (ihxTerm e a b c d V) = eval R n (subst x [q, p] W) (ihxTerm e a b c d U) -
            eval R n (subst x [p, q] W) (ihxTerm e a b c d U) := fun a b c h => by
        have hA : Attach W (ihxTerm e a b c d V) (x, p, q) (ihxTerm e a b c d U) :=
          (hU.cons _).cons _
        rw [eval_eq_step h hA]
        rfl
      have hS₁ := ((hU.cons _).cons _ : Attach W (ihxTerm e a b c d V) (x, p, q) _).isState hS
      have i₁ := ih _ hlt U rfl (subst x [q, p] W) e a b c d
        (hS₁.subst_pair hU.1 (List.Perm.refl _))
      have i₂ := ih _ hlt U rfl (subst x [p, q] W) e a b c d
        (hS₁.subst_pair hU.1 (List.Perm.swap q p []))
      simp only [ihxSum] at i₁ i₂ ⊢
      rw [red a b c hS, red c a b hc', red b c a hb', sub_add_sub_comm, sub_add_sub_comm, i₁, i₂,
        sub_zero]
    by_cases ha : ∃ i, a ∈ W i
    · exact ihxSum_eq_zero_of_mem hS ha
    by_cases hb : ∃ i, b ∈ W i
    · exact hrot ▸ ihxSum_eq_zero_of_mem hb' hb
    by_cases hcW : ∃ i, c ∈ W i
    · exact hrot' ▸ ihxSum_eq_zero_of_mem hc' hcW
    by_cases hd : ∃ i, d ∈ W i
    · have hS' : IsState W (ihxTerm e d c b a V) :=
        hS.ihxTerm_perm (by simpa using List.reverse_perm [a, b, c, d])
      have key := ihxSum_eq_zero_of_mem (R := R) (n := n) hS' hd
      simp only [ihxSum] at key ⊢
      rw [← eval_ihxTerm_flip hS, ← eval_ihxTerm_flip hb',
        show ihxTerm e b a d c V = ihxTerm e d c b a V from Multiset.cons_swap _ _ _,
        show ihxTerm e c a b d V = ihxTerm e b d c a V from Multiset.cons_swap _ _ _]
      exact key
    have he : ¬∃ i, e ∈ W i := by
      have h := hS e
      rw [← wordCount_pos]
      rw [ihxTerm, occ_cons, occ_cons] at h
      simp only [occ, Triple.names, Multiset.coe_count, List.count_cons, List.count_nil,
        beq_iff_eq, if_true] at h
      omega
    have none : ∀ a' b' c' : ℕ, [a', b', c'].Perm [a, b, c] →
        eval R n W (ihxTerm e a' b' c' d V) = 0 := fun a' b' c' hp => by
      refine eval_of_not_attach Multiset.cons_ne_zero fun ⟨⟨t, V'⟩, hA⟩ => ?_
      dsimp only at hA
      have h₁ : ∀ y, y ∈ [e, a', b', c', d] → ¬∃ i, y ∈ W i := fun y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        have hm := hp.mem_iff (a := y)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases (show y = e ∨ y = d ∨ y = a ∨ y = b ∨ y = c by tauto) with
          rfl | rfl | rfl | rfl | rfl <;> assumption
      rcases hA.cases_cons with ⟨hr, -⟩ | ⟨U, -, hU⟩
      · refine h₁ t.1 ?_ hA.1
        rcases hr with rfl | rfl | rfl <;> simp [Triple.rot]
      rcases hU.cases_cons with ⟨hr, -⟩ | ⟨U', -, hU'⟩
      · refine h₁ t.1 ?_ hA.1
        rcases hr with rfl | rfl | rfl <;> simp [Triple.rot]
      exact hv ⟨(t, U'), hU'⟩
    simp [ihxSum, none a b c (List.Perm.refl _),
      none c a b (List.perm_append_comm (l₁ := [c]) (l₂ := [a, b])),
      none b c a (List.perm_append_comm (l₁ := [b, c]) (l₂ := [a]))]

end ChordResolution

end Canon.FiniteType
