import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Amalgamation

/-!
# Gluing again after renaming atoms

Gluing commutes with an arbitrary renaming of atoms followed by further gluing, in particular with
a renaming that identifies only atoms already glued; pieces without degree and dots that lie on
one glued component may be left out.
-/

namespace Canon.BarNatan

open ComponentData

variable {A A' : Type*} [DecidableEq A] [DecidableEq A']

namespace ComponentData

omit [DecidableEq A] in
theorem map_zero (f : A → A') : (0 : ComponentData A).map f = 0 :=
  ComponentData.ext (by simp) rfl rfl

theorem map_sum (f : A → A') (F : Multiset (ComponentData A)) :
    F.sum.map f = (F.map (ComponentData.map f)).sum := by
  induction F using Multiset.induction with
  | empty => simp [map_zero]
  | cons q F ih => simp [ComponentData.map_add, ih]

omit [DecidableEq A] in
theorem Meets.map {p q : ComponentData A} (h : Meets p q) (f : A → A') :
    Meets (p.map f) (q.map f) := by
  obtain ⟨a, ha, hb⟩ := meets_iff.1 h
  exact meets_iff.2 ⟨f a, Finset.mem_image_of_mem f ha, Finset.mem_image_of_mem f hb⟩

end ComponentData

theorem countP_bind {ι β : Type*} (s : Multiset ι) (t : ι → Multiset β) (p : β → Prop)
    [DecidablePred p] : (s.bind t).countP p = (s.map fun i => (t i).countP p).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons i s ih => simp [ih]

variable {X Y : Multiset (ComponentData A)}

/-- Two pieces with a common atom may be glued first. -/
theorem amalgamate_cons_cons_of_meets {p q : ComponentData A} (h : Meets p q)
    (X : Multiset (ComponentData A)) :
    amalgamate (p ::ₘ q ::ₘ X) = amalgamate ((p + q) ::ₘ X) := by
  classical
  simp only [amalgamate, Multiset.foldr_cons]
  set F := X.foldr insertComponent 0
  rw [show insertComponent q F = (q + (F.filter (Meets q)).sum) ::ₘ F.filter (fun r => ¬Meets q r)
    from rfl, insertComponent_cons, if_pos (by simp [h])]
  have hm : ∀ r, Meets (p + q) r ↔ Meets p r ∨ Meets q r := fun r => by
    rw [meets_comm, meets_add_right, meets_comm (p := r) (q := p), meets_comm (p := r) (q := q)]
  simp only [insertComponent, hm, Multiset.filter_filter, not_or]
  congr 1
  simp only [add_assoc]
  congr 2
  rw [← Multiset.sum_add]
  congr 1
  conv_rhs => rw [← Multiset.filter_add_not (Meets q) (F.filter fun r => Meets p r ∨ Meets q r)]
  simp only [Multiset.filter_filter]
  congr 1 <;> exact Multiset.filter_congr fun r _ => by tauto

/-- Pieces that meet a given one may be glued to it first. -/
theorem amalgamate_cons_add_of_meets {p : ComponentData A} {G : Multiset (ComponentData A)}
    (hG : ∀ q ∈ G, Meets p q) (X : Multiset (ComponentData A)) :
    amalgamate (p ::ₘ (G + X)) = amalgamate ((p + G.sum) ::ₘ X) := by
  induction G using Multiset.induction generalizing p with
  | empty => simp
  | cons q G ih =>
    rw [Multiset.cons_add, amalgamate_cons_cons_of_meets (hG q (Multiset.mem_cons_self _ _)),
      ih fun r hr => ?_, Multiset.sum_cons, add_assoc]
    rw [meets_comm, meets_add_right, meets_comm (p := r) (q := p)]
    exact .inl (hG r (Multiset.mem_cons_of_mem hr))

/-- Gluing may be done before any renaming of the atoms and then continued. -/
theorem amalgamate_map_amalgamate_add (f : A → A') (X : Multiset (ComponentData A))
    (Y : Multiset (ComponentData A')) :
    amalgamate ((amalgamate X).map (ComponentData.map f) + Y) =
      amalgamate (X.map (ComponentData.map f) + Y) := by
  induction X using Multiset.induction generalizing Y with
  | empty => simp [amalgamate]
  | cons p X ih =>
    have h : amalgamate (p ::ₘ X) = insertComponent p (amalgamate X) := by simp [amalgamate]
    rw [h, Multiset.map_cons, Multiset.cons_add, ← Multiset.add_cons, ← ih, insertComponent,
      Multiset.map_cons, ComponentData.map_add, ComponentData.map_sum, Multiset.cons_add,
      ← amalgamate_cons_add_of_meets, ← add_assoc, ← Multiset.map_add, Multiset.filter_add_not,
      Multiset.add_cons]
    intro q hq
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hq
    exact (Multiset.mem_filter.1 hr).2.map f

/-- A renaming that identifies only atoms of a common glued component commutes with gluing. -/
theorem amalgamate_map_of_forall (f : A → A')
    (h : ∀ Q ∈ amalgamate X, ∀ Q' ∈ amalgamate X, ∀ a ∈ Q.boundary, ∀ b ∈ Q'.boundary,
      f a = f b → b ∈ Q.boundary) :
    amalgamate (X.map (ComponentData.map f)) = (amalgamate X).map (ComponentData.map f) := by
  have := amalgamate_map_amalgamate_add f X 0
  rw [add_zero, add_zero] at this
  rw [← this]
  refine IsSeparated.amalgamate_eq fun a => ?_
  rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
  by_cases ha : ∃ Q ∈ amalgamate X, a ∈ (Q.map f).boundary
  · obtain ⟨Q, hQ, haQ⟩ := ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 haQ
    refine le_trans (le_of_eq (Multiset.countP_congr rfl fun Q' hQ' => ?_))
      (isSeparated_amalgamate X b)
    refine propext ⟨fun hab => ?_, fun hb' => Finset.mem_image_of_mem f hb'⟩
    obtain ⟨c, hc, hcb⟩ := Finset.mem_image.1 hab
    exact h Q' hQ' Q hQ c hc b hb hcb
  · rw [Multiset.countP_eq_zero.2 fun Q hQ hab => ha ⟨Q, hQ, hab⟩]
    exact zero_le_one

/-- A piece without degree and dots inside one glued component may be left out. -/
theorem amalgamate_cons_of_subset {q Q : ComponentData A} (hd : q.degree = 0) (hd' : q.dots = 0)
    (hne : q.boundary.Nonempty) (hQ : Q ∈ amalgamate X) (hsub : q.boundary ⊆ Q.boundary) :
    amalgamate (q ::ₘ X) = amalgamate X := by
  have : amalgamate (q ::ₘ X) = insertComponent q (amalgamate X) := by simp [amalgamate]
  obtain ⟨a, ha⟩ := hne
  have huniq : ∀ R ∈ amalgamate X, Meets q R → R = Q := fun R hR hm => by
    obtain ⟨b, hb, hbR⟩ := meets_iff.1 hm
    exact (isSeparated_amalgamate X).eq_of_mem hR hQ hbR (hsub hb)
  have hcount : (amalgamate X).countP (Meets q) = 1 := by
    refine Eq.trans (Multiset.countP_congr rfl fun R hR => propext ⟨fun hm => ?_, fun haR => ?_⟩)
      (countP_amalgamate (exists_mem_amalgamate_iff.1 ⟨Q, hQ, hsub ha⟩))
    · exact huniq R hR hm ▸ hsub ha
    · exact meets_iff.2 ⟨a, ha, haR⟩
  rw [this, insertComponent_eq_map hcount]
  refine (Multiset.map_congr rfl fun R hR => ?_).trans (Multiset.map_id' _)
  split_ifs with hm
  · obtain rfl := huniq R hR hm
    exact ComponentData.ext (Finset.union_eq_right.2 hsub) (by simp [hd]) (by simp [hd'])
  · rfl

/-- Pieces without degree and dots, each inside one glued component of the others, may be left
out. -/
theorem amalgamate_add_of_forall_subset {Z : Multiset (ComponentData A)}
    (hZ : ∀ q ∈ Z, q.degree = 0 ∧ q.dots = 0 ∧ q.boundary.Nonempty ∧
      ∃ Q ∈ amalgamate X, q.boundary ⊆ Q.boundary) :
    amalgamate (Z + X) = amalgamate X := by
  induction Z using Multiset.induction with
  | empty => rw [zero_add]
  | cons q Z ih =>
    have h := ih fun r hr => hZ r (Multiset.mem_cons_of_mem hr)
    obtain ⟨hd, hd', hne, Q, hQ, hsub⟩ := hZ q (Multiset.mem_cons_self _ _)
    rw [Multiset.cons_add, amalgamate_cons_of_subset hd hd' hne (h ▸ hQ) hsub, h]

/-- Gluing may be done in stages within each of several renamed families. -/
theorem amalgamate_bind_amalgamate {ι : Type*} {B : ι → Type*} [∀ i, DecidableEq (B i)]
    (s : Multiset ι) (X : ∀ i, Multiset (ComponentData (B i))) (f : ∀ i, B i → A)
    (Y : Multiset (ComponentData A)) :
    amalgamate ((s.bind fun i => (amalgamate (X i)).map (ComponentData.map (f i))) + Y) =
      amalgamate ((s.bind fun i => (X i).map (ComponentData.map (f i))) + Y) := by
  induction s using Multiset.induction generalizing Y with
  | empty => rfl
  | cons i s ih =>
    simp only [Multiset.cons_bind, add_assoc]
    rw [amalgamate_map_amalgamate_add, add_left_comm, ih, add_left_comm]

section forgotten

variable [Fintype A']

omit [DecidableEq A'] in
theorem meets_comap_iff_of_shared {f : A' → A} {p q : ComponentData A}
    (h : ∀ a ∈ p.boundary, a ∈ q.boundary → a ∈ Set.range f) :
    Meets (p.comap f) (q.comap f) ↔ Meets p q := by
  simp only [meets_iff, mem_comap_boundary]
  constructor
  · rintro ⟨a, ha, hb⟩
    exact ⟨f a, ha, hb⟩
  · rintro ⟨a, ha, hb⟩
    obtain ⟨c, rfl⟩ := h a ha hb
    exact ⟨c, ha, hb⟩

/-- Atoms that lie on one piece only may be forgotten before gluing. -/
theorem amalgamate_map_comap_of_forgotten (f : A' → A) {Z : Multiset (ComponentData A)}
    (h : ∀ a, a ∉ Set.range f → Z.countP (fun p => a ∈ p.boundary) ≤ 1) :
    amalgamate (Z.map (comap f)) = (amalgamate Z).map (comap f) := by
  induction Z using Multiset.induction with
  | empty => rfl
  | cons p Z ih =>
    have hp : ∀ q ∈ amalgamate Z, ∀ a ∈ p.boundary, a ∈ q.boundary → a ∈ Set.range f := by
      intro q hq a ha haq
      by_contra hr
      obtain ⟨r, hr', har⟩ := exists_mem_amalgamate_iff.1 ⟨q, hq, haq⟩
      have h' := h a hr
      rw [Multiset.countP_cons, if_pos ha] at h'
      have := Multiset.countP_pos_of_mem (p := fun r => a ∈ r.boundary) hr' har
      omega
    have ih' := ih fun a ha =>
      (Multiset.countP_le_of_le _ (Multiset.le_cons_self _ _)).trans (h a ha)
    simp only [amalgamate] at ih' hp
    simp only [amalgamate, Multiset.map_cons, Multiset.foldr_cons, ih', insertComponent, comap_add,
      comap_sum, Multiset.filter_map, Function.comp_def]
    rw [Multiset.filter_congr (fun q hq => meets_comap_iff_of_shared (hp q hq)),
      Multiset.filter_congr (fun q hq => not_congr (meets_comap_iff_of_shared (hp q hq)))]

end forgotten

/-- Components without degree and dots stay so when glued. -/
theorem degree_dots_of_mem_amalgamate (hX : ∀ p ∈ X, p.degree = 0 ∧ p.dots = 0)
    {Q : ComponentData A} (hQ : Q ∈ amalgamate X) : Q.degree = 0 ∧ Q.dots = 0 := by
  obtain ⟨P, hP, rfl, -, -⟩ := exists_pieces_of_mem_amalgamate hQ
  rw [Cobordism.degree_sum, Cobordism.dots_sum]
  exact ⟨Multiset.sum_eq_zero (by simpa using fun p hp => (hX p (Multiset.mem_of_le hP hp)).1),
    Multiset.sum_eq_zero (by simpa using fun p hp => (hX p (Multiset.mem_of_le hP hp)).2)⟩

variable (X) in
/-- Two atoms lie on the same glued components. -/
def GluedTogether (a b : A) : Prop :=
  ∀ Q ∈ amalgamate X, a ∈ Q.boundary ↔ b ∈ Q.boundary

theorem GluedTogether.of_mem {p : ComponentData A} (hp : p ∈ X) {a b : A} (ha : a ∈ p.boundary)
    (hb : b ∈ p.boundary) : GluedTogether X a b :=
  fun _ hQ => ⟨mem_boundary_of_share hQ hp ha hb, mem_boundary_of_share hQ hp hb ha⟩

theorem GluedTogether.of_eqvGen {V : Type*} {l : List (Equiv.Perm V)} (pt : V → A)
    (h : ∀ σ ∈ l, ∀ v, GluedTogether X (pt v) (pt (σ v))) {v w : V}
    (hvw : Relation.EqvGen (Step l) v w) : GluedTogether X (pt v) (pt w) := by
  induction hvw with
  | rel a b hab => obtain ⟨σ, hσ, rfl⟩ := hab; exact h σ hσ a
  | refl => exact fun _ _ => Iff.rfl
  | symm _ _ _ ih => exact fun Q hQ => (ih Q hQ).symm
  | trans _ _ _ _ _ ih ih' => exact fun Q hQ => (ih Q hQ).trans (ih' Q hQ)

/-- Atoms of one component lie in one component. -/
theorem exists_subset_of_gluedTogether {a : A} (ha : ∃ p ∈ X, a ∈ p.boundary) {s : Finset A}
    (h : ∀ b ∈ s, GluedTogether X a b) : ∃ Q ∈ amalgamate X, s ⊆ Q.boundary := by
  obtain ⟨Q, hQ, haQ⟩ := exists_mem_amalgamate_iff.2 ha
  exact ⟨Q, hQ, fun b hb => (h b hb Q hQ).1 haQ⟩

/-- A piece with boundary lies in one component. -/
theorem exists_subset_of_mem {p : ComponentData A} (hp : p ∈ X) (hne : p.boundary.Nonempty) :
    ∃ Q ∈ amalgamate X, p.boundary ⊆ Q.boundary :=
  exists_subset_of_gluedTogether ⟨p, hp, hne.choose_spec⟩
    fun _ hb => .of_mem hp hne.choose_spec hb

end Canon.BarNatan
