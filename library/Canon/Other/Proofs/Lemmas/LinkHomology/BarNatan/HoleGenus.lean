import Canon.Other.Proofs.Lemmas.LinkHomology.MatchingOrbits

/-!
# The surface of two fillings of the holes of a matching

A matching `u` of points, some of which are on the rim, is filled by two matchings of the others,
each of which then pairs the points of the rim along paths and leaves some loops. The inequality
of three matchings bounds the orbits, the loops and the paths of both fillings.
-/

namespace Canon.BarNatan

variable {V : Type*} [Fintype V] [DecidableEq V] {R W : Finset V} {u s s' t t' : Equiv.Perm V}

/-- The filling `s` of the points off `R` pairs the points of `R` by `s'` along paths. -/
structure PairsRim (R : Finset V) (u s s' : Equiv.Perm V) : Prop where
  apply_apply : ∀ a, s (s a) = a
  rim_apply_apply : ∀ a, s' (s' a) = a
  fixed : ∀ a ∈ R, s a = a
  rim_fixed : ∀ a ∉ R, s' a = a
  rim_mem : ∀ a ∈ R, s' a ∈ R
  joins : ∀ a ∈ R, ∀ b ∈ R, Relation.EqvGen (Step [s, u]) a b ↔ b = a ∨ b = s' a

omit [Fintype V] [DecidableEq V] in
/-- Orbits inside a set closed under two involutions only depend on their values there. -/
theorem eqvGen_step_congr {σ₁ σ₂ τ₁ τ₂ : Equiv.Perm V} (P : V → Prop) {a : V} (ha : P a)
    (hP : ∀ σ ∈ [σ₁, σ₂], ∀ x, P x → P (σ x))
    (heq : ∀ x, P x → σ₁ x = τ₁ x ∧ σ₂ x = τ₂ x) (hσ₁ : ∀ x, σ₁ (σ₁ x) = x)
    (hσ₂ : ∀ x, σ₂ (σ₂ x) = x) (hτ₁ : ∀ x, τ₁ (τ₁ x) = x) (hτ₂ : ∀ x, τ₂ (τ₂ x) = x) {b : V} :
    Relation.EqvGen (Step [σ₁, σ₂]) a b ↔ Relation.EqvGen (Step [τ₁, τ₂]) a b := by
  have hmem : ∀ {ρ₁ ρ₂ : Equiv.Perm V}, (∀ x, P x → P (ρ₁ x) ∧ P (ρ₂ x)) →
      (∀ x, ρ₁ (ρ₁ x) = x) → (∀ x, ρ₂ (ρ₂ x) = x) → ∀ {ξ₁ ξ₂ : Equiv.Perm V},
      (∀ x, P x → ρ₁ x = ξ₁ x ∧ ρ₂ x = ξ₂ x) → ∀ {x y : V}, Relation.EqvGen (Step [ρ₁, ρ₂]) x y →
        (P x ↔ P y) ∧ (P x → Relation.EqvGen (Step [ξ₁, ξ₂]) x y) := by
    intro ρ₁ ρ₂ hcl h₁ h₂ ξ₁ ξ₂ hξ x y hxy
    induction hxy with
    | rel x y hxy =>
      obtain ⟨σ, hσ, rfl⟩ := hxy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl
      · exact ⟨⟨fun hx => (hcl x hx).1, fun hx => h₁ x ▸ (hcl _ hx).1⟩,
          fun hx => .rel _ _ ⟨ξ₁, by simp, ((hξ x hx).1).symm⟩⟩
      · exact ⟨⟨fun hx => (hcl x hx).2, fun hx => h₂ x ▸ (hcl _ hx).2⟩,
          fun hx => .rel _ _ ⟨ξ₂, by simp, ((hξ x hx).2).symm⟩⟩
    | refl x => exact ⟨Iff.rfl, fun _ => .refl _⟩
    | symm x y _ ih => exact ⟨ih.1.symm, fun hy => .symm _ _ (ih.2 (ih.1.2 hy))⟩
    | trans x y z _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hx => .trans _ _ _ (ih.2 hx) (ih'.2 (ih.1.1 hx))⟩
  have hσ : ∀ x, P x → P (σ₁ x) ∧ P (σ₂ x) := fun x hx =>
    ⟨hP σ₁ (by simp) x hx, hP σ₂ (by simp) x hx⟩
  exact ⟨fun h => (hmem hσ hσ₁ hσ₂ heq h).2 ha,
    fun h => (hmem (fun x hx => (heq x hx).1 ▸ (heq x hx).2 ▸ hσ x hx) hτ₁ hτ₂
      (fun x hx => ⟨(heq x hx).1.symm, (heq x hx).2.symm⟩) h).2 ha⟩

namespace PairsRim

variable (h : PairsRim R u s s')

include h

omit [Fintype V] in
theorem mul_mul_apply (a : V) : (s * s') ((s * s') a) = a := by
  by_cases ha : a ∈ R
  · simp [h.fixed _ (h.rim_mem a ha), h.rim_apply_apply, h.fixed a ha]
  · have hs : s a ∉ R := fun hb => ha (by
      have := h.fixed _ hb
      rw [h.apply_apply] at this
      exact this.symm ▸ hb)
    simp [h.rim_fixed a ha, h.rim_fixed _ hs, h.apply_apply]

omit [Fintype V] [DecidableEq V] in
theorem mul_apply_of_mem {a : V} (ha : a ∈ R) : (s * s') a = s' a := by
  simp [h.fixed _ (h.rim_mem a ha)]

omit [Fintype V] [DecidableEq V] in
theorem mul_apply_of_notMem {a : V} (ha : a ∉ R) : (s * s') a = s a := by
  simp [h.rim_fixed a ha]

omit [Fintype V] in
theorem mul_apply_mem_iff (a : V) : (s * s') a ∈ R ↔ a ∈ R := by
  refine ⟨fun hb => ?_, fun ha => h.mul_apply_of_mem ha ▸ h.rim_mem a ha⟩
  by_contra ha
  have := h.mul_mul_apply a
  rw [h.mul_apply_of_mem hb] at this
  exact ha (this ▸ h.rim_mem _ hb)

omit [Fintype V] in
/-- Closing the paths joins no new points. -/
theorem eqvGen_iff {l : List (Equiv.Perm V)} (hu : u ∈ l) {a b : V} :
    Relation.EqvGen (Step ((s * s') :: l)) a b ↔ Relation.EqvGen (Step (s :: l)) a b := by
  constructor <;> intro hab
  · induction hab with
    | rel x y hxy =>
      obtain ⟨σ, hσ, rfl⟩ := hxy
      rcases List.mem_cons.1 hσ with rfl | hσ
      · by_cases hx : x ∈ R
        · rw [h.mul_apply_of_mem hx]
          refine ((h.joins x hx _ (h.rim_mem x hx)).2 (.inr rfl)).mono fun c d ⟨τ, hτ, e⟩ => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
          rcases hτ with rfl | rfl
          exacts [⟨τ, List.mem_cons_self, e⟩, ⟨τ, List.mem_cons_of_mem _ hu, e⟩]
        · rw [h.mul_apply_of_notMem hx]
          exact .rel _ _ ⟨s, List.mem_cons_self, rfl⟩
      · exact .rel _ _ ⟨σ, List.mem_cons_of_mem _ hσ, rfl⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  · induction hab with
    | rel x y hxy =>
      obtain ⟨σ, hσ, rfl⟩ := hxy
      rcases List.mem_cons.1 hσ with rfl | hσ
      · by_cases hx : x ∈ R
        · rw [h.fixed x hx]
          exact .refl _
        · exact .rel _ _ ⟨_, List.mem_cons_self, h.mul_apply_of_notMem hx⟩
      · exact .rel _ _ ⟨σ, List.mem_cons_of_mem _ hσ, rfl⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

theorem orbitSet_mul {l : List (Equiv.Perm V)} (hu : u ∈ l) :
    orbitSet ((s * s') :: l) = orbitSet (s :: l) := by
  ext a b
  rw [mem_orbitSet, mem_orbitSet, h.eqvGen_iff hu]

/-- The orbits of a filling are its paths, two points of the rim on each, and its loops. -/
theorem two_mul_orbitCount (hu : ∀ a, u (u a) = a) (hWu : ∀ a ∈ W, u a ∈ W)
    (hWs : ∀ a ∈ W, s a ∈ W) (hW : ∀ a ∈ W, s' a ∈ W) (hs' : ∀ a ∈ R, s' a ≠ a) :
    2 * orbitCount [s, u] W =
      (W ∩ R).card + 2 * ((W.image (orbitSet [s, u])).filter fun C => Disjoint C R).card := by
  have hcl : ∀ σ ∈ [s, u], ∀ a, σ a ∈ W ↔ a ∈ W := by
    intro σ hσ a
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl
    · exact ⟨fun ha => h.apply_apply a ▸ hWs _ ha, hWs a⟩
    · exact ⟨fun ha => hu a ▸ hWu _ ha, hWu a⟩
  have hsplit : (W.image (orbitSet [s, u])).filter (fun C => ¬Disjoint C R) =
      (W ∩ R).image (orbitSet [s, u]) := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_inter]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hC⟩
      obtain ⟨b, hb, hbR⟩ := Finset.not_disjoint_iff.1 hC
      exact ⟨b, ⟨orbitSet_subset hcl ha hb, hbR⟩,
        (orbitSet_eq_iff.2 (mem_orbitSet.1 hb)).symm⟩
    · rintro ⟨a, ⟨ha, haR⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, Finset.not_disjoint_iff.2 ⟨a, mem_orbitSet_self, haR⟩⟩
  have hpair : (W ∩ R).card = 2 * ((W ∩ R).image (orbitSet [s, u])).card := by
    rw [Finset.card_eq_sum_card_image (orbitSet [s, u]), Finset.sum_const_nat (m := 2), mul_comm]
    intro C hC
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hC
    rw [Finset.mem_inter] at ha
    rw [Finset.card_eq_two]
    refine ⟨a, s' a, (hs' a ha.2).symm, Finset.ext fun b => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨-, hb⟩, e⟩
      exact (h.joins a ha.2 b hb).1 (orbitSet_eq_iff.1 e.symm)
    · intro hb
      have hbR : b ∈ R := by rcases hb with rfl | rfl <;> [exact ha.2; exact h.rim_mem a ha.2]
      exact ⟨⟨by rcases hb with rfl | rfl <;> [exact ha.1; exact hW a ha.1], hbR⟩,
        (orbitSet_eq_iff.2 ((h.joins a ha.2 b hbR).2 hb)).symm⟩
  rw [orbitCount, ← Finset.card_filter_add_card_filter_not (fun C => Disjoint C R), hsplit]
  omega

end PairsRim

/-- The count of the surface spanned by two fillings of the holes, on a set of points closed
under all the pairings. -/
theorem exists_genus_two_fillings {col : V → Bool} (hu : ∀ a, u (u a) = a)
    (cu : ∀ a, col (u a) = !col a) (hs : PairsRim R u s s') (ht : PairsRim R u t t')
    (cs : ∀ a ∉ R, col (s a) = !col a) (cs' : ∀ a ∈ R, col (s' a) = !col a)
    (ct : ∀ a ∉ R, col (t a) = !col a) (ct' : ∀ a ∈ R, col (t' a) = !col a)
    (Wu : ∀ a ∈ W, u a ∈ W) (Ws : ∀ a ∈ W, s a ∈ W) (Wt : ∀ a ∈ W, t a ∈ W)
    (Ws' : ∀ a ∈ W, s' a ∈ W) (Wt' : ∀ a ∈ W, t' a ∈ W) :
    ∃ g : ℕ, 2 * (orbitCount [s, t] (W \ R) + orbitCount [s', t'] (W ∩ R)) + 2 * (W ∩ R).card +
        2 * ((W.image (orbitSet [s, u])).filter fun C => Disjoint C R).card +
        2 * ((W.image (orbitSet [t, u])).filter fun C => Disjoint C R).card + 4 * g =
      W.card + 4 * orbitCount [s, t, u] W := by
  have nofix : ∀ {a b : V}, col b = !col a → b ≠ a := fun {a b} e h => by
    subst h; cases hb : col b <;> simp [hb] at e
  have col_mul : ∀ {σ σ' : Equiv.Perm V}, PairsRim R u σ σ' → (∀ a ∉ R, col (σ a) = !col a) →
      (∀ a ∈ R, col (σ' a) = !col a) → ∀ a, col ((σ * σ') a) = !col a := by
    intro σ σ' h c c' a
    by_cases ha : a ∈ R
    · exact h.mul_apply_of_mem ha ▸ c' a ha
    · exact h.mul_apply_of_notMem ha ▸ c a ha
  obtain ⟨g, hg⟩ := exists_genus_matchings_on (s := s * s') (t := t * t') (u := u)
    hs.mul_mul_apply ht.mul_mul_apply hu (col_mul hs cs cs') (col_mul ht ct ct') cu
    (fun a ha => Ws _ (Ws' a ha)) (fun a ha => Wt _ (Wt' a ha)) Wu
  refine ⟨g, ?_⟩
  have e₁ : orbitCount [t * t', u] W = orbitCount [t, u] W := by
    rw [orbitCount, orbitCount, ht.orbitSet_mul (by simp)]
  have e₂ : orbitCount [s * s', u] W = orbitCount [s, u] W := by
    rw [orbitCount, orbitCount, hs.orbitSet_mul (by simp)]
  have e₃ : orbitCount [s * s', t * t', u] W = orbitCount [s, t, u] W := by
    rw [orbitCount, orbitCount, hs.orbitSet_mul (by simp)]
    have hswap : ∀ (a b c : Equiv.Perm V), orbitSet [a, b, c] =
        orbitSet [b, a, c] := fun a b c => by
      ext x y
      simp only [mem_orbitSet]
      constructor <;> intro h <;> refine h.mono fun p q hpq => ?_ <;>
        obtain ⟨σ, hσ, e⟩ := hpq <;> refine ⟨σ, ?_, e⟩ <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ ⊢ <;> tauto
    rw [hswap, ht.orbitSet_mul (by simp), hswap]
  have e₄ : orbitCount [s * s', t * t'] W =
      orbitCount [s, t] (W \ R) + orbitCount [s', t'] (W ∩ R) := by
    have hcl : ∀ σ ∈ [s * s', t * t'], ∀ a, σ a ∈ R ↔ a ∈ R := by
      intro σ hσ a
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl
      exacts [hs.mul_apply_mem_iff a, ht.mul_apply_mem_iff a]
    have hside : ∀ {a b : V}, Relation.EqvGen (Step [s * s', t * t']) a b → (a ∈ R ↔ b ∈ R) := by
      intro a b h
      induction h with
      | rel a b h => obtain ⟨σ, hσ, rfl⟩ := h; exact (hcl σ hσ a).symm
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    have hoff : ∀ a ∉ R, orbitSet [s * s', t * t'] a = orbitSet [s, t] a := fun a ha => by
      ext b
      simp only [mem_orbitSet]
      exact eqvGen_step_congr (fun x => x ∉ R) ha (fun σ hσ x hx => (not_congr (hcl σ hσ x)).2 hx)
        (fun x hx => ⟨hs.mul_apply_of_notMem hx, ht.mul_apply_of_notMem hx⟩) hs.mul_mul_apply
        ht.mul_mul_apply hs.apply_apply ht.apply_apply
    have hon : ∀ a ∈ R, orbitSet [s * s', t * t'] a = orbitSet [s', t'] a := fun a ha => by
      ext b
      simp only [mem_orbitSet]
      exact eqvGen_step_congr (fun x => x ∈ R) ha (fun σ hσ x hx => (hcl σ hσ x).2 hx)
        (fun x hx => ⟨hs.mul_apply_of_mem hx, ht.mul_apply_of_mem hx⟩) hs.mul_mul_apply
        ht.mul_mul_apply hs.rim_apply_apply ht.rim_apply_apply
    rw [orbitCount, orbitCount, orbitCount, ← Finset.card_union_of_disjoint,
      ← Finset.image_congr fun a ha => hoff a (Finset.mem_sdiff.1 ha).2,
      ← Finset.image_congr fun a ha => hon a (Finset.mem_inter.1 ha).2, ← Finset.image_union,
      Finset.sdiff_union_inter]
    refine Finset.disjoint_left.2 fun C hC hC' => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hC
    obtain ⟨b, hb, e⟩ := Finset.mem_image.1 hC'
    rw [← hoff a (Finset.mem_sdiff.1 ha).2, ← hon b (Finset.mem_inter.1 hb).2] at e
    exact (Finset.mem_sdiff.1 ha).2
      ((hside (orbitSet_eq_iff.1 e)).1 (Finset.mem_inter.1 hb).2)
  have h₁ := hs.two_mul_orbitCount hu Wu Ws Ws' fun a ha => nofix (cs' a ha)
  have h₂ := ht.two_mul_orbitCount hu Wu Wt Wt' fun a ha => nofix (ct' a ha)
  rw [e₁, e₂, e₃, e₄] at hg
  omega

end Canon.BarNatan
