/-
Existence of 3-2 moves.
-/
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.ThreeTwo.Replacement

/-!
# Existence of 3-2 moves

A 3-2 move removes a balanced edge that belongs to exactly three different tetrahedra.  The
vertices of these are ordered; the three edges opposite to the removed one must not run in a circle
around it, as the vertices of a triangle are ordered too.  For every such edge there is a move.

## Main results

* `QuantumTeichmuller.OrderedTriangulation.Shape.exists_isThreeTwoMoveAlong_iff`
-/

open TuraevViro
open scoped Real

noncomputable section

namespace QuantumTeichmuller

open OrderedTriangulation

variable {X : OrderedTriangulation}

/-- The gluing steps of edges can be undone. -/
theorem edgeStep_symm {x y : X.Tet × TetEdge} (h : X.EdgeStep x y) : X.EdgeStep y x := by
  obtain ⟨t, s⟩ := x
  obtain ⟨t', s'⟩ := y
  obtain ⟨k, i, j, hne, rfl, hs, hs'⟩ := h
  have h1 : X.partner (X.partner (t, k)) = (t, k) := X.partner_involutive _
  refine ⟨(X.partner (t, k)).2, i, j, fun h2 => hne ?_, ?_, hs', ?_⟩
  · exact h2.symm.trans h1
  · exact (congrArg Prod.fst h1).symm
  · rw [hs]
    exact (congrArg (fun z : X.Tet × Fin 4 => ({z.2.succAbove i, z.2.succAbove j} : Finset (Fin 4)))
      h1).symm

/-- The neighbours of three tetrahedra around an edge. -/
theorem exists_neighbour {e : X.Edge} (hi : X.IsInternalEdge e) {x : Fin 3 → X.Tet × TetEdge}
    (he : ∀ y : X.Tet × TetEdge, X.edge y.1 y.2 = e ↔ y ∈ Set.range x) (i : Fin 3) {k : Fin 4}
    (hk : k ∉ (x i).2.1) : ∃ (j : Fin 3) (l : Fin 4), l ∉ (x j).2.1 ∧
      X.partner ((x i).1, k) = ((x j).1, l) ∧ X.partner ((x i).1, k) ≠ ((x i).1, k) ∧
      ∀ m : Fin 3, k.succAbove m ∉ (x i).2.1 → l.succAbove m ∉ (x j).2.1 := by
  have hne : X.partner ((x i).1, k) ≠ ((x i).1, k) := fun h =>
    hi _ _ _ h hk ((he _).2 ⟨i, rfl⟩)
  have key : ∀ (s : TetEdge) (k : Fin 4), k ∉ s.1 → ∃ a b : Fin 3, a ≠ b ∧
      s.1 = {k.succAbove a, k.succAbove b} := by decide +kernel
  obtain ⟨a, b, hab, hs⟩ := key _ _ hk
  obtain ⟨t, l, ht⟩ : ∃ t l, X.partner ((x i).1, k) = (t, l) := ⟨_, _, rfl⟩
  have h1 : X.edge t (ThreeTwoData.sidePair l hab) = e := by
    rw [← (he (x i)).2 ⟨i, rfl⟩]
    refine Quot.sound (edgeStep_symm ⟨k, a, b, hne, ?_, hs, ?_⟩)
    · rw [ht]
    · rw [ht]
      rfl
  obtain ⟨j, hj⟩ := (he (t, _)).1 h1
  refine ⟨j, l, ?_, ?_, ht ▸ hne, ?_⟩
  · rw [hj]
    simp [(Fin.succAbove_ne l _).symm]
  · rw [hj]
    exact ht
  · rw [hj, hs]
    intro m hm
    simpa [ThreeTwoData.sidePair] using hm

/-- The tetrahedra around an edge are joined to each other by the gluings of the sides that contain
the edge. -/
theorem mem_of_forall_neighbour {e : X.Edge} {x : Fin 3 → X.Tet × TetEdge}
    (hx : Function.Injective x) (he : ∀ y : X.Tet × TetEdge, X.edge y.1 y.2 = e ↔ y ∈ Set.range x)
    {S : Set (Fin 3)} (hS : ∀ i ∈ S, ∀ k ∉ (x i).2.1, ∀ j l,
      X.partner ((x i).1, k) = ((x j).1, l) → j ∈ S) {i : Fin 3} (hi : i ∈ S) (j : Fin 3) :
    j ∈ S := by
  have hstep : ∀ {y y'}, X.EdgeStep y y' → (∃ i ∈ S, x i = y) → ∃ i ∈ S, x i = y' := by
    rintro _ y' h ⟨i, hi, rfl⟩
    obtain ⟨j, rfl⟩ := (he y').1 ((Quot.sound h).symm.trans ((he (x i)).2 ⟨i, rfl⟩))
    obtain ⟨k, a, b, -, h1, h2, -⟩ := h
    exact ⟨j, hS i hi k (by simp [h2, (Fin.succAbove_ne k _).symm]) j _ (Prod.ext h1.symm rfl), rfl⟩
  let Φ : X.Edge → Prop := Quot.lift (fun y => ∃ i ∈ S, x i = y) fun y y' h =>
    propext ⟨hstep h, hstep (edgeStep_symm h)⟩
  have h1 : Φ (X.edge (x i).1 (x i).2) := ⟨i, hi, rfl⟩
  rw [(he (x i)).2 ⟨i, rfl⟩, ← (he (x j)).2 ⟨j, rfl⟩] at h1
  obtain ⟨i', hi', h2⟩ := h1
  exact hx h2 ▸ hi'

/-- Three different tetrahedra around an edge are glued in a circle. -/
theorem exists_circle {e : X.Edge} (hi : X.IsInternalEdge e) {x : Fin 3 → X.Tet × TetEdge}
    (hx : Function.Injective fun i => (x i).1)
    (he : ∀ y : X.Tet × TetEdge, X.edge y.1 y.2 = e ↔ y ∈ Set.range x) :
    ∃ c d : Fin 3 → Fin 4, ∀ i, c i ∉ (x i).2.1 ∧ d i ∉ (x i).2.1 ∧ c i ≠ d i ∧
      X.partner ((x i).1, c i) = ((x (i + 1)).1, d (i + 1)) ∧
      ∃ m : Fin 3, (c i).succAbove m = d i ∧ (d (i + 1)).succAbove m = c (i + 1) := by
  have hx' : Function.Injective x := fun i j h => hx (congrArg Prod.fst h)
  have htwo : ∀ (s : TetEdge) (k k' k'' : Fin 4), k ∉ s.1 → k' ∉ s.1 → k ≠ k' → k'' ∉ s.1 →
      k'' = k ∨ k'' = k' := by decide +kernel
  have hinv : ∀ {i j k l}, X.partner ((x i).1, k) = ((x j).1, l) →
      X.partner ((x j).1, l) = ((x i).1, k) := fun h => by rw [← h, X.partner_involutive]
  have hu : ∀ {i j k l j' l'}, X.partner ((x i).1, k) = ((x j).1, l) →
      X.partner ((x i).1, k) = ((x j').1, l') → j = j' := fun h h' =>
    hx (Prod.mk.inj (h.symm.trans h')).1
  have h1 : ∀ {i j k l}, k ∉ (x i).2.1 → X.partner ((x i).1, k) = ((x j).1, l) → j ≠ i := by
    rintro _ i k l hk h rfl
    obtain ⟨j', l', hl', h', hne, -⟩ := exists_neighbour hi he _ hk
    obtain rfl := hu h h'
    obtain rfl := (Prod.mk.inj (h.symm.trans h')).2
    have key := mem_of_forall_neighbour hx' he (S := {i}) (fun i' hi' k' hk' j' l' h2 => by
      obtain rfl : i' = i := hi'
      rcases htwo _ _ _ _ hk hl' (fun e => hne (by rw [h, e])) hk' with rfl | rfl
      exacts [(hu h h2).symm, (hu (hinv h) h2).symm]) rfl (i + 1)
    exact (by decide : ∀ i : Fin 3, i + 1 ≠ i) i key
  have h2 : ∀ {i j k l k' l'}, k ∉ (x i).2.1 → k' ∉ (x i).2.1 → k ≠ k' →
      X.partner ((x i).1, k) = ((x j).1, l) → X.partner ((x i).1, k') ≠ ((x j).1, l') := by
    intro i j k l k' l' hk hk' hkk h h'
    have hl : l ∉ (x j).2.1 ∧ l' ∉ (x j).2.1 := by
      constructor
      · obtain ⟨j', l₁, hl₁, h₁, -⟩ := exists_neighbour hi he _ hk
        obtain rfl := hu h h₁
        exact (Prod.mk.inj (h.symm.trans h₁)).2 ▸ hl₁
      · obtain ⟨j', l₁, hl₁, h₁, -⟩ := exists_neighbour hi he _ hk'
        obtain rfl := hu h' h₁
        exact (Prod.mk.inj (h'.symm.trans h₁)).2 ▸ hl₁
    have hll : l ≠ l' := fun e => hkk (Prod.mk.inj ((hinv h).symm.trans (e ▸ hinv h'))).2
    obtain ⟨m, hm, hm'⟩ : ∃ m, m ≠ i ∧ m ≠ j :=
      (by decide : ∀ i j : Fin 3, ∃ m, m ≠ i ∧ m ≠ j) i j
    have key := mem_of_forall_neighbour hx' he (S := {i, j}) (fun i' hi' k₁ hk₁ j' l₁ h3 => by
      rcases hi' with rfl | rfl
      · rcases htwo _ _ _ _ hk hk' hkk hk₁ with rfl | rfl
        exacts [Or.inr (hu h h3).symm, Or.inr (hu h' h3).symm]
      · rcases htwo _ _ _ _ hl.1 hl.2 hll hk₁ with rfl | rfl
        exacts [Or.inl (hu (hinv h) h3).symm, Or.inl (hu (hinv h') h3).symm]) (Or.inl rfl) m
    exact key.elim hm hm'
  have h3 : ∀ i, ∃ c d : Fin 4, c ∉ (x i).2.1 ∧ d ∉ (x i).2.1 ∧ c ≠ d ∧
      (∃ l, X.partner ((x i).1, c) = ((x (i + 1)).1, l)) ∧
      ∃ l, X.partner ((x i).1, d) = ((x (i + 2)).1, l) := by
    intro i
    have key : ∀ s : TetEdge, ∃ k k' : Fin 4, k ∉ s.1 ∧ k' ∉ s.1 ∧ k ≠ k' := by decide +kernel
    obtain ⟨k, k', hk, hk', hkk⟩ := key (x i).2
    obtain ⟨j, l, -, h, -⟩ := exists_neighbour hi he _ hk
    obtain ⟨j', l', -, h', -⟩ := exists_neighbour hi he _ hk'
    have h4 : j ≠ j' := fun e => h2 hk hk' hkk h (e ▸ h')
    rcases (by decide : ∀ i j j' : Fin 3, j ≠ i → j' ≠ i → j ≠ j' →
      j = i + 1 ∧ j' = i + 2 ∨ j = i + 2 ∧ j' = i + 1) i j j' (h1 hk h) (h1 hk' h') h4 with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨k, k', hk, hk', hkk, ⟨l, h⟩, l', h'⟩, ⟨k', k, hk', hk, hkk.symm, ⟨l', h'⟩, l, h⟩]
  choose c d hc hd hcd hc' hd' using h3
  refine ⟨c, d, fun i => ⟨hc i, hd i, hcd i, ?_⟩⟩
  obtain ⟨j, l, hl, h, -, hm⟩ := exists_neighbour hi he _ (hc i)
  obtain ⟨l₁, hl₁⟩ := hc' i
  obtain rfl := hu hl₁ h
  obtain rfl : l = d (i + 1) := by
    refine (htwo _ _ _ _ (hc _) (hd _) (hcd _) hl).resolve_left ?_
    rintro rfl
    obtain ⟨l₂, hl₂⟩ := hc' (i + 1)
    exact (by decide : ∀ i : Fin 3, i + 1 + 1 ≠ i) i (hu hl₂ (hinv h))
  refine ⟨h, ?_⟩
  obtain ⟨m, hm'⟩ := Fin.exists_succAbove_eq (hcd i).symm
  refine ⟨m, hm', (htwo _ _ _ _ (hc _) (hd _) (hcd _) (hm m (hm' ▸ hd i))).resolve_right ?_⟩
  exact Fin.succAbove_ne _ _

set_option synthInstance.maxSize 1000 in
/-- The five points of three tetrahedra around an edge can be ordered unless the three other points
are in cyclic order. -/
theorem exists_five_points : ∀ c₀ c₁ c₂ d₀ d₁ d₂ : Fin 4, c₀ ≠ d₀ ∧ c₁ ≠ d₁ ∧ c₂ ≠ d₂ ∧
    (∃ m : Fin 3, c₀.succAbove m = d₀ ∧ d₁.succAbove m = c₁) ∧
    (∃ m : Fin 3, c₁.succAbove m = d₁ ∧ d₂.succAbove m = c₂) ∧
    (∃ m : Fin 3, c₂.succAbove m = d₂ ∧ d₀.succAbove m = c₀) ∧
    ¬(c₀ < d₀ ∧ c₁ < d₁ ∧ c₂ < d₂) ∧ ¬(d₀ < c₀ ∧ d₁ < c₁ ∧ d₂ < c₂) →
    ∃ r₀ r₁ r₂ : Fin 5, r₀.succAbove c₀ = r₁ ∧ r₀.succAbove d₀ = r₂ ∧
      r₁.succAbove c₁ = r₂ ∧ r₁.succAbove d₁ = r₀ ∧ r₂.succAbove c₂ = r₀ ∧
      r₂.succAbove d₂ = r₁ := by
  decide +kernel

/-- Five ordered points for three tetrahedra around an edge. -/
theorem exists_labels {e : X.Edge} (hi : X.IsInternalEdge e) {x : Fin 3 → X.Tet × TetEdge}
    (hx : Function.Injective fun i => (x i).1)
    (he : ∀ y : X.Tet × TetEdge, X.edge y.1 y.2 = e ↔ y ∈ Set.range x)
    (hσ : ¬∃ σ : ℤˣ, ∀ i, (-1) ^ ((x i).2.parameterIndex : ℕ) * X.sign (x i).1 = σ) :
    ∃ (p q : Fin 5) (r : Fin 3 → Fin 5), p < q ∧ Function.Injective r ∧
      (∀ z, (z ≠ p ∧ z ≠ q) ↔ z ∈ Set.range r) ∧
      (∀ i j k l, (r i).succAbove k = r j → (r j).succAbove l = r i →
        X.partner ((x i).1, k) = ((x j).1, l)) ∧
      ∀ i, (x i).2.1.image (r i).succAbove = {p, q} := by
  obtain ⟨c, d, h⟩ := exists_circle hi hx he
  -- the three opposite edges do not run in a circle
  have hε : ∀ i, (c i < d i ↔ c (i + 1) < d (i + 1)) →
      (-1) ^ ((x i).2.parameterIndex : ℕ) * X.sign (x i).1 =
        (-1) ^ ((x (i + 1)).2.parameterIndex : ℕ) * X.sign (x (i + 1)).1 := by
    intro i hcd
    obtain ⟨hc, hd, hne, hp, m, hm, hm'⟩ := h i
    obtain ⟨hc', hd', hne', -⟩ := h (i + 1)
    have k1 : ∀ (s : TetEdge) (c d : Fin 4), c ∉ s.1 → d ∉ s.1 → c ≠ d →
        (-1 : ℤˣ) ^ (s.parameterIndex : ℕ) = -((-1) ^ (c : ℕ) * (-1) ^ (d : ℕ)) := by
      decide +kernel
    have k2 : ∀ (m : Fin 3) (c d c' d' : Fin 4), c.succAbove m = d → d'.succAbove m = c' →
        (c < d ↔ c' < d') → (-1 : ℤˣ) ^ (d : ℕ) * (-1) ^ (c' : ℕ) = -1 := by decide +kernel
    have k3 : ∀ A B A' B' t t' : ℤˣ, B' * t' = -(A * t) → B * A' = -1 →
        -(A * B) * t = -(A' * B') * t' := by decide
    have h1 := X.sign_partner ((x i).1, c i)
    rw [hp] at h1
    rw [k1 _ _ _ hc hd hne, k1 _ _ _ hc' hd' hne']
    refine k3 _ _ _ _ _ _ (h1 fun h2 => ?_) (k2 m _ _ _ _ hm hm' hcd)
    exact (by decide : ∀ i : Fin 3, i + 1 ≠ i) i (hx (Prod.mk.inj h2).1)
  obtain ⟨r, hr⟩ : ∃ r : Fin 3 → Fin 5, ∀ i, (r i).succAbove (c i) = r (i + 1) ∧
      (r i).succAbove (d i) = r (i + 2) := by
    have h4 : (c 0 < d 0 ↔ c 1 < d 1) → (c 1 < d 1 ↔ c 2 < d 2) → False := fun h1 h2 =>
      hσ ⟨_, fun i => by
        have e1 := hε 0 h1
        have e2 := hε 1 h2
        fin_cases i
        exacts [rfl, e1.symm, (e1.trans e2).symm]⟩
    obtain ⟨r₀, r₁, r₂, h1, h2, h3, h4, h5, h6⟩ := exists_five_points (c 0) (c 1) (c 2) (d 0) (d 1)
      (d 2) ⟨(h 0).2.2.1, (h 1).2.2.1, (h 2).2.2.1, (h 0).2.2.2.2, (h 1).2.2.2.2, (h 2).2.2.2.2,
        fun h5 => h4 (iff_of_true h5.1 h5.2.1) (iff_of_true h5.2.1 h5.2.2),
        fun h5 => h4 (iff_of_false h5.1.not_gt h5.2.1.not_gt)
          (iff_of_false h5.2.1.not_gt h5.2.2.not_gt)⟩
    refine ⟨![r₀, r₁, r₂], fun i => ?_⟩
    fin_cases i
    exacts [⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩]
  have hr1 : ∀ i, r i ≠ r (i + 1) := fun i => (hr i).1 ▸ (Fin.succAbove_ne _ _).symm
  have hr2 : ∀ i, r i ≠ r (i + 2) := fun i => (hr i).2 ▸ (Fin.succAbove_ne _ _).symm
  have hcases : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2 := by decide
  have hinj : Function.Injective r := fun i j e => by
    rcases hcases i j with rfl | rfl | rfl
    exacts [rfl, absurd e (hr1 i), absurd e (hr2 i)]
  obtain ⟨p, q, hpq, hz⟩ : ∃ p q : Fin 5, p < q ∧ ∀ z, (z ≠ p ∧ z ≠ q) ↔ z ∈ Set.range r := by
    have key : ∀ r₀ r₁ r₂ : Fin 5, r₀ ≠ r₁ ∧ r₁ ≠ r₂ ∧ r₂ ≠ r₀ → ∃ p q : Fin 5, p < q ∧
        ∀ z, (z ≠ p ∧ z ≠ q) ↔ r₀ = z ∨ r₁ = z ∨ r₂ = z := by decide +kernel
    obtain ⟨p, q, hpq, hz⟩ := key (r 0) (r 1) (r 2) ⟨hr1 0, hr1 1, hr1 2⟩
    refine ⟨p, q, hpq, fun z => (hz z).trans ?_⟩
    simp [Fin.exists_fin_succ]
  refine ⟨p, q, r, hpq, hinj, hz, fun i j k l hk hl => ?_, fun i => ?_⟩
  · rcases hcases i j with rfl | rfl | rfl
    · exact absurd hk (Fin.succAbove_ne _ _)
    · obtain rfl := Fin.succAbove_right_injective (hk.trans (hr i).1.symm)
      have h1 := (hr (i + 1)).2
      rw [(by decide : ∀ i : Fin 3, i + 1 + 2 = i) i] at h1
      obtain rfl := Fin.succAbove_right_injective (hl.trans h1.symm)
      exact (h i).2.2.2.1
    · obtain rfl := Fin.succAbove_right_injective (hk.trans (hr i).2.symm)
      have h1 := (hr (i + 2)).1
      have h2 := (h (i + 2)).2.2.2.1
      rw [(by decide : ∀ i : Fin 3, i + 2 + 1 = i) i] at h1 h2
      obtain rfl := Fin.succAbove_right_injective (hl.trans h1.symm)
      rw [← h2, X.partner_involutive]
  · refine Finset.eq_of_subset_of_card_le (fun z hz' => ?_) ?_
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hz'
      by_contra hn
      obtain ⟨j, hj⟩ := (hz _).1 (by simpa using hn)
      rcases hcases i j with rfl | rfl | rfl
      · exact Fin.succAbove_ne _ _ hj.symm
      · exact (h i).1 (Fin.succAbove_right_injective ((hr i).1.trans hj) ▸ hm)
      · exact (h i).2.1 (Fin.succAbove_right_injective ((hr i).2.trans hj) ▸ hm)
    · rw [Finset.card_image_of_injective _ Fin.succAbove_right_injective, (x i).2.2,
        Finset.card_pair hpq.ne]

/-- The angle at the edge `pq` of a tetrahedron. -/
theorem fiveAngle_of_image_eq {r p q : Fin 5} {s : TetEdge} (h : s.1.image r.succAbove = {p, q})
    (w : Fin 3 → ℝ) : fiveAngle r p q w = w s.parameterIndex := by
  rw [fiveAngle, Finset.sum_eq_single s (fun s' _ hs => if_neg fun h' => hs ?_) (by simp), if_pos h]
  exact ThreeTwoData.image_succAbove_injective r _ _ (h'.trans h.symm)

open Classical in
/-- The weight of an edge around which there are three different tetrahedra. -/
theorem weight_eq_sum (α : X.Shape) {e : X.Edge} {x : Fin 3 → X.Tet × TetEdge}
    (hx : Function.Injective x) (he : ∀ y : X.Tet × TetEdge, X.edge y.1 y.2 = e ↔ y ∈ Set.range x) :
    α.weight e = ∑ i, α.angle (x i).1 (x i).2.parameterIndex := by
  have h1 : (Finset.univ.filter fun y : X.Tet × TetEdge => X.edge y.1 y.2 = e) =
      Finset.univ.image x := by
    ext y
    simp [he]
  rw [Shape.weight, ← Finset.sum_filter, h1, Finset.sum_image fun i _ j _ h => hx h]

/-- **Every balanced edge of three tetrahedra admits a 3-2 move**: let an internal edge `e` with the
angle `2π` belong to exactly three different tetrahedra, whose edges opposite to `e` do not all run
in the same direction around it. Then there is a 3-2 move along `e`. -/
theorem OrderedTriangulation.Shape.exists_isThreeTwoMoveAlong (α : X.Shape) (ℓ : ℝ) {e : X.Edge}
    (hi : X.IsInternalEdge e) (hw : α.weight e = 2 * π) {x : Fin 3 → X.Tet × TetEdge}
    (hx : Function.Injective fun i => (x i).1)
    (he : ∀ y : X.Tet × TetEdge, X.edge y.1 y.2 = e ↔ y ∈ Set.range x)
    (hσ : ¬∃ σ : ℤˣ, ∀ i, (-1) ^ ((x i).2.parameterIndex : ℕ) * X.sign (x i).1 = σ) :
    ∃ (Y : OrderedTriangulation) (β : Y.Shape) (ℓ' : ℝ) (B : X.BoundaryFace ≃ Y.BoundaryFace),
      α.IsThreeTwoMoveAlong e β ℓ ℓ' B := by
  classical
  obtain ⟨p, q, r, hpq, hr, hz, hg, himg⟩ := exists_labels hi hx he hσ
  let R : Fin 3 ≃ {r : Fin 5 // r ≠ p ∧ r ≠ q} :=
    (Equiv.ofInjective r hr).trans (Equiv.subtypeEquivRight fun z => (hz z).symm)
  let u : {r : Fin 5 // r ≠ p ∧ r ≠ q} ⊕ ((Set.range fun i => (x i).1)ᶜ : Set X.Tet) ≃ X.Tet :=
    (Equiv.sumCongr (R.symm.trans (Equiv.ofInjective _ hx)) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl _)
  have hu : ∀ i, u (.inl (R i)) = (x i).1 := fun i => by simp [u]
  have hR : ∀ i, (R i).1 = r i := fun i => rfl
  have h2π : ∑ r, fiveAngle r.1 p q (α.angle (u (.inl r))) = 2 * π := by
    rw [← hw, weight_eq_sum α (fun i j h => hx (congrArg Prod.fst h)) he, ← R.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hu, hR, fiveAngle_of_image_eq (himg i)]
  obtain ⟨Y, β, ℓ', B, h⟩ := exists_isThreeTwoMoveAlong_of_glue α ℓ hpq u
    (fun r r' k l hk hl => by
      obtain ⟨i, rfl⟩ := R.surjective r
      obtain ⟨j, rfl⟩ := R.surjective r'
      rw [hu, hu]
      exact hg i j k l hk hl) h2π (r₀ := R 0) (himg 0)
  rw [hu, (he (x 0)).2 ⟨0, rfl⟩] at h
  exact ⟨Y, β, ℓ', B, h⟩

set_option synthInstance.maxSize 1000 in
/-- Of the three tetrahedra around the edge `pq` the first two have different signs at this edge. -/
theorem parameterIndex_ne : ∀ p q a a' : Fin 5, p < q → a < a' →
    (∃ a'', a' < a'' ∧ a'' ≠ p ∧ a'' ≠ q) → (a ≠ p ∧ a ≠ q) → (a' ≠ p ∧ a' ≠ q) →
    ∀ s s' : TetEdge, s.1.image a.succAbove = {p, q} → s'.1.image a'.succAbove = {p, q} →
      (-1 : ℤˣ) ^ (s.parameterIndex : ℕ) * (-1) ^ (a : ℕ) ≠
        (-1) ^ (s'.parameterIndex : ℕ) * (-1) ^ (a' : ℕ) := by
  decide +kernel

/-- The edge removed by a 3-2 move belongs to exactly three different tetrahedra, whose edges
opposite to it do not all run in the same direction around it. -/
theorem OrderedTriangulation.Shape.IsThreeTwoMoveAlong.exists_three_tetrahedra
    {Y : OrderedTriangulation} {α : X.Shape} {e : X.Edge} {β : Y.Shape} {ℓ ℓ' : ℝ}
    {B : X.BoundaryFace ≃ Y.BoundaryFace} (h : α.IsThreeTwoMoveAlong e β ℓ ℓ' B) :
    ∃ x : Fin 3 → X.Tet × TetEdge, (Function.Injective fun i => (x i).1) ∧
      (∀ y : X.Tet × TetEdge, X.edge y.1 y.2 = e ↔ y ∈ Set.range x) ∧
      ¬∃ σ : ℤˣ, ∀ i, (-1) ^ ((x i).2.parameterIndex : ℕ) * X.sign (x i).1 = σ := by
  obtain ⟨D, σ, rfl, hσ, -⟩ := h
  have key : ∀ p q r : Fin 5, p < q → (r ≠ p ∧ r ≠ q) →
      ∃ s : TetEdge, s.1.image r.succAbove = {p, q} := by
    decide +kernel
  choose s hs using fun r : {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q} => key _ _ _ D.pq_lt r.2
  let R : Fin 3 → {r : Fin 5 // r ≠ D.p ∧ r ≠ D.q} :=
    ![⟨D.a, D.mem_a⟩, ⟨D.a', D.mem_a'⟩, ⟨D.a'', D.mem_a''⟩]
  have hR : StrictMono fun i => (R i).1 := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    exacts [D.a_lt, D.a'_lt]
  refine ⟨fun i => (D.u (.inl (R i)), s (R i)), fun i j h => hR.injective ?_, fun y => ?_, ?_⟩
  · exact congrArg Subtype.val (Sum.inl_injective (D.u.injective h))
  · rw [D.edge_eq_pivot_iff]
    constructor
    · intro h'
      obtain ⟨t, s'⟩ := y
      obtain ⟨r | o, rfl⟩ := D.u.surjective t
      · rw [D.labelThree_inl] at h'
        obtain rfl : s r = s' := ThreeTwoData.image_succAbove_injective _ _ _
          ((hs r).trans (Sum.inl_injective h').symm)
        obtain ⟨i, rfl⟩ : ∃ i, R i = r := by
          rcases (D.mem_iff r.1).1 r.2 with h | h | h
          exacts [⟨0, Subtype.ext h.symm⟩, ⟨1, Subtype.ext h.symm⟩, ⟨2, Subtype.ext h.symm⟩]
        exact ⟨i, rfl⟩
      · simp at h'
    · rintro ⟨i, rfl⟩
      rw [D.labelThree_inl, hs]
  · rintro ⟨σ', h'⟩
    simp only [hσ] at h'
    have hc : ∀ A B A' B' σ σ' : ℤˣ, A * (-σ * B) = σ' → A' * (-σ * B') = σ' → A * B = A' * B' := by
      decide
    exact parameterIndex_ne _ _ _ _ D.pq_lt D.a_lt ⟨_, D.a'_lt, D.mem_a''⟩ D.mem_a D.mem_a' _ _
      (hs _) (hs _) (hc _ _ _ _ _ _ (h' 0) (h' 1))

/-- **When there is a 3-2 move along an edge**: exactly when the edge is internal and balanced and
belongs to three different tetrahedra and to no others, whose edges opposite to it do not all run in
the same direction around it. -/
theorem OrderedTriangulation.Shape.exists_isThreeTwoMoveAlong_iff (α : X.Shape) (ℓ : ℝ)
    {e : X.Edge} : (∃ (Y : OrderedTriangulation) (β : Y.Shape) (ℓ' : ℝ)
      (B : X.BoundaryFace ≃ Y.BoundaryFace), α.IsThreeTwoMoveAlong e β ℓ ℓ' B) ↔
    X.IsInternalEdge e ∧ α.weight e = 2 * π ∧ ∃ x : Fin 3 → X.Tet × TetEdge,
      (Function.Injective fun i => (x i).1) ∧
      (∀ y : X.Tet × TetEdge, X.edge y.1 y.2 = e ↔ y ∈ Set.range x) ∧
      ¬∃ σ : ℤˣ, ∀ i, (-1) ^ ((x i).2.parameterIndex : ℕ) * X.sign (x i).1 = σ :=
  ⟨fun ⟨_, _, _, _, h⟩ => ⟨h.exists_edge.1, h.exists_edge.2.1, h.exists_three_tetrahedra⟩,
    fun ⟨hi, hw, _, hx, he, hσ⟩ => α.exists_isThreeTwoMoveAlong ℓ hi hw hx he hσ⟩

end QuantumTeichmuller

end
