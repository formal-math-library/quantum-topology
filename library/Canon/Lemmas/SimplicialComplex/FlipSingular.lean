import Canon.Lemmas.SimplicialComplex.Circle
import Canon.Lemmas.SimplicialComplex.Flip

/-!
# Flips of circles and of pairs of points

A flip of a circle that replaces an edge by a new corner, or a corner by an edge, is again a
circle; the boundary of a triangle is a circle.  A flip that replaces one of two points by a new
point gives two points; the boundary of an edge consists of two points.
-/

namespace PreAbstractSimplicialComplex

variable {V : Type*} [DecidableEq V]

/-- Inserting a new corner `v` between the first two corners of a closed polygon is the flip
that replaces their edge by `v`. -/
theorem IsCycleOf.flip_cons_cons {L : PreAbstractSimplicialComplex V} {x y v : V} {m : List V}
    (h : L.IsCycleOf (x :: y :: m)) (hv : {v} ∉ L) :
    (L.flip {x, y} {v}).IsCycleOf (x :: v :: y :: m) := by
  obtain ⟨hnd, hn, hf⟩ := h
  have hvl : v ∉ x :: y :: m := fun hv' => hv ((hf _).2 (Or.inl ⟨v, hv', rfl⟩))
  have hm : m ≠ [] := by
    rintro rfl
    simp at hn
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd hvl
  obtain ⟨⟨hxy, hxm⟩, hym, hmnd⟩ := hnd
  obtain ⟨hvx, hvy, hvm⟩ := hvl
  have hA : ∀ a b, (∃ n, x :: y :: m ~r a :: b :: n) ↔
      (a = x ∧ y = b) ∨ [a, b] <:+: y :: m ∨ ((y :: m).getLast? = some a ∧ b = x) := by
    intro a b
    rw [List.exists_isRotated_cons_iff (by simp)]
    simp
  have hB : ∀ a b, (∃ n, x :: v :: y :: m ~r a :: b :: n) ↔
      (a = x ∧ v = b) ∨ (a = v ∧ y = b) ∨ [a, b] <:+: y :: m ∨
        ((y :: m).getLast? = some a ∧ b = x) := by
    intro a b
    rw [List.exists_isRotated_cons_iff (by simp), List.pair_infix_cons_iff]
    simp [or_assoc]
  have hlast : ∀ a, (y :: m).getLast? = some a → a ∈ m := by
    intro a ha
    cases m with
    | nil => exact absurd rfl hm
    | cons c m' =>
      rw [List.getLast?_cons_cons] at ha
      exact List.mem_of_getLast? ha
  refine ⟨?_, by simp at hn ⊢, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨fun h => hvx h.symm, hxy, hxm⟩, ⟨hvy, hvm⟩, hym, hmnd⟩
  · intro g
    rw [mem_flip, hf]
    constructor
    · rintro ⟨hns, (⟨z, hz, rfl⟩ | ⟨a, b, hab, rfl⟩) | ⟨hne, hsub⟩⟩
      · refine Or.inl ⟨z, ?_, rfl⟩
        simp only [List.mem_cons] at hz ⊢
        tauto
      · refine Or.inr ⟨a, b, ?_, rfl⟩
        rw [hA] at hab
        rw [hB]
        rcases hab with ⟨rfl, rfl⟩ | h | h
        · exact absurd subset_rfl hns
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      · by_cases hvg : v ∈ g
        · by_cases hxg : x ∈ g
          · by_cases hyg : y ∈ g
            · exact absurd (Finset.insert_subset_iff.2 ⟨hxg, Finset.singleton_subset_iff.2 hyg⟩)
                hns
            · refine Or.inr ⟨x, v, (hB x v).2 (Or.inl ⟨rfl, rfl⟩), ?_⟩
              ext z
              grind
          · by_cases hyg : y ∈ g
            · refine Or.inr ⟨v, y, (hB v y).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
              ext z
              grind
            · refine Or.inl ⟨v, by simp, ?_⟩
              ext z
              grind
        · by_cases hxg : x ∈ g
          · by_cases hyg : y ∈ g
            · exact absurd (Finset.insert_subset_iff.2 ⟨hxg, Finset.singleton_subset_iff.2 hyg⟩)
                hns
            · refine Or.inl ⟨x, by simp, ?_⟩
              ext z
              grind
          · by_cases hyg : y ∈ g
            · refine Or.inl ⟨y, by simp, ?_⟩
              ext z
              grind
            · obtain ⟨z, hz⟩ := hne
              have := hsub hz
              grind
    · rintro (⟨z, hz, rfl⟩ | ⟨a, b, hab, rfl⟩)
      · simp only [List.mem_cons] at hz
        have hns : ¬ ({x, y} : Finset V) ⊆ {z} := by
          intro h
          have h1 := h (Finset.mem_insert_self x _)
          have h2 := h (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
          rw [Finset.mem_singleton] at h1 h2
          exact hxy (h1.trans h2.symm)
        refine ⟨hns, ?_⟩
        rcases hz with rfl | rfl | rfl | hz
        · exact Or.inl (Or.inl ⟨z, by simp, rfl⟩)
        · exact Or.inr ⟨Finset.singleton_nonempty _, by simp⟩
        · exact Or.inl (Or.inl ⟨z, by simp, rfl⟩)
        · exact Or.inl (Or.inl ⟨z, by simp [hz], rfl⟩)
      · rw [hB] at hab
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h | h
        · refine ⟨fun h => ?_, Or.inr ⟨Finset.insert_nonempty _ _, ?_⟩⟩
          · have h2 := h (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
            simp only [Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h2 with h2 | h2
            · exact hxy h2.symm
            · exact hvy h2.symm
          · intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            tauto
        · refine ⟨fun h => ?_, Or.inr ⟨Finset.insert_nonempty _ _, ?_⟩⟩
          · have h2 := h (Finset.mem_insert_self x _)
            simp only [Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h2 with h2 | h2
            · exact hvx h2.symm
            · exact hxy h2
          · intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            tauto
        · have hab' := h.subset
          have ha : a ∈ y :: m := hab' (by simp)
          have hb : b ∈ y :: m := hab' (by simp)
          refine ⟨fun h' => ?_, Or.inl (Or.inr ⟨a, b, (hA a b).2 (Or.inr (Or.inl h)), rfl⟩)⟩
          have h2 := h' (Finset.mem_insert_self x _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at h2
          simp only [List.mem_cons] at ha hb
          rcases h2 with rfl | rfl
          · rcases ha with ha | ha
            · exact hxy ha
            · exact hxm ha
          · rcases hb with hb | hb
            · exact hxy hb
            · exact hxm hb
        · obtain ⟨ha, rfl⟩ := h
          have ham := hlast a ha
          refine ⟨fun h' => ?_, Or.inl (Or.inr ⟨a, b, (hA a b).2 (Or.inr (Or.inr ⟨ha, rfl⟩)),
            rfl⟩)⟩
          have h2 := h' (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
          simp only [Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with rfl | h2
          · exact hym ham
          · exact hxy h2.symm

/-- Deleting the first corner `p` of a closed polygon with at least four corners is the flip
that replaces `p` by the edge joining its two neighbours, the last corner `u` and the second
corner `w`. -/
theorem IsCycleOf.flip_cons {L : PreAbstractSimplicialComplex V} {p w u : V} {m : List V}
    (h : L.IsCycleOf (p :: w :: m)) (hm : 2 ≤ m.length) (hu : (w :: m).getLast? = some u) :
    (L.flip {p} {u, w}).IsCycleOf (w :: m) := by
  obtain ⟨hnd, hn, hf⟩ := h
  have hm' : m ≠ [] := by
    rintro rfl
    simp at hm
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨hpw, hpm⟩, hwm, hmnd⟩ := hnd
  have hum : u ∈ w :: m := List.mem_of_getLast? hu
  have hpu : p ≠ u := by
    rintro rfl
    simp only [List.mem_cons] at hum
    tauto
  have hA : ∀ a b, (∃ n, p :: w :: m ~r a :: b :: n) ↔
      (a = p ∧ w = b) ∨ [a, b] <:+: w :: m ∨ ((w :: m).getLast? = some a ∧ b = p) := by
    intro a b
    rw [List.exists_isRotated_cons_iff (by simp)]
    simp
  have hC : ∀ a b, (∃ n, w :: m ~r a :: b :: n) ↔
      [a, b] <:+: w :: m ∨ ((w :: m).getLast? = some a ∧ w = b) := by
    intro a b
    rw [List.exists_isRotated_cons_cons_iff_getLast? (by simp; omega)]
    simp
  refine ⟨?_, by simp; omega, ?_⟩
  · simp only [List.nodup_cons]
    exact ⟨hwm, hmnd⟩
  · intro g
    rw [mem_flip, hf, Finset.singleton_subset_iff]
    constructor
    · rintro ⟨hp, (⟨z, hz, rfl⟩ | ⟨a, b, hab, rfl⟩) | ⟨hne, hsub⟩⟩
      · refine Or.inl ⟨z, ?_, rfl⟩
        simp only [List.mem_cons] at hz ⊢
        rcases hz with rfl | hz
        · exact absurd (Finset.mem_singleton_self _) hp
        · exact hz
      · refine Or.inr ⟨a, b, ?_, rfl⟩
        rw [hA] at hab
        rw [hC]
        rcases hab with ⟨rfl, rfl⟩ | h | ⟨-, rfl⟩
        · exact absurd (Finset.mem_insert_self _ _) hp
        · exact Or.inl h
        · exact absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hp
      · by_cases hug : u ∈ g
        · by_cases hwg : w ∈ g
          · refine Or.inr ⟨u, w, (hC u w).2 (Or.inr ⟨hu, rfl⟩), ?_⟩
            ext z
            grind
          · refine Or.inl ⟨u, hum, ?_⟩
            ext z
            grind
        · by_cases hwg : w ∈ g
          · refine Or.inl ⟨w, by simp, ?_⟩
            ext z
            grind
          · obtain ⟨z, hz⟩ := hne
            have := hsub hz
            grind
    · rintro (⟨z, hz, rfl⟩ | ⟨a, b, hab, rfl⟩)
      · refine ⟨?_, Or.inl (Or.inl ⟨z, List.mem_cons_of_mem _ hz, rfl⟩)⟩
        rw [Finset.mem_singleton]
        rintro rfl
        simp only [List.mem_cons] at hz
        tauto
      · rw [hC] at hab
        rcases hab with h | ⟨ha, rfl⟩
        · have hab' := h.subset
          have ha : a ∈ w :: m := hab' (by simp)
          have hb : b ∈ w :: m := hab' (by simp)
          refine ⟨?_, Or.inl (Or.inr ⟨a, b, (hA a b).2 (Or.inr (Or.inl h)), rfl⟩)⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons] at ha hb ⊢
          rintro (rfl | rfl) <;> tauto
        · rw [hu] at ha
          obtain rfl := Option.some.inj ha
          refine ⟨?_, Or.inr ⟨Finset.insert_nonempty _ _, Finset.subset_union_right⟩⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto

/-- The boundary of a triangle with corners `x`, `y`, `z` is the closed polygon through them. -/
theorem isCycleOf_simplexBoundary {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (simplexBoundaryB {x, y, z}).IsCycleOf [x, y, z] := by
  have hA : ∀ a b, (∃ n, [x, y, z] ~r a :: b :: n) ↔
      (a = x ∧ y = b) ∨ (a = y ∧ z = b) ∨ (z = a ∧ b = x) := by
    intro a b
    have hno : ¬ [a, b] <:+: [z] := fun h => by
      have := h.length_le
      simp at this
    rw [List.exists_isRotated_cons_iff (by simp), List.pair_infix_cons_iff]
    simp [hno]
  refine ⟨by simp [hxy, hxz, hyz], by simp, ?_⟩
  intro g
  rw [mem_simplexBoundary]
  constructor
  · rintro ⟨hne, hsub, hns⟩
    by_cases hxg : x ∈ g <;> by_cases hyg : y ∈ g <;> by_cases hzg : z ∈ g
    · exact absurd (by intro v hv; grind) hns
    · exact Or.inr ⟨x, y, (hA x y).2 (Or.inl ⟨rfl, rfl⟩), by ext v; grind⟩
    · exact Or.inr ⟨z, x, (hA z x).2 (Or.inr (Or.inr ⟨rfl, rfl⟩)), by ext v; grind⟩
    · exact Or.inl ⟨x, by simp, by ext v; grind⟩
    · exact Or.inr ⟨y, z, (hA y z).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)), by ext v; grind⟩
    · exact Or.inl ⟨y, by simp, by ext v; grind⟩
    · exact Or.inl ⟨z, by simp, by ext v; grind⟩
    · obtain ⟨v, hv⟩ := hne
      have := hsub hv
      grind
  · have hx : x ∈ ({x, y, z} : Finset V) := by simp
    have hy : y ∈ ({x, y, z} : Finset V) := by simp
    have hz : z ∈ ({x, y, z} : Finset V) := by simp
    rintro (⟨v, hv, rfl⟩ | ⟨a, b, hab, rfl⟩)
    · refine ⟨Finset.singleton_nonempty _, by intro u hu; grind, fun h => ?_⟩
      have h1 := h hx
      have h2 := h hy
      have h3 := h hz
      grind
    · rw [hA] at hab
      refine ⟨Finset.insert_nonempty _ _, by intro u hu; grind, fun h => ?_⟩
      have h1 := h hx
      have h2 := h hy
      have h3 := h hz
      grind

/-- A flip replacing one of two points by a new point gives two points. -/
theorem IsTwoPoints.flip_singleton {L : PreAbstractSimplicialComplex V} {p v : V}
    (h : L.IsTwoPoints) (hflip : L.Flippable {p} {v}) : (L.flip {p} {v}).IsTwoPoints := by
  obtain ⟨a, b, hab, hf⟩ := h
  have hmem : ∀ g : Finset V, g ∈ L ↔ g = {a} ∨ g = {b} := by
    intro g
    change g ∈ L.faces ↔ _
    rw [hf]
    simp
  have hp := (hmem _).1 hflip.mem
  have hv : ¬ ({v} = ({a} : Finset V) ∨ {v} = ({b} : Finset V)) := fun h =>
    hflip.not_mem ((hmem _).2 h)
  simp only [Finset.singleton_inj, not_or] at hp hv
  have key : ∀ c d : V, c ≠ d → (∀ g : Finset V, g ∈ L ↔ g = {c} ∨ g = {d}) → p = c →
      v ≠ d → (L.flip {p} {v}).IsTwoPoints := by
    intro c d hcd hmem' hpc hvd
    refine ⟨d, v, fun h => hvd h.symm, ?_⟩
    ext g
    change g ∈ L.flip {p} {v} ↔ _
    rw [mem_flip, hmem', Finset.singleton_subset_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    subst hpc
    constructor
    · rintro ⟨hp, (rfl | rfl) | ⟨hne, hsub⟩⟩
      · exact absurd (Finset.mem_singleton_self _) hp
      · exact Or.inl rfl
      · right
        obtain ⟨z, hz⟩ := hne
        have := hsub hz
        ext u
        grind
    · rintro (rfl | rfl)
      · exact ⟨by simpa using hcd, Or.inl (Or.inr rfl)⟩
      · refine ⟨?_, Or.inr ⟨Finset.singleton_nonempty _, Finset.subset_union_right⟩⟩
        rw [Finset.mem_singleton]
        rintro rfl
        have := hflip.disjoint
        simp at this
  rcases hp with hp | hp
  · exact key a b hab hmem hp hv.2
  · exact key b a hab.symm (fun g => (hmem g).trans or_comm) hp hv.1

/-- The boundary of an edge consists of its two end points. -/
theorem isTwoPoints_simplexBoundary_pair {x y : V} (hxy : x ≠ y) :
    (simplexBoundaryB {x, y}).IsTwoPoints := by
  refine ⟨x, y, hxy, ?_⟩
  ext g
  change g ∈ simplexBoundaryB {x, y} ↔ _
  rw [mem_simplexBoundary]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  have hx : x ∈ ({x, y} : Finset V) := by simp
  have hy : y ∈ ({x, y} : Finset V) := by simp
  constructor
  · rintro ⟨hne, hsub, hns⟩
    by_cases hxg : x ∈ g <;> by_cases hyg : y ∈ g
    · exact absurd (by intro v hv; grind) hns
    · exact Or.inl (by ext v; grind)
    · exact Or.inr (by ext v; grind)
    · obtain ⟨v, hv⟩ := hne
      have := hsub hv
      grind
  · rintro (rfl | rfl)
    · refine ⟨Finset.singleton_nonempty _, by intro u hu; grind, fun h => ?_⟩
      have h2 := h hy
      grind
    · refine ⟨Finset.singleton_nonempty _, by intro u hu; grind, fun h => ?_⟩
      have h1 := h hx
      grind

/-- A flip of a circle that exchanges an edge with a new corner, or a corner with a new edge, is
a circle. -/
theorem IsCircle.flip {L : PreAbstractSimplicialComplex V} {s t : Finset V} (h : L.IsCircle)
    (hflip : L.Flippable s t) (hcard : s.card + t.card = 3) : (L.flip s t).IsCircle := by
  have hs : 0 < s.card := Finset.card_pos.2 hflip.nonempty_left
  have ht : 0 < t.card := Finset.card_pos.2 hflip.nonempty
  obtain ⟨l, hl⟩ := isCircle_iff_exists_isCycleOf.1 h
  rw [isCircle_iff_exists_isCycleOf]
  by_cases h2 : s.card = 2
  · have h1 : t.card = 1 := by omega
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 h2
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h1
    rcases (hl.2.2 _).1 hflip.mem with ⟨z, -, hz⟩ | ⟨x, y, ⟨m, hm⟩, hxy⟩
    · have := congrArg Finset.card hz
      rw [Finset.card_pair hpq, Finset.card_singleton] at this
      omega
    · rw [hxy]
      exact ⟨_, (hl.rotated hm).flip_cons_cons hflip.not_mem⟩
  · have h1 : s.card = 1 := by omega
    have h2' : t.card = 2 := by omega
    obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 h1
    obtain ⟨v, w', hvw, rfl⟩ := Finset.card_eq_two.1 h2'
    have hpl : p ∈ l := by
      rcases (hl.2.2 _).1 hflip.mem with ⟨z, hz, hpz⟩ | ⟨x, y, ⟨m, hm⟩, hxy⟩
      · rw [Finset.singleton_inj] at hpz
        exact hpz ▸ hz
      · have hx : x ∈ ({p} : Finset V) := hxy ▸ Finset.mem_insert_self x _
        rw [Finset.mem_singleton] at hx
        subst hx
        exact hm.mem_iff.2 (by simp)
    obtain ⟨a, b, rfl⟩ := List.append_of_mem hpl
    have hrot : (a ++ p :: b) ~r (p :: (b ++ a)) := List.isRotated_append
    have hl' := hl.rotated hrot
    generalize b ++ a = r at hl'
    have hn := hl'.2.1
    cases r with
    | nil => simp at hn
    | cons w m =>
      obtain ⟨hnd, -, hf⟩ := id hl'
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
      obtain ⟨⟨hpw, hpm⟩, hwm, -⟩ := hnd
      obtain ⟨u, hu⟩ : ∃ u, (w :: m).getLast? = some u :=
        ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
      have hum : u ∈ m := by
        cases m with
        | nil => simp at hn
        | cons c m' =>
          rw [List.getLast?_cons_cons] at hu
          exact List.mem_of_getLast? hu
      have hpw' : ({w} : Finset V) ∪ {p} ∈ L := by
        refine (hf _).2 (Or.inr ⟨p, w, ⟨m, List.IsRotated.refl _⟩, ?_⟩)
        ext z
        grind
      have hup' : ({u} : Finset V) ∪ {p} ∈ L := by
        refine (hf _).2 (Or.inr ⟨u, p, (List.exists_isRotated_cons_iff (by simp)).2
          (Or.inr (Or.inr ⟨hu, rfl⟩)), ?_⟩)
        ext z
        grind
      have hw : w ∈ ({v, w'} : Finset V) := by
        have h3 := (hflip.link_iff {w} (Finset.singleton_nonempty _)).1
          ⟨Finset.disjoint_singleton.2 fun h => hpw h.symm, hpw'⟩
        exact h3.1 (Finset.mem_singleton_self _)
      have hu' : u ∈ ({v, w'} : Finset V) := by
        have h3 := (hflip.link_iff {u} (Finset.singleton_nonempty _)).1
          ⟨Finset.disjoint_singleton.2 fun h : u = p => hpm (h ▸ hum), hup'⟩
        exact h3.1 (Finset.mem_singleton_self _)
      have huw : u ≠ w := fun h => hwm (h ▸ hum)
      have heq : ({v, w'} : Finset V) = {u, w} := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw hu'
        rcases hw with rfl | rfl <;> rcases hu' with rfl | rfl
        · exact absurd rfl huw
        · exact Finset.pair_comm _ _
        · rfl
        · exact absurd rfl huw
      have hm2 : 2 ≤ m.length := by
        by_contra hlt
        cases m with
        | nil => simp at hn
        | cons c m' =>
          cases m' with
          | nil =>
            simp only [List.mem_singleton] at hum
            subst hum
            refine hflip.not_mem ?_
            rw [heq]
            refine (hf _).2 (Or.inr ⟨w, u, (List.exists_isRotated_cons_iff (by simp)).2
              (Or.inr (Or.inl (List.infix_refl _))), Finset.pair_comm _ _⟩)
          | cons d m'' => simp at hlt
      rw [heq]
      exact ⟨_, hl'.flip_cons hm2 hu⟩

/-- A flip of two points that exchanges one of them with a new point gives two points. -/
theorem IsTwoPoints.flip {L : PreAbstractSimplicialComplex V} {s t : Finset V}
    (h : L.IsTwoPoints) (hflip : L.Flippable s t) (hcard : s.card + t.card = 2) :
    (L.flip s t).IsTwoPoints := by
  have hs : 0 < s.card := Finset.card_pos.2 hflip.nonempty_left
  have ht : 0 < t.card := Finset.card_pos.2 hflip.nonempty
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 (show s.card = 1 by omega)
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (show t.card = 1 by omega)
  exact h.flip_singleton hflip

/-- The boundary of a simplex with three vertices is a circle. -/
theorem isCircle_simplexBoundary {u : Finset V} (h : u.card = 3) :
    (simplexBoundaryB u).IsCircle := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 h
  exact isCircle_iff_exists_isCycleOf.2 ⟨_, isCycleOf_simplexBoundary hxy hxz hyz⟩

/-- The boundary of a simplex with two vertices consists of two points. -/
theorem isTwoPoints_simplexBoundary {u : Finset V} (h : u.card = 2) :
    (simplexBoundaryB u).IsTwoPoints := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 h
  exact isTwoPoints_simplexBoundary_pair hxy

end PreAbstractSimplicialComplex

/-!
# Elementary moves preserve singular 3-manifolds

An elementary move of a complex of dimension three is a bistellar flip `K.flip s t` with
`s.card + t.card = 5`: the moves 1-4, 2-3, 3-2 and 4-1 of Pachner.  This file proves that an
elementary move of a singular 3-manifold is a singular 3-manifold.
-/

namespace PreAbstractSimplicialComplex

variable {V : Type*} [DecidableEq V]

/-- The link of a face `f` of a flip `K.flip s t` is the link of `f` in `K`, or a flip of that
link along what is left of `s` and `t`, or the boundary of the simplex on the vertices of `s`
outside `f`; in the last two cases the number of vertices involved is that of `s ∪ t` minus
that of `f`. -/
theorem Flippable.link_flip_cases {K : PreAbstractSimplicialComplex V} {s t f : Finset V}
    (h : K.Flippable s t) (hf : f ∈ K.flip s t) :
    (f ∈ K ∧ (K.flip s t).link f = K.link f) ∨
    (f ∈ K ∧ (K.flip s t).link f = (K.link f).flip (s \ f) (t \ f) ∧
      (K.link f).Flippable (s \ f) (t \ f) ∧
      (s \ f).card + (t \ f).card + f.card = s.card + t.card) ∨
    ((K.flip s t).link f = simplexBoundaryB (s \ f) ∧
      (s \ f).card + f.card = s.card + t.card) := by
  have hst : (s ∪ t).card = s.card + t.card := Finset.card_union_of_disjoint h.disjoint
  by_cases hfK : f ∈ K
  · by_cases hsub : f ⊆ s ∪ t
    · refine Or.inr (Or.inl ⟨hfK, link_flip_of_subset K hsub,
        h.link hsub hf.1 (h.not_subset_of_mem hfK), ?_⟩)
      have h1 : (s \ f).card + (t \ f).card = ((s ∪ t) \ f).card := by
        rw [Finset.union_sdiff_distrib, Finset.card_union_of_disjoint]
        exact Finset.disjoint_of_subset_left Finset.sdiff_subset
          (Finset.disjoint_of_subset_right Finset.sdiff_subset h.disjoint)
      have h2 := Finset.card_sdiff_of_subset hsub
      have h3 := Finset.card_le_card hsub
      omega
    · exact Or.inl ⟨hfK, h.link_flip_of_not_subset hsub⟩
  · have hsub : f ⊆ s ∪ t := by
      rcases hf.2 with h1 | h1
      · exact absurd h1 hfK
      · exact h1.2
    have hne : f.Nonempty := nonempty_of_mem hf
    have htf : t ⊆ f := by
      by_contra h1
      exact hfK (h.mem_of_subset_union hne hsub h1)
    refine Or.inr (Or.inr ⟨h.link_flip_of_subset_right hsub htf, ?_⟩)
    have h1 : s \ f = (s ∪ t) \ f := by
      rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.2 htf,
        Finset.union_empty]
    have h2 := Finset.card_sdiff_of_subset hsub
    have h3 := Finset.card_le_card hsub
    rw [h1]
    omega

/-- An elementary move of a singular 3-manifold is a singular 3-manifold. -/
theorem IsSingularManifold.flip {K : PreAbstractSimplicialComplex V} {s t : Finset V}
    (hK : K.IsSingularManifold) (h : K.Flippable s t) (hcard : s.card + t.card = 5) :
    (K.flip s t).IsSingularManifold := by
  obtain ⟨hfin, hdim, hedge, htri⟩ := hK
  have hst : (s ∪ t).card = 5 := by
    rw [Finset.card_union_of_disjoint h.disjoint]
    exact hcard
  refine ⟨finite_faces_flip s t hfin, ?_, ?_, ?_⟩
  · rintro f ⟨hsf, hf | hf⟩
    · exact hdim f hf
    · have h1 : f ⊂ s ∪ t := ⟨hf.2, fun h' => hsf (Finset.subset_union_left.trans h')⟩
      have h2 := Finset.card_lt_card h1
      omega
  · intro f hf hf2
    rcases h.link_flip_cases hf with ⟨hfK, h1⟩ | ⟨hfK, h1, h2, h3⟩ | ⟨h1, h3⟩
    · rw [h1]
      exact hedge f hfK hf2
    · rw [h1]
      exact (hedge f hfK hf2).flip h2 (by omega)
    · rw [h1]
      exact isCircle_simplexBoundary (by omega)
  · intro f hf hf3
    rcases h.link_flip_cases hf with ⟨hfK, h1⟩ | ⟨hfK, h1, h2, h3⟩ | ⟨h1, h3⟩
    · rw [h1]
      exact htri f hfK hf3
    · rw [h1]
      exact (htri f hfK hf3).flip h2 (by omega)
    · rw [h1]
      exact isTwoPoints_simplexBoundary (by omega)

end PreAbstractSimplicialComplex
