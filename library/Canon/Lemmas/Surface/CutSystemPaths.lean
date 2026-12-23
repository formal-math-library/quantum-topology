/-
Triangles, squares and pentagons of cut systems among the closed paths of simple moves.
-/
import Canon.Surface.CutSystem
import Canon.Lemmas.Surface.Intersection

/-!
# Triangles, squares and pentagons are closed paths of simple moves

Triangles, squares and pentagons of cut systems are defined by lists of curves.  Here they are
described by simple moves alone.  A triangle is a closed path of three simple moves.  A square is
a closed path of four simple moves, and a pentagon one of five, in which two cut systems that are
two moves apart always have exactly `g - 2` curves in common: no move undoes a part of the move
before it.

## Main results

* `Surface.CutSystem.isTriangle_iff`
* `Surface.CutSystem.isSquare_iff`
* `Surface.CutSystem.isPentagon_iff`
-/

namespace Surface

namespace CutSystem

variable {X : Type*} [TopologicalSpace X] {g : ℕ}

/-- Two different curves of one cut system have intersection number zero. -/
theorem intersection_eq_zero (s : CutSystem X g) {x y : CurveClass X} (hx : x ∈ s.curves)
    (hy : y ∈ s.curves) (hxy : x ≠ y) : x.intersection y = 0 := by
  obtain ⟨c, hc, hd, -, h⟩ := s.exists_curves
  rw [h] at hx hy
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  have hij : i ≠ j := fun e => hxy (by subst e; rfl)
  exact geometricIntersection_eq_zero_of_disjoint_self (hd hij)

/-- The simple move from `s` to `t` takes away the curve `r` and puts in the curve `a`. -/
private structure Replaces (s t : CutSystem X g) (r a : CurveClass X) : Prop where
  mem_left : r ∈ s.curves
  notMem_right : r ∉ t.curves
  notMem_left : a ∉ s.curves
  mem_right : a ∈ t.curves
  intersection : r.intersection a = 1
  stay : ∀ z ∈ s.curves, z ≠ r → z ∈ t.curves
  back : ∀ z ∈ t.curves, z ≠ a → z ∈ s.curves

private theorem IsSimpleMove.exists_replaces {s t : CutSystem X g} (h : s.IsSimpleMove t) :
    ∃ r a, Replaces s t r a := by
  obtain ⟨A, a, b, ha, hb, hab, hs, ht, h1⟩ := h
  refine ⟨a, b, hs ▸ Set.mem_insert a A, ?_, ?_, ht ▸ Set.mem_insert b A, h1, ?_, ?_⟩ <;>
    simp only [hs, ht, Set.mem_insert_iff]
  · exact fun h => h.elim hab ha
  · exact fun h => h.elim (fun e => hab e.symm) hb
  · exact fun z hz hne => Or.inr (hz.resolve_left hne)
  · exact fun z hz hne => Or.inr (hz.resolve_left hne)

variable {s t u v w : CutSystem X g}

private theorem Replaces.eq_insert {r a : CurveClass X} (h : Replaces s t r a)
    {A : Set (CurveClass X)} (hs : s.curves = insert r A) (hr : r ∉ A) :
    t.curves = insert a A := by
  ext z
  constructor
  · intro hz
    by_cases e : z = a
    · exact Or.inl e
    · have := h.back z hz e
      rw [hs] at this
      exact Or.inr (this.resolve_left fun e => h.notMem_right (e ▸ hz))
  · rintro (rfl | hz)
    · exact h.mem_right
    · exact h.stay z (hs ▸ Or.inr hz) fun e => hr (e ▸ hz)

/-- If two cut systems two moves apart have only `g - 2` curves in common, then the second move
neither takes away what the first put in nor puts back what the first took away. -/
private theorem Replaces.ne_and_ne {r a r' a' : CurveClass X} (h : Replaces s t r a)
    (h' : Replaces t u r' a') (hc : (s.curves ∩ u.curves).ncard + 2 = g) : r' ≠ a ∧ a' ≠ r := by
  have key : ∀ z, ¬ s.curves \ {z} ⊆ s.curves ∩ u.curves := fun z hz => by
    have h1 := Set.ncard_le_ncard hz (s.finite_curves.inter_of_left _)
    have h2 := Set.pred_ncard_le_ncard_sdiff_singleton s.curves z
    rw [s.ncard_curves] at h2
    omega
  constructor
  · rintro rfl
    exact key r fun z hz => ⟨hz.1, h'.stay z (h.stay z hz.1 hz.2) fun e => h.notMem_left (e ▸ hz.1)⟩
  · rintro rfl
    refine key r' fun z hz => ⟨hz.1, ?_⟩
    by_cases e : z = a'
    · exact e ▸ h'.mem_right
    · exact h'.stay z (h.stay z hz.1 e) hz.2

/-- In a closed path of three simple moves, each takes away what the one before it put in. -/
private theorem Replaces.eq_of_triangle {r a r' a' r'' a'' : CurveClass X} (h : Replaces s t r a)
    (h' : Replaces t u r' a') (h'' : Replaces u s r'' a'') : r' = a := by
  by_contra hne
  have ha : a ∈ u.curves := h'.stay a h.mem_right (Ne.symm hne)
  have e1 : r'' = a := by
    by_contra e
    exact h.notMem_left (h''.stay a ha (Ne.symm e))
  have e2 : r = a'' := by
    by_contra e
    have h0 := u.intersection_eq_zero (h''.back r h.mem_left e) ha
      fun e => h.notMem_left (e ▸ h.mem_left)
    exact zero_ne_one (h0.symm.trans h.intersection)
  have e3 : r' = a'' := by
    by_contra e
    exact h'.notMem_right (h''.back r' (h.back r' h'.mem_left hne) e)
  exact h.notMem_right (e2.trans e3.symm ▸ h'.mem_left)

/-- In a closed path of four simple moves, none undoing a part of the one before, each takes away
what the one two steps before it put in. -/
private theorem Replaces.eq_of_square {r a r' a' r'' a'' r''' a''' : CurveClass X}
    (h : Replaces s t r a) (h' : Replaces t u r' a') (h'' : Replaces u v r'' a'')
    (h''' : Replaces v s r''' a''') (d : r' ≠ a) (d' : a ≠ r''') : r'' = a := by
  by_contra e
  exact h.notMem_left
    (h'''.stay a (h''.stay a (h'.stay a h.mem_right (Ne.symm d)) (Ne.symm e)) d')

/-- In a closed path of five simple moves, none undoing a part of the one before, each takes away
what the one two steps before it put in. -/
private theorem Replaces.eq_of_pentagon {r₀ a₀ r₁ a₁ r₂ a₂ r₃ a₃ r₄ a₄ : CurveClass X}
    (h₀ : Replaces s t r₀ a₀) (h₁ : Replaces t u r₁ a₁) (h₂ : Replaces u v r₂ a₂)
    (h₃ : Replaces v w r₃ a₃) (h₄ : Replaces w s r₄ a₄) (d₀ : r₁ ≠ a₀ ∧ a₁ ≠ r₀)
    (d₁ : r₂ ≠ a₁ ∧ a₂ ≠ r₁) (d₂ : r₃ ≠ a₂) (d₄ : a₀ ≠ r₄) : r₂ = a₀ := by
  by_contra h
  have e₃ : a₀ ∈ v.curves := h₂.stay _ (h₁.stay _ h₀.mem_right d₀.1.symm) (Ne.symm h)
  have e₁ : r₃ = a₀ := by
    by_contra e
    exact h₀.notMem_left (h₄.stay _ (h₃.stay _ e₃ (Ne.symm e)) d₄)
  have e₂ : r₀ ∉ v.curves := fun e₂ => by
    have h0 := v.intersection_eq_zero e₂ e₃ fun e => h₀.notMem_left (e ▸ h₀.mem_left)
    exact zero_ne_one (h0.symm.trans h₀.intersection)
  have e₄ : r₄ = a₂ := by
    by_contra e
    have e' := h₄.stay _ (h₃.stay _ h₂.mem_right d₂.symm) (Ne.symm e)
    exact h₂.notMem_left (h₁.stay _ (h₀.stay _ e' fun e => e₂ (e ▸ h₂.mem_right)) d₁.2)
  have e₅ : a₁ ∈ w.curves := h₃.stay _ (h₂.stay _ h₁.mem_right d₁.1.symm)
    fun e => h₁.notMem_left (e.trans e₁ ▸ h₀.mem_right)
  have e₆ : a₁ ∈ s.curves := h₄.stay _ e₅ fun e => h₂.notMem_left (e.trans e₄ ▸ h₁.mem_right)
  exact h₁.notMem_left (h₀.stay _ e₆ d₀.2)

/-- Three different cut systems form a triangle if and only if they are the corners of a closed
path of three simple moves. -/
theorem isTriangle_iff (hst : s ≠ t) (htu : t ≠ u) (hus : u ≠ s) :
    IsTriangle s t u ↔ s.IsSimpleMove t ∧ t.IsSimpleMove u ∧ u.IsSimpleMove s := by
  constructor
  · rintro ⟨A, x, y, z, hA, hs, ht, hu, hxy, hyz, hzx⟩
    have key : ∀ (w : CutSystem X g) c, w.curves = insert c A → c ∉ A := fun w c hw hc => by
      have := w.ncard_curves
      rw [hw, Set.insert_eq_of_mem hc] at this
      omega
    exact ⟨⟨A, x, y, key s x hs, key t y ht, fun e => hst (CutSystem.ext (by rw [hs, ht, e])),
      hs, ht, hxy⟩, ⟨A, y, z, key t y ht, key u z hu,
      fun e => htu (CutSystem.ext (by rw [ht, hu, e])), ht, hu, hyz⟩, ⟨A, z, x, key u z hu,
      key s x hs, fun e => hus (CutSystem.ext (by rw [hu, hs, e])), hu, hs, hzx⟩⟩
  · rintro ⟨h, h', h''⟩
    obtain ⟨r, a, h⟩ := h.exists_replaces
    obtain ⟨r', a', h'⟩ := h'.exists_replaces
    obtain ⟨r'', a'', h''⟩ := h''.exists_replaces
    obtain rfl := h.eq_of_triangle h' h''
    obtain rfl := h'.eq_of_triangle h'' h
    obtain rfl := h''.eq_of_triangle h h'
    have hs : s.curves = insert r (s.curves \ {r}) := by
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem h.mem_left]
    have ht := h.eq_insert hs fun e => e.2 rfl
    refine ⟨s.curves \ {r}, r, r', r'', ?_, hs, ht,
      h'.eq_insert ht fun e => h.notMem_left e.1, h.intersection, h'.intersection,
      h''.intersection⟩
    rw [Set.ncard_sdiff_singleton_add_one h.mem_left s.finite_curves, s.ncard_curves]

private theorem ne_and_notMem {A : Set (CurveClass X)} {x y : CurveClass X}
    (hA : A.ncard + 2 = g) (hs : s.curves = insert x (insert y A)) : x ≠ y ∧ x ∉ A ∧ y ∉ A := by
  have h := s.ncard_curves
  have key : ∀ z, s.curves ≠ insert z A := fun z e => by
    have := Set.ncard_insert_le z A
    rw [← e] at this
    omega
  refine ⟨fun e => key y ?_, fun e => key y ?_, fun e => key x ?_⟩
  · rw [hs, e, Set.insert_eq_of_mem (Set.mem_insert y A)]
  · rw [hs, Set.insert_eq_of_mem (Set.mem_insert_of_mem y e)]
  · rw [hs, Set.insert_eq_of_mem e]

private theorem isSimpleMove_of_insert {A : Set (CurveClass X)} {x x' y : CurveClass X}
    (hA : A.ncard + 2 = g) (hxx : x ≠ x') (hs : s.curves = insert x (insert y A))
    (ht : t.curves = insert x' (insert y A)) (h : x.intersection x' = 1) : s.IsSimpleMove t :=
  ⟨insert y A, x, x', fun e => e.elim (ne_and_notMem hA hs).1 (ne_and_notMem hA hs).2.1,
    fun e => e.elim (ne_and_notMem hA ht).1 (ne_and_notMem hA ht).2.1, hxx, hs, ht, h⟩

private theorem ncard_inter {A : Set (CurveClass X)} {x y x' y' : CurveClass X}
    (hA : A.ncard + 2 = g) (hs : s.curves = insert x (insert y A))
    (ht : t.curves = insert x' (insert y' A)) (h : x ≠ x' ∧ x ≠ y' ∧ y ≠ x' ∧ y ≠ y') :
    (s.curves ∩ t.curves).ncard + 2 = g := by
  obtain ⟨-, hx, hy⟩ := ne_and_notMem hA hs
  suffices s.curves ∩ t.curves = A by rw [this, hA]
  rw [hs, ht]
  refine Set.Subset.antisymm ?_ fun z hz => ⟨Or.inr (Or.inr hz), Or.inr (Or.inr hz)⟩
  rintro z ⟨rfl | rfl | hz, hz'⟩
  · exact hz'.elim (fun e => (h.1 e).elim) fun e => e.elim (fun e => (h.2.1 e).elim) id
  · exact hz'.elim (fun e => (h.2.2.1 e).elim) fun e => e.elim (fun e => (h.2.2.2 e).elim) id
  · exact hz

private theorem exists_eq_insert_insert {x y : CurveClass X} (hx : x ∈ s.curves)
    (hy : y ∈ s.curves) (hxy : y ≠ x) :
    ∃ A : Set (CurveClass X), A.ncard + 2 = g ∧ s.curves = insert x (insert y A) := by
  have hy' : y ∈ s.curves \ {x} := ⟨hy, hxy⟩
  refine ⟨(s.curves \ {x}) \ {y}, ?_, ?_⟩
  · have h1 := Set.ncard_sdiff_singleton_add_one hx s.finite_curves
    have h2 := Set.ncard_sdiff_singleton_add_one hy' (s.finite_curves.subset Set.sdiff_subset)
    rw [s.ncard_curves] at h1
    omega
  · rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hy', Set.insert_sdiff_singleton,
      Set.insert_eq_of_mem hx]

/-- Four cut systems form a square if and only if they are the corners of a closed path of four
simple moves and opposite corners have exactly `g - 2` curves in common. -/
theorem isSquare_iff (hst : s ≠ t) (htu : t ≠ u) :
    IsSquare s t u v ↔ (s.IsSimpleMove t ∧ t.IsSimpleMove u ∧ u.IsSimpleMove v ∧
      v.IsSimpleMove s) ∧ (s.curves ∩ u.curves).ncard + 2 = g ∧
        (t.curves ∩ v.curves).ncard + 2 = g := by
  constructor
  · rintro ⟨A, x, x', y, y', hA, hs, ht, hu, hv, hx, hy, -, -, -, -⟩
    have hxx : x ≠ x' := fun e => hst (CutSystem.ext (by rw [hs, ht, e]))
    have hyy : y ≠ y' := fun e => htu (CutSystem.ext (by rw [ht, hu, e]))
    have hs' := hs.trans (Set.insert_comm x y A)
    have ht' := ht.trans (Set.insert_comm x' y A)
    have hu' := hu.trans (Set.insert_comm x' y' A)
    have hv' := hv.trans (Set.insert_comm x y' A)
    exact ⟨⟨isSimpleMove_of_insert hA hxx hs ht hx, isSimpleMove_of_insert hA hyy ht' hu' hy,
      (isSimpleMove_of_insert hA hxx hv hu hx).symm,
      (isSimpleMove_of_insert hA hyy hs' hv' hy).symm⟩,
      ncard_inter hA hs hu ⟨hxx, (ne_and_notMem hA hv).1, (ne_and_notMem hA ht').1, hyy⟩,
      ncard_inter hA ht hv ⟨hxx.symm, (ne_and_notMem hA hu).1, (ne_and_notMem hA hs').1, hyy⟩⟩
  · rintro ⟨⟨h, h', h'', h'''⟩, hsu, htv⟩
    obtain ⟨r, a, h⟩ := h.exists_replaces
    obtain ⟨r', a', h'⟩ := h'.exists_replaces
    obtain ⟨r'', a'', h''⟩ := h''.exists_replaces
    obtain ⟨r''', a''', h'''⟩ := h'''.exists_replaces
    have d := h.ne_and_ne h' hsu
    have d' := h'.ne_and_ne h'' htv
    have d'' := h''.ne_and_ne h''' (by rwa [Set.inter_comm])
    have d''' := h'''.ne_and_ne h (by rwa [Set.inter_comm])
    obtain rfl := h.eq_of_square h' h'' h''' d.1 d'''.2
    obtain rfl := h'.eq_of_square h'' h''' h d'.1 d.2
    obtain rfl := h''.eq_of_square h''' h h' d''.1 d'.2
    obtain rfl := h'''.eq_of_square h h' h'' d'''.1 d''.2
    obtain ⟨A, hA, hs⟩ := exists_eq_insert_insert h.mem_left (h.back r' h'.mem_left d.1)
      fun e => h.notMem_right (e ▸ h'.mem_left)
    obtain ⟨s1, s2, s3⟩ := ne_and_notMem hA hs
    have ht := h.eq_insert hs fun e => e.elim s1 s2
    obtain ⟨t1, t2, -⟩ := ne_and_notMem hA ht
    have hu := (h'.eq_insert (ht.trans (Set.insert_comm _ _ _))
      fun e => e.elim t1.symm s3).trans (Set.insert_comm _ _ _)
    obtain ⟨u1, u2, -⟩ := ne_and_notMem hA hu
    have hv := h''.eq_insert hu fun e => e.elim u1 u2
    exact ⟨A, r, r'', r', r''', hA, hs, ht, hu, hv, h.intersection, h'.intersection,
      s.intersection_eq_zero h.mem_left (h.back r' h'.mem_left d.1) s1,
      v.intersection_eq_zero h''.mem_right h'''.mem_left (ne_and_notMem hA hv).1,
      t.intersection_eq_zero h.mem_right h'.mem_left t1,
      u.intersection_eq_zero h''.mem_left h'.mem_right u1⟩

/-- Five cut systems, each different from the next, form a pentagon if and only if they are the
corners of a closed path of five simple moves and any two corners that are not neighbours have
exactly `g - 2` curves in common. -/
theorem isPentagon_iff {s : Fin 5 → CutSystem X g} (hs : ∀ j, s j ≠ s (j + 1)) :
    IsPentagon s ↔ ∀ j, (s j).IsSimpleMove (s (j + 1)) ∧
      ((s j).curves ∩ (s (j + 2)).curves).ncard + 2 = g := by
  constructor
  · rintro ⟨A, x, hA, h0, h1, h2, h3, h4, hx, -⟩
    have h0' := h0.trans (Set.insert_comm _ _ _)
    have h1' := h1.trans (Set.insert_comm _ _ _)
    have h2' := h2.trans (Set.insert_comm _ _ _)
    have h3' := h3.trans (Set.insert_comm _ _ _)
    have h4' := h4.trans (Set.insert_comm _ _ _)
    have e0 : x 2 ≠ x 3 := fun e => hs 0 (CutSystem.ext (h0.trans (by rw [e, ← h1]; rfl)))
    have e1 : x 0 ≠ x 1 := fun e => hs 1 (CutSystem.ext (h1.trans (by rw [e, ← h2]; rfl)))
    have e2 : x 3 ≠ x 4 := fun e => hs 2 (CutSystem.ext (h2.trans (by rw [e, ← h3]; rfl)))
    have e3 : x 1 ≠ x 2 := fun e => hs 3 (CutSystem.ext (h3.trans (by rw [e, ← h4]; rfl)))
    have e4 : x 4 ≠ x 0 := fun e => hs 4 (CutSystem.ext (h4'.trans (by rw [e, ← h0]; rfl)))
    have f0 := (ne_and_notMem hA h0).1
    have f1 := (ne_and_notMem hA h1).1
    have f2 := (ne_and_notMem hA h2).1
    have f3 := (ne_and_notMem hA h3).1
    have f4 := (ne_and_notMem hA h4).1
    exact fun
      | 0 => ⟨isSimpleMove_of_insert hA e0 h0' h1' (hx 2),
          ncard_inter hA h0 h2 ⟨e1, f1, e3.symm, e0⟩⟩
      | 1 => ⟨isSimpleMove_of_insert hA e1 h1 h2 (hx 0),
          ncard_inter hA h1 h3 ⟨e1, e4.symm, f2.symm, e2⟩⟩
      | 2 => ⟨isSimpleMove_of_insert hA e2 h2' h3' (hx 3),
          ncard_inter hA h2 h4 ⟨e3, f3, e0.symm, e2⟩⟩
      | 3 => ⟨isSimpleMove_of_insert hA e3 h3 h4 (hx 1),
          ncard_inter hA h3 h0 ⟨e1.symm, e3, e4, f4.symm⟩⟩
      | 4 => ⟨isSimpleMove_of_insert hA e4 h4' h0 (hx 4),
          ncard_inter hA h4 h1 ⟨f0.symm, e0, e4, e2.symm⟩⟩
  · intro h
    choose r a m using fun j => (h j).1.exists_replaces
    have d (j) : r (j + 1) ≠ a j ∧ a (j + 1) ≠ r j := (m j).ne_and_ne (m (j + 1)) <| by
      rw [add_assoc]
      exact (h j).2
    have key : ∀ i j k l n : Fin 5, j = i + 1 → k = j + 1 → l = k + 1 → n = l + 1 → i = n + 1 →
        r k = a i := by
      rintro i _ _ _ _ rfl rfl rfl rfl e
      have m' := m (i + 1 + 1 + 1 + 1)
      have d' := d (i + 1 + 1 + 1 + 1)
      rw [← e] at m' d'
      exact (m i).eq_of_pentagon (m _) (m _) (m _) m' (d i) (d _) (d _).1 d'.2
    have m0 : Replaces (s 0) (s 1) (a 3) (a 0) := key 3 4 0 1 2 rfl rfl rfl rfl rfl ▸ m 0
    have m1 : Replaces (s 1) (s 2) (a 4) (a 1) := key 4 0 1 2 3 rfl rfl rfl rfl rfl ▸ m 1
    have m2 : Replaces (s 2) (s 3) (a 0) (a 2) := key 0 1 2 3 4 rfl rfl rfl rfl rfl ▸ m 2
    have m3 : Replaces (s 3) (s 4) (a 1) (a 3) := key 1 2 3 4 0 rfl rfl rfl rfl rfl ▸ m 3
    have m4 : Replaces (s 4) (s 0) (a 2) (a 4) := key 2 3 4 0 1 rfl rfl rfl rfl rfl ▸ m 4
    obtain ⟨A, hA, h0⟩ := exists_eq_insert_insert m4.mem_right m0.mem_left
      fun e => m0.notMem_right (e ▸ m1.mem_left)
    obtain ⟨n0, p0, q0⟩ := ne_and_notMem hA h0
    have h1 := (m0.eq_insert (h0.trans (Set.insert_comm _ _ _))
      fun e => e.elim n0.symm q0).trans (Set.insert_comm _ _ _)
    obtain ⟨n1, p1, q1⟩ := ne_and_notMem hA h1
    have h2 := m1.eq_insert h1 fun e => e.elim n1 p1
    obtain ⟨n2, p2, q2⟩ := ne_and_notMem hA h2
    have h3 := (m2.eq_insert (h2.trans (Set.insert_comm _ _ _))
      fun e => e.elim n2.symm q2).trans (Set.insert_comm _ _ _)
    obtain ⟨n3, p3, q3⟩ := ne_and_notMem hA h3
    have h4 := m3.eq_insert h3 fun e => e.elim n3 p3
    exact ⟨A, ![a 4, a 1, a 3, a 0, a 2], hA, h0, h1, h2, h3, h4, fun
      | 0 => m1.intersection
      | 1 => m3.intersection
      | 2 => m0.intersection
      | 3 => m2.intersection
      | 4 => m4.intersection, fun
      | 0 => (s 0).intersection_eq_zero m4.mem_right m0.mem_left n0
      | 1 => (s 2).intersection_eq_zero m1.mem_right m2.mem_left n2
      | 2 => (s 4).intersection_eq_zero m3.mem_right m4.mem_left (ne_and_notMem hA h4).1
      | 3 => (s 1).intersection_eq_zero m0.mem_right m1.mem_left n1.symm
      | 4 => (s 3).intersection_eq_zero m2.mem_right m3.mem_left n3.symm⟩

end CutSystem

end Surface
