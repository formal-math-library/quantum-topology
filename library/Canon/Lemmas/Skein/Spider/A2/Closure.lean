/-
Every layered A2 web is reducible or grown.
-/
import Canon.Lemmas.Skein.Spider.A2.Recursion

/-!
# Closure of grown webs under layers

A cap, a join or an H-shaped piece on a grown web gives a reducible web or a grown one. The proof
takes a reduction of the path and goes through the few ways in which it can meet the piece. As a
consequence every web with empty bottom has a loop, bigon or square, or is grown.

## Main results

* `Skein.A2Layers.Grow.good_piece`: a grown web with a piece is good.
* `Skein.A2Layers.good_of_exec`: every web from the empty word is good.
-/

noncomputable section

namespace Skein.A2Layers

/-- Two pairs of neighbours in one list are equal, meet in one end, or are apart. -/
theorem exists_position {a c u v : List End} {o₁ o₂ e f : End}
    (h : a ++ [o₁, o₂] ++ c = u ++ [e, f] ++ v) :
    (∃ m, u = a ++ [o₁, o₂] ++ m ∧ c = m ++ [e, f] ++ v) ∨
      (∃ m, a = u ++ [e, f] ++ m ∧ v = m ++ [o₁, o₂] ++ c) ∨
      (a = u ∧ o₁ = e ∧ o₂ = f ∧ c = v) ∨
      (u = a ++ [o₁] ∧ o₂ = e ∧ c = f :: v) ∨ (a = u ++ [e] ∧ f = o₁ ∧ v = o₂ :: c) := by
  rw [List.append_assoc, List.append_assoc, List.append_eq_append_iff] at h
  rcases h with ⟨d, rfl, h⟩ | ⟨d, rfl, h⟩
  · obtain _ | ⟨d₀, _ | ⟨d₁, d⟩⟩ := d
    · simp_all
    · simp_all
    · refine .inl ⟨d, ?_, ?_⟩ <;> simp_all
  · obtain _ | ⟨d₀, _ | ⟨d₁, d⟩⟩ := d
    · simp_all
    · simp_all
    · refine .inr (.inl ⟨d, ?_, ?_⟩) <;> simp_all

/-- Layers on top of a reduction that simplify to other layers. -/
theorem Grow.good_local {A σ C : List End} {g g₀ R p P : List Layer} {k : ℕ}
    (hg₀ : Grow (A ++ σ ++ C) g₀) (hi : Iso [] g (g₀ ++ A2Layers.shift A.length p))
    (hR : Iso (letters σ) (p ++ A2Layers.shift k P) R)
    (h : Good (g₀ ++ A2Layers.shift A.length R)) :
    Good (g ++ A2Layers.shift (A.length + k) P) := by
  refine h.of_iso ((hi.append_right _).trans ?_)
  simpa [shift_append, shift_shift, List.append_assoc] using hg₀.iso_local hR

/-- Layers on top of a reduction that have a feature. -/
theorem Grow.good_of_reducible {A σ C : List End} {g g₀ p P : List Layer} {k : ℕ}
    (hg₀ : Grow (A ++ σ ++ C) g₀) (hi : Iso [] g (g₀ ++ A2Layers.shift A.length p))
    (hR : Reducible (letters σ) (p ++ A2Layers.shift k P)) :
    Good (g ++ A2Layers.shift (A.length + k) P) :=
  hg₀.good_local hi (.refl _ _) (hg₀.reducible_local hR).good

/-- A further join on a good web. -/
theorem Good.join {V n : ℕ} (H : ClosedBelow V n) {l : List Layer} {a c : List End} {z : Bool}
    (h : Good l) (hl : exec [] l = some (letters a ++ [z, z] ++ letters c))
    (hV : vertices l + 1 ≤ V) (hn : a.length + 2 + c.length < n) :
    Good (l ++ A2Layers.shift a.length (A2Layers.join 0 z)) := by
  rw [show a.length = (letters a).length by simp]
  refine h.append hl fun u σ v g hg hu hσ hv hVg _ => ?_
  · refine H u σ v g [z, z] _ hg (Piece.join z) hσ ?_
    have h₂ : u.length = a.length := by simpa using congrArg List.length hu
    have h₃ : σ.length = 2 := by simpa using congrArg List.length hσ
    have h₄ : v.length = c.length := by simpa using congrArg List.length hv
    simp only [hVg, vertices_join, List.length_append]
    omega

/-- The reductions that end at a given pair. -/
theorem Rule.pair_cases {pre : List End} {p : List Layer} {y z : Bool} {a b : Fin 3}
    (h : Rule pre [(y, a), (z, b)] p) :
    (∃ c : Fin 3, z = y ∧ a < b ∧ (c : ℕ) + 1 = a + b ∧ pre = [(!y, c)] ∧
      p = A2Layers.fork 0 y) ∨
    (z = (!y) ∧ a = 0 ∧ b = 2 ∧ pre = [] ∧ p = [(0, .cup y)]) ∨
    (∃ a' b' : Fin 3, z = (!y) ∧ (a, b) ∈ [(0, 1), (1, 1), (1, 2)] ∧ (a' : ℕ) = a + 1 ∧
      (b : ℕ) = b' + 1 ∧ pre = [(!y, a'), (y, b')] ∧ p = A2Layers.hPiece 0 y) := by
  generalize ho : [(y, a), (z, b)] = out at h
  cases h with
  | fork x a₁ b₁ c hab hc =>
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at ho
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := ho
    exact .inl ⟨c, rfl, hab, hc, rfl, rfl⟩
  | cup x =>
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at ho
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := ho
    exact .inr (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)
  | hPiece x a₁ b₁ a' b' hab ha hb =>
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at ho
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := ho
    exact .inr (.inr ⟨a', b', rfl, hab, ha, hb, rfl, rfl⟩)

/-- The ways in which a reduction can meet a piece. -/
theorem Grow.good_of_rule {u v a out c pre : List End} {e f : End} {g p : List Layer}
    {d : List Bool} {P : List Layer} (hg : Grow (u ++ [e, f] ++ v) g) (hP : Piece d P)
    (hd : letters [e, f] = d)
    (H : ClosedBelow (vertices g + vertices P) (u ++ [e, f] ++ v).length)
    (hr : Rule pre out p) (he : u ++ [e, f] ++ v = a ++ out ++ c)
    (same : ∀ {pre p g₀}, a.length = u.length → Rule pre [e, f] p → Grow (u ++ pre ++ v) g₀ →
      Iso [] g (g₀ ++ A2Layers.shift u.length p) → Good (g ++ A2Layers.shift (u.length + 0) P))
    (left : ∀ {a' o pre p g₀}, a.length + 1 = u.length → u = a' ++ [o] → Rule pre [o, e] p →
      Grow (a' ++ (pre ++ [f]) ++ v) g₀ → Iso [] g (g₀ ++ A2Layers.shift a'.length p) →
      Good (g ++ A2Layers.shift (a'.length + 1) P))
    (right : ∀ {o c' pre p g₀}, a.length = u.length + 1 → v = o :: c' → Rule pre [f, o] p →
      Grow (u ++ ([e] ++ pre) ++ c') g₀ →
      Iso [] g (g₀ ++ A2Layers.shift u.length (A2Layers.shift 1 p)) →
      Good (g ++ A2Layers.shift (u.length + 0) P)) :
    Good (g ++ A2Layers.shift u.length P) := by
  obtain ⟨o₁, o₂, rfl⟩ := hr.out_eq
  rcases exists_position he.symm with ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rw [he] at hg H
    exact hg.good_disjoint_left hr hP hd H
  · rw [he] at hg H
    exact hg.good_disjoint_right hr hP hd H
  · obtain ⟨g₀, hg₀, hi⟩ := hg.exists_split hr
    simpa using same rfl hr hg₀ hi
  · obtain ⟨g₀, hg₀, hi⟩ := Grow.exists_split (by simpa using hg) hr (c := f :: v)
    simpa using left (by simp) rfl hr (by simpa using hg₀) hi
  · obtain ⟨g₀, hg₀, hi⟩ := Grow.exists_split (a := u ++ [e]) (by simpa using hg) hr
    simpa using right (by simp) rfl hr (by simpa using hg₀)
      (by simpa [shift_shift] using hi)

/-- A piece with a state that is not the highest two places to its left moves down. -/
theorem Grow.good_of_nonzero_before {u v a : List End} {o e f : End} {g : List Layer}
    {d : List Bool} {P : List Layer} (hg : Grow (u ++ [e, f] ++ v) g) (hP : Piece d P)
    (hd : letters [e, f] = d)
    (H : ClosedBelow (vertices g + vertices P) (u ++ [e, f] ++ v).length)
    (hu : u = a ++ [o]) (ho : o.2 ≠ 0) :
    Good (g ++ A2Layers.shift u.length P) := by
  obtain ⟨a', pre, out, c, p, he, hr, hlt⟩ :=
    exists_rule_before hg.fits (u := a) (e := o) (v := [e, f] ++ v) (by simp [hu]) ho
  have hl : u.length = a.length + 1 := by simp [hu]
  exact hg.good_of_rule hP hd H hr he (fun h => absurd h (by omega))
    (fun h => absurd h (by omega)) (fun h => absurd h (by omega))

/-- A cap on a grown web. -/
theorem Grow.good_cap {u v : List End} {x : Bool} {b f : Fin 3} {g : List Layer}
    (hg : Grow (u ++ [(x, b), (!x, f)] ++ v) g)
    (H : ClosedBelow (vertices g) (u ++ [(x, b), (!x, f)] ++ v).length) :
    Good (g ++ A2Layers.shift u.length [(0, .cap x)]) := by
  obtain ⟨a, c, pre, out, p, he, hr⟩ := exists_rule (by simp) hg.fits
  refine hg.good_of_rule (Piece.cap x) rfl H hr he ?_ ?_ ?_
  · intro pre p g₀ _ hr hg₀ hi
    rcases hr.pair_cases with ⟨c, h, _⟩ | ⟨-, -, -, rfl, rfl⟩ |
      ⟨a', b', -, -, -, -, rfl, rfl⟩
    · cases x <;> simp at h
    · refine hg₀.good_local hi (R := loopWeb x)
        (by simpa [letters, shift, loopWeb] using Iso.refl [] (loopWeb x)) ?_
      refine hg₀.good.of_erase ?_
      simpa [letters] using Erase.erase (u := letters u) (v := letters v) g₀ x []
        (by simpa [letters] using hg₀.exec_eq)
    · exact hg₀.good_of_reducible hi (by simpa [letters, shift] using hPiece_cap_bigon x)
  · rintro a' ⟨y, o⟩ pre p g₀ - rfl hr hg₀ hi
    rcases hr.pair_cases with ⟨c, h, -, -, rfl, rfl⟩ | ⟨h, -, -, rfl, rfl⟩ |
      ⟨a₁, b₁, h, -, -, -, rfl, rfl⟩
    · subst h
      refine hg₀.good_local hi (R := A2Layers.join 0 (!x))
        (by simpa [letters, shift] using fork_cap_right x) ?_
      have hV : vertices g = vertices g₀ + 1 := by simpa using hi.vertices_eq
      exact H a' _ v g₀ [!x, !x] _ hg₀ (Piece.join (!x)) rfl
        (.inr ⟨by simp [hV], by simp⟩)
    · obtain rfl : y = !x := by cases x <;> cases y <;> first | rfl | exact absurd h (by decide)
      refine hg₀.good_local hi (R := []) ?_ (by simpa [shift] using hg₀.good)
      simpa [letters, shift] using (Move.zigRight [] [] (!x)).iso
    · obtain rfl : y = !x := by cases x <;> cases y <;> first | rfl | exact absurd h (by decide)
      refine hg₀.good_local hi (R := A2Layers.join 1 (!x) ++ A2Layers.join 0 x)
        (by simpa [letters, shift] using hPiece_cap_left x) ?_
      have hV : vertices g = vertices g₀ + 2 := by simpa using hi.vertices_eq
      have h₁ : Good (g₀ ++ A2Layers.shift a'.length (A2Layers.join 1 (!x))) := by
        have := H (a' ++ [(!(!x), a₁)]) [(!x, b₁), (!x, f)] v g₀ [!x, !x] _
          (by simpa using hg₀) (Piece.join (!x)) rfl (.inl (by simp [hV]))
        simpa [shift_join] using this
      rw [shift_append, ← List.append_assoc]
      refine Good.join H h₁ (c := v) ?_ (by simp [hV]) (by simp; omega)
      rw [exec_append, hg₀.exec_eq, Option.bind_some]
      simpa [letters] using exec_shift (w := [x, !x, !x]) (t := [x, x]) (l := A2Layers.join 1 (!x))
        (by cases x <;> rfl) (letters a') (letters v)
  · rintro ⟨y, o⟩ c' pre p g₀ - rfl hr hg₀ hi
    rcases hr.pair_cases with ⟨c, rfl, -, -, rfl, rfl⟩ | ⟨h, -, -, rfl, rfl⟩ |
      ⟨a₁, b₁, h, -, -, -, rfl, rfl⟩
    · refine hg₀.good_local hi (R := A2Layers.join 0 x)
        (by simpa [letters, shift, join, fork] using Iso.refl [x, x] (A2Layers.join 0 x)) ?_
      have hV : vertices g = vertices g₀ + 1 := by simpa using hi.vertices_eq
      exact H u _ c' g₀ [x, x] _ hg₀ (Piece.join x) (by simp [letters])
        (.inr ⟨by simp [hV], by simp⟩)
    · obtain rfl : y = x := by simpa using h
      refine hg₀.good_local hi (R := []) ?_ (by simpa [shift] using hg₀.good)
      simpa [letters, shift] using (Move.zigLeft [] [] y).iso
    · obtain rfl : y = x := by simpa using h
      refine hg₀.good_local hi (R := A2Layers.join 0 y ++ A2Layers.join 0 (!y))
        (by simpa [letters, shift_hPiece] using hPiece_cap_right y) ?_
      have hV : vertices g = vertices g₀ + 2 := by simpa using hi.vertices_eq
      have h₁ : Good (g₀ ++ A2Layers.shift u.length (A2Layers.join 0 y)) :=
        H u [(y, b), (!(!y), a₁)] ((!y, b₁) :: c') g₀ [y, y] _
          (by simpa using hg₀) (Piece.join y) (by simp [letters]) (.inl (by simp [hV]))
      rw [shift_append, ← List.append_assoc]
      refine Good.join H h₁ (c := c') ?_ (by simp [hV]) (by simp; omega)
      rw [exec_append, hg₀.exec_eq, Option.bind_some]
      simpa [letters] using exec_shift (w := [y, y, !y]) (t := [!y, !y]) (l := A2Layers.join 0 y)
        (by cases y <;> rfl) (letters u) (letters c')

/-- A join on a grown web. -/
theorem Grow.good_join {u v : List End} {x : Bool} {b f : Fin 3} {g : List Layer}
    (hg : Grow (u ++ [(x, b), (x, f)] ++ v) g)
    (H : ClosedBelow (vertices g + 1) (u ++ [(x, b), (x, f)] ++ v).length) :
    Good (g ++ A2Layers.shift u.length (A2Layers.join 0 x)) := by
  by_cases hbf : b < f
  · have hr : Rule [(!x, ⟨b + f - 1, by omega⟩)] [(x, b), (x, f)] (A2Layers.fork 0 x) := by
      refine Rule.fork x b f _ hbf ?_
      rw [Fin.lt_def] at hbf
      simp only
      omega
    obtain ⟨g₀, hg₀, hi⟩ := hg.exists_split hr
    simpa using hg₀.good_of_reducible (k := 0) (P := A2Layers.join 0 x) hi
      (by simpa [letters] using (Bad.bigon x).reducible)
  have hP := Piece.join x
  by_cases hb : (b : ℕ) = 2 ∨ (f : ℕ) ≠ 0
  · have hb₀ : b ≠ 0 := by
      intro h
      rw [h] at hb hbf
      rw [Fin.lt_def] at hbf
      simp only [Fin.val_zero] at hb hbf
      omega
    obtain ⟨a, pre, out, c, p, he, hr, hlt⟩ :=
      exists_rule_before hg.fits (u := u) (e := (x, b)) (v := (x, f) :: v) (by simp) hb₀
    refine hg.good_of_rule hP rfl H hr he (fun h => absurd h (by omega)) ?_
      (fun h => absurd h (by omega))
    rintro a' ⟨y, o⟩ pre p g₀ - rfl hr hg₀ hi
    rcases hr.pair_cases with ⟨c, h, -, -, rfl, rfl⟩ | ⟨h, -, -, rfl, rfl⟩ |
      ⟨a₁, b₁, h, hob, ha₁, hb₁, rfl, rfl⟩
    · subst h
      refine hg₀.good_local hi (R := A2Layers.hPiece 0 x)
        (by simpa [letters, shift_join, hPiece] using Iso.refl [!x, x] (A2Layers.hPiece 0 x)) ?_
      have hV : vertices g = vertices g₀ + 1 := by simpa using hi.vertices_eq
      exact H a' _ v g₀ [!x, x] _ hg₀ (Piece.hPiece x) rfl (.inr ⟨by simp [hV], by simp⟩)
    · obtain rfl : y = !x := by cases x <;> cases y <;> first | rfl | exact absurd h (by decide)
      refine hg₀.good_local hi (R := A2Layers.fork 0 (!x))
        (by simpa [letters, shift_join] using cup_join_left x) ?_
      obtain ⟨A, B, hr⟩ := exists_rule_fork (!x) f
      exact (Grow.extend (by simpa using hg₀) hr).good
    · obtain rfl : y = !x := by cases x <;> cases y <;> first | rfl | exact absurd h (by decide)
      by_cases ho : o = 0
      · subst ho
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, Fin.reduceEq,
          false_and, or_false, true_and] at hob
        subst hob
        rw [Fin.lt_def] at hbf
        simp only [Fin.val_one] at hb hbf hb₁
        obtain rfl : f = 1 := Fin.ext (by simp only [Fin.val_one]; omega)
        obtain rfl : b₁ = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        obtain rfl : a₁ = 1 := Fin.ext (by simpa using ha₁)
        have hr₂ : Rule [(x, 1), (!x, 0)] [(!x, 0), (x, 1)] (A2Layers.hPiece 0 (!x)) := by
          simpa using Rule.hPiece (!x) 0 1 1 0 (by simp) rfl rfl
        obtain ⟨g₁, hg₁, hi₁⟩ :=
          Grow.exists_split (a := a' ++ [(x, 1)]) (c := v) (by simpa using hg₀) hr₂
        have hi₂ : Iso [] g (g₁ ++ A2Layers.shift a'.length
            (A2Layers.hPiece 1 (!x) ++ A2Layers.hPiece 0 (!x))) := by
          refine (hi.trans (hi₁.append_right _)).trans ?_
          simpa [shift_append, shift_hPiece, List.append_assoc] using Iso.refl _ _
        exact Grow.good_of_reducible (σ := [(x, 1), (x, 1), (!x, 0)]) (C := v)
          (by simpa using hg₁) hi₂ (by simpa [letters, shift_join] using join_square_left x)
      · simpa using hg.good_of_nonzero_before hP rfl H rfl ho
  · obtain ⟨hb₂, hf⟩ : (b : ℕ) ≤ 1 ∧ (f : ℕ) = 0 := by omega
    obtain rfl : f = 0 := Fin.ext hf
    obtain ⟨a, pre, out, c, p, he, hr, hle⟩ :=
      exists_rule_after hg.fits (u := u ++ [(x, b)]) (v := v) (x := x) (by simp)
    rw [List.length_append, List.length_singleton] at hle
    refine hg.good_of_rule hP rfl H hr he (fun h => absurd h (by omega))
      (fun h => absurd h (by omega)) ?_
    rintro ⟨y, o⟩ c' pre p g₀ - rfl hr hg₀ hi
    rcases hr.pair_cases with ⟨c, h, -, -, rfl, rfl⟩ | ⟨rfl, -, -, rfl, rfl⟩ |
      ⟨a₁, b₁, rfl, hob, ha₁, hb₁, rfl, rfl⟩
    · obtain rfl : x = y := h.symm
      refine hg₀.good_local hi (R := A2Layers.hPiece 0 (!x))
        (by simpa [letters, shift_fork] using (hPiece_iso (!x)).symm) ?_
      have hV : vertices g = vertices g₀ + 1 := by simpa using hi.vertices_eq
      exact H u _ c' g₀ [x, !x] _ hg₀ (by simpa using Piece.hPiece (!x)) rfl
        (.inr ⟨by simp [hV], by simp⟩)
    · refine hg₀.good_local hi (R := A2Layers.fork 0 (!x))
        (by simpa [letters, shift] using cup_join_right x) ?_
      obtain ⟨A, B, hr⟩ := exists_rule_fork (!x) b
      exact (Grow.extend (by simpa using hg₀) hr).good
    · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, Fin.reduceEq,
        false_and, or_false, true_and] at hob
      subst hob
      obtain rfl : a₁ = 1 := Fin.ext (by simpa using ha₁)
      obtain rfl : b₁ = 0 := Fin.ext (by simp only [Fin.val_one] at hb₁; simp only [Fin.val_zero]; omega)
      have hr₂ : Rule [(!x, ⟨b + 1, by omega⟩), (x, 0)] [(x, b), (!x, 1)]
          (A2Layers.hPiece 0 x) := by
        refine Rule.hPiece x b 1 _ 0 ?_ rfl rfl
        obtain rfl | rfl : b = 0 ∨ b = 1 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb₂ with h | h
          · exact .inl (Fin.ext h)
          · exact .inr (Fin.ext h)
        all_goals simp
      obtain ⟨g₁, hg₁, hi₁⟩ :=
        Grow.exists_split (a := u) (c := (x, 0) :: c') (by simpa using hg₀) hr₂
      have hi₂ : Iso [] g (g₁ ++ A2Layers.shift u.length
          (A2Layers.hPiece 0 x ++ A2Layers.hPiece 1 x)) := by
        refine (hi.trans (hi₁.append_right _)).trans ?_
        simpa [shift_append, shift_hPiece, List.append_assoc] using Iso.refl _ _
      exact Grow.good_of_reducible (σ := [(!x, ⟨b + 1, by omega⟩), (x, 0), (x, 0)]) (C := c')
        (by simpa using hg₁) hi₂ (by simpa [letters, shift_join] using join_square_right x)

/-- An H-shaped piece on a grown web. -/
theorem Grow.good_hPiece {u v : List End} {x : Bool} {b f : Fin 3} {g : List Layer}
    (hg : Grow (u ++ [(!x, b), (x, f)] ++ v) g)
    (H : ClosedBelow (vertices g + 2) (u ++ [(!x, b), (x, f)] ++ v).length) :
    Good (g ++ A2Layers.shift u.length (A2Layers.hPiece 0 x)) := by
  have hP := Piece.hPiece x
  by_cases h₁ : (b : ℕ) = 1 ∧ (f : ℕ) = 0 ∨ (b : ℕ) = 2 ∧ (f : ℕ) ≤ 1
  · refine (hg.extend (Rule.hPiece x ⟨b - 1, by omega⟩ ⟨f + 1, by omega⟩ b f ?_ ?_ rfl)).good
    · fin_cases b <;> fin_cases f <;> simp at h₁ ⊢
    · simp only; omega
  by_cases h₂ : (f : ℕ) ≠ 0 ∧ (b : ℕ) ≤ 1
  · obtain ⟨pre, p, hr, hcase⟩ : ∃ pre p, Rule pre [(!x, b), (x, f)] p ∧
        ((pre = [] ∧ p = [(0, .cup (!x))]) ∨
          ∃ a' b', pre = [(x, a'), (!x, b')] ∧ p = A2Layers.hPiece 0 (!x)) := by
      fin_cases b <;> fin_cases f <;> simp at h₂
      · exact ⟨_, _, by simpa using Rule.hPiece (!x) 0 1 1 0 (by simp) rfl rfl,
          .inr ⟨1, 0, by simp, rfl⟩⟩
      · exact ⟨_, _, by simpa using Rule.cup (!x), .inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, _, by simpa using Rule.hPiece (!x) 1 1 2 0 (by simp) rfl rfl,
          .inr ⟨2, 0, by simp, rfl⟩⟩
      · exact ⟨_, _, by simpa using Rule.hPiece (!x) 1 2 2 1 (by simp) rfl rfl,
          .inr ⟨2, 1, by simp, rfl⟩⟩
    obtain ⟨g₀, hg₀, hi⟩ := hg.exists_split hr
    rcases hcase with ⟨rfl, rfl⟩ | ⟨a', b', rfl, rfl⟩
    · simpa using hg₀.good_of_reducible (k := 0) (P := A2Layers.hPiece 0 x) hi
        (by simpa [letters] using cup_hPiece_bigon x)
    · simpa using hg₀.good_of_reducible (k := 0) (P := A2Layers.hPiece 0 x) hi
        (by simpa [letters] using (Bad.square (!x)).reducible)
  rcases (show (b : ℕ) = 0 ∧ (f : ℕ) = 0 ∨ (b : ℕ) = 2 ∧ (f : ℕ) = 2 by omega) with
    ⟨hb, hf⟩ | ⟨hb, hf⟩
  · obtain rfl : b = 0 := Fin.ext hb
    obtain rfl : f = 0 := Fin.ext hf
    obtain ⟨a, pre, out, c, p, he, hr, hle⟩ :=
      exists_rule_after hg.fits (u := u ++ [(!x, 0)]) (v := v) (x := x) (by simp)
    rw [List.length_append, List.length_singleton] at hle
    refine hg.good_of_rule hP rfl H hr he (fun h => absurd h (by omega))
      (fun h => absurd h (by omega)) ?_
    rintro ⟨y, o⟩ c' pre p g₀ - rfl hr hg₀ hi
    rcases hr.pair_cases with ⟨c, h, hc₁, hc₂, rfl, rfl⟩ | ⟨rfl, -, -, rfl, rfl⟩ |
      ⟨a₁, b₁, rfl, hob, ha₁, hb₁, rfl, rfl⟩
    · obtain rfl : x = y := h.symm
      simp only [Fin.val_zero, Nat.zero_add] at hc₂
      by_cases hc : (c : ℕ) = 0
      · obtain rfl : c = 0 := Fin.ext hc
        refine hg₀.good_local hi (R := A2Layers.fork 0 x ++ A2Layers.hPiece 1 (!x))
          (by simpa [letters, shift_fork] using fork_hPiece x) ?_
        have h₁ := Grow.extend (a := u) (c := (!x, 0) :: c') (by simpa using hg₀)
          (Rule.fork x 0 1 0 (by decide) rfl)
        have h₂ := Grow.extend (a := u ++ [(x, 0)]) (c := c') (by simpa using h₁)
          (Rule.hPiece (!x) 0 1 1 0 (by simp) rfl rfl)
        simpa [shift_append, shift_hPiece, List.append_assoc] using h₂.good
      · obtain rfl : c = 1 := Fin.ext (by simp only [Fin.val_one]; omega)
        have hr₂ : Rule [(x, 0)] [(!x, 0), (!x, 1)] (A2Layers.fork 0 (!x)) := by
          simpa using Rule.fork (!x) 0 1 0 (by decide) rfl
        obtain ⟨g₁, hg₁, hi₁⟩ :=
          Grow.exists_split (a := u) (c := c') (by simpa using hg₀) hr₂
        have hi₂ : Iso [] g (g₁ ++ A2Layers.shift u.length
            (A2Layers.fork 0 (!x) ++ A2Layers.fork 1 x)) := by
          refine (hi.trans (hi₁.append_right _)).trans ?_
          simpa [shift_append, shift_fork, List.append_assoc] using Iso.refl _ _
        exact Grow.good_of_reducible (σ := [(x, 0)]) (C := c') (by simpa using hg₁) hi₂
          (by simpa [letters] using fork_fork_square_right x)
    · refine hg₀.good_local hi (R := A2Layers.fork 0 x ++ A2Layers.fork 1 (!x))
        (by simpa [letters, shift] using cup_hPiece_left x) ?_
      obtain ⟨A, B, hr₁⟩ := exists_rule_fork x 0
      have h₁ := Grow.extend (a := u) (c := c') (by simpa using hg₀) hr₁
      obtain ⟨A', B', hr₂⟩ := exists_rule_fork (!x) B
      simp only [Bool.not_not] at hr₂
      have h₂ := Grow.extend (a := u ++ [(x, A)]) (c := c') (by simpa using h₁) hr₂
      simpa [shift_append, shift_fork, List.append_assoc] using h₂.good
    · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, Fin.reduceEq,
        false_and, or_false, true_and] at hob
      subst hob
      obtain rfl : a₁ = 1 := Fin.ext (by simpa using ha₁)
      obtain rfl : b₁ = 0 := Fin.ext (by simp only [Fin.val_one] at hb₁; simp only [Fin.val_zero]; omega)
      have hr₂ : Rule [(x, 0)] [(!x, 0), (!x, 1)] (A2Layers.fork 0 (!x)) := by
        simpa using Rule.fork (!x) 0 1 0 (by decide) rfl
      obtain ⟨g₁, hg₁, hi₁⟩ :=
        Grow.exists_split (a := u) (c := (x, 0) :: c') (by simpa using hg₀) hr₂
      have hi₂ : Iso [] g (g₁ ++ A2Layers.shift u.length
          (A2Layers.fork 0 (!x) ++ A2Layers.hPiece 1 x)) := by
        refine (hi.trans (hi₁.append_right _)).trans ?_
        simpa [shift_append, shift_hPiece, List.append_assoc] using Iso.refl _ _
      exact Grow.good_of_reducible (σ := [(x, 0), (x, 0)]) (C := c') (by simpa using hg₁) hi₂
        (by simpa [letters] using fork_hPiece_square x)
  · obtain rfl : b = 2 := Fin.ext hb
    obtain rfl : f = 2 := Fin.ext hf
    obtain ⟨a, pre, out, c, p, he, hr, hlt⟩ :=
      exists_rule_before hg.fits (u := u) (e := (!x, 2)) (v := (x, 2) :: v) (by simp)
        (show (2 : Fin 3) ≠ 0 by decide)
    refine hg.good_of_rule hP rfl H hr he (fun h => absurd h (by omega)) ?_
      (fun h => absurd h (by omega))
    rintro a' ⟨y, o⟩ pre p g₀ - rfl hr hg₀ hi
    rcases hr.pair_cases with ⟨c, h, hc₁, hc₂, rfl, rfl⟩ | ⟨h, -, -, rfl, rfl⟩ |
      ⟨a₁, b₁, h, hob, ha₁, hb₁, rfl, rfl⟩
    · subst h
      simp only [Bool.not_not] at hg₀ hi
      rw [Fin.lt_def] at hc₁
      simp only [Fin.val_two] at hc₁ hc₂
      by_cases ho : (o : ℕ) = 0
      · obtain rfl : c = 1 := Fin.ext (by simp only [Fin.val_one]; omega)
        have hr₂ : Rule [(!x, 2)] [(x, 1), (x, 2)] (A2Layers.fork 0 x) :=
          Rule.fork x 1 2 2 (by decide) rfl
        obtain ⟨g₁, hg₁, hi₁⟩ := Grow.exists_split (a := a') (c := v) (by simpa using hg₀) hr₂
        have hi₂ : Iso [] g (g₁ ++ A2Layers.shift a'.length
            (A2Layers.fork 0 x ++ A2Layers.fork 0 (!x))) := by
          refine (hi.trans (hi₁.append_right _)).trans ?_
          simpa [shift_append, List.append_assoc] using Iso.refl _ _
        exact Grow.good_of_reducible (σ := [(!x, 2)]) (C := v) (by simpa using hg₁) hi₂
          (by simpa [letters, shift_hPiece] using fork_fork_square_left x)
      · obtain rfl : c = 2 := Fin.ext (by simp only [Fin.val_two]; omega)
        refine hg₀.good_local hi (R := A2Layers.fork 1 (!x) ++ A2Layers.hPiece 0 (!x))
          (by simpa [letters, shift_hPiece] using (fork_hPiece (!x)).symm) ?_
        have h₁ := Grow.extend (a := a' ++ [(x, 2)]) (c := v) (pre := [(x, 2)])
          (by simpa using hg₀)
          (show Rule [(x, 2)] [(!x, 1), (!x, 2)] (A2Layers.fork 0 (!x)) by
            simpa using Rule.fork (!x) 1 2 2 (by decide) rfl)
        have h₂ := Grow.extend (a := a') (c := (!x, 2) :: v) (by simpa using h₁)
          (Rule.hPiece (!x) 1 2 2 1 (by simp) rfl rfl)
        simpa [shift_append, shift_fork, List.append_assoc] using h₂.good
    · obtain rfl : y = x := by cases x <;> cases y <;> first | rfl | exact absurd h (by decide)
      refine hg₀.good_local hi (R := A2Layers.fork 0 (!y) ++ A2Layers.fork 0 y)
        (by simpa [letters, shift_hPiece] using cup_hPiece_right y) ?_
      obtain ⟨A, B, hr₁⟩ := exists_rule_fork (!y) 2
      simp only [Bool.not_not] at hr₁
      have h₁ := Grow.extend (a := a') (c := v) (by simpa using hg₀) hr₁
      obtain ⟨A', B', hr₂⟩ := exists_rule_fork y A
      have h₂ := Grow.extend (a := a') (c := (!y, B) :: v) (by simpa using h₁) hr₂
      simpa [shift_append, List.append_assoc] using h₂.good
    · have ho : o ≠ 0 := by
        rintro rfl
        simp at hob
      simpa using hg.good_of_nonzero_before hP rfl H rfl ho

/-- A piece on a grown web gives a good web. -/
theorem Grow.good_piece {a σ c : List End} {g : List Layer} {d : List Bool} {P : List Layer}
    (hg : Grow (a ++ σ ++ c) g) (hP : Piece d P) (hσ : letters σ = d) :
    Good (g ++ A2Layers.shift a.length P) := by
  have H : ClosedBelow (vertices g + vertices P) (a ++ σ ++ c).length :=
    fun a' σ' c' g' d' P' hg' hP' hσ' _ => Grow.good_piece hg' hP' hσ'
  obtain ⟨⟨y, b⟩, ⟨z, f⟩, rfl⟩ : ∃ e f, σ = [e, f] :=
    List.length_eq_two.1 (by simpa [hP.length_eq] using congrArg List.length hσ)
  cases hP with
  | cap x =>
    obtain ⟨rfl, rfl⟩ : y = x ∧ z = !x := by simpa using hσ
    exact hg.good_cap (by simpa [vertices, Kind.vertices] using H)
  | join x =>
    obtain ⟨rfl, rfl⟩ : y = x ∧ z = x := by simpa using hσ
    exact hg.good_join (by simpa using H)
  | hPiece x =>
    obtain ⟨rfl, rfl⟩ : y = (!x) ∧ z = x := by simpa using hσ
    exact hg.good_hPiece (by simpa using H)
termination_by (vertices g + vertices P, (a ++ σ ++ c).length)
decreasing_by
  rename_i hlt
  rcases hlt with h | ⟨h, h'⟩
  · exact Prod.Lex.left _ _ h
  · rw [h]
    exact Prod.Lex.right _ h'

/-- A layer on a good web gives a good web. -/
theorem Good.append_layer {l : List Layer} {w w' : List Bool} {s : Layer} (h : Good l)
    (hl : exec [] l = some w) (hs : act w s = some w') : Good (l ++ [s]) := by
  obtain ⟨i, k⟩ := s
  obtain ⟨a, c, rfl, rfl, rfl⟩ := exists_of_act hs
  have key : Good (l ++ A2Layers.shift a.length [(0, k)]) := by
    refine h.append hl fun u σ v g hg hu hσ hv _ _ => ?_
    cases k with
    | cap x => exact hg.good_piece (Piece.cap x) hσ
    | cup x =>
      obtain rfl : σ = [] := by simpa [Kind.dom] using hσ
      exact (hg.extend (Rule.cup x)).good
    | vert x =>
      obtain rfl : σ = [] := by simpa [Kind.dom] using hσ
      have h₁ := hg.extend (Rule.cup x)
      have h₂ := Grow.extend (a := u ++ [(x, 0)]) (c := v) (by simpa using h₁)
        (Rule.fork x 1 2 2 (by decide) rfl)
      refine h₂.good.of_iso ?_
      simpa [shift_append, shift_fork, shift, A2Layers.fork, List.append_assoc] using
        Grow.iso_local hg (cup_fork_right x).symm
  simpa [A2Layers.shift] using key

/-- Every web from the empty word is reducible or grown. -/
theorem good_of_exec {l : List Layer} {w : List Bool} (h : exec [] l = some w) : Good l := by
  induction l using List.reverseRecOn generalizing w with
  | nil => exact Grow.nil.good
  | append_singleton l s ih =>
    rw [exec_append] at h
    obtain ⟨m, hm, hs⟩ := Option.bind_eq_some_iff.1 h
    rw [exec_cons] at hs
    obtain ⟨m', hs, -⟩ := Option.bind_eq_some_iff.1 hs
    exact (ih hm).append_layer hm hs

end Skein.A2Layers
