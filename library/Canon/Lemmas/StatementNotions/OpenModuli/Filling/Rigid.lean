/-
Automorphisms of filling systems are determined by the ends of one chord.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Visible
import Mathlib.Data.Set.Card

/-!
# Rigidity of filling systems

A permutation of a cyclically ordered set which preserves the cyclic order and a filling system and
fixes the two ends of a chord fixes every point: it fixes the vertices of the polygons next to the
chord, as these are finitely many, and then the vertices of all polygons, one after the other.

## Main results

* `StatementNotions.OpenModuli.IsFilling.eq_self_of_fixed`.
-/

open FareySet Set

namespace StatementNotions.OpenModuli

/-- An increasing map of a finite set of a linear order to itself is the identity. -/
theorem eq_self_of_strictMonoOn {α : Type*} [LinearOrder α] {P : Set α} (hP : P.Finite) {f : α → α}
    (hf : MapsTo f P P) (hmono : StrictMonoOn f P) {z : α} (hz : z ∈ P) : f z = z := by
  have := hP.to_subtype
  have hg : StrictMono (hf.restrict f P P) := fun a b h => hmono a.2 b.2 h
  exact le_antisymm (hg.apply_le (x := ⟨z, hz⟩)) (hg.le_apply (x := ⟨z, hz⟩))

variable {G C : Type*} [Group G] [CircularOrder C] [MulAction G C] {b : Set (Sym2 C)}

omit [Group G] [MulAction G C] in
/-- A chord that separates an end of a second chord `uv` from `x` or from `z` separates `z` from a
third chord `xy`, if the second one does. -/
theorem crosses_of_separates_end {x y z u v e f : C} (h₁ : ¬ Crosses s(e, f) s(u, v))
    (h₂ : ¬ Crosses s(e, f) s(x, y)) (hs : Crosses s(u, v) s(x, z) ∨ Crosses s(u, v) s(y, z))
    (h : Crosses s(e, f) s(x, u) ∨ Crosses s(e, f) s(u, z)) :
    Crosses s(e, f) s(x, z) ∨ Crosses s(e, f) s(y, z) := by
  obtain ⟨L, hx, hL⟩ := exists_linearOrder_sbtw x
  have a1 := hx y
  have a2 := hx z
  have a3 := hx u
  have a4 := hx v
  have a5 := hx e
  have a6 := hx f
  clear hx
  simp only [crosses_iff, hL] at *
  clear hL
  rcases hs with hs | hs <;> rcases h with h | h <;> grind (splits := 20)

/-- **Rigidity of filling systems.** An automorphism of a filling system that fixes the ends of a
chord is the identity. -/
theorem IsFilling.eq_self_of_fixed (hb : IsFilling G b) {Φ : Equiv.Perm C}
    (hΦ : ∀ p q r, sbtw (Φ p) (Φ q) (Φ r) ↔ sbtw p q r)
    (hΦb : ∀ p q, s(Φ p, Φ q) ∈ b ↔ s(p, q) ∈ b) {x y : C} (h : s(x, y) ∈ b) (hx : Φ x = x)
    (hy : Φ y = y) (z : C) : Φ z = z := by
  -- visible points
  have hsees : ∀ p q, Sees b p q → Sees b (Φ p) (Φ q) := by
    intro p q hpq s hs hc
    induction s using Sym2.ind with
    | _ e f =>
      obtain ⟨e, rfl⟩ := Φ.surjective e
      obtain ⟨f, rfl⟩ := Φ.surjective f
      refine hpq _ ((hΦb e f).1 hs) ?_
      simpa only [crosses_iff, hΦ] using hc
  have hvis : ∀ x y z, s(x, y) ∈ b → Φ x = x → Φ y = y → sbtw x z y → Sees b x z → Sees b y z →
      Φ z = z := by
    intro x y z h hx hy hz hxz hyz
    obtain ⟨L, hLx, hL⟩ := exists_linearOrder_sbtw x
    have hlt : ∀ w w', sbtw x w w' ↔ x < w ∧ w < w' := fun w w' => by
      have h1 := hLx w
      have h2 := hLx w'
      rw [hL]
      grind
    refine eq_self_of_strictMonoOn (P := {w | sbtw x w y ∧ Sees b x w ∧ Sees b y w}) ?_ ?_ ?_
      ⟨hz, hxz, hyz⟩
    · have hne := (hlt z y).1 hz
      refine (hb.finite_sees x y z (hne.1.trans hne.2).ne hne.2.ne' hne.1.ne' (hb.sees_of_mem h) hyz
        hxz.symm).subset fun w hw => ⟨hw.2.1, hw.2.2, Sees.of_side hz hw.1 hxz hyz hw.2.1 hw.2.2⟩
    · rintro w ⟨h1, h2, h3⟩
      have h1' := (hΦ x w y).2 h1
      have h2' := hsees _ _ h2
      have h3' := hsees _ _ h3
      rw [hx, hy] at h1'
      rw [hx] at h2'
      rw [hy] at h3'
      exact ⟨h1', h2', h3'⟩
    · rintro w ⟨h1, -⟩ w' - hww'
      have := (hΦ x w w').2 ((hlt w w').2 ⟨((hlt w y).1 h1).1, hww'⟩)
      rw [hx, hlt] at this
      exact this.2
  -- the chords between a chord and a point
  let F : C → C → C → Set (Sym2 C) := fun x y z =>
    {t ∈ b | Crosses t s(x, z) ∨ Crosses t s(y, z)}
  have hF : ∀ x y z, (F x y z).Finite := fun x y z =>
    ((hb.finite_crosses x z).union (hb.finite_crosses y z)).subset fun t ht =>
      ht.2.imp (fun h => ⟨ht.1, h⟩) fun h => ⟨ht.1, h⟩
  induction hn : (F x y z).ncard using Nat.strong_induction_on generalizing x y z with
  | _ n ih =>
    subst hn
    rcases (F x y z).eq_empty_or_nonempty with h0 | ⟨s, hs, hsc⟩
    · have h1 : Sees b x z := fun t ht hc => (h0 ▸ (show t ∈ F x y z from ⟨ht, Or.inl hc⟩) :)
      have h2 : Sees b y z := fun t ht hc => (h0 ▸ (show t ∈ F x y z from ⟨ht, Or.inr hc⟩) :)
      by_cases hxz : z = x
      · rw [hxz, hx]
      by_cases hyz : z = y
      · rw [hyz, hy]
      rcases sbtw_or_sbtw (Ne.symm hxz) (hb.ne x y h) hyz with h3 | h3
      · exact hvis x y z h hx hy h3 h1 h2
      · exact hvis y x z (by rwa [Sym2.eq_swap]) hy hx (sbtw_cyclic_left h3) h2 h1
    · induction s using Sym2.ind with
      | _ u v =>
        have hsc' : Crosses s(v, u) s(x, z) ∨ Crosses s(v, u) s(y, z) := by
          rwa [Sym2.eq_swap (a := v)]
        have hend : ∀ t ∈ b, ∀ w, (w = u ∨ w = v) → Crosses t s(x, w) ∨ Crosses t s(y, w) ∨
            Crosses t s(w, z) → Crosses t s(x, z) ∨ Crosses t s(y, z) := by
          intro t ht w hw hc
          have h1 := hb.not_crosses t ht _ hs
          have h2 := hb.not_crosses t ht _ h
          induction t using Sym2.ind with
          | _ e f =>
            have h1' : ¬ Crosses s(e, f) s(v, u) := by rwa [Sym2.eq_swap (a := v)]
            have h2' : ¬ Crosses s(e, f) s(y, x) := by rwa [Sym2.eq_swap (a := y)]
            rcases hw with rfl | rfl <;> rcases hc with hc | hc | hc
            · exact crosses_of_separates_end h1 h2 hsc (Or.inl hc)
            · exact (crosses_of_separates_end h1 h2' hsc.symm (Or.inl hc)).symm
            · exact crosses_of_separates_end h1 h2 hsc (Or.inr hc)
            · exact crosses_of_separates_end h1' h2 hsc' (Or.inl hc)
            · exact (crosses_of_separates_end h1' h2' hsc'.symm (Or.inl hc)).symm
            · exact crosses_of_separates_end h1' h2 hsc' (Or.inr hc)
        have hself : ∀ w p, (w = u ∨ w = v) → ¬ Crosses s(u, v) s(p, w) := by
          intro w p hw hc
          obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw w
          simp only [crosses_iff, hL] at hc
          grind
        have key : ∀ w, (w = u ∨ w = v) → F x y w ⊂ F x y z := fun w hw =>
          ⟨fun t ht => ⟨ht.1, hend t ht.1 w hw (ht.2.imp_right Or.inl)⟩, fun hsub =>
            (hsub ⟨hs, hsc⟩).2.elim (hself w x hw) (hself w y hw)⟩
        have key' : F u v z ⊂ F x y z :=
          ⟨fun t ht => ⟨ht.1, ht.2.elim (fun hc => hend t ht.1 u (Or.inl rfl) (Or.inr (Or.inr hc)))
            fun hc => hend t ht.1 v (Or.inr rfl) (Or.inr (Or.inr hc))⟩, fun hsub =>
            (hsub ⟨hs, hsc⟩).2.elim
              (fun hc => hself u z (Or.inl rfl) (by rwa [Sym2.eq_swap (a := z)]))
              fun hc => hself v z (Or.inr rfl) (by rwa [Sym2.eq_swap (a := z)])⟩
        have hu := ih _ (Set.ncard_lt_ncard (key u (Or.inl rfl)) (hF _ _ _)) h hx hy u rfl
        have hv := ih _ (Set.ncard_lt_ncard (key v (Or.inr rfl)) (hF _ _ _)) h hx hy v rfl
        exact ih _ (Set.ncard_lt_ncard key' (hF _ _ _)) hs hu hv z rfl

end StatementNotions.OpenModuli
