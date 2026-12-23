import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Plats on four strands need only two generators

Three permutations with the relations of the braid group on four strands act on a set that has a
part carried to itself by `x = s₀ s₂⁻¹` and by `s₁ x s₁⁻¹`. Then a word carries this part where
the word with every `s₀` replaced by `s₂` carries it. For the cups of a plat this makes the first
strand passive.
-/

open Equiv

namespace QuiverSeries.RibbonSkein

variable {α : Type*}

/-- A letter on four strands with the first generator replaced by the third. -/
def reduceLetter (l : Fin 3 × Bool) : Fin 3 × Bool := (if l.1 = 0 then 2 else l.1, l.2)

/-- The permutation of a letter. -/
def letterPerm (s : Fin 3 → Perm α) (l : Fin 3 × Bool) : Perm α :=
  if l.2 then s l.1 else (s l.1)⁻¹

/-- The permutation of a word, the last letter acting first. -/
def wordPerm (s : Fin 3 → Perm α) (W : List (Fin 3 × Bool)) : Perm α :=
  (W.map (letterPerm s)).prod

/-- A word whose head acts last. -/
theorem wordPerm_cons (s : Fin 3 → Perm α) (l : Fin 3 × Bool) (W : List (Fin 3 × Bool)) :
    wordPerm s (l :: W) = letterPerm s l * wordPerm s W := by
  simp [wordPerm]

/-- The last two generators of a braid group on four strands normalise the subgroup of
`x = a c⁻¹` and `b x b⁻¹`. -/
theorem mem_normalizer_closure {G : Type*} [Group G] {a b c : G} (hab : a * b * a = b * a * b)
    (hbc : b * c * b = c * b * c) (hac : a * c = c * a) :
    Subgroup.closure {b, c} ≤
      Subgroup.normalizer (Subgroup.closure {a * c⁻¹, b * (a * c⁻¹) * b⁻¹} : Set G) := by
  set x := a * c⁻¹ with hx
  set y := b * x * b⁻¹ with hy
  set N := Subgroup.closure {x, y}
  have hxN : x ∈ N := Subgroup.subset_closure (Set.mem_insert _ _)
  have hyN : y ∈ N := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have hconj : ∀ {g n : G}, (∀ z ∈ ({x, y} : Set G), g * z * g⁻¹ ∈ N) → n ∈ N → g * n * g⁻¹ ∈ N :=
    fun {g n} h hn => (Subgroup.closure_le (K := N.comap (MulAut.conj g).toMonoidHom)).2
      (fun z hz => by simpa using h z hz) hn
  have hcx : c * x * c⁻¹ = x := by
    rw [hx, ← mul_assoc c a, ← hac, mul_inv_cancel_right]
  have hcy : c * y * c⁻¹ = x⁻¹ * y := by
    have h1 : c⁻¹ * b⁻¹ * c⁻¹ = b⁻¹ * c⁻¹ * b⁻¹ := by
      simpa [mul_assoc] using (congrArg (·⁻¹) hbc).symm
    have h2 : b * a * b⁻¹ = a⁻¹ * b * a := by
      rw [mul_inv_eq_iff_eq_mul, mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq, ← mul_assoc,
        ← mul_assoc]
      exact hab
    have h3 : c * a⁻¹ = x⁻¹ := by simp [hx]
    calc c * y * c⁻¹ = c * (b * a) * (c⁻¹ * b⁻¹ * c⁻¹) := by simp [hy, hx, mul_assoc]
      _ = c * (b * a * b⁻¹) * c⁻¹ * b⁻¹ := by rw [h1]; simp [mul_assoc]
      _ = x⁻¹ * y := by rw [h2, ← h3, hy, hx]; simp [mul_assoc]
  have hbx : b⁻¹ * x * b = x * y⁻¹ * x := by
    have h1 : c⁻¹ * b * c = b * c * b⁻¹ := by
      calc c⁻¹ * b * c = c⁻¹ * (b * c * b) * b⁻¹ := by group
        _ = c⁻¹ * (c * b * c) * b⁻¹ := by rw [hbc]
        _ = b * c * b⁻¹ := by group
    have h2 : b⁻¹ * a⁻¹ * b⁻¹ = a⁻¹ * b⁻¹ * a⁻¹ := by
      simpa [mul_assoc] using (congrArg (·⁻¹) hab).symm
    have h3 : a * b * a⁻¹ = b⁻¹ * a * b := by
      calc a * b * a⁻¹ = b⁻¹ * (b * a * b) * a⁻¹ := by group
        _ = b⁻¹ * (a * b * a) * a⁻¹ := by rw [hab]
        _ = b⁻¹ * a * b := by group
    have h4 : c * b⁻¹ * c⁻¹ = b⁻¹ * c⁻¹ * b := by
      calc c * b⁻¹ * c⁻¹ = b⁻¹ * c⁻¹ * (c * b * c) * b⁻¹ * c⁻¹ := by group
        _ = b⁻¹ * c⁻¹ * (b * c * b) * b⁻¹ * c⁻¹ := by rw [hbc]
        _ = b⁻¹ * c⁻¹ * b := by group
    have h5 : c * a⁻¹ = a⁻¹ * c := by
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, hac, mul_inv_cancel_right]
    calc b⁻¹ * x * b = (b⁻¹ * a * b) * (b⁻¹ * c⁻¹ * b) := by simp [hx, mul_assoc]
      _ = a * b * (a⁻¹ * c) * b⁻¹ * c⁻¹ := by rw [← h3, ← h4]; simp [mul_assoc]
      _ = a * (b * c) * (a⁻¹ * b⁻¹ * a⁻¹) * a * c⁻¹ := by rw [← h5]; simp [mul_assoc]
      _ = a * (b * c * b⁻¹) * a⁻¹ * b⁻¹ * a * c⁻¹ := by rw [← h2]; simp [mul_assoc]
      _ = x * y⁻¹ * x := by rw [← h1]; simp [hy, hx, mul_assoc]
  refine (Subgroup.closure_le _).2 ?_
  rintro g (rfl | rfl)
  · refine Subgroup.mem_normalizer_iff.2 fun n => ⟨fun hn => ?_, fun hn => ?_⟩
    · refine hconj (fun z hz => ?_) hn
      rcases hz with rfl | rfl
      · exact hyN
      · have e : g * y * g⁻¹ = y * x⁻¹ * y := by
          calc g * y * g⁻¹ = (g * x * g⁻¹) * (g * (x * y⁻¹ * x) * g⁻¹)⁻¹ * (g * x * g⁻¹) := by
                group
            _ = y * (g * (g⁻¹ * x * g) * g⁻¹)⁻¹ * y := by rw [← hbx, ← hy]
            _ = y * x⁻¹ * y := by group
        exact e ▸ mul_mem (mul_mem hyN (inv_mem hxN)) hyN
    · have := hconj (g := g⁻¹) (fun z hz => ?_) hn
      · simpa [mul_assoc] using this
      · rw [inv_inv]
        rcases hz with rfl | rfl
        · exact hbx ▸ mul_mem (mul_mem hxN (inv_mem hyN)) hxN
        · simpa [hy, mul_assoc] using hxN
  · refine Subgroup.mem_normalizer_iff.2 fun n => ⟨fun hn => ?_, fun hn => ?_⟩
    · refine hconj (fun z hz => ?_) hn
      rcases hz with rfl | rfl
      · exact hcx.symm ▸ hxN
      · exact hcy ▸ mul_mem (inv_mem hxN) hyN
    · have := hconj (g := g⁻¹) (fun z hz => ?_) hn
      · simpa [mul_assoc] using this
      · rw [inv_inv]
        have hx' : g⁻¹ * x * g = x := by
          conv_lhs => rw [← hcx]
          simp [mul_assoc]
        rcases hz with rfl | rfl
        · exact hx'.symm ▸ hxN
        · have : g⁻¹ * y * g = x * y := by
            calc g⁻¹ * y * g = (g⁻¹ * x * g) * (g⁻¹ * (x⁻¹ * y) * g) := by group
              _ = x * (g⁻¹ * (g * y * g⁻¹) * g) := by rw [hx', hcy]
              _ = x * y := by group
          exact this ▸ mul_mem hxN hyN

/-- **The first generator may be replaced by the third.** -/
theorem exists_wordPerm_map_reduceLetter {s : Fin 3 → Perm α}
    (h01 : s 0 * s 1 * s 0 = s 1 * s 0 * s 1) (h12 : s 1 * s 2 * s 1 = s 2 * s 1 * s 2)
    (h02 : s 0 * s 2 = s 2 * s 0) {S₀ : Set α} (hx : ∀ m, (s 0 * (s 2)⁻¹) m ∈ S₀ ↔ m ∈ S₀)
    (hy : ∀ m, (s 1 * (s 0 * (s 2)⁻¹) * (s 1)⁻¹) m ∈ S₀ ↔ m ∈ S₀) (W : List (Fin 3 × Bool))
    {m : α} (hm : m ∈ S₀) :
    ∃ m' ∈ S₀, wordPerm s W m = wordPerm s (W.map reduceLetter) m' := by
  let H : Subgroup (Perm α) :=
    { carrier := {g | ∀ m, g m ∈ S₀ ↔ m ∈ S₀}
      one_mem' := fun _ => Iff.rfl
      mul_mem' := fun hg hh m => (hg _).trans (hh m)
      inv_mem' := fun {g} hg m => by simpa using (hg (g⁻¹ m)).symm }
  have hN : Subgroup.closure {s 0 * (s 2)⁻¹, s 1 * (s 0 * (s 2)⁻¹) * (s 1)⁻¹} ≤ H :=
    (Subgroup.closure_le _).2 (by rintro g (rfl | rfl) <;> assumption)
  have hnorm := mem_normalizer_closure h01 h12 h02
  induction W with
  | nil => exact ⟨m, hm, rfl⟩
  | cons l W ih =>
    obtain ⟨m', hm', e⟩ := ih
    set V := wordPerm s (W.map reduceLetter)
    have hred : ∀ l, letterPerm s (reduceLetter l) ∈ Subgroup.closure {s 1, s 2} := by
      intro ⟨i, b⟩
      have h1 : s 1 ∈ Subgroup.closure {s 1, s 2} := Subgroup.subset_closure (Set.mem_insert _ _)
      have h2 : s 2 ∈ Subgroup.closure {s 1, s 2} :=
        Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
      fin_cases i <;> cases b <;> simp [letterPerm, reduceLetter, h1, h2]
    have hV : V ∈ Subgroup.closure {s 1, s 2} := list_prod_mem fun g hg => by
      simp only [List.mem_map] at hg
      obtain ⟨l', ⟨l, -, rfl⟩, rfl⟩ := hg
      exact hred l
    rw [wordPerm_cons, List.map_cons, wordPerm_cons, Perm.mul_apply, e]
    obtain ⟨i, b⟩ := l
    by_cases hi : i = 0
    · subst hi
      set u := letterPerm s ((2 : Fin 3), b) * V
      have hu : u ∈ Subgroup.closure {s 1, s 2} := mul_mem (hred ((2 : Fin 3), b)) hV
      obtain ⟨z, hz, hzu⟩ : ∃ z ∈ Subgroup.closure
          {s 0 * (s 2)⁻¹, s 1 * (s 0 * (s 2)⁻¹) * (s 1)⁻¹},
          letterPerm s ((0 : Fin 3), b) * V = z * u := by
        have hxmem : s 0 * (s 2)⁻¹ ∈ Subgroup.closure
            {s 0 * (s 2)⁻¹, s 1 * (s 0 * (s 2)⁻¹) * (s 1)⁻¹} :=
          Subgroup.subset_closure (Set.mem_insert _ _)
        cases b
        · refine ⟨_, inv_mem hxmem, ?_⟩
          have h : (s 0)⁻¹ = (s 0 * (s 2)⁻¹)⁻¹ * (s 2)⁻¹ := by
            rw [← mul_inv_rev, inv_inj, ← mul_assoc, ← h02, mul_inv_cancel_right]
          simp only [u, letterPerm, Bool.false_eq_true, if_false]
          rw [← mul_assoc, ← h]
        · exact ⟨_, hxmem, by simp [u, letterPerm, mul_assoc]⟩
      refine ⟨(u⁻¹ * z * u) m', (hN ?_ m').2 hm', ?_⟩
      · have := (Subgroup.mem_normalizer_iff.1 (hnorm (inv_mem hu)) z).1 hz
        simpa using this
      · calc letterPerm s (0, b) (V m') = (z * u) m' := by rw [← hzu]; rfl
          _ = u ((u⁻¹ * z * u) m') := by simp [mul_assoc]
          _ = _ := rfl
    · exact ⟨m', hm', by simp [reduceLetter, hi, V]⟩

end QuiverSeries.RibbonSkein
