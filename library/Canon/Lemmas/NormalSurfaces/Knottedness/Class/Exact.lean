/-
Exact patterned complexes: closed surfaces have zero class.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Level
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariants

/-!
# Exactness modulo two and over the integers

When closed surfaces have zero class mod two they have it over the integers: the class is then
twice that of a closed surface as often as one likes, so the numbers for the cells that account for
the even parts agree modulo all powers of two, and their limit accounts for all.

## Main results

* `PatternedComplex.IsExact.int`: exactness mod two gives it over the integers.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

/-- Equal numbers have the same divisors. -/
theorem dvd_of_dvd_of_eq {a b c : ℤ} (h : a ∣ b) (e : b = c) : a ∣ c :=
  e ▸ h

/-- **Limits of numbers for the cells.** A jump accounted for by functions of the cells modulo every
power of two is accounted for by one. -/
theorem exists_cellFunction_of_dvd {z : Fin C.size → ℤ}
    (h : ∀ k : ℕ, ∃ φ, C.IsCellFunction φ ∧ ∀ d, (2 : ℤ) ^ k ∣ z d - C.levelJump φ d) :
    ∃ φ, C.IsCellFunction φ ∧ ∀ d, z d = C.levelJump φ d := by
  classical
  choose φ hφ hdvd using h
  let root : Fin C.size → Fin C.size := fun d => (Quotient.mk C.componentSetoid d).out
  have hroot : ∀ {d e}, C.componentSetoid d e → root d = root e := fun h =>
    congrArg Quotient.out (Quotient.sound h)
  let ψ : ℕ → Fin C.size → ℤ := fun k d => φ k d - φ k (root d)
  let P : Fin C.size → Prop := fun d => ∃ a : ℤ, ∀ k, (2 : ℤ) ^ k ∣ ψ k d - a
  have hsub : ∀ {d e}, C.componentSetoid d e → ∀ k, ψ k e - ψ k d = φ k e - φ k d := fun h k => by
    simp only [ψ, hroot h]
    ring
  have hrot : ∀ k d, ψ k (C.rot d) = ψ k d := fun k d => by
    have := hsub (Relation.EqvGen.rel d (C.rot d) (Or.inl rfl)) k
    rw [(hφ k d).1] at this
    linarith
  have hflip : ∀ k d, ψ k (C.flip d) = ψ k d := fun k d => by
    have := hsub (Relation.EqvGen.rel d (C.flip d) (Or.inr (Or.inl rfl))) k
    rw [(hφ k d).2] at this
    linarith
  have hglue : ∀ k d, C.kind d = .glued → (2 : ℤ) ^ k ∣ z d - (ψ k (C.glue d) - ψ k d) :=
    fun k d hd => by
    rw [hsub (Relation.EqvGen.rel d (C.glue d) (Or.inr (Or.inr rfl))) k]
    have := hdvd k d
    rwa [levelJump_of_glued hd, (hφ k).apply_next] at this
  have hstep : ∀ x y, y = C.rot x ∨ y = C.flip x ∨ y = C.glue x → (P x ↔ P y) := by
    rintro x _ (rfl | rfl | rfl)
    · simp only [P, hrot]
    · simp only [P, hflip]
    · by_cases hx : C.kind x = .glued
      · constructor <;> rintro ⟨a, ha⟩
        · refine ⟨a + z x, fun k => ?_⟩
          exact dvd_of_dvd_of_eq ((ha k).sub (hglue k x hx)) (by ring)
        · refine ⟨a - z x, fun k => ?_⟩
          exact dvd_of_dvd_of_eq ((ha k).add (hglue k x hx)) (by ring)
      · rw [C.glue_eq_self hx]
  have hP : ∀ d, P d := fun d => by
    have h : ∀ {x y}, C.componentSetoid x y → (P x ↔ P y) := fun h => by
      induction h with
      | rel x y hxy => exact hstep x y hxy
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    refine (h (Quotient.mk_out (s := C.componentSetoid) d)).1 ⟨0, fun k => ?_⟩
    have : root (root d) = root d := hroot (Quotient.mk_out (s := C.componentSetoid) d)
    rw [show ψ k (root d) = 0 by simp [ψ, this]]
    exact dvd_zero _
  choose f hf using hP
  have huniq : ∀ {a : ℤ}, (∀ k : ℕ, (2 : ℤ) ^ k ∣ a) → a = 0 := fun {a} ha => by
    refine Int.eq_zero_of_abs_lt_dvd (ha a.natAbs) ?_
    have := Nat.lt_two_pow_self (n := a.natAbs)
    rw [← Int.natCast_natAbs]
    exact_mod_cast this
  refine ⟨f, fun d => ⟨sub_eq_zero.1 (huniq fun k => ?_), sub_eq_zero.1 (huniq fun k => ?_)⟩,
    fun d => ?_⟩
  · have h1 := hf (C.rot d) k
    rw [hrot] at h1
    exact dvd_of_dvd_of_eq ((hf d k).sub h1) (by ring)
  · have h1 := hf (C.flip d) k
    rw [hflip] at h1
    exact dvd_of_dvd_of_eq ((hf d k).sub h1) (by ring)
  · by_cases hd : C.kind d = .glued
    · rw [levelJump_of_glued hd]
      have hnext : ∀ e, f (C.next e) = f e := fun e => sub_eq_zero.1 (huniq fun k => by
        have h1 := hf (C.next e) k
        rw [next_apply, hrot, hflip] at h1
        exact dvd_of_dvd_of_eq ((hf e k).sub h1) (by rw [next_apply]; ring))
      rw [hnext]
      refine sub_eq_zero.1 (huniq fun k => ?_)
      exact dvd_of_dvd_of_eq (((hglue k d hd).add (hf (C.glue d) k)).sub (hf d k)) (by ring)
    · rw [levelJump_of_ne hd]
      refine huniq fun k => ?_
      have := hdvd k d
      rwa [levelJump_of_ne hd, sub_zero] at this

/-- **Exactness mod two gives exactness over the integers.** -/
theorem IsExact.int (hC : C.IsExact (ZMod 2)) : C.IsExact ℤ := by
  intro h hh
  suffices ∀ k : ℕ, ∀ h : Fin C.size → ℤ, C.IsClosedLevel h → ∃ φ, C.IsCellFunction φ ∧
      ∀ d, (2 : ℤ) ^ k ∣ C.levelJump h d - C.levelJump φ d by
    obtain ⟨φ, hφ, e⟩ := exists_cellFunction_of_dvd fun k => this k h hh
    exact ⟨φ, hφ, funext e⟩
  intro k
  induction k with
  | zero => exact fun h _ => ⟨0, fun _ => ⟨rfl, rfl⟩, fun d => by simp⟩
  | succ k ih =>
    intro h hh
    let π : ℤ →+ ZMod 2 := Int.castAddHom _
    have h2 : C.IsClosedLevel fun d => π (h d) :=
      ⟨hh.toIsLevel.map π, fun d hd => by simp only [hh.apply_next_lake d hd]⟩
    obtain ⟨φ₂, hφ₂, e⟩ := hC _ h2
    -- lift the numbers of the cells and split off the residues at the vertices
    let φ : Fin C.size → ℤ := fun d => (φ₂ d).val
    have hφ : C.IsCellFunction φ := fun d => by simp [φ, hφ₂ d]
    let r : Fin C.size → ℤ := fun d => (h d - φ d) % 2
    let h' : Fin C.size → ℤ := fun d => (h d - φ d) / 2
    have hsplit : ∀ d, h d = φ d + r d + 2 * h' d := fun d => by simp only [r, h']; omega
    have hφn := hφ.apply_next
    have hr : ∀ d, C.kind d = .glued → r (C.next (C.glue d)) = r d := fun d hd => by
      have hd' := congrFun e d
      rw [levelJump_comp, levelJump_of_glued hd, levelJump_of_glued hd] at hd'
      have hcast : ((h (C.next (C.glue d)) - h d : ℤ) : ZMod 2) =
          ((φ (C.next (C.glue d)) - φ d : ℤ) : ZMod 2) := by
        simpa [π, φ] using hd'
      rw [ZMod.intCast_eq_intCast_iff'] at hcast
      push_cast at hcast
      simp only [r]
      omega
    have hjump : ∀ d, C.levelJump h d = C.levelJump φ d + 2 * C.levelJump h' d := fun d => by
      by_cases hd : C.kind d = .glued
      · rw [levelJump_of_glued hd, levelJump_of_glued hd, levelJump_of_glued hd]
        have := hr d hd
        linarith [hsplit (C.next (C.glue d)), hsplit d]
      · simp [levelJump_of_ne hd]
    have hclosed : C.IsClosedLevel h' :=
      { apply_rot := fun d => by simp only [h', hh.apply_rot, (hφ d).1]
        apply_next_cap := fun d hd => by simp only [h', hh.apply_next_cap d hd, hφn]
        apply_next_lake := fun d hd => by simp only [h', hh.apply_next_lake d hd, hφn]
        jump_next := fun d hd => by
          have h1 := hjump (C.next d)
          have h2 := hjump d
          rw [hh.jump_next d hd, hφ.isClosedLevel.jump_next d hd] at h1
          linarith }
    obtain ⟨χ, hχ, hdvd⟩ := ih h' hclosed
    refine ⟨φ + 2 • χ, fun d => by simp [hφ d, hχ d], fun d => ?_⟩
    have hc : C.levelJump (φ + 2 • χ) d = C.levelJump φ d + 2 * C.levelJump χ d := by
      by_cases hd : C.kind d = .glued <;> simp [levelJump, hd]
      ring
    rw [hjump, hc, pow_succ']
    exact dvd_of_dvd_of_eq (mul_dvd_mul_left (2 : ℤ) (hdvd d)) (by ring)

end NormalSurfaces.Knottedness.PatternedComplex
