/-
A vector that spans a saturated plane with each of six given primitive vectors.
-/
import Canon.Lemmas.StableMappingClass.Torelli.Unimodular.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Int.Basic

/-!
# Saturated pairs and centres

Two vectors form a saturated pair when products with them take the values `(1, 0)` and `(0, 1)`.
In the presence of two orthogonal hyperbolic planes some vector forms a saturated pair with each
of six given primitive vectors: modulo each prime a vector `a₁ + B b₁ + C a₂ + D b₂` has to avoid
at most six triples `(B, C, D)`.

## Main results

* `StableMappingClass.Unimodular.isSaturated_of_minors`: the criterion modulo primes.
* `StableMappingClass.Unimodular.exists_centre`: the centre.
-/

namespace StableMappingClass.Unimodular

variable {V : Type*} [AddCommGroup V] {ω : LinearMap.BilinForm ℤ V}

/-- Products with the two vectors take the values `(1, 0)` and `(0, 1)`. -/
def IsSaturated (ω : LinearMap.BilinForm ℤ V) (e x : V) : Prop :=
  (∃ c, ω e c = 1 ∧ ω x c = 0) ∧ ∃ c, ω e c = 0 ∧ ω x c = 1

/-- Two hyperbolic pairs orthogonal to each other. -/
structure IsPlanePair (ω : LinearMap.BilinForm ℤ V) (a₁ b₁ a₂ b₂ : V) : Prop where
  first : ω a₁ b₁ = 1
  second : ω a₂ b₂ = 1
  aa : ω a₁ a₂ = 0
  ab : ω a₁ b₂ = 0
  ba : ω b₁ a₂ = 0
  bb : ω b₁ b₂ = 0

/-- A pair is saturated when no prime divides all its minors. -/
theorem isSaturated_of_minors {q x : V}
    (hp : ∀ p : ℕ, p.Prime → ∃ v w, ¬ (p : ℤ) ∣ ω q v * ω x w - ω q w * ω x v) :
    IsSaturated ω q x := by
  set Φ : V →ₗ[ℤ] ℤ × ℤ := (ω q).prod (ω x)
  set I : Submodule ℤ ℤ := (LinearMap.range Φ).comap (LinearMap.inl ℤ ℤ ℤ) ⊓
    (LinearMap.range Φ).comap (LinearMap.inr ℤ ℤ ℤ)
  have minor : ∀ v w, ω q v * ω x w - ω q w * ω x v ∈ I := fun v w => by
    refine ⟨⟨ω x w • v - ω x v • w, ?_⟩, ⟨ω q v • w - ω q w • v, ?_⟩⟩
    · refine Prod.ext ?_ ?_ <;> simp [Φ, mul_comm]
    · refine Prod.ext ?_ ?_ <;> simp [Φ, mul_comm]
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (R := ℤ) I).1
  have hone : (1 : ℤ) ∈ I := by
    rw [hg, Submodule.mem_span_singleton]
    by_cases hu : g.natAbs = 1
    · rcases Int.natAbs_eq g with e | e
      · exact ⟨1, by rw [e, hu]; rfl⟩
      · exact ⟨-1, by rw [e, hu]; rfl⟩
    obtain ⟨p, hpp, hpg⟩ := Nat.exists_prime_and_dvd hu
    obtain ⟨v, w, hvw⟩ := hp p hpp
    have hm := minor v w
    rw [hg, Submodule.mem_span_singleton] at hm
    obtain ⟨k, hk⟩ := hm
    exact absurd (hk ▸ dvd_mul_of_dvd_right (Int.ofNat_dvd_left.2 hpg) k) hvw
  obtain ⟨⟨c, hc⟩, ⟨c', hc'⟩⟩ := hone
  exact ⟨⟨c, congrArg Prod.fst hc, congrArg Prod.snd hc⟩,
    ⟨c', congrArg Prod.fst hc', congrArg Prod.snd hc'⟩⟩

/-- Numbers `B`, `C`, `D` whose point avoids six given projective points modulo every prime. -/
theorem exists_avoiding (X : Fin 6 → ℤ × ℤ × ℤ × ℤ) :
    ∃ B C D : ℤ, ∀ p : ℕ, p.Prime → ∀ i, ¬ (p : ℤ) ∣ (X i).1 →
      ¬ ((p : ℤ) ∣ B * (X i).1 - (X i).2.1 ∧ (p : ℤ) ∣ C * (X i).1 - (X i).2.2.1 ∧
        (p : ℤ) ∣ D * (X i).1 - (X i).2.2.2) := by
  classical
  obtain ⟨⟨b, c, d⟩, hbcd⟩ : ∃ t : ZMod 2 × ZMod 2 × ZMod 2,
      t ∉ Finset.univ.image fun i => (((X i).2.1 : ZMod 2), ((X i).2.2.1 : ZMod 2),
        ((X i).2.2.2 : ZMod 2)) :=
    (Finset.exists_mem_notMem_of_card_lt_card (t := Finset.univ)
      (lt_of_le_of_lt Finset.card_image_le (by simp))).imp fun _ h => h.2
  obtain ⟨B, hBb, hB⟩ : ∃ B : ℤ, (B : ZMod 2) = b ∧
      ∀ i, (X i).1 ≠ 0 → B * (X i).1 - (X i).2.1 ≠ 0 := by
    obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset
      (Finset.univ.image fun i : Fin 6 => ((X i).2.1 / (X i).1 - b.val) / 2)
    refine ⟨b.val + 2 * k, ?_, fun i hi h0 => hk (Finset.mem_image.2 ⟨i, Finset.mem_univ i, ?_⟩)⟩
    · rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl]
      push_cast
      rw [ZMod.natCast_zmod_val, show (2 : ZMod 2) = 0 from by decide, zero_mul, add_zero]
    · rw [show (X i).2.1 = (b.val + 2 * k) * (X i).1 by linarith, Int.mul_ediv_cancel _ hi,
        add_sub_cancel_left, Int.mul_ediv_cancel_left _ two_ne_zero]
  set S : Finset ℕ := insert 2
    ((Finset.univ : Finset (Fin 6)).biUnion fun i =>
      (B * (X i).1 - (X i).2.1).natAbs.primeFactors) with hS
  have hSp : ∀ p ∈ S, p.Prime := by
    intro p hp
    rw [hS, Finset.mem_insert, Finset.mem_biUnion] at hp
    rcases hp with rfl | ⟨i, _, hi⟩
    · exact Nat.prime_two
    · exact Nat.prime_of_mem_primeFactors hi
  have choice : ∀ p, ∃ s t : ℕ, p ∈ S → ∀ i, ¬ (p : ℤ) ∣ (X i).1 →
      ¬ ((p : ℤ) ∣ B * (X i).1 - (X i).2.1 ∧ (p : ℤ) ∣ (s : ℤ) * (X i).1 - (X i).2.2.1 ∧
        (p : ℤ) ∣ (t : ℤ) * (X i).1 - (X i).2.2.2) := by
    intro p
    by_cases hp : p ∈ S
    swap
    · exact ⟨0, 0, fun h => (hp h).elim⟩
    by_cases h2 : p = 2
    · subst h2
      refine ⟨c.val, d.val, fun _ i hi ⟨h₁, h₂, h₃⟩ => hbcd (Finset.mem_image.2
        ⟨i, Finset.mem_univ i, ?_⟩)⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hi h₁ h₂ h₃
      push_cast [ZMod.natCast_zmod_val, hBb] at h₁ h₂ h₃
      have h1 : ((X i).1 : ZMod 2) = 1 := Or.resolve_left
        (by revert hi; generalize ((X i).1 : ZMod 2) = y; revert y; decide) hi
      rw [h1, mul_one, sub_eq_zero] at h₁ h₂ h₃
      simp [h₁, h₂, h₃]
    · have := Fact.mk (hSp p hp)
      obtain ⟨⟨s, t⟩, hst⟩ : ∃ v : ZMod p × ZMod p, v ∉ Finset.univ.image fun i =>
          (((X i).2.2.1 : ZMod p) / ((X i).1 : ZMod p),
            ((X i).2.2.2 : ZMod p) / ((X i).1 : ZMod p)) := by
        refine (Finset.exists_mem_notMem_of_card_lt_card (t := Finset.univ)
          (lt_of_le_of_lt Finset.card_image_le ?_)).imp fun _ h => h.2
        have h3 : 3 ≤ p := by have := (hSp p hp).two_le; omega
        simp only [Fintype.card_prod, ZMod.card, Finset.card_univ, Fintype.card_fin]
        nlinarith
      refine ⟨s.val, t.val, fun _ i hi ⟨_, h₂, h₃⟩ => hst (Finset.mem_image.2
        ⟨i, Finset.mem_univ i, ?_⟩)⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hi h₂ h₃
      push_cast [ZMod.natCast_zmod_val] at h₂ h₃
      rw [sub_eq_zero] at h₂ h₃
      simp [← h₂, ← h₃, hi]
  choose s t hst using choice
  have hne : ∀ p ∈ S, (id p : ℕ) ≠ 0 := fun p hp => (hSp p hp).ne_zero
  have hco : (S : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) := fun p hp q hq hpq =>
    (Nat.coprime_primes (hSp p hp) (hSp q hq)).2 hpq
  refine ⟨B, (Nat.chineseRemainderOfFinset s id S hne hco : ℕ),
    (Nat.chineseRemainderOfFinset t id S hne hco : ℕ), fun p hp i hi ⟨h₁, h₂, h₃⟩ => ?_⟩
  have hpS : p ∈ S := by
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, ?_⟩)
    exact Nat.mem_primeFactors.2 ⟨hp, Int.ofNat_dvd_left.1 h₁,
      Int.natAbs_ne_zero.2 (hB i fun h0 => hi (h0 ▸ dvd_zero _))⟩
  have conv : ∀ (a : ℕ → ℕ) (y z : ℤ),
      (p : ℤ) ∣ ((Nat.chineseRemainderOfFinset a id S hne hco : ℕ) : ℤ) * y - z →
        (p : ℤ) ∣ (a p : ℤ) * y - z := by
    intro a y z hdvd
    have he := (ZMod.natCast_eq_natCast_iff _ _ p).2
      ((Nat.chineseRemainderOfFinset a id S hne hco).2 p hpS)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd ⊢
    push_cast at hdvd ⊢
    rwa [← he]
  exact hst p hpS i hi ⟨h₁, conv s _ _ h₂, conv t _ _ h₃⟩

/-- Some vector forms a saturated pair with each of six primitive vectors. -/
theorem exists_centre (h : IsLattice ω) {a₁ b₁ a₂ b₂ : V} (hpl : IsPlanePair ω a₁ b₁ a₂ b₂)
    (x : Fin 6 → V) (hx : ∀ i, IsPrimitive ω (x i)) : ∃ q, ∀ i, IsSaturated ω q (x i) := by
  obtain ⟨B, C, D, hBCD⟩ := exists_avoiding fun i =>
    (ω (x i) b₁, ω a₁ (x i), ω (x i) b₂, ω a₂ (x i))
  set q := a₁ + B • b₁ + C • a₂ + D • b₂ with hq
  have q1 : ω q b₁ = 1 := by
    simp [hq, h.alt, hpl.first, h.swap b₁ a₂, h.swap b₁ b₂, hpl.ba, hpl.bb]
  have q2 : ω q a₁ = -B := by
    simp [hq, h.alt, h.swap a₁ b₁, h.swap a₁ a₂, h.swap a₁ b₂, hpl.first, hpl.aa, hpl.ab]
  have q3 : ω q b₂ = C := by simp [hq, h.alt, hpl.second, hpl.ab, hpl.bb]
  have q4 : ω q a₂ = -D := by simp [hq, h.alt, h.swap a₂ b₂, hpl.second, hpl.aa, hpl.ba]
  refine ⟨q, fun i => isSaturated_of_minors fun p hp => ?_⟩
  by_contra hall
  push Not at hall
  obtain ⟨w, hw⟩ := hx i
  by_cases h0 : (p : ℤ) ∣ ω (x i) b₁
  · have h1 := hall b₁ w
    rw [q1, hw, mul_one] at h1
    have := (dvd_sub h1 ((dvd_mul_of_dvd_right h0 (ω q w)).neg_right))
    rw [show 1 - ω q w * ω (x i) b₁ - -(ω q w * ω (x i) b₁) = 1 by ring] at this
    exact (Nat.prime_iff_prime_int.1 hp).not_dvd_one this
  · refine hBCD p hp i h0 ⟨?_, ?_, ?_⟩
    · have := hall b₁ a₁
      rw [q1, q2, h.swap a₁ (x i)] at this
      simpa [mul_comm, neg_add_eq_sub] using this
    · have := hall b₁ b₂
      rw [q1, q3] at this
      exact (dvd_neg.2 this).trans (by simp)
    · have := hall b₁ a₂
      rw [q1, q4, h.swap a₂ (x i)] at this
      simpa [mul_comm, neg_add_eq_sub] using this

end StableMappingClass.Unimodular
