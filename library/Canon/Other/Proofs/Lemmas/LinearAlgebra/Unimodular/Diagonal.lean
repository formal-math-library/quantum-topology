import Canon.Other.Proofs.Lemmas.LinearAlgebra.Unimodular.Lagrangian

/-!
# Unimodular forms are stably diagonal

Every symmetric unimodular integer matrix becomes congruent over `ℤ` to a diagonal matrix with
entries `±1` once suitable `±1` entries are added on the diagonal. For linking matrices this says
that a surgery presentation of an integral homology sphere can be stabilised and slid to an
algebraically split one with framings `±1`.

The proof removes the primes from a rational diagonalisation, the largest first: at a prime `p`
the coefficients of the multiples of `p` form an isotropic form modulo `p`, and an isotropic
vector lowers their number. The integral statement then follows from an integral Lagrangian.

## Main results

* `Canon.exists_stable_diagonal_of_unimodular`
-/

namespace Canon

open Matrix Multiset

/-- Moves that replace every entry, one after another. -/
theorem diagonalMoves_map {f : ℤ → ℤ} {s : Multiset ℤ}
    (h : ∀ x ∈ s, DiagonalMoves {x} {f x}) : DiagonalMoves s (s.map f) := by
  induction s using Multiset.induction_on with
  | empty => exact .refl
  | cons a s ih =>
    have h1 := (h a (mem_cons_self a s)).add_right s
    have h2 := (ih fun x hx => h x (mem_cons_of_mem hx)).add_right {f a}
    rw [singleton_add, singleton_add] at h1
    rw [add_comm, singleton_add, add_comm, singleton_add] at h2
    rw [map_cons]
    exact h1.trans h2

/-- An entry with prime divisors at most `p` becomes, up to a square, one in which `p` occurs at
most once. -/
theorem exists_squareReduced {p : ℕ} (hp : p.Prime) {x : ℤ} (hx : IsSmoothBelow (p + 1) x) :
    ∃ y, DiagonalMoves {x} {y} ∧
      (IsSmoothBelow p y ∨ ∃ a, IsSmoothBelow p a ∧ y = p * a) := by
  induction hn : x.natAbs using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    have hstep : ∀ {a : ℤ}, IsSmoothBelow (p + 1) a → ¬(p : ℤ) ∣ a → IsSmoothBelow p a :=
      fun {a} ha hpa => Nat.mem_smoothNumbers'.2 fun q hq hqa =>
        lt_of_le_of_ne (Nat.lt_succ_iff.1 (Nat.mem_smoothNumbers'.1 ha q hq hqa))
          fun e => hpa (Int.natCast_dvd.2 (e ▸ hqa))
    by_cases hd : (p : ℤ) ∣ x
    · obtain ⟨a, rfl⟩ := hd
      have ha : IsSmoothBelow (p + 1) a :=
        Nat.mem_smoothNumbers_of_dvd hx (by simp [Int.natAbs_mul])
      by_cases hda : (p : ℤ) ∣ a
      · obtain ⟨b, rfl⟩ := hda
        have hb : IsSmoothBelow (p + 1) b :=
          Nat.mem_smoothNumbers_of_dvd hx
            (by simp [Int.natAbs_mul, dvd_mul_left, ← mul_assoc])
        have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
        obtain ⟨y, hy, hy'⟩ := ih b.natAbs (by
          rw [← hn, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, ← mul_assoc]
          exact lt_mul_of_one_lt_left (Int.natAbs_pos.2 hb.ne_zero)
            (Nat.one_lt_mul_iff.2 ⟨hp.pos, hp.pos, Or.inl hp.one_lt⟩)) hb rfl
        refine ⟨y, Relation.ReflTransGen.trans ?_ hy, hy'⟩
        rw [show (p : ℤ) * (p * b) = b * (p : ℤ) ^ 2 by ring]
        exact .single (.divSq hp0 0)
      · exact ⟨p * a, .refl, Or.inr ⟨a, hstep ha hda, rfl⟩⟩
    · exact ⟨x, .refl, Or.inl (hstep hx hd)⟩

/-- An isotropic vector modulo `p` of the cofactors lowers the number of multiples of `p`. -/
theorem exists_moves_fewer_multiples {p : ℕ} [Fact p.Prime] {B : Multiset (ℤ × ZMod p)}
    {S : Multiset ℤ} (hB : ∀ x ∈ B, IsSmoothBelow p x.1) (hS : ∀ x ∈ S, IsSmoothBelow p x)
    (hne : ∃ x ∈ B, x.2 ≠ 0) (h0 : (B.map fun x => (x.1 : ZMod p) * x.2 ^ 2).sum = 0) :
    ∃ B' S' : Multiset ℤ, (∀ x ∈ B', IsSmoothBelow p x) ∧ (∀ x ∈ S', IsSmoothBelow p x) ∧
      DiagonalMoves (B.map (fun x => (p : ℤ) * x.1) + S) (B'.map ((p : ℤ) * ·) + S') ∧
      card B' < card B := by
  induction hn : B.countP (fun x => x.2 ≠ 0) using Nat.strong_induction_on generalizing B S with
  | _ n ih =>
    have hp : p.Prime := Fact.out
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hcast : ∀ {a : ℤ}, IsSmoothBelow p a → (a : ZMod p) ≠ 0 := fun {a} ha hd =>
      absurd (Nat.mem_smoothNumbers'.1 ha p hp
        (Int.natCast_dvd.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).1 hd))) (lt_irrefl p)
    obtain ⟨⟨a, c⟩, hx, hc⟩ := hne
    obtain ⟨B₁, rfl⟩ := exists_cons_of_mem hx
    obtain ⟨⟨b, d⟩, hy, hd⟩ : ∃ y ∈ B₁, y.2 ≠ 0 := by
      by_contra! hz
      refine mul_ne_zero (hcast (hB _ hx)) (pow_ne_zero 2 hc) ?_
      rw [map_cons, sum_cons] at h0
      rwa [Multiset.sum_eq_zero fun t ht => ?_, add_zero] at h0
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 ht
      simp [hz y hy]
    obtain ⟨B₂, rfl⟩ := exists_cons_of_mem hy
    simp only [forall_mem_cons] at hB
    obtain ⟨ha, hb, hB₂⟩ := hB
    simp only [map_cons, sum_cons] at h0
    -- representatives of `a c²` and `b d²` with opposite signs
    let k₁ : ℤ := ((a : ZMod p) * c ^ 2).val
    let k₂ : ℤ := (((b : ZMod p) * d ^ 2).val : ℤ) - p
    have h₁ : 0 < k₁ ∧ k₁ < p ∧ (k₁ : ZMod p) = a * c ^ 2 := by
      refine ⟨?_, Int.ofNat_lt.2 (ZMod.val_lt _), by simp [k₁]⟩
      exact Int.natCast_pos.2 <| Nat.pos_of_ne_zero ((ZMod.val_eq_zero _).not.2
        (mul_ne_zero (hcast ha) (pow_ne_zero 2 hc)))
    have h₂ : k₂ < 0 ∧ -(p : ℤ) < k₂ ∧ (k₂ : ZMod p) = b * d ^ 2 := by
      have hlt := ZMod.val_lt ((b : ZMod p) * d ^ 2)
      have hpos : 0 < ((b : ZMod p) * d ^ 2).val := Nat.pos_of_ne_zero
        ((ZMod.val_eq_zero _).not.2 (mul_ne_zero (hcast hb) (pow_ne_zero 2 hd)))
      exact ⟨by simp only [k₂]; omega, by simp only [k₂]; omega, by simp [k₂]⟩
    have hres : ∀ {a k : ℤ} {c : ZMod p}, IsSmoothBelow p a → c ≠ 0 → k ≠ 0 → |k| < p →
        (k : ZMod p) = a * c ^ 2 → SmoothReplace p a k := by
      intro a k c ha hc hk hkp hkc
      refine smoothReplace_residue hp ha hk hkp (k := c.val) ?_ ?_ ?_
      · exact_mod_cast (ZMod.val_eq_zero c).not.2 hc
      · rw [Nat.abs_cast]; exact_mod_cast ZMod.val_lt c
      · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp [hkc]
    have hk₁ := isSmoothBelow_of_lt h₁.1.ne' (p := p) (by rw [abs_of_pos h₁.1]; exact h₁.2.1)
    have hk₂ := isSmoothBelow_of_lt h₂.1.ne (p := p) (by rw [abs_of_neg h₂.1]; linarith [h₂.2.1])
    obtain ⟨S₁, hS₁, hm₁⟩ := hres (k := k₁) ha hc h₁.1.ne'
      (by rw [abs_of_pos h₁.1]; exact h₁.2.1) h₁.2.2
    obtain ⟨S₂, hS₂, hm₂⟩ := hres (k := k₂) hb hd h₂.1.ne
      (by rw [abs_of_neg h₂.1]; linarith [h₂.2.1]) h₂.2.2
    have hS' : ∀ x ∈ S₁ + S₂ + S, IsSmoothBelow p x := by
      intro x hx
      rcases Multiset.mem_add.1 hx with hx | hx
      · exact (Multiset.mem_add.1 hx).elim (hS₁ x) (hS₂ x)
      · exact hS x hx
    have hm : DiagonalMoves
        (((a, c) ::ₘ (b, d) ::ₘ B₂).map (fun x => (p : ℤ) * x.1) + S)
        ((p : ℤ) * k₁ ::ₘ (p : ℤ) * k₂ ::ₘ
          (B₂.map (fun x => (p : ℤ) * x.1) + (S₁ + S₂ + S))) := by
      have e1 := hm₁.add_right ((p : ℤ) * b ::ₘ (B₂.map (fun x => (p : ℤ) * x.1) + S))
      have e2 := hm₂.add_right ((p : ℤ) * k₁ ::ₘ (B₂.map (fun x => (p : ℤ) * x.1) + S₁ + S))
      rw [map_cons, map_cons]
      simp only [← singleton_add] at e1 e2 ⊢
      convert e1.trans (by convert e2 using 1; abel) using 1 <;> abel
    by_cases hs : k₁ + k₂ = 0
    · refine ⟨B₂.map Prod.fst, 1 ::ₘ -1 ::ₘ (S₁ + S₂ + S), ?_, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
        exact hB₂ y hy
      · simp only [forall_mem_cons]
        have h1 : IsSmoothBelow p 1 := isSmoothBelow_of_lt one_ne_zero
          (by rw [abs_one]; exact_mod_cast hp.one_lt)
        exact ⟨h1, h1.neg, hS'⟩
      · refine hm.trans ?_
        rw [show k₂ = -k₁ by linarith, mul_neg, Multiset.map_map,
          Multiset.add_cons, Multiset.add_cons]
        exact .single (.hyperbolic (mul_ne_zero hp0 h₁.1.ne') _)
      · simp only [card_map, card_cons]; omega
    · have hks : IsSmoothBelow p (k₁ + k₂) := isSmoothBelow_of_lt hs
        (abs_lt.2 ⟨by linarith [h₁.1, h₂.2.1], by linarith [h₁.2.1, h₂.1]⟩)
      obtain ⟨B', S', hB', hS'', hm', hcard⟩ :=
        ih ((((k₁ + k₂, (1 : ZMod p)) ::ₘ (k₁ * k₂ * (k₁ + k₂), (0 : ZMod p)) ::ₘ B₂)).countP
            (fun x => x.2 ≠ 0)) (by
          rw [← hn]
          simp [hc, hd])
          (B := (k₁ + k₂, (1 : ZMod p)) ::ₘ (k₁ * k₂ * (k₁ + k₂), (0 : ZMod p)) ::ₘ B₂)
          (S := S₁ + S₂ + S) (by
            simp only [forall_mem_cons]
            exact ⟨hks, (hk₁.mul hk₂).mul hks, hB₂⟩) hS'
          ⟨_, mem_cons_self _ _, one_ne_zero⟩ (by
            simp only [map_cons, sum_cons, Int.cast_add, h₁.2.2, h₂.2.2, one_pow, mul_one,
              ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
            rw [← h0, add_assoc]) rfl
      refine ⟨B', S', hB', hS'', (hm.trans ?_).trans hm', by simpa using hcard⟩
      simp only [map_cons, Multiset.cons_add]
      refine (Relation.ReflTransGen.single (DiagonalMove.pair
        (by rw [← mul_add]; exact mul_ne_zero hp0 hs) _)).trans ?_
      rw [← mul_add, show (p : ℤ) * k₁ * (p * k₂) * (p * (k₁ + k₂)) =
        (p : ℤ) * (k₁ * k₂ * (k₁ + k₂)) * (p : ℤ) ^ 2 by ring, Multiset.cons_swap,
        Multiset.cons_swap ((p : ℤ) * (k₁ + k₂))]
      exact .single (.divSq hp0 _)

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- A unimodular form stably represents only units. -/
theorem exists_stablyRepresents_units {A : Matrix m m ℤ} (hA : A.IsSymm) (hu : IsUnit A.det) :
    ∃ t : Multiset ℤ, (∀ x ∈ t, IsUnit x) ∧ StablyRepresents A t := by
  suffices H : ∀ n : ℕ, ∀ s, (∀ x ∈ s, IsSmoothBelow n x) → StablyRepresents A s →
      ∃ t : Multiset ℤ, (∀ x ∈ t, IsUnit x) ∧ StablyRepresents A t by
    obtain ⟨s, hs0, hs⟩ := exists_stablyRepresents A hA hu.ne_zero
    refine H ((s.map Int.natAbs).sum + 1) s (fun x hx =>
      Nat.mem_smoothNumbers_of_lt (Int.natAbs_pos.2 (hs0 x hx)) (Nat.lt_succ_of_le ?_)) hs
    exact Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (mem_map_of_mem _ hx)
  intro n
  induction n with
  | zero =>
    refine fun s hs h => ⟨s, fun x hx => Int.isUnit_iff_natAbs_eq.2 ?_, h⟩
    simpa [IsSmoothBelow, Nat.smoothNumbers_zero] using hs x hx
  | succ p ih =>
    intro s hs h
    by_cases hp : p.Prime
    swap
    · exact ih s (fun x hx => by simpa [IsSmoothBelow, Nat.smoothNumbers_succ hp] using hs x hx) h
    have : Fact p.Prime := ⟨hp⟩
    have hnd : ∀ {x : ℤ}, IsSmoothBelow p x → ¬(p : ℤ) ∣ x := fun hx hd =>
      absurd (Nat.mem_smoothNumbers'.1 hx p hp (Int.natCast_dvd.1 hd)) (lt_irrefl p)
    choose! f hf hf' using fun x (hx : IsSmoothBelow (p + 1) x) => exists_squareReduced hp hx
    suffices H : ∀ k, ∀ t : Multiset ℤ, t.countP ((p : ℤ) ∣ ·) = k →
        (∀ x ∈ t, IsSmoothBelow p x ∨ ∃ a, IsSmoothBelow p a ∧ x = p * a) →
        StablyRepresents A t →
        ∃ t : Multiset ℤ, (∀ x ∈ t, IsUnit x) ∧ StablyRepresents A t by
      refine H _ _ rfl (fun x hx => ?_) (h.of_moves (diagonalMoves_map fun x hx => hf x (hs x hx)))
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
      exact hf' y (hs y hy)
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ihk =>
      intro t hk ht hrep
      by_cases hbig : ∃ x ∈ t, (p : ℤ) ∣ x
      swap
      · push Not at hbig
        refine ih t (fun x hx => (ht x hx).resolve_right ?_) hrep
        rintro ⟨a, -, rfl⟩
        exact hbig _ hx (dvd_mul_right _ _)
      obtain ⟨B, S, hB, hS, rfl, hne, h0⟩ := hrep.exists_isotropic_residue hu hp ht hbig
      obtain ⟨B', S', hB', hS', hm, hcard⟩ := exists_moves_fewer_multiples hB hS hne h0
      have hcount : ∀ {α : Type} (B : Multiset α) (g : α → ℤ) (S : Multiset ℤ),
          (∀ x ∈ S, IsSmoothBelow p x) →
            (B.map (fun x => (p : ℤ) * g x) + S).countP ((p : ℤ) ∣ ·) = card B := by
        intro α B g S hS
        rw [countP_add, countP_map, countP_eq_zero.2 fun x hx => hnd (hS x hx), add_zero,
          ← countP_eq_card_filter, countP_eq_card.2 fun x _ => dvd_mul_right _ _]
      refine ihk _ ?_ _ rfl (fun x hx => ?_) (hrep.of_moves hm)
      · rw [← hk, hcount B _ S hS]
        exact (hcount B' id S' hS').trans_lt hcard
      · rcases Multiset.mem_add.1 hx with hx | hx
        · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
          exact Or.inr ⟨a, hB' a ha, rfl⟩
        · exact Or.inl (hS' x hx)

/-- Every symmetric unimodular integer matrix becomes, after units are added on the diagonal,
congruent over `ℤ` to a diagonal matrix with unit entries. -/
theorem exists_stable_diagonal_of_unimodular {A : Matrix m m ℤ} (hA : A.IsSymm)
    (hu : IsUnit A.det) :
    ∃ (n : ℕ) (e : Fin n → ℤ) (g : m ⊕ Fin n → ℤ) (P : Matrix (m ⊕ Fin n) (m ⊕ Fin n) ℤ),
      (∀ i, IsUnit (e i)) ∧ (∀ i, IsUnit (g i)) ∧ IsUnit P.det ∧
        Pᵀ * Matrix.fromBlocks A 0 0 (diagonal e) * P = diagonal g := by
  obtain ⟨t, ht, k, e, he, d, hd, hc⟩ := exists_stablyRepresents_units hA hu
  have hdu : ∀ i, IsUnit (d i) := fun i =>
    ht _ (hd ▸ Multiset.mem_map_of_mem d (Finset.mem_univ i))
  have hu' : IsUnit (Matrix.fromBlocks A 0 0 (diagonal e)).det := by
    rw [det_fromBlocks_zero₂₁, det_diagonal]
    exact hu.mul (IsUnit.prod_iff.2 fun i _ => he i)
  obtain ⟨g, hg, hgc⟩ := exists_matrixCongruent_diagonal_of_rational
    (hA.fromBlocks transpose_zero (isSymm_diagonal _)) hu' hdu hc
  -- collect all added entries into one block
  let c : (Fin k ⊕ (m ⊕ Fin k)) ⊕ (m ⊕ Fin k) → ℤ := Sum.elim (Sum.elim e (-d)) 1
  let n := Fintype.card ((Fin k ⊕ (m ⊕ Fin k)) ⊕ (m ⊕ Fin k))
  let q : Fin n ≃ (Fin k ⊕ (m ⊕ Fin k)) ⊕ (m ⊕ Fin k) := (Fintype.equivFin _).symm
  let ρ : m ⊕ Fin n ≃ ((m ⊕ Fin k) ⊕ (m ⊕ Fin k)) ⊕ (m ⊕ Fin k) :=
    ((Equiv.refl m).sumCongr q).trans ((Equiv.sumAssoc _ _ _).symm.trans
      ((Equiv.sumAssoc _ _ _).symm.sumCongr (Equiv.refl _)))
  have hρ : (Matrix.fromBlocks (Matrix.fromBlocks (Matrix.fromBlocks A 0 0 (diagonal e)) 0 0
      (diagonal (-d))) 0 0 (1 : Matrix (m ⊕ Fin k) (m ⊕ Fin k) ℤ)).submatrix ρ ρ =
      Matrix.fromBlocks A 0 0 (diagonal (c ∘ q)) := by
    ext (a | a) (b | b)
    · simp [ρ]
    · rcases hb : q b with (y | y) | y <;> simp [ρ, hb]
    · rcases ha : q a with (x | x) | x <;> simp [ρ, ha]
    · rcases ha : q a with (x | x) | x <;> rcases hb : q b with (y | y) | y <;>
        simp [ρ, c, ha, hb, diagonal_apply, Matrix.one_apply, ← q.injective.eq_iff]
  have hcong := (MatrixCongruent.of_equiv _ ρ).symm.trans (hgc.trans (MatrixCongruent.of_equiv _ ρ))
  rw [hρ, submatrix_diagonal_equiv] at hcong
  obtain ⟨P, Q, hPQ, -, hP⟩ := hcong
  refine ⟨n, c ∘ q, g ∘ ρ, P, fun i => ?_, fun i => hg _, isUnit_det_of_right_inverse hPQ, hP⟩
  rcases h : q i with (x | x) | x
  · simpa [c, h] using he x
  · simpa [c, h] using (hdu x).neg
  · simp [c, h]

end Canon
