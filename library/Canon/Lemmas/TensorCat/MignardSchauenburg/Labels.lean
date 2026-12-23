/-
Labels of the simple objects of the centres of inflated twisted groups of order pq.
-/
import Canon.Lemmas.TensorCat.MignardSchauenburg.Cocycle
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement

/-!
# Labels for the simple objects of the twisted doubles of groups of order `pq`

For `u = s ^ 2` with `s` prime to the odd prime `p`, the sector `k` and the character exponent
`m` are encoded by the residue `K = s [k] + p [m / (2 s)]` modulo `p ^ 2`
(`sectorLabel`, `sectorLabelEquiv`).  The twist phase of the label is then `K ^ 2` and the phase
of the double braiding of two labels is `2 K L`, both independent of `s`.

The other labels are the orbits of the non-zero pairs of residues modulo `q` under
`(x, y) ↦ (n ^ t x, n ^ (-t) y)`, a free action of the cyclic group of order `p`
(`pairOrbitEquiv`).
-/

noncomputable section

namespace TensorCat

namespace MignardSchauenburg

section Sector

variable {p : ℕ} [Fact p.Prime]

/-- The label of the sector `k` and the exponent `m`: `s [k] + p [m / (2 s)]` modulo `p ^ 2`. -/
def sectorLabel (s : ℕ) (km : ZMod p × ZMod p) : ZMod (p ^ 2) :=
  ((s * km.1.val + p * (km.2 * (2 * (s : ZMod p))⁻¹).val : ℕ) : ZMod (p ^ 2))

/-- Twice a unit is a unit modulo an odd prime. -/
theorem two_mul_natCast_ne_zero (hp : p ≠ 2) {s : ℕ} (hs : (s : ZMod p) ≠ 0) :
    2 * (s : ZMod p) ≠ 0 :=
  mul_ne_zero (fun h => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
    ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)))) hs

/-- The label modulo `p` is `s k`. -/
theorem castHom_sectorLabel (s : ℕ) (km : ZMod p × ZMod p) :
    ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) (sectorLabel s km) =
      (s : ZMod p) * km.1 := by
  rw [sectorLabel, map_natCast]
  push_cast
  rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

/-- Labels are distinct. -/
theorem sectorLabel_injective (hp : p ≠ 2) {s : ℕ} (hs : (s : ZMod p) ≠ 0) :
    Function.Injective (sectorLabel (p := p) s) := by
  intro a b h
  have hp' : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h₁ : a.1 = b.1 := by
    have := congrArg (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)) h
    rw [castHom_sectorLabel, castHom_sectorLabel] at this
    exact mul_left_cancel₀ hs this
  refine Prod.ext h₁ ?_
  rw [sectorLabel, sectorLabel, h₁, ZMod.natCast_eq_natCast_iff, sq] at h
  have h₂ := Nat.ModEq.mul_left_cancel' hp' (Nat.ModEq.add_left_cancel' _ h)
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h₂
  exact mul_right_cancel₀ (inv_ne_zero (two_mul_natCast_ne_zero hp hs)) h₂

/-- The labels enumerate the residues modulo `p ^ 2`. -/
def sectorLabelEquiv (hp : p ≠ 2) {s : ℕ} (hs : (s : ZMod p) ≠ 0) :
    ZMod p × ZMod p ≃ ZMod (p ^ 2) :=
  Equiv.ofBijective (sectorLabel s)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨sectorLabel_injective hp hs, by
      rw [Fintype.card_prod, ZMod.card, ZMod.card, sq]⟩)

/-- A label is divisible by `p` exactly when the sector is `0`. -/
theorem castHom_sectorLabel_eq_zero_iff {s : ℕ} (hs : (s : ZMod p) ≠ 0)
    (km : ZMod p × ZMod p) :
    ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p) (sectorLabel s km) = 0 ↔ km.1 = 0 := by
  rw [castHom_sectorLabel, mul_eq_zero, or_iff_right hs]

/-- A root of unity of order dividing `p` with a natural number as exponent, as one of order
dividing `p ^ 2`. -/
theorem rootChar_eq_rootChar_sq (x : ZMod p) (a : ℕ) (h : (a : ZMod p) = x) :
    rootChar p x = rootChar (p ^ 2) ((p : ZMod (p ^ 2)) * (a : ZMod (p ^ 2))) := by
  rw [← h, ← rootChar_sq_mul, Nat.cast_mul]

/-- The phase of the double braiding of two sectors is that of twice the product of the labels. -/
theorem rootChar_two_mul_sectorLabel (hp : p ≠ 2) {s : ℕ} (hs : (s : ZMod p) ≠ 0)
    (a b : ZMod p × ZMod p) :
    rootChar (p ^ 2) ((2 * s ^ 2 * a.1.val * b.1.val : ℕ) : ZMod (p ^ 2)) *
        rootChar p (a.2 * b.1 + b.2 * a.1) =
      rootChar (p ^ 2) (2 * sectorLabel s a * sectorLabel s b) := by
  set c := (2 * (s : ZMod p))⁻¹
  have hc : 2 * (s : ZMod p) * c = 1 := mul_inv_cancel₀ (two_mul_natCast_ne_zero hp hs)
  rw [rootChar_eq_rootChar_sq (a.2 * b.1 + b.2 * a.1)
    (2 * s * ((a.2 * c).val * b.1.val + (b.2 * c).val * a.1.val)) (by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val]
      linear_combination (a.2 * b.1 + b.2 * a.1) * hc), ← AddChar.map_add_eq_mul]
  congr 1
  have hp2 : (p : ZMod (p ^ 2)) * p = 0 := by
    rw [← Nat.cast_mul, ← sq, ZMod.natCast_self]
  simp only [sectorLabel]
  push_cast
  linear_combination (-2 * ((a.2 * c).val : ZMod (p ^ 2)) * ((b.2 * c).val : ZMod (p ^ 2))) * hp2

/-- The twist phase of a sector is that of the square of the label. -/
theorem rootChar_sectorLabel_sq (hp : p ≠ 2) {s : ℕ} (hs : (s : ZMod p) ≠ 0)
    (a : ZMod p × ZMod p) :
    rootChar (p ^ 2) ((s ^ 2 * a.1.val * a.1.val : ℕ) : ZMod (p ^ 2)) * rootChar p (a.2 * a.1) =
      rootChar (p ^ 2) (sectorLabel s a ^ 2) := by
  set c := (2 * (s : ZMod p))⁻¹
  have hc : 2 * (s : ZMod p) * c = 1 := mul_inv_cancel₀ (two_mul_natCast_ne_zero hp hs)
  rw [rootChar_eq_rootChar_sq (a.2 * a.1) (2 * s * ((a.2 * c).val * a.1.val)) (by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      linear_combination (a.2 * a.1) * hc), ← AddChar.map_add_eq_mul]
  congr 1
  have hp2 : (p : ZMod (p ^ 2)) * p = 0 := by
    rw [← Nat.cast_mul, ← sq, ZMod.natCast_self]
  simp only [sectorLabel]
  push_cast
  linear_combination (-((a.2 * c).val : ZMod (p ^ 2)) * ((a.2 * c).val : ZMod (p ^ 2))) * hp2

end Sector

section Orbit

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (n : (ZMod q)ˣ)

/-- The pairs of residues modulo `q` other than `(0, 0)`. -/
abbrev NonzeroPair (q : ℕ) : Type :=
  {v : ZMod q × ZMod q // v ≠ 0}

/-- The move `(x, y) ↦ (n ^ t x, n ^ (-t) y)` of a non-zero pair. -/
def pairMove (t : ZMod p) (v : NonzeroPair q) : NonzeroPair q :=
  ⟨(((n ^ t.val : (ZMod q)ˣ) : ZMod q) * v.1.1, (((n ^ t.val)⁻¹ : (ZMod q)ˣ) : ZMod q) * v.1.2),
    fun h => v.2 (Prod.ext ((Units.mul_right_eq_zero _).1 (congrArg Prod.fst h))
      ((Units.mul_right_eq_zero _).1 (congrArg Prod.snd h)))⟩

variable {n} (hn : n ^ p = 1)

include hn in
/-- The powers of `n` depend additively on the exponent modulo `p`. -/
theorem pow_val_add (a b : ZMod p) : n ^ (a + b).val = n ^ a.val * n ^ b.val := by
  rw [ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ hn]

include hn in
/-- The moves compose additively. -/
theorem pairMove_add (a b : ZMod p) (v : NonzeroPair q) :
    pairMove n (a + b) v = pairMove n a (pairMove n b v) := by
  refine Subtype.ext (Prod.ext ?_ ?_) <;>
    simp only [pairMove, pow_val_add hn, mul_inv, Units.val_mul, mul_assoc]

/-- The move by `0` is the identity. -/
theorem pairMove_zero (v : NonzeroPair q) : pairMove n (0 : ZMod p) v = v :=
  Subtype.ext (Prod.ext (by simp [pairMove]) (by simp [pairMove]))

include hn in
/-- The action is free. -/
theorem eq_zero_of_pairMove_eq_self (hne : n ≠ 1) {t : ZMod p} {v : NonzeroPair q}
    (h : pairMove n t v = v) : t = 0 := by
  have hord : orderOf n = p := orderOf_eq_prime hn hne
  have hpow : n ^ t.val = 1 := by
    have h₁ := congrArg (fun w : NonzeroPair q => w.1.1) h
    have h₂ := congrArg (fun w : NonzeroPair q => w.1.2) h
    simp only [pairMove] at h₁ h₂
    by_cases hx : v.1.1 = 0
    · have hy : v.1.2 ≠ 0 := fun hy => v.2 (Prod.ext hx hy)
      exact inv_eq_one.1 (Units.ext (by simpa [hy] using h₂))
    · exact Units.ext (by simpa [hx] using h₁)
  have hdvd := orderOf_dvd_of_pow_eq_one hpow
  rw [hord] at hdvd
  exact (ZMod.val_eq_zero t).1 (Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt t))

include hn

/-- Two non-zero pairs are related when a move carries one to the other. -/
def pairSetoid : Setoid (NonzeroPair q) where
  r v w := ∃ t : ZMod p, pairMove n t v = w
  iseqv :=
    { refl := fun v => ⟨0, pairMove_zero v⟩
      symm := fun {v w} ⟨t, ht⟩ => ⟨-t, by
        rw [← ht, ← pairMove_add hn, neg_add_cancel, pairMove_zero]⟩
      trans := fun {u v w} ⟨t, ht⟩ ⟨t', ht'⟩ => ⟨t' + t, by
        rw [pairMove_add hn, ht, ht']⟩ }

/-- The orbits of the non-zero pairs. -/
def PairOrbit : Type :=
  Quotient (pairSetoid hn)

instance : Finite (PairOrbit hn) :=
  inferInstanceAs (Finite (Quotient (pairSetoid hn)))

instance : Fintype (PairOrbit hn) :=
  Fintype.ofFinite _

/-- The chosen pair of an orbit. -/
def PairOrbit.rep (o : PairOrbit hn) : NonzeroPair q :=
  Quotient.out o

/-- Chosen pairs related by a move belong to the same orbit. -/
theorem PairOrbit.eq_of_pairMove {o o' : PairOrbit hn} {t : ZMod p}
    (h : pairMove n t o.rep = o'.rep) : o = o' :=
  (Quotient.out_eq o).symm.trans
    ((Quotient.sound (s := pairSetoid hn) ⟨t, h⟩).trans (Quotient.out_eq o'))

/-- Every non-zero pair is the image of exactly one chosen pair under exactly one move. -/
def pairOrbitEquiv (hne : n ≠ 1) : PairOrbit hn × ZMod p ≃ NonzeroPair q :=
  Equiv.ofBijective (fun a => pairMove n a.2 a.1.rep) <| by
    refine ⟨fun ⟨o, t⟩ ⟨o', t'⟩ h => ?_, fun v => ?_⟩
    · have h' : pairMove n (-t' + t) o.rep = o'.rep := by
        rw [pairMove_add hn, show pairMove n t o.rep = pairMove n t' o'.rep from h,
          ← pairMove_add hn, neg_add_cancel, pairMove_zero]
      obtain rfl := PairOrbit.eq_of_pairMove hn h'
      have := eq_zero_of_pairMove_eq_self hn hne h'
      rw [neg_add_eq_sub, sub_eq_zero] at this
      rw [this]
    · let o : PairOrbit hn := Quotient.mk (pairSetoid hn) v
      obtain ⟨t, ht⟩ : ∃ t : ZMod p, pairMove n t o.rep = v :=
        Quotient.mk_out (s := pairSetoid hn) v
      exact ⟨(o, t), ht⟩

/-- `p` times the number of orbits is `q ^ 2 - 1`. -/
theorem card_pairOrbit_mul (hne : n ≠ 1) : Fintype.card (PairOrbit hn) * p + 1 = q ^ 2 := by
  have h := Fintype.card_congr (pairOrbitEquiv hn hne)
  rw [Fintype.card_prod, ZMod.card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    Fintype.card_prod, ZMod.card, ← sq] at h
  have : 0 < q ^ 2 := pow_pos (Fact.out : q.Prime).pos 2
  omega

end Orbit

end MignardSchauenburg

end TensorCat
