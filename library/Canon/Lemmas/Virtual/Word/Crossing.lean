/-
The crossing of two strands of a virtual braid.
-/
import Canon.Lemmas.Virtual.Word.ClosureClass
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.GroupTheory.Perm.Sign

/-!
# The crossing of two strands of a virtual braid

Any two strands of a virtual braid can be led to neighbouring positions by virtual crossings, cross
there classically, and return.

## Main definitions and results

* `Virtual.WordMonoid.cross p q b`: this word for the strands at the positions `p` and `q`.
* `Virtual.WordMonoid.perm_mul_cross`: permutations carry crossings to crossings.
* `Virtual.WordMonoid.cross_comm`: the crossings of disjoint pairs of strands commute.
-/

open Equiv Braid.BraidGroup

namespace Virtual.WordMonoid

variable {n : ℕ}

/-- Different positions are led to the first ones by a permutation. -/
theorem exists_perm_castLE {m : ℕ} {f : Fin m → Fin n} (hf : Function.Injective f) :
    ∃ (hm : m ≤ n) (s : Perm (Fin n)), ∀ i : Fin m, s (i.castLE hm) = f i := by
  have hm : m ≤ n := by simpa using Fintype.card_le_of_injective f hf
  exact ⟨hm, Perm.exists_extending_pair _ f (Fin.castLE_injective hm) hf⟩

/-- Different positions are led to neighbouring ones by a permutation. -/
theorem exists_perm_apply_eq {p q : Fin n} (h : p ≠ q) :
    ∃ (s : Perm (Fin n)) (i : Fin (n - 1)),
      s ⟨i.val, by omega⟩ = p ∧ s ⟨i.val + 1, by omega⟩ = q := by
  obtain ⟨hn, s, hs⟩ := exists_perm_castLE (f := ![p, q]) (List.nodup_ofFn.1 (by simpa using h))
  exact ⟨s, ⟨0, by omega⟩, hs 0, hs 1⟩

/-- The strands at the different positions `p` and `q` are led to neighbouring positions, the first
on the left, make a crossing of the kind `b` there, and return. -/
noncomputable def cross (p q : Fin n) (b : Bool) : WordMonoid n :=
  if h : p = q then 1 else
    perm n (exists_perm_apply_eq h).choose *
      letter (exists_perm_apply_eq h).choose_spec.choose (some b) *
      perm n (exists_perm_apply_eq h).choose⁻¹

/-- A permutation that fixes the last position restricts to the other ones. -/
theorem exists_castSucc_perm {m : ℕ} {u : Perm (Fin (m + 1))}
    (h : u (Fin.last m) = Fin.last m) :
    ∃ v : Perm (Fin m), ∀ p : Fin m, u p.castSucc = (v p).castSucc := by
  have hu (p : Fin m) : ∃ q : Fin m, u p.castSucc = q.castSucc := by
    have hp : u p.castSucc ≠ Fin.last m := fun hp =>
      (Fin.castSucc_lt_last p).ne (u.injective (hp.trans h.symm))
    exact ⟨(u p.castSucc).castPred hp, (Fin.castSucc_castPred _ hp).symm⟩
  choose f hf using hu
  have hi : Function.Injective f := fun p q hpq => Fin.castSucc_inj.1
    (u.injective ((hf p).trans ((congrArg Fin.castSucc hpq).trans (hf q).symm)))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hi), hf⟩

/-- Permutations of the other strands commute with the letters at the last two positions. -/
theorem commute_lift_lift_perm_letter {m : ℕ} (w : Perm (Fin m)) (x : Option Bool) :
    Commute (lift (m + 1) (lift m (perm m w))) (letter (n := m + 1 + 1) ⟨m, by omega⟩ x) := by
  cases m with
  | zero =>
    rw [Subsingleton.elim w 1, map_one, map_one, map_one]
    exact Commute.one_left _
  | succ m =>
    have hw : w ∈ Submonoid.closure
        (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) := by
      rw [Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top w
    induction hw using Submonoid.closure_induction with
    | mem w hw =>
      obtain ⟨k, rfl⟩ := hw
      have hk : lift (m + 1 + 1) (lift (m + 1) (perm (m + 1) (Equiv.swap k.castSucc k.succ))) =
          letter (n := m + 1 + 1 + 1) ⟨k.val, by omega⟩ none := by
        rw [perm_swap m k, lift_letter (n := m + 1) k none]
        exact lift_letter (n := m + 1 + 1) ⟨k.val, by omega⟩ none
      have hkm : k.val + 1 < m + 1 := by omega
      rw [hk]
      exact letter_comm (n := m + 1 + 1 + 1) ⟨k.val, by omega⟩ ⟨m + 1, by omega⟩ hkm none x
    | one =>
      rw [map_one, map_one, map_one]
      exact Commute.one_left _
    | mul v w _ _ hv hw =>
      rw [map_mul, map_mul, map_mul]
      exact hv.mul_left hw

/-- A permutation that fixes the last two positions commutes with the letters there. -/
theorem commute_perm_letter {m : ℕ} {u : Perm (Fin (m + 1 + 1))}
    (h₀ : u ⟨m, by omega⟩ = ⟨m, by omega⟩) (h₁ : u ⟨m + 1, by omega⟩ = ⟨m + 1, by omega⟩)
    (x : Option Bool) :
    Commute (perm (m + 1 + 1) u) (letter (n := m + 1 + 1) ⟨m, by omega⟩ x) := by
  obtain ⟨v, hv⟩ := exists_castSucc_perm (m := m + 1) (u := u) h₁
  have hl : v (Fin.last m) = Fin.last m :=
    Fin.castSucc_inj.1 ((hv (Fin.last m)).symm.trans h₀)
  obtain ⟨w, hw⟩ := exists_castSucc_perm hl
  rw [← lift_perm hv, ← lift_perm hw]
  exact commute_lift_lift_perm_letter w x

/-- If a permutation carries `a` to `b`, then its inverse carries `b` to `a`. -/
theorem semiconjBy_perm_inv {s : Perm (Fin n)} {a b : WordMonoid n}
    (h : SemiconjBy (perm n s) a b) : SemiconjBy (perm n s⁻¹) b a := by
  have h₁ : perm n s⁻¹ * perm n s = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have h₂ : perm n s * perm n s⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  calc perm n s⁻¹ * b = perm n s⁻¹ * (b * perm n s) * perm n s⁻¹ := by
        rw [mul_assoc, mul_assoc, h₂, mul_one]
    _ = a * perm n s⁻¹ := by
        rw [← h.eq, ← mul_assoc, h₁, one_mul]

/-- Neighbouring strands are led in parallel to the last two positions by a permutation that carries
their letters along. -/
theorem exists_perm_semiconjBy {m : ℕ} (d : ℕ) : ∀ (i : ℕ) (hi : i + d = m),
    ∃ c : Perm (Fin (m + 1 + 1)), c ⟨i, by omega⟩ = ⟨m, by omega⟩ ∧
      c ⟨i + 1, by omega⟩ = ⟨m + 1, by omega⟩ ∧
      ∀ x : Option Bool, SemiconjBy (perm (m + 1 + 1) c)
        (letter (n := m + 1 + 1) ⟨i, by omega⟩ x) (letter (n := m + 1 + 1) ⟨m, by omega⟩ x) := by
  induction d with
  | zero =>
    intro i hi
    obtain rfl : i = m := by omega
    exact ⟨1, rfl, rfl, fun x => by rw [map_one]; exact SemiconjBy.one_left _⟩
  | succ d ih =>
    intro i hi
    obtain ⟨c, h₀, h₁, h⟩ := ih (i + 1) (by omega)
    have ht : Equiv.swap (⟨i + 1, by omega⟩ : Fin (m + 1 + 1)) ⟨i + 1 + 1, by omega⟩
        ⟨i, by omega⟩ = ⟨i, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne (fun h => by have := Fin.mk.inj h; omega)
        (fun h => by have := Fin.mk.inj h; omega)
    have hs : Equiv.swap (⟨i, by omega⟩ : Fin (m + 1 + 1)) ⟨i + 1, by omega⟩
        ⟨i + 1 + 1, by omega⟩ = ⟨i + 1 + 1, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne (fun h => by have := Fin.mk.inj h; omega)
        (fun h => by have := Fin.mk.inj h; omega)
    have hs' : perm (m + 1 + 1) (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩) =
        letter (n := m + 1 + 1) ⟨i, by omega⟩ none := perm_swap (m + 1) ⟨i, by omega⟩
    have ht' : perm (m + 1 + 1) (Equiv.swap ⟨i + 1, by omega⟩ ⟨i + 1 + 1, by omega⟩) =
        letter (n := m + 1 + 1) ⟨i + 1, by omega⟩ none := perm_swap (m + 1) ⟨i + 1, by omega⟩
    refine ⟨c * (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩ *
      Equiv.swap ⟨i + 1, by omega⟩ ⟨i + 1 + 1, by omega⟩), ?_, ?_, fun x => ?_⟩
    · rw [Perm.mul_apply, Perm.mul_apply, ht, Equiv.swap_apply_left, h₀]
    · rw [Perm.mul_apply, Perm.mul_apply, Equiv.swap_apply_left, hs, h₁]
    · rw [map_mul, map_mul, hs', ht']
      refine (h x).mul_left ?_
      exact (letter_slide (n := m + 1 + 1) ⟨i, by omega⟩ ⟨i + 1, by omega⟩ rfl x).trans
        (mul_assoc _ _ _)

/-- A permutation that leads neighbouring strands in parallel to neighbouring positions carries
their letters along. -/
theorem semiconjBy_perm_letter {u : Perm (Fin n)} {i j : Fin (n - 1)}
    (h₀ : u ⟨i.val, by omega⟩ = ⟨j.val, by omega⟩)
    (h₁ : u ⟨i.val + 1, by omega⟩ = ⟨j.val + 1, by omega⟩) (x : Option Bool) :
    SemiconjBy (perm n u) (letter i x) (letter j x) := by
  have hi := i.isLt
  have hj := j.isLt
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
  obtain ⟨c, hc₀, hc₁, hc⟩ := exists_perm_semiconjBy (m := m) (m - i.val) i.val (by omega)
  obtain ⟨d, hd₀, hd₁, hd⟩ := exists_perm_semiconjBy (m := m) (m - j.val) j.val (by omega)
  have hc₀' : c⁻¹ ⟨m, by omega⟩ = ⟨i.val, by omega⟩ := c.symm_apply_eq.2 hc₀.symm
  have hc₁' : c⁻¹ ⟨m + 1, by omega⟩ = ⟨i.val + 1, by omega⟩ := c.symm_apply_eq.2 hc₁.symm
  have he : Commute (perm (m + 1 + 1) (d * u * c⁻¹))
      (letter (n := m + 1 + 1) ⟨m, by omega⟩ x) :=
    commute_perm_letter (by rw [Perm.mul_apply, Perm.mul_apply, hc₀', h₀, hd₀])
      (by rw [Perm.mul_apply, Perm.mul_apply, hc₁', h₁, hd₁]) x
  have hu : d⁻¹ * (d * u * c⁻¹ * c) = u := by rw [inv_mul_cancel_right, inv_mul_cancel_left]
  rw [← hu, map_mul, map_mul]
  exact (semiconjBy_perm_inv (hd x)).mul_left (SemiconjBy.mul_left he (hc x))

/-- The crossing does not depend on the permutation that leads the strands together. -/
theorem cross_apply (s : Perm (Fin n)) (i : Fin (n - 1)) (b : Bool) :
    cross (s ⟨i.val, by omega⟩) (s ⟨i.val + 1, by omega⟩) b =
      perm n s * letter i (some b) * perm n s⁻¹ := by
  have h : s ⟨i.val, by omega⟩ ≠ s ⟨i.val + 1, by omega⟩ := fun h => by simpa using s.injective h
  rw [cross, dif_neg h]
  obtain ⟨h₀, h₁⟩ := (exists_perm_apply_eq h).choose_spec.choose_spec
  generalize (exists_perm_apply_eq h).choose_spec.choose = j at *
  generalize (exists_perm_apply_eq h).choose = t at *
  have key : perm n (t⁻¹ * s) * letter i (some b) = letter j (some b) * perm n (t⁻¹ * s) := by
    have hi : (t⁻¹ * s) ⟨i.val, by omega⟩ = ⟨j.val, by omega⟩ := by simp [← h₀]
    have hj : (t⁻¹ * s) ⟨i.val + 1, by omega⟩ = ⟨j.val + 1, by omega⟩ := by simp [← h₁]
    exact (semiconjBy_perm_letter hi hj (some b)).eq
  calc perm n t * letter j (some b) * perm n t⁻¹
      = perm n t * (letter j (some b) * perm n (t⁻¹ * s)) * perm n s⁻¹ := by
        rw [mul_assoc, mul_assoc, mul_assoc, ← map_mul]
        simp
    _ = perm n s * letter i (some b) * perm n s⁻¹ := by
        rw [← key, ← mul_assoc, ← map_mul]
        simp

/-- A permutation carries crossings to crossings. -/
theorem perm_mul_cross (s : Perm (Fin n)) (p q : Fin n) (b : Bool) :
    perm n s * cross p q b = cross (s p) (s q) b * perm n s := by
  by_cases h : p = q
  · rw [cross, dif_pos h, cross, dif_pos (congrArg s h), mul_one, one_mul]
  · obtain ⟨t, i, rfl, rfl⟩ := exists_perm_apply_eq h
    have h' := cross_apply (s * t) i b
    rw [Perm.mul_apply, Perm.mul_apply] at h'
    rw [cross_apply, h', mul_inv_rev, map_mul, map_mul, mul_assoc _ _ (perm n s),
      mul_assoc _ _ (perm n s), ← map_mul (perm n) s⁻¹ s, inv_mul_cancel, map_one, mul_one]
    simp only [mul_assoc]

/-- The crossings of disjoint pairs of strands commute. -/
theorem cross_comm {p q p' q' : Fin n} (h : [p, q, p', q'].Nodup) (b b' : Bool) :
    cross p q b * cross p' q' b' = cross p' q' b' * cross p q b := by
  obtain ⟨hn, s, hs⟩ := exists_perm_castLE (f := ![p, q, p', q'])
    (List.nodup_ofFn.1 (by simpa using h))
  have h₁ : cross p q b = _ := hs 0 ▸ hs 1 ▸ cross_apply s ⟨0, by omega⟩ b
  have h₂ : cross p' q' b' = _ := hs 2 ▸ hs 3 ▸ cross_apply s ⟨2, by omega⟩ b'
  have key : ∀ a b : WordMonoid n, perm n s * a * perm n s⁻¹ * (perm n s * b * perm n s⁻¹) =
      perm n s * (a * b) * perm n s⁻¹ := fun a b => by
    rw [mul_assoc _ b, ← mul_assoc _ (perm n s), mul_assoc _ _ (perm n s),
      ← map_mul (perm n) s⁻¹ s, inv_mul_cancel, map_one, mul_one]
    simp only [mul_assoc]
  rw [h₁, h₂, key, key, letter_comm]
  simp

/-- The crossing of two strands, on one more strand. -/
theorem lift_cross (p q : Fin n) (b : Bool) :
    lift n (cross p q b) = cross p.castSucc q.castSucc b := by
  by_cases h : p = q
  · rw [cross, dif_pos h, cross, dif_pos (congrArg _ h), map_one]
  · obtain ⟨s, i, rfl, rfl⟩ := exists_perm_apply_eq h
    have ht : ∀ p : Fin n, Perm.viaEmbedding s Fin.castSuccEmb p.castSucc = (s p).castSucc :=
      Perm.viaEmbedding_apply s Fin.castSuccEmb
    generalize Perm.viaEmbedding s Fin.castSuccEmb = t at ht
    have ht' : ∀ p : Fin n, t⁻¹ p.castSucc = (s⁻¹ p).castSucc := fun p => by
      rw [Perm.inv_eq_iff_eq, ht]
      simp
    rw [cross_apply, map_mul, map_mul, lift_perm ht, lift_perm ht', lift_letter, ← ht, ← ht]
    exact (cross_apply t _ b).symm

end Virtual.WordMonoid
