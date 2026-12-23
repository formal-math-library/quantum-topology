import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.Perm.CycleSign
import Canon.Lemmas.Soergel.Basic
import Canon.Soergel.ReducedHomology

/-!
# The parity of the internal degree

In the Rouquier complex of a word the internal degree has the parity of the length of the word,
since every crossing has both terms in odd degrees.  For a word whose permutation is one cycle
on `n` strands this is the parity of `n - 1`, so reduced homology lives in even quantum degrees.

## Main results

* `Soergel.rouquierEH_piece_eq_bot_of_odd`: the complex vanishes in the other parity.
* `Soergel.reducedPiece_eq_bot_of_odd`: reduced homology vanishes in odd quantum degrees.
-/

open TensorProduct

noncomputable section

namespace Soergel

variable {k : Type} [CommRing k] {n : ℕ}

/-- There are no nonzero elements of odd degree in the product of two polynomial rings over the
invariants. -/
theorem soergelPiece_eq_bot_of_odd (i : Fin (n - 1)) {a : ℤ} (ha : Odd a) :
    soergelPiece k n i a = ⊥ := by
  rw [soergelPiece, Submodule.span_eq_bot]
  rintro _ ⟨p, f, g, hf, hg, rfl⟩
  rcases Int.even_or_odd p with hp | hp
  · rw [polyPiece_eq_bot_of_odd k n (ha.sub_even hp), Submodule.mem_bot] at hg
    rw [hg, tmul_zero]
  · rw [polyPiece_eq_bot_of_odd k n hp, Submodule.mem_bot] at hf
    rw [hf, zero_tmul]

/-- Both crossing complexes live in odd internal degrees. -/
theorem crossingEH_piece_eq_bot (x : Fin (n - 1) × Bool) {a : ℤ} (ha : Even a) (b : ℤ) :
    (if x.2 then positiveEH k n x.1 else negativeEH k n x.1).piece a b = ⊥ := by
  have hs : ∀ c, (soergel k n x.1).piece a c = ⊥ := fun c => by
    show (if c = 0 then soergelPiece k n x.1 (a + 1) else ⊥) = ⊥
    rw [soergelPiece_eq_bot_of_odd x.1 ha.add_one, ite_self]
  have hr : ∀ e c : ℤ, Odd e → ((regular k n).shift e c).piece a b = ⊥ := fun e c he => by
    show (if b - c = 0 then polyPiece k n (a - e) else ⊥) = ⊥
    rw [polyPiece_eq_bot_of_odd k n (ha.sub_odd he), ite_self]
  obtain ⟨i, _ | _⟩ := x
  · show (((regular k n).shift 1 (-1)).piece a b).prod ((soergel k n i).piece a b) = ⊥
    rw [hs, hr _ _ odd_one, Submodule.prod_bot]
  · show ((soergel k n i).piece a b).prod (((regular k n).shift (-1) 1).piece a b) = ⊥
    rw [hs, hr _ _ odd_one.neg, Submodule.prod_bot]

/-- The internal degree of the Rouquier complex of a word has the parity of its length. -/
theorem rouquierEH_piece_eq_bot_of_odd (w : List (Fin (n - 1) × Bool)) {a : ℤ}
    (ha : Odd (a + w.length)) (b : ℤ) : (rouquierEH k n w).piece a b = ⊥ := by
  induction w generalizing a b with
  | nil =>
    show (if b = 0 then polyPiece k n a else ⊥) = ⊥
    rw [polyPiece_eq_bot_of_odd k n (by simpa using ha), ite_self]
  | cons x w ih =>
    show BimoduleComplex.tensorPiece _ (rouquierEH k n w) a b = ⊥
    rw [BimoduleComplex.tensorPiece, Submodule.span_eq_bot]
    rintro _ ⟨p, q, m, m', hm, hm', rfl⟩
    rcases Int.even_or_odd p with hp | hp
    · rw [crossingEH_piece_eq_bot x hp, Submodule.mem_bot] at hm
      rw [hm, zero_tmul, map_zero]
    · have h : Odd (a - p + w.length) := by
        obtain ⟨c, rfl⟩ := hp
        rw [Int.odd_iff] at ha ⊢
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at ha
        omega
      rw [ih h, Submodule.mem_bot] at hm'
      rw [hm', tmul_zero, map_zero]

/-- A word whose permutation is one cycle on `n` strands has the parity of `n - 1`. -/
theorem odd_length_add_of_sameCycle (w : List (Fin (n - 1) × Bool)) (r : Fin n)
    (hσ : ∀ i, (Braid.BraidGroup.toPerm n
      (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹.SameCycle r i) :
    Odd (w.length + n) := by
  have hsign : ∀ u : List (Fin (n - 1) × Bool), Equiv.Perm.sign (Braid.BraidGroup.toPerm n
      (Braid.BraidGroup.mk n (FreeGroup.mk u))) = (-1) ^ u.length := by
    intro u
    induction u with
    | nil => simp [← FreeGroup.one_eq_mk]
    | cons x u ih =>
      rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul, map_mul, Equiv.Perm.sign_mul, ih,
        List.singleton_append, List.length_cons, pow_succ']
      congr 1
      obtain ⟨i, _ | _⟩ := x
      · rw [show FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ from rfl, map_inv,
          Braid.BraidGroup.mk_of, Braid.BraidGroup.toPerm_σ_inv]
        exact Equiv.Perm.sign_swap (by simp [Fin.ext_iff])
      · rw [show FreeGroup.mk [(i, true)] = FreeGroup.of i from rfl, Braid.BraidGroup.mk_of,
          Braid.BraidGroup.toPerm_σ]
        exact Equiv.Perm.sign_swap (by simp [Fin.ext_iff])
  have h := Equiv.Perm.sign_eq_neg_one_pow_of_existsUnique_sameCycle _ (fun _ : Fin 1 => r)
    fun i => ⟨0, hσ i, fun c _ => Subsingleton.elim c 0⟩
  rw [Equiv.Perm.sign_inv, hsign] at h
  by_contra hc
  rw [Nat.not_odd_iff_even] at hc
  have h' : ((-1 : ℤˣ) ^ w.length) * (-1) ^ (n + 1) = 1 := by
    rw [h, ← pow_add]; exact Even.neg_one_pow ⟨_, rfl⟩
  rw [← pow_add, Odd.neg_one_pow (by rw [← add_assoc]; exact hc.add_one)] at h'
  exact absurd h' (by decide)

/-- **Parity.** Reduced homology of a word with one cycle vanishes in odd quantum degrees. -/
theorem reducedPiece_eq_bot_of_odd (n : ℕ) (w : List (Fin (n - 1) × Bool)) (r : Fin n)
    (hσ : ∀ i, (Braid.BraidGroup.toPerm n
      (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹.SameCycle r i)
    (a q t : ℤ) (hq : Odd q) : reducedPiece k n w r a q t = ⊥ := by
  refine eq_bot_iff.2 <| iSup_le fun a' => iSup_le fun j => iSup_le fun b => iSup_le fun _ =>
    iSup_le fun hqj => iSup_le fun _ => ?_
  have hlen := odd_length_add_of_sameCycle w r hσ
  have hodd : Odd (a' + 2 * j + w.length) := by
    rw [Nat.odd_iff] at hlen
    rw [Int.odd_iff] at hq ⊢
    omega
  have hk : (rouquierEH k n w).koszulPiece (Finset.univ.erase r) a' j b = ⊥ := by
    refine eq_bot_iff.2 fun φ hφ => (Submodule.mem_bot k).2 (funext fun I => ?_)
    have h := ((BimoduleComplex.mem_koszulPiece _ _).1 hφ I).1
    rwa [rouquierEH_piece_eq_bot_of_odd w hodd, Submodule.mem_bot] at h
  rintro _ ⟨z, ⟨y, ⟨x, hx, rfl⟩, hy⟩, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.submoduleOf, hk,
    Submodule.mem_bot] at hx
  have hx0 : x = 0 := Subtype.ext hx
  subst hx0
  have hz : z = 0 := Subtype.ext (hy.symm.trans ((congrArg _ (map_zero _)).trans (map_zero _)))
  subst hz
  exact map_zero _

end Soergel
