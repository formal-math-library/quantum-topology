import Canon.Lemmas.Soergel.ConjugationHM
import Canon.Lemmas.Soergel.Stabilisation
import Canon.Lemmas.Soergel.TorusAssembly
import Canon.Lemmas.Braid.MarkovWord
import Canon.Lemmas.Braid.BlockCrossing
import Canon.Lemmas.Braid.ExponentSum

/-!
# Markov moves for triply graded homology in the normalisation of Hogancamp and Mellit

In the normalisation of Hogancamp and Mellit the triply graded homology of the Rouquier complex of
a braid word does not change under conjugation of the braid nor under a positive stabilisation,
and a negative stabilisation shifts it by `Q⁻⁴ A T`. So for two words whose braids are Markov
equivalent the two homologies agree up to the shift `(Q⁻⁴ A T)^s`, where `2 s` is the difference
of the numbers `e - n`, exponent sum minus number of strands, of the two words.

The braid `X_{m,n}` on `m + n` strands and the torus braid on `m` strands with `n` twists are
Markov equivalent and have the same `e - n`; hence their homologies are isomorphic, with no shift.

## Main results

* `Soergel.HHH.nonempty_linearEquiv_rouquierHM_stabilisation_pos`,
  `Soergel.HHH.nonempty_linearEquiv_rouquierHM_stabilisation_neg`: the second Markov move.
* `Soergel.HHH.exists_shift_rouquierHM_of_markovEquiv`: Markov equivalent braid words.
* `Soergel.HHH.nonempty_linearEquiv_rouquierHM_blockCrossing_torusBraid`: the braid `X_{m,n}` and
  the torus braid.
* `Soergel.HHH.nonempty_linearEquiv_rouquierHM_blockCrossing_prod_reverse_pow`: the braid
  `X_{n,m}` and the composite of `m` rotations on `n` strands.
* `Soergel.TorusAssembly.torusBraid_of_blockCrossing`: the ranks for one word of the torus braid
  from the ranks for one word of `X_{m,n}`.
* `Soergel.TorusAssembly.prod_reverse_pow_of_blockCrossing`: the ranks for one word of the
  composite of `m` rotations from the ranks for one word of `X_{n,m}`, over any ring.
-/

namespace Soergel

open BimoduleComplex Braid

variable {k : Type} [CommRing k]

/-- The sum of the exponents of the letters of a braid word is the exponent sum of its braid. -/
theorem sum_map_ite_eq_toAdd_exponentSum {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    (w.map fun x => if x.2 then (1 : ℤ) else -1).sum =
      Multiplicative.toAdd (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w))) := by
  rw [BraidGroup.toAdd_exponentSum_mk]
  induction w with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    obtain ⟨i, b⟩ := a
    cases b <;> simp <;> ring

/-- Reading a braid word on one more strand does not change the sum of its exponents. -/
theorem sum_map_ite_map_castSucc {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    ((w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 - 1)), x.2)).map
      fun x => if x.2 then (1 : ℤ) else -1).sum =
      (w.map fun x => if x.2 then (1 : ℤ) else -1).sum := by
  rw [List.map_map]
  rfl

/-- **The second Markov move, positive crossing, in the normalisation of Hogancamp and Mellit.**
Adding a strand to a braid word on `n ≥ 1` strands and a positive crossing of the last two
strands does not change the triply graded homology of the Rouquier complex. -/
theorem HHH.nonempty_linearEquiv_rouquierHM_stabilisation_pos (n : ℕ) (hn : 0 < n)
    (w : List (Fin (n - 1) × Bool)) (a j b : ℤ) :
    Nonempty (HHH (rouquierHM k (n + 1)
        (((⟨n - 1, by omega⟩ : Fin (n + 1 - 1)), true) ::
          w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 - 1)), x.2))) a j b ≃ₗ[k]
      HHH (rouquierHM k n w) a j b) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set e : ℤ := (w.map fun x => if x.2 then (1 : ℤ) else -1).sum with he
  obtain ⟨e₀⟩ := Crossing.HHH_rouquierEH_nonempty_linearEquiv k (m + 1 + 1)
    (((⟨m + 1 - 1, by omega⟩ : Fin (m + 1 + 1 - 1)), true) ::
      w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (m + 1 + 1 - 1)), x.2)) (a - (1 + e)) j
    (b + (1 + e))
  rw [List.map_cons, List.sum_cons, sum_map_ite_map_castSucc, if_pos rfl, ← he,
    sub_add_cancel, add_sub_cancel_right] at e₀
  obtain ⟨e₁⟩ := (htpyEquiv_positiveEH_tensor_of (⟨m + 1 - 1, by omega⟩ : Fin (m + 1 + 1 - 1))
    (htpyEquiv_rouquierEH_map_extend k (m + 1) w)).homotopyEquivalent.nonempty_linearEquiv_HHH
    (a - (1 + e)) j (b + (1 + e))
  obtain ⟨e₂⟩ := HHH.nonempty_linearEquiv_Fp_extend (rouquierEH k (m + 1) w)
    (a - (1 + e)) j (b + (1 + e))
  obtain ⟨e₃⟩ := Crossing.HHH_rouquierEH_nonempty_linearEquiv k (m + 1) w
    (a - (1 + e) + 1) j (b + (1 + e) - 1)
  rw [← he, show a - (1 + e) + 1 + e = a by ring, show b + (1 + e) - 1 - e = b by ring] at e₃
  exact ⟨e₀.symm.trans (e₁.trans (e₂.trans e₃))⟩

/-- **The second Markov move, negative crossing, in the normalisation of Hogancamp and Mellit.**
Adding a strand to a braid word on `n ≥ 1` strands and a negative crossing of the last two
strands shifts the triply graded homology of the Rouquier complex by `Q⁻⁴ A T`: the part of
tridegree `(a, j, b)` for the new word is the part of tridegree `(a + 4, j - 1, b - 1)` for the
old one. -/
theorem HHH.nonempty_linearEquiv_rouquierHM_stabilisation_neg (n : ℕ) (hn : 0 < n)
    (w : List (Fin (n - 1) × Bool)) (a j b : ℤ) :
    Nonempty (HHH (rouquierHM k (n + 1)
        (((⟨n - 1, by omega⟩ : Fin (n + 1 - 1)), false) ::
          w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 - 1)), x.2))) a j b ≃ₗ[k]
      HHH (rouquierHM k n w) (a + 4) (j - 1) (b - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set e : ℤ := (w.map fun x => if x.2 then (1 : ℤ) else -1).sum with he
  obtain ⟨e₀⟩ := Crossing.HHH_rouquierEH_nonempty_linearEquiv k (m + 1 + 1)
    (((⟨m + 1 - 1, by omega⟩ : Fin (m + 1 + 1 - 1)), false) ::
      w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (m + 1 + 1 - 1)), x.2)) (a - (-1 + e)) j
    (b + (-1 + e))
  rw [List.map_cons, List.sum_cons, sum_map_ite_map_castSucc, if_neg (by simp), ← he,
    sub_add_cancel, add_sub_cancel_right] at e₀
  obtain ⟨e₁⟩ := (htpyEquiv_negativeEH_tensor_of (⟨m + 1 - 1, by omega⟩ : Fin (m + 1 + 1 - 1))
    (htpyEquiv_rouquierEH_map_extend k (m + 1) w)).homotopyEquivalent.nonempty_linearEquiv_HHH
    (a - (-1 + e)) j (b + (-1 + e))
  obtain ⟨e₂⟩ := HHH.nonempty_linearEquiv_Fm_extend (rouquierEH k (m + 1) w)
    (a - (-1 + e)) j (b + (-1 + e))
  obtain ⟨e₃⟩ := Crossing.HHH_rouquierEH_nonempty_linearEquiv k (m + 1) w
    (a - (-1 + e) + 3) (j - 1) (b + (-1 + e))
  rw [← he, show a - (-1 + e) + 3 + e = a + 4 by ring,
    show b + (-1 + e) - e = b - 1 by ring] at e₃
  exact ⟨e₀.symm.trans (e₁.trans (e₂.trans e₃))⟩

/-- **Markov equivalent braid words, in the normalisation of Hogancamp and Mellit.** If the
braids of two words, on `n` and on `n'` strands, are Markov equivalent, then the triply graded
homologies of their Rouquier complexes agree up to the shift `(Q⁻⁴ A T)^s`, where `2 s` is the
number `e' - n'` of the second word minus the number `e - n` of the first, `e` and `e'` being the
exponent sums of the two braids. -/
theorem HHH.exists_shift_rouquierHM_of_markovEquiv (k : Type) [CommRing k] {n n' : ℕ}
    (w : List (Fin (n - 1) × Bool)) (w' : List (Fin (n' - 1) × Bool))
    (h : MarkovEquiv ⟨n, BraidGroup.mk n (FreeGroup.mk w)⟩
      ⟨n', BraidGroup.mk n' (FreeGroup.mk w')⟩) :
    ∃ s : ℤ,
      2 * s =
        (Multiplicative.toAdd (BraidGroup.exponentSum n' (BraidGroup.mk n' (FreeGroup.mk w'))) -
            n') -
          (Multiplicative.toAdd (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w))) -
            n) ∧
        ∀ a j b : ℤ, Nonempty (HHH (rouquierHM k n w) a j b ≃ₗ[k]
          HHH (rouquierHM k n' w') (a + 4 * s) (j - s) (b - s)) := by
  let E : (Σ n, List (Fin (n - 1) × Bool)) → ℤ := fun x =>
    Multiplicative.toAdd (BraidGroup.exponentSum x.1 (BraidGroup.mk x.1 (FreeGroup.mk x.2))) - x.1
  let R : (Σ n, List (Fin (n - 1) × Bool)) → (Σ n, List (Fin (n - 1) × Bool)) → Prop :=
    fun x y => ∃ s : ℤ, 2 * s = E y - E x ∧
      ∀ a j b : ℤ, Nonempty (HHH (rouquierHM k x.1 x.2) a j b ≃ₗ[k]
        HHH (rouquierHM k y.1 y.2) (a + 4 * s) (j - s) (b - s))
  have hzero : ∀ (x y : Σ n, List (Fin (n - 1) × Bool)), E x = E y →
      (∀ a j b : ℤ, Nonempty (HHH (rouquierHM k x.1 x.2) a j b ≃ₗ[k]
        HHH (rouquierHM k y.1 y.2) a j b)) → R x y := fun x y hE hxy =>
    ⟨0, by rw [hE, sub_self, mul_zero], fun a j b => by
      rw [mul_zero, add_zero, sub_zero, sub_zero]
      exact hxy a j b⟩
  have hR : Equivalence R := by
    refine ⟨fun x => hzero x x rfl fun a j b => ⟨LinearEquiv.refl _ _⟩, ?_, ?_⟩
    · rintro x y ⟨s, hs, hxy⟩
      refine ⟨-s, by linarith, fun a j b => ?_⟩
      have e := hxy (a + 4 * -s) (j - -s) (b - -s)
      rw [show a + 4 * -s + 4 * s = a by ring, show j - -s - s = j by ring,
        show b - -s - s = b by ring] at e
      exact e.elim fun e => ⟨e.symm⟩
    · rintro x y z ⟨s, hs, hxy⟩ ⟨s', hs', hyz⟩
      refine ⟨s + s', by linarith, fun a j b => ?_⟩
      obtain ⟨e₁⟩ := hxy a j b
      have e₂ := hyz (a + 4 * s) (j - s) (b - s)
      rw [show a + 4 * s + 4 * s' = a + 4 * (s + s') by ring,
        show j - s - s' = j - (s + s') by ring, show b - s - s' = b - (s + s') by ring] at e₂
      exact e₂.elim fun e₂ => ⟨e₁.trans e₂⟩
  have h_mk : ∀ (n : ℕ) (w w' : List (Fin (n - 1) × Bool)),
      BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w') →
        R ⟨n, w⟩ ⟨n, w'⟩ := fun n w w' hww' =>
    hzero ⟨n, w⟩ ⟨n, w'⟩ (by simp only [E]; rw [hww']) fun a j b =>
      (homotopyEquivalent_rouquierHM_of_mk_eq k n w w' hww').nonempty_linearEquiv_HHH a j b
  have h_comm : ∀ (n : ℕ) (w₁ w₂ : List (Fin (n - 1) × Bool)),
      R ⟨n, w₁ ++ w₂⟩ ⟨n, w₂ ++ w₁⟩ := by
    intro n w₁ w₂
    have hconj : BraidGroup.mk n (FreeGroup.mk (w₂ ++ w₁)) =
        (BraidGroup.mk n (FreeGroup.mk w₁))⁻¹ * BraidGroup.mk n (FreeGroup.mk (w₁ ++ w₂)) *
          ((BraidGroup.mk n (FreeGroup.mk w₁))⁻¹)⁻¹ := by
      rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul]
      group
    refine hzero ⟨n, w₁ ++ w₂⟩ ⟨n, w₂ ++ w₁⟩ ?_ fun a j b =>
      HHH.nonempty_linearEquiv_rouquierHM_of_isConj (isConj_iff.2 ⟨_, hconj.symm⟩) a j b
    simp only [E]
    rw [hconj, BraidGroup.exponentSum_conj]
  have h_stab : ∀ (n : ℕ) (_ : 0 < n) (w : List (Fin (n - 1) × Bool)) (e : Bool),
      R ⟨n + 1, ((⟨n - 1, by omega⟩ : Fin (n + 1 - 1)), e) ::
        w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 - 1)), x.2)⟩ ⟨n, w⟩ := by
    intro n hn w e
    have hE : ∀ e : Bool, E ⟨n + 1, ((⟨n - 1, by omega⟩ : Fin (n + 1 - 1)), e) ::
        w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 - 1)), x.2)⟩ =
        (if e then (1 : ℤ) else -1) + E ⟨n, w⟩ - 1 := by
      intro e
      simp only [E]
      rw [← sum_map_ite_eq_toAdd_exponentSum, ← sum_map_ite_eq_toAdd_exponentSum, List.map_cons,
        List.sum_cons, sum_map_ite_map_castSucc]
      push_cast
      ring
    cases e
    · refine ⟨1, ?_, fun a j b => ?_⟩
      · rw [hE false, if_neg (by simp)]
        ring
      · rw [mul_one]
        exact HHH.nonempty_linearEquiv_rouquierHM_stabilisation_neg n hn w a j b
    · refine hzero _ _ ?_ fun a j b =>
        HHH.nonempty_linearEquiv_rouquierHM_stabilisation_pos n hn w a j b
      rw [hE true, if_pos rfl]
      ring
  exact rel_of_markovEquiv R hR h_mk h_comm h_stab w w' h

/-- The triply graded homology, in the normalisation of Hogancamp and Mellit, of a word of the
braid `X_{m,n}` on `m + n` strands is isomorphic in every tridegree to that of a word of the torus
braid on `m ≥ 1` strands with `n` twists: the two braids are Markov equivalent, and their
exponent sums `m n` and `(m - 1) n` exceed their numbers of strands by the same amount. -/
theorem HHH.nonempty_linearEquiv_rouquierHM_blockCrossing_torusBraid (k : Type) [CommRing k]
    {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (w : List (Fin (m + n - 1) × Bool))
    (w' : List (Fin (m - 1) × Bool))
    (hw : BraidGroup.mk (m + n) (FreeGroup.mk w) = blockCrossing m n)
    (hw' : BraidGroup.mk m (FreeGroup.mk w') = torusBraid m n) (a j b : ℤ) :
    Nonempty (HHH (rouquierHM k (m + n) w) a j b ≃ₗ[k] HHH (rouquierHM k m w') a j b) := by
  have h : MarkovEquiv ⟨m + n, BraidGroup.mk (m + n) (FreeGroup.mk w)⟩
      ⟨m, BraidGroup.mk m (FreeGroup.mk w')⟩ := by
    rw [hw, hw']
    exact markovEquiv_blockCrossing_torusBraid hm n
  obtain ⟨s, hs, e⟩ := HHH.exists_shift_rouquierHM_of_markovEquiv k w w' h
  rw [hw, hw', toAdd_exponentSum_blockCrossing, toAdd_exponentSum_torusBraid] at hs
  have hs0 : s = 0 := by
    have h1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by
      rw [Nat.cast_sub hm, Nat.cast_one]
    rw [h1] at hs
    push_cast at hs
    have h2 : 2 * s = 0 := by rw [hs]; ring
    omega
  subst hs0
  have e' := e a j b
  rwa [mul_zero, add_zero, sub_zero, sub_zero] at e'

/-- The triply graded homology, in the normalisation of Hogancamp and Mellit, of a word of the
braid `X_{n,m}` on `n + m` strands is isomorphic in every tridegree to that of a word of the braid
`(σ_{n-2} ⋯ σ_0) ^ m` on `n ≥ 1` strands, the composite of `m` rotations: the braid `X_{n,m}` is
Markov equivalent to the torus braid on `n` strands with `m` twists, with no shift, and the torus
braid is conjugate to the composite of the rotations. -/
theorem HHH.nonempty_linearEquiv_rouquierHM_blockCrossing_prod_reverse_pow (k : Type) [CommRing k]
    {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (w : List (Fin (n + m - 1) × Bool))
    (w' : List (Fin (n - 1) × Bool))
    (hw : BraidGroup.mk (n + m) (FreeGroup.mk w) = blockCrossing n m)
    (hw' : BraidGroup.mk n (FreeGroup.mk w') =
      ((List.finRange (n - 1)).reverse.map BraidGroup.σ).prod ^ m) (a j b : ℤ) :
    Nonempty (HHH (rouquierHM k (n + m) w) a j b ≃ₗ[k] HHH (rouquierHM k n w') a j b) := by
  obtain ⟨u, hu⟩ := exists_mk_mk_eq n (torusBraid n m)
  obtain ⟨e₁⟩ := HHH.nonempty_linearEquiv_rouquierHM_blockCrossing_torusBraid k hn m w u hw hu
    a j b
  obtain ⟨e₂⟩ := HHH.nonempty_linearEquiv_rouquierHM_prod_reverse_pow (k := k) hw' hu a j b
  exact ⟨e₁.trans e₂.symm⟩

namespace TorusAssembly

/-- Finiteness and the rank of a module pass along a linear isomorphism. -/
theorem finite_finrank_of_linearEquiv {k M N : Type} [CommRing k] [AddCommGroup M]
    [AddCommGroup N] [Module k M] [Module k N] (e : M ≃ₗ[k] N) (c : ℚ)
    (h : Module.Finite k N ∧ (Module.finrank k N : ℚ) = c) :
    Module.Finite k M ∧ (Module.finrank k M : ℚ) = c := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨Module.Finite.equiv e.symm, by rw [e.finrank_eq, h2]⟩

/-- **From the braid `X_{m,n}` to the torus braid.** Suppose that for one braid word `w₀` of the
braid `X_{m,n}` on `m + n` strands, `m ≥ 1`, the triply graded homology of the Rouquier complex
over `ℤ`, in the normalisation of Hogancamp and Mellit, is free of finite rank in every tridegree,
with ranks given by a function `c`. Then the same holds for every word of the torus braid on `m`
strands with `n` twists. -/
theorem torusBraid_of_blockCrossing {m : ℕ} (hm : 1 ≤ m) (n : ℕ)
    (w₀ : List (Fin (m + n - 1) × Bool))
    (hw₀ : BraidGroup.mk (m + n) (FreeGroup.mk w₀) = Braid.blockCrossing m n) (c : ℤ → ℤ → ℤ → ℚ)
    (h₀ : ∀ i j l : ℤ, Module.Free ℤ (HHH (rouquierHM ℤ (m + n) w₀) i j l) ∧
      Module.Finite ℤ (HHH (rouquierHM ℤ (m + n) w₀) i j l) ∧
      (Module.finrank ℤ (HHH (rouquierHM ℤ (m + n) w₀) i j l) : ℚ) = c i j l)
    (w : List (Fin (m - 1) × Bool))
    (hw : BraidGroup.mk m (FreeGroup.mk w) = Braid.torusBraid m n) (i j l : ℤ) :
    Module.Free ℤ (HHH (rouquierHM ℤ m w) i j l) ∧
      Module.Finite ℤ (HHH (rouquierHM ℤ m w) i j l) ∧
      (Module.finrank ℤ (HHH (rouquierHM ℤ m w) i j l) : ℚ) = c i j l := by
  obtain ⟨e⟩ := HHH.nonempty_linearEquiv_rouquierHM_blockCrossing_torusBraid ℤ hm n w₀ w hw₀ hw
    i j l
  exact free_finite_finrank_of_linearEquiv _ _ e.symm _ (h₀ i j l)

/-- **From the braid `X_{n,m}` to the composite of `m` rotations.** Suppose that for one braid
word `w₀` of the braid `X_{n,m}` on `n + m` strands, `n ≥ 1`, the triply graded homology of the
Rouquier complex over a commutative ring `k`, in the normalisation of Hogancamp and Mellit, is
finite in every tridegree, with ranks given by a function `c`. Then the same holds for every word
of the braid `(σ_{n-2} ⋯ σ_0) ^ m` on `n` strands. -/
theorem prod_reverse_pow_of_blockCrossing (k : Type) [CommRing k] {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    (w₀ : List (Fin (n + m - 1) × Bool))
    (hw₀ : BraidGroup.mk (n + m) (FreeGroup.mk w₀) = Braid.blockCrossing n m) (c : ℤ → ℤ → ℤ → ℚ)
    (h₀ : ∀ i j l : ℤ, Module.Finite k (HHH (rouquierHM k (n + m) w₀) i j l) ∧
      (Module.finrank k (HHH (rouquierHM k (n + m) w₀) i j l) : ℚ) = c i j l)
    (w : List (Fin (n - 1) × Bool))
    (hw : BraidGroup.mk n (FreeGroup.mk w) =
      ((List.finRange (n - 1)).reverse.map BraidGroup.σ).prod ^ m) (i j l : ℤ) :
    Module.Finite k (HHH (rouquierHM k n w) i j l) ∧
      (Module.finrank k (HHH (rouquierHM k n w) i j l) : ℚ) = c i j l := by
  obtain ⟨e⟩ := HHH.nonempty_linearEquiv_rouquierHM_blockCrossing_prod_reverse_pow k hn m w₀ w
    hw₀ hw i j l
  exact finite_finrank_of_linearEquiv e.symm _ (h₀ i j l)

end TorusAssembly

end Soergel
