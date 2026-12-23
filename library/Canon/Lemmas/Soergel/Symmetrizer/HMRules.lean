/-
The rules of the induction of Hogancamp and Mellit that remove or move a strand, from the moves
between the complexes and the identities between the braid words of the pairs.
-/
import Canon.Lemmas.Soergel.Symmetrizer.HMComplex

/-!
# The rules of Hogancamp and Mellit for the complexes of pairs of binary sequences

Hogancamp and Mellit attach a complex `C(v, w)` to every pair of binary sequences `v`, `w` with
the same number `l` of ones: the complex of Rouquier of a braid `W(v, w)` on
`v.length + w.count false` strands, tensored with a symmetrizer on `l` of the strands. The
triply graded homology of these complexes is computed by an induction over the pairs, with one
rule for each way of ending the two sequences.

Here the braids are given by an arbitrary family of words `W`, for which the identities between
braids that the rules use are assumed (`Soergel.Symmetrizer.HMWordIdentities W`); the rules are
then consequences of the moves `Soergel.KFamily.HMMoves` between the complexes
`fam.hmComplex l N u`.

## Main definitions

* `Soergel.Symmetrizer.HMWordIdentities W`: the identities between the braids of the words
  `W v w` that the rules use.
* `Soergel.KFamily.hmPair fam W v w`: the complex `C(v, w)`.

## Main results

* `Soergel.KFamily.isEvenFree_hmPair_append_true_append_true`: the Poincaré series of
  `C(v1, w1)` is `t ^ l + a` times that of `C(v, w)`, for `l ≥ 1` (Lemma 3.6).
* `Soergel.KFamily.isEvenFree_hmPair_append_true_append_true_of_count_eq_zero`: for sequences of
  zeroes, the Poincaré series of `C(v1, w1)` is `(1 + a) / (1 - q)` times that of `C(v, w)`.
* `Soergel.KFamily.sim_hmPair_append_false_append_true`: `C(v0, w1) ∼ C(v, 1w)` (Lemma 3.7).
* `Soergel.KFamily.sim_hmPair_append_true_append_false`: `C(v1, w0) ∼ C(1v, w)` (Lemma 3.8).
* `Soergel.KFamily.isEvenFree_hmPair_append_false_append_false`: the Poincaré series of
  `C(v0, w0)` is `t ^ (-l)` times that of `C(1v, 1w)` plus `q t ^ (-l)` times that of
  `C(0v, 0w)` (Lemma 3.9).
* `Soergel.KFamily.sim_hmPair_replicate_false`: `C(0^(m+1), 0^(n+1)) ∼ C(1 0^m, 1 0^n)`.
-/

noncomputable section

namespace Soergel

open BimoduleComplex Symmetrizer Garside

variable {k : Type} [CommRing k]

namespace Symmetrizer

open Braid.BraidGroup in
/-- The identities between braids that the rules of Hogancamp and Mellit use, for a family of
words `W v w` on `v.length + w.count false` strands, indexed by pairs of binary sequences. Every
identity is an equality of values in the Artin generators of a braid group; `y` stands for the
letter `(N - 1, true)` of the last generator on `N + 1` strands.

* `bound`: the word of a pair with equally many ones is a word on the strands of the pair;
* `nil_left`, `nil_right`: the words of `(∅, 0^n)` and `(0^m, ∅)` are trivial braids;
* `tt`: the braid of `(v1, w1)` is that of `(v, w)` on the strands after the first;
* `ft`: the braid of `(v0, w1)` is that of `(v, 1w)` on the strands after the first, followed by
  the first strand crossing the block;
* `tf`: the braid of `(v1, w0)` is conjugate, by a braid of the strands outside the block, to the
  first strand crossing the block followed by a braid on the strands after the first, which is
  conjugate in the same way to the braid of `(1v, w)`;
* `ff`: the braid of `(v0, w0)` is a conjugate of a braid `a y b`, followed by the strand after
  the block wrapped once around the block; `a b` is the braid of `(1v, 1w)`; the braid of
  `(0v, 0w)` is `A y B`, and `A B` is conjugate to `a b`;
* `zeros`: the braid of `(0^(m+1), 0^(n+1))` is `a y b`, and `a b` is conjugate to the braid of
  `(1 0^m, 1 0^n)`. -/
structure HMWordIdentities (W : List Bool → List Bool → List (ℕ × Bool)) : Prop where
  bound : ∀ v w : List Bool, v.count true = w.count true →
    ∀ x ∈ W v w, x.1 + 1 < v.length + w.count false
  nil_left : ∀ n : ℕ, evalWord (σNat n) (W [] (List.replicate n false)) = 1
  nil_right : ∀ m : ℕ, evalWord (σNat m) (W (List.replicate m false) []) = 1
  tt : ∀ v w : List Bool, v.count true = w.count true →
    evalWord (σNat (v.length + w.count false + 1)) (W (v ++ [true]) (w ++ [true])) =
      evalWord (σNat (v.length + w.count false + 1)) (shiftWord 1 (W v w))
  ft : ∀ v w : List Bool, v.count true = (true :: w).count true →
    evalWord (σNat (v.length + w.count false + 1)) (W (v ++ [false]) (w ++ [true])) =
      evalWord (σNat (v.length + w.count false + 1))
        (shiftWord 1 (W v (true :: w)) ++ risingNat 0 (v.count true) true)
  tf : ∀ v w : List Bool, (true :: v).count true = w.count true →
    ∃ g₁ g₂ Y : List (ℕ × Bool),
      (∀ x ∈ g₁, w.count true ≤ x.1) ∧ (∀ x ∈ g₂, w.count true ≤ x.1) ∧
      (∀ x ∈ Y, x.1 + 1 < v.length + 1 + w.count false) ∧
      evalWord (σNat (v.length + 1 + w.count false + 1)) (W (v ++ [true]) (w ++ [false])) =
        evalWord (σNat (v.length + 1 + w.count false + 1))
          (g₁ ++ (fallingNat 0 (w.count true) true ++ shiftWord 1 Y) ++ inv g₁) ∧
      evalWord (σNat (v.length + 1 + w.count false)) Y =
        evalWord (σNat (v.length + 1 + w.count false)) (g₂ ++ W (true :: v) w ++ inv g₂)
  ff : ∀ v w : List Bool, v.count true = w.count true → v.count true ≠ 0 →
    ∃ g a b A B D : List (ℕ × Bool),
      (∀ x ∈ g, v.count true + 1 ≤ x.1) ∧ (∀ x ∈ D, v.count true ≤ x.1) ∧
      (∀ x ∈ a, x.1 + 1 < v.length + 1 + w.count false) ∧
      (∀ x ∈ b, x.1 + 1 < v.length + 1 + w.count false) ∧
      (∀ x ∈ A, x.1 + 1 < v.length + 1 + w.count false) ∧
      (∀ x ∈ B, x.1 + 1 < v.length + 1 + w.count false) ∧
      evalWord (σNat (v.length + 1 + w.count false + 1)) (W (v ++ [false]) (w ++ [false])) =
        evalWord (σNat (v.length + 1 + w.count false + 1))
          (g ++ (a ++ [(v.length + 1 + w.count false - 1, true)] ++ b) ++ inv g ++
            fallingNat 0 (v.count true) true ++ risingNat 0 (v.count true) true) ∧
      evalWord (σNat (v.length + 1 + w.count false)) (a ++ b) =
        evalWord (σNat (v.length + 1 + w.count false)) (W (true :: v) (true :: w)) ∧
      evalWord (σNat (v.length + 1 + w.count false + 1)) (W (false :: v) (false :: w)) =
        evalWord (σNat (v.length + 1 + w.count false + 1))
          (A ++ [(v.length + 1 + w.count false - 1, true)] ++ B) ∧
      evalWord (σNat (v.length + 1 + w.count false)) (A ++ B) =
        evalWord (σNat (v.length + 1 + w.count false)) (D ++ (a ++ b) ++ inv D)
  zeros : ∀ m n : ℕ, ∃ a b g : List (ℕ × Bool),
    (∀ x ∈ a, x.1 + 1 < m + 1 + n) ∧ (∀ x ∈ b, x.1 + 1 < m + 1 + n) ∧
    evalWord (σNat (m + 1 + n + 1))
        (W (List.replicate (m + 1) false) (List.replicate (n + 1) false)) =
      evalWord (σNat (m + 1 + n + 1)) (a ++ [(m + 1 + n - 1, true)] ++ b) ∧
    evalWord (σNat (m + 1 + n)) (a ++ b) =
      evalWord (σNat (m + 1 + n))
        (g ++ W (true :: List.replicate m false) (true :: List.replicate n false) ++ inv g)

end Symmetrizer

namespace KFamily

variable (fam : KFamily k) (W : List Bool → List Bool → List (ℕ × Bool))

/-- The complex `C(v, w)` of Hogancamp and Mellit of a pair of binary sequences, for a family of
braid words `W`: the complex of Rouquier of the word `W v w` on `v.length + w.count false`
strands, tensored with the normalised symmetrizer on the first `v.count true` strands, in the
normalisation of Hogancamp and Mellit. -/
def hmPair (v w : List Bool) : BimoduleComplex k (v.length + w.count false) :=
  fam.hmComplex (v.count true) (v.length + w.count false) (W v w)

variable {fam W}

/-- The complex of a pair is `fam.hmComplex l N (W v w)` for the number `l` of ones of `v` and
the number `N` of strands of the pair, however these numbers are written. -/
theorem sim_hmPair_of_eq {v w : List Bool} {l N : ℕ} (hl : v.count true = l)
    (hN : v.length + w.count false = N) :
    HHH.Sim (fam.hmPair W v w) (fam.hmComplex l N (W v w)) := by
  subst hl hN
  exact HHH.Sim.refl _

/-- The complex of `(v1, w1)` has the homology of the complex of the word of `(v, w)` on the
strands after the first, with the block on one more strand. -/
theorem sim_hmPair_append_true_append_true (ids : HMWordIdentities W) (v w : List Bool)
    (h : v.count true = w.count true) :
    HHH.Sim (fam.hmPair W (v ++ [true]) (w ++ [true]))
      (fam.hmComplex (v.count true + 1) (v.length + w.count false + 1)
        (shiftWord 1 (W v w))) := by
  have e1 : (v ++ [true]).length + (w ++ [true]).count false = v.length + w.count false + 1 := by
    simp; omega
  have e2 : (v ++ [true]).count true = v.count true + 1 := by simp
  exact (sim_hmPair_of_eq e2 e1).trans (fam.sim_hmComplex_of_evalWord_eq _ _ (ids.tt v w h))

/-- **The rule of Hogancamp and Mellit for `(v1, w1)`** (Lemma 3.6), for sequences with
`l ≥ 1` ones: if the homology of `C(v, w)` is free and even, so is that of `C(v1, w1)`, and its
Poincaré series is `t ^ l + a` times that of `C(v, w)`. -/
theorem isEvenFree_hmPair_append_true_append_true (mv : fam.HMMoves) (ids : HMWordIdentities W)
    (v w : List Bool) (h : v.count true = w.count true) (h0 : v.count true ≠ 0)
    (hE : HHH.IsEvenFree (fam.hmPair W v w)) :
    HHH.IsEvenFree (fam.hmPair W (v ++ [true]) (w ++ [true])) ∧
      ∀ i j b : ℤ,
        Module.finrank k (HHH (fam.hmPair W (v ++ [true]) (w ++ [true])) i j b) =
          Module.finrank k (HHH (fam.hmPair W v w) (i + 2 * v.count true) j
              (b - 2 * v.count true)) +
            Module.finrank k (HHH (fam.hmPair W v w) (i + 2) (j - 1) b) := by
  have s := sim_hmPair_append_true_append_true (fam := fam) ids v w h
  obtain ⟨hE', hr⟩ := mv.shift (v.count true) (v.length + w.count false)
    (Nat.one_le_iff_ne_zero.2 h0) (le_trans List.count_le_length (Nat.le_add_right _ _)) (W v w)
    (ids.bound v w h) hE
  exact ⟨s.isEvenFree hE', fun i j b => by rw [s.finrank_eq, hr]; rfl⟩

/-- **The rule of Hogancamp and Mellit for `(v1, w1)`, for sequences of zeroes**: if the
homology of `C(v, w)` is free, even and bounded below in the internal degree, so is that of
`C(v1, w1)`, and its Poincaré series is `(1 + a) / (1 - q)` times that of `C(v, w)`: the ranks
satisfy the recursion of a new free strand. -/
theorem isEvenFree_hmPair_append_true_append_true_of_count_eq_zero [Nontrivial k]
    (mv : fam.HMMoves) (ids : HMWordIdentities W) (v w : List Bool) (hv : v.count true = 0)
    (hw : w.count true = 0) (hE : HHH.IsEvenFree (fam.hmPair W v w))
    (hb : ∀ j b : ℤ, ∃ i₀ : ℤ, ∀ i : ℤ, i < i₀ →
      Module.finrank k (HHH (fam.hmPair W v w) i j b) = 0) :
    HHH.IsEvenFree (fam.hmPair W (v ++ [true]) (w ++ [true])) ∧
      (∀ i j b : ℤ,
        Module.finrank k (HHH (fam.hmPair W (v ++ [true]) (w ++ [true])) i j b) =
          Module.finrank k (HHH (fam.hmPair W (v ++ [true]) (w ++ [true])) (i - 2) j b) +
            Module.finrank k (HHH (fam.hmPair W v w) i j b) +
              Module.finrank k (HHH (fam.hmPair W v w) (i + 2) (j - 1) b)) ∧
      ∀ j b : ℤ, ∃ i₀ : ℤ, ∀ i : ℤ, i < i₀ →
        Module.finrank k (HHH (fam.hmPair W (v ++ [true]) (w ++ [true])) i j b) = 0 := by
  have s0 : HHH.Sim (fam.hmPair W v w) (fam.hmComplex 0 (v.length + w.count false) (W v w)) :=
    sim_hmPair_of_eq hv rfl
  have s : HHH.Sim (fam.hmPair W (v ++ [true]) (w ++ [true]))
      (fam.hmComplex 0 (v.length + w.count false + 1) (shiftWord 1 (W v w))) := by
    have := sim_hmPair_append_true_append_true (fam := fam) ids v w (hv.trans hw.symm)
    rw [hv] at this
    exact this.trans (mv.one _ (Nat.succ_le_succ (Nat.zero_le _)) _)
  obtain ⟨hE', hb', hr⟩ := mv.strand (v.length + w.count false) (W v w)
    (ids.bound v w (hv.trans hw.symm))
    (s0.symm.isEvenFree hE) fun j b => by
      obtain ⟨i₀, hi₀⟩ := hb j b
      refine ⟨i₀, fun i hi => ?_⟩
      have h1 := hE i j b
      have := h1.1
      have := h1.2.1
      exact (s0.symm i j b).some.toEquiv.subsingleton_congr.2
        ((Module.finrank_eq_zero_iff_of_free k _).1 (hi₀ i hi))
  refine ⟨s.isEvenFree hE', fun i j b => ?_, fun j b => ?_⟩
  · rw [s.finrank_eq, s.finrank_eq, s0.finrank_eq, s0.finrank_eq, hr]
  · obtain ⟨i₀, hi₀⟩ := hb' j b
    refine ⟨i₀, fun i hi => ?_⟩
    have := hi₀ i hi
    rw [s.finrank_eq]
    exact Module.finrank_zero_of_subsingleton

/-- **The rule of Hogancamp and Mellit for `(v0, w1)`** (Lemma 3.7): the complexes `C(v0, w1)`
and `C(v, 1w)` have the same homology. -/
theorem sim_hmPair_append_false_append_true (mv : fam.HMMoves) (ids : HMWordIdentities W)
    (v w : List Bool) (h : v.count true = (true :: w).count true) :
    HHH.Sim (fam.hmPair W (v ++ [false]) (w ++ [true])) (fam.hmPair W v (true :: w)) := by
  have e1 : (v ++ [false]).length + (w ++ [true]).count false = v.length + w.count false + 1 := by
    simp; omega
  have e2 : (v ++ [false]).count true = v.count true := by simp
  have e3 : v.length + (true :: w).count false = v.length + w.count false := by simp
  have hl : 1 ≤ v.count true := by rw [h]; simp
  have hb : ∀ x ∈ W v (true :: w), x.1 + 1 < v.length + w.count false := fun x hx => by
    have := ids.bound v (true :: w) h x hx
    rwa [e3] at this
  exact (sim_hmPair_of_eq e2 e1).trans
    ((fam.sim_hmComplex_of_evalWord_eq _ _ (ids.ft v w h)).trans
      ((mv.top _ _ hl (le_trans List.count_le_length (Nat.le_add_right _ _)) _ hb).trans
        (sim_hmPair_of_eq rfl e3).symm))

/-- **The rule of Hogancamp and Mellit for `(v1, w0)`** (Lemma 3.8): the complexes `C(v1, w0)`
and `C(1v, w)` have the same homology. -/
theorem sim_hmPair_append_true_append_false (mv : fam.HMMoves) (ids : HMWordIdentities W)
    (v w : List Bool) (h : (true :: v).count true = w.count true) :
    HHH.Sim (fam.hmPair W (v ++ [true]) (w ++ [false])) (fam.hmPair W (true :: v) w) := by
  have e1 : (v ++ [true]).length + (w ++ [false]).count false =
      v.length + 1 + w.count false + 1 := by simp; omega
  have e2 : (v ++ [true]).count true = w.count true := by rw [← h]; simp
  have e3 : (true :: v).length + w.count false = v.length + 1 + w.count false := by simp
  have hl : 1 ≤ w.count true := by rw [← h]; simp
  have hN : w.count true ≤ v.length + 1 + w.count false := by
    rw [← h]
    have := List.count_le_length (a := true) (l := true :: v)
    rw [List.length_cons] at this
    omega
  obtain ⟨g₁, g₂, Y, hg₁, hg₂, hY, h1, h2⟩ := ids.tf v w h
  exact (sim_hmPair_of_eq e2 e1).trans
    ((fam.sim_hmComplex_of_evalWord_eq _ _ h1).trans
      ((mv.conj _ _ (by omega) g₁ _ fun x hx => by have := hg₁ x hx; omega).trans
        ((mv.bot _ _ hl hN Y hY).trans
          ((fam.sim_hmComplex_of_evalWord_eq _ _ h2).trans
            ((mv.conj _ _ hN g₂ _ fun x hx => by have := hg₂ x hx; omega).trans
              (sim_hmPair_of_eq h e3).symm)))))

/-- **The rule of Hogancamp and Mellit for zero sequences** (Case 0 of the induction): the
complexes `C(0^(m+1), 0^(n+1))` and `C(1 0^m, 1 0^n)` have the same homology. -/
theorem sim_hmPair_replicate_false (mv : fam.HMMoves) (ids : HMWordIdentities W) (m n : ℕ) :
    HHH.Sim (fam.hmPair W (List.replicate (m + 1) false) (List.replicate (n + 1) false))
      (fam.hmPair W (true :: List.replicate m false) (true :: List.replicate n false)) := by
  have e1 : (List.replicate (m + 1) false).length + (List.replicate (n + 1) false).count false =
      m + 1 + n + 1 := by simp; omega
  have e2 : (List.replicate (m + 1) false).count true = 0 := List.count_eq_zero.2 (by simp)
  have e3 : (true :: List.replicate m false).length +
      (true :: List.replicate n false).count false = m + 1 + n := by simp
  have e4 : (true :: List.replicate m false).count true = 1 := by
    rw [List.count_cons_self, List.count_eq_zero.2 (by simp)]
  obtain ⟨a, b, g, ha, hb, h1, h2⟩ := ids.zeros m n
  exact (sim_hmPair_of_eq e2 e1).trans
    ((fam.sim_hmComplex_of_evalWord_eq _ _ h1).trans
      ((mv.free 0 _ (Nat.zero_le _) (by omega) a b ha hb).trans
        ((fam.sim_hmComplex_of_evalWord_eq _ _ h2).trans
          ((mv.conj 0 _ (Nat.zero_le _) g _ fun x _ => by omega).trans
            ((mv.one _ (by omega) _).symm.trans (sim_hmPair_of_eq e4 e3).symm)))))

/-- **The rule of Hogancamp and Mellit for `(v0, w0)`** (Lemma 3.9), for sequences with
`l ≥ 1` ones: if the homologies of `C(1v, 1w)` and of `C(0v, 0w)` are free and even, so is that
of `C(v0, w0)`, and its Poincaré series is `t ^ (-l)` times that of `C(1v, 1w)` plus
`q t ^ (-l)` times that of `C(0v, 0w)`. -/
theorem isEvenFree_hmPair_append_false_append_false (mv : fam.HMMoves)
    (ids : HMWordIdentities W) (v w : List Bool) (h : v.count true = w.count true)
    (h0 : v.count true ≠ 0) (h1 : HHH.IsEvenFree (fam.hmPair W (true :: v) (true :: w)))
    (h2 : HHH.IsEvenFree (fam.hmPair W (false :: v) (false :: w))) :
    HHH.IsEvenFree (fam.hmPair W (v ++ [false]) (w ++ [false])) ∧
      ∀ i j b : ℤ,
        Module.finrank k (HHH (fam.hmPair W (v ++ [false]) (w ++ [false])) i j b) =
          Module.finrank k (HHH (fam.hmPair W (true :: v) (true :: w))
              (i - 2 * v.count true) j (b + 2 * v.count true)) +
            Module.finrank k (HHH (fam.hmPair W (false :: v) (false :: w))
              (i - 2 - 2 * v.count true) j (b + 2 * v.count true)) := by
  have e1 : (v ++ [false]).length + (w ++ [false]).count false =
      v.length + 1 + w.count false + 1 := by simp; omega
  have e2 : (v ++ [false]).count true = v.count true := by simp
  have e3 : (true :: v).length + (true :: w).count false = v.length + 1 + w.count false := by
    simp
  have e4 : (true :: v).count true = v.count true + 1 := by simp
  have e5 : (false :: v).length + (false :: w).count false =
      v.length + 1 + w.count false + 1 := by simp; omega
  have e6 : (false :: v).count true = v.count true := by simp
  have hl : 1 ≤ v.count true := Nat.one_le_iff_ne_zero.2 h0
  have hN : v.count true + 1 ≤ v.length + 1 + w.count false := by
    have := List.count_le_length (a := true) (l := v)
    omega
  obtain ⟨g, a, b, A, B, D, hg, hD, ha, hb, hA, hB, i1, i2, i3, i4⟩ := ids.ff v w h h0
  -- the complex with the block on `l + 1` strands
  have s1 : HHH.Sim (fam.hmComplex (v.count true + 1) (v.length + 1 + w.count false + 1)
        (g ++ (a ++ [(v.length + 1 + w.count false - 1, true)] ++ b) ++ inv g))
      (fam.hmPair W (true :: v) (true :: w)) :=
    (mv.conj _ _ (by omega) g _ fun x hx => by have := hg x hx; omega).trans
      ((mv.free _ _ hN (by omega) a b ha hb).trans
        ((fam.sim_hmComplex_of_evalWord_eq _ _ i2).trans (sim_hmPair_of_eq e4 e3).symm))
  -- the complex with the block on `l` strands
  have s2 : HHH.Sim (fam.hmComplex (v.count true) (v.length + 1 + w.count false + 1)
        (g ++ (a ++ [(v.length + 1 + w.count false - 1, true)] ++ b) ++ inv g))
      (fam.hmPair W (false :: v) (false :: w)) :=
    (mv.conj _ _ (by omega) g _ fun x hx => by have := hg x hx; omega).trans
      ((mv.free _ _ (by omega) (by omega) a b ha hb).trans
        ((mv.conj _ _ (by omega) D _ fun x hx => by have := hD x hx; omega).symm.trans
          ((fam.sim_hmComplex_of_evalWord_eq _ _ i4).symm.trans
            ((mv.free _ _ (by omega) (by omega) A B hA hB).symm.trans
              ((fam.sim_hmComplex_of_evalWord_eq _ _ i3).symm.trans
                (sim_hmPair_of_eq e6 e5).symm)))))
  obtain ⟨hE, hr⟩ := mv.grow (v.count true) (v.length + 1 + w.count false + 1) hl (by omega)
    (g ++ (a ++ [(v.length + 1 + w.count false - 1, true)] ++ b) ++ inv g) (s2.isEvenFree h2)
    (s1.isEvenFree h1)
  have s0 : HHH.Sim (fam.hmPair W (v ++ [false]) (w ++ [false]))
      (fam.hmComplex (v.count true) (v.length + 1 + w.count false + 1)
        (g ++ (a ++ [(v.length + 1 + w.count false - 1, true)] ++ b) ++ inv g ++
          fallingNat 0 (v.count true) true ++ risingNat 0 (v.count true) true)) :=
    (sim_hmPair_of_eq e2 e1).trans (fam.sim_hmComplex_of_evalWord_eq _ _ i1)
  refine ⟨s0.isEvenFree hE, fun i j b => ?_⟩
  rw [s0.finrank_eq, hr, s1.finrank_eq, s2.finrank_eq]
  have e7 : i - 2 * (v.count true : ℤ) - 2 = i - 2 - 2 * (v.count true : ℤ) := by ring
  rw [e7]

end KFamily

end Soergel
