import Canon.Other.Proofs.DiagramAlgebra.CategorifiedQuantumGroup.Rotation

/-!
# The KLR relations on two downward strands

Rotating the relations of two upward strands by half a turn gives those of two downward strands:
the double crossing is `(t i j * t j i)⁻¹ Q i j` of the dots, and dots slide through a crossing of
equal labels with the opposite sign.

## Main statements

* `Canon.CategorifiedQuantumGroup.crossDown_square`
* `Canon.CategorifiedQuantumGroup.crossDown_nilHecke`
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k} {lam : X}

namespace CategorifiedQuantumGroup

open Generator SignedIndex TwoPresentation
open GradedTwoQuiver hiding degree source target

/-- A crossing of upward strands rotates to a multiple of the downward crossing. -/
lemma rotate_crossUp (i j : I) :
    (presentation R P).Congr lam [neg i, neg j] [neg j, neg i]
      (rotate k R [pos i, pos j] [pos j, pos i] ((quiver R).slice k [] (crossUp i j) []))
      ((P.t j i : k) • (quiver R).slice k [] (crossDown i j) []) := by
  refine (Congr.of_eq ?_).trans
    (congr_of_localRelation (LocalRelation.crossCyclicRight (R := R) (P := P) lam i j))
  simp [rotate_apply, nestedCup, nestedCap, whisker_slice, mul_assoc]

/-- A dot on an upward strand rotates to the dot on the downward strand. -/
lemma rotate_dot (i : I) :
    (presentation R P).Congr lam [neg i] [neg i]
      (rotate k R [pos i] [pos i] (dotAt k R [] (pos i) [])) (dotAt k R [] (neg i) []) := by
  refine (Congr.of_eq ?_).trans
    (congr_of_localRelation (LocalRelation.dotCyclicRight (R := R) (P := P) lam i))
  simp [rotate_apply, nestedCup, nestedCap, whisker_slice, dotAt, mul_assoc]

/-- The left one of two dots rotates to the right one. -/
lemma rotate_dot_left (i j : I) :
    (presentation R P).Congr lam [neg j, neg i] [neg j, neg i]
      (rotate k R [pos i, pos j] [pos i, pos j] (dotAt k R [] (pos i) [pos j]))
      (dotAt k R [neg j] (neg i) []) := by
  have h₁ := rotate_whisker_right (R := R) (P := P) (lam := lam) (k := k) [pos j]
    (slice_mem_diagrams_of_eq (x := [pos i]) (y := [pos i]) [] (dot (pos i)) [] rfl rfl)
  have h₂ := (rotate_dot (R := R) (P := P) (k := k) (lam := lam + R.seqWeight []) i).whisker
    [neg j] []
  simpa [whisker_slice, dotAt] using h₁.trans (by simpa [dotAt, whisker_slice] using h₂)

/-- The right one of two dots rotates to the left one. -/
lemma rotate_dot_right (i j : I) :
    (presentation R P).Congr lam [neg j, neg i] [neg j, neg i]
      (rotate k R [pos i, pos j] [pos i, pos j] (dotAt k R [pos i] (pos j) []))
      (dotAt k R [] (neg j) [neg i]) := by
  have h₁ := rotate_whisker_left (R := R) (P := P) (lam := lam) (k := k) [pos i]
    (slice_mem_diagrams_of_eq (x := [pos j]) (y := [pos j]) [] (dot (pos j)) [] rfl rfl)
  have h₂ := (rotate_dot (R := R) (P := P) (k := k) (lam := lam + R.seqWeight [neg i]) j).whisker
    [] [neg i]
  simpa [whisker_slice, dotAt] using h₁.trans (by simpa [dotAt, whisker_slice] using h₂)

/-- A power rotates to the power of the rotation. -/
lemma rotate_pow {x : SignedSequence I} {a a' : (quiver R).DiagramAlgebra k}
    (ha : a ∈ (quiver R).diagrams k x x)
    (h : (presentation R P).Congr lam (swapReverse x) (swapReverse x) (rotate k R x x a) a')
    (ha' : a' ∈ (quiver R).diagrams k (swapReverse x) (swapReverse x)) (n : ℕ) :
    (presentation R P).Congr lam (swapReverse x) (swapReverse x) (rotate k R x x (a ^ n))
      (a' ^ n) := by
  induction n with
  | zero => simpa using rotate_one lam x
  | succ n ih =>
    rw [pow_succ, pow_succ']
    refine ((rotate_mul (pow_mem_diagrams ha n) ha).symm).trans ?_
    exact (h.mul_right (rotate_mem (pow_mem_diagrams ha n))).trans (Congr.mul_left ha' ih)

/-- A monomial in the two dots rotates to the monomial with the dots exchanged. -/
lemma rotate_dot_monomial (i j : I) (n m : ℕ) :
    (presentation R P).Congr lam [neg j, neg i] [neg j, neg i]
      (rotate k R [pos i, pos j] [pos i, pos j]
        (dotAt k R [] (pos i) [pos j] ^ n * dotAt k R [pos i] (pos j) [] ^ m))
      (dotAt k R [] (neg j) [neg i] ^ m * dotAt k R [neg j] (neg i) [] ^ n) := by
  have ha : dotAt k R [] (pos i) [pos j] ∈ (quiver R).diagrams k [pos i, pos j] [pos i, pos j] :=
    slice_mem_diagrams_of_eq _ _ _ rfl rfl
  have hb : dotAt k R [pos i] (pos j) [] ∈ (quiver R).diagrams k [pos i, pos j] [pos i, pos j] :=
    slice_mem_diagrams_of_eq _ _ _ rfl rfl
  have ha' : dotAt k R [neg j] (neg i) [] ∈ (quiver R).diagrams k [neg j, neg i] [neg j, neg i] :=
    slice_mem_diagrams_of_eq _ _ _ rfl rfl
  have hb' : dotAt k R [] (neg j) [neg i] ∈ (quiver R).diagrams k [neg j, neg i] [neg j, neg i] :=
    slice_mem_diagrams_of_eq _ _ _ rfl rfl
  refine ((rotate_mul (pow_mem_diagrams ha n) (pow_mem_diagrams hb m)).symm).trans ?_
  exact ((rotate_pow hb (rotate_dot_right i j) hb' m).mul_right
      (rotate_mem (pow_mem_diagrams ha n))).trans
    (Congr.mul_left (pow_mem_diagrams hb' m) (rotate_pow ha (rotate_dot_left i j) ha' n))

/-- A polynomial in the two dots rotates to the polynomial with the variables exchanged. -/
lemma rotate_evalPair (p : MvPolynomial (Fin 2) k) (i j : I) :
    (presentation R P).Congr lam [neg j, neg i] [neg j, neg i]
      (rotate k R [pos i, pos j] [pos i, pos j]
        (KLR.evalPair p (dotAt k R [] (pos i) [pos j]) (dotAt k R [pos i] (pos j) [])))
      (KLR.evalPair (MvPolynomial.rename (Equiv.swap 0 1) p) (dotAt k R [] (neg j) [neg i])
        (dotAt k R [neg j] (neg i) [])) := by
  classical
  rw [KLR.evalPair, KLR.evalPair,
    MvPolynomial.support_rename_of_injective (Equiv.injective _),
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective (Equiv.injective _) h, map_sum]
  show _ - _ ∈ _
  rw [← Finset.sum_sub_distrib]
  refine sum_mem fun m _ => ?_
  have e (s : Fin 2) : Finsupp.mapDomain (Equiv.swap 0 1) m s = m (Equiv.swap 0 1 s) := by
    conv_lhs => rw [← Equiv.swap_apply_self 0 1 s]
    exact Finsupp.mapDomain_apply (Equiv.injective _) _ _
  rw [MvPolynomial.coeff_rename_mapDomain _ (Equiv.injective _), map_smul, ← smul_sub, e, e,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  exact Submodule.smul_mem _ _ (rotate_dot_monomial i j _ _)

/-- Two downward strands carry the double crossing relation of the parameters
`(t i j * t j i)⁻¹ Q i j`. -/
theorem crossDown_square (i j : I) :
    (presentation R P).Congr lam [neg i, neg j] [neg i, neg j]
      (((P.t i j : k) * P.t j i) •
        ((quiver R).slice k [] (crossDown i j) [] * (quiver R).slice k [] (crossDown j i) []))
      (KLR.evalPair (P.Q i j) (dotAt k R [] (neg i) [neg j]) (dotAt k R [neg i] (neg j) [])) := by
  have hij : (quiver R).slice k [] (crossUp i j) [] ∈
      (quiver R).diagrams k [pos i, pos j] [pos j, pos i] :=
    slice_mem_diagrams_of_eq _ _ _ rfl rfl
  have hji : (quiver R).slice k [] (crossUp j i) [] ∈
      (quiver R).diagrams k [pos j, pos i] [pos i, pos j] :=
    slice_mem_diagrams_of_eq _ _ _ rfl rfl
  have hd : (P.t j i : k) • (quiver R).slice k [] (crossDown i j) [] ∈
      (quiver R).diagrams k [neg i, neg j] [neg j, neg i] :=
    Submodule.smul_mem _ _ (slice_mem_diagrams_of_eq _ _ _ rfl rfl)
  have h₁ := rotate_crossUp (R := R) (P := P) (k := k) (lam := lam) i j
  have h₂ := rotate_crossUp (R := R) (P := P) (k := k) (lam := lam) j i
  have hrji : rotate k R [pos j, pos i] [pos i, pos j] ((quiver R).slice k [] (crossUp j i) []) ∈
      (quiver R).diagrams k [neg j, neg i] [neg i, neg j] := by
    simpa using rotate_mem hji
  have h₃ := (Congr.mul_right (S := presentation R P) h₁ hrji).trans
      (Congr.mul_left (S := presentation R P) (z := [neg i, neg j]) hd h₂)
  have h₄ := rotate_mul (P := P) (lam := lam) hji hij
  have h₅ := congr_rotate (lam := lam) (congr_of_localRelation
    (LocalRelation.crossSquare (R := R) (P := P) (lam + R.seqWeight (swapReverse [pos j, pos i]))
      j i))
  have h₆ := rotate_evalPair (R := R) (P := P) (lam := lam) (P.Q j i) j i
  rw [P.Q_swap] at h₆
  refine (Congr.of_eq ?_).trans ((h₃.symm.trans h₄).trans (h₅.trans h₆))
  rw [smul_mul_smul_comm, mul_comm (P.t j i : k)]

/-- Dots slide through a downward crossing of equal labels with the opposite sign to the upward
one. -/
theorem crossDown_nilHecke (i : I) :
    (presentation R P).Congr lam [neg i, neg i] [neg i, neg i]
      ((quiver R).slice k [] (crossDown i i) [] * dotAt k R [neg i] (neg i) [] -
        dotAt k R [] (neg i) [neg i] * (quiver R).slice k [] (crossDown i i) []) 1 := by
  have hcm : (quiver R).slice k [] (crossUp i i) [] ∈
      (quiver R).diagrams k [pos i, pos i] [pos i, pos i] :=
    slice_mem_diagrams_of_eq _ _ _ rfl rfl
  have ham : dotAt k R [] (pos i) [pos i] ∈ (quiver R).diagrams k [pos i, pos i] [pos i, pos i] :=
    slice_mem_diagrams_of_eq _ _ _ rfl rfl
  have hbm : dotAt k R [pos i] (pos i) [] ∈ (quiver R).diagrams k [pos i, pos i] [pos i, pos i] :=
    slice_mem_diagrams_of_eq _ _ _ rfl rfl
  have hdm : (quiver R).slice k [] (crossDown i i) [] ∈
      (quiver R).diagrams k [neg i, neg i] [neg i, neg i] :=
    slice_mem_diagrams_of_eq _ _ _ rfl rfl
  have hbm' : dotAt k R [] (neg i) [neg i] ∈
      (quiver R).diagrams k [neg i, neg i] [neg i, neg i] :=
    slice_mem_diagrams_of_eq _ _ _ rfl rfl
  have hd := rotate_crossUp (R := R) (P := P) (k := k) (lam := lam) i i
  rw [P.t_self, Units.val_one, one_smul] at hd
  have hl := rotate_dot_left (R := R) (P := P) (k := k) (lam := lam) i i
  have hr := rotate_dot_right (R := R) (P := P) (k := k) (lam := lam) i i
  have hram : rotate k R [pos i, pos i] [pos i, pos i] (dotAt k R [] (pos i) [pos i]) ∈
      (quiver R).diagrams k [neg i, neg i] [neg i, neg i] := by
    simpa using rotate_mem ham
  have hrcm : rotate k R [pos i, pos i] [pos i, pos i] ((quiver R).slice k [] (crossUp i i) []) ∈
      (quiver R).diagrams k [neg i, neg i] [neg i, neg i] := by
    simpa using rotate_mem hcm
  have h₁ := (Congr.mul_right (S := presentation R P) hd hram).trans
      (Congr.mul_left (S := presentation R P) (z := [neg i, neg i]) hdm hl)
  have h₁' := rotate_mul (P := P) (lam := lam) ham hcm
  have h₂ := (Congr.mul_right (S := presentation R P) hr hrcm).trans
      (Congr.mul_left (S := presentation R P) (z := [neg i, neg i]) hbm' hd)
  have h₂' := rotate_mul (P := P) (lam := lam) hcm hbm
  have h₃ := congr_rotate (lam := lam) (congr_of_localRelation
    (LocalRelation.nilHeckeLeft (R := R) (P := P)
      (lam + R.seqWeight (swapReverse [pos i, pos i])) i))
  rw [map_sub] at h₃
  exact (((h₁.symm.trans h₁').sub (h₂.symm.trans h₂')).trans h₃).trans
    (rotate_one lam [pos i, pos i])

end CategorifiedQuantumGroup

end Canon
