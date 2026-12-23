import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Moves.TripleCrossing

/-!
# Circles and the figure eight

Fake bubbles are polynomials in circles of the other orientation. Evaluating a dotted figure eight
by its two curls gives the infinite Grassmannian relation, from which the circles of the
orientation that has enough of them generate the others.

## Main results

* `Canon.CategorifiedQuantumGroup.figureEight_congr`: the two evaluations agree.
* `Canon.CategorifiedQuantumGroup.counterclockwiseCircle_mem_orientedSpan`,
  `clockwiseCircle_mem_orientedSpan`: one orientation generates the other.
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k}

namespace CategorifiedQuantumGroup

open SignedIndex TwoPresentation Generator
open GradedTwoQuiver hiding degree source target

variable {lam : X} {a b : (quiver R).DiagramAlgebra k}

lemma relations_mul_mem {x y z : SignedSequence I}
    (ha : a ∈ (presentation R P).relations lam x y) (hb : b ∈ (quiver R).diagrams k y z) :
    a * b ∈ (presentation R P).relations lam x z :=
  mul_mem_relations_right ha hb

lemma Congr.sum_congr {x y : SignedSequence I} {ι : Type*} {t : Finset ι}
    {f g : ι → (quiver R).DiagramAlgebra k}
    (h : ∀ n ∈ t, (presentation R P).Congr lam x y (f n) (g n)) :
    (presentation R P).Congr lam x y (∑ n ∈ t, f n) (∑ n ∈ t, g n) := by
  show _ - _ ∈ _
  rw [← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ h

lemma Congr.const_smul {x y : SignedSequence I} (c : k)
    (h : (presentation R P).Congr lam x y a b) :
    (presentation R P).Congr lam x y (c • a) (c • b) := by
  show _ - _ ∈ _
  rw [← smul_sub]
  exact Submodule.smul_mem _ c h

variable (R P) in
/-- The combinations of products of the given closed diagrams, modulo the relations. -/
def orientedSpan (lam : X) (f : ℕ → (quiver R).DiagramAlgebra k) :
    Submodule k ((quiver R).DiagramAlgebra k) :=
  (Algebra.adjoin k (Set.range f)).toSubmodule ⊔ (presentation R P).relations lam [] []

variable {f : ℕ → (quiver R).DiagramAlgebra k}

lemma adjoin_le_diagrams (hf : ∀ m, f m ∈ (quiver R).diagrams k [] [])
    (ha : a ∈ Algebra.adjoin k (Set.range f)) : a ∈ (quiver R).diagrams k [] [] := by
  induction ha using Algebra.adjoin_induction with
  | mem e he => obtain ⟨m, rfl⟩ := he; exact hf m
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (one_mem_diagrams [])
  | add e e' _ _ he he' => exact add_mem he he'
  | mul e e' _ _ he he' => exact mul_mem_diagrams he he'

lemma mem_orientedSpan_of_adjoin (ha : a ∈ Algebra.adjoin k (Set.range f)) :
    a ∈ orientedSpan R P lam f :=
  Submodule.mem_sup_left ha

lemma generator_mem_orientedSpan (m : ℕ) : f m ∈ orientedSpan R P lam f :=
  mem_orientedSpan_of_adjoin (Algebra.subset_adjoin ⟨m, rfl⟩)

lemma algebraMap_mem_orientedSpan (c : k) : algebraMap k _ c ∈ orientedSpan R P lam f :=
  mem_orientedSpan_of_adjoin (Subalgebra.algebraMap_mem _ c)

lemma relations_le_orientedSpan :
    (presentation R P).relations lam [] [] ≤ orientedSpan R P lam f :=
  le_sup_right

lemma mem_orientedSpan_of_congr (ha : a ∈ orientedSpan R P lam f)
    (h : (presentation R P).Congr lam [] [] b a) : b ∈ orientedSpan R P lam f := by
  simpa using add_mem (relations_le_orientedSpan (f := f) h) ha

lemma orientedSpan_le_diagrams (hf : ∀ m, f m ∈ (quiver R).diagrams k [] []) :
    orientedSpan R P lam f ≤ (quiver R).diagrams k [] [] :=
  sup_le (fun _ h => adjoin_le_diagrams hf h) (relations_le_diagrams lam [] [])

lemma mul_mem_orientedSpan (hf : ∀ m, f m ∈ (quiver R).diagrams k [] [])
    (ha : a ∈ orientedSpan R P lam f) (hb : b ∈ orientedSpan R P lam f) :
    a * b ∈ orientedSpan R P lam f := by
  have hb' := orientedSpan_le_diagrams hf hb
  obtain ⟨a₁, ha₁, r, hr, rfl⟩ := Submodule.mem_sup.1 ha
  obtain ⟨b₁, hb₁, r', hr', rfl⟩ := Submodule.mem_sup.1 hb
  rw [add_mul, mul_add]
  exact add_mem (add_mem (mem_orientedSpan_of_adjoin (mul_mem ha₁ hb₁))
    (relations_le_orientedSpan (mul_mem_relations_left (adjoin_le_diagrams hf ha₁) hr')))
    (relations_le_orientedSpan (relations_mul_mem hr hb'))

/-- A fake clockwise bubble is a polynomial in counterclockwise circles. -/
lemma fakeClockwiseBubble_mem_adjoin (i : I) (w : X) (j : ℕ) :
    fakeClockwiseBubble k R i w j ∈
      Algebra.adjoin k (Set.range (counterclockwiseCircle k R i)) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero =>
      rw [fakeClockwiseBubble]
      exact one_mem _
    | succ j =>
      rw [fakeClockwiseBubble]
      exact neg_mem (sum_mem fun (l : Fin (j + 1)) _ =>
        mul_mem (ih l l.2) (Algebra.subset_adjoin ⟨_, rfl⟩))

/-- A fake counterclockwise bubble is a polynomial in clockwise circles. -/
lemma fakeCounterclockwiseBubble_mem_adjoin (i : I) (w : X) (j : ℕ) :
    fakeCounterclockwiseBubble k R i w j ∈
      Algebra.adjoin k (Set.range (clockwiseCircle k R i)) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero =>
      rw [fakeCounterclockwiseBubble]
      exact one_mem _
    | succ j =>
      rw [fakeCounterclockwiseBubble]
      exact neg_mem (sum_mem fun (l : Fin (j + 1)) _ =>
        mul_mem (ih l l.2) (Algebra.subset_adjoin ⟨_, rfl⟩))

/-- The clockwise bubbles of a curl are fake. -/
lemma clockwiseBubble_mem_adjoin {i : I} {w : X} {j : ℕ} (h : R.coroot i w - 1 + j < 0) :
    clockwiseBubble k R i w j ∈ Algebra.adjoin k (Set.range (counterclockwiseCircle k R i)) := by
  rw [clockwiseBubble, if_neg (by omega)]
  exact fakeClockwiseBubble_mem_adjoin i w j

/-- The counterclockwise bubbles of a curl are fake. -/
lemma counterclockwiseBubble_mem_adjoin {i : I} {w : X} {j : ℕ}
    (h : -R.coroot i w - 1 + j < 0) :
    counterclockwiseBubble k R i w j ∈ Algebra.adjoin k (Set.range (clockwiseCircle k R i)) := by
  rw [counterclockwiseBubble, if_neg (by omega)]
  exact fakeCounterclockwiseBubble_mem_adjoin i w j

/-- A clockwise circle of negative degree is zero and one of degree zero a scalar. -/
lemma clockwiseCircle_mem_orientedSpan_of_le {i : I} {m : ℕ}
    (h : (m : ℤ) ≤ R.coroot i lam - 1) : clockwiseCircle k R i m ∈ orientedSpan R P lam f := by
  rcases h.lt_or_eq with h | h
  · refine relations_le_orientedSpan ?_
    simpa [TwoPresentation.Congr] using
      congr_of_localRelation (LocalRelation.clockwiseNegative (R := R) (P := P) lam i m h)
  · refine mem_orientedSpan_of_congr (algebraMap_mem_orientedSpan (1 : k)) ?_
    have h' := congr_of_localRelation
      (LocalRelation.clockwiseDegreeZero (R := R) (P := P) lam i (by omega))
    rwa [show (R.coroot i lam - 1).toNat = m by omega] at h'

/-- A counterclockwise circle of negative degree is zero and one of degree zero a scalar. -/
lemma counterclockwiseCircle_mem_orientedSpan_of_le {i : I} {m : ℕ}
    (h : (m : ℤ) ≤ -R.coroot i lam - 1) :
    counterclockwiseCircle k R i m ∈ orientedSpan R P lam f := by
  rcases h.lt_or_eq with h | h
  · refine relations_le_orientedSpan ?_
    simpa [TwoPresentation.Congr] using
      congr_of_localRelation (LocalRelation.counterclockwiseNegative (R := R) (P := P) lam i m h)
  · refine mem_orientedSpan_of_congr
      (algebraMap_mem_orientedSpan (1 : k)) ?_
    have h' := congr_of_localRelation
      (LocalRelation.counterclockwiseDegreeZero (R := R) (P := P) lam i (by omega))
    rwa [show (-R.coroot i lam - 1).toNat = m by omega] at h'

/-! ### The figure eight -/

variable (k R) in
/-- A figure eight: the curl of `E_i` closed on its left, with `m` dots above the curl. -/
def figureEight (i : I) (m : ℕ) : (quiver R).DiagramAlgebra k :=
  (quiver R).slice k [] (cup (neg i)) [] *
    (quiver R).whisker k [neg i] []
      ((quiver R).slice k [pos i] (cup (pos i)) [] *
        (quiver R).slice k [] (crossUp i i) [neg i] *
        (quiver R).slice k [pos i] (cap (pos i)) []) *
    dotAt k R [neg i] (pos i) [] ^ m * (quiver R).slice k [] (cap (neg i)) []

lemma pow_dotAt_mem_diagrams (u : SignedSequence I) (s : SignedIndex I) (v : SignedSequence I)
    (m : ℕ) : dotAt k R u s v ^ m ∈ (quiver R).diagrams k (u ++ [s] ++ v) (u ++ [s] ++ v) := by
  induction m with
  | zero => simpa using one_mem_diagrams (u ++ [s] ++ v)
  | succ m ih =>
    rw [pow_succ]
    exact mul_mem_diagrams ih (generator_mem_diagrams u (dot s) v)

variable (R P) in
/-- The figure eight through its right curl. -/
lemma figureEight_congr_right (lam : X) (i : I) (m : ℕ) :
    (presentation R P).Congr lam [] [] (figureEight k R i m)
      (-∑ e ∈ Finset.range (1 - R.coroot i lam).toNat, counterclockwiseCircle k R i (m + e) *
        clockwiseBubble k R i lam ((-R.coroot i lam).toNat - e)) := by
  set n₁ := (1 - R.coroot i lam).toNat
  set n₂ := (-R.coroot i lam).toNat
  set U := (quiver R).slice k [] (cup (neg i)) [] with hU
  set d := dotAt k R [neg i] (pos i) [] with hd
  set K := (quiver R).slice k [] (cap (neg i)) [] with hK
  have mU : U ∈ (quiver R).diagrams k [] [neg i, pos i] :=
    generator_mem_diagrams [] (cup (neg i)) []
  have mK : K ∈ (quiver R).diagrams k [neg i, pos i] [] :=
    generator_mem_diagrams [] (cap (neg i)) []
  have md : ∀ e, d ^ e ∈ (quiver R).diagrams k [neg i, pos i] [neg i, pos i] := fun e =>
    pow_dotAt_mem_diagrams [neg i] (pos i) [] e
  have hcurl : (presentation R P).Congr lam [neg i, pos i] [neg i, pos i]
      ((quiver R).whisker k [neg i] []
        ((quiver R).slice k [pos i] (cup (pos i)) [] *
          (quiver R).slice k [] (crossUp i i) [neg i] *
          (quiver R).slice k [pos i] (cap (pos i)) []))
      (-∑ e ∈ Finset.range n₁, d ^ e *
        (quiver R).whisker k [neg i, pos i] [] (clockwiseBubble k R i lam (n₂ - e))) := by
    have h : (presentation R P).Congr (lam + R.seqWeight []) [pos i] [pos i] _ _ :=
      congr_of_localRelation (LocalRelation.curlRight (R := R) (P := P) (lam + R.seqWeight []) i)
    simpa [hd, n₁, n₂, map_sum, whisker_whisker, whisker_slice, dotAt] using
      h.whisker [neg i] []
  have e₀ : figureEight k R i m = U * (quiver R).whisker k [neg i] []
      ((quiver R).slice k [pos i] (cup (pos i)) [] *
        (quiver R).slice k [] (crossUp i i) [neg i] *
        (quiver R).slice k [pos i] (cap (pos i)) []) * (d ^ m * K) := by
    simp [figureEight, hU, hd, hK, mul_assoc]
  rw [e₀]
  refine ((Congr.mul_left (S := presentation R P) mU hcurl).mul_right
    (mul_mem_diagrams (md m) mK)).trans ?_
  rw [mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
  refine (Congr.refl (0 : (quiver R).DiagramAlgebra k)).sub (Congr.sum_congr fun e _ => ?_)
    |> fun h => by simpa using h
  have hb : clockwiseBubble k R i lam (n₂ - e) ∈ (quiver R).diagrams k [] [] :=
    homogeneousDiagrams_le _ _ _ _ (clockwiseBubble_mem i lam _)
  have hs : (presentation R P).Congr lam [neg i, pos i] []
      ((quiver R).whisker k [neg i, pos i] [] (clockwiseBubble k R i lam (n₂ - e)) * (d ^ m * K))
      (d ^ m * K * clockwiseBubble k R i lam (n₂ - e)) := by
    have h₀ : d ^ m * K ∈ (quiver R).diagrams k [neg i, pos i] [] := mul_mem_diagrams (md m) mK
    simpa using (slide_strands (R := R) (P := P) (lam := lam) (u := []) (m := []) (v := []) h₀
        hb).symm
  refine (Congr.of_eq (by simp [mul_assoc])).trans ((Congr.mul_left (S := presentation R P)
    (mul_mem_diagrams mU (md e)) hs).trans (Congr.of_eq ?_))
  simp [hU, hd, hK, counterclockwiseCircle, dotAt, pow_add, mul_assoc]
  rw [← mul_assoc (_ ^ e), ← pow_add, ← mul_assoc (_ ^ m), ← pow_add, add_comm]

variable (R P) in
/-- A dot slides through a crossing of opposite strands of one label up to a cap and a cup. -/
lemma dot_crossEF_congr (lam : X) (i : I) :
    (presentation R P).Congr lam [pos i, neg i] [neg i, pos i]
      (dotAt k R [] (pos i) [neg i] * crossEF k R i i -
        crossEF k R i i * dotAt k R [neg i] (pos i) [])
      (-((quiver R).slice k [] (cap (pos i)) [] * (quiver R).slice k [] (cup (neg i)) [])) := by
  set U := (quiver R).slice k [] (cup (neg i)) [pos i, neg i] with hU
  set Z := (quiver R).slice k [neg i] (crossUp i i) [neg i] with hZ
  set K := (quiver R).slice k [neg i, pos i] (cap (pos i)) [] with hK
  set dr := dotAt k R [neg i, pos i] (pos i) [neg i] with hdr
  set dl := dotAt k R [neg i] (pos i) [pos i, neg i] with hdl
  have mU : U ∈ (quiver R).diagrams k [pos i, neg i] [neg i, pos i, pos i, neg i] :=
    generator_mem_diagrams [] (cup (neg i)) [pos i, neg i]
  have mZ : Z ∈ (quiver R).diagrams k [neg i, pos i, pos i, neg i]
      [neg i, pos i, pos i, neg i] := generator_mem_diagrams [neg i] (crossUp i i) [neg i]
  have mK : K ∈ (quiver R).diagrams k [neg i, pos i, pos i, neg i] [neg i, pos i] :=
    generator_mem_diagrams [neg i, pos i] (cap (pos i)) []
  have h₁ : (presentation R P).Congr lam [pos i, neg i] [neg i, pos i, pos i, neg i]
      (dotAt k R [] (pos i) [neg i] * U) (U * dr) := by
    simpa [hU, hdr, dotAt, Generator.source, Generator.target] using
      (slide_slices (R := R) (P := P) (lam := lam) [] [] [neg i] (cup (neg i)) (dot (pos i))).symm
  have h₂ : (presentation R P).Congr lam [neg i, pos i, pos i, neg i] [neg i, pos i]
      (K * dotAt k R [neg i] (pos i) []) (dl * K) := by
    simpa [hK, hdl, dotAt, Generator.source, Generator.target] using
      (slide_slices (R := R) (P := P) (lam := lam) [neg i] [] [] (dot (pos i)) (cap (pos i))).symm
  have h₃ : (presentation R P).Congr lam [neg i, pos i, pos i, neg i]
      [neg i, pos i, pos i, neg i] (dr * Z - Z * dl) (-1) := by
    have h := ((congr_of_localRelation (LocalRelation.nilHeckeRight (R := R) (P := P)
      (lam + R.seqWeight [neg i]) i)).whisker [neg i] [neg i]).symm
    have h' := (Congr.refl (S := presentation R P) (lam := lam)
      (x := [neg i, pos i, pos i, neg i]) (y := [neg i, pos i, pos i, neg i])
      (0 : (quiver R).DiagramAlgebra k)).sub h.symm
    simpa [hdr, hdl, hZ, whisker_slice, dotAt] using h'
  have h₄ : (presentation R P).Congr lam [pos i, neg i] [neg i, pos i] (U * K)
      ((quiver R).slice k [] (cap (pos i)) [] * (quiver R).slice k [] (cup (neg i)) []) := by
    simpa [hU, hK, Generator.source, Generator.target] using
      slide_slices (R := R) (P := P) (lam := lam) [] [] [] (cup (neg i)) (cap (pos i))
  have eX : crossEF k R i i = U * Z * K := by simp [crossEF, hU, hZ, hK]
  rw [eX]
  refine (((Congr.of_eq (by simp [mul_assoc])).trans (h₁.mul_right (mul_mem_diagrams mZ mK))).sub
    ((Congr.of_eq (mul_assoc _ _ _)).trans
      (Congr.mul_left (S := presentation R P) (mul_mem_diagrams mU mZ) h₂))).trans ?_
  refine (Congr.of_eq (show U * dr * (Z * K) - U * Z * (dl * K) = U * (dr * Z - Z * dl) * K by
    noncomm_ring)).trans (((Congr.mul_left (S := presentation R P) mU h₃).mul_right mK).trans ?_)
  simpa using (Congr.refl (S := presentation R P) (lam := lam) (x := [pos i, neg i])
    (y := [neg i, pos i]) (0 : (quiver R).DiagramAlgebra k)).sub h₄

variable (R P) in
/-- Powers of a dot slide through a crossing of opposite strands up to dotted caps and cups. -/
lemma dot_pow_crossEF_congr (lam : X) (i : I) (m : ℕ) :
    (presentation R P).Congr lam [pos i, neg i] [neg i, pos i]
      (crossEF k R i i * dotAt k R [neg i] (pos i) [] ^ m)
      (dotAt k R [] (pos i) [neg i] ^ m * crossEF k R i i + ∑ e ∈ Finset.range m,
        dotAt k R [] (pos i) [neg i] ^ e * (quiver R).slice k [] (cap (pos i)) [] *
          ((quiver R).slice k [] (cup (neg i)) [] *
            dotAt k R [neg i] (pos i) [] ^ (m - 1 - e))) := by
  induction m with
  | zero => exact Congr.of_eq (by simp)
  | succ m ih =>
    set dl := dotAt k R [] (pos i) [neg i]
    set dr := dotAt k R [neg i] (pos i) []
    set E := (quiver R).slice k [] (cap (pos i)) [] * (quiver R).slice k [] (cup (neg i)) []
    have hdr : dr ∈ (quiver R).diagrams k [neg i, pos i] [neg i, pos i] :=
      generator_mem_diagrams [neg i] (dot (pos i)) []
    have hdl : dl ^ m ∈ (quiver R).diagrams k [pos i, neg i] [pos i, neg i] :=
      pow_dotAt_mem_diagrams [] (pos i) [neg i] m
    have h₁ : (presentation R P).Congr lam [pos i, neg i] [neg i, pos i]
        (crossEF k R i i * dr) (dl * crossEF k R i i + E) := by
      have h := (Congr.refl (S := presentation R P) (lam := lam) (x := [pos i, neg i])
        (y := [neg i, pos i]) (dl * crossEF k R i i)).sub (dot_crossEF_congr R P lam i)
      simpa [dl, dr, E] using h
    refine (Congr.of_eq (by rw [pow_succ, ← mul_assoc])).trans ((ih.mul_right hdr).trans ?_)
    rw [add_mul, Finset.sum_mul, mul_assoc (dl ^ m)]
    refine (Congr.add (Congr.mul_left (S := presentation R P) hdl h₁) (Congr.refl _)).trans
      (Congr.of_eq ?_)
    rw [mul_add, Finset.sum_range_succ _ m, ← mul_assoc, ← pow_succ, add_assoc]
    congr 1
    rw [add_comm]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun e he => ?_) ?_
    · have := Finset.mem_range.1 he
      rw [show m + 1 - 1 - e = m - 1 - e + 1 by omega, pow_succ]
      simp only [mul_assoc]
    · simp [E, mul_assoc]

variable (R P) in
/-- The figure eight through its left curl. -/
lemma figureEight_congr_left (lam : X) (i : I) (m : ℕ) :
    (presentation R P).Congr lam [] [] (figureEight k R i m)
      ((∑ e ∈ Finset.range (R.coroot i lam + 1).toNat,
          counterclockwiseBubble k R i lam ((R.coroot i lam).toNat - e) *
            clockwiseCircle k R i (m + e)) +
        ∑ e ∈ Finset.range m,
          clockwiseCircle k R i e * counterclockwiseCircle k R i (m - 1 - e)) := by
  set U := (quiver R).slice k [] (cup (pos i)) [] with hU
  set U' := (quiver R).slice k [] (cup (neg i)) [] with hU'
  set K := (quiver R).slice k [] (cap (neg i)) [] with hK
  set dl := dotAt k R [] (pos i) [neg i] with hdl
  set dr := dotAt k R [neg i] (pos i) [] with hdr
  have mU : U ∈ (quiver R).diagrams k [] [pos i, neg i] :=
    generator_mem_diagrams [] (cup (pos i)) []
  have mK : K ∈ (quiver R).diagrams k [neg i, pos i] [] :=
    generator_mem_diagrams [] (cap (neg i)) []
  have mdr : dr ^ m ∈ (quiver R).diagrams k [neg i, pos i] [neg i, pos i] :=
    pow_dotAt_mem_diagrams [neg i] (pos i) [] m
  have mdl : ∀ e, dl ^ e ∈ (quiver R).diagrams k [pos i, neg i] [pos i, neg i] := fun e =>
    pow_dotAt_mem_diagrams [] (pos i) [neg i] e
  -- the curl below the crossing
  have htwist : (presentation R P).Congr lam [] [neg i, pos i] (U * crossEF k R i i)
      (U' * (quiver R).whisker k [neg i] []
        ((quiver R).slice k [pos i] (cup (pos i)) [] *
          (quiver R).slice k [] (crossUp i i) [neg i] *
          (quiver R).slice k [pos i] (cap (pos i)) [])) := by
    have h₁ : (presentation R P).Congr lam [] [neg i, pos i, pos i, neg i]
        (U * (quiver R).slice k [] (cup (neg i)) [pos i, neg i])
        (U' * (quiver R).slice k [neg i, pos i] (cup (pos i)) []) := by
      simpa [hU, hU', Generator.source, Generator.target] using
        (slide_slices (R := R) (P := P) (lam := lam) [] [] [] (cup (neg i)) (cup (pos i))).symm
    have hm : (quiver R).slice k [neg i] (crossUp i i) [neg i] *
        (quiver R).slice k [neg i, pos i] (cap (pos i)) [] ∈
        (quiver R).diagrams k [neg i, pos i, pos i, neg i] [neg i, pos i] :=
      mul_mem_diagrams (generator_mem_diagrams [neg i] (crossUp i i) [neg i])
        (generator_mem_diagrams [neg i, pos i] (cap (pos i)) [])
    refine (Congr.of_eq ?_).trans ((h₁.mul_right hm).trans (Congr.of_eq ?_))
    · simp [crossEF, mul_assoc]
    · simp [whisker_slice, mul_assoc]
  -- the curl above the crossing
  have hcurl : (presentation R P).Congr lam [pos i, neg i] [] (crossEF k R i i * K)
      ((∑ e ∈ Finset.range (R.coroot i lam + 1).toNat, dl ^ e *
        (quiver R).whisker k [] [pos i, neg i]
          (counterclockwiseBubble k R i lam ((R.coroot i lam).toNat - e))) *
        (quiver R).slice k [] (cap (pos i)) []) := by
    have h₁ : (presentation R P).Congr lam [neg i, pos i, pos i, neg i] []
        ((quiver R).slice k [neg i, pos i] (cap (pos i)) [] * K)
        ((quiver R).slice k [] (cap (neg i)) [pos i, neg i] *
          (quiver R).slice k [] (cap (pos i)) []) := by
      simpa [hK, Generator.source, Generator.target] using
        (slide_slices (R := R) (P := P) (lam := lam) [] [] [] (cap (neg i)) (cap (pos i))).symm
    have hm : (quiver R).slice k [] (cup (neg i)) [pos i, neg i] *
        (quiver R).slice k [neg i] (crossUp i i) [neg i] ∈
        (quiver R).diagrams k [pos i, neg i] [neg i, pos i, pos i, neg i] :=
      mul_mem_diagrams (generator_mem_diagrams [] (cup (neg i)) [pos i, neg i])
        (generator_mem_diagrams [neg i] (crossUp i i) [neg i])
    have hw : lam + R.seqWeight [neg i] + R.root i = lam := by simp [add_assoc]
    have hc := (congr_of_localRelation (LocalRelation.curlLeft (R := R) (P := P)
      (lam + R.seqWeight [neg i]) i)).whisker [] [neg i]
    rw [hw] at hc
    refine (Congr.of_eq (by simp [crossEF, mul_assoc])).trans
      ((Congr.mul_left (S := presentation R P) hm h₁).trans ?_)
    refine (Congr.of_eq ?_).trans
      ((hc.mul_right (generator_mem_diagrams [] (cap (pos i)) [])).trans (Congr.of_eq ?_))
    · simp [whisker_slice, mul_assoc]
    · simp [hdl, map_sum, dotAt, whisker_slice, whisker_whisker]
  have e₀ : figureEight k R i m = U' * (quiver R).whisker k [neg i] []
      ((quiver R).slice k [pos i] (cup (pos i)) [] *
        (quiver R).slice k [] (crossUp i i) [neg i] *
        (quiver R).slice k [pos i] (cap (pos i)) []) * (dr ^ m * K) := by
    simp [figureEight, hU', hdr, hK, mul_assoc]
  rw [e₀]
  refine (htwist.symm.mul_right (mul_mem_diagrams mdr mK)).trans ?_
  refine (Congr.of_eq (by simp [hdr, mul_assoc])).trans ((Congr.mul_left (S := presentation R P) mU
    ((dot_pow_crossEF_congr R P lam i m).mul_right mK)).trans ?_)
  rw [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
  refine Congr.add ?_ (Congr.of_eq (Finset.sum_congr rfl fun e _ => ?_))
  · refine (Congr.mul_left (S := presentation R P) mU ((Congr.of_eq (mul_assoc _ _ _)).trans
      (Congr.mul_left (S := presentation R P) (mdl m) hcurl))).trans ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Congr.sum_congr fun e _ => ?_
    have hb : counterclockwiseBubble k R i lam ((R.coroot i lam).toNat - e) ∈
        (quiver R).diagrams k [] [] :=
      homogeneousDiagrams_le _ _ _ _ (counterclockwiseBubble_mem i lam _)
    have h₀ : U * (dl ^ m * dl ^ e) ∈ (quiver R).diagrams k [] [pos i, neg i] :=
      mul_mem_diagrams mU (mul_mem_diagrams (mdl m) (mdl e))
    have hs : (presentation R P).Congr lam [] [pos i, neg i]
        (U * (dl ^ m * dl ^ e) * (quiver R).whisker k [] [pos i, neg i]
          (counterclockwiseBubble k R i lam ((R.coroot i lam).toNat - e)))
        (counterclockwiseBubble k R i lam ((R.coroot i lam).toNat - e) *
          (U * (dl ^ m * dl ^ e))) := by
      simpa using (slide_strands (R := R) (P := P) (lam := lam) (u := []) (m := []) (v := []) hb
          h₀).symm
    refine (Congr.of_eq (by simp [mul_assoc])).trans
      ((hs.mul_right (generator_mem_diagrams [] (cap (pos i)) [])).trans (Congr.of_eq ?_))
    simp [clockwiseCircle, hU, hdl, dotAt, pow_add, mul_assoc]
  · simp [clockwiseCircle, counterclockwiseCircle, hU, hK, dotAt, mul_assoc]

variable (R P) in
/-- The infinite Grassmannian relation in the form of the two evaluations of the figure eight. -/
lemma figureEight_congr (lam : X) (i : I) (m : ℕ) :
    (presentation R P).Congr lam [] []
      (-∑ e ∈ Finset.range (1 - R.coroot i lam).toNat, counterclockwiseCircle k R i (m + e) *
        clockwiseBubble k R i lam ((-R.coroot i lam).toNat - e))
      ((∑ e ∈ Finset.range (R.coroot i lam + 1).toNat,
          counterclockwiseBubble k R i lam ((R.coroot i lam).toNat - e) *
            clockwiseCircle k R i (m + e)) +
        ∑ e ∈ Finset.range m,
          clockwiseCircle k R i e * counterclockwiseCircle k R i (m - 1 - e)) :=
  (figureEight_congr_right R P lam i m).symm.trans (figureEight_congr_left R P lam i m)

variable (R P) in
/-- At a weight with `0 ≤ ⟨h_i, λ⟩` the clockwise circles generate all circles. -/
lemma counterclockwiseCircle_mem_orientedSpan (lam : X) (i : I) (hn : 0 ≤ R.coroot i lam)
    (b : ℕ) :
    counterclockwiseCircle k R i b ∈ orientedSpan R P lam (clockwiseCircle k R i) := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    set A := orientedSpan R P lam (clockwiseCircle k R i) with hA
    have hf := clockwiseCircle_mem_diagrams (k := k) (R := R) i
    obtain ⟨n, hn'⟩ := Int.eq_ofNat_of_zero_le hn
    have h := figureEight_congr R P lam i (b + n)
    have hleft : ∑ e ∈ Finset.range (R.coroot i lam + 1).toNat,
        counterclockwiseBubble k R i lam ((R.coroot i lam).toNat - e) *
          clockwiseCircle k R i (b + n + e) ∈ A :=
      Submodule.sum_mem _ fun e _ => mul_mem_orientedSpan hf
        (mem_orientedSpan_of_adjoin (counterclockwiseBubble_mem_adjoin (by omega)))
        (generator_mem_orientedSpan _)
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have hsum : ∑ e ∈ Finset.range (b + 0),
          clockwiseCircle k R i e * counterclockwiseCircle k R i (b + 0 - 1 - e) ∈ A :=
        Submodule.sum_mem _ fun e he => mul_mem_orientedSpan hf (generator_mem_orientedSpan _)
          (ih _ (by have := Finset.mem_range.1 he; omega))
      have hm := mem_orientedSpan_of_congr (add_mem hleft hsum) h
      simpa [hn', clockwiseBubble, fakeClockwiseBubble] using neg_mem hm
    · rw [show (1 - R.coroot i lam).toNat = 0 by omega, Finset.sum_range_zero, neg_zero] at h
      have hlast : clockwiseCircle k R i (n - 1) * counterclockwiseCircle k R i b ∈ A := by
        have hsum : ∑ e ∈ (Finset.range (b + n)).erase (n - 1),
            clockwiseCircle k R i e * counterclockwiseCircle k R i (b + n - 1 - e) ∈ A :=
          Submodule.sum_mem _ fun e he => by
            obtain ⟨hne, he⟩ := Finset.mem_erase.1 he
            have := Finset.mem_range.1 he
            rcases lt_or_gt_of_ne hne with hl | hl
            · refine relations_le_orientedSpan (relations_mul_mem ?_
                (counterclockwiseCircle_mem_diagrams i _))
              simpa [TwoPresentation.Congr] using congr_of_localRelation
                (LocalRelation.clockwiseNegative (R := R) (P := P) lam i e (by omega))
            · exact mul_mem_orientedSpan hf (generator_mem_orientedSpan _) (ih _ (by omega))
        have hm := mem_orientedSpan_of_congr (A.zero_mem) h.symm
        rw [← Finset.add_sum_erase (Finset.range (b + n)) _
          (Finset.mem_range.2 (show n - 1 < b + n by omega)),
          show b + n - 1 - (n - 1) = b by omega] at hm
        have := sub_mem (sub_mem hm hleft) hsum
        simpa using this
      have hc : (presentation R P).Congr lam [] [] (clockwiseCircle k R i (n - 1))
          1 := by
        have h' := congr_of_localRelation
          (LocalRelation.clockwiseDegreeZero (R := R) (P := P) lam i (by omega))
        rwa [show (R.coroot i lam - 1).toNat = n - 1 by omega] at h'
      simpa using mem_orientedSpan_of_congr hlast
        (hc.symm.mul_right (counterclockwiseCircle_mem_diagrams i b))

variable (R P) in
/-- At a weight with `⟨h_i, λ⟩ ≤ 0` the counterclockwise circles generate all circles. -/
lemma clockwiseCircle_mem_orientedSpan (lam : X) (i : I) (hn : R.coroot i lam ≤ 0) (b : ℕ) :
    clockwiseCircle k R i b ∈ orientedSpan R P lam (counterclockwiseCircle k R i) := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    set A := orientedSpan R P lam (counterclockwiseCircle k R i) with hA
    have hf := counterclockwiseCircle_mem_diagrams (k := k) (R := R) i
    obtain ⟨n, hn'⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -R.coroot i lam by omega)
    have h := figureEight_congr R P lam i (b + n)
    have hright : -∑ e ∈ Finset.range (1 - R.coroot i lam).toNat,
        counterclockwiseCircle k R i (b + n + e) *
          clockwiseBubble k R i lam ((-R.coroot i lam).toNat - e) ∈ A :=
      neg_mem (Submodule.sum_mem _ fun e _ => mul_mem_orientedSpan hf
        (generator_mem_orientedSpan _)
        (mem_orientedSpan_of_adjoin (clockwiseBubble_mem_adjoin (by omega))))
    have hm := mem_orientedSpan_of_congr hright h.symm
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have hsum : ∑ e ∈ Finset.range (b + 0),
          clockwiseCircle k R i e * counterclockwiseCircle k R i (b + 0 - 1 - e) ∈ A :=
        Submodule.sum_mem _ fun e he => mul_mem_orientedSpan hf
          (ih _ (by have := Finset.mem_range.1 he; omega)) (generator_mem_orientedSpan _)
      have h0 : R.coroot i lam = 0 := by omega
      simpa [h0, counterclockwiseBubble, fakeCounterclockwiseBubble] using sub_mem hm hsum
    · rw [show (R.coroot i lam + 1).toNat = 0 by omega, Finset.sum_range_zero, zero_add] at hm
      have hsum : ∑ e ∈ (Finset.range (b + n)).erase b,
          clockwiseCircle k R i e * counterclockwiseCircle k R i (b + n - 1 - e) ∈ A :=
        Submodule.sum_mem _ fun e he => by
          obtain ⟨hne, he⟩ := Finset.mem_erase.1 he
          have := Finset.mem_range.1 he
          rcases lt_or_gt_of_ne hne with hl | hl
          · exact mul_mem_orientedSpan hf (ih _ hl) (generator_mem_orientedSpan _)
          · refine relations_le_orientedSpan (mul_mem_relations_left
              (clockwiseCircle_mem_diagrams i e) ?_)
            simpa [TwoPresentation.Congr] using congr_of_localRelation
              (LocalRelation.counterclockwiseNegative (R := R) (P := P) lam i (b + n - 1 - e)
                  (by omega))
      rw [← Finset.add_sum_erase (Finset.range (b + n)) _
        (Finset.mem_range.2 (show b < b + n by omega))] at hm
      have hlast := sub_mem hm hsum
      simp only [add_sub_cancel_right] at hlast
      have hc : (presentation R P).Congr lam [] [] (counterclockwiseCircle k R i (b + n - 1 - b))
          1 := by
        have h' := congr_of_localRelation
          (LocalRelation.counterclockwiseDegreeZero (R := R) (P := P) lam i (by omega))
        rwa [show (-R.coroot i lam - 1).toNat = b + n - 1 - b by omega] at h'
      simpa using mem_orientedSpan_of_congr hlast
        (Congr.mul_left (S := presentation R P) (clockwiseCircle_mem_diagrams i b) hc.symm)

end CategorifiedQuantumGroup

end Canon
