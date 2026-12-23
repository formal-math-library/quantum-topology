import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Moves.Circles

/-!
# Formulas that move a circle across an upward strand

Inserting the decomposition of a pair of opposite strands between a circle and a strand and
applying the pitchfork moves turns the circle into the closure of a dotted double crossing. For a
circle of another colour the closed braid relation gives one more equation, which reaches the
circles whose counterparts on the other side are fake.

## Main results

* `Canon.CategorifiedQuantumGroup.clockwise_slide`, `counterclockwise_slide`: distinct colours.
* `Canon.CategorifiedQuantumGroup.clockwise_slide_self`, `counterclockwise_slide_self`: one colour.
* `Canon.CategorifiedQuantumGroup.braid_closure`: the closed braid relation.
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k}

namespace CategorifiedQuantumGroup

open SignedIndex TwoPresentation Generator
open GradedTwoQuiver hiding degree source target

variable {lam : X} {a b : (quiver R).DiagramAlgebra k}

/-- Dots on two neighbouring strands commute. -/
private lemma dot_pow_comm (lam : X) (s t : SignedIndex I) (p q : ℕ) :
    (presentation R P).Congr lam [s, t] [s, t]
      (dotAt k R [] s [t] ^ p * dotAt k R [s] t [] ^ q)
      (dotAt k R [s] t [] ^ q * dotAt k R [] s [t] ^ p) := by
  simpa [map_pow, whisker_slice, dotAt] using slide_strands (R := R) (P := P) (lam := lam) (u := [])
    (m := []) (v := []) (pow_dotAt_mem_diagrams (k := k) (R := R) [] s [] p)
    (pow_dotAt_mem_diagrams (k := k) (R := R) [] t [] q)

variable (k R) in
/-- An endomorphism of `E_j E_i` with the strand `E_i` closed on the right. -/
private def closeRight (i j : I) : (quiver R).DiagramAlgebra k →ₗ[k] (quiver R).DiagramAlgebra k :=
  LinearMap.mulLeft k ((quiver R).slice k [pos j] (cup (pos i)) []) ∘ₗ
    LinearMap.mulRight k ((quiver R).slice k [pos j] (cap (pos i)) []) ∘ₗ
      ((quiver R).whisker k [] [neg i]).toLinearMap

variable (k R) in
/-- An endomorphism of `E_i E_j` with the strand `E_i` closed on the left. -/
private def closeLeft (i j : I) : (quiver R).DiagramAlgebra k →ₗ[k] (quiver R).DiagramAlgebra k :=
  LinearMap.mulLeft k ((quiver R).slice k [] (cup (neg i)) [pos j]) ∘ₗ
    LinearMap.mulRight k ((quiver R).slice k [] (cap (neg i)) [pos j]) ∘ₗ
      ((quiver R).whisker k [neg i] []).toLinearMap

private lemma closeRight_apply (i j : I) (a : (quiver R).DiagramAlgebra k) :
    closeRight k R i j a = (quiver R).slice k [pos j] (cup (pos i)) [] *
      ((quiver R).whisker k [] [neg i] a * (quiver R).slice k [pos j] (cap (pos i)) []) :=
  rfl

private lemma closeLeft_apply (i j : I) (a : (quiver R).DiagramAlgebra k) :
    closeLeft k R i j a = (quiver R).slice k [] (cup (neg i)) [pos j] *
      ((quiver R).whisker k [neg i] [] a * (quiver R).slice k [] (cap (neg i)) [pos j]) :=
  rfl

private lemma congr_closeRight {i j : I}
    (h : (presentation R P).Congr (lam + R.seqWeight [neg i]) [pos j, pos i] [pos j, pos i] a b) :
    (presentation R P).Congr lam [pos j] [pos j] (closeRight k R i j a) (closeRight k R i j b) := by
  rw [closeRight_apply, closeRight_apply]
  refine Congr.mul_left (S := presentation R P) (y := [pos j, pos i, neg i]) ?_
    (Congr.mul_right (S := presentation R P) (y := [pos j, pos i, neg i]) ?_ ?_)
  · exact generator_mem_diagrams [pos j] (cup (pos i)) []
  · simpa using h.whisker [] [neg i]
  · exact generator_mem_diagrams [pos j] (cap (pos i)) []

private lemma congr_closeLeft {i j : I}
    (h : (presentation R P).Congr lam [pos i, pos j] [pos i, pos j] a b) :
    (presentation R P).Congr lam [pos j] [pos j] (closeLeft k R i j a) (closeLeft k R i j b) := by
  rw [closeLeft_apply, closeLeft_apply]
  refine Congr.mul_left (S := presentation R P) (y := [neg i, pos i, pos j]) ?_
    (Congr.mul_right (S := presentation R P) (y := [neg i, pos i, pos j]) ?_ ?_)
  · exact generator_mem_diagrams [] (cup (neg i)) [pos j]
  · have h' : (presentation R P).Congr (lam + R.seqWeight []) [pos i, pos j] [pos i, pos j] a b :=
      by
      simpa using h
    simpa using h'.whisker [neg i] []
  · exact generator_mem_diagrams [] (cap (neg i)) [pos j]

/-- Dots above and below on the strand that is not closed leave the closure. -/
private lemma closeRight_dots (lam : X) (i j : I) (p q : ℕ)
    (ha : a ∈ (quiver R).diagrams k [pos j, pos i] [pos j, pos i]) :
    (presentation R P).Congr lam [pos j] [pos j]
      (closeRight k R i j (dotAt k R [] (pos j) [pos i] ^ p * a *
        dotAt k R [] (pos j) [pos i] ^ q))
      (dotAt k R [] (pos j) [] ^ p * closeRight k R i j a * dotAt k R [] (pos j) [] ^ q) := by
  set U := (quiver R).slice k [pos j] (cup (pos i)) [] with hU
  set K := (quiver R).slice k [pos j] (cap (pos i)) [] with hK
  set A := (quiver R).whisker k [] [neg i] a with hA
  set d := dotAt k R [] (pos j) [pos i, neg i] with hd
  have mU : U ∈ (quiver R).diagrams k [pos j] [pos j, pos i, neg i] :=
    generator_mem_diagrams [pos j] (cup (pos i)) []
  have mK : K ∈ (quiver R).diagrams k [pos j, pos i, neg i] [pos j] :=
    generator_mem_diagrams [pos j] (cap (pos i)) []
  have mA : A ∈ (quiver R).diagrams k [pos j, pos i, neg i] [pos j, pos i, neg i] := by
    simpa [hA] using whisker_mem_diagrams [] [neg i] ha
  have md : ∀ n, d ^ n ∈ (quiver R).diagrams k [pos j, pos i, neg i] [pos j, pos i, neg i] :=
    fun n => pow_dotAt_mem_diagrams [] (pos j) [pos i, neg i] n
  have h₁ : (presentation R P).Congr lam [pos j] [pos j, pos i, neg i] (U * d ^ p)
      (dotAt k R [] (pos j) [] ^ p * U) := by
    simpa [hU, hd, map_pow, whisker_slice, dotAt, Generator.source, Generator.target] using
      (slide_slice_right (R := R) (P := P) (lam := lam) [] [] [] (cup (pos i))
        (pow_dotAt_mem_diagrams (k := k) (R := R) [] (pos j) [] p)).symm
  have h₂ : (presentation R P).Congr lam [pos j, pos i, neg i] [pos j] (d ^ q * K)
      (K * dotAt k R [] (pos j) [] ^ q) := by
    simpa [hK, hd, map_pow, whisker_slice, dotAt, Generator.source, Generator.target] using
      slide_slice_right (R := R) (P := P) (lam := lam) [] [] [] (cap (pos i))
        (pow_dotAt_mem_diagrams (k := k) (R := R) [] (pos j) [] q)
  refine (Congr.of_eq (show _ = U * d ^ p * (A * (d ^ q * K)) by
    simp [closeRight_apply, hU, hA, hd, hK, map_pow, whisker_slice, dotAt, mul_assoc])).trans
      ((h₁.mul_right (mul_mem_diagrams mA (mul_mem_diagrams (md q) mK))).trans ?_)
  refine (Congr.mul_left (S := presentation R P)
    (mul_mem_diagrams (pow_dotAt_mem_diagrams [] (pos j) [] p) mU)
    (Congr.mul_left (S := presentation R P) mA h₂)).trans (Congr.of_eq ?_)
  simp [closeRight_apply, hU, hA, hK, mul_assoc]

/-- Dots above and below on the strand that is not closed leave the closure. -/
private lemma closeLeft_dots (lam : X) (i j : I) (p q : ℕ)
    (ha : a ∈ (quiver R).diagrams k [pos i, pos j] [pos i, pos j]) :
    (presentation R P).Congr lam [pos j] [pos j]
      (closeLeft k R i j (dotAt k R [pos i] (pos j) [] ^ p * a *
        dotAt k R [pos i] (pos j) [] ^ q))
      (dotAt k R [] (pos j) [] ^ p * closeLeft k R i j a * dotAt k R [] (pos j) [] ^ q) := by
  set U := (quiver R).slice k [] (cup (neg i)) [pos j] with hU
  set K := (quiver R).slice k [] (cap (neg i)) [pos j] with hK
  set A := (quiver R).whisker k [neg i] [] a with hA
  set d := dotAt k R [neg i, pos i] (pos j) [] with hd
  have mU : U ∈ (quiver R).diagrams k [pos j] [neg i, pos i, pos j] :=
    generator_mem_diagrams [] (cup (neg i)) [pos j]
  have mK : K ∈ (quiver R).diagrams k [neg i, pos i, pos j] [pos j] :=
    generator_mem_diagrams [] (cap (neg i)) [pos j]
  have mA : A ∈ (quiver R).diagrams k [neg i, pos i, pos j] [neg i, pos i, pos j] := by
    simpa [hA] using whisker_mem_diagrams [neg i] [] ha
  have md : ∀ n, d ^ n ∈ (quiver R).diagrams k [neg i, pos i, pos j] [neg i, pos i, pos j] :=
    fun n => pow_dotAt_mem_diagrams [neg i, pos i] (pos j) [] n
  have h₁ : (presentation R P).Congr lam [pos j] [neg i, pos i, pos j] (U * d ^ p)
      (dotAt k R [] (pos j) [] ^ p * U) := by
    simpa [hU, hd, map_pow, whisker_slice, dotAt, Generator.source, Generator.target] using
      slide_slice_left (R := R) (P := P) (lam := lam) [] [] [] (cup (neg i))
        (pow_dotAt_mem_diagrams (k := k) (R := R) [] (pos j) [] p)
  have h₂ : (presentation R P).Congr lam [neg i, pos i, pos j] [pos j] (d ^ q * K)
      (K * dotAt k R [] (pos j) [] ^ q) := by
    simpa [hK, hd, map_pow, whisker_slice, dotAt, Generator.source, Generator.target] using
      (slide_slice_left (R := R) (P := P) (lam := lam) [] [] [] (cap (neg i))
        (pow_dotAt_mem_diagrams (k := k) (R := R) [] (pos j) [] q)).symm
  refine (Congr.of_eq (show _ = U * d ^ p * (A * (d ^ q * K)) by
    simp [closeLeft_apply, hU, hA, hd, hK, map_pow, whisker_slice, dotAt, mul_assoc])).trans
      ((h₁.mul_right (mul_mem_diagrams mA (mul_mem_diagrams (md q) mK))).trans ?_)
  refine (Congr.mul_left (S := presentation R P)
    (mul_mem_diagrams (pow_dotAt_mem_diagrams [] (pos j) [] p) mU)
    (Congr.mul_left (S := presentation R P) mA h₂)).trans (Congr.of_eq ?_)
  simp [closeLeft_apply, hU, hA, hK, mul_assoc]

private lemma closeRight_poly (lam : X) (i j : I) (p q : ℕ) :
    (presentation R P).Congr lam [pos j] [pos j]
      (closeRight k R i j (dotAt k R [] (pos j) [pos i] ^ p * dotAt k R [pos j] (pos i) [] ^ q))
      (dotAt k R [] (pos j) [] ^ p *
        (quiver R).whisker k [pos j] [] (clockwiseCircle k R i q)) := by
  have h := closeRight_dots (R := R) (P := P) lam i j p 0
    (pow_dotAt_mem_diagrams (k := k) (R := R) [pos j] (pos i) [] q)
  simp only [pow_zero, mul_one] at h
  refine h.trans (Congr.of_eq (congrArg _ ?_))
  simp [closeRight_apply, clockwiseCircle, map_pow, whisker_slice, dotAt, mul_assoc]

private lemma closeLeft_poly (lam : X) (i j : I) (p q : ℕ) :
    (presentation R P).Congr lam [pos j] [pos j]
      (closeLeft k R i j (dotAt k R [] (pos i) [pos j] ^ p * dotAt k R [pos i] (pos j) [] ^ q))
      ((quiver R).whisker k [] [pos j] (counterclockwiseCircle k R i p) *
        dotAt k R [] (pos j) [] ^ q) := by
  have h := closeLeft_dots (R := R) (P := P) lam i j 0 q
    (pow_dotAt_mem_diagrams (k := k) (R := R) [] (pos i) [pos j] p)
  simp only [pow_zero, one_mul] at h
  refine h.trans (Congr.of_eq (congrArg (fun x => x * _) ?_))
  simp [closeLeft_apply, counterclockwiseCircle, map_pow, whisker_slice, dotAt, mul_assoc]

/-- A power of a diagram from a path to itself. -/
private lemma pow_mem_diagrams {x : SignedSequence I} (ha : a ∈ (quiver R).diagrams k x x) (m : ℕ) :
    a ^ m ∈ (quiver R).diagrams k x x := by
  induction m with
  | zero => simpa using one_mem_diagrams x
  | succ m ih => rw [pow_succ]; exact mul_mem_diagrams ih ha

/-- A diagram commutes with powers when it commutes up to the relations. -/
private lemma congr_pow_slide {x y : SignedSequence I} {d e t : (quiver R).DiagramAlgebra k}
    (hd : d ∈ (quiver R).diagrams k x x) (he : e ∈ (quiver R).diagrams k y y)
    (h : (presentation R P).Congr lam x y (d * t) (t * e)) (m : ℕ) :
    (presentation R P).Congr lam x y (d ^ m * t) (t * e ^ m) := by
  induction m with
  | zero => exact Congr.of_eq (by simp)
  | succ m ih =>
    refine (Congr.of_eq (by rw [pow_succ', mul_assoc])).trans
      ((Congr.mul_left (S := presentation R P) hd ih).trans
        ((Congr.of_eq (mul_assoc _ _ _).symm).trans ((h.mul_right ?_).trans ?_)))
    · exact pow_mem_diagrams he m
    · exact Congr.of_eq (by rw [pow_succ', mul_assoc])

variable [P.IsCyclic]

variable (R P) in
/-- A clockwise circle of another colour moves right across an upward strand. -/
lemma clockwise_slide (lam : X) {i j : I} (hij : i ≠ j) (m : ℕ) :
    (presentation R P).Congr lam [pos j] [pos j]
      ((quiver R).whisker k [] [pos j] (clockwiseCircle k R i m))
      (∑ e ∈ (P.Q j i).support, MvPolynomial.coeff e (P.Q j i) •
        (dotAt k R [] (pos j) [] ^ e 0 *
          (quiver R).whisker k [pos j] [] (clockwiseCircle k R i (e 1 + m)))) := by
  set U := (quiver R).slice k [] (cup (pos i)) [pos j] with hU
  set K := (quiver R).slice k [] (cap (pos i)) [pos j] with hK
  set d := dotAt k R [] (pos i) [neg i, pos j] with hd
  set d' := dotAt k R [] (pos i) [pos j, neg i] with hd'
  set A := (quiver R).whisker k [pos i] [] (crossFE k R i j) with hA
  set B := (quiver R).whisker k [pos i] [] (crossEF k R j i) with hB
  set U' := (quiver R).slice k [pos j] (cup (pos i)) [] with hU'
  set K' := (quiver R).slice k [pos j] (cap (pos i)) [] with hK'
  set A' := (quiver R).whisker k [] [neg i] ((quiver R).slice k [] (crossUp j i) []) with hA'
  set B' := (quiver R).whisker k [] [neg i] ((quiver R).slice k [] (crossUp i j) []) with hB'
  have hone : (presentation R P).Congr lam [pos i, neg i, pos j] [pos i, neg i, pos j] 1 (A * B) :=
      by
    have h : (presentation R P).Congr (lam + R.seqWeight []) [neg i, pos j] [neg i, pos j]
        (crossFE k R i j * crossEF k R j i) 1 := by
      simpa using congr_of_localRelation
        (LocalRelation.mixedFE (R := R) (P := P) (lam + R.seqWeight []) hij)
    simpa [hA, hB] using (h.whisker [pos i] []).symm
  have hfork : (presentation R P).Congr lam [pos j] [pos i, pos j, neg i] (U * A) (U' * A') := by
    simpa [hU, hA, hU', hA', crossing] using (cup_pitchfork R P lam (pos j) (pos i)).symm
  have hfork' : (presentation R P).Congr lam [pos i, pos j, neg i] [pos j] (B * K) (B' * K') := by
    simpa [hK, hB, hK', hB', crossing] using (cap_pitchfork R P lam (pos j) (pos i)).symm
  have mU : U ∈ (quiver R).diagrams k [pos j] [pos i, neg i, pos j] :=
    generator_mem_diagrams [] (cup (pos i)) [pos j]
  have mK : K ∈ (quiver R).diagrams k [pos i, neg i, pos j] [pos j] :=
    generator_mem_diagrams [] (cap (pos i)) [pos j]
  have mA : A ∈ (quiver R).diagrams k [pos i, neg i, pos j] [pos i, pos j, neg i] := by
    simpa [hA, crossing] using
      whisker_mem_diagrams [pos i] [] (crossing_mem (k := k) (R := R) (neg i) (pos j))
  have mB : B ∈ (quiver R).diagrams k [pos i, pos j, neg i] [pos i, neg i, pos j] := by
    simpa [hB, crossing] using
      whisker_mem_diagrams [pos i] [] (crossing_mem (k := k) (R := R) (pos j) (neg i))
  have mU' : U' ∈ (quiver R).diagrams k [pos j] [pos j, pos i, neg i] :=
    generator_mem_diagrams [pos j] (cup (pos i)) []
  have mA' : A' ∈ (quiver R).diagrams k [pos j, pos i, neg i] [pos i, pos j, neg i] := by
    simpa [hA', crossing] using
      whisker_mem_diagrams [] [neg i] (crossing_mem (k := k) (R := R) (pos j) (pos i))
  have mB' : B' ∈ (quiver R).diagrams k [pos i, pos j, neg i] [pos j, pos i, neg i] := by
    simpa [hB', crossing] using
      whisker_mem_diagrams [] [neg i] (crossing_mem (k := k) (R := R) (pos i) (pos j))
  have mK' : K' ∈ (quiver R).diagrams k [pos j, pos i, neg i] [pos j] :=
    generator_mem_diagrams [pos j] (cap (pos i)) []
  have md : d ^ m ∈ (quiver R).diagrams k [pos i, neg i, pos j] [pos i, neg i, pos j] :=
    pow_dotAt_mem_diagrams [] (pos i) [neg i, pos j] m
  have md' : d' ^ m ∈ (quiver R).diagrams k [pos i, pos j, neg i] [pos i, pos j, neg i] :=
    pow_dotAt_mem_diagrams [] (pos i) [pos j, neg i] m
  have hslide : (presentation R P).Congr lam [pos i, neg i, pos j] [pos i, pos j, neg i]
      (d ^ m * A) (A * d' ^ m) := by
    simpa [hd, hd', hA, crossing, map_pow, whisker_slice, dotAt] using
      slide_strands (R := R) (P := P) (lam := lam) (u := []) (m := []) (v := [])
        (pow_dotAt_mem_diagrams (k := k) (R := R) [] (pos i) [] m)
        (crossing_mem (k := k) (R := R) (neg i) (pos j))
  refine (Congr.of_eq (show _ = U * d ^ m * 1 * K by
    simp [hU, hd, hK, clockwiseCircle, map_pow, whisker_slice, dotAt, mul_assoc])).trans
    (((Congr.mul_left (S := presentation R P) (mul_mem_diagrams mU md) hone).mul_right mK).trans
      ((Congr.of_eq (show U * d ^ m * (A * B) * K = U * (d ^ m * A) * (B * K) by
        simp [mul_assoc])).trans (((Congr.mul_left (S := presentation R P) mU hslide).mul_right
          (mul_mem_diagrams mB mK)).trans ?_)))
  refine (Congr.mul_left (S := presentation R P) (mul_mem_diagrams mU (mul_mem_diagrams mA md'))
    hfork').trans ((Congr.of_eq (show U * (A * d' ^ m) * (B' * K') =
      U * A * (d' ^ m * (B' * K')) by simp [mul_assoc])).trans
      ((hfork.mul_right (mul_mem_diagrams md' (mul_mem_diagrams mB' mK'))).trans ?_))
  refine (Congr.of_eq (show _ = closeRight k R i j ((quiver R).slice k [] (crossUp j i) [] *
      (dotAt k R [] (pos i) [pos j] ^ m * (quiver R).slice k [] (crossUp i j) [])) by
    simp [closeRight_apply, hU', hA', hd', hB', hK', map_pow, whisker_slice, dotAt,
      mul_assoc])).trans ?_
  have hX : (quiver R).slice k [] (crossUp j i) [] ∈
      (quiver R).diagrams k [pos j, pos i] [pos i, pos j] :=
    generator_mem_diagrams [] (crossUp j i) []
  have hK₂ : (presentation R P).Congr (lam + R.seqWeight [neg i]) [pos j, pos i] [pos j, pos i]
      ((quiver R).slice k [] (crossUp j i) [] *
        (dotAt k R [] (pos i) [pos j] ^ m * (quiver R).slice k [] (crossUp i j) []))
      (∑ e ∈ (P.Q j i).support, MvPolynomial.coeff e (P.Q j i) •
        (dotAt k R [] (pos j) [pos i] ^ e 0 * dotAt k R [pos j] (pos i) [] ^ (e 1 + m))) := by
    refine (Congr.mul_left (S := presentation R P) hX (congr_pow_slide
      (generator_mem_diagrams [] (dot (pos i)) [pos j])
      (generator_mem_diagrams [pos j] (dot (pos i)) [])
      (congr_of_localRelation (LocalRelation.dotSlideLeft (R := R) (P := P) _ hij)) m)).trans ?_
    refine (Congr.of_eq (mul_assoc _ _ _).symm).trans (((congr_of_localRelation
      (LocalRelation.crossSquare (R := R) (P := P) _ j i)).mul_right
        (pow_dotAt_mem_diagrams [pos j] (pos i) [] m)).trans (Congr.of_eq ?_))
    simp [KLR.evalPair, Finset.sum_mul, pow_add, mul_assoc]
  refine (congr_closeRight hK₂).trans ?_
  rw [map_sum]
  exact Congr.sum_congr fun e _ => by
    rw [map_smul]
    exact Congr.const_smul _ (closeRight_poly lam i j _ _)

variable (R P) in
/-- A counterclockwise circle of another colour moves left across an upward strand. -/
lemma counterclockwise_slide (lam : X) {i j : I} (hij : i ≠ j) (m : ℕ) :
    (presentation R P).Congr lam [pos j] [pos j]
      ((quiver R).whisker k [pos j] [] (counterclockwiseCircle k R i m))
      (∑ e ∈ (P.Q i j).support, MvPolynomial.coeff e (P.Q i j) •
        ((quiver R).whisker k [] [pos j] (counterclockwiseCircle k R i (e 0 + m)) *
          dotAt k R [] (pos j) [] ^ e 1)) := by
  set U := (quiver R).slice k [pos j] (cup (neg i)) [] with hU
  set K := (quiver R).slice k [pos j] (cap (neg i)) [] with hK
  set d := dotAt k R [pos j, neg i] (pos i) [] with hd
  set d' := dotAt k R [neg i, pos j] (pos i) [] with hd'
  set A := (quiver R).whisker k [] [pos i] (crossEF k R j i) with hA
  set B := (quiver R).whisker k [] [pos i] (crossFE k R i j) with hB
  set U' := (quiver R).slice k [] (cup (neg i)) [pos j] with hU'
  set K' := (quiver R).slice k [] (cap (neg i)) [pos j] with hK'
  set A' := (quiver R).whisker k [neg i] [] ((quiver R).slice k [] (crossUp i j) []) with hA'
  set B' := (quiver R).whisker k [neg i] [] ((quiver R).slice k [] (crossUp j i) []) with hB'
  have hone : (presentation R P).Congr lam [pos j, neg i, pos i] [pos j, neg i, pos i] 1 (A * B) :=
      by
    have h : (presentation R P).Congr (lam + R.seqWeight [pos i]) [pos j, neg i] [pos j, neg i]
        (crossEF k R j i * crossFE k R i j) 1 := by
      simpa using congr_of_localRelation
        (LocalRelation.mixedEF (R := R) (P := P) (lam + R.seqWeight [pos i]) hij.symm)
    simpa [hA, hB] using (h.whisker [] [pos i]).symm
  have hfork : (presentation R P).Congr lam [pos j] [neg i, pos j, pos i] (U * A) (U' * A') := by
    simpa [hU, hA, hU', hA', crossing] using cup_pitchfork R P lam (pos j) (neg i)
  have hfork' : (presentation R P).Congr lam [neg i, pos j, pos i] [pos j] (B * K) (B' * K') := by
    simpa [hK, hB, hK', hB', crossing] using cap_pitchfork R P lam (pos j) (neg i)
  have mU : U ∈ (quiver R).diagrams k [pos j] [pos j, neg i, pos i] :=
    generator_mem_diagrams [pos j] (cup (neg i)) []
  have mK : K ∈ (quiver R).diagrams k [pos j, neg i, pos i] [pos j] :=
    generator_mem_diagrams [pos j] (cap (neg i)) []
  have mA : A ∈ (quiver R).diagrams k [pos j, neg i, pos i] [neg i, pos j, pos i] := by
    simpa [hA, crossing] using
      whisker_mem_diagrams [] [pos i] (crossing_mem (k := k) (R := R) (pos j) (neg i))
  have mB : B ∈ (quiver R).diagrams k [neg i, pos j, pos i] [pos j, neg i, pos i] := by
    simpa [hB, crossing] using
      whisker_mem_diagrams [] [pos i] (crossing_mem (k := k) (R := R) (neg i) (pos j))
  have mB' : B' ∈ (quiver R).diagrams k [neg i, pos j, pos i] [neg i, pos i, pos j] := by
    simpa [hB', crossing] using
      whisker_mem_diagrams [neg i] [] (crossing_mem (k := k) (R := R) (pos j) (pos i))
  have mK' : K' ∈ (quiver R).diagrams k [neg i, pos i, pos j] [pos j] :=
    generator_mem_diagrams [] (cap (neg i)) [pos j]
  have md : d ^ m ∈ (quiver R).diagrams k [pos j, neg i, pos i] [pos j, neg i, pos i] :=
    pow_dotAt_mem_diagrams [pos j, neg i] (pos i) [] m
  have md' : d' ^ m ∈ (quiver R).diagrams k [neg i, pos j, pos i] [neg i, pos j, pos i] :=
    pow_dotAt_mem_diagrams [neg i, pos j] (pos i) [] m
  have hslide : (presentation R P).Congr lam [pos j, neg i, pos i] [neg i, pos j, pos i]
      (d ^ m * A) (A * d' ^ m) := by
    simpa [hd, hd', hA, crossing, map_pow, whisker_slice, dotAt] using
      (slide_strands (R := R) (P := P) (lam := lam) (u := []) (m := []) (v := [])
        (crossing_mem (k := k) (R := R) (pos j) (neg i))
        (pow_dotAt_mem_diagrams (k := k) (R := R) [] (pos i) [] m)).symm
  refine (Congr.of_eq (show _ = U * d ^ m * 1 * K by
    simp [hU, hd, hK, counterclockwiseCircle, map_pow, whisker_slice, dotAt, mul_assoc])).trans
    (((Congr.mul_left (S := presentation R P) (mul_mem_diagrams mU md) hone).mul_right mK).trans
      ((Congr.of_eq (show U * d ^ m * (A * B) * K = U * (d ^ m * A) * (B * K) by
        simp [mul_assoc])).trans (((Congr.mul_left (S := presentation R P) mU hslide).mul_right
          (mul_mem_diagrams mB mK)).trans ?_)))
  refine (Congr.mul_left (S := presentation R P) (mul_mem_diagrams mU (mul_mem_diagrams mA md'))
    hfork').trans ((Congr.of_eq (show U * (A * d' ^ m) * (B' * K') =
      U * A * (d' ^ m * (B' * K')) by simp [mul_assoc])).trans
      ((hfork.mul_right (mul_mem_diagrams md' (mul_mem_diagrams mB' mK'))).trans ?_))
  refine (Congr.of_eq (show _ = closeLeft k R i j ((quiver R).slice k [] (crossUp i j) [] *
      (dotAt k R [pos j] (pos i) [] ^ m * (quiver R).slice k [] (crossUp j i) [])) by
    simp [closeLeft_apply, hU', hA', hd', hB', hK', map_pow, whisker_slice, dotAt,
      mul_assoc])).trans ?_
  have hX : (quiver R).slice k [] (crossUp i j) [] ∈
      (quiver R).diagrams k [pos i, pos j] [pos j, pos i] :=
    generator_mem_diagrams [] (crossUp i j) []
  have hK₂ : (presentation R P).Congr lam [pos i, pos j] [pos i, pos j]
      ((quiver R).slice k [] (crossUp i j) [] *
        (dotAt k R [pos j] (pos i) [] ^ m * (quiver R).slice k [] (crossUp j i) []))
      (∑ e ∈ (P.Q i j).support, MvPolynomial.coeff e (P.Q i j) •
        (dotAt k R [] (pos i) [pos j] ^ (e 0 + m) * dotAt k R [pos i] (pos j) [] ^ e 1)) := by
    refine (Congr.mul_left (S := presentation R P) hX (congr_pow_slide
      (generator_mem_diagrams [pos j] (dot (pos i)) [])
      (generator_mem_diagrams [] (dot (pos i)) [pos j])
      (congr_of_localRelation (LocalRelation.dotSlideRight (R := R) (P := P) lam hij.symm))
          m)).trans ?_
    refine (Congr.of_eq (mul_assoc _ _ _).symm).trans (((congr_of_localRelation
      (LocalRelation.crossSquare (R := R) (P := P) lam i j)).mul_right
        (pow_dotAt_mem_diagrams [] (pos i) [pos j] m)).trans ?_)
    rw [KLR.evalPair, Finset.sum_mul]
    refine Congr.sum_congr fun e _ => ?_
    rw [smul_mul_assoc, mul_assoc, pow_add, mul_assoc]
    exact Congr.const_smul _ (Congr.mul_left (S := presentation R P)
      (pow_dotAt_mem_diagrams [] (pos i) [pos j] _) (dot_pow_comm lam _ _ _ _).symm)
  refine (congr_closeLeft hK₂).trans ?_
  rw [map_sum]
  exact Congr.sum_congr fun e _ => by
    rw [map_smul]
    exact Congr.const_smul _ (closeLeft_poly lam i j _ _)

/-! ### One colour -/

section nilHecke

variable {A : Type*} [Ring A] {T x y : A}

/-- A power of the left dot passes a nilHecke crossing. -/
private lemma pow_mul_nilHecke (h : x * T - T * y = 1) (m : ℕ) :
    x ^ m * T = T * y ^ m + ∑ p ∈ Finset.range m, x ^ p * y ^ (m - 1 - p) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h' : x * T = T * y + 1 := by rw [← h]; abel
    rw [pow_succ, mul_assoc, h', mul_add, mul_one, ← mul_assoc, ih, add_mul, Finset.sum_mul,
      Finset.sum_range_succ _ m, add_assoc, mul_assoc, ← pow_succ]
    congr 1
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p hp => ?_) (by simp)
    have := Finset.mem_range.1 hp
    rw [mul_assoc, ← pow_succ, show m + 1 - 1 - p = m - 1 - p + 1 by omega]

/-- A power of a dot between two nilHecke crossings. -/
private lemma nilHecke_pow_nilHecke (h : x * T - T * y = 1) (hxy : Commute x y) (hT : T * T = 0)
    (m : ℕ) :
    T * x ^ m * T = ∑ p ∈ Finset.range m, (x ^ (m - 1 - p) * T * x ^ p -
      ∑ a ∈ Finset.range (m - 1 - p), x ^ (a + p) * y ^ (m - 1 - p - 1 - a)) := by
  rw [mul_assoc, pow_mul_nilHecke h, mul_add, ← mul_assoc, hT, zero_mul, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [((hxy.pow_pow p (m - 1 - p))).eq, ← mul_assoc,
    show T * y ^ (m - 1 - p) = x ^ (m - 1 - p) * T -
      ∑ a ∈ Finset.range (m - 1 - p), x ^ a * y ^ (m - 1 - p - 1 - a) by
        rw [pow_mul_nilHecke h]; abel,
    sub_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_assoc, (hxy.pow_pow p _).symm.eq, ← mul_assoc, ← pow_add]

/-- A power of the other dot between two nilHecke crossings. -/
private lemma nilHecke_pow_nilHecke' (h : T * x - y * T = 1) (hxy : Commute x y) (hT : T * T = 0)
    (m : ℕ) :
    T * y ^ m * T = -∑ p ∈ Finset.range m, (y ^ (m - 1 - p) * T * y ^ p +
      ∑ a ∈ Finset.range (m - 1 - p), y ^ (a + p) * x ^ (m - 1 - p - 1 - a)) := by
  have h' : y * (-T) - (-T) * x = 1 := by rw [← h]; noncomm_ring
  have := nilHecke_pow_nilHecke h' hxy.symm (by simp [hT]) m
  simp only [mul_neg, neg_mul, neg_neg] at this
  rw [this, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun p _ => by abel

end nilHecke

omit [P.IsCyclic] in
/-- The dotted double crossings of two upward strands of one colour. -/
private lemma nilHecke_double (lam : X) (i : I) (m : ℕ) :
    ((presentation R P).Congr lam [pos i, pos i] [pos i, pos i]
      ((quiver R).slice k [] (crossUp i i) [] *
        (dotAt k R [] (pos i) [pos i] ^ m * (quiver R).slice k [] (crossUp i i) []))
      (∑ p ∈ Finset.range m, (dotAt k R [] (pos i) [pos i] ^ (m - 1 - p) *
        (quiver R).slice k [] (crossUp i i) [] * dotAt k R [] (pos i) [pos i] ^ p -
        ∑ a ∈ Finset.range (m - 1 - p), dotAt k R [] (pos i) [pos i] ^ (a + p) *
          dotAt k R [pos i] (pos i) [] ^ (m - 1 - p - 1 - a)))) ∧
    ((presentation R P).Congr lam [pos i, pos i] [pos i, pos i]
      ((quiver R).slice k [] (crossUp i i) [] *
        (dotAt k R [pos i] (pos i) [] ^ m * (quiver R).slice k [] (crossUp i i) []))
      (-∑ p ∈ Finset.range m, (dotAt k R [pos i] (pos i) [] ^ (m - 1 - p) *
        (quiver R).slice k [] (crossUp i i) [] * dotAt k R [pos i] (pos i) [] ^ p +
        ∑ a ∈ Finset.range (m - 1 - p), dotAt k R [pos i] (pos i) [] ^ (a + p) *
          dotAt k R [] (pos i) [pos i] ^ (m - 1 - p - 1 - a)))) := by
  let φ := (presentation R P).toEndRing lam [pos i, pos i]
  let T : (presentation R P).endDiagrams [pos i, pos i] :=
    ⟨(quiver R).slice k [] (crossUp i i) [], generator_mem_diagrams [] (crossUp i i) []⟩
  let x : (presentation R P).endDiagrams [pos i, pos i] :=
    ⟨dotAt k R [] (pos i) [pos i], generator_mem_diagrams [] (dot (pos i)) [pos i]⟩
  let y : (presentation R P).endDiagrams [pos i, pos i] :=
    ⟨dotAt k R [pos i] (pos i) [], generator_mem_diagrams [pos i] (dot (pos i)) []⟩
  have h₁ : φ x * φ T - φ T * φ y = 1 := by
    rw [← map_mul, ← map_mul, ← map_sub, ← map_one φ]
    exact (toEndRing_eq_iff _).2 (congr_of_localRelation (LocalRelation.nilHeckeLeft lam i))
  have h₂ : φ T * φ x - φ y * φ T = 1 := by
    rw [← map_mul, ← map_mul, ← map_sub, ← map_one φ]
    exact (toEndRing_eq_iff _).2 (congr_of_localRelation (LocalRelation.nilHeckeRight lam i))
  have hxy : Commute (φ x) (φ y) := by
    show _ = _
    rw [← map_mul, ← map_mul]
    exact (toEndRing_eq_iff _).2 (by simpa using dot_pow_comm lam (pos i) (pos i) 1 1)
  have hT : φ T * φ T = 0 := by
    rw [← map_mul, ← map_zero φ]
    refine (toEndRing_eq_iff _).2 ?_
    simpa [P.Q_self, KLR.evalPair] using
      congr_of_localRelation (LocalRelation.crossSquare (R := R) (P := P) lam i i)
  constructor
  · have h := nilHecke_pow_nilHecke h₁ hxy hT m
    simp only [← map_pow, ← map_mul, ← map_sum, ← map_sub, mul_assoc] at h
    have h' := (toEndRing_eq_iff _).1 h
    simpa [T, x, y, mul_assoc] using h'
  · have h := nilHecke_pow_nilHecke' h₂ hxy hT m
    simp only [← map_pow, ← map_mul, ← map_sum, ← map_add, ← map_neg, mul_assoc] at h
    have h' := (toEndRing_eq_iff _).1 h
    simpa [T, x, y, mul_assoc] using h'

variable (R P) in
/-- A clockwise circle of the colour of the strand moves right across it. -/
lemma clockwise_slide_self (lam : X) (i : I) (m : ℕ) :
    (presentation R P).Congr lam [pos i] [pos i]
      ((quiver R).whisker k [] [pos i] (clockwiseCircle k R i m))
      (-∑ p ∈ Finset.range m, (dotAt k R [] (pos i) [] ^ (m - 1 - p) *
          ((quiver R).slice k [pos i] (cup (pos i)) [] *
            (quiver R).slice k [] (crossUp i i) [neg i] *
            (quiver R).slice k [pos i] (cap (pos i)) []) * dotAt k R [] (pos i) [] ^ p -
          ∑ a ∈ Finset.range (m - 1 - p), dotAt k R [] (pos i) [] ^ (a + p) *
            (quiver R).whisker k [pos i] [] (clockwiseCircle k R i (m - 1 - p - 1 - a))) +
        ∑ a ∈ Finset.range (-R.coroot i lam).toNat,
          ∑ b ∈ Finset.range ((-R.coroot i lam).toNat - a),
            dotAt k R [] (pos i) [] ^ a * dotAt k R [] (pos i) [] ^ m *
              (quiver R).whisker k [pos i] []
                (clockwiseBubble k R i lam ((-R.coroot i lam).toNat - 1 - a - b)) *
              dotAt k R [] (pos i) [] ^ b) := by
  set N := (-R.coroot i lam).toNat with hN
  set U := (quiver R).slice k [] (cup (pos i)) [pos i] with hU
  set K := (quiver R).slice k [] (cap (pos i)) [pos i] with hK
  set d := dotAt k R [] (pos i) [neg i, pos i] with hd
  set d' := dotAt k R [] (pos i) [pos i, neg i] with hd'
  set e := dotAt k R [] (pos i) [] with he
  set A := (quiver R).whisker k [pos i] [] (crossFE k R i i) with hA
  set B := (quiver R).whisker k [pos i] [] (crossEF k R i i) with hB
  set U' := (quiver R).slice k [pos i] (cup (pos i)) [] with hU'
  set K' := (quiver R).slice k [pos i] (cap (pos i)) [] with hK'
  set A' := (quiver R).whisker k [] [neg i] ((quiver R).slice k [] (crossUp i i) []) with hA'
  have mU : U ∈ (quiver R).diagrams k [pos i] [pos i, neg i, pos i] :=
    generator_mem_diagrams [] (cup (pos i)) [pos i]
  have mK : K ∈ (quiver R).diagrams k [pos i, neg i, pos i] [pos i] :=
    generator_mem_diagrams [] (cap (pos i)) [pos i]
  have mA : A ∈ (quiver R).diagrams k [pos i, neg i, pos i] [pos i, pos i, neg i] := by
    simpa [hA, crossing] using
      whisker_mem_diagrams [pos i] [] (crossing_mem (k := k) (R := R) (neg i) (pos i))
  have mB : B ∈ (quiver R).diagrams k [pos i, pos i, neg i] [pos i, neg i, pos i] := by
    simpa [hB, crossing] using
      whisker_mem_diagrams [pos i] [] (crossing_mem (k := k) (R := R) (pos i) (neg i))
  have mU' : U' ∈ (quiver R).diagrams k [pos i] [pos i, pos i, neg i] :=
    generator_mem_diagrams [pos i] (cup (pos i)) []
  have mK' : K' ∈ (quiver R).diagrams k [pos i, pos i, neg i] [pos i] :=
    generator_mem_diagrams [pos i] (cap (pos i)) []
  have mA' : A' ∈ (quiver R).diagrams k [pos i, pos i, neg i] [pos i, pos i, neg i] := by
    simpa [hA', crossing] using
      whisker_mem_diagrams [] [neg i] (crossing_mem (k := k) (R := R) (pos i) (pos i))
  have md : d ^ m ∈ (quiver R).diagrams k [pos i, neg i, pos i] [pos i, neg i, pos i] :=
    pow_dotAt_mem_diagrams [] (pos i) [neg i, pos i] m
  have md' : d' ^ m ∈ (quiver R).diagrams k [pos i, pos i, neg i] [pos i, pos i, neg i] :=
    pow_dotAt_mem_diagrams [] (pos i) [pos i, neg i] m
  set S := ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range (N - a),
    dotAt k R [neg i] (pos i) [] ^ a * (quiver R).slice k [] (cap (neg i)) [] *
      clockwiseBubble k R i lam (N - 1 - a - b) *
      (quiver R).slice k [] (cup (neg i)) [] * dotAt k R [neg i] (pos i) [] ^ b with hS
  have hone : (presentation R P).Congr lam [pos i, neg i, pos i] [pos i, neg i, pos i] 1
      (-(A * B) + (quiver R).whisker k [pos i] [] S) := by
    have h : (presentation R P).Congr (lam + R.seqWeight []) [neg i, pos i] [neg i, pos i] 1
        (-(crossFE k R i i * crossEF k R i i) + S) := by
      simpa [hS, hN] using congr_of_localRelation
        (LocalRelation.decomposeFE (R := R) (P := P) (lam + R.seqWeight []) i)
    simpa [hA, hB] using h.whisker [pos i] []
  have hfork : (presentation R P).Congr lam [pos i] [pos i, pos i, neg i] (U * A) (U' * A') := by
    simpa [hU, hA, hU', hA', crossing] using (cup_pitchfork R P lam (pos i) (pos i)).symm
  have hfork' : (presentation R P).Congr lam [pos i, pos i, neg i] [pos i] (B * K) (A' * K') := by
    simpa [hK, hB, hK', hA', crossing] using (cap_pitchfork R P lam (pos i) (pos i)).symm
  have hslide : (presentation R P).Congr lam [pos i, neg i, pos i] [pos i, pos i, neg i]
      (d ^ m * A) (A * d' ^ m) := by
    simpa [hd, hd', hA, crossing, map_pow, whisker_slice, dotAt] using
      slide_strands (R := R) (P := P) (lam := lam) (u := []) (m := []) (v := [])
        (pow_dotAt_mem_diagrams (k := k) (R := R) [] (pos i) [] m)
        (crossing_mem (k := k) (R := R) (neg i) (pos i))
  refine (Congr.of_eq (show _ = U * d ^ m * 1 * K by
    simp [hU, hd, hK, clockwiseCircle, map_pow, whisker_slice, dotAt, mul_assoc])).trans
    (((Congr.mul_left (S := presentation R P) (mul_mem_diagrams mU md) hone).mul_right mK).trans ?_)
  rw [mul_add, add_mul, mul_neg, neg_mul]
  refine Congr.add ?_ ?_
  · -- the double crossing
    suffices h : (presentation R P).Congr lam [pos i] [pos i] (U * d ^ m * (A * B) * K)
        (∑ p ∈ Finset.range m, (e ^ (m - 1 - p) *
          (U' * (quiver R).slice k [] (crossUp i i) [neg i] * K') * e ^ p -
          ∑ a ∈ Finset.range (m - 1 - p), e ^ (a + p) *
            (quiver R).whisker k [pos i] [] (clockwiseCircle k R i (m - 1 - p - 1 - a)))) by
      simpa using (Congr.refl (S := presentation R P) (lam := lam) (x := [pos i]) (y := [pos i])
        (0 : (quiver R).DiagramAlgebra k)).sub h
    refine (Congr.of_eq (show U * d ^ m * (A * B) * K = U * (d ^ m * A) * (B * K) by
      simp [mul_assoc])).trans (((Congr.mul_left (S := presentation R P) mU hslide).mul_right
        (mul_mem_diagrams mB mK)).trans ((Congr.mul_left (S := presentation R P)
          (mul_mem_diagrams mU (mul_mem_diagrams mA md')) hfork').trans
            ((Congr.of_eq (show U * (A * d' ^ m) * (A' * K') = U * A * (d' ^ m * (A' * K')) by
              simp [mul_assoc])).trans
              ((hfork.mul_right (mul_mem_diagrams md' (mul_mem_diagrams mA' mK'))).trans ?_))))
    refine (Congr.of_eq (show _ = closeRight k R i i ((quiver R).slice k [] (crossUp i i) [] *
        (dotAt k R [] (pos i) [pos i] ^ m * (quiver R).slice k [] (crossUp i i) [])) by
      simp [closeRight_apply, hU', hA', hd', hK', map_pow, whisker_slice, dotAt,
        mul_assoc])).trans ?_
    refine (congr_closeRight (nilHecke_double _ i m).1).trans ?_
    rw [map_sum]
    refine Congr.sum_congr fun p _ => ?_
    rw [map_sub, map_sum]
    refine Congr.sub ((closeRight_dots lam i i _ _
      (generator_mem_diagrams [] (crossUp i i) [])).trans (Congr.of_eq ?_))
      (Congr.sum_congr fun a _ => closeRight_poly lam i i _ _)
    simp [closeRight_apply, hU', hK', he, whisker_slice, mul_assoc]
  · -- the bubbles
    rw [hS, map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Congr.sum_congr fun a _ => ?_
    rw [map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Congr.sum_congr fun b _ => ?_
    set Bub := clockwiseBubble k R i lam (N - 1 - a - b) with hBub
    set dr := dotAt k R [pos i, neg i] (pos i) [] with hdr
    set Kr := (quiver R).slice k [pos i] (cap (neg i)) [] with hKr
    set Ur := (quiver R).slice k [pos i] (cup (neg i)) [] with hUr
    have mdr : ∀ n, dr ^ n ∈
        (quiver R).diagrams k [pos i, neg i, pos i] [pos i, neg i, pos i] := fun n =>
      pow_dotAt_mem_diagrams [pos i, neg i] (pos i) [] n
    have me : ∀ n, e ^ n ∈ (quiver R).diagrams k [pos i] [pos i] := fun n =>
      pow_dotAt_mem_diagrams [] (pos i) [] n
    have mKr : Kr ∈ (quiver R).diagrams k [pos i, neg i, pos i] [pos i] :=
      generator_mem_diagrams [pos i] (cap (neg i)) []
    have mUr : Ur ∈ (quiver R).diagrams k [pos i] [pos i, neg i, pos i] :=
      generator_mem_diagrams [pos i] (cup (neg i)) []
    have mBub : (quiver R).whisker k [pos i] [] Bub ∈ (quiver R).diagrams k [pos i] [pos i] := by
      simpa using whisker_mem_diagrams [pos i] [] (homogeneousDiagrams_le _ _ _ _
        (clockwiseBubble_mem i lam (N - 1 - a - b)))
    have q₁ : (presentation R P).Congr lam [pos i, neg i, pos i] [pos i, neg i, pos i]
        (d ^ m * dr ^ a) (dr ^ a * d ^ m) := by
      simpa [hd, hdr, map_pow, whisker_slice, dotAt] using
        slide_strands (R := R) (P := P) (lam := lam) (u := []) (m := [neg i]) (v := [])
          (pow_dotAt_mem_diagrams (k := k) (R := R) [] (pos i) [] m)
          (pow_dotAt_mem_diagrams (k := k) (R := R) [] (pos i) [] a)
    have q₂ : (presentation R P).Congr lam [pos i, neg i, pos i] [pos i] (d ^ m * Kr)
        (Kr * e ^ m) := by
      simpa [hd, hKr, he, map_pow, whisker_slice, dotAt, Generator.source, Generator.target] using
        slide_slice_right (R := R) (P := P) (lam := lam) [] [] [] (cap (neg i))
          (pow_dotAt_mem_diagrams (k := k) (R := R) [] (pos i) [] m)
    have q₃ : (presentation R P).Congr lam [pos i] [pos i, neg i, pos i] (U * dr ^ a)
        (e ^ a * U) := by
      simpa [hU, hdr, he, map_pow, whisker_slice, dotAt, Generator.source, Generator.target] using
        slide_slice_left (R := R) (P := P) (lam := lam) [] [] [] (cup (pos i))
          (pow_dotAt_mem_diagrams (k := k) (R := R) [] (pos i) [] a)
    have q₄ : (presentation R P).Congr lam [pos i, neg i, pos i] [pos i] (dr ^ b * K)
        (K * e ^ b) := by
      simpa [hK, hdr, he, map_pow, whisker_slice, dotAt, Generator.source, Generator.target] using
        (slide_slice_left (R := R) (P := P) (lam := lam) [] [] [] (cap (pos i))
          (pow_dotAt_mem_diagrams (k := k) (R := R) [] (pos i) [] b)).symm
    have z₁ : (presentation R P).Congr lam [pos i] [pos i] (U * Kr) 1 := by
      simpa [hU, hKr] using zigzagLeft_whisker (R := R) (P := P) (lam := lam) [] [] (pos i)
    have z₂ : (presentation R P).Congr lam [pos i] [pos i] (Ur * K) 1 := by
      simpa [hUr, hK] using zigzagRight_whisker (R := R) (P := P) (lam := lam) [] [] (pos i)
    have tailm : (quiver R).whisker k [pos i] [] Bub * Ur * dr ^ b * K ∈
        (quiver R).diagrams k [pos i] [pos i] :=
      mul_mem_diagrams (mul_mem_diagrams (mul_mem_diagrams mBub mUr) (mdr b)) mK
    refine (Congr.of_eq (show _ = U * (d ^ m * dr ^ a) * Kr *
        ((quiver R).whisker k [pos i] [] Bub * Ur * dr ^ b * K) by
      simp [hU, hdr, hKr, hUr, hK, hBub, map_pow, whisker_slice, dotAt, mul_assoc])).trans ?_
    refine (((Congr.mul_left (S := presentation R P) mU q₁).mul_right mKr).mul_right tailm).trans
      ((Congr.of_eq (show _ = U * dr ^ a * (d ^ m * Kr) *
        ((quiver R).whisker k [pos i] [] Bub * Ur * dr ^ b * K) by simp [mul_assoc])).trans
        ((((Congr.mul_left (S := presentation R P) (mul_mem_diagrams mU (mdr a)) q₂).trans
          (q₃.mul_right (mul_mem_diagrams mKr (me m)))).mul_right tailm).trans ?_))
    refine (Congr.of_eq (show _ = e ^ a * (U * Kr) * (e ^ m *
        ((quiver R).whisker k [pos i] [] Bub * Ur * dr ^ b * K)) by simp [mul_assoc])).trans
      (((Congr.mul_left (S := presentation R P) (me a) z₁).mul_right
        (mul_mem_diagrams (me m) tailm)).trans ?_)
    refine (Congr.of_eq (show _ = e ^ a * e ^ m * (quiver R).whisker k [pos i] [] Bub *
        (Ur * (dr ^ b * K)) by simp [mul_assoc])).trans
      ((Congr.mul_left (S := presentation R P)
        (mul_mem_diagrams (mul_mem_diagrams (me a) (me m)) mBub)
        ((Congr.mul_left (S := presentation R P) mUr q₄).trans
          ((Congr.of_eq (mul_assoc _ _ _).symm).trans ((z₂.mul_right (me b)).trans
            (Congr.of_eq (one_mul _)))))).trans ?_)
    exact Congr.refl _

variable (R P) in
/-- A counterclockwise circle of the colour of the strand moves left across it. -/
lemma counterclockwise_slide_self (lam : X) (i : I) (m : ℕ) :
    (presentation R P).Congr lam [pos i] [pos i]
      ((quiver R).whisker k [pos i] [] (counterclockwiseCircle k R i m))
      ((∑ p ∈ Finset.range m, (dotAt k R [] (pos i) [] ^ (m - 1 - p) *
          ((quiver R).slice k [] (cup (neg i)) [pos i] *
            (quiver R).slice k [neg i] (crossUp i i) [] *
            (quiver R).slice k [] (cap (neg i)) [pos i]) * dotAt k R [] (pos i) [] ^ p +
          ∑ a ∈ Finset.range (m - 1 - p), dotAt k R [] (pos i) [] ^ (a + p) *
            (quiver R).whisker k [] [pos i]
              (counterclockwiseCircle k R i (m - 1 - p - 1 - a)))) +
        ∑ a ∈ Finset.range (R.coroot i (lam + R.root i)).toNat,
          ∑ b ∈ Finset.range ((R.coroot i (lam + R.root i)).toNat - a),
            dotAt k R [] (pos i) [] ^ a * dotAt k R [] (pos i) [] ^ m *
              (quiver R).whisker k [] [pos i] (counterclockwiseBubble k R i (lam + R.root i)
                ((R.coroot i (lam + R.root i)).toNat - 1 - a - b)) *
              dotAt k R [] (pos i) [] ^ b) := by
  set N := (R.coroot i (lam + R.root i)).toNat with hN
  set U := (quiver R).slice k [pos i] (cup (neg i)) [] with hU
  set K := (quiver R).slice k [pos i] (cap (neg i)) [] with hK
  set d := dotAt k R [pos i, neg i] (pos i) [] with hd
  set d' := dotAt k R [neg i, pos i] (pos i) [] with hd'
  set e := dotAt k R [] (pos i) [] with he
  set A := (quiver R).whisker k [] [pos i] (crossEF k R i i) with hA
  set B := (quiver R).whisker k [] [pos i] (crossFE k R i i) with hB
  set U' := (quiver R).slice k [] (cup (neg i)) [pos i] with hU'
  set K' := (quiver R).slice k [] (cap (neg i)) [pos i] with hK'
  set A' := (quiver R).whisker k [neg i] [] ((quiver R).slice k [] (crossUp i i) []) with hA'
  have mU : U ∈ (quiver R).diagrams k [pos i] [pos i, neg i, pos i] :=
    generator_mem_diagrams [pos i] (cup (neg i)) []
  have mK : K ∈ (quiver R).diagrams k [pos i, neg i, pos i] [pos i] :=
    generator_mem_diagrams [pos i] (cap (neg i)) []
  have mA : A ∈ (quiver R).diagrams k [pos i, neg i, pos i] [neg i, pos i, pos i] := by
    simpa [hA, crossing] using
      whisker_mem_diagrams [] [pos i] (crossing_mem (k := k) (R := R) (pos i) (neg i))
  have mB : B ∈ (quiver R).diagrams k [neg i, pos i, pos i] [pos i, neg i, pos i] := by
    simpa [hB, crossing] using
      whisker_mem_diagrams [] [pos i] (crossing_mem (k := k) (R := R) (neg i) (pos i))
  have mK' : K' ∈ (quiver R).diagrams k [neg i, pos i, pos i] [pos i] :=
    generator_mem_diagrams [] (cap (neg i)) [pos i]
  have mA' : A' ∈ (quiver R).diagrams k [neg i, pos i, pos i] [neg i, pos i, pos i] := by
    simpa [hA', crossing] using
      whisker_mem_diagrams [neg i] [] (crossing_mem (k := k) (R := R) (pos i) (pos i))
  have md : d ^ m ∈ (quiver R).diagrams k [pos i, neg i, pos i] [pos i, neg i, pos i] :=
    pow_dotAt_mem_diagrams [pos i, neg i] (pos i) [] m
  have md' : d' ^ m ∈ (quiver R).diagrams k [neg i, pos i, pos i] [neg i, pos i, pos i] :=
    pow_dotAt_mem_diagrams [neg i, pos i] (pos i) [] m
  set S := ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range (N - a),
    dotAt k R [] (pos i) [neg i] ^ a * (quiver R).slice k [] (cap (pos i)) [] *
      counterclockwiseBubble k R i (lam + R.root i) (N - 1 - a - b) *
      (quiver R).slice k [] (cup (pos i)) [] * dotAt k R [] (pos i) [neg i] ^ b with hS
  have hone : (presentation R P).Congr lam [pos i, neg i, pos i] [pos i, neg i, pos i] 1
      (-(A * B) + (quiver R).whisker k [] [pos i] S) := by
    have h : (presentation R P).Congr (lam + R.seqWeight [pos i]) [pos i, neg i] [pos i, neg i] 1
        (-(crossEF k R i i * crossFE k R i i) + S) := by
      simpa [hS, hN] using congr_of_localRelation
        (LocalRelation.decomposeEF (R := R) (P := P) (lam + R.seqWeight [pos i]) i)
    simpa [hA, hB] using h.whisker [] [pos i]
  have hfork : (presentation R P).Congr lam [pos i] [neg i, pos i, pos i] (U * A) (U' * A') := by
    simpa [hU, hA, hU', hA', crossing] using cup_pitchfork R P lam (pos i) (neg i)
  have hfork' : (presentation R P).Congr lam [neg i, pos i, pos i] [pos i] (B * K) (A' * K') := by
    simpa [hK, hB, hK', hA', crossing] using cap_pitchfork R P lam (pos i) (neg i)
  have hslide : (presentation R P).Congr lam [pos i, neg i, pos i] [neg i, pos i, pos i]
      (d ^ m * A) (A * d' ^ m) := by
    simpa [hd, hd', hA, crossing, map_pow, whisker_slice, dotAt] using
      (slide_strands (R := R) (P := P) (lam := lam) (u := []) (m := []) (v := [])
        (crossing_mem (k := k) (R := R) (pos i) (neg i))
        (pow_dotAt_mem_diagrams (k := k) (R := R) [] (pos i) [] m)).symm
  refine (Congr.of_eq (show _ = U * d ^ m * 1 * K by
    simp [hU, hd, hK, counterclockwiseCircle, map_pow, whisker_slice, dotAt, mul_assoc])).trans
    (((Congr.mul_left (S := presentation R P) (mul_mem_diagrams mU md) hone).mul_right mK).trans ?_)
  rw [mul_add, add_mul, mul_neg, neg_mul]
  refine Congr.add ?_ ?_
  · -- the double crossing
    suffices h : (presentation R P).Congr lam [pos i] [pos i] (U * d ^ m * (A * B) * K)
        (-∑ p ∈ Finset.range m, (e ^ (m - 1 - p) *
          (U' * (quiver R).slice k [neg i] (crossUp i i) [] * K') * e ^ p +
          ∑ a ∈ Finset.range (m - 1 - p), e ^ (a + p) *
            (quiver R).whisker k [] [pos i]
              (counterclockwiseCircle k R i (m - 1 - p - 1 - a)))) by
      simpa using (Congr.refl (S := presentation R P) (lam := lam) (x := [pos i]) (y := [pos i])
        (0 : (quiver R).DiagramAlgebra k)).sub h
    refine (Congr.of_eq (show U * d ^ m * (A * B) * K = U * (d ^ m * A) * (B * K) by
      simp [mul_assoc])).trans (((Congr.mul_left (S := presentation R P) mU hslide).mul_right
        (mul_mem_diagrams mB mK)).trans ((Congr.mul_left (S := presentation R P)
          (mul_mem_diagrams mU (mul_mem_diagrams mA md')) hfork').trans
            ((Congr.of_eq (show U * (A * d' ^ m) * (A' * K') = U * A * (d' ^ m * (A' * K')) by
              simp [mul_assoc])).trans
              ((hfork.mul_right (mul_mem_diagrams md' (mul_mem_diagrams mA' mK'))).trans ?_))))
    refine (Congr.of_eq (show _ = closeLeft k R i i ((quiver R).slice k [] (crossUp i i) [] *
        (dotAt k R [pos i] (pos i) [] ^ m * (quiver R).slice k [] (crossUp i i) [])) by
      simp [closeLeft_apply, hU', hA', hd', hK', map_pow, whisker_slice, dotAt,
        mul_assoc])).trans ?_
    refine (congr_closeLeft (nilHecke_double lam i m).2).trans ?_
    rw [map_neg, map_sum]
    refine (Congr.refl (0 : (quiver R).DiagramAlgebra k)).sub (Congr.sum_congr fun p _ => ?_)
      |> fun h => by simpa using h
    refine Congr.add ((closeLeft_dots lam i i _ _
      (generator_mem_diagrams [] (crossUp i i) [])).trans (Congr.of_eq ?_))
      (Congr.sum_congr fun a _ => ?_)
    · simp [closeLeft_apply, hU', hK', he, whisker_slice, mul_assoc]
    · refine (congr_closeLeft (dot_pow_comm lam _ _ _ _).symm).trans
        ((closeLeft_poly lam i i _ _).trans ?_)
      simpa [he, map_pow, whisker_slice, dotAt] using slide_strands (R := R) (P := P) (lam := lam)
          (u := [])
        (m := []) (v := []) (counterclockwiseCircle_mem_diagrams (k := k) (R := R) i _)
        (pow_dotAt_mem_diagrams (k := k) (R := R) [] (pos i) [] _)
  · -- the bubbles
    rw [hS, map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Congr.sum_congr fun a _ => ?_
    rw [map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Congr.sum_congr fun b _ => ?_
    set Bub := counterclockwiseBubble k R i (lam + R.root i) (N - 1 - a - b) with hBub
    set dl := dotAt k R [] (pos i) [neg i, pos i] with hdl
    set Kl := (quiver R).slice k [] (cap (pos i)) [pos i] with hKl
    set Ul := (quiver R).slice k [] (cup (pos i)) [pos i] with hUl
    have mdl : ∀ n, dl ^ n ∈
        (quiver R).diagrams k [pos i, neg i, pos i] [pos i, neg i, pos i] := fun n =>
      pow_dotAt_mem_diagrams [] (pos i) [neg i, pos i] n
    have me : ∀ n, e ^ n ∈ (quiver R).diagrams k [pos i] [pos i] := fun n =>
      pow_dotAt_mem_diagrams [] (pos i) [] n
    have mKl : Kl ∈ (quiver R).diagrams k [pos i, neg i, pos i] [pos i] :=
      generator_mem_diagrams [] (cap (pos i)) [pos i]
    have mUl : Ul ∈ (quiver R).diagrams k [pos i] [pos i, neg i, pos i] :=
      generator_mem_diagrams [] (cup (pos i)) [pos i]
    have mBub : (quiver R).whisker k [] [pos i] Bub ∈ (quiver R).diagrams k [pos i] [pos i] := by
      simpa using whisker_mem_diagrams [] [pos i] (homogeneousDiagrams_le _ _ _ _
        (counterclockwiseBubble_mem i (lam + R.root i) (N - 1 - a - b)))
    have q₁ : (presentation R P).Congr lam [pos i, neg i, pos i] [pos i, neg i, pos i]
        (d ^ m * dl ^ a) (dl ^ a * d ^ m) := by
      simpa [hd, hdl, map_pow, whisker_slice, dotAt] using
        (slide_strands (R := R) (P := P) (lam := lam) (u := []) (m := [neg i]) (v := [])
          (pow_dotAt_mem_diagrams (k := k) (R := R) [] (pos i) [] a)
          (pow_dotAt_mem_diagrams (k := k) (R := R) [] (pos i) [] m)).symm
    have q₂ : (presentation R P).Congr lam [pos i, neg i, pos i] [pos i] (d ^ m * Kl)
        (Kl * e ^ m) := by
      simpa [hd, hKl, he, map_pow, whisker_slice, dotAt, Generator.source, Generator.target] using
        (slide_slice_left (R := R) (P := P) (lam := lam) [] [] [] (cap (pos i))
          (pow_dotAt_mem_diagrams (k := k) (R := R) [] (pos i) [] m)).symm
    have q₃ : (presentation R P).Congr lam [pos i] [pos i, neg i, pos i] (U * dl ^ a)
        (e ^ a * U) := by
      simpa [hU, hdl, he, map_pow, whisker_slice, dotAt, Generator.source, Generator.target] using
        (slide_slice_right (R := R) (P := P) (lam := lam) [] [] [] (cup (neg i))
          (pow_dotAt_mem_diagrams (k := k) (R := R) [] (pos i) [] a)).symm
    have q₄ : (presentation R P).Congr lam [pos i, neg i, pos i] [pos i] (dl ^ b * K)
        (K * e ^ b) := by
      simpa [hK, hdl, he, map_pow, whisker_slice, dotAt, Generator.source, Generator.target] using
        slide_slice_right (R := R) (P := P) (lam := lam) [] [] [] (cap (neg i))
          (pow_dotAt_mem_diagrams (k := k) (R := R) [] (pos i) [] b)
    have z₁ : (presentation R P).Congr lam [pos i] [pos i] (U * Kl) 1 := by
      simpa [hU, hKl] using zigzagRight_whisker (R := R) (P := P) (lam := lam) [] [] (pos i)
    have z₂ : (presentation R P).Congr lam [pos i] [pos i] (Ul * K) 1 := by
      simpa [hUl, hK] using zigzagLeft_whisker (R := R) (P := P) (lam := lam) [] [] (pos i)
    have tailm : (quiver R).whisker k [] [pos i] Bub * Ul * dl ^ b * K ∈
        (quiver R).diagrams k [pos i] [pos i] :=
      mul_mem_diagrams (mul_mem_diagrams (mul_mem_diagrams mBub mUl) (mdl b)) mK
    refine (Congr.of_eq (show _ = U * (d ^ m * dl ^ a) * Kl *
        ((quiver R).whisker k [] [pos i] Bub * Ul * dl ^ b * K) by
      simp [hU, hdl, hKl, hUl, hK, hBub, map_pow, whisker_slice, dotAt, mul_assoc])).trans ?_
    refine (((Congr.mul_left (S := presentation R P) mU q₁).mul_right mKl).mul_right tailm).trans
      ((Congr.of_eq (show _ = U * dl ^ a * (d ^ m * Kl) *
        ((quiver R).whisker k [] [pos i] Bub * Ul * dl ^ b * K) by simp [mul_assoc])).trans
        ((((Congr.mul_left (S := presentation R P) (mul_mem_diagrams mU (mdl a)) q₂).trans
          (q₃.mul_right (mul_mem_diagrams mKl (me m)))).mul_right tailm).trans ?_))
    refine (Congr.of_eq (show _ = e ^ a * (U * Kl) * (e ^ m *
        ((quiver R).whisker k [] [pos i] Bub * Ul * dl ^ b * K)) by simp [mul_assoc])).trans
      (((Congr.mul_left (S := presentation R P) (me a) z₁).mul_right
        (mul_mem_diagrams (me m) tailm)).trans ?_)
    refine (Congr.of_eq (show _ = e ^ a * e ^ m * (quiver R).whisker k [] [pos i] Bub *
        (Ul * (dl ^ b * K)) by simp [mul_assoc])).trans
      ((Congr.mul_left (S := presentation R P)
        (mul_mem_diagrams (mul_mem_diagrams (me a) (me m)) mBub)
        ((Congr.mul_left (S := presentation R P) mUl q₄).trans
          ((Congr.of_eq (mul_assoc _ _ _).symm).trans ((z₂.mul_right (me b)).trans
            (Congr.of_eq (one_mul _)))))).trans ?_)
    exact Congr.refl _

/-! ### The closed braid relation -/

variable (k R) in
/-- An endomorphism of `E_i E_j E_i` with the last strand closed on the right. -/
private def closeLast (i j : I) : (quiver R).DiagramAlgebra k →ₗ[k] (quiver R).DiagramAlgebra k :=
  LinearMap.mulLeft k ((quiver R).slice k [pos i, pos j] (cup (pos i)) []) ∘ₗ
    LinearMap.mulRight k ((quiver R).slice k [pos i, pos j] (cap (pos i)) []) ∘ₗ
      ((quiver R).whisker k [] [neg i]).toLinearMap

private lemma closeLast_apply (i j : I) (a : (quiver R).DiagramAlgebra k) :
    closeLast k R i j a = (quiver R).slice k [pos i, pos j] (cup (pos i)) [] *
      ((quiver R).whisker k [] [neg i] a *
        (quiver R).slice k [pos i, pos j] (cap (pos i)) []) :=
  rfl

omit [P.IsCyclic] in
private lemma congr_closeLast {i j : I}
    (h : (presentation R P).Congr (lam + R.seqWeight [neg i]) [pos i, pos j, pos i]
      [pos i, pos j, pos i] a b) :
    (presentation R P).Congr lam [pos i, pos j] [pos i, pos j] (closeLast k R i j a)
      (closeLast k R i j b) := by
  rw [closeLast_apply, closeLast_apply]
  refine Congr.mul_left (S := presentation R P) (y := [pos i, pos j, pos i, neg i]) ?_
    (Congr.mul_right (S := presentation R P) (y := [pos i, pos j, pos i, neg i]) ?_ ?_)
  · exact generator_mem_diagrams [pos i, pos j] (cup (pos i)) []
  · simpa using h.whisker [] [neg i]
  · exact generator_mem_diagrams [pos i, pos j] (cap (pos i)) []

omit [P.IsCyclic] in
private lemma closeLast_poly (lam : X) (i j : I) (r q b : ℕ) :
    (presentation R P).Congr lam [pos i, pos j] [pos i, pos j]
      (closeLast k R i j (dotAt k R [] (pos i) [pos j, pos i] ^ r *
        dotAt k R [pos i, pos j] (pos i) [] ^ q * dotAt k R [pos i] (pos j) [pos i] ^ b))
      (dotAt k R [] (pos i) [pos j] ^ r * dotAt k R [pos i] (pos j) [] ^ b *
        (quiver R).whisker k [pos i, pos j] [] (clockwiseCircle k R i q)) := by
  set U := (quiver R).slice k [pos i, pos j] (cup (pos i)) [] with hU
  set K := (quiver R).slice k [pos i, pos j] (cap (pos i)) [] with hK
  set x := dotAt k R [] (pos i) [pos j, pos i, neg i] with hx
  set y := dotAt k R [pos i] (pos j) [pos i, neg i] with hy
  set z := dotAt k R [pos i, pos j] (pos i) [neg i] with hz
  set e := dotAt k R [] (pos i) [pos j] with he
  set f := dotAt k R [pos i] (pos j) [] with hf
  have mz : ∀ n, z ^ n ∈ (quiver R).diagrams k [pos i, pos j, pos i, neg i]
      [pos i, pos j, pos i, neg i] := fun n =>
    pow_dotAt_mem_diagrams [pos i, pos j] (pos i) [neg i] n
  have my : y ^ b ∈ (quiver R).diagrams k [pos i, pos j, pos i, neg i]
      [pos i, pos j, pos i, neg i] := pow_dotAt_mem_diagrams [pos i] (pos j) [pos i, neg i] b
  have mK : K ∈ (quiver R).diagrams k [pos i, pos j, pos i, neg i] [pos i, pos j] :=
    generator_mem_diagrams [pos i, pos j] (cap (pos i)) []
  have mU : U ∈ (quiver R).diagrams k [pos i, pos j] [pos i, pos j, pos i, neg i] :=
    generator_mem_diagrams [pos i, pos j] (cup (pos i)) []
  have me : e ^ r ∈ (quiver R).diagrams k [pos i, pos j] [pos i, pos j] :=
    pow_dotAt_mem_diagrams [] (pos i) [pos j] r
  have h₁ : (presentation R P).Congr lam [pos i, pos j] [pos i, pos j, pos i, neg i] (U * x ^ r)
      (e ^ r * U) := by
    simpa [hU, hx, he, map_pow, whisker_slice, dotAt, Generator.source, Generator.target] using
      (slide_slice_right (R := R) (P := P) (lam := lam) [] [pos j] [] (cup (pos i))
        (pow_dotAt_mem_diagrams (k := k) (R := R) [] (pos i) [] r)).symm
  have h₂ : (presentation R P).Congr lam [pos i, pos j, pos i, neg i] [pos i, pos j, pos i, neg i]
      (z ^ q * y ^ b) (y ^ b * z ^ q) := by
    simpa [hy, hz, map_pow, whisker_slice, dotAt] using
      (slide_strands (R := R) (P := P) (lam := lam) (u := [pos i]) (m := []) (v := [neg i])
        (pow_dotAt_mem_diagrams (k := k) (R := R) [] (pos j) [] b)
        (pow_dotAt_mem_diagrams (k := k) (R := R) [] (pos i) [] q)).symm
  have h₃ : (presentation R P).Congr lam [pos i, pos j] [pos i, pos j, pos i, neg i] (U * y ^ b)
      (f ^ b * U) := by
    simpa [hU, hy, hf, map_pow, whisker_slice, dotAt, Generator.source, Generator.target] using
      (slide_slice_right (R := R) (P := P) (lam := lam) [pos i] [] [] (cup (pos i))
        (pow_dotAt_mem_diagrams (k := k) (R := R) [] (pos j) [] b)).symm
  refine (Congr.of_eq (show _ = U * x ^ r * (z ^ q * y ^ b * K) by
    simp [closeLast_apply, hU, hx, hy, hz, hK, map_pow, whisker_slice, dotAt, mul_assoc])).trans
    ((h₁.mul_right (mul_mem_diagrams (mul_mem_diagrams (mz q) my) mK)).trans ?_)
  refine (Congr.mul_left (S := presentation R P) (mul_mem_diagrams me mU)
    (h₂.mul_right mK)).trans ((Congr.of_eq (show _ = e ^ r * (U * y ^ b) * (z ^ q * K) by
      simp [mul_assoc])).trans (((Congr.mul_left (S := presentation R P) me h₃).mul_right
        (mul_mem_diagrams (mz q) mK)).trans (Congr.of_eq ?_)))
  simp [he, hf, hU, hz, hK, clockwiseCircle, map_pow, whisker_slice, dotAt, mul_assoc]

variable (R P) in
/-- The braid relation of `E_i E_j E_i` with both outer strands closed, `m` dots on the left
closure, at a weight with `⟨h_i, λ⟩ ≥ 1`. -/
lemma braid_closure (lam : X) {i j : I} (hij : i ≠ j) (hn : 1 ≤ R.coroot i lam) (m : ℕ) :
    (presentation R P).Congr lam [pos j] [pos j]
      (-(quiver R).whisker k [] [pos j] (figureEight k R i m))
      (∑ e ∈ (P.Q i j).support, MvPolynomial.coeff e (P.Q i j) • ∑ r ∈ Finset.range (e 0),
        (quiver R).whisker k [] [pos j] (counterclockwiseCircle k R i (r + m)) *
          dotAt k R [] (pos j) [] ^ e 1 *
            (quiver R).whisker k [pos j] [] (clockwiseCircle k R i (e 0 - 1 - r))) := by
  set curl := (quiver R).slice k [pos i] (cup (pos i)) [] *
    (quiver R).slice k [] (crossUp i i) [neg i] * (quiver R).slice k [pos i] (cap (pos i)) []
    with hcurl
  set U := (quiver R).slice k [pos i, pos j] (cup (pos i)) [] with hU
  set K := (quiver R).slice k [pos i, pos j] (cap (pos i)) [] with hK
  set T₁ := (quiver R).slice k [] (crossUp i j) [pos i] *
    (quiver R).slice k [pos j] (crossUp i i) [] * (quiver R).slice k [] (crossUp j i) [pos i]
    with hT₁
  set T₂ := (quiver R).slice k [pos i] (crossUp j i) [] *
    (quiver R).slice k [] (crossUp i i) [pos j] * (quiver R).slice k [pos i] (crossUp i j) []
    with hT₂
  -- the first side has an empty curl
  have hz : (presentation R P).Congr lam [pos i, pos j] [pos i, pos j] (closeLast k R i j T₁) 0 :=
      by
    set U₁ := (quiver R).slice k [pos j, pos i] (cup (pos i)) [] with hU₁
    set K₁ := (quiver R).slice k [pos j, pos i] (cap (pos i)) [] with hK₁
    set Y₁ := (quiver R).slice k [] (crossUp i j) [pos i, neg i] with hY₁
    set Z := (quiver R).slice k [pos j] (crossUp i i) [neg i] with hZ
    set Y₂ := (quiver R).slice k [] (crossUp j i) [pos i, neg i] with hY₂
    have h₁ : (presentation R P).Congr lam [pos i, pos j] [pos j, pos i, pos i, neg i] (U * Y₁)
        ((quiver R).slice k [] (crossUp i j) [] * U₁) := by
      simpa [hU, hY₁, hU₁, Generator.source, Generator.target] using
        (slide_slices (R := R) (P := P) (lam := lam) [] [] [] (crossUp i j) (cup (pos i))).symm
    have h₂ : (presentation R P).Congr lam [pos j, pos i, pos i, neg i] [pos i, pos j] (Y₂ * K)
        (K₁ * (quiver R).slice k [] (crossUp j i) []) := by
      simpa [hK, hY₂, hK₁, Generator.source, Generator.target] using
        slide_slices (R := R) (P := P) (lam := lam) [] [] [] (crossUp j i) (cap (pos i))
    have hc : (presentation R P).Congr (lam + R.seqWeight []) [pos i] [pos i] curl 0 := by
      have h := congr_of_localRelation
        (LocalRelation.curlRight (R := R) (P := P) (lam + R.seqWeight []) i)
      have h0 : (1 - R.coroot i lam).toNat = 0 := by omega
      simpa [hcurl, h0] using h
    have hc' : (presentation R P).Congr lam [pos j, pos i] [pos j, pos i] (U₁ * Z * K₁) 0 := by
      simpa [hcurl, hU₁, hZ, hK₁, whisker_slice, mul_assoc] using hc.whisker [pos j] []
    have mZ : Z ∈ (quiver R).diagrams k [pos j, pos i, pos i, neg i]
        [pos j, pos i, pos i, neg i] := generator_mem_diagrams [pos j] (crossUp i i) [neg i]
    have mY₂ : Y₂ ∈ (quiver R).diagrams k [pos j, pos i, pos i, neg i]
        [pos i, pos j, pos i, neg i] := generator_mem_diagrams [] (crossUp j i) [pos i, neg i]
    have mK : K ∈ (quiver R).diagrams k [pos i, pos j, pos i, neg i] [pos i, pos j] :=
      generator_mem_diagrams [pos i, pos j] (cap (pos i)) []
    have mX : (quiver R).slice k [] (crossUp i j) [] ∈
        (quiver R).diagrams k [pos i, pos j] [pos j, pos i] :=
      generator_mem_diagrams [] (crossUp i j) []
    have mU₁ : U₁ ∈ (quiver R).diagrams k [pos j, pos i] [pos j, pos i, pos i, neg i] :=
      generator_mem_diagrams [pos j, pos i] (cup (pos i)) []
    refine (Congr.of_eq (show _ = U * Y₁ * (Z * (Y₂ * K)) by
      simp [closeLast_apply, hT₁, hU, hK, hY₁, hZ, hY₂, whisker_slice, mul_assoc])).trans
      ((h₁.mul_right (mul_mem_diagrams mZ (mul_mem_diagrams mY₂ mK))).trans
        ((Congr.mul_left (S := presentation R P) (mul_mem_diagrams mX mU₁)
          (Congr.mul_left (S := presentation R P) mZ h₂)).trans ?_))
    refine (Congr.of_eq (show _ = (quiver R).slice k [] (crossUp i j) [] * (U₁ * Z * K₁) *
      (quiver R).slice k [] (crossUp j i) [] by simp [mul_assoc])).trans
      (((Congr.mul_left (S := presentation R P) mX hc').mul_right
        (generator_mem_diagrams [] (crossUp j i) [])).trans (Congr.of_eq (by simp)))
  -- the second side is a curl next to the strand
  have hs : (presentation R P).Congr lam [pos i, pos j] [pos i, pos j] (closeLast k R i j T₂)
      ((quiver R).whisker k [] [pos j] curl) := by
    set V₁ := (quiver R).slice k [pos i, pos i] (crossUp j i) [neg i] with hV₁
    set F₁ := (quiver R).whisker k [pos i, pos i] [] (crossFE k R i j) with hF₁
    set F₂ := (quiver R).whisker k [pos i, pos i] [] (crossEF k R j i) with hF₂
    set W := (quiver R).slice k [] (crossUp i i) [neg i, pos j] with hW
    set U₂ := (quiver R).slice k [pos i] (cup (pos i)) [pos j] with hU₂
    set K₂ := (quiver R).slice k [pos i] (cap (pos i)) [pos j] with hK₂
    set A₁ := (quiver R).slice k [pos i] (crossUp j i) [neg i] with hA₁
    set A₂ := (quiver R).slice k [pos i] (crossUp i j) [neg i] with hA₂
    set Z := (quiver R).slice k [] (crossUp i i) [pos j, neg i] with hZ
    have h₁ : (presentation R P).Congr lam [pos i, pos j] [pos i, pos i, pos j, neg i] (U * A₁)
        (U₂ * F₁) := by
      simpa [hU, hA₁, hU₂, hF₁, crossing, whisker_slice, whisker_whisker] using
        (cup_pitchfork R P (lam + R.seqWeight []) (pos j) (pos i)).whisker [pos i] []
    have h₂ : (presentation R P).Congr lam [pos i, pos i, pos j, neg i] [pos i, pos j] (A₂ * K)
        (F₂ * K₂) := by
      simpa [hK, hA₂, hK₂, hF₂, crossing, whisker_slice, whisker_whisker] using
        (cap_pitchfork R P (lam + R.seqWeight []) (pos j) (pos i)).whisker [pos i] []
    have h₃ : (presentation R P).Congr lam [pos i, pos i, neg i, pos j] [pos i, pos i, pos j, neg i]
        (F₁ * Z) (W * F₁) := by
      simpa [hF₁, hW, hZ, crossing, Generator.source, Generator.target] using
        (slide_slice_left (R := R) (P := P) (lam := lam) [] [] [] (crossUp i i)
          (crossing_mem (k := k) (R := R) (neg i) (pos j))).symm
    have h₄ : (presentation R P).Congr lam [pos i, pos i, neg i, pos j] [pos i, pos i, neg i, pos j]
        (F₁ * F₂) 1 := by
      have h : (presentation R P).Congr (lam + R.seqWeight []) [neg i, pos j] [neg i, pos j]
          (crossFE k R i j * crossEF k R j i) 1 := by
        simpa using congr_of_localRelation
          (LocalRelation.mixedFE (R := R) (P := P) (lam + R.seqWeight []) hij)
      simpa [hF₁, hF₂] using h.whisker [pos i, pos i] []
    have mU₂ : U₂ ∈ (quiver R).diagrams k [pos i, pos j] [pos i, pos i, neg i, pos j] :=
      generator_mem_diagrams [pos i] (cup (pos i)) [pos j]
    have mK₂ : K₂ ∈ (quiver R).diagrams k [pos i, pos i, neg i, pos j] [pos i, pos j] :=
      generator_mem_diagrams [pos i] (cap (pos i)) [pos j]
    have mW : W ∈ (quiver R).diagrams k [pos i, pos i, neg i, pos j] [pos i, pos i, neg i, pos j] :=
      generator_mem_diagrams [] (crossUp i i) [neg i, pos j]
    have mZ : Z ∈ (quiver R).diagrams k [pos i, pos i, pos j, neg i] [pos i, pos i, pos j, neg i] :=
      generator_mem_diagrams [] (crossUp i i) [pos j, neg i]
    have mA₂ : A₂ ∈ (quiver R).diagrams k [pos i, pos i, pos j, neg i]
        [pos i, pos j, pos i, neg i] := generator_mem_diagrams [pos i] (crossUp i j) [neg i]
    have mK : K ∈ (quiver R).diagrams k [pos i, pos j, pos i, neg i] [pos i, pos j] :=
      generator_mem_diagrams [pos i, pos j] (cap (pos i)) []
    have mF₁ : F₁ ∈ (quiver R).diagrams k [pos i, pos i, neg i, pos j]
        [pos i, pos i, pos j, neg i] := by
      simpa [hF₁, crossing] using
        whisker_mem_diagrams [pos i, pos i] [] (crossing_mem (k := k) (R := R) (neg i) (pos j))
    have mF₂ : F₂ ∈ (quiver R).diagrams k [pos i, pos i, pos j, neg i]
        [pos i, pos i, neg i, pos j] := by
      simpa [hF₂, crossing] using
        whisker_mem_diagrams [pos i, pos i] [] (crossing_mem (k := k) (R := R) (pos j) (neg i))
    refine (Congr.of_eq (show _ = U * A₁ * (Z * (A₂ * K)) by
      simp [closeLast_apply, hT₂, hU, hK, hA₁, hZ, hA₂, whisker_slice, mul_assoc])).trans
      ((h₁.mul_right (mul_mem_diagrams mZ (mul_mem_diagrams mA₂ mK))).trans
        ((Congr.mul_left (S := presentation R P) (mul_mem_diagrams mU₂ mF₁)
          (Congr.mul_left (S := presentation R P) mZ h₂)).trans ?_))
    refine (Congr.of_eq (show _ = U₂ * (F₁ * Z) * (F₂ * K₂) by simp [mul_assoc])).trans
      (((Congr.mul_left (S := presentation R P) mU₂ h₃).mul_right
        (mul_mem_diagrams mF₂ mK₂)).trans ?_)
    refine (Congr.of_eq (show _ = U₂ * W * (F₁ * F₂) * K₂ by simp [mul_assoc])).trans
      (((Congr.mul_left (S := presentation R P) (mul_mem_diagrams mU₂ mW) h₄).mul_right mK₂).trans
        (Congr.of_eq ?_))
    simp [hcurl, hU₂, hW, hK₂, whisker_slice, mul_assoc]
  have hbraid : (presentation R P).Congr (lam + R.seqWeight [neg i]) [pos i, pos j, pos i]
      [pos i, pos j, pos i] (T₁ - T₂)
      (KLR.dividedDiff (P.Q i j) (dotAt k R [] (pos i) [pos j, pos i])
        (dotAt k R [pos i] (pos j) [pos i]) (dotAt k R [pos i, pos j] (pos i) [])) :=
    congr_of_localRelation (LocalRelation.braidDifference (R := R) (P := P) _ hij)
  have h := congr_closeLast hbraid
  rw [map_sub] at h
  have hl := (hz.sub hs).symm.trans h
  rw [zero_sub] at hl
  have hm : dotAt k R [] (pos i) [pos j] ^ m ∈
      (quiver R).diagrams k [pos i, pos j] [pos i, pos j] :=
    pow_dotAt_mem_diagrams [] (pos i) [pos j] m
  have hc := congr_closeLeft (hl.mul_right hm)
  refine ((Congr.of_eq ?_).trans hc).trans ?_
  · rw [neg_mul, map_neg]
    simp [figureEight, closeLeft_apply, hcurl, map_pow, whisker_slice, dotAt, mul_assoc]
  rw [KLR.dividedDiff, map_sum, Finset.sum_mul, map_sum]
  refine Congr.sum_congr fun e _ => ?_
  rw [map_smul, smul_mul_assoc, map_smul]
  refine Congr.const_smul _ ?_
  rw [Finset.sum_mul, map_sum, Finset.sum_mul, map_sum]
  refine Congr.sum_congr fun r _ => ?_
  set Bub := (quiver R).whisker k [pos i, pos j] [] (clockwiseCircle k R i (e 0 - 1 - r)) with hBub
  set x := dotAt k R [] (pos i) [pos j] with hx
  set y := dotAt k R [pos i] (pos j) [] with hy
  have mBub : Bub ∈ (quiver R).diagrams k [pos i, pos j] [pos i, pos j] := by
    simpa [hBub] using
      whisker_mem_diagrams [pos i, pos j] [] (clockwiseCircle_mem_diagrams (k := k) (R := R) i _)
  have hB : (presentation R P).Congr lam [pos i, pos j] [pos i, pos j] (Bub * x ^ m)
      (x ^ m * Bub) := by
    simpa [hBub, hx, map_pow, whisker_slice, dotAt] using
      (slide_strands (R := R) (P := P) (lam := lam) (u := []) (m := [pos j]) (v := [])
        (pow_dotAt_mem_diagrams (k := k) (R := R) [] (pos i) [] m)
        (clockwiseCircle_mem_diagrams (k := k) (R := R) i (e 0 - 1 - r))).symm
  have mx : x ^ r ∈ (quiver R).diagrams k [pos i, pos j] [pos i, pos j] :=
    pow_dotAt_mem_diagrams [] (pos i) [pos j] r
  have my : y ^ e 1 ∈ (quiver R).diagrams k [pos i, pos j] [pos i, pos j] :=
    pow_dotAt_mem_diagrams [pos i] (pos j) [] (e 1)
  refine (congr_closeLeft (((closeLast_poly lam i j r (e 0 - 1 - r) (e 1)).mul_right hm).trans
    ((Congr.of_eq (mul_assoc _ _ _)).trans ((Congr.mul_left (S := presentation R P)
      (mul_mem_diagrams mx my) hB).trans ((Congr.of_eq (show _ = x ^ r * (y ^ e 1 * x ^ m) * Bub by
        simp [mul_assoc])).trans (((Congr.mul_left (S := presentation R P) mx
          (dot_pow_comm lam _ _ _ _).symm).mul_right mBub).trans
            (Congr.of_eq (show _ = x ^ (r + m) * y ^ e 1 * Bub by
              simp [hx, hy, pow_add, mul_assoc])))))))).trans ?_
  -- the circle right of both strands leaves the closure
  set K₃ := (quiver R).slice k [] (cap (neg i)) [pos j] with hK₃
  have hout : (presentation R P).Congr lam [neg i, pos i, pos j] [pos j]
      ((quiver R).whisker k [neg i] [] Bub * K₃)
      (K₃ * (quiver R).whisker k [pos j] [] (clockwiseCircle k R i (e 0 - 1 - r))) := by
    simpa [hBub, hK₃, whisker_whisker, Generator.source, Generator.target] using
      (slide_slice_left (R := R) (P := P) (lam := lam) [] [pos j] [] (cap (neg i))
        (clockwiseCircle_mem_diagrams (k := k) (R := R) i (e 0 - 1 - r))).symm
  have hU₃ : (quiver R).slice k [] (cup (neg i)) [pos j] *
      (quiver R).whisker k [neg i] [] (x ^ (r + m) * y ^ e 1) ∈
      (quiver R).diagrams k [pos j] [neg i, pos i, pos j] := by
    refine mul_mem_diagrams (y := [neg i, pos i, pos j])
      (generator_mem_diagrams [] (cup (neg i)) [pos j]) ?_
    simpa [hx] using whisker_mem_diagrams [neg i] [] (mul_mem_diagrams
      (pow_dotAt_mem_diagrams (k := k) (R := R) [] (pos i) [pos j] (r + m)) my)
  refine (Congr.of_eq ?_).trans ((Congr.mul_left (S := presentation R P) hU₃ hout).trans
    ((Congr.of_eq ?_).trans ((closeLeft_poly lam i j (r + m) (e 1)).mul_right ?_)))
  · simp [closeLeft_apply, hK₃, mul_assoc]
  · simp [closeLeft_apply, hK₃, hx, hy, mul_assoc]
  · simpa using whisker_mem_diagrams [pos j] []
      (clockwiseCircle_mem_diagrams (k := k) (R := R) i (e 0 - 1 - r))

end CategorifiedQuantumGroup

end Canon
