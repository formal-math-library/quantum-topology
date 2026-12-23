import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Brundan.Basic

/-!
# The defining relations of a 2-Kac–Moody algebra as equations

Each defining relation of the graded 2-Kac–Moody algebra with strands added on both sides, written
with named generators: the dot `dot`, the crossing `cross`, the unit, the counit, the comparison
`sigma` and the entries `sigmaInv`, `cupInv`, `capInv` of the inverse comparisons.
-/

noncomputable section

namespace Canon

namespace TwoKacMoody.Brundan

open SignedIndex TwoPresentation
open GradedTwoQuiver hiding degree source target

variable {I X k : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [CommRing k]
  {D : CartanDatum I} {R : RootDatum D X} {P : KLRParameters D k} {lam : X}

variable (R P lam)

/-- A dot between the paths `u` and `v`. -/
abbrev xA (u : SignedSequence I) (i : I) (v : SignedSequence I) : (A R P).Arrows lam :=
  el R P lam u (.dot i) v

/-- An upward crossing between the paths `u` and `v`. -/
abbrev tauA (u : SignedSequence I) (i j : I) (v : SignedSequence I) : (A R P).Arrows lam :=
  el R P lam u (.cross i j) v

/-- A unit between the paths `u` and `v`. -/
abbrev etaA (u : SignedSequence I) (i : I) (v : SignedSequence I) : (A R P).Arrows lam :=
  el R P lam u (.unit i) v

/-- A counit between the paths `u` and `v`. -/
abbrev epsA (u : SignedSequence I) (i : I) (v : SignedSequence I) : (A R P).Arrows lam :=
  el R P lam u (.counit i) v

/-- An inverse comparison entry between the paths `u` and `v`. -/
abbrev sigmaInvA (u : SignedSequence I) (i j : I) (v : SignedSequence I) : (A R P).Arrows lam :=
  el R P lam u (.crossInv i j) v

/-- An entry `cupInv` between the paths `u` and `v`. -/
abbrev cupInvA (u : SignedSequence I) (i : I) (m : ℕ) (v : SignedSequence I) :
    (A R P).Arrows lam :=
  el R P lam u (.cupInv i m) v

/-- An entry `capInv` between the paths `u` and `v`. -/
abbrev capInvA (u : SignedSequence I) (i : I) (m : ℕ) (v : SignedSequence I) :
    (A R P).Arrows lam :=
  el R P lam u (.capInv i m) v

/-- The comparison from `E_i F_j` to `F_j E_i` between the paths `u` and `v`. -/
def sigmaA (u : SignedSequence I) (i j : I) (v : SignedSequence I) : (A R P).Arrows lam :=
  etaA R P lam u j (pos i :: neg j :: v) * tauA R P lam (u ++ [neg j]) j i (neg j :: v) *
    epsA R P lam (u ++ [neg j, pos i]) j v

variable {R P lam}

/-- The identity of a path moves past a power of a dot. -/
lemma e_mul_xpow_mul {x u v : SignedSequence I} {i : I} (h : x = u ++ pos i :: v) (m : ℕ)
    (b : (A R P).Arrows lam) :
    e R P lam x * (el R P lam u (.dot i) v ^ m * b) =
      el R P lam u (.dot i) v ^ m * (e R P lam x * b) := by
  have hc : Commute (e R P lam x) (el R P lam u (.dot i) v) := by
    rw [Commute, SemiconjBy, e_mul_el (by simp [h, Generator.source]),
      el_mul_e (by simp [h, Generator.target])]
  rw [← mul_assoc, (hc.pow_right m).eq, mul_assoc]

lemma zigzag_pos (u : SignedSequence I) (i : I) (v : SignedSequence I) :
    etaA R P lam (u ++ [pos i]) i v * epsA R P lam u i (pos i :: v) =
      e R P lam (u ++ pos i :: v) := by
  have h := toA_relation (lam := lam) (P := P) (u := u) (v := v)
    (Relation.zigzagPos (lam + R.seqWeight v) i)
  simp [whisker_slice, mul_sub] at h
  simpa [e_mul_el_mul, Generator.source, sub_eq_zero] using h

lemma zigzag_neg (u : SignedSequence I) (i : I) (v : SignedSequence I) :
    etaA R P lam u i (neg i :: v) * epsA R P lam (u ++ [neg i]) i v =
      e R P lam (u ++ neg i :: v) := by
  have h := toA_relation (lam := lam) (P := P) (u := u) (v := v)
    (Relation.zigzagNeg (lam + R.seqWeight v) i)
  simp [whisker_slice, mul_sub] at h
  simpa [e_mul_el_mul, Generator.source, sub_eq_zero] using h

lemma nilHecke_left (u : SignedSequence I) (i : I) (v : SignedSequence I) :
    xA R P lam u i (pos i :: v) * tauA R P lam u i i v -
        tauA R P lam u i i v * xA R P lam (u ++ [pos i]) i v =
      e R P lam (u ++ pos i :: pos i :: v) := by
  have h := toA_relation (lam := lam) (P := P) (u := u) (v := v)
    (Relation.nilHeckeLeft (lam + R.seqWeight v) i)
  simp [dotAt, whisker_slice, mul_sub] at h
  simpa [e_mul_el_mul, Generator.source, sub_eq_zero] using h

lemma nilHecke_right (u : SignedSequence I) (i : I) (v : SignedSequence I) :
    tauA R P lam u i i v * xA R P lam u i (pos i :: v) -
        xA R P lam (u ++ [pos i]) i v * tauA R P lam u i i v =
      e R P lam (u ++ pos i :: pos i :: v) := by
  have h := toA_relation (lam := lam) (P := P) (u := u) (v := v)
    (Relation.nilHeckeRight (lam + R.seqWeight v) i)
  simp [dotAt, whisker_slice, mul_sub] at h
  simpa [e_mul_el_mul, Generator.source, sub_eq_zero] using h

/-- A dot slides through a crossing of two colours from the bottom left. -/
lemma dotSlide_left (u : SignedSequence I) {i j : I} (hij : i ≠ j) (v : SignedSequence I) :
    xA R P lam u i (pos j :: v) * tauA R P lam u i j v =
      tauA R P lam u i j v * xA R P lam (u ++ [pos j]) i v := by
  have h := toA_relation (lam := lam) (P := P) (u := u) (v := v)
    (Relation.dotSlideLeft (lam + R.seqWeight v) hij)
  simp [dotAt, whisker_slice, mul_sub] at h
  simpa [e_mul_el_mul, e_mul_el, Generator.source, sub_eq_zero, sigmaA, mul_assoc] using h

/-- A dot slides through a crossing of two colours from the bottom right. -/
lemma dotSlide_right (u : SignedSequence I) {i j : I} (hij : i ≠ j) (v : SignedSequence I) :
    xA R P lam (u ++ [pos i]) j v * tauA R P lam u i j v =
      tauA R P lam u i j v * xA R P lam u j (pos i :: v) := by
  have h := toA_relation (lam := lam) (P := P) (u := u) (v := v)
    (Relation.dotSlideRight (lam + R.seqWeight v) hij)
  simp [dotAt, whisker_slice, mul_sub] at h
  simpa [e_mul_el_mul, e_mul_el, Generator.source, sub_eq_zero, sigmaA, mul_assoc] using h

/-- The square of a crossing is the polynomial of the parameters in the dots. -/
lemma tau_mul_tau (u : SignedSequence I) (i j : I) (v : SignedSequence I) :
    tauA R P lam u i j v * tauA R P lam u j i v =
      e R P lam (u ++ pos i :: pos j :: v) *
        KLR.evalPair (P.Q i j) (xA R P lam u i (pos j :: v)) (xA R P lam (u ++ [pos i]) j v) := by
  have h := toA_relation (lam := lam) (P := P) (u := u) (v := v)
    (Relation.crossSquare (lam + R.seqWeight v) i j)
  simp [dotAt, whisker_slice, mul_sub] at h
  simpa [KLR.map_evalPair, e_mul_el_mul, e_mul_el, Generator.source, sub_eq_zero, sigmaA,
    mul_assoc] using h

/-- The braid move, away from a colour between two equal others. -/
lemma braid_move (u : SignedSequence I) (i j l : I) (hil : i = l → i = j) (v : SignedSequence I) :
    tauA R P lam u i j (pos l :: v) * tauA R P lam (u ++ [pos j]) i l v *
        tauA R P lam u j l (pos i :: v) =
      tauA R P lam (u ++ [pos i]) j l v * tauA R P lam u i l (pos j :: v) *
        tauA R P lam (u ++ [pos l]) i j v := by
  have h := toA_relation (lam := lam) (P := P) (u := u) (v := v)
    (Relation.braid (lam + R.seqWeight v) i j l hil)
  simp [whisker_slice, mul_sub, mul_assoc] at h
  simpa [e_mul_el_mul, e_mul_el, Generator.source, sub_eq_zero, sigmaA, mul_assoc] using h

/-- The two braid words around a colour between two equal others. -/
lemma braid_difference (u : SignedSequence I) {i j : I} (hij : i ≠ j) (v : SignedSequence I) :
    tauA R P lam u i j (pos i :: v) * tauA R P lam (u ++ [pos j]) i i v *
          tauA R P lam u j i (pos i :: v) -
        tauA R P lam (u ++ [pos i]) j i v * tauA R P lam u i i (pos j :: v) *
          tauA R P lam (u ++ [pos i]) i j v =
      e R P lam (u ++ pos i :: pos j :: pos i :: v) *
        KLR.dividedDiff (P.Q i j) (xA R P lam u i (pos j :: pos i :: v))
          (xA R P lam (u ++ [pos i]) j (pos i :: v)) (xA R P lam (u ++ [pos i, pos j]) i v) := by
  have h := toA_relation (lam := lam) (P := P) (u := u) (v := v)
    (Relation.braidDifference (lam + R.seqWeight v) hij)
  simp [dotAt, whisker_slice, mul_sub, mul_assoc] at h
  simpa [KLR.map_dividedDiff, e_mul_el_mul, e_mul_el, Generator.source, sub_eq_zero, sigmaA,
    mul_assoc] using h

lemma sigma_mul_inv (u : SignedSequence I) {i j : I} (hij : i ≠ j) (v : SignedSequence I) :
    sigmaA R P lam u i j v * sigmaInvA R P lam u i j v =
      e R P lam (u ++ pos i :: neg j :: v) := by
  have h := toA_relation (lam := lam) (P := P) (u := u) (v := v)
    (Relation.sigmaInv (lam + R.seqWeight v) hij)
  simp [sigma, whisker_slice, mul_sub, mul_assoc] at h
  simpa [e_mul_el_mul, e_mul_el, Generator.source, sub_eq_zero, sigmaA, mul_assoc] using h

lemma inv_mul_sigma (u : SignedSequence I) {i j : I} (hij : i ≠ j) (v : SignedSequence I) :
    sigmaInvA R P lam u i j v * sigmaA R P lam u i j v =
      e R P lam (u ++ neg j :: pos i :: v) := by
  have h := toA_relation (lam := lam) (P := P) (u := u) (v := v)
    (Relation.invSigma (lam + R.seqWeight v) hij)
  simp [sigma, whisker_slice, mul_sub, mul_assoc] at h
  simpa [e_mul_el_mul, e_mul_el, Generator.source, sub_eq_zero, sigmaA, mul_assoc] using h

/-- The inverse of the comparison on the right of `E_i F_i`. -/
lemma rho_mul_inv (u : SignedSequence I) (i : I) (v : SignedSequence I) :
    sigmaA R P lam u i i v * sigmaInvA R P lam u i i v +
        ∑ m ∈ Finset.range (height R lam i v).toNat,
          xA R P lam u i (neg i :: v) ^ m * epsA R P lam u i v * cupInvA R P lam u i m v =
      e R P lam (u ++ pos i :: neg i :: v) := by
  have h := toA_relation (lam := lam) (P := P) (u := u) (v := v)
    (Relation.rhoInv (lam + R.seqWeight v) i)
  simp [dotAt, sigma, dottedCounit, whisker_slice, mul_sub, mul_add, mul_assoc] at h
  simpa [height, RootDatum.toGeneralized, Finset.mul_sum, e_mul_xpow_mul, mul_assoc, e_mul_el_mul,
    e_mul_el, Generator.source, sub_eq_zero, sigmaA, mul_assoc] using h

/-- The inverse of the comparison on the right of `F_i E_i`. -/
lemma inv_mul_rho (u : SignedSequence I) (i : I) (v : SignedSequence I) :
    sigmaInvA R P lam u i i v * sigmaA R P lam u i i v +
        ∑ m ∈ Finset.range (-height R lam i v).toNat,
          capInvA R P lam u i m v * (etaA R P lam u i v * xA R P lam (u ++ [neg i]) i v ^ m) =
      e R P lam (u ++ neg i :: pos i :: v) := by
  have h := toA_relation (lam := lam) (P := P) (u := u) (v := v)
    (Relation.invRho (lam + R.seqWeight v) i)
  simp [dotAt, sigma, dottedUnit, whisker_slice, mul_sub, mul_add, mul_assoc] at h
  simpa [height, RootDatum.toGeneralized, Finset.mul_sum, e_mul_xpow_mul, mul_assoc, e_mul_el_mul,
    e_mul_el, Generator.source, sub_eq_zero, sigmaA, mul_assoc] using h

lemma inv_mul_dottedCounit (u : SignedSequence I) (i : I) (v : SignedSequence I)
    {m : ℕ} (hm : (m : ℤ) < height R lam i v) :
    sigmaInvA R P lam u i i v * (xA R P lam u i (neg i :: v) ^ m * epsA R P lam u i v) = 0 := by
  have h := toA_relation (lam := lam) (P := P) (u := u) (v := v)
    (Relation.crossInvDottedCounit (lam + R.seqWeight v) i m hm)
  simp [dotAt, dottedCounit, whisker_slice] at h
  simpa [height, e_mul_el_mul, e_mul_el, Generator.source, sub_eq_zero, sigmaA, mul_assoc] using h

lemma cupInv_mul_sigma (u : SignedSequence I) (i : I) (v : SignedSequence I)
    {m : ℕ} (hm : (m : ℤ) < height R lam i v) :
    cupInvA R P lam u i m v * sigmaA R P lam u i i v = 0 := by
  have h := toA_relation (lam := lam) (P := P) (u := u) (v := v)
    (Relation.cupInvSigma (lam + R.seqWeight v) i m hm)
  simp [sigma, whisker_slice, mul_assoc] at h
  simpa [e_mul_el_mul, e_mul_el, Generator.source, sub_eq_zero, sigmaA, mul_assoc] using h

lemma cupInv_mul_dottedCounit (u : SignedSequence I) (i : I) (v : SignedSequence I)
    {m l : ℕ} (hm : (m : ℤ) < height R lam i v) (hl : (l : ℤ) < height R lam i v) :
    cupInvA R P lam u i m v * (xA R P lam u i (neg i :: v) ^ l * epsA R P lam u i v) =
      if m = l then e R P lam (u ++ v) else 0 := by
  have h := toA_relation (lam := lam) (P := P) (u := u) (v := v)
    (Relation.cupInvDottedCounit (lam + R.seqWeight v) i m l hm hl)
  simp [dotAt, dottedCounit, whisker_slice, mul_sub,
    apply_ite] at h
  rcases eq_or_ne m l with rfl | hml
  · simpa [e_mul_el_mul, e_mul_el, Generator.source, sub_eq_zero, mul_assoc] using h
  · simpa [hml, e_mul_el_mul, e_mul_el, Generator.source, sub_eq_zero, mul_assoc] using h

lemma dottedUnit_mul_inv (u : SignedSequence I) (i : I) (v : SignedSequence I)
    {m : ℕ} (hm : (m : ℤ) < -height R lam i v) :
    etaA R P lam u i v * xA R P lam (u ++ [neg i]) i v ^ m * sigmaInvA R P lam u i i v = 0 := by
  have h := toA_relation (lam := lam) (P := P) (u := u) (v := v)
    (Relation.dottedUnitCrossInv (lam + R.seqWeight v) i m hm)
  simp [dotAt, dottedUnit, whisker_slice, mul_assoc] at h
  simpa [e_mul_el_mul, e_mul_el, Generator.source, sub_eq_zero, sigmaA, mul_assoc] using h

lemma sigma_mul_capInv (u : SignedSequence I) (i : I) (v : SignedSequence I)
    {m : ℕ} (hm : (m : ℤ) < -height R lam i v) :
    sigmaA R P lam u i i v * capInvA R P lam u i m v = 0 := by
  have h := toA_relation (lam := lam) (P := P) (u := u) (v := v)
    (Relation.sigmaCapInv (lam + R.seqWeight v) i m hm)
  simp [sigma, whisker_slice, mul_assoc] at h
  simpa [e_mul_el_mul, e_mul_el, Generator.source, sub_eq_zero, sigmaA, mul_assoc] using h

lemma dottedUnit_mul_capInv (u : SignedSequence I) (i : I) (v : SignedSequence I)
    {m l : ℕ} (hm : (m : ℤ) < -height R lam i v) (hl : (l : ℤ) < -height R lam i v) :
    etaA R P lam u i v * xA R P lam (u ++ [neg i]) i v ^ m * capInvA R P lam u i l v =
      if m = l then e R P lam (u ++ v) else 0 := by
  have h := toA_relation (lam := lam) (P := P) (u := u) (v := v)
    (Relation.dottedUnitCapInv (lam + R.seqWeight v) i m l hm hl)
  simp [dotAt, dottedUnit, whisker_slice, mul_sub, mul_assoc,
    apply_ite] at h
  rcases eq_or_ne m l with rfl | hml
  · simpa [e_mul_el_mul, e_mul_el, Generator.source, sub_eq_zero, mul_assoc] using h
  · simpa [hml, e_mul_el_mul, e_mul_el, Generator.source, sub_eq_zero, mul_assoc] using h

lemma cupInv_eq_zero (u : SignedSequence I) (i : I) (v : SignedSequence I)
    {m : ℕ} (hm : height R lam i v ≤ m) :
    cupInvA R P lam u i m v = 0 := by
  have h := toA_relation (lam := lam) (P := P) (u := u) (v := v)
    (Relation.cupInvOutside (lam + R.seqWeight v) i m hm)
  simp [whisker_slice] at h
  simpa [e_mul_el_mul, e_mul_el, Generator.source, sub_eq_zero, sigmaA, mul_assoc] using h

lemma capInv_eq_zero (u : SignedSequence I) (i : I) (v : SignedSequence I)
    {m : ℕ} (hm : -height R lam i v ≤ m) :
    capInvA R P lam u i m v = 0 := by
  have h := toA_relation (lam := lam) (P := P) (u := u) (v := v)
    (Relation.capInvOutside (lam + R.seqWeight v) i m hm)
  simp [whisker_slice] at h
  simpa [e_mul_el_mul, e_mul_el, Generator.source, sub_eq_zero, sigmaA, mul_assoc] using h

end TwoKacMoody.Brundan

end Canon

end
