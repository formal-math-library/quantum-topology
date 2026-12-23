import Canon.Lemmas.Soergel.NullHom
import Canon.Lemmas.Soergel.Crossing

/-!
# The crossing change

The complexes `F_i = (B_i → R(1))` and `F_i⁻¹ = (R(-1) → B_i)` of the two crossings, in the
normalisation of Elias and Hogancamp, share the term `B_i` in homological degree zero, and the
identity of `B_i` is a chain map `F_i → F_i⁻¹`, the crossing change.  This file contains

* coordinates on the two complexes (`posFst`, `posSnd`, `negFst`, `negSnd` and the inclusions),
  with the formulas for the actions of the variables, the differentials and the gradings;
* `Soergel.crossingChange`: the crossing change, a chain map of bidegree `(0, 0)`;
* `Soergel.crossingDiff`: the two-term complex `R(-1)[1] → R(1)` whose map is the multiplication
  by `x_lo - x_hi`;
* `Soergel.crossingRetract`: the mapping cone of the crossing change retracts onto it.
-/

open TensorProduct

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

namespace mcone

variable {M N : BimoduleComplex k n} {f : M.carrier →ₗ[k] N.carrier} {hf : IsChainMap M N 0 0 f}

/-- The part of bidegree `(p, q)` of a mapping cone consists of the pairs of an element of
bidegree `(p, q + 1)` of the source and an element of bidegree `(p, q)` of the target. -/
theorem mem_piece_iff (p q : ℤ) (u : (mcone f hf).carrier) :
    u ∈ (mcone f hf).piece p q ↔ fst u ∈ M.piece p (q + 1) ∧ snd u ∈ N.piece p q := by
  change (fst u ∈ M.piece (p - 0) (q - -1) ∧ snd u ∈ N.piece p q) ↔ _
  rw [sub_zero, sub_neg_eq_add]

end mcone

end BimoduleComplex

open BimoduleComplex

section Coordinates

variable (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))

/-- The component in `B_i` of an element of the complex `B_i → R(1)` of a positive crossing. -/
def posFst : (positiveEH k n i).carrier →ₗ[k]
    (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :=
  LinearMap.fst k (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
      (MvPolynomial (Fin n) k)

/-- The component in `R(1)` of an element of the complex `B_i → R(1)` of a positive crossing. -/
def posSnd : (positiveEH k n i).carrier →ₗ[k] (MvPolynomial (Fin n) k) :=
  LinearMap.snd k (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
      (MvPolynomial (Fin n) k)

/-- The inclusion of `B_i` into the complex `B_i → R(1)` of a positive crossing. -/
def posInl : (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) →ₗ[k]
    (positiveEH k n i).carrier :=
  LinearMap.inl k (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
      (MvPolynomial (Fin n) k)

/-- The inclusion of `R(1)` into the complex `B_i → R(1)` of a positive crossing. -/
def posInr : (MvPolynomial (Fin n) k) →ₗ[k] (positiveEH k n i).carrier :=
  LinearMap.inr k (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)
      (MvPolynomial (Fin n) k)

/-- The component in `R(-1)` of an element of the complex `R(-1) → B_i` of a negative
crossing. -/
def negFst : (negativeEH k n i).carrier →ₗ[k] (MvPolynomial (Fin n) k) :=
  LinearMap.fst k (MvPolynomial (Fin n) k)
      (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)

/-- The component in `B_i` of an element of the complex `R(-1) → B_i` of a negative crossing. -/
def negSnd : (negativeEH k n i).carrier →ₗ[k]
    (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :=
  LinearMap.snd k (MvPolynomial (Fin n) k)
      (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)

/-- The inclusion of `R(-1)` into the complex `R(-1) → B_i` of a negative crossing. -/
def negInl : (MvPolynomial (Fin n) k) →ₗ[k] (negativeEH k n i).carrier :=
  LinearMap.inl k (MvPolynomial (Fin n) k)
      (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)

/-- The inclusion of `B_i` into the complex `R(-1) → B_i` of a negative crossing. -/
def negInr : (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) →ₗ[k]
    (negativeEH k n i).carrier :=
  LinearMap.inr k (MvPolynomial (Fin n) k)
      (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)

/-- An element of the complex of a positive crossing is determined by its two components. -/
theorem pos_ext {m m' : (positiveEH k n i).carrier} (h1 : posFst k n i m = posFst k n i m')
    (h2 : posSnd k n i m = posSnd k n i m') : m = m' :=
  Prod.ext h1 h2

/-- An element of the complex of a negative crossing is determined by its two components. -/
theorem neg_ext {m m' : (negativeEH k n i).carrier} (h1 : negFst k n i m = negFst k n i m')
    (h2 : negSnd k n i m = negSnd k n i m') : m = m' :=
  Prod.ext h1 h2

/-- The `B`-component of an element of the term `B_i` of the complex of a positive crossing. -/
@[simp]
theorem posFst_posInl (t : (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)) :
    posFst k n i (posInl k n i t) = t := rfl

/-- The `R`-component of an element of the term `B_i` of the complex of a positive crossing
vanishes. -/
@[simp]
theorem posSnd_posInl (t : (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)) :
    posSnd k n i (posInl k n i t) = 0 := rfl

/-- The `B`-component of an element of the term `R(1)` of the complex of a positive crossing
vanishes. -/
@[simp]
theorem posFst_posInr (f : (MvPolynomial (Fin n) k)) : posFst k n i (posInr k n i f) = 0 := rfl

/-- The `R`-component of an element of the term `R(1)` of the complex of a positive crossing. -/
@[simp]
theorem posSnd_posInr (f : (MvPolynomial (Fin n) k)) : posSnd k n i (posInr k n i f) = f := rfl

/-- The `R`-component of an element of the term `R(-1)` of the complex of a negative crossing. -/
@[simp]
theorem negFst_negInl (f : (MvPolynomial (Fin n) k)) : negFst k n i (negInl k n i f) = f := rfl

/-- The `B`-component of an element of the term `R(-1)` of the complex of a negative crossing
vanishes. -/
@[simp]
theorem negSnd_negInl (f : (MvPolynomial (Fin n) k)) : negSnd k n i (negInl k n i f) = 0 := rfl

/-- The `R`-component of an element of the term `B_i` of the complex of a negative crossing
vanishes. -/
@[simp]
theorem negFst_negInr (t : (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)) :
    negFst k n i (negInr k n i t) = 0 := rfl

/-- The `B`-component of an element of the term `B_i` of the complex of a negative crossing. -/
@[simp]
theorem negSnd_negInr (t : (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)) :
    negSnd k n i (negInr k n i t) = t := rfl

/-- The `B`-component of a left multiple in the complex of a positive crossing. -/
theorem posFst_xl (j : Fin n) (m : (positiveEH k n i).carrier) :
    posFst k n i ((positiveEH k n i).xl j m) =
      (MvPolynomial.X j ⊗ₜ[invariants k n i] 1) * posFst k n i m := rfl

/-- The `R`-component of a left multiple in the complex of a positive crossing. -/
theorem posSnd_xl (j : Fin n) (m : (positiveEH k n i).carrier) :
    posSnd k n i ((positiveEH k n i).xl j m) = MvPolynomial.X j * posSnd k n i m := rfl

/-- The `B`-component of a right multiple in the complex of a positive crossing. -/
theorem posFst_xr (j : Fin n) (m : (positiveEH k n i).carrier) :
    posFst k n i ((positiveEH k n i).xr j m) =
      (1 ⊗ₜ[invariants k n i] MvPolynomial.X j) * posFst k n i m := rfl

/-- The `R`-component of a right multiple in the complex of a positive crossing. -/
theorem posSnd_xr (j : Fin n) (m : (positiveEH k n i).carrier) :
    posSnd k n i ((positiveEH k n i).xr j m) = MvPolynomial.X j * posSnd k n i m := rfl

/-- The `R`-component of a left multiple in the complex of a negative crossing. -/
theorem negFst_xl (j : Fin n) (m : (negativeEH k n i).carrier) :
    negFst k n i ((negativeEH k n i).xl j m) = MvPolynomial.X j * negFst k n i m := rfl

/-- The `B`-component of a left multiple in the complex of a negative crossing. -/
theorem negSnd_xl (j : Fin n) (m : (negativeEH k n i).carrier) :
    negSnd k n i ((negativeEH k n i).xl j m) =
      (MvPolynomial.X j ⊗ₜ[invariants k n i] 1) * negSnd k n i m := rfl

/-- The `R`-component of a right multiple in the complex of a negative crossing. -/
theorem negFst_xr (j : Fin n) (m : (negativeEH k n i).carrier) :
    negFst k n i ((negativeEH k n i).xr j m) = MvPolynomial.X j * negFst k n i m := rfl

/-- The `B`-component of a right multiple in the complex of a negative crossing. -/
theorem negSnd_xr (j : Fin n) (m : (negativeEH k n i).carrier) :
    negSnd k n i ((negativeEH k n i).xr j m) =
      (1 ⊗ₜ[invariants k n i] MvPolynomial.X j) * negSnd k n i m := rfl

/-- The differential of the complex of a positive crossing has no `B`-component. -/
theorem posFst_d (m : (positiveEH k n i).carrier) :
    posFst k n i ((positiveEH k n i).d m) = 0 := rfl

/-- The `R`-component of the differential of the complex of a positive crossing is the
multiplication map applied to the `B`-component. -/
theorem posSnd_d (m : (positiveEH k n i).carrier) :
    posSnd k n i ((positiveEH k n i).d m) = mulMap k n i (posFst k n i m) := by
  change mulMap k n i (posFst k n i m) +
    (((1 : ℤ).negOnePow : ℤ) : k) • (0 : (MvPolynomial (Fin n) k)) = _
  rw [smul_zero, add_zero]

/-- The differential of the complex of a negative crossing has no `R`-component. -/
theorem negFst_d (m : (negativeEH k n i).carrier) :
    negFst k n i ((negativeEH k n i).d m) = 0 := by
  change (((-1 : ℤ).negOnePow : ℤ) : k) • (0 : (MvPolynomial (Fin n) k)) = 0
  rw [smul_zero]

/-- The `B`-component of the differential of the complex of a negative crossing is the image
of the `R`-component under `1 ↦ x_lo ⊗ 1 - 1 ⊗ x_hi`. -/
theorem negSnd_d (m : (negativeEH k n i).carrier) :
    negSnd k n i ((negativeEH k n i).d m) = unitMap k n i (negFst k n i m) := by
  change unitMap k n i (negFst k n i m) +
      (0 : (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k)) = _
  rw [add_zero]

/-- The bigraded parts of the complex of a positive crossing in terms of the two components:
`B_i` sits in homological degree `0` and `R(1)` in homological degree `1`. -/
theorem mem_positiveEH_piece_iff (a b : ℤ) (m : (positiveEH k n i).carrier) :
    m ∈ (positiveEH k n i).piece a b ↔
      posFst k n i m ∈ (if b = 0 then soergelPiece k n i (a + 1) else ⊥) ∧
        posSnd k n i m ∈ (if b = 1 then polyPiece k n (a + 1) else ⊥) := by
  change posFst k n i m ∈ (if b = 0 then soergelPiece k n i (a + 1) else ⊥) ∧
    posSnd k n i m ∈ (if b - 1 = 0 then polyPiece k n (a - -1) else ⊥) ↔ _
  rw [sub_neg_eq_add]
  simp only [sub_eq_zero]

/-- The bigraded parts of the complex of a negative crossing in terms of the two components:
`R(-1)` sits in homological degree `-1` and `B_i` in homological degree `0`. -/
theorem mem_negativeEH_piece_iff (a b : ℤ) (m : (negativeEH k n i).carrier) :
    m ∈ (negativeEH k n i).piece a b ↔
      negFst k n i m ∈ (if b = -1 then polyPiece k n (a - 1) else ⊥) ∧
        negSnd k n i m ∈ (if b = 0 then soergelPiece k n i (a + 1) else ⊥) := by
  change negFst k n i m ∈ (if b - -1 = 0 then polyPiece k n (a - 1) else ⊥) ∧
    negSnd k n i m ∈ (if b = 0 then soergelPiece k n i (a + 1) else ⊥) ↔ _
  simp only [sub_eq_zero]

end Coordinates

section CrossingChange

variable (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))

/-- The crossing change `F_i → F_i⁻¹`: the identity on the term `B_i` and zero on the term
`R(1)`. -/
def crossingChange : (positiveEH k n i).carrier →ₗ[k] (negativeEH k n i).carrier :=
  negInr k n i ∘ₗ posFst k n i

/-- The crossing change has no `R`-component. -/
@[simp]
theorem negFst_crossingChange (m : (positiveEH k n i).carrier) :
    negFst k n i (crossingChange k n i m) = 0 := rfl

/-- The `B`-component of the crossing change is the `B`-component of its argument. -/
@[simp]
theorem negSnd_crossingChange (m : (positiveEH k n i).carrier) :
    negSnd k n i (crossingChange k n i m) = posFst k n i m := rfl

/-- The crossing change is a chain map of bidegree `(0, 0)`. -/
theorem crossingChange_isChainMap :
    IsChainMap (positiveEH k n i) (negativeEH k n i) 0 0 (crossingChange k n i) := by
  refine IsChainMap.of_comm ⟨fun j m => neg_ext k n i ?_ ?_, fun j m => neg_ext k n i ?_ ?_,
    fun p q m hm => ?_⟩ fun m => neg_ext k n i ?_ ?_
  · rw [negFst_xl, negFst_crossingChange, negFst_crossingChange, mul_zero]
  · rw [negSnd_xl, negSnd_crossingChange, negSnd_crossingChange, posFst_xl]
  · rw [negFst_xr, negFst_crossingChange, negFst_crossingChange, mul_zero]
  · rw [negSnd_xr, negSnd_crossingChange, negSnd_crossingChange, posFst_xr]
  · rw [add_zero, add_zero, mem_negativeEH_piece_iff, negFst_crossingChange,
      negSnd_crossingChange]
    exact ⟨zero_mem _, ((mem_positiveEH_piece_iff k n i p q m).1 hm).1⟩
  · rw [negFst_crossingChange, negFst_d]
  · rw [negSnd_crossingChange, negSnd_d, negFst_crossingChange, posFst_d, map_zero]

/-- The mapping cone of the crossing change. -/
abbrev crossingCone : BimoduleComplex k n :=
  mcone (crossingChange k n i) (crossingChange_isChainMap k n i)

/-- The component of an element of the mapping cone of the crossing change in the term `B_i`
of the source. -/
def ccPosB : (crossingCone k n i).carrier →ₗ[k]
    (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :=
  posFst k n i ∘ₗ mcone.fst

/-- The component of an element of the mapping cone of the crossing change in the term `R(1)`
of the source. -/
def ccPosR : (crossingCone k n i).carrier →ₗ[k] (MvPolynomial (Fin n) k) :=
  posSnd k n i ∘ₗ mcone.fst

/-- The component of an element of the mapping cone of the crossing change in the term `R(-1)`
of the target. -/
def ccNegR : (crossingCone k n i).carrier →ₗ[k] (MvPolynomial (Fin n) k) :=
  negFst k n i ∘ₗ mcone.snd

/-- The component of an element of the mapping cone of the crossing change in the term `B_i`
of the target. -/
def ccNegB : (crossingCone k n i).carrier →ₗ[k]
    (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :=
  negSnd k n i ∘ₗ mcone.snd

/-- An element of the mapping cone of the crossing change is determined by its four
components. -/
theorem cc_ext {u v : (crossingCone k n i).carrier} (h1 : ccPosB k n i u = ccPosB k n i v)
    (h2 : ccPosR k n i u = ccPosR k n i v) (h3 : ccNegR k n i u = ccNegR k n i v)
    (h4 : ccNegB k n i u = ccNegB k n i v) : u = v :=
  mcone.ext (pos_ext k n i h1 h2) (neg_ext k n i h3 h4)

/-- The differential of the mapping cone of the crossing change has no component in the term
`B_i` of the source. -/
theorem ccPosB_d (u : (crossingCone k n i).carrier) :
    ccPosB k n i ((crossingCone k n i).d u) = 0 := by
  change posFst k n i (mcone.fst ((mcone (crossingChange k n i) _).d u)) = 0
  rw [mcone.fst_d, map_neg, posFst_d, neg_zero]

/-- The component of the differential of the mapping cone of the crossing change in the term
`R(1)` of the source: minus the multiplication map on the component in `B_i`. -/
theorem ccPosR_d (u : (crossingCone k n i).carrier) :
    ccPosR k n i ((crossingCone k n i).d u) = -mulMap k n i (ccPosB k n i u) := by
  change posSnd k n i (mcone.fst ((mcone (crossingChange k n i) _).d u)) = _
  rw [mcone.fst_d, map_neg, posSnd_d]
  rfl

/-- The differential of the mapping cone of the crossing change has no component in the term
`R(-1)` of the target. -/
theorem ccNegR_d (u : (crossingCone k n i).carrier) :
    ccNegR k n i ((crossingCone k n i).d u) = 0 := by
  change negFst k n i (mcone.snd ((mcone (crossingChange k n i) _).d u)) = 0
  rw [mcone.snd_d, map_add, negFst_crossingChange, negFst_d, add_zero]

/-- The component of the differential of the mapping cone of the crossing change in the term
`B_i` of the target: the component in the term `B_i` of the source plus the image of the
component in `R(-1)`. -/
theorem ccNegB_d (u : (crossingCone k n i).carrier) :
    ccNegB k n i ((crossingCone k n i).d u) =
      ccPosB k n i u + unitMap k n i (ccNegR k n i u) := by
  change negSnd k n i (mcone.snd ((mcone (crossingChange k n i) _).d u)) = _
  rw [mcone.snd_d, map_add, negSnd_crossingChange, negSnd_d]
  rfl

/-- The left multiplications on the component in the term `B_i` of the source. -/
theorem ccPosB_xl (j : Fin n) (u : (crossingCone k n i).carrier) :
    ccPosB k n i ((crossingCone k n i).xl j u) =
      (MvPolynomial.X j ⊗ₜ[invariants k n i] 1) * ccPosB k n i u := rfl

/-- The left multiplications on the component in the term `R(1)` of the source. -/
theorem ccPosR_xl (j : Fin n) (u : (crossingCone k n i).carrier) :
    ccPosR k n i ((crossingCone k n i).xl j u) = MvPolynomial.X j * ccPosR k n i u := rfl

/-- The left multiplications on the component in the term `R(-1)` of the target. -/
theorem ccNegR_xl (j : Fin n) (u : (crossingCone k n i).carrier) :
    ccNegR k n i ((crossingCone k n i).xl j u) = MvPolynomial.X j * ccNegR k n i u := rfl

/-- The left multiplications on the component in the term `B_i` of the target. -/
theorem ccNegB_xl (j : Fin n) (u : (crossingCone k n i).carrier) :
    ccNegB k n i ((crossingCone k n i).xl j u) =
      (MvPolynomial.X j ⊗ₜ[invariants k n i] 1) * ccNegB k n i u := rfl

/-- The right multiplications on the component in the term `B_i` of the source. -/
theorem ccPosB_xr (j : Fin n) (u : (crossingCone k n i).carrier) :
    ccPosB k n i ((crossingCone k n i).xr j u) =
      (1 ⊗ₜ[invariants k n i] MvPolynomial.X j) * ccPosB k n i u := rfl

/-- The right multiplications on the component in the term `R(1)` of the source. -/
theorem ccPosR_xr (j : Fin n) (u : (crossingCone k n i).carrier) :
    ccPosR k n i ((crossingCone k n i).xr j u) = MvPolynomial.X j * ccPosR k n i u := rfl

/-- The right multiplications on the component in the term `R(-1)` of the target. -/
theorem ccNegR_xr (j : Fin n) (u : (crossingCone k n i).carrier) :
    ccNegR k n i ((crossingCone k n i).xr j u) = MvPolynomial.X j * ccNegR k n i u := rfl

/-- The right multiplications on the component in the term `B_i` of the target. -/
theorem ccNegB_xr (j : Fin n) (u : (crossingCone k n i).carrier) :
    ccNegB k n i ((crossingCone k n i).xr j u) =
      (1 ⊗ₜ[invariants k n i] MvPolynomial.X j) * ccNegB k n i u := rfl

/-- The bigraded parts of the mapping cone of the crossing change in terms of the four
components. -/
theorem mem_crossingCone_piece_iff (p q : ℤ) (u : (crossingCone k n i).carrier) :
    u ∈ (crossingCone k n i).piece p q ↔
      (ccPosB k n i u ∈ (if q = -1 then soergelPiece k n i (p + 1) else ⊥) ∧
        ccPosR k n i u ∈ (if q = 0 then polyPiece k n (p + 1) else ⊥)) ∧
      ccNegR k n i u ∈ (if q = -1 then polyPiece k n (p - 1) else ⊥) ∧
        ccNegB k n i u ∈ (if q = 0 then soergelPiece k n i (p + 1) else ⊥) := by
  rw [mcone.mem_piece_iff, mem_positiveEH_piece_iff, mem_negativeEH_piece_iff]
  have e1 : q + 1 = 0 ↔ q = -1 := by omega
  have e2 : q + 1 = 1 ↔ q = 0 := by omega
  simp only [e1, e2]
  rfl

/-- The multiplication by `x_lo - x_hi` on the polynomial ring. -/
def diffMul : (MvPolynomial (Fin n) k) →ₗ[k] (MvPolynomial (Fin n) k) :=
  LinearMap.mulLeft k (MvPolynomial.X (lo n i) - MvPolynomial.X (hi n i))

/-- The multiplication by `x_lo - x_hi` on a polynomial. -/
theorem diffMul_apply (f : (MvPolynomial (Fin n) k)) :
    diffMul k n i f = (MvPolynomial.X (lo n i) - MvPolynomial.X (hi n i)) * f := rfl

/-- The multiplication by `x_lo - x_hi` raises the internal degree by two. -/
theorem diffMul_mem (a : ℤ) (f : (MvPolynomial (Fin n) k)) (hf : f ∈ polyPiece k n a) :
    diffMul k n i f ∈ polyPiece k n (a + 2) := by
  rw [diffMul_apply, sub_mul]
  exact sub_mem (X_mul_mem_polyPiece k n _ a f hf) (X_mul_mem_polyPiece k n _ a f hf)

/-- The multiplication by `x_lo - x_hi`, as a twisting map from `R(-1)[1]` to `R(1)`. -/
def diffTwist : TwistMap ((regular k n).shift 1 (-1)) ((regular k n).shift (-1) 0) where
  toFun := diffMul k n i
  isBimodHom :=
    { xl := fun j (m : (MvPolynomial (Fin n) k)) => by
        change diffMul k n i ((MvPolynomial.X j : (MvPolynomial (Fin n) k)) * m) =
          (MvPolynomial.X j : (MvPolynomial (Fin n) k)) * diffMul k n i m
        rw [diffMul_apply, diffMul_apply, mul_left_comm]
      xr := fun j (m : (MvPolynomial (Fin n) k)) => by
        change diffMul k n i ((MvPolynomial.X j : (MvPolynomial (Fin n) k)) * m) =
          (MvPolynomial.X j : (MvPolynomial (Fin n) k)) * diffMul k n i m
        rw [diffMul_apply, diffMul_apply, mul_left_comm]
      mem := fun p q (m : (MvPolynomial (Fin n) k)) hm => by
        change m ∈ (if q - -1 = 0 then polyPiece k n (p - 1) else ⊥) at hm
        change diffMul k n i m ∈ (if q + 1 - 0 = 0 then polyPiece k n (p + 0 - -1) else ⊥)
        by_cases hq : q - -1 = 0
        · have hq' : q + 1 - 0 = 0 := by omega
          rw [if_pos hq] at hm
          rw [if_pos hq']
          have h := diffMul_mem k n i _ m hm
          rwa [show p - 1 + 2 = p + 0 - -1 by ring] at h
        · have hq' : ¬ q + 1 - 0 = 0 := by omega
          rw [if_neg hq] at hm
          rw [if_neg hq', (Submodule.mem_bot k).1 hm, map_zero]
          exact zero_mem _ }
  anti := fun m => by
    rw [BimoduleComplex.shift_d_eq_zero (regular k n) 1 (-1) rfl,
      BimoduleComplex.shift_d_eq_zero (regular k n) (-1) 0 rfl, LinearMap.zero_apply,
      LinearMap.zero_apply, add_zero]
    exact map_zero (diffMul k n i)

/-- The two-term complex `R(-1)[1] → R(1)` whose map is the multiplication by `x_lo - x_hi`:
the complex onto which the mapping cone of the crossing change retracts. -/
abbrev crossingDiff : BimoduleComplex k n :=
  twist ((regular k n).shift 1 (-1)) ((regular k n).shift (-1) 0) (diffTwist k n i)

/-- The component in `R(-1)[1]` of an element of the complex `R(-1)[1] → R(1)`. -/
def diffFst : (crossingDiff k n i).carrier →ₗ[k] (MvPolynomial (Fin n) k) :=
  LinearMap.fst k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)

/-- The component in `R(1)` of an element of the complex `R(-1)[1] → R(1)`. -/
def diffSnd : (crossingDiff k n i).carrier →ₗ[k] (MvPolynomial (Fin n) k) :=
  LinearMap.snd k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)

/-- The inclusion of `R(-1)[1]` into the complex `R(-1)[1] → R(1)`. -/
def diffInl : (MvPolynomial (Fin n) k) →ₗ[k] (crossingDiff k n i).carrier :=
  LinearMap.inl k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)

/-- The inclusion of `R(1)` into the complex `R(-1)[1] → R(1)`. -/
def diffInr : (MvPolynomial (Fin n) k) →ₗ[k] (crossingDiff k n i).carrier :=
  LinearMap.inr k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)

/-- An element of the complex `R(-1)[1] → R(1)` is determined by its two components. -/
theorem diff_ext {y y' : (crossingDiff k n i).carrier} (h1 : diffFst k n i y = diffFst k n i y')
    (h2 : diffSnd k n i y = diffSnd k n i y') : y = y' :=
  Prod.ext h1 h2

/-- The first component of an element of the term `R(-1)[1]`. -/
@[simp]
theorem diffFst_diffInl (f : (MvPolynomial (Fin n) k)) : diffFst k n i (diffInl k n i f) = f := rfl

/-- The second component of an element of the term `R(-1)[1]` vanishes. -/
@[simp]
theorem diffSnd_diffInl (f : (MvPolynomial (Fin n) k)) : diffSnd k n i (diffInl k n i f) = 0 := rfl

/-- The first component of an element of the term `R(1)` vanishes. -/
@[simp]
theorem diffFst_diffInr (f : (MvPolynomial (Fin n) k)) : diffFst k n i (diffInr k n i f) = 0 := rfl

/-- The second component of an element of the term `R(1)`. -/
@[simp]
theorem diffSnd_diffInr (f : (MvPolynomial (Fin n) k)) : diffSnd k n i (diffInr k n i f) = f := rfl

/-- The left multiplications on the first component of the complex `R(-1)[1] → R(1)`. -/
theorem diffFst_xl (j : Fin n) (y : (crossingDiff k n i).carrier) :
    diffFst k n i ((crossingDiff k n i).xl j y) = MvPolynomial.X j * diffFst k n i y := rfl

/-- The left multiplications on the second component of the complex `R(-1)[1] → R(1)`. -/
theorem diffSnd_xl (j : Fin n) (y : (crossingDiff k n i).carrier) :
    diffSnd k n i ((crossingDiff k n i).xl j y) = MvPolynomial.X j * diffSnd k n i y := rfl

/-- The right multiplications on the first component of the complex `R(-1)[1] → R(1)`. -/
theorem diffFst_xr (j : Fin n) (y : (crossingDiff k n i).carrier) :
    diffFst k n i ((crossingDiff k n i).xr j y) = MvPolynomial.X j * diffFst k n i y := rfl

/-- The right multiplications on the second component of the complex `R(-1)[1] → R(1)`. -/
theorem diffSnd_xr (j : Fin n) (y : (crossingDiff k n i).carrier) :
    diffSnd k n i ((crossingDiff k n i).xr j y) = MvPolynomial.X j * diffSnd k n i y := rfl

/-- The differential of the complex `R(-1)[1] → R(1)` has no component in `R(-1)[1]`. -/
theorem diffFst_d (y : (crossingDiff k n i).carrier) :
    diffFst k n i ((crossingDiff k n i).d y) = 0 := by
  change (((-1 : ℤ).negOnePow : ℤ) : k) • (0 : (MvPolynomial (Fin n) k)) = 0
  rw [smul_zero]

/-- The component in `R(1)` of the differential of the complex `R(-1)[1] → R(1)` is the first
component multiplied by `x_lo - x_hi`. -/
theorem diffSnd_d (y : (crossingDiff k n i).carrier) :
    diffSnd k n i ((crossingDiff k n i).d y) = diffMul k n i (diffFst k n i y) := by
  change diffMul k n i (diffFst k n i y) + (((0 : ℤ).negOnePow : ℤ) : k) •
      (0 : (MvPolynomial (Fin n) k)) = _
  rw [smul_zero, add_zero]

/-- The bigraded parts of the complex `R(-1)[1] → R(1)` in terms of the two components. -/
theorem mem_crossingDiff_piece_iff (p q : ℤ) (y : (crossingDiff k n i).carrier) :
    y ∈ (crossingDiff k n i).piece p q ↔
      diffFst k n i y ∈ (if q = -1 then polyPiece k n (p - 1) else ⊥) ∧
        diffSnd k n i y ∈ (if q = 0 then polyPiece k n (p + 1) else ⊥) := by
  change diffFst k n i y ∈ (if q - -1 = 0 then polyPiece k n (p - 1) else ⊥) ∧
    diffSnd k n i y ∈ (if q - 0 = 0 then polyPiece k n (p - -1) else ⊥) ↔ _
  have e1 : q - -1 = 0 ↔ q = -1 := by omega
  have e2 : p - -1 = p + 1 := by ring
  simp only [e1, e2, sub_zero]

/-- The inclusion of the two-term complex `R(-1)[1] → R(1)` into the mapping cone of the
crossing change: `(r', r) ↦ (-u r', r, r', 0)`, with `u` the map `1 ↦ x_lo ⊗ 1 - 1 ⊗ x_hi`. -/
def crossingIncl : (crossingDiff k n i).carrier →ₗ[k] (crossingCone k n i).carrier :=
  (mcone.inl : (positiveEH k n i).carrier →ₗ[k] (crossingCone k n i).carrier) ∘ₗ
      (posInr k n i ∘ₗ diffSnd k n i - posInl k n i ∘ₗ unitMap k n i ∘ₗ diffFst k n i) +
    (mcone.inr : (negativeEH k n i).carrier →ₗ[k] (crossingCone k n i).carrier) ∘ₗ
      negInl k n i ∘ₗ diffFst k n i

/-- The projection of the mapping cone of the crossing change onto the two-term complex
`R(-1)[1] → R(1)`: `(b, r, r', b') ↦ (r', r + m b')`, with `m` the multiplication map. -/
def crossingProj : (crossingCone k n i).carrier →ₗ[k] (crossingDiff k n i).carrier :=
  diffInl k n i ∘ₗ ccNegR k n i +
    diffInr k n i ∘ₗ (ccPosR k n i + mulMap k n i ∘ₗ ccNegB k n i)

/-- The homotopy on the mapping cone of the crossing change: `(b, r, r', b') ↦ (-b', 0, 0, 0)`. -/
def crossingHtpy : (crossingCone k n i).carrier →ₗ[k] (crossingCone k n i).carrier :=
  -((mcone.inl : (positiveEH k n i).carrier →ₗ[k] (crossingCone k n i).carrier) ∘ₗ
    posInl k n i ∘ₗ ccNegB k n i)

/-- The inclusion of the two-term complex, in the term `B_i` of the source. -/
@[simp]
theorem ccPosB_crossingIncl (y : (crossingDiff k n i).carrier) :
    ccPosB k n i (crossingIncl k n i y) = -unitMap k n i (diffFst k n i y) := by
  simp [crossingIncl, ccPosB]

/-- The inclusion of the two-term complex, in the term `R(1)` of the source. -/
@[simp]
theorem ccPosR_crossingIncl (y : (crossingDiff k n i).carrier) :
    ccPosR k n i (crossingIncl k n i y) = diffSnd k n i y := by
  simp [crossingIncl, ccPosR]

/-- The inclusion of the two-term complex, in the term `R(-1)` of the target. -/
@[simp]
theorem ccNegR_crossingIncl (y : (crossingDiff k n i).carrier) :
    ccNegR k n i (crossingIncl k n i y) = diffFst k n i y := by
  simp [crossingIncl, ccNegR]

/-- The inclusion of the two-term complex has no component in the term `B_i` of the target. -/
@[simp]
theorem ccNegB_crossingIncl (y : (crossingDiff k n i).carrier) :
    ccNegB k n i (crossingIncl k n i y) = 0 := by
  simp [crossingIncl, ccNegB]

/-- The first component of the projection onto the two-term complex. -/
@[simp]
theorem diffFst_crossingProj (u : (crossingCone k n i).carrier) :
    diffFst k n i (crossingProj k n i u) = ccNegR k n i u := by
  simp [crossingProj]

/-- The second component of the projection onto the two-term complex. -/
@[simp]
theorem diffSnd_crossingProj (u : (crossingCone k n i).carrier) :
    diffSnd k n i (crossingProj k n i u) = ccPosR k n i u + mulMap k n i (ccNegB k n i u) := by
  simp [crossingProj]

/-- The homotopy on the mapping cone of the crossing change, in the term `B_i` of the source. -/
@[simp]
theorem ccPosB_crossingHtpy (u : (crossingCone k n i).carrier) :
    ccPosB k n i (crossingHtpy k n i u) = -ccNegB k n i u := by
  simp [crossingHtpy, ccPosB]

/-- The homotopy on the mapping cone of the crossing change has no component in the term `R(1)`
of the source. -/
@[simp]
theorem ccPosR_crossingHtpy (u : (crossingCone k n i).carrier) :
    ccPosR k n i (crossingHtpy k n i u) = 0 := by
  simp [crossingHtpy, ccPosR]

/-- The homotopy on the mapping cone of the crossing change has no component in the term `R(-1)`
of the target. -/
@[simp]
theorem ccNegR_crossingHtpy (u : (crossingCone k n i).carrier) :
    ccNegR k n i (crossingHtpy k n i u) = 0 := by
  simp [crossingHtpy, ccNegR]

/-- The homotopy on the mapping cone of the crossing change has no component in the term `B_i`
of the target. -/
@[simp]
theorem ccNegB_crossingHtpy (u : (crossingCone k n i).carrier) :
    ccNegB k n i (crossingHtpy k n i u) = 0 := by
  simp [crossingHtpy, ccNegB]

/-- The mapping cone of the crossing change `F_i → F_i⁻¹` is a strong deformation retract onto
the two-term complex `R(-1)[1] → R(1)` given by the multiplication by `x_lo - x_hi`. -/
def crossingRetract : Retract (crossingCone k n i) (crossingDiff k n i) where
  incl := crossingIncl k n i
  proj := crossingProj k n i
  h := crossingHtpy k n i
  hincl :=
    { xl := fun j y => by
        refine cc_ext k n i ?_ ?_ ?_ ?_
        · rw [ccPosB_crossingIncl, ccPosB_xl, ccPosB_crossingIncl, diffFst_xl, unitMap_X_mul]
          exact (map_neg ((soergel k n i).xl j) _).symm
        · rw [ccPosR_crossingIncl, ccPosR_xl, ccPosR_crossingIncl, diffSnd_xl]
        · rw [ccNegR_crossingIncl, ccNegR_xl, ccNegR_crossingIncl, diffFst_xl]
        · rw [ccNegB_crossingIncl, ccNegB_xl, ccNegB_crossingIncl, mul_zero]
      xr := fun j y => by
        refine cc_ext k n i ?_ ?_ ?_ ?_
        · rw [ccPosB_crossingIncl, ccPosB_xr, ccPosB_crossingIncl, diffFst_xr, unitMap_X_mul']
          exact (map_neg ((soergel k n i).xr j) _).symm
        · rw [ccPosR_crossingIncl, ccPosR_xr, ccPosR_crossingIncl, diffSnd_xr]
        · rw [ccNegR_crossingIncl, ccNegR_xr, ccNegR_crossingIncl, diffFst_xr]
        · rw [ccNegB_crossingIncl, ccNegB_xr, ccNegB_crossingIncl, mul_zero]
      mem := fun p q y hy => by
        obtain ⟨h1, h2⟩ := (mem_crossingDiff_piece_iff k n i p q y).1 hy
        rw [add_zero, add_zero, mem_crossingCone_piece_iff, ccPosB_crossingIncl,
          ccPosR_crossingIncl, ccNegR_crossingIncl, ccNegB_crossingIncl]
        refine ⟨⟨?_, h2⟩, h1, zero_mem _⟩
        by_cases hq : q = -1
        · rw [if_pos hq] at h1 ⊢
          have h := Crossing.unitMap_mem_soergelPiece k n i h1
          rw [show p - 1 + 2 = p + 1 by ring] at h
          exact neg_mem h
        · rw [if_neg hq] at h1 ⊢
          rw [(Submodule.mem_bot k).1 h1, map_zero, neg_zero]
          exact zero_mem _ }
  hproj :=
    { xl := fun j u => by
        refine diff_ext k n i ?_ ?_
        · rw [diffFst_crossingProj, diffFst_xl, diffFst_crossingProj, ccNegR_xl]
        · rw [diffSnd_crossingProj, diffSnd_xl, diffSnd_crossingProj, ccPosR_xl, ccNegB_xl,
            mulMap_mul, mulMap_tmul, mul_one, mul_add]
      xr := fun j u => by
        refine diff_ext k n i ?_ ?_
        · rw [diffFst_crossingProj, diffFst_xr, diffFst_crossingProj, ccNegR_xr]
        · rw [diffSnd_crossingProj, diffSnd_xr, diffSnd_crossingProj, ccPosR_xr, ccNegB_xr,
            mulMap_mul, mulMap_tmul, one_mul, mul_add]
      mem := fun p q u hu => by
        obtain ⟨⟨-, h2⟩, h3, h4⟩ := (mem_crossingCone_piece_iff k n i p q u).1 hu
        rw [add_zero, add_zero, mem_crossingDiff_piece_iff, diffFst_crossingProj,
          diffSnd_crossingProj]
        refine ⟨h3, ?_⟩
        by_cases hq : q = 0
        · rw [if_pos hq] at h2 h4 ⊢
          exact add_mem h2 (Crossing.mulMap_mem_polyPiece k n i h4)
        · rw [if_neg hq] at h2 h4 ⊢
          rw [(Submodule.mem_bot k).1 h2, (Submodule.mem_bot k).1 h4, map_zero, add_zero]
          exact zero_mem _ }
  hh :=
    { xl := fun j u => by
        refine cc_ext k n i ?_ ?_ ?_ ?_
        · rw [ccPosB_crossingHtpy, ccPosB_xl, ccPosB_crossingHtpy, ccNegB_xl]
          exact (map_neg ((soergel k n i).xl j) _).symm
        · rw [ccPosR_crossingHtpy, ccPosR_xl, ccPosR_crossingHtpy, mul_zero]
        · rw [ccNegR_crossingHtpy, ccNegR_xl, ccNegR_crossingHtpy, mul_zero]
        · rw [ccNegB_crossingHtpy, ccNegB_xl, ccNegB_crossingHtpy, mul_zero]
      xr := fun j u => by
        refine cc_ext k n i ?_ ?_ ?_ ?_
        · rw [ccPosB_crossingHtpy, ccPosB_xr, ccPosB_crossingHtpy, ccNegB_xr]
          exact (map_neg ((soergel k n i).xr j) _).symm
        · rw [ccPosR_crossingHtpy, ccPosR_xr, ccPosR_crossingHtpy, mul_zero]
        · rw [ccNegR_crossingHtpy, ccNegR_xr, ccNegR_crossingHtpy, mul_zero]
        · rw [ccNegB_crossingHtpy, ccNegB_xr, ccNegB_crossingHtpy, mul_zero]
      mem := fun p q u hu => by
        obtain ⟨-, -, h4⟩ := (mem_crossingCone_piece_iff k n i p q u).1 hu
        rw [add_zero, mem_crossingCone_piece_iff, ccPosB_crossingHtpy, ccPosR_crossingHtpy,
          ccNegR_crossingHtpy, ccNegB_crossingHtpy]
        refine ⟨⟨?_, zero_mem _⟩, zero_mem _, zero_mem _⟩
        have e : q + -1 = -1 ↔ q = 0 := by omega
        simp only [e]
        by_cases hq : q = 0
        · rw [if_pos hq] at h4 ⊢
          exact neg_mem h4
        · rw [if_neg hq] at h4 ⊢
          rw [(Submodule.mem_bot k).1 h4, neg_zero]
          exact zero_mem _ }
  incl_d := fun y => by
    refine cc_ext k n i ?_ ?_ ?_ ?_
    · rw [ccPosB_crossingIncl, diffFst_d, map_zero, neg_zero, ccPosB_d]
    · rw [ccPosR_crossingIncl, diffSnd_d, ccPosR_d, ccPosB_crossingIncl, map_neg, neg_neg,
        Crossing.mulMap_unitMap, diffMul_apply, mul_comm]
    · rw [ccNegR_crossingIncl, diffFst_d, ccNegR_d]
    · rw [ccNegB_crossingIncl, ccNegB_d, ccPosB_crossingIncl, ccNegR_crossingIncl,
        neg_add_cancel]
  proj_d := fun u => by
    refine diff_ext k n i ?_ ?_
    · rw [diffFst_crossingProj, ccNegR_d, diffFst_d]
    · rw [diffSnd_crossingProj, ccPosR_d, ccNegB_d, map_add, neg_add_cancel_left,
        Crossing.mulMap_unitMap, diffSnd_d, diffFst_crossingProj, diffMul_apply, mul_comm]
  proj_incl := fun y => by
    refine diff_ext k n i ?_ ?_
    · rw [diffFst_crossingProj, ccNegR_crossingIncl]
    · rw [diffSnd_crossingProj, ccPosR_crossingIncl, ccNegB_crossingIncl, map_zero, add_zero]
  incl_proj := fun u => by
    refine cc_ext k n i ?_ ?_ ?_ ?_
    · rw [map_sub, map_add, ccPosB_crossingIncl, diffFst_crossingProj, ccPosB_d,
        ccPosB_crossingHtpy, ccNegB_d]
      abel
    · rw [map_sub, map_add, ccPosR_crossingIncl, diffSnd_crossingProj, ccPosR_d,
        ccPosB_crossingHtpy, ccPosR_crossingHtpy, map_neg]
      abel
    · rw [map_sub, map_add, ccNegR_crossingIncl, diffFst_crossingProj, ccNegR_d,
        ccNegR_crossingHtpy]
      abel
    · rw [map_sub, map_add, ccNegB_crossingIncl, ccNegB_d, ccPosB_crossingHtpy,
        ccNegR_crossingHtpy, ccNegB_crossingHtpy, map_zero]
      abel
  proj_h := fun u => by
    refine diff_ext k n i ?_ ?_
    · rw [diffFst_crossingProj, ccNegR_crossingHtpy, map_zero]
    · rw [diffSnd_crossingProj, ccPosR_crossingHtpy, ccNegB_crossingHtpy, map_zero, add_zero,
        map_zero]
  h_incl := fun y => by
    refine cc_ext k n i ?_ ?_ ?_ ?_
    · rw [ccPosB_crossingHtpy, ccNegB_crossingIncl, neg_zero, map_zero]
    · rw [ccPosR_crossingHtpy, map_zero]
    · rw [ccNegR_crossingHtpy, map_zero]
    · rw [ccNegB_crossingHtpy, map_zero]
  h_h := fun u => by
    refine cc_ext k n i ?_ ?_ ?_ ?_
    · rw [ccPosB_crossingHtpy, ccNegB_crossingHtpy, neg_zero, map_zero]
    · rw [ccPosR_crossingHtpy, map_zero]
    · rw [ccNegR_crossingHtpy, map_zero]
    · rw [ccNegB_crossingHtpy, map_zero]

/-- The mapping cone of the crossing change `F_i → F_i⁻¹` is homotopy equivalent to the
two-term complex `R(-1)[1] → R(1)` given by the multiplication by `x_lo - x_hi`. -/
theorem htpyEquiv_crossingCone : HtpyEquiv (crossingCone k n i) (crossingDiff k n i) :=
  (crossingRetract k n i).htpyEquiv

end CrossingChange

end Soergel
