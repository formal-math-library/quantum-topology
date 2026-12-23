import Canon.Lemmas.Soergel.Singular.SignedCrossing
import Canon.Lemmas.Soergel.Singular.Step.UpMaps

/-!
# The differentials of a crossing as residues

The maps `M_(i+1) → M_i` and `M_i → M_(i+1)` of a crossing are residues of lifts of their pullbacks
(`Soergel.Singular.squareDown_eq_residue`, `Soergel.Singular.squareUp_eq_residue`), so the maps
“pullback, class, residue” over a larger ring extend them (`Soergel.Singular.residueMap_downHom`,
`Soergel.Singular.residueMap_upHom`).  On the terms of a crossing the differential is that map to
the neighbouring term.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.residueMap_downHom`, `residueMap_upHom`.
* `Soergel.Singular.d_crossingSingle_succ_true`, `d_crossingSingle_castSucc_false` and the two
  vanishing differentials.
-/

open Polynomial

noncomputable section

namespace Soergel.Singular

open RootCoefficient

variable {k : Type} [CommRing k]

variable {R : Type*} [CommRing R] [Algebra k R] {T : Type*} [CommRing T] [Algebra k T]
  {a b j : ℕ}

/-- A lift to polynomials of the pullback of `squareDown`, the variable being the root. -/
def downLift (Y A B C' D : R[X]) (f : MvPolynomial (SquareGen a b (j + 1)) k) : R[X] :=
  MvPolynomial.aeval (downImage a b j (Y.map C) (A.map C) (B.map C) (C'.map C) (D.map C) X) f

/-- A ring map carries the lift to the lift. -/
theorem map_downLift {S : Type*} [CommRing S] [Algebra k S] (φ : R →+* S)
    (hφ : ∀ t, φ (algebraMap k R t) = algebraMap k S t) (Y A B C' D : R[X])
    (f : MvPolynomial (SquareGen a b (j + 1)) k) :
    (downLift Y A B C' D f).map φ =
      downLift (Y.map φ) (A.map φ) (B.map φ) (C'.map φ) (D.map φ) f := by
  rw [downLift, downLift, ← coe_mapRingHom, map_aeval_of_commutes (mapRingHom φ) fun t => by
    rw [IsScalarTower.algebraMap_apply k R R[X], IsScalarTower.algebraMap_apply k S S[X],
      Polynomial.algebraMap_eq, Polynomial.algebraMap_eq, coe_mapRingHom, map_C, hφ]]
  simp only [map_downImage, Polynomial.map_map, mapRingHom_comp_C, coe_mapRingHom, map_X]

/-- The value of `squareDown` as a residue. -/
theorem squareDown_eq_residue (ha : j < a) (hb : j < b)
    (f : MvPolynomial (SquareGen a b (j + 1)) k) :
    squareDown k ha hb (Ideal.Quotient.mk _ f) =
      residue (squarePoly k a b j .leftFirst) (squarePoly k a b j .rightSecond *
        downLift (squarePoly k a b j .common) (squarePoly k a b j .leftFirst)
          (squarePoly k a b j .leftSecond) (squarePoly k a b j .rightFirst)
          (squarePoly k a b j .rightSecond) f) := by
  nontriviality SquareRing k a b j
  rw [squareDown_mk, ← rootCoeff_mk_eq_residue (hasTop_squarePoly k _).monic
    (show _ = a - j - 1 by rw [(hasTop_squarePoly k _).natDegree_eq]),
    map_mul (AdjoinRoot.mk _)]
  congr 2
  · rw [downClass, downPoly, eval_map, ← aeval_def, AdjoinRoot.aeval_eq]
  · rw [downLift, map_aeval_of_commutes (AdjoinRoot.mk _) fun t => rfl]
    simp only [map_downImage, Polynomial.map_map, AdjoinRoot.mk_X]
    rfl

/-- **A residue of a pullback extends `squareDown`.** -/
theorem residueMap_downHom (φ : SquareRing k a b j →ₐ[k] R) (ha : j < a) (hb : j < b)
    (H : T →ₐ[k] classRing ((squarePoly k a b j SquareGen.leftFirst).map φ.toRingHom)
      ((squarePoly k a b j SquareGen.rightSecond).map φ.toRingHom))
    (g : SquareRing k a b (j + 1) →ₐ[k] T)
    (hg : H.comp g = ((isSquare_squarePoly k a b j).map φ.toRingHom).downHom k ha hb) {hP}
    (x : SquareRing k a b (j + 1)) :
    residueMap hP _ H (g x) = φ (squareDown k ha hb x) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [squareDown_eq_residue]
  refine (residueMap_eq H ?_).trans ((congrArg _ ((Polynomial.map_mul φ.toRingHom).trans
    (congrArg (_ * ·) (map_downLift φ.toRingHom φ.commutes _ _ _ _ _ f))).symm).trans
    (residue_map φ.toRingHom (hasTop_squarePoly k _).monic _))
  rw [downLift, map_aeval_of_commutes (toClass _ _) toClass_algebraMap, ← AlgHom.comp_apply, hg]
  simp only [map_downImage, Polynomial.map_map]
  refine congrArg (fun F => MvPolynomial.aeval (R := k) F f) (funext fun x => ?_)
  rcases x with r | r | r | r | r <;>
    simp only [squareImage, downImage, Polynomial.map_map, scalarClass,
      RingHom.comp_assoc] <;>
    first | rfl | rw [mul_comm]

/-- A lift to polynomials of the pullback of `squareUp`, the variable being the root. -/
def upLift (Y A B C' D : R[X]) (f : MvPolynomial (SquareGen a b j) k) : R[X] :=
  MvPolynomial.aeval (upImage a b j (Y.map C) (A.map C) (B.map C) (C'.map C) (D.map C) X) f

/-- A ring map carries the lift to the lift. -/
theorem map_upLift {S : Type*} [CommRing S] [Algebra k S] (φ : R →+* S)
    (hφ : ∀ t, φ (algebraMap k R t) = algebraMap k S t) (Y A B C' D : R[X])
    (f : MvPolynomial (SquareGen a b j) k) :
    (upLift Y A B C' D f).map φ =
      upLift (Y.map φ) (A.map φ) (B.map φ) (C'.map φ) (D.map φ) f := by
  rw [upLift, upLift, ← coe_mapRingHom, map_aeval_of_commutes (mapRingHom φ) fun t => by
    rw [IsScalarTower.algebraMap_apply k R R[X], IsScalarTower.algebraMap_apply k S S[X],
      Polynomial.algebraMap_eq, Polynomial.algebraMap_eq, coe_mapRingHom, map_C, hφ]]
  simp only [map_upImage, Polynomial.map_map, mapRingHom_comp_C, coe_mapRingHom, map_X]

/-- The value of `squareUp` as a residue. -/
theorem squareUp_eq_residue (ha : j < a) (hb : j < b) (f : MvPolynomial (SquareGen a b j) k) :
    squareUp k ha hb (Ideal.Quotient.mk _ f) =
      residue (squarePoly k a b (j + 1) .common)
        (upLift (squarePoly k a b (j + 1) .common) (squarePoly k a b (j + 1) .leftFirst)
          (squarePoly k a b (j + 1) .leftSecond) (squarePoly k a b (j + 1) .rightFirst)
          (squarePoly k a b (j + 1) .rightSecond) f) := by
  nontriviality SquareRing k a b (j + 1)
  rw [squareUp_apply, upHom_mk, ← rootCoeff_mk_eq_residue (hasTop_squarePoly k _).monic
    (show _ = j by rw [(hasTop_squarePoly k _).natDegree_eq, Nat.add_sub_cancel])]
  congr 1
  rw [upLift, map_aeval_of_commutes (AdjoinRoot.mk _) fun t => rfl]
  simp only [map_upImage, Polynomial.map_map, AdjoinRoot.mk_X]
  rfl

/-- **A residue of a pullback extends `squareUp`.** -/
theorem residueMap_upHom (φ : SquareRing k a b (j + 1) →ₐ[k] R) (ha : j < a) (hb : j < b)
    (H : T →ₐ[k] classRing ((squarePoly k a b (j + 1) SquareGen.common).map φ.toRingHom) 1)
    (g : SquareRing k a b j →ₐ[k] T)
    (hg : H.comp g = ((isSquare_squarePoly k a b (j + 1)).map φ.toRingHom).upHom k ha hb) {hP}
    (x : SquareRing k a b j) : residueMap hP _ H (g x) = φ (squareUp k ha hb x) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [squareUp_eq_residue]
  refine (residueMap_eq H ?_).trans ((congrArg _ ((one_mul _).trans
    (map_upLift φ.toRingHom φ.commutes _ _ _ _ _ f).symm)).trans
    (residue_map φ.toRingHom (hasTop_squarePoly k _).monic _))
  rw [upLift, map_aeval_of_commutes (toClass _ _) toClass_algebraMap, ← AlgHom.comp_apply, hg]
  simp only [map_upImage, Polynomial.map_map]
  refine congrArg (fun F => MvPolynomial.aeval (R := k) F f) (funext fun x => ?_)
  rcases x with r | r | r | r | r <;>
    simp only [squareImage, upImage, Polynomial.map_map, scalarClass, RingHom.comp_assoc]

/-! ### The differential on the terms -/

theorem d_crossingSingle_succ_true {b : ℕ} (j : Fin (min a b)) (y : SquareRing k a b ((j : ℕ) + 1)) :
    (signedCrossing k a b true).d (crossingSingle k a b true j.succ y) =
      crossingSingle k a b true j.castSucc
        (squareDown k (i := (j : ℕ)) (by omega) (by omega) y) := by
  funext l
  induction l using Fin.lastCases with
  | last =>
    exact (positiveD_last k a b _).trans
      (crossingSingle_apply_of_ne (Fin.castSucc_lt_last j).ne' _).symm
  | cast l =>
    refine (positiveD_castSucc k a b _ l).trans ?_
    rcases eq_or_ne l j with rfl | h
    · exact (congrArg _ (crossingSingle_apply_same (e := true) l.succ y)).trans
        (crossingSingle_apply_same (e := true) l.castSucc _).symm
    · exact ((congrArg _ (crossingSingle_apply_of_ne (e := true) (i := l.succ) (j := j.succ)
        (fun h' => h (Fin.succ_injective _ h')) y)).trans (map_zero _)).trans
          (crossingSingle_apply_of_ne (fun h' => h (Fin.castSucc_injective _ h')) _).symm

theorem d_crossingSingle_zero_true {b : ℕ} (y : SquareRing k a b 0) :
    (signedCrossing k a b true).d (crossingSingle k a b true 0 y) = 0 := by
  funext l
  induction l using Fin.lastCases with
  | last => exact positiveD_last k a b _
  | cast l =>
    exact (positiveD_castSucc k a b _ l).trans
      ((congrArg _ (crossingSingle_apply_of_ne (Fin.succ_ne_zero l) y)).trans (map_zero _))

theorem d_crossingSingle_castSucc_false {b : ℕ} (j : Fin (min a b)) (y : SquareRing k a b j) :
    (signedCrossing k a b false).d (crossingSingle k a b false j.castSucc y) =
      crossingSingle k a b false j.succ
        (squareUp k (i := (j : ℕ)) (by omega) (by omega) y) := by
  funext l
  induction l using Fin.cases with
  | zero =>
    exact (negativeD_zero k a b _).trans
      (crossingSingle_apply_of_ne (Fin.succ_ne_zero j).symm _).symm
  | succ l =>
    refine (negativeD_succ k a b _ l).trans ?_
    rcases eq_or_ne l j with rfl | h
    · exact (congrArg _ (crossingSingle_apply_same (e := false) l.castSucc y)).trans
        (crossingSingle_apply_same (e := false) l.succ _).symm
    · exact ((congrArg _ (crossingSingle_apply_of_ne (e := false) (i := l.castSucc)
        (j := j.castSucc) (fun h' => h (Fin.castSucc_injective _ h')) y)).trans (map_zero _)).trans
          (crossingSingle_apply_of_ne (fun h' => h (Fin.succ_injective _ h')) _).symm

theorem d_crossingSingle_last_false {b : ℕ} (y : SquareRing k a b (Fin.last (min a b))) :
    (signedCrossing k a b false).d (crossingSingle k a b false (Fin.last _) y) = 0 := by
  funext l
  induction l using Fin.cases with
  | zero => exact negativeD_zero k a b _
  | succ l =>
    exact (negativeD_succ k a b _ l).trans
      ((congrArg _ (crossingSingle_apply_of_ne (Fin.castSucc_lt_last l).ne y)).trans (map_zero _))

end Soergel.Singular
