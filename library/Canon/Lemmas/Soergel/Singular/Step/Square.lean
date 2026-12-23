import Canon.Lemmas.Soergel.Singular.Step.Rings

/-!
# Five polynomials that satisfy the relation

Five monic polynomials of the degrees of `M_i` with `A B = C D` are the images of the five
polynomials of `M_i` under a homomorphism.  A root can be moved into or out of the common one
(`Soergel.Singular.IsSquare.split`, `Soergel.Singular.IsSquare.merge`), and the second strand can be
cut in one of size `c` and a single one (`Soergel.Singular.IsSquare.cross`).  The maps of the step
are such homomorphisms into an adjoined root modulo what kills a class, followed by the residue
(`Soergel.Singular.residueMap`).

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Singular.residueMap_eq`: the value as a residue.
* `Soergel.Singular.residueMap_residue`: the value on a residue as a double residue.
-/

open Polynomial

noncomputable section

namespace Soergel.Singular

variable {k : Type} [CommRing k] {a b c i : ℕ} {U V : Type*} [CommRing U] [CommRing V]

/-- Five polynomials of the degrees of `M_i` satisfying its relation. -/
structure IsSquare (a b i : ℕ) (Y A B C' D : U[X]) : Prop where
  common : HasTop i Y
  leftFirst : HasTop (a - i) A
  leftSecond : HasTop b B
  rightFirst : HasTop (b - i) C'
  rightSecond : HasTop a D
  relation : A * B = C' * D

theorem isSquare_squarePoly (k : Type) [CommRing k] (a b i : ℕ) :
    IsSquare a b i (squarePoly k a b i .common) (squarePoly k a b i .leftFirst)
      (squarePoly k a b i .leftSecond) (squarePoly k a b i .rightFirst)
      (squarePoly k a b i .rightSecond) :=
  ⟨hasTop_squarePoly k _, hasTop_squarePoly k _, hasTop_squarePoly k _, hasTop_squarePoly k _,
    hasTop_squarePoly k _, squarePoly_relation k a b i⟩

variable {Y A B C' D : U[X]}

theorem IsSquare.map (φ : U →+* V) (h : IsSquare a b i Y A B C' D) :
    IsSquare a b i (Y.map φ) (A.map φ) (B.map φ) (C'.map φ) (D.map φ) :=
  ⟨h.common.map φ, h.leftFirst.map φ, h.leftSecond.map φ, h.rightFirst.map φ,
    h.rightSecond.map φ, by rw [← Polynomial.map_mul, ← Polynomial.map_mul, h.relation]⟩

/-- A root of the two remaining polynomials joins the common one. -/
theorem IsSquare.split (h : IsSquare a b i Y A B C' D) (ha : i < a) (hb : i < b) {z : U}
    (hA : A.eval z = 0) (hC : C'.eval z = 0) :
    IsSquare a b (i + 1) (Y * (X - C z)) (A /ₘ (X - C z)) B (C' /ₘ (X - C z)) D := by
  refine ⟨h.common.mul (hasTop_X_sub_C z), HasTop.divByMonic_X_sub_C ?_ z, h.leftSecond,
    HasTop.divByMonic_X_sub_C ?_ z, h.rightSecond, divided_cross h.relation hA hC⟩
  · rw [show a - (i + 1) + 1 = a - i by omega]
    exact h.leftFirst
  · rw [show b - (i + 1) + 1 = b - i by omega]
    exact h.rightFirst

/-- A root of the common polynomial joins the two remaining ones. -/
theorem IsSquare.merge (h : IsSquare a b (i + 1) Y A B C' D) (ha : i < a) (hb : i < b) (z : U) :
    IsSquare a b i (Y /ₘ (X - C z)) ((X - C z) * A) B ((X - C z) * C') D := by
  refine ⟨h.common.divByMonic_X_sub_C z, ?_, h.leftSecond, ?_, h.rightSecond, ?_⟩
  · exact show 1 + (a - (i + 1)) = a - i by omega ▸ (hasTop_X_sub_C z).mul h.leftFirst
  · exact show 1 + (b - (i + 1)) = b - i by omega ▸ (hasTop_X_sub_C z).mul h.rightFirst
  · rw [mul_assoc, h.relation, mul_assoc]

/-- The second strand cut at a left root `β` and a right root `γ`. -/
theorem IsSquare.cross (h : IsSquare a (c + 1) i Y A B C' D) (hc : i ≤ c) {β γ : U}
    (hB : B.eval β = 0) (hC : C'.eval γ = 0) (hD : ((X - C γ) * D).eval β = 0) :
    IsSquare a c i Y A (B /ₘ (X - C β)) (C' /ₘ (X - C γ))
      (((X - C γ) * D) /ₘ (X - C β)) := by
  refine ⟨h.common, h.leftFirst, h.leftSecond.divByMonic_X_sub_C β,
    HasTop.divByMonic_X_sub_C ?_ γ,
    HasTop.divByMonic_X_sub_C (add_comm 1 a ▸ (hasTop_X_sub_C γ).mul h.rightSecond) β, ?_⟩
  · rw [show c - i + 1 = c + 1 - i by omega]
    exact h.rightFirst
  · refine (monic_X_sub_C β).isRegular.left ?_
    change (X - C β) * _ = (X - C β) * _
    have eB := mul_divByMonic_eq_iff_isRoot.mpr hB
    have eD := mul_divByMonic_eq_iff_isRoot.mpr hD
    have eC := mul_divByMonic_eq_iff_isRoot.mpr hC
    linear_combination A * eB - (C' /ₘ (X - C γ)) * eD + h.relation - D * eC

variable [Algebra k U]

variable (k) in
/-- The homomorphism out of `M_i` of five such polynomials. -/
def IsSquare.hom (h : IsSquare a b i Y A B C' D) : SquareRing k a b i →ₐ[k] U :=
  squareHom k Y h.leftFirst h.leftSecond h.rightFirst h.rightSecond h.relation

/-- The values of that homomorphism on the five polynomials. -/
theorem IsSquare.map_hom (h : IsSquare a b i Y A B C' D) :
    (squarePoly k a b i .common).map (h.hom k).toRingHom = Y ∧
    (squarePoly k a b i .leftFirst).map (h.hom k).toRingHom = A ∧
    (squarePoly k a b i .leftSecond).map (h.hom k).toRingHom = B ∧
    (squarePoly k a b i .rightFirst).map (h.hom k).toRingHom = C' ∧
    (squarePoly k a b i .rightSecond).map (h.hom k).toRingHom = D :=
  ⟨map_squareHom_common k Y _ _ _ _ _ h.common, map_squareHom_leftFirst k Y _ _ _ _ _,
    map_squareHom_leftSecond k Y _ _ _ _ _, map_squareHom_rightFirst k Y _ _ _ _ _,
    map_squareHom_rightSecond k Y _ _ _ _ _⟩

/-! ### Residues of classes -/

variable {R : Type*} [CommRing R] [Algebra k R] {T : Type*} [CommRing T] [Algebra k T]
  {P : R[X]} {cl : R[X]}

open RootCoefficient

/-- The class of a polynomial at the root, modulo what kills `cl` at the root. -/
abbrev classRing (P cl : R[X]) : Type _ := AdjoinRoot P ⧸ killing (AdjoinRoot.mk P cl)

/-- Evaluation at the root, modulo what kills `cl`. -/
def toClass (P cl : R[X]) : R[X] →+* classRing P cl :=
  (Ideal.Quotient.mk _).comp (AdjoinRoot.mk P)

/-- A polynomial that the class annihilates modulo `P` vanishes there. -/
theorem toClass_eq_zero {f : R[X]} (h : P ∣ cl * f) : toClass P cl f = 0 :=
  mk_killing_eq_zero (by rw [← map_mul, AdjoinRoot.mk_eq_zero]; exact h)

theorem eval_toClass (F : R[X][X]) (u : R[X]) :
    (F.map (toClass P cl)).eval (toClass P cl u) = toClass P cl (F.eval u) :=
  eval_map_apply _ _

theorem toClass_algebraMap (t : k) :
    toClass P cl (algebraMap k R[X] t) = algebraMap k (classRing P cl) t := by
  rw [IsScalarTower.algebraMap_apply k R R[X], Polynomial.algebraMap_eq, toClass,
    RingHom.comp_apply, AdjoinRoot.mk_C, IsScalarTower.algebraMap_apply k (AdjoinRoot P)
      (classRing P cl), IsScalarTower.algebraMap_apply k R (AdjoinRoot P)]
  rfl

/-- A map “pullback, class, residue”. -/
def residueMap (hP : P.Monic) (cl : R[X]) (H : T →ₐ[k] classRing P cl) : T →ₗ[k] R :=
  (rootCoeff hP (P.natDegree - 1)).restrictScalars k ∘ₗ classMap (AdjoinRoot.mk P cl) H

/-- The value is a residue. -/
theorem residueMap_eq {hP : P.Monic} (H : T →ₐ[k] classRing P cl) {x : T} {u : R[X]}
    (h : H x = toClass P cl u) : residueMap hP cl H x = residue P (cl * u) := by
  show rootCoeff hP _ (classMap _ H x) = _
  rw [classMap_eq_of_mk H h, ← map_mul, rootCoeff_mk_eq_residue hP rfl]

/-- The map is linear over elements that pull back to scalars. -/
theorem residueMap_mul {hP : P.Monic} (H : T →ₐ[k] classRing P cl) {r : T} {t : R}
    (h : H r = toClass P cl (C t)) (x : T) :
    residueMap hP cl H (r * x) = t * residueMap hP cl H x := by
  show rootCoeff hP _ (classMap _ H (r * x)) = t * rootCoeff hP _ (classMap _ H x)
  rw [classMap_mul H h x, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, rootCoeff_algebraMap_mul]

/-- The value on a residue is a double residue. -/
theorem residueMap_residue {hP : P.Monic} (H : T →ₐ[k] classRing P cl) {Q p : T[X]}
    (hQ : Q.Monic) {Q' p' : R[X][X]} (hQ' : Q'.Monic)
    (h₁ : Q.map H.toRingHom = Q'.map (toClass P cl))
    (h₂ : p.map H.toRingHom = p'.map (toClass P cl)) :
    residueMap hP cl H (residue Q p) = residue P (cl * residue Q' p') := by
  refine residueMap_eq H ?_
  show H.toRingHom (residue Q p) = _
  rw [← residue_map H.toRingHom hQ, h₁, h₂, residue_map _ hQ']

end Soergel.Singular
