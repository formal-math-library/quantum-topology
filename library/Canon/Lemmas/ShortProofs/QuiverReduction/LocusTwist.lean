/-
An involution of the open locus of the framed representations of a quiver.
-/
import Canon.Lemmas.ShortProofs.QuiverFinite.DerivationSymmetry
import Canon.QuantumGroup.QuantumQuiver.HamiltonianLocus

/-!
# The twist of `M_fr(Q, d)°`

For every arrow the pair of matrices `(X, Y)` is replaced by `(X, -Y (1 + X Y)⁻¹)`.  This inverts
the factors `1 + X Y` and `1 + Y X` of the moment map, so it is an involution of `M_fr(Q, d)°`, and
it commutes with the change of basis.

## Main results

* `ShortProofs.QuiverReduction.locusTwist`: the involution, on functions.
* `ShortProofs.QuiverReduction.locusTwist_equivariant`: it is equivariant.
* `ShortProofs.QuiverReduction.map_momentFactor_locusTwist`: it inverts the factors.
-/

noncomputable section

universe u v

open QuantumGroup SourceTargetQuiver QuiverFrobenius ReductiveDatum

namespace ShortProofs.QuiverReduction

section Matrices

variable {m n B C : Type*} [DecidableEq m] [Fintype n] [CommRing B] [CommRing C]
  {X : Matrix m n B} {Y : Matrix n m B}

/-- A homomorphism on a factor `1 + X Y`. -/
theorem map_one_add_mul (f : B →+* C) (X : Matrix m n B) (Y : Matrix n m B) :
    (1 + X * Y).map f = 1 + X.map f * Y.map f := by
  rw [Matrix.map_add _ (map_add f), Matrix.map_one _ (map_zero f) (map_one f), Matrix.map_mul]

variable [Fintype m]

/-- A homomorphism on the determinant of a factor `1 + X Y`. -/
theorem map_det_one_add_mul (f : B →+* C) (X : Matrix m n B) (Y : Matrix n m B) :
    f (1 + X * Y).det = (1 + X.map f * Y.map f).det := by
  rw [← map_one_add_mul]
  exact f.map_det _

/-- A homomorphism commutes with the twist of a pair. -/
theorem map_mul_neg_inv (f : B →+* C) (h : IsUnit (1 + X * Y).det) :
    (Y * -(1 + X * Y)⁻¹).map f = Y.map f * -(1 + X.map f * Y.map f)⁻¹ := by
  rw [Matrix.map_mul, Matrix.map_neg _ (map_neg f), map_nonsing_inv f h, map_one_add_mul]

/-- The twist inverts the factor `1 + X Y`. -/
theorem one_add_mul_twist (h : IsUnit (1 + X * Y).det) :
    1 + X * (Y * -(1 + X * Y)⁻¹) = (1 + X * Y)⁻¹ := by
  have e := Matrix.mul_nonsing_inv _ h
  rw [Matrix.add_mul, Matrix.one_mul] at e
  rw [← Matrix.mul_assoc, Matrix.mul_neg, ← sub_eq_add_neg]
  exact (eq_sub_of_add_eq e).symm

/-- The twist inverts the factor `1 + Y X`. -/
theorem one_add_twist_mul [DecidableEq n] (h : IsUnit (1 + X * Y).det) :
    1 + Y * -(1 + X * Y)⁻¹ * X = (1 + Y * X)⁻¹ := by
  have e : Y * ((1 + X * Y) * (1 + X * Y)⁻¹) * X = Y * X := by
    rw [Matrix.mul_nonsing_inv _ h, Matrix.mul_one]
  refine (Matrix.inv_eq_right_inv ?_).symm
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_assoc] at e ⊢
  rw [← e]
  abel

/-- A homomorphism that twists a pair inverts both factors. -/
theorem map_factor_twist [DecidableEq n] {f : B →+* B} (h : IsUnit (1 + X * Y).det)
    (hX : X.map f = X) (hY : Y.map f = Y * -(1 + X * Y)⁻¹) :
    (1 + X * Y).map f = (1 + X * Y)⁻¹ ∧ (1 + Y * X)⁻¹.map f = 1 + Y * X := by
  have h' : IsUnit (1 + Y * X).det := Matrix.det_one_add_mul_comm X Y ▸ h
  refine ⟨?_, ?_⟩
  · rw [map_one_add_mul, hX, hY, one_add_mul_twist h]
  · rw [map_nonsing_inv f h', map_one_add_mul, hX, hY, one_add_twist_mul h,
      Matrix.nonsing_inv_nonsing_inv _ h']

/-- A homomorphism that twists a pair twists it back the second time. -/
theorem map_twist {f : B →+* B} (h : IsUnit (1 + X * Y).det) (hX : X.map f = X)
    (hY : Y.map f = Y * -(1 + X * Y)⁻¹) : (Y * -(1 + X * Y)⁻¹).map f = Y := by
  rw [map_mul_neg_inv f h, hX, hY, one_add_mul_twist h, Matrix.nonsing_inv_nonsing_inv _ h,
    Matrix.mul_assoc, neg_mul_neg, Matrix.nonsing_inv_mul _ h, Matrix.mul_one]

/-- A derivation that changes a pair by brackets does the same to the twisted pair. -/
theorem derivation_twist [DecidableEq n] [Algebra ℂ B] {D : Derivation ℂ B B} {S : Matrix m m B}
    {T : Matrix n n B} (h : IsUnit (1 + X * Y).det) (hX : X.map D = S * X - X * T)
    (hY : Y.map D = T * Y - Y * S) :
    (Y * -(1 + X * Y)⁻¹).map D = T * (Y * -(1 + X * Y)⁻¹) - Y * -(1 + X * Y)⁻¹ * S := by
  have e : (1 + X * Y).map D = S * (1 + X * Y) - (1 + X * Y) * S := by
    rw [Matrix.map_add _ (map_add D), map_derivation_one, map_derivation_mul, hX, hY]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc]
    abel
  rw [map_derivation_mul, Matrix.map_neg _ (map_neg D), derivation_nonsing_inv D S h e, hY]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  abel

end Matrices

variable {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ}

/-- The twist of a family of matrices: `(X, -Y (1 + X Y)⁻¹)` for every arrow. -/
def twistFamily {B : Type*} [CommRing B] (G : Q.MatrixFamily d B) : Q.MatrixFamily d B
  | .inl e => G (.inl e)
  | .inr e =>
    let X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) B := G (.inl e)
    let Y : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) B := G (.inr e)
    Y * -(1 + X * Y)⁻¹

variable [Fintype Q.I₁]

/-- The factors of the moment map are invertible on the locus. -/
theorem isUnit_det_locusFactor (e : Q.I₁) :
    let X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) _ := FramedLocusRing.gen ℂ Q d (.inl e)
    let Y : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) _ := FramedLocusRing.gen ℂ Q d (.inr e)
    IsUnit (1 + X * Y).det ∧ IsUnit (1 + Y * X).det := by
  have hf : familyEval (FramedLocusRing.gen ℂ Q d) = (toLocus (Q := Q) (d := d) : _ →ₐ[ℂ] _) :=
    MvPolynomial.algHom_ext fun a => MvPolynomial.aeval_X _ a
  have h : IsUnit (familyEval (FramedLocusRing.gen ℂ Q d) (locusDeterminant ℂ Q d)) := by
    rw [hf]
    exact IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (locusDeterminant ℂ Q d)) _
  rw [familyEval_locusDeterminant, IsUnit.prod_univ_iff] at h
  exact IsUnit.mul_iff.1 (h e)

/-- The factors of the twisted coordinates are invertible. -/
theorem isUnit_familyEval_twist :
    IsUnit (familyEval (twistFamily (FramedLocusRing.gen ℂ Q d)) (locusDeterminant ℂ Q d)) := by
  rw [familyEval_locusDeterminant, IsUnit.prod_univ_iff]
  intro e
  let X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) _ := FramedLocusRing.gen ℂ Q d (.inl e)
  let Y : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) _ := FramedLocusRing.gen ℂ Q d (.inr e)
  have h : IsUnit (1 + X * Y).det ∧ IsUnit (1 + Y * X).det := isUnit_det_locusFactor e
  refine IsUnit.mul (?_ : IsUnit (1 + X * (Y * -(1 + X * Y)⁻¹)).det)
    (?_ : IsUnit (1 + Y * -(1 + X * Y)⁻¹ * X).det)
  · rw [one_add_mul_twist h.1]
    exact Matrix.isUnit_nonsing_inv_det _ h.1
  · rw [one_add_twist_mul h.1]
    exact Matrix.isUnit_nonsing_inv_det _ h.2

/-- **The twist** `(X, Y) ↦ (X, -Y (1 + X Y)⁻¹)`, on functions. -/
def locusTwist : FramedLocusRing ℂ Q d →ₐ[ℂ] FramedLocusRing ℂ Q d :=
  (IsLocalization.Away.liftAlgHom (S := Localization.Away (locusDeterminant ℂ Q d))
    (locusDeterminant ℂ Q d) (f := familyEval (twistFamily (FramedLocusRing.gen ℂ Q d)))
    isUnit_familyEval_twist :)

/-- The values of the twist on the polynomial ring. -/
theorem locusTwist_toLocus (p : QuiverCoordinateRing ℂ Q d) :
    locusTwist (toLocus p) = familyEval (twistFamily (FramedLocusRing.gen ℂ Q d)) p :=
  IsLocalization.Away.lift_eq (S := Localization.Away (locusDeterminant ℂ Q d)) _
    isUnit_familyEval_twist p

/-- The values of the twist on the coordinates. -/
theorem map_locusTwist_gen (x : Q.I₁ ⊕ Q.I₁) :
    (FramedLocusRing.gen ℂ Q d x).map locusTwist = twistFamily (FramedLocusRing.gen ℂ Q d) x :=
  Matrix.ext fun i j =>
    (locusTwist_toLocus (QuiverCoordinateRing.gen ℂ Q d x i j)).trans (familyEval_X _ _)

/-- **The twist inverts the factors of the moment map.** -/
theorem map_momentFactor_locusTwist (e : Q.I₁) :
    let X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) _ := FramedLocusRing.gen ℂ Q d (.inl e)
    let Y : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) _ := FramedLocusRing.gen ℂ Q d (.inr e)
    (momentFactor ℂ Q d (.inl e)).map locusTwist = (1 + X * Y)⁻¹ ∧
      (momentFactor ℂ Q d (.inr e)).map locusTwist = 1 + Y * X :=
  map_factor_twist (f := (locusTwist (Q := Q) (d := d)).toRingHom) (isUnit_det_locusFactor e).1
    (map_locusTwist_gen (.inl e)) (map_locusTwist_gen (.inr e))

/-- **The twist is an involution.** -/
theorem locusTwist_locusTwist (z : FramedLocusRing ℂ Q d) : locusTwist (locusTwist z) = z := by
  have h : ((locusTwist (Q := Q) (d := d)).comp locusTwist :
      Localization.Away (locusDeterminant ℂ Q d) →ₐ[ℂ] FramedLocusRing ℂ Q d) =
      (AlgHom.id ℂ (FramedLocusRing ℂ Q d) :) := by
    refine IsLocalization.algHom_ext (Submonoid.powers (locusDeterminant ℂ Q d))
      (MvPolynomial.algHom_ext fun ⟨x, i, j⟩ => ?_)
    change locusTwist (locusTwist (FramedLocusRing.gen ℂ Q d x i j)) =
      FramedLocusRing.gen ℂ Q d x i j
    suffices h : ((FramedLocusRing.gen ℂ Q d x).map locusTwist).map locusTwist =
        FramedLocusRing.gen ℂ Q d x from congrFun (congrFun h i) j
    rw [map_locusTwist_gen]
    rcases x with e | e
    · exact map_locusTwist_gen (.inl e)
    · let X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) _ := FramedLocusRing.gen ℂ Q d (.inl e)
      let Y : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) _ := FramedLocusRing.gen ℂ Q d (.inr e)
      have h : IsUnit (1 + X * Y).det ∧ IsUnit (1 + Y * X).det := isUnit_det_locusFactor e
      have hX : X.map locusTwist = X := map_locusTwist_gen (.inl e)
      have hY : Y.map locusTwist = Y * -(1 + X * Y)⁻¹ := map_locusTwist_gen (.inr e)
      exact map_twist (f := (locusTwist (Q := Q) (d := d)).toRingHom) h.1 hX hY
  exact DFunLike.congr_fun h z

section Action

variable [DecidableEq Q.I₀]

omit [Fintype Q.I₁] in
/-- The derivation of a family of matrices at the vertices, evaluated at a family. -/
theorem map_familyEval_derivation {B : Type*} [CommRing B] [Algebra ℂ B]
    (M : ∀ r, Matrix (Fin (d r)) (Fin (d r)) ℂ) (H : Q.MatrixFamily d B) (x : Q.I₁ ⊕ Q.I₁) :
    ((coordMatrix x).map (familyDerivation M)).map (familyEval H) =
      (M (Q.doubledSource x)).transpose.map (algebraMap ℂ B) * H x -
        H x * (M (Q.doubledTarget x)).transpose.map (algebraMap ℂ B) := by
  have hC : ∀ {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ),
      (constMatrix (Q.Entry d) S).map (familyEval H) = S.map (algebraMap ℂ B) := fun S =>
    Matrix.ext fun i j => MvPolynomial.aeval_C _ _
  rw [map_familyDerivation, bracketWith, Matrix.map_sub _ (map_sub _), Matrix.map_mul,
    Matrix.map_mul, hC, hC, familyEval_coord]

omit [Fintype Q.I₁] in
/-- A derivation that changes a family by brackets commutes with the evaluation at the family. -/
theorem familyEval_familyDerivation {B : Type*} [CommRing B] [Algebra ℂ B] {D : Derivation ℂ B B}
    {M : ∀ r, Matrix (Fin (d r)) (Fin (d r)) ℂ} {H : Q.MatrixFamily d B}
    (hH : ∀ x, (H x).map D = (M (Q.doubledSource x)).transpose.map (algebraMap ℂ B) * H x -
      H x * (M (Q.doubledTarget x)).transpose.map (algebraMap ℂ B))
    (p : MvPolynomial (Q.Entry d) ℂ) :
    familyEval H (familyDerivation M p) = D (familyEval H p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [familyEval]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a v ha =>
    have hv : familyEval H (familyDerivation M (MvPolynomial.X v)) =
        D (familyEval H (MvPolynomial.X v)) :=
      (congrFun (congrFun ((map_familyEval_derivation M H v.1).trans (hH v.1).symm) v.2.1)
        v.2.2).trans (congrArg D (familyEval_X H v).symm)
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, ha, hv]

/-- The derivations of the locus change its coordinates by brackets. -/
theorem map_locusDerivation_gen (w : Q.I₀) (y : (gl (d w)).lieAlgebra ℂ) (x : Q.I₁ ⊕ Q.I₁) :
    let M := actingFamily w (lieVectorRep (d w) y)
    let L := Localization.Away (locusDeterminant ℂ Q d)
    let G : Q.MatrixFamily d L := FramedLocusRing.gen ℂ Q d
    (G x).map (locusDerivation w y) =
      (M (Q.doubledSource x)).transpose.map (algebraMap ℂ L) * G x -
        G x * (M (Q.doubledTarget x)).transpose.map (algebraMap ℂ L) := by
  intro M L G
  rw [← map_familyEval_derivation M G x]
  have e : (familyEval G : MvPolynomial (Q.Entry d) ℂ →ₐ[ℂ] L) =
      IsScalarTower.toAlgHom ℂ (MvPolynomial (Q.Entry d) ℂ) L :=
    MvPolynomial.algHom_ext fun a => MvPolynomial.aeval_X _ a
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, e]
  exact localizedDerivation_algebraMap _ _ _

/-- The twist commutes with the derivations. -/
theorem locusTwist_derivation (w : Q.I₀) (y : (gl (d w)).lieAlgebra ℂ)
    (z : Localization.Away (locusDeterminant ℂ Q d)) :
    (locusTwist (locusDerivation w y z) : Localization.Away (locusDeterminant ℂ Q d)) =
      locusDerivation w y (locusTwist z) := by
  let L := Localization.Away (locusDeterminant ℂ Q d)
  let τ : L →ₐ[ℂ] L := locusTwist
  refine intertwine_localization (Submonoid.powers (locusDeterminant ℂ Q d)) τ
    (locusDerivation w y) (locusDerivation w y) (fun p => ?_) z
  have e : locusDerivation w y (algebraMap _ L p) = algebraMap _ L (naturalDerivation w y p) :=
    localizedDerivation_algebraMap _ _ p
  rw [e]
  refine (locusTwist_toLocus _).trans (Eq.trans ?_
    (congrArg (locusDerivation w y) (locusTwist_toLocus p).symm))
  refine familyEval_familyDerivation (D := locusDerivation w y) (fun x => ?_) p
  rcases x with e | e
  · exact map_locusDerivation_gen w y (.inl e)
  · exact derivation_twist (isUnit_det_locusFactor e).1 (map_locusDerivation_gen w y (.inl e))
      (map_locusDerivation_gen w y (.inr e))

/-- **The twist is equivariant.** -/
theorem locusTwist_equivariant (w : Q.I₀) (h : (gl (d w)).envelopingAlgebra ℂ)
    (z : FramedLocusRing ℂ Q d) :
    locusTwist (((FramedLocusRing.action Q d).atVertex w).act h z) =
      ((FramedLocusRing.action Q d).atVertex w).act h (locusTwist z) := by
  induction h using envelopingAlgebra_induction (gl (d w)) generalizing z with
  | hr r =>
    rw [AlgHom.commutes]
    exact map_smul locusTwist r z
  | hι y =>
    exact (congrArg locusTwist (derivationAct_ι
        (A := Localization.Away (locusDeterminant ℂ Q d)) _ (locusDerivation w) y z)).trans
      ((locusTwist_derivation w y z).trans (derivationAct_ι
        (A := Localization.Away (locusDeterminant ℂ Q d)) _ (locusDerivation w) y
          (locusTwist z)).symm)
  | hmul a b ha hb => rw [map_mul, Module.End.mul_apply, Module.End.mul_apply, ha, hb]
  | hadd a b ha hb => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]

end Action

end ShortProofs.QuiverReduction

end
