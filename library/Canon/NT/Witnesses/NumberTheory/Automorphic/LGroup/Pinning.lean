import Canon.NumberTheory.Automorphic.LGroup.Pinning
import Canon.NumberTheory.Automorphic.LGroup.Pinning.Sanity

noncomputable section

open HopfAlgebra NT.Witnesses.NumberTheory.Automorphic.LGroup

namespace NT.Witnesses.NumberTheory.Automorphic.LGroup.Pinning

/-- The coordinate swap `x_{ij} ↦ x_{1-i, 1-j}` of `ℂ[GL₂]` (comorphism of `g ↦ w g w⁻¹`). -/
def weylAlgHom : GL2 ℂ →ₐ[ℂ] GL2 ℂ :=
  liftGL2 ![![x 1 1, x 1 0], ![x 0 1, x 0 0]]
    (IsUnit.of_mul_eq_one (dinv : GL2 ℂ) (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination det_mul_dinv (k := ℂ)))

lemma weylAlgHom_x (i j : Fin 2) : weylAlgHom (x i j) = x (1 - i) (1 - j) := by
  fin_cases i <;> fin_cases j <;> simp [weylAlgHom]

/-- `x_{ij} ↦ x_{1-i, 1-j}` as a bialgebra map `ℂ[GL₂] → ℂ[GL₂]`. -/
def weylBialgHom : GL2 ℂ →ₐc[ℂ] GL2 ℂ :=
  BialgHom.ofAlgHom weylAlgHom
    (algHom_ext fun i j => by
      rw [AlgHom.comp_apply, weylAlgHom_x, counit_x, counit_x]
      fin_cases i <;> fin_cases j <;> simp)
    (algHom_ext fun i j => by
      rw [AlgHom.comp_apply, comul_x, AlgHom.comp_apply, weylAlgHom_x, comul_x]
      fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_two, weylAlgHom_x, add_comm])

/-- The Weyl element `w = [[0, 1], [1, 0]] ∈ GL₂(ℂ)`. -/
def weylPt : Points ℂ (GL2 ℂ) ℂ :=
  Points.ofAlgHom ℂ (GL2 ℂ) (liftGL2 (k := ℂ) ![![0, 1], ![1, 0]] (by simp))

lemma weylPt_val (i j : Fin 2) :
    weylPt.val.ofConv (x i j) = if i = j then 0 else 1 := by
  rw [weylPt, ofAlgHom_val, liftGL2_x]
  fin_cases i <;> fin_cases j <;> simp

lemma one_val (i j : Fin 2) :
    (1 : Points ℂ (GL2 ℂ) ℂ).val.ofConv (x i j) = if i = j then 1 else 0 := by
  show (Algebra.ofId ℂ ℂ) (Bialgebra.counitAlgHom ℂ (GL2 ℂ) (x i j)) = _
  rw [counit_x]; split_ifs <;> simp

lemma weylPt_mul_self : weylPt * weylPt = 1 :=
  point_ext fun i j => by
    rw [mul_val, one_val]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, weylPt_val]

lemma weylPt_inv : weylPt⁻¹ = weylPt := inv_eq_of_mul_eq_one_right weylPt_mul_self

/-- `w g w⁻¹` is `g` read through `x_{ij} ↦ x_{1-i, 1-j}`. -/
lemma conj_ofConv (g : Points ℂ (GL2 ℂ) ℂ) :
    (weylPt * g * weylPt⁻¹).val.ofConv = g.val.ofConv.comp weylAlgHom := by
  rw [weylPt_inv]
  refine algHom_ext fun i j => ?_
  rw [AlgHom.comp_apply, weylAlgHom_x, mul_val]
  simp only [Fin.sum_univ_two, mul_val, weylPt_val]
  fin_cases i <;> fin_cases j <;> simp

/-- The conjugation `Int(w)` of `^L GL₂ = GL₂(ℂ) × Gal(ℚ̄/ℚ)` by the Weyl element `w`. -/
def weylConj : lGroupGL2.LGroup →* lGroupGL2.LGroup :=
  (MulAut.conj (SemidirectProduct.inl
    (show (convPointsFunctor ℂ (GL2 ℂ)).obj (.of ℂ ℂ) from weylPt) : lGroupGL2.LGroup)).toMonoidHom

lemma weylConj_left (y : lGroupGL2.LGroup) :
    (show Points ℂ (GL2 ℂ) ℂ from (weylConj y).left) =
      weylPt * (show Points ℂ (GL2 ℂ) ℂ from y.left) * weylPt⁻¹ := rfl

lemma weylConj_right (y : lGroupGL2.LGroup) : (weylConj y).right = y.right := by
  change (SemidirectProduct.inl _ * y * (SemidirectProduct.inl _)⁻¹ : lGroupGL2.LGroup).right = _
  simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right]
  change 1 * y.right * (1 : Field.absoluteGaloisGroup ℚ)⁻¹ = y.right
  rw [one_mul, inv_one, mul_one]

/-- The L-map `Int(w) : ^L GL₂ → ^L GL₂`, `w = [[0, 1], [1, 0]]`, of the L-group of split `GL₂`
over `ℚ` (Getz–Hahn §10.4: `Ĝ(ℂ)`-conjugates of L-maps are L-maps; here of the identity). On
`Ĝ = GL₂` it is induced by the bialgebra automorphism `x_{ij} ↦ x_{1-i, 1-j}` of `ℂ[GL₂]`.
See more: getz-hahn, §10.4, unnumbered, p. 49. -/
def gl2WeylLMap : lGroupGL2.LMap lGroupGL2 where
  toHom := weylConj
  rightHom_comp := MonoidHom.ext fun y => weylConj_right y
  exists_bialgHom := ⟨weylBialgHom, fun h => conj_ofConv h⟩
  continuous_toHom := by
    have hc : Continuous fun p : (GL2 ℂ → ℂ) × Field.absoluteGaloisGroup ℚ =>
        ((fun h => p.1 (weylAlgHom h)), p.2) := by fun_prop
    refine continuous_induced_rng.2 ((hc.comp continuous_induced_dom).congr fun y => ?_)
    refine Prod.ext (funext fun h => ?_) (weylConj_right y).symm
    change _ = (show Points ℂ (GL2 ℂ) ℂ from (weylConj y).left).val.ofConv h
    rw [weylConj_left, conj_ofConv]; rfl

/-- `Int(w)` is not the identity: it sends `[[1, 1], [0, 1]]` to a matrix with `(1, 0)` entry
`1`. -/
theorem gl2WeylLMap_toHom_ne_id : gl2WeylLMap.toHom ≠ MonoidHom.id _ := by
  intro h
  have e := congrArg (fun g : lGroupGL2.LGroup =>
    (show Points ℂ (GL2 ℂ) ℂ from g.left).val.ofConv (x 1 0))
    (DFunLike.congr_fun h (SemidirectProduct.inl (LGroupPinningSanity.upperPt 1)))
  have e' : (weylPt * rootPoint (rootHomGL2 ℂ true) (1 : ℂ) * weylPt⁻¹).val.ofConv (x 1 0) =
      (rootPoint (rootHomGL2 ℂ true) (1 : ℂ)).val.ofConv (x 1 0) := e
  rw [conj_ofConv, AlgHom.comp_apply, weylAlgHom_x] at e'
  change Polynomial.aeval (1 : ℂ) (rootHomGL2 ℂ true (x _ _)) =
    Polynomial.aeval (1 : ℂ) (rootHomGL2 ℂ true (x 1 0)) at e'
  simp [rootHomGL2_true_x] at e'

end NT.Witnesses.NumberTheory.Automorphic.LGroup.Pinning
