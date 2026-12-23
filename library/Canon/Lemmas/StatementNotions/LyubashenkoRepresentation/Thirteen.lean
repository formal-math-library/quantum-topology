import Canon.Lemmas.Lyubashenko.GradedOperatorsThirteen
import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.Graded
import Canon.TensorCat.CoendTwist

/-!
# The operators of the coend for the modular category of `ℤ/3`

For graded vector spaces of `ℤ/3` over `ℤ/13` with braiding `3 ^ (x y)` the twist of the coend
multiplies `e_x` by `3 ^ (x ^ 2)`, the monodromy multiplies `e_x ⊗ e_y` by `3 ^ (x y)`, and the
quantum Fourier transform of the integral `c ∑ e_x` is `c` times the matrix `3 ^ (x y)`.

## Main definitions

* `StatementNotions.circulantThirteen`: the Fourier conjugate of the twist.
-/

noncomputable section

open CategoryTheory MonoidalCategory groupCohomology
open groupCohomology.mulAbelianCocycles₃ (toCocycle)

namespace StatementNotions

open TensorCat TensorCat.VecG Lyubashenko.Graded

attribute [local instance] fact_prime_thirteen

/-- The counit of the coend. -/
theorem isCoendCounit_thirteen : IsCoendCounit (𝟭 _) thirteenCoend coendι
    (coendCounit (ZMod 13) cyclicThirteen) :=
  isCoendCounit_coendCounit cyclicThirteen_assoc

/-- The multiplication of the coend. -/
theorem isDualCoendMul_thirteen :
    IsDualCoendMul (𝟭 (VecG (ZMod 13) (toCocycle cyclicThirteen))) isDualCoend_coendObj
      (coendMul (ZMod 13) cyclicThirteen) :=
  isDualCoendMul_coendMul cyclicThirteen cyclicThirteen_assoc isDualCoend_coendObj

/-- The monodromy of the coend with itself. -/
theorem isCoendMonodromy_thirteen : IsCoendMonodromy (𝟭 _) thirteenCoend coendι
    (coendMonodromyIso cyclicThirteen).hom :=
  isCoendMonodromy_coendMonodromyIso cyclicThirteen_assoc

/-- **The quantum Fourier transform** of the integral `c ∑ e_x` is `c` times the Fourier matrix. -/
theorem fourier_hom_eq_sTransformMinus (c : (ZMod 13)ˣ) :
    (fourier c).hom = sTransformMinus (𝟭 _) isCoendCounit_thirteen isCoendMonodromy_thirteen
      (weighted cyclicThirteen fun _ => (c : ZMod 13)) := by
  refine hom_ext fun (h : Multiplicative (ZMod 3)) (g : Multiplicative (ZMod 3)) =>
    Eq.trans ?_ (mat_sTransformMinus cyclicThirteen_assoc (c : ZMod 13) h g).symm
  change (c : ZMod 13) * 3 ^ (g.toAdd * h.toAdd).val = _
  congr 1
  revert h g
  decide

/-- The circulant matrix with the rows `11, 8, 8`. -/
def circulantThirteen : thirteenCoend ≅ thirteenCoend where
  hom := ofMat (Matrix.of fun h g : Multiplicative (ZMod 3) => if h = g then 11 else 8)
    fun _ _ h => absurd rfl h
  inv := ofMat (Matrix.of fun h g : Multiplicative (ZMod 3) => if h = g then 2 else 6)
    fun _ _ h => absurd rfl h
  hom_inv_id := by
    apply hom_ext
    intro (i : Multiplicative (ZMod 3)) (j : Multiplicative (ZMod 3))
    change ∑ l : Multiplicative (ZMod 3), (if i = l then (11 : ZMod 13) else 8) *
      (if l = j then 2 else 6) =
        (1 : Matrix (Multiplicative (ZMod 3)) (Multiplicative (ZMod 3)) (ZMod 13)) i j
    rw [Matrix.one_apply]
    revert i j
    decide
  inv_hom_id := by
    apply hom_ext
    intro (i : Multiplicative (ZMod 3)) (j : Multiplicative (ZMod 3))
    change ∑ l : Multiplicative (ZMod 3), (if i = l then (2 : ZMod 13) else 6) *
      (if l = j then 11 else 8) =
        (1 : Matrix (Multiplicative (ZMod 3)) (Multiplicative (ZMod 3)) (ZMod 13)) i j
    rw [Matrix.one_apply]
    revert i j
    decide

/-- The Fourier conjugate of the twist is a circulant matrix. -/
theorem fourier_conj_twist (c : (ZMod 13)ˣ) :
    fourier c ≪≫ coendTwistIso cyclicThirteen ≪≫ (fourier c).symm = circulantThirteen := by
  ext1
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, Iso.comp_inv_eq]
  apply hom_ext
  intro (h : Multiplicative (ZMod 3)) (g : Multiplicative (ZMod 3))
  rw [coendTwistIso, monoIso_hom, mat_comp_mono, mat_comp_apply]
  change (c : ZMod 13) * 3 ^ (g.toAdd * h.toAdd).val * (cyclicThirteen.1.2 g g : ZMod 13) =
    ∑ x : Multiplicative (ZMod 3), (if h = x then (11 : ZMod 13) else 8) *
      ((c : ZMod 13) * 3 ^ (g.toAdd * x.toAdd).val)
  simp only [mul_left_comm _ (c : ZMod 13), ← Finset.mul_sum, mul_assoc]
  congr 1
  revert h g
  decide

end StatementNotions

end
