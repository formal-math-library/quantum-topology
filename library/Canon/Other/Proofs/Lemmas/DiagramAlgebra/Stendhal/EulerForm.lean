import Canon.Other.Proofs.DiagramAlgebra.Stendhal.EulerForm
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.FormOnWords
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Classes
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.GradedDimension
import Canon.Other.Proofs.Lemmas.QuantumGroup.StandardVectorPairing

/-!
# The Euler form of tensor product algebras

The Euler form on `K₀(T^lam)` is antilinear in the first variable, and on the classes of triples
it is the twisted Shapovalov form of their standard vectors.

## Main definitions

* `Canon.TensorProductAlgebra.eulerSeries`: the values of the form as Laurent series.

## Main statements

* `Canon.TensorProductAlgebra.eulerSeries_classOfList`: its values on the classes of triples.
* `Canon.TensorProductAlgebra.eulerForm_smul`: it is sesquilinear.
-/

noncomputable section

namespace Canon.TensorProductAlgebra

universe u v

open CategoryTheory Stendhal QuantumGroup
open KLR (laurentExpansion ratCoefficients)
open scoped Classical RatFunc

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  {ℓ : ℕ} (lam : Fin ℓ → I → ℕ)

/-- Additive maps out of `K₀(T^lam)` are determined by their values on the classes of modules. -/
lemma K0.addHom_ext {A : Type*} [AddCommGroup A] {f g : K0 P lam →+ A}
    (h : ∀ (ν : I →₀ ℕ) (M : GradedProjective (degreePiece P lam ν)),
      f (K0.of P lam M) = g (K0.of P lam M)) : f = g := by
  refine DirectSum.addHom_ext fun ν x => ?_
  let j : GradedProjective.K0 (degreePiece P lam ν) →+ K0 P lam :=
    DirectSum.of (fun μ => GradedProjective.K0 (degreePiece P lam μ)) ν
  exact DFunLike.congr_fun (SplitK0.hom_ext (f := f.comp j) (g := g.comp j) fun M => by
      have h' := h ν M
      simp only [K0.of, DirectSum.lof_eq_of] at h'
      exact h') x

/-- A power of `q` shifts a module. -/
lemma K0.of_T_smul {ν : I →₀ ℕ} (n : ℤ) (M : GradedProjective (degreePiece P lam ν)) :
    (LaurentPolynomial.T n : LaurentPolynomial ℤ) • K0.of P lam M =
      K0.of P lam ((GradedProjective.shift n).obj M) := by
  rw [K0.of, K0.of, ← map_smul, GradedProjective.K0.T_smul_of]

/-- The coefficients of the expansion of a Laurent polynomial are those of the polynomial. -/
lemma coeff_laurentExpansion (c : LaurentPolynomial ℤ) (n : ℤ) :
    (laurentExpansion c).coeff n = (c.coeff n : ℚ) := by
  induction c using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | C_mul_T m r =>
    rw [eq_intCast LaurentPolynomial.C r, map_mul, map_intCast, KLR.laurentExpansion_T,
      ← zsmul_eq_mul, ← zsmul_eq_mul]
    rcases eq_or_ne n m with rfl | h
    · simp [-zsmul_eq_mul, LaurentPolynomial.T_apply]
    · simp [-zsmul_eq_mul, LaurentPolynomial.T_apply, HahnSeries.coeff_single_of_ne h, Ne.symm h]

lemma laurentExpansion_injective : Function.Injective laurentExpansion :=
  (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).injective.comp integralLaurentHom_injective

/-- Between modules of one colour content it is the graded dimension of the maps. -/
lemma eulerForm_of {ν : I →₀ ℕ} (X Y : GradedProjective (degreePiece P lam ν)) :
    eulerForm P lam (K0.of P lam X) (K0.of P lam Y) = homDimension P lam X Y := by
  rw [eulerForm, K0.of, K0.of, DirectSum.lof_eq_of, DirectSum.toAddMonoid_of]
  show homDimensionHom P lam (GradedProjective.K0.of X)
    (DirectSum.of (fun ν => GradedProjective.K0 (degreePiece P lam ν)) ν
      (GradedProjective.K0.of Y) ν) = _
  rw [DirectSum.of_eq_same, homDimensionHom]
  exact (DFunLike.congr_fun (SplitK0.lift_of _ _ _ X) (SplitK0.of Y)).trans
    (SplitK0.lift_of _ _ _ Y)

/-- Modules of different colour contents are orthogonal. -/
lemma eulerForm_of_ne {ν μ : I →₀ ℕ} (h : ν ≠ μ) (X : GradedProjective (degreePiece P lam ν))
    (Y : GradedProjective (degreePiece P lam μ)) :
    eulerForm P lam (K0.of P lam X) (K0.of P lam Y) = 0 := by
  rw [eulerForm, K0.of, K0.of, DirectSum.lof_eq_of, DirectSum.toAddMonoid_of]
  show homDimensionHom P lam (GradedProjective.K0.of X)
    (DirectSum.of (fun ν => GradedProjective.K0 (degreePiece P lam ν)) μ
      (GradedProjective.K0.of Y) ν) = _
  rw [DirectSum.of_eq_of_ne _ _ _ h, map_zero]

/-- The Euler form with its values expanded as Laurent series over `ℚ`. -/
def eulerSeries : K0 P lam →+ K0 P lam →+ LaurentSeries ℚ :=
  (AddMonoidHom.compHom laurentExpansion.toAddMonoidHom).comp (eulerForm P lam)

lemma eulerSeries_apply (x y : K0 P lam) :
    eulerSeries P lam x y = laurentExpansion (eulerForm P lam x y) :=
  rfl

/-- Between modules of one colour content it is the graded dimension of the maps. -/
lemma eulerSeries_of {ν : I →₀ ℕ} (X Y : GradedProjective (degreePiece P lam ν)) :
    eulerSeries P lam (K0.of P lam X) (K0.of P lam Y) =
      (GradedProjective.homRank (degreePiece_bddBelow P lam) X Y).map (Int.castRingHom ℚ) := by
  ext n
  rw [eulerSeries_apply, eulerForm_of, coeff_laurentExpansion, coeff_homDimension,
    HahnSeries.map_coeff]
  rfl

/-- Modules of different colour contents are orthogonal. -/
lemma eulerSeries_of_ne {ν μ : I →₀ ℕ} (h : ν ≠ μ) (X : GradedProjective (degreePiece P lam ν))
    (Y : GradedProjective (degreePiece P lam μ)) :
    eulerSeries P lam (K0.of P lam X) (K0.of P lam Y) = 0 := by
  rw [eulerSeries_apply, eulerForm_of_ne P lam h, map_zero]

/-- A power of `q` comes out of the first variable inverted. -/
lemma eulerSeries_T_smul_left (n : ℤ) (x y : K0 P lam) :
    eulerSeries P lam ((LaurentPolynomial.T n : LaurentPolynomial ℤ) • x) y =
      HahnSeries.single (-n) 1 * eulerSeries P lam x y := by
  refine DFunLike.congr_fun (K0.addHom_ext P lam (f := ((eulerSeries P lam).flip y).comp
    (DistribSMul.toAddMonoidHom _ (LaurentPolynomial.T n : LaurentPolynomial ℤ)))
    (g := (AddMonoidHom.mulLeft (HahnSeries.single (-n) 1)).comp ((eulerSeries P lam).flip y))
    fun ν M => ?_) x
  refine DFunLike.congr_fun (K0.addHom_ext P lam
    (f := eulerSeries P lam ((LaurentPolynomial.T n : LaurentPolynomial ℤ) • K0.of P lam M))
    (g := (AddMonoidHom.mulLeft (HahnSeries.single (-n) 1)).comp
      (eulerSeries P lam (K0.of P lam M))) fun μ N => ?_) y
  rw [K0.of_T_smul, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft]
  rcases eq_or_ne ν μ with rfl | h
  · rw [eulerSeries_of, eulerSeries_of, GradedProjective.homRank_shift_left,
      KLR.map_single_one_mul]
  · rw [eulerSeries_of_ne P lam h, eulerSeries_of_ne P lam h, mul_zero]

/-- A power of `q` comes out of the second variable. -/
lemma eulerSeries_T_smul_right (n : ℤ) (x y : K0 P lam) :
    eulerSeries P lam x ((LaurentPolynomial.T n : LaurentPolynomial ℤ) • y) =
      HahnSeries.single n 1 * eulerSeries P lam x y := by
  refine DFunLike.congr_fun (K0.addHom_ext P lam
    (f := (eulerSeries P lam).flip ((LaurentPolynomial.T n : LaurentPolynomial ℤ) • y))
    (g := (AddMonoidHom.mulLeft (HahnSeries.single n 1)).comp ((eulerSeries P lam).flip y))
    fun ν M => ?_) x
  refine DFunLike.congr_fun (K0.addHom_ext P lam
    (f := (eulerSeries P lam (K0.of P lam M)).comp
      (DistribSMul.toAddMonoidHom _ (LaurentPolynomial.T n : LaurentPolynomial ℤ)))
    (g := (AddMonoidHom.mulLeft (HahnSeries.single n 1)).comp
      (eulerSeries P lam (K0.of P lam M))) fun μ N => ?_) y
  simp only [AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply, AddMonoidHom.coe_mulLeft,
    K0.of_T_smul]
  rcases eq_or_ne ν μ with rfl | h
  · rw [eulerSeries_of, eulerSeries_of, GradedProjective.homRank_shift_right,
      KLR.map_single_one_mul]
  · rw [eulerSeries_of_ne P lam h, eulerSeries_of_ne P lam h, mul_zero]

/-- The form is antilinear in the first variable. -/
lemma eulerSeries_smul_left (c : LaurentPolynomial ℤ) (x y : K0 P lam) :
    eulerSeries P lam (c • x) y =
      laurentExpansion (LaurentPolynomial.invert c) * eulerSeries P lam x y := by
  induction c using LaurentPolynomial.induction_on' generalizing x with
  | add p q hp hq =>
    rw [add_smul, map_add, AddMonoidHom.add_apply, hp, hq, map_add, map_add, add_mul]
  | C_mul_T m r =>
    rw [eq_intCast LaurentPolynomial.C r, mul_smul, Int.cast_smul_eq_zsmul, map_zsmul,
      AddMonoidHom.zsmul_apply, map_mul, map_mul, map_intCast, map_intCast, mul_assoc,
      ← zsmul_eq_mul, LaurentPolynomial.invert_T, KLR.laurentExpansion_T, eulerSeries_T_smul_left]

/-- The form is linear in the second variable. -/
lemma eulerSeries_smul_right (c : LaurentPolynomial ℤ) (x y : K0 P lam) :
    eulerSeries P lam x (c • y) = laurentExpansion c * eulerSeries P lam x y := by
  induction c using LaurentPolynomial.induction_on' generalizing y with
  | add p q hp hq => rw [add_smul, map_add, hp, hq, map_add, add_mul]
  | C_mul_T m r =>
    rw [eq_intCast LaurentPolynomial.C r, mul_smul, Int.cast_smul_eq_zsmul, map_zsmul,
      map_mul, map_intCast, mul_assoc, ← zsmul_eq_mul, KLR.laurentExpansion_T,
      eulerSeries_T_smul_right]

/-- The Euler form is antilinear in the first variable and linear in the second. -/
lemma eulerForm_smul (c d : LaurentPolynomial ℤ) (x y : K0 P lam) :
    eulerForm P lam (c • x) (d • y) =
      LaurentPolynomial.invert c * d * eulerForm P lam x y :=
  laurentExpansion_injective <| by
    rw [map_mul, map_mul, ← eulerSeries_apply, ← eulerSeries_apply, eulerSeries_smul_left,
      eulerSeries_smul_right, mul_assoc]

/-- The Euler form on the classes of triples is the form of their standard vectors. -/
theorem eulerSeries_classOfList (l l' : List (Option I)) :
    eulerSeries P lam (classOfList P lam l) (classOfList P lam l') =
      ((HighestWeightTensor.quasiRTwistedForm D lam
        (HighestWeightTensor.standardVector D lam l)
        (HighestWeightTensor.standardVector D lam l') : RatFunc ℚ) : LaurentSeries ℚ) := by
  have hzero : ∀ {l : List (Option I)}, redCount l ≠ ℓ →
      HighestWeightTensor.standardVector D lam l = 0 := fun h =>
    HighestWeightTensor.standardVector_eq_zero lam (by rwa [← redCount_eq_redStrands])
  by_cases h : redCount l = ℓ
  swap
  · simp [classOfList_of_redCount_ne P lam h, hzero h]
  by_cases h' : redCount l' = ℓ
  swap
  · simp [classOfList_of_redCount_ne P lam h', hzero h']
  obtain ⟨ν, w, rfl⟩ := exists_triple_val.2 h
  obtain ⟨μ, z, rfl⟩ := exists_triple_val.2 h'
  rw [classOfList_val, classOfList_val]
  rcases eq_or_ne ν μ with rfl | hne
  · rw [← eval₂_gdim P lam w z, eulerSeries_of]
    show _ = laurentExpansion (gdim P lam w z)
    ext n
    rw [HahnSeries.map_coeff, GradedProjective.coeff_homRank, coeff_laurentExpansion,
      ← finrank_projective_hom]
    rfl
  · rw [eulerSeries_of_ne P lam hne,
      HighestWeightTensor.quasiRTwistedForm_standardVector_eq_zero, map_zero]
    intro hp
    refine hne (KLR.toMultiset_injective ?_)
    have hcontent : ∀ {ν : I →₀ ℕ} (w : Triple ν ℓ),
        ((w.1.filterMap id : List I) : Multiset I) = Finsupp.toMultiset ν := fun w => by
      rw [← Multiset.filterMap_coe, w.2, Multiset.filterMap_add]
      simp [Multiset.filterMap_map, Multiset.eq_zero_iff_forall_notMem, Multiset.mem_replicate]
    rw [← hcontent w, ← hcontent z]
    exact Multiset.coe_eq_coe.2 hp

end Canon.TensorProductAlgebra

end
