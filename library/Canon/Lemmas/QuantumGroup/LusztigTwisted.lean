/-
Lusztig's algebra `f` with the map `r` is a twisted bialgebra.
-/
import Canon.Algebra.TwistedBialgebra
import Canon.QuantumGroup.LusztigComul
import Canon.Lemmas.Algebra.TwistedBialgebra
import Canon.Lemmas.QuantumGroup.LusztigIntegralWords
import Canon.Lemmas.QuantumGroup.LusztigTwisted.Free

/-!
# Lusztig's algebra `f` is a twisted bialgebra

For every Cartan datum, Lusztig's algebra `f` over `ℚ(q)`, graded by its weight spaces `f_ν`,
with his map `r : f → f ⊗ f` is a twisted bialgebra for the variable `q` and the pairing
`ν · ν'` of `ℕ[I]`: `r` is coassociative, respects the weights, is unital and multiplicative for
the twisted product of `f ⊗ f`, and the constant term is a counit.

Each law is the image under the projection `'f → f` of the same law in the free algebra `'f`.

## Main definitions

* `QuantumGroup.LusztigAlgebraB.gradedAlgebra`: the grading of `f` by its weight spaces.
* `QuantumGroup.LusztigAlgebraB.weightPairing`: the pairing of `ℕ[I]`.
* `QuantumGroup.LusztigAlgebraB.counit`: the constant term `f → ℚ(q)`.

## Main results

* `QuantumGroup.LusztigAlgebraB.comul_mul`: `r` is multiplicative for the twisted product.
* `QuantumGroup.LusztigAlgebraB.comul_coassoc`: `r` is coassociative.
* `QuantumGroup.LusztigAlgebraB.isTwistedBialgebra`: `f` with `r` is a twisted bialgebra.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-! ### The grading by weights -/

/-- Induction on a weight space: a property of the monomials of weight `ν` that is stable under
sums and scalar multiples holds on all of `f_ν`. -/
theorem weightSpace_induction {ν : I →₀ ℕ} {P : LusztigAlgebraB C → Prop}
    (hw : ∀ w : List I, LusztigFree.weight w = ν → P (mk C (LusztigFree.word w))) (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (a : RatFunc ℚ) x, P x → P (a • x))
    {x : LusztigAlgebraB C} (hx : x ∈ weightSpace C ν) : P x := by
  refine Submodule.span_induction (p := fun x _ => P x) ?_ h0 (fun x y _ _ => hadd x y)
    (fun a x _ => hsmul a x) hx
  rintro _ ⟨w, hw', rfl⟩
  exact hw w hw'

/-- The weight space decomposition: `f` is the direct sum of its weight spaces `f_ν`. -/
theorem isInternal_weightSpace [DecidableEq I] : DirectSum.IsInternal (weightSpace C) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨iSupIndep_weightSpace C, iSup_weightSpace C⟩

/-- The weight spaces `f_ν` make Lusztig's algebra `f` an `ℕ[I]`-graded algebra: `1` has
weight `0`, `f_ν f_ν' ⊆ f_(ν + ν')`, and `f` is the direct sum of the `f_ν`. -/
@[instance_reducible]
noncomputable def gradedAlgebra [DecidableEq I] : GradedAlgebra (weightSpace C) :=
  letI : SetLike.GradedMonoid (weightSpace C) :=
    { one_mem := one_mem_weightSpace C
      mul_mem := fun _ _ _ _ hx hy => mul_mem_weightSpace C hx hy }
  letI : DirectSum.Decomposition (weightSpace C) :=
    DirectSum.IsInternal.chooseDecomposition _ (isInternal_weightSpace C)
  { }

/-- The pairing `ν · ν'` of `ℕ[I]`: the bilinear extension of the pairing `i · j` of the Cartan
datum. -/
noncomputable def weightPairing : (I →₀ ℕ) →+ (I →₀ ℕ) →+ ℤ :=
  Finsupp.liftAddHom fun i : I => multiplesHom ((I →₀ ℕ) →+ ℤ)
    (Finsupp.liftAddHom fun j : I => multiplesHom ℤ (C.pairing i j))

/-- On the weights of two words the pairing of `ℕ[I]` is the sum of the `a · b` over the
letters `a` of the first word and `b` of the second. -/
theorem weightPairing_weight (u v : List I) :
    weightPairing C (LusztigFree.weight u) (LusztigFree.weight v) =
      LusztigFree.pairingWord C u v := by
  rw [LusztigFree.pairingWord_eq_sum_weight, weightPairing, Finsupp.liftAddHom_apply,
    Finsupp.sum, AddMonoidHom.finsetSum_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [multiplesHom_apply, AddMonoidHom.nsmul_apply, Finsupp.liftAddHom_apply, Finsupp.sum,
    Finsupp.sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [multiplesHom_apply, nsmul_eq_mul, nsmul_eq_mul, mul_assoc]

/-- The pairing of `ℕ[I]` on two simple roots is the pairing of the Cartan datum. -/
theorem weightPairing_single (i j : I) :
    weightPairing C (Finsupp.single i 1) (Finsupp.single j 1) = C.pairing i j := by
  simp [weightPairing]

/-! ### The comultiplication and the twisted product -/

/-- On the class of `x`, `r` is the image of `r (x)` under the projection `'f ⊗ 'f → f ⊗ f`. -/
theorem comul_mk (x : FreeAlgebra (RatFunc ℚ) I) :
    comul C (mk C x) = TensorProduct.map (mk C).toLinearMap (mk C).toLinearMap
      (LusztigFree.comul C x) := rfl

/-- Lusztig's map `r` respects the weights: it sends `f_ν` into the sum of the `f_ν' ⊗ f_ν''`
with `ν' + ν'' = ν`. -/
theorem comul_mem (ν : I →₀ ℕ) (x : LusztigAlgebraB C) (hx : x ∈ weightSpace C ν) :
    comul C x ∈ ⨆ p : {p : (I →₀ ℕ) × (I →₀ ℕ) // p.1 + p.2 = ν},
      LinearMap.range (TensorProduct.map (weightSpace C p.1.1).subtype
        (weightSpace C p.1.2).subtype) := by
  refine weightSpace_induction C
    (P := fun x => comul C x ∈
      ⨆ p : {p : (I →₀ ℕ) × (I →₀ ℕ) // p.1 + p.2 = ν},
        LinearMap.range (TensorProduct.map (weightSpace C p.1.1).subtype
          (weightSpace C p.1.2).subtype))
    (fun w hw => ?_) (by rw [map_zero]; exact zero_mem _)
    (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
    (fun a x hx => by rw [map_smul]; exact Submodule.smul_mem _ a hx) hx
  rw [comul_mk]
  refine Submodule.span_induction (p := fun t _ =>
    TensorProduct.map (mk C).toLinearMap (mk C).toLinearMap t ∈
      ⨆ p : {p : (I →₀ ℕ) × (I →₀ ℕ) // p.1 + p.2 = ν},
        LinearMap.range (TensorProduct.map (weightSpace C p.1.1).subtype
          (weightSpace C p.1.2).subtype)) ?_ ?_ ?_ ?_
    (LusztigFree.comul_word_mem_span C w)
  · rintro _ ⟨u, v, huv, rfl⟩
    rw [TensorProduct.map_tmul]
    exact Submodule.mem_iSup_of_mem ⟨(LusztigFree.weight u, LusztigFree.weight v), huv.trans hw⟩
      ⟨(⟨_, mk_word_mem_weightSpace C u⟩ : weightSpace C (LusztigFree.weight u)) ⊗ₜ[RatFunc ℚ]
        (⟨_, mk_word_mem_weightSpace C v⟩ : weightSpace C (LusztigFree.weight v)), by
        rw [TensorProduct.map_tmul, Submodule.subtype_apply, Submodule.subtype_apply,
          AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply]⟩
  · rw [map_zero]; exact zero_mem _
  · intro s t _ _ hs ht; rw [map_add]; exact add_mem hs ht
  · intro a s _ hs; rw [map_smul]; exact Submodule.smul_mem _ a hs

attribute [local instance] gradedAlgebra

/-- The projection `'f ⊗ 'f → f ⊗ f` carries the twisted product of `'f ⊗ 'f`, given on
monomials, to the twisted multiplication of `f ⊗ f` for the grading by weight spaces, the unit
`q` and the pairing of `ℕ[I]`. -/
theorem map_mk_twistedMul [DecidableEq I]
    (s t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I) :
    TensorProduct.map (mk C).toLinearMap (mk C).toLinearMap
        (LusztigFree.twistedMul C s t) =
      TwistedBialgebra.mul (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (weightPairing C) (weightSpace C)
        (TensorProduct.map (mk C).toLinearMap (mk C).toLinearMap s)
        (TensorProduct.map (mk C).toLinearMap (mk C).toLinearMap t) := by
  induction s using LusztigFree.tensor_induction_word with
  | hw u₁ u₂ =>
    induction t using LusztigFree.tensor_induction_word with
    | hw v₁ v₂ =>
      rw [LusztigFree.twistedMul_word, map_smul, TensorProduct.map_tmul,
        TensorProduct.map_tmul, TensorProduct.map_tmul, AlgHom.toLinearMap_apply,
        AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
        AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_mul, map_mul,
        TwistedBialgebra.mul_tmul_of_mem _ (weightPairing C) (weightSpace C) _ _
          (mk_word_mem_weightSpace C u₂) (mk_word_mem_weightSpace C v₁),
        weightPairing_weight, Units.val_zpow_eq_zpow_val, Units.val_mk0]
    | hadd t t' ht ht' => rw [map_add, map_add, map_add, map_add, ht, ht']
    | hsmul a t ht => rw [map_smul, map_smul, map_smul, map_smul, ht]
  | hadd s s' hs hs' =>
    rw [map_add, LinearMap.add_apply, map_add, map_add, map_add, LinearMap.add_apply, hs, hs']
  | hsmul a s hs =>
    rw [map_smul, LinearMap.smul_apply, map_smul, map_smul, map_smul, LinearMap.smul_apply, hs]

/-- `r (x y)` is the image in `f ⊗ f` of the twisted product in `'f ⊗ 'f` of `r` of
representatives of `x` and `y` in the free algebra. -/
theorem comul_mk_mul_mk (a b : FreeAlgebra (RatFunc ℚ) I) :
    comul C (mk C a * mk C b) = TensorProduct.map (mk C).toLinearMap (mk C).toLinearMap
      (LusztigFree.twistedMul C (LusztigFree.comul C a) (LusztigFree.comul C b)) := by
  rw [← map_mul, comul_mk, LusztigFree.comul_mul]

/-- `r` is multiplicative for the twisted product of `f ⊗ f`. -/
theorem comul_mul [DecidableEq I] (x y : LusztigAlgebraB C) :
    comul C (x * y) = TwistedBialgebra.mul (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (weightPairing C) (weightSpace C) (comul C x) (comul C y) := by
  induction x using induction_on with
  | h a =>
    induction y using induction_on with
    | h b => rw [comul_mk_mul_mk, map_mk_twistedMul, comul_mk, comul_mk]

/-! ### The counit -/

/-- `(1, x)` on the class of `x` is the constant term of `x`. -/
theorem form_one_mk (x : FreeAlgebra (RatFunc ℚ) I) :
    form C 1 (mk C x) = FreeAlgebra.algebraMapInv x := by
  rw [← map_one (mk C), form_mk, LusztigFree.form_one]

/-- The constant term of Lusztig's algebra `f`: the algebra homomorphism `f → ℚ(q)` that sends
every `θ_i` to `0`, induced by the constant term of the free algebra `'f`, which vanishes on the
radical of the form. -/
noncomputable def counit : LusztigAlgebraB C →ₐ[RatFunc ℚ] RatFunc ℚ :=
  Ideal.Quotient.liftₐ (LusztigFree.formRadical C) FreeAlgebra.algebraMapInv fun a ha => by
    rw [← form_one_mk, (mk_eq_zero_iff C a).mpr ha, map_zero]

/-- The constant term of `f` is the functional `(1, ·)` of Lusztig's form. -/
theorem counit_apply (x : LusztigAlgebraB C) : counit C x = form C 1 x := by
  induction x using induction_on with
  | h a => rw [form_one_mk]; rfl

/-- The constant term kills the generators. -/
theorem counit_theta (i : I) : counit C (theta C i) = 0 := by
  rw [counit_apply, form_one_theta]

/-- The constant term vanishes in nonzero weights. -/
theorem counit_eq_zero_of_mem_weightSpace {ν : I →₀ ℕ} (hν : ν ≠ 0) {x : LusztigAlgebraB C}
    (hx : x ∈ weightSpace C ν) : counit C x = 0 := by
  rw [counit_apply]
  exact form_one_eq_zero_of_mem_weightSpace C hν hx

/-- The functional `(1, ·)`, the constant term, is a counit on the left:
`((1, ·) ⊗ 1) r (x) = x`. -/
theorem lid_map_form_one_comul (x : LusztigAlgebraB C) :
    TensorProduct.lid (RatFunc ℚ) (LusztigAlgebraB C)
      (TensorProduct.map (form C 1) LinearMap.id (comul C x)) = x := by
  have h : ∀ t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I,
      TensorProduct.lid (RatFunc ℚ) (LusztigAlgebraB C)
        (TensorProduct.map (form C 1) LinearMap.id
          (TensorProduct.map (mk C).toLinearMap (mk C).toLinearMap t)) =
      mk C (TensorProduct.lid (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
        (TensorProduct.map
          (FreeAlgebra.algebraMapInv :
            FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap LinearMap.id t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ => simp [form_one_mk]
    | add a b ha hb => simp only [map_add, ha, hb]
  induction x using induction_on with
  | h a => rw [comul_mk, h, LusztigFree.lid_map_algebraMapInv_comul]

/-- The functional `(1, ·)` is a counit on the right: `(1 ⊗ (1, ·)) r (x) = x`. -/
theorem rid_map_form_one_comul (x : LusztigAlgebraB C) :
    TensorProduct.rid (RatFunc ℚ) (LusztigAlgebraB C)
      (TensorProduct.map LinearMap.id (form C 1) (comul C x)) = x := by
  have h : ∀ t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I,
      TensorProduct.rid (RatFunc ℚ) (LusztigAlgebraB C)
        (TensorProduct.map LinearMap.id (form C 1)
          (TensorProduct.map (mk C).toLinearMap (mk C).toLinearMap t)) =
      mk C (TensorProduct.rid (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I)
        (TensorProduct.map LinearMap.id
          (FreeAlgebra.algebraMapInv :
            FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x₁ x₂ => simp [form_one_mk]
    | add a b ha hb => simp only [map_add, ha, hb]
  induction x using induction_on with
  | h a => rw [comul_mk, h, LusztigFree.rid_map_algebraMapInv_comul]

/-- The constant term is a left counit of `r`. -/
theorem counit_rTensor_comul :
    (counit C).toLinearMap.rTensor (LusztigAlgebraB C) ∘ₗ comul C =
      TensorProduct.mk (RatFunc ℚ) (RatFunc ℚ) (LusztigAlgebraB C) 1 := by
  have hlin : (counit C).toLinearMap = form C 1 := LinearMap.ext (counit_apply C)
  refine LinearMap.ext fun x => ?_
  have h1 := lid_map_form_one_comul C x
  rw [hlin, LinearMap.comp_apply, TensorProduct.mk_apply, ← TensorProduct.lid_symm_apply,
    LinearEquiv.eq_symm_apply]
  exact h1

/-- The constant term is a right counit of `r`. -/
theorem counit_lTensor_comul :
    (counit C).toLinearMap.lTensor (LusztigAlgebraB C) ∘ₗ comul C =
      (TensorProduct.mk (RatFunc ℚ) (LusztigAlgebraB C) (RatFunc ℚ)).flip 1 := by
  have hlin : (counit C).toLinearMap = form C 1 := LinearMap.ext (counit_apply C)
  refine LinearMap.ext fun x => ?_
  have h1 := rid_map_form_one_comul C x
  rw [hlin, LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
    ← TensorProduct.rid_symm_apply, LinearEquiv.eq_symm_apply]
  exact h1

/-! ### Coassociativity -/

/-- `r` is coassociative on `f`: `(r ⊗ 1) r (x)` and `(1 ⊗ r) r (x)` agree in `f ⊗ f ⊗ f`. -/
theorem comul_coassoc (x : LusztigAlgebraB C) :
    TensorProduct.assoc (RatFunc ℚ) (LusztigAlgebraB C) (LusztigAlgebraB C) (LusztigAlgebraB C)
        (TensorProduct.map (comul C) LinearMap.id (comul C x)) =
      TensorProduct.map LinearMap.id (comul C) (comul C x) := by
  have h0 : ∀ (s : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I)
      (b : FreeAlgebra (RatFunc ℚ) I),
      TensorProduct.assoc (RatFunc ℚ) (LusztigAlgebraB C) (LusztigAlgebraB C) (LusztigAlgebraB C)
        (TensorProduct.map (mk C).toLinearMap (mk C).toLinearMap s ⊗ₜ[RatFunc ℚ] mk C b) =
      TensorProduct.map (mk C).toLinearMap
        (TensorProduct.map (mk C).toLinearMap (mk C).toLinearMap)
        (TensorProduct.assoc (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) (FreeAlgebra (RatFunc ℚ) I)
          (FreeAlgebra (RatFunc ℚ) I) (s ⊗ₜ[RatFunc ℚ] b)) := by
    intro s b
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a a' => simp
    | add a a' ha ha' => simp only [map_add, TensorProduct.add_tmul, ha, ha']
  have h1 : ∀ t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I,
      TensorProduct.assoc (RatFunc ℚ) (LusztigAlgebraB C) (LusztigAlgebraB C) (LusztigAlgebraB C)
        (TensorProduct.map (comul C) LinearMap.id
          (TensorProduct.map (mk C).toLinearMap (mk C).toLinearMap t)) =
      TensorProduct.map (mk C).toLinearMap
        (TensorProduct.map (mk C).toLinearMap (mk C).toLinearMap)
        (TensorProduct.assoc (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) (FreeAlgebra (RatFunc ℚ) I)
          (FreeAlgebra (RatFunc ℚ) I)
          (TensorProduct.map (LusztigFree.comul C) LinearMap.id t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_apply, comul_mk,
        h0]
    | add a b ha hb => simp only [map_add, ha, hb]
  have h2 : ∀ t : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I,
      TensorProduct.map LinearMap.id (comul C)
        (TensorProduct.map (mk C).toLinearMap (mk C).toLinearMap t) =
      TensorProduct.map (mk C).toLinearMap
        (TensorProduct.map (mk C).toLinearMap (mk C).toLinearMap)
        (TensorProduct.map LinearMap.id (LusztigFree.comul C) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_apply, comul_mk]
    | add a b ha hb => simp only [map_add, ha, hb]
  induction x using induction_on with
  | h a => rw [comul_mk, h1, h2, LusztigFree.comul_coassoc]

/-! ### The twisted bialgebra -/

/-- For every Cartan datum, Lusztig's algebra `f` over `ℚ(q)`, graded by its weight spaces, with
his map `r` is a twisted bialgebra for the variable `q` and the pairing of `ℕ[I]`. The counit is
the constant term. -/
theorem isTwistedBialgebra [DecidableEq I] :
    IsTwistedBialgebra (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (weightPairing C)
      (weightSpace C) (comul C) where
  coassoc := LinearMap.ext fun x => comul_coassoc C x
  comul_mem := comul_mem C
  comul_one := comul_one C
  comul_mul := comul_mul C
  exists_counit :=
    ⟨counit C, fun _ _ hν hx => counit_eq_zero_of_mem_weightSpace C hν hx,
      counit_rTensor_comul C, counit_lTensor_comul C⟩

end LusztigAlgebraB

end QuantumGroup
