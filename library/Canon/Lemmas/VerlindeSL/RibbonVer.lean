/-
The Verlinde category of quantum `SL_n` as a ribbon category.
-/
import Canon.Lemmas.TensorCat.QuotientRibbon
import Canon.Lemmas.TensorCat.RibbonDualChoice
import Canon.Lemmas.VerlindeSL.RibbonTilting
import Canon.Lemmas.VerlindeSL.StepMonodromy
import Canon.Lemmas.VerlindeSL.VectorObject
import Canon.Lemmas.VerlindeSL.WordEnd

/-!
# The ribbon structure of the Verlinde category of `SL_n`

For `c ^ n * q = 1` the braiding and the twist of the tilting comodules pass to the quotient by
the negligible morphisms.

* `VerlindeSL.Ver.braided`, `VerlindeSL.Ver.twist`: the braiding and the twist.
* `VerlindeSL.Ver.isRibbon_twist`: the twist is a ribbon structure, for every choice of duals.
* `VerlindeSL.Ver.twist_app_vectorObj`: it is `c * q ^ n` on the vector object.
* `VerlindeSL.Ver.braiding_vectorObj`: the braiding of the vector object with itself is
  `(c / q) (q ^ 2 - (1 + q ^ 2) e)`, with `e` the class of the antisymmetrizer.
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory QuantumGroup

namespace VerlindeSL

variable {q : ℂˣ} {n : ℕ} {c : ℂ} (hc : c ^ n * (q : ℂ) = 1)

/-- The braiding of the r-form of two copies of the vector comodule is `c / q` times the exchange
operator. -/
theorem braidMap_vectorComodule_self :
    (OqSL.rForm hc).braidMap (OqSL.vectorComodule q n) (OqSL.vectorComodule q n) =
      (c * (↑q⁻¹ : ℂ)) • FDComod.Hom.toLinearMap (OqSL.vectorExchange q n) := by
  rw [braidMap_vectorComodule, ← comm_comp_rightR_vectorComodule hc]
  refine TensorProduct.ext' fun x v => ?_
  induction v using Pi.single_induction with
  | zero => simp
  | add v w hv hw => simp only [TensorProduct.tmul_add, map_add, hv, hw]
  | single j a =>
    have ha : (Pi.single j a : Fin n → ℂ) = a • Pi.single j 1 := by
      rw [← Pi.single_smul', smul_eq_mul, mul_one]
    rw [ha, TensorProduct.tmul_smul, map_smul, map_smul, braidLin_tmul_single,
      LinearMap.comp_apply, rightR_tmul_single, map_sum]
    simp only [LinearEquiv.coe_coe, TensorProduct.comm_tmul]

/-- The braiding of the Verlinde category of `SL_n` for the scalar `c`. -/
@[instance_reducible]
noncomputable def Ver.braided : BraidedCategory (Ver q n).1 :=
  let _ := tiltingBraided hc
  TensorIdeal.Quotient.braidedCategory (negligibleIdeal q n)

/-- The twist of the Verlinde category of `SL_n` for the scalar `c`. -/
noncomputable def Ver.twist : 𝟭 (Ver q n).1 ≅ 𝟭 (Ver q n).1 :=
  TensorIdeal.Quotient.natIsoId (negligibleIdeal q n) (tiltingTwist hc)

/-- The twist of the Verlinde category satisfies the balancing axiom. -/
theorem Ver.isTwist_twist : @TensorCat.IsTwist _ _ _ (Ver.braided hc) (Ver.twist hc) :=
  let _ := tiltingBraided hc
  (isTwist_tiltingTwist hc).quotient (negligibleIdeal q n)

/-- The twist of the Verlinde category is a ribbon structure for every choice of duals, as soon
as the tilting comodules have duals. -/
theorem Ver.isRibbon_twist_of_rigid (hT : RightRigidCategory (tilting q n).FullSubcategory)
    (hR : RightRigidCategory (Ver q n).1) :
    @TensorCat.IsRibbon _ _ _ (Ver.braided hc) hR (Ver.twist hc) :=
  let _ := tiltingBraided hc
  let _ := Ver.braided hc
  (TensorCat.isRibbon_congr_rightRigid (negligibleIdeal q n).quotientRightRigid hR _).1
    ((isRibbon_tiltingTwist hc hT).quotient (negligibleIdeal q n))

/-- When `(q ^ 2) ^ j ≠ 1` for `0 < j < n` and `n ≥ 2`, the twist of the Verlinde category is a
ribbon structure for every choice of duals. -/
theorem Ver.isRibbon_twist (hn : 2 ≤ n) (h : ∀ j, 0 < j → j < n → (q ^ 2) ^ j ≠ 1)
    (hR : RightRigidCategory (Ver q n).1) :
    @TensorCat.IsRibbon _ _ _ (Ver.braided hc) hR (Ver.twist hc) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨h'⟩ := nonempty_rigidCategory_tilting (q := q) (m := m) (by omega)
    fun j hj hjm => h j hj (Nat.lt_succ_of_le hjm)
  exact Ver.isRibbon_twist_of_rigid hc h'.toRightRigidCategory hR

/-- The twist of the vector object is `c * q ^ n`. -/
theorem Ver.twist_app_vectorObj :
    (Ver.twist hc).hom.app (Ver.vectorObj q n) =
      (c * (q : ℂ) ^ n) • 𝟙 (Ver.vectorObj q n) := by
  have h := congrArg (negligibleIdeal q n).quotientFunctor.map (tiltingTwist_app_vector hc)
  rw [Functor.map_smul] at h
  exact h.trans (congrArg _ ((negligibleIdeal q n).quotientFunctor.map_id _))

/-- The braiding of the vector object of the Verlinde category with itself is
`(c / q) (q ^ 2 - (1 + q ^ 2) e)`, with `e` the class of the antisymmetrizer. -/
theorem Ver.braiding_vectorObj (h1 : 1 + (q : ℂ) ^ 2 ≠ 0) :
    ((Ver.braided hc).braiding (Ver.vectorObj q n) (Ver.vectorObj q n)).hom =
      (c * (↑q⁻¹ : ℂ)) • ((q : ℂ) ^ 2 • 𝟙 (Ver.vectorObj q n ⊗ Ver.vectorObj q n) -
        (1 + (q : ℂ) ^ 2) • Ver.squareAntisym q n) := by
  let _ := tiltingBraided hc
  let V : (tilting q n).FullSubcategory :=
    ⟨OqSL.vectorComodule q n, tilting_vectorComodule q n⟩
  have e : OqSL.vectorExchange q n = (q : ℂ) ^ 2 • (1 : End _) -
      (1 + (q : ℂ) ^ 2) • OqSL.vectorAntisym q n := by
    rw [OqSL.vectorAntisym, HeckeAlgebraB.Quadratic.idemOf, smul_smul, mul_inv_cancel₀ h1,
      one_smul, sub_sub_cancel]
  have hV : (β_ V V).hom = (c * (↑q⁻¹ : ℂ)) • ((q : ℂ) ^ 2 • 𝟙 (V ⊗ V) -
      (1 + (q : ℂ) ^ 2) • (ObjectProperty.homMk (OqSL.vectorAntisym q n) : V ⊗ V ⟶ V ⊗ V)) := by
    refine ObjectProperty.hom_ext _ (FDComod.hom_ext ?_)
    refine (braidMap_vectorComodule_self hc).trans ?_
    rw [e]
    rfl
  have h := congrArg (negligibleIdeal q n).quotientFunctor.map hV
  rw [Functor.map_smul, Functor.map_sub, Functor.map_smul, Functor.map_smul] at h
  refine h.trans ?_
  rw [(negligibleIdeal q n).quotientFunctor.map_id]
  rfl

end VerlindeSL
