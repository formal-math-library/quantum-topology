/-
Rigidity of the Verlinde categories of `SL_n`.
-/
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.KazhdanWenzl.WordCons
import Canon.Lemmas.QuantumMatrix.TransposeHom
import Canon.Lemmas.TensorCat.FullSubcategory
import Canon.Lemmas.Tilting.Ribbon.Braided
import Canon.Lemmas.VerlindeSL.Semisimple
import Canon.TensorCat.QuotientPivotal

/-!
# The Verlinde category of `SL_n` is a tensor category

The dual of a tilting module is a tilting module. So the tilting comodules of `O_q(SL_n)` have right
and left duals among the tilting comodules, and the Verlinde category, the quotient of the tilting
comodules by the negligible morphisms, is a tensor category, for every `q` and `n`.

## Main results

* `VerlindeSL.tilting_iff_of_exactPairing`: a comodule is tilting exactly when its dual is.
* `VerlindeSL.nonempty_rigidCategory`: the category of tilting comodules is rigid.
* `VerlindeSL.isTensor_ver`: the Verlinde category is a tensor category. The theorem
  `VerlindeSL.Ver.isTensor` is the case of the Verlinde fusion categories, where `q ^ 2` has order
  at least `n ≥ 2`.
-/

open CategoryTheory MonoidalCategory QuantumGroup Tilting

namespace VerlindeSL

variable {q : ℂˣ} {n : ℕ}

/-- A comodule with a right dual is tilting exactly when the dual is. -/
theorem tilting_iff_of_exactPairing (X Y : FDComod ℂ (OqSL ℂ q n).1) [ExactPairing X Y] :
    tilting q n X ↔ tilting q n Y := by
  cases n with
  | zero => simp only [tilting_iff_isTiltingComodule, isTiltingComodule_of_subsingleton]
  | succ n =>
    have hC := CartanDatum.isFiniteType_typeA n
    have : Fact (CartanDatum.typeA n).IsFiniteType := ⟨hC⟩
    let e : ((toRep q n).obj X)ᘁ ≅ (toRep q n).obj Y :=
      rightDualIso inferInstance (Functor.Monoidal.mapExactPairing (toRep q n) X Y)
    simp only [tilting_iff_isTilting]
    refine ⟨fun h => isTilting_of_iso _ q e (isTilting_rightDual _ q hC h), fun h => ?_⟩
    exact isTilting_of_iso _ q (PivotalCategoryB.pivotalIso ((toRep q n).obj X)).symm
      (isTilting_rightDual _ q hC (isTilting_of_iso _ q e.symm h))

variable (q n)

/-- The comodules of words are tilting. -/
theorem tilting_wordComodule : ∀ m : ℕ, tilting q n (OqSL.wordComodule q n m)
  | 0 => (tilting q n).prop_of_iso (OqSL.wordZeroIso q n).symm (tilting_unit q n)
  | m + 1 => (tilting q n).prop_of_iso (OqSL.wordConsIso q n m).symm
      (tilting_tensor (tilting_vectorComodule q n) (tilting_wordComodule m))

/-- The category of tilting comodules is rigid. -/
theorem nonempty_rigidCategory : Nonempty (RigidCategory (tilting q n).FullSubcategory) := by
  obtain ⟨_⟩ := FDComod.nonempty_rigidCategory
    (OqSL.isCoopAntipode_skewAntipode (q := q) (n := n))
  exact ⟨
    { rightDual X :=
        { rightDual := ⟨X.objᘁ, (tilting_iff_of_exactPairing X.obj _).1 X.property⟩
          exact := ObjectProperty.exactPairingFullSubcategory _ _ _ }
      leftDual X :=
        { leftDual := ⟨ᘁX.obj, (tilting_iff_of_exactPairing _ X.obj).2 X.property⟩
          exact := ObjectProperty.exactPairingFullSubcategory _ _ _ } }⟩

/-- **The Verlinde category of `SL_n` is a tensor category**: a locally finite abelian rigid
monoidal category with bilinear tensor product in which the endomorphisms of the unit object are the
scalars. The duals are the classes of the duals of tilting comodules. -/
theorem isTensor_ver : TensorCat.IsTensor ℂ (Ver q n).1 :=
  { Ver.isLocallyFinite (q := q) (n := n) with
    rigid := by
      obtain ⟨_⟩ := nonempty_rigidCategory q n
      exact ⟨TensorIdeal.Quotient.rigidCategory (negligibleIdeal q n)⟩
    monoidalPreadditiveB := inferInstance
    monoidalLinear := inferInstance
    unit_end := Ver.bijective_algebraMap_end_unit }

/-- The Verlinde category is a tensor category when `q ^ 2` has order at least `n ≥ 2`. -/
theorem Ver.isTensor (_hn : 2 ≤ n) (_hl : n ≤ orderOf (q ^ 2)) : TensorCat.IsTensor ℂ (Ver q n).1 :=
  isTensor_ver q n

variable {q n}

/-- The category of tilting comodules is rigid when `q ^ 2` has order larger than `n ≥ 1`. -/
theorem nonempty_rigidCategory_tilting {m : ℕ} (_hm : 0 < m)
    (_h : ∀ j, 0 < j → j ≤ m → (q ^ 2) ^ j ≠ 1) :
    Nonempty (RigidCategory (tilting q (m + 1)).FullSubcategory) :=
  nonempty_rigidCategory q (m + 1)

/-- The Verlinde category is rigid when `q ^ 2` has order at least `n ≥ 2`. -/
theorem Ver.nonempty_rigidCategory (_hn : 2 ≤ n) (_h : ∀ j, 0 < j → j < n → (q ^ 2) ^ j ≠ 1) :
    Nonempty (RigidCategory (negligibleIdeal q n).Quotient) :=
  (isTensor_ver q n).rigid

end VerlindeSL
