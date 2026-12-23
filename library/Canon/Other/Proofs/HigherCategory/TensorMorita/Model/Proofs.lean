import Canon.Other.Proofs.Category.Fusion.GlobalDim
import Canon.Other.Proofs.HigherCategory.Bordism.ExtendedFieldTheory
import Canon.Other.Proofs.HigherCategory.Bordism.Point
import Canon.Other.Proofs.HigherCategory.Bordism.Structured
import Canon.Other.Proofs.HigherCategory.CobordismHypothesis
import Canon.Other.Proofs.HigherCategory.CobordismHypothesis.FixedPoints
import Canon.Other.Proofs.HigherCategory.CobordismHypothesis.Structured
import Canon.Other.Proofs.HigherCategory.TensorMorita.BundledComposite
import Canon.Other.Proofs.HigherCategory.TensorMorita.Model
import Canon.Other.Proofs.HigherCategory.TensorMorita.Model.Fibrant
import Canon.Other.Proofs.Topology.SpecialUnitaryGroup
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.MoritaAssembly
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.MoritaCellData
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.StringPoint
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.TupleExists
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.RelativeProduct.Composite

/-!
# Proof: the Morita 3-category of finite tensor categories
-/

namespace Canon

/-- Over a perfect field the Morita 3-category exists, with Deligne products of any two objects and
composites of any two bimodule categories.

Route: DSS Theorem 2.2.18 takes it from Johnson-Freyd and Scheimbauer's higher categories of
algebra objects. Departure: these are not used. Finite tensor categories, bimodule categories and
bimodule functors are coded by collages over simplices and finite pointed sets, a diagram of
categories of strings (`moritaCondition.isStringDiagram`) that glues and splits
(`moritaStrings.isSegalDiagram`) and contains the cells (`moritaCellData`); its nerves, classified
in two directions and replaced injectively fibrantly, are the model
(`TensorMoritaCellData.nonempty_tensorMoritaModel`). The relative Deligne product, DSS Theorem
2.2.17: `FiniteBimoduleCat.exists_isComposite`. Rigidity of products over a perfect field,
Deligne's Prop. 5.17: `CollageBases.isMoritaDiagram`; the absolute products:
`FiniteTensorCat.exists_externalProduct`. -/
theorem nonempty_tensorMoritaModel_proved (k : Type) [Field k] [PerfectField k] :
    Nonempty (TensorMoritaModel k) ∧
      (∀ C C' : FiniteTensorCat.{0, 0, 1} k,
        ∃ P : FiniteTensorCat.{0, 0, 1} k, Nonempty (FiniteTensorCat.ExternalProduct C C' P)) ∧
      ∀ (B C D : FiniteTensorCat.{0, 0, 1} k)
        (M : FiniteBimoduleCat.{0, 0, 1} k B.carrier C.carrier)
        (N : FiniteBimoduleCat.{0, 0, 1} k C.carrier D.carrier),
          ∃ P : FiniteBimoduleCat.{0, 0, 1} k B.carrier D.carrier, M.IsComposite N P :=
  ⟨(moritaCellData k).nonempty_tensorMoritaModel moritaCondition.isStringDiagram
    (moritaStrings.isSegalDiagram k), FiniteTensorCat.exists_externalProduct,
    fun _ _ _ M N ↦ M.exists_isComposite N⟩

/-- Relative Deligne products exist, and over a perfect field the Morita 3-category.

Route: DSS Theorem 9 quotes its first part as Theorem 2.2.17 from Douglas, Schommer-Pries and
Snyder's paper on balanced tensor products: `FiniteBimoduleCat.exists_isComposite`; its second as
Theorem 2.2.18: `nonempty_tensorMoritaModel_proved`. -/
theorem exists_isBimoduleComposite_and_tensorMoritaModel_proved (k : Type) [Field k] :
    (∀ (B C D : FiniteTensorCat.{0, 0, 1} k)
      (M : FiniteBimoduleCat.{0, 0, 1} k B.carrier C.carrier)
      (N : FiniteBimoduleCat.{0, 0, 1} k C.carrier D.carrier),
        ∃ P : FiniteBimoduleCat.{0, 0, 1} k B.carrier D.carrier, M.IsComposite N P) ∧
      (PerfectField k → Nonempty (TensorMoritaModel k) ∧ ∀ C C' : FiniteTensorCat.{0, 0, 1} k,
        ∃ P : FiniteTensorCat.{0, 0, 1} k, Nonempty (FiniteTensorCat.ExternalProduct C C' P)) :=
  ⟨fun _ _ _ M N ↦ M.exists_isComposite N,
    fun _ ↦ ⟨(nonempty_tensorMoritaModel_proved k).1, (nonempty_tensorMoritaModel_proved k).2.1⟩⟩

end Canon
