/-
The universal R-matrix as a family of operators on tensor products of modules.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.BlockTrace
import Canon.Lemmas.GarsideBaxter.Transfer.CartanPairing
import Canon.Lemmas.GarsideBaxter.Transfer.Evaluation
import Canon.Lemmas.QuantumAffine.Borel.QuasiRMatrix
import Canon.QuantumGroup.QuantumAffineTransferMatrix

/-!
# The universal R-matrix is one family

The Cartan part `q^{-t}` is a well-defined operator on a tensor product of a module spanned by
weight vectors and a type 1 module, so `Θ q^{-t}` exists there, and it is unique because weight
vectors span.

## Main statements

* `QuantumGroup.QuantumAffine.existsUnique_isRMatrixFamily`.
-/

open TensorProduct
open scoped ModuleCat

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- **There is exactly one universal R-matrix.** -/
theorem existsUnique_isRMatrixFamily (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {h : ℂ} (hh : Complex.exp h = q) :
    ∃! R, IsRMatrixFamily C q h R := by
  obtain ⟨Θ, hΘ, huniq⟩ := existsUnique_quasiRMatrix hC hind hq
  choose T hT using fun (V : ModuleCat.{0} (borel C q))
    (hV : (⨆ y : I → ℤ, Borel.weightSpace C q V (Borel.weightCharacter C q y)) = ⊤)
    (W : TypeOneModule C q) => GarsideBaxter.Transfer.exists_pairCartan hq hV W h
  refine ⟨fun V hV W β => Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ) (M := V) (N := W)
      (Algebra.TensorProduct.map (Algebra.lsmul ℂ ℂ V) W.loopEnd (Θ β)) * T V hV W,
    ⟨hh, Θ, hΘ, fun V hV W β y v hv => LinearMap.congr_fun
      (GarsideBaxter.Transfer.ext_of_iSup_eq_top W.typeOne.2
        (f := (Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ) (M := V) (N := W)
          (Algebra.TensorProduct.map (Algebra.lsmul ℂ ℂ V) W.loopEnd (Θ β)) * T V hV W) ∘ₗ
            TensorProduct.mk ℂ V W v)
        (g := (Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ) (M := V) (N := W)
          (Algebra.TensorProduct.map (Algebra.lsmul ℂ ℂ V) W.loopEnd (Θ β))) ∘ₗ
            TensorProduct.mk ℂ V W v ∘ₗ cartanFactor C q h y W) fun z w hw => ?_)⟩, ?_⟩
  · simp only [LinearMap.comp_apply, TensorProduct.mk_apply]
    rw [Module.End.mul_apply, hT V hV W y z v hv w hw,
      GarsideBaxter.Transfer.cartanFactor_apply_of_mem hq h y W hw, TensorProduct.tmul_smul]
  · rintro R ⟨-, Θ', hΘ', hR⟩
    obtain rfl := huniq Θ' hΘ'
    funext V hV W β
    refine TensorProduct.ext (GarsideBaxter.Transfer.ext_of_iSup_eq_top hV fun y v hv =>
      GarsideBaxter.Transfer.ext_of_iSup_eq_top W.typeOne.2 fun z w hw => ?_)
    show R V hV W β (v ⊗ₜ w) = (_ * _ : Module.End ℂ (V ⊗[ℂ] W)) (v ⊗ₜ w)
    rw [hR V hV W β y v hv w, Module.End.mul_apply, hT V hV W y z v hv w hw,
      GarsideBaxter.Transfer.cartanFactor_apply_of_mem hq h y W hw, TensorProduct.tmul_smul]

end QuantumGroup.QuantumAffine
