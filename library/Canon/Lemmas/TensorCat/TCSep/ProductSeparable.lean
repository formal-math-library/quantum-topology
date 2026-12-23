/-
A Deligne tensor product of two separable tensor categories is separable.
-/
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.DrinfeldCenter.RegularSeparable
import Canon.Lemmas.TensorCat.Dual.CenterCoendProd
import Canon.Lemmas.TensorCat.Dual.CenterCoendSection
import Canon.Lemmas.TensorCat.Dual.DeligneRetract
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.TCSep.CenterAverage
import Canon.TensorCat.TC.Product

/-!
# Products of separable tensor categories

* `TensorCat.FinTensorCat.Product.isSeparable`: if the finite tensor category `E` is presented
  as a Deligne tensor product of two separable tensor categories `C` and `D`, then `E` is
  separable (Douglas, Schommer-Pries and Snyder, *Dualizable tensor categories*, Section 2.5).

The category `E` is semisimple, hence multifusion, and its morphisms are von Neumann regular;
by `TensorCat.IsMultifusion.isSeparable_of_regular_center` it is enough to find, for a
morphism `φ` of the Drinfeld centre of `E`, a morphism `ψ` of the centre with
`φ ≫ ψ ≫ φ = φ`. Each of `C` and `D` has an averaging datum
(`TensorCat.IsSeparable.exists_averagingDatum`), so `C × D` has one whose coend is universal
after the functors additive in each variable (`TensorCat.AveragingDatum.exists_prod`); every
object of `E` is a retract of an object `c ⊠ d`
(`TensorCat.IsDeligneTensorProduct.exists_retract_of_isSemisimple`). Averaging a regular
inverse of the underlying morphism of `φ` along the functor `(c, d) ↦ c ⊠ d` gives `ψ`
(`TensorCat.DrinfeldCenter.exists_comp_comp_eq_of_averagingDatum_functor`).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w

variable {k : Type w} [Field k]

/-- **A Deligne tensor product of separable tensor categories is separable.** Let the finite
tensor category `E` be presented as a Deligne tensor product of the finite tensor categories
`C` and `D`. If `C` and `D` are separable, so is `E`. -/
theorem FinTensorCat.Product.isSeparable {C D E : FinTensorCat.{w, w, w + 1} k}
    (T : Product C D E) (hC : IsSeparable k C.carrier) (hD : IsSeparable k D.carrier) :
    IsSeparable k E.carrier := by
  have hperf : PerfectField k := hC.1
  have hCmf : IsMultifusion k C.carrier := hC.2.1
  have hDmf : IsMultifusion k D.carrier := hD.2.1
  have hEss : IsSemisimple E.carrier := T.isDeligneTensorProduct.isSemisimple
  have hEmf : IsMultifusion k E.carrier :=
    { E.isFiniteAbelian, hEss with
      rigid := E.rigid
      monoidalPreadditiveB := inferInstance
      monoidalLinear := inferInstance }
  refine hEmf.isSeparable_of_regular_center fun φ => ?_
  -- the averaging datum of `C × D`
  obtain ⟨D₁, hD₁⟩ := hC.exists_averagingDatum
  obtain ⟨D₂, hD₂⟩ := hD.exists_averagingDatum
  obtain ⟨Dp, hDp⟩ := AveragingDatum.exists_prod D₁ hD₁ D₂ hD₂
  have hdual : ∀ U : C.carrier × D.carrier, ∃ U', Nonempty (ExactPairing U U') := by
    obtain ⟨r₁⟩ := C.rigid
    obtain ⟨r₂⟩ := D.rigid
    intro U
    exact ⟨(U.1ᘁ, U.2ᘁ), ⟨exactPairingProd U.1 U.1ᘁ U.2 U.2ᘁ⟩⟩
  have hker : Limits.HasKernels E.carrier := IsLocallyFinite.hasKernels k E.carrier
  refine DrinfeldCenter.exists_comp_comp_eq_of_averagingDatum_functor T.functor Dp hdual
    (fun G _ => hDp _ _ (fun c₂ => ?_) (fun c₁ => ?_)) (fun e => ?_) (fun f => ?_) φ
  · -- `(c, d) ↦ G (c ⊠ d)` is additive in `c`
    have a₁ : ((Functor.curry.obj T.functor).flip.obj c₂).Additive :=
      (T.isDeligneTensorProduct.isRightExactBilinear.2 c₂).1
    exact (inferInstance : (((Functor.curry.obj T.functor).flip.obj c₂) ⋙ G).Additive)
  · -- and in `d`
    have a₁ : ((Functor.curry.obj T.functor).obj c₁).Additive :=
      (T.isDeligneTensorProduct.isRightExactBilinear.1 c₁).1
    exact (inferInstance : (((Functor.curry.obj T.functor).obj c₁) ⋙ G).Additive)
  · -- every object of `E` is a retract of a pure tensor
    obtain ⟨m, n, s, r, hsr⟩ := T.isDeligneTensorProduct.exists_retract_of_isSemisimple e
    exact ⟨(m, n), s, r, hsr⟩
  · -- the morphisms of the semisimple category `E` are regular
    exact exists_comp_comp_eq_of_isSemisimple k f

end TensorCat
