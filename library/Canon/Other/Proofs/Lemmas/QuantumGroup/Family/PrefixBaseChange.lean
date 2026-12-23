import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.SingularTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.PowerTwist

/-!
# Extension of scalars of compressions from a tensor power

Extension of scalars carries the inclusion of `L ⊗ Z^{⊗m}` in `Y^{⊗(m+1)}`, the projection back and
the compressed double crossing to those of the extensions.

## Main results

* `Canon.WeightRepresentation.baseChangeTensorPower_prefixLoop`
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace Canon

universe u v w

namespace WeightRepresentation

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {S : Type u} [CommRing S] {q : Sˣ} (T : Type u) [CommRing T] [Algebra S T]
  {Y L Z : WeightRepresentation R q}

/-- Extension of scalars carries the inclusion to that of the extensions. -/
theorem baseChangePower_prefixIncl (iL : L ⟶ Y) (iZ : Z ⟶ Y) : ∀ m,
    mapBaseChange T (prefixIncl iL iZ m) ≫ (baseChangePower T Y (m + 1)).hom =
      (baseChangeTensorPower T L Z m).hom ≫
        prefixIncl (mapBaseChange T iL) (mapBaseChange T iZ) m
  | 0 => hom_ext (baseChange_ext₂ fun a (t : S) => by
      change (TensorProduct.AlgebraTensorModule.rid S T T ((1 : T) ⊗ₜ[S] (1 : S))) ⊗ₜ[T]
          ((1 : T) ⊗ₜ[S] iL.toLinearMap (t • a)) =
        (1 : T) ⊗ₜ[T] iL.toLinearMap.baseChange T
          (TensorProduct.AlgebraTensorModule.rid S T T ((1 : T) ⊗ₜ[S] t) • ((1 : T) ⊗ₜ[S] a))
      simp [TensorProduct.smul_tmul'])
  | m + 1 => hom_ext (baseChange_ext₂ fun a w => LinearMap.congr_fun
      (baseChange_ext₂
        (f := (mapBaseChange T (prefixIncl iL iZ (m + 1)) ≫
            (baseChangePower T Y (m + 2)).hom).toLinearMap ∘ₗ
          LinearMap.baseChange T (TensorProduct.mk S L.space (Z.tensorPower (m + 1)).space a))
        (g := ((baseChangeTensorPower T L Z (m + 1)).hom ≫
            prefixIncl (mapBaseChange T iL) (mapBaseChange T iZ) (m + 1)).toLinearMap ∘ₗ
          LinearMap.baseChange T (TensorProduct.mk S L.space (Z.tensorPower (m + 1)).space a))
        fun p x => congrArg (· ⊗ₜ[T] ((1 : T) ⊗ₜ[S] iZ.toLinearMap x)) (LinearMap.congr_fun
          (congrArg Hom.toLinearMap (baseChangePower_prefixIncl iL iZ m)) (1 ⊗ₜ (a ⊗ₜ p))))
      ((1 : T) ⊗ₜ[S] w))

/-- Extension of scalars carries the projection back to that of the extensions. -/
theorem baseChangePower_prefixRet (pL : Y ⟶ L) (pZ : Y ⟶ Z) : ∀ m,
    mapBaseChange T (prefixRet pL pZ m) ≫ (baseChangeTensorPower T L Z m).hom =
      (baseChangePower T Y (m + 1)).hom ≫
        prefixRet (mapBaseChange T pL) (mapBaseChange T pZ) m
  | 0 => hom_ext (baseChange_ext₂ fun (t : S) y => by
      change ((1 : T) ⊗ₜ[S] pL.toLinearMap (t • y)) ⊗ₜ[T]
          TensorProduct.AlgebraTensorModule.rid S T T ((1 : T) ⊗ₜ[S] (1 : S)) =
        pL.toLinearMap.baseChange T
          (TensorProduct.AlgebraTensorModule.rid S T T ((1 : T) ⊗ₜ[S] t) • ((1 : T) ⊗ₜ[S] y))
            ⊗ₜ[T] (1 : T)
      simp [TensorProduct.smul_tmul'])
  | m + 1 => hom_ext (baseChange_ext₂ fun w x => by
      have key := baseChange_ext₂
        (f := (baseChangeTensorPower T L Z (m + 1)).hom.toLinearMap ∘ₗ LinearMap.baseChange T
          ((associator L (Z.tensorPower m) Z).hom.toLinearMap ∘ₗ
            (TensorProduct.mk S (L.tensor (Z.tensorPower m)).space Z.space).flip
              (pZ.toLinearMap x)))
        (g := (associator (L.baseChange T) _ (Z.baseChange T)).hom.toLinearMap ∘ₗ
          (TensorProduct.mk T _ _).flip ((1 : T) ⊗ₜ[S] pZ.toLinearMap x) ∘ₗ
            (baseChangeTensorPower T L Z m).hom.toLinearMap) fun a p => rfl
      exact (LinearMap.congr_fun key (1 ⊗ₜ (prefixRet pL pZ m).toLinearMap w)).trans
        (congrArg (fun z => (associator (L.baseChange T) _ (Z.baseChange T)).hom.toLinearMap
          (z ⊗ₜ[T] ((1 : T) ⊗ₜ[S] pZ.toLinearMap x))) (LinearMap.congr_fun
            (congrArg Hom.toLinearMap (baseChangePower_prefixRet pL pZ m)) (1 ⊗ₜ w))))

/-- Extension of scalars carries a morphism at neighbouring places to that of the extension. -/
theorem baseChangePower_pairSeq (c : Y.tensor Y ⟶ Y.tensor Y) (N i : ℕ) :
    mapBaseChange T (pairSeq c N i : Y.tensorPower N ⟶ Y.tensorPower N) ≫
        (baseChangePower T Y N).hom =
      (baseChangePower T Y N).hom ≫ pairSeq (baseChangePair T c) N i := by
  rw [pairSeq, pairSeq]
  split_ifs with h
  · exact baseChangePower_powerPair T c N i h
  · exact (congrArg (· ≫ _) (mapBaseChange_id T _)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- Extension of scalars carries the compressed double crossing to that of the extensions. -/
theorem baseChangeTensorPower_prefixLoop (iL : L ⟶ Y) (iZ : Z ⟶ Y) (pL : Y ⟶ L) (pZ : Y ⟶ Z)
    (c : Y.tensor Y ⟶ Y.tensor Y) (n : ℕ) :
    mapBaseChange T (prefixLoop iL iZ pL pZ c n : L.tensor (Z.tensorPower n) ⟶ _) ≫
        (baseChangeTensorPower T L Z n).hom =
      (baseChangeTensorPower T L Z n).hom ≫ prefixLoop (mapBaseChange T iL) (mapBaseChange T iZ)
        (mapBaseChange T pL) (mapBaseChange T pZ) (baseChangePair T c) n := by
  simp only [prefixLoop, CategoryTheory.End.mul_def, mapBaseChange_comp, Category.assoc,
    baseChangePower_prefixRet T pL pZ n]
  rw [reassoc_of% (baseChangePower_pairSeq T c (n + 1) 0),
    reassoc_of% (baseChangePower_pairSeq T c (n + 1) 0),
    reassoc_of% (baseChangePower_prefixIncl T iL iZ n)]

end WeightRepresentation

end Canon
