/-
The Hecke algebra on the tensor powers of the vector comodule of `O_q(SL_n)`.
-/
import Canon.Lemmas.Hecke.GenericSemisimple
import Canon.Lemmas.KazhdanWenzl.WordComoduleTower
import Canon.Lemmas.QuantumSchurWeyl.Transport
import Canon.Published.Hecke.TensorSpace

/-!
# The Hecke algebra on the tensor powers of the vector comodule

The proofs about the comodules of `O_q(SL_n)` use the Hecke algebra with the relation
`T² = (q² - 1) T + q²`.  Its generators are `q` times those with the relation
`T² = (q - q⁻¹) T + 1`, and with this change of generators its actions on words and on the
left-normed tensor powers of the vector comodule are Jimbo's representation.

## Main results

* `Published3.Links.WordHecke.heckeEquiv`: the two forms of the Hecke algebra.
* `Published3.Links.WordHecke.wordRep_eq`: the action on words.
* `Published3.Links.WordHecke.lpowHecke_eq`: the action on the tensor powers.
-/

noncomputable section

open CategoryTheory HeckeAlgebraB QuantumGroup QuantumSchurWeyl
open Published.Hecke (tensorRep)
open scoped TensorProduct MonoidalCategory

namespace Published3.Links.WordHecke

universe u

variable {k : Type u} [Field k] (q : kˣ) (n m : ℕ)

/-- The Hecke algebra with the relation `T² = (q² - 1) T + q²` is the one with the relation
`T² = (q - q⁻¹) T + 1`. -/
def heckeEquiv : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) m ≃ₐ[k]
    HeckeAlgebraB k ((q : k) - ((q⁻¹ : kˣ) : k)) 1 m :=
  (congrParam m (by rw [mul_sub, Units.mul_inv, sq]) (mul_one _).symm).trans
    (rescale m q ((q : k) - ((q⁻¹ : kˣ) : k)) 1).symm

private theorem congrParam_T {a a' b b' : k} (ha : a = a') (hb : b = b') (i : Fin (m - 1)) :
    congrParam m ha hb (T a b i) = T a' b' i := by
  subst ha hb
  rfl

/-- The generators with the first relation are `q` times those with the second one. -/
theorem heckeEquiv_T (i : Fin (m - 1)) : heckeEquiv q m (T _ _ i) = (q : k) • T _ _ i := by
  refine (AlgEquiv.symm_apply_eq (rescale m q ((q : k) - ((q⁻¹ : kˣ) : k)) 1)).2 ?_
  refine (congrParam_T m _ _ i).trans ?_
  rw [map_smul]
  refine Eq.trans ?_ (congrArg _ (rescaleHom_T m q _ _ i)).symm
  rw [smul_smul, Units.mul_inv, one_smul]

/-- **The action on words** is Jimbo's representation in the basis of the tensor power that consists
of the tensors of basis vectors. -/
theorem wordRep_eq (x : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) m) :
    OqSL.wordRep q n m x = (wordEquiv k n m).conj (tensorRep q n m (heckeEquiv q m x)) := by
  have h : OqSL.wordRep q n m = ((toWords k n m).toAlgHom.comp (tensorRep q n m)).comp
      (heckeEquiv q m).toAlgHom := algHom_ext _ _ fun i => by
    rw [TensorRep.rep_T]
    change _ = toWords k n m (tensorRep q n m (heckeEquiv q m (T _ _ i)))
    rw [heckeEquiv_T, map_smul, map_smul, tensorRep, lift_T, conj_adjacentOperator, exchange,
      smul_smul, mul_inv_cancel₀ q.ne_zero, one_smul, sq]
  exact DFunLike.congr_fun h x

/-- The tensor power of `kⁿ` is the space of the left-normed tensor power of the vector comodule. -/
def lpowEquiv : (⨂[k]^m (Fin n → k)) ≃ₗ[k]
    (KazhdanWenzl.lpow (OqSL.vectorComodule q n) m : FDComod k (OqSL k q n).1) :=
  (wordEquiv k n m).trans (LinearEquiv.ofLinearMap
    (FDComod.Hom.toLinearMap (OqSL.wordLpowIso q n m).hom)
    (FDComod.Hom.toLinearMap (OqSL.wordLpowIso q n m).inv)
    (by rw [← FDComod.toLinearMap_comp, Iso.inv_hom_id]; rfl)
    (by rw [← FDComod.toLinearMap_comp, Iso.hom_inv_id]; rfl) :
      ((Fin m → Fin n) →₀ k) ≃ₗ[k] _)

/-- The isomorphism takes the empty tensor to `1`. -/
theorem lpowEquiv_tprod_zero (v : Fin 0 → Fin n → k) :
    lpowEquiv q n 0 (PiTensorProduct.tprod k v) = (1 : k) := by
  have h : wordEquiv k n 0 (PiTensorProduct.tprod k v) = TensorRep.bas default :=
    (wordCoords_tprod v).trans (by simp)
  change FDComod.Hom.toLinearMap (OqSL.wordLpowIso q n 0).hom
    (wordEquiv k n 0 (PiTensorProduct.tprod k v)) = (1 : k)
  rw [h]
  exact Finsupp.single_eq_same

/-- The isomorphism takes a tensor of `m + 1` vectors to the tensor of its first `m` vectors,
tensored with the last one. -/
theorem lpowEquiv_tprod_succ (v : Fin (m + 1) → Fin n → k) :
    lpowEquiv q n (m + 1) (PiTensorProduct.tprod k v) =
      lpowEquiv q n m (PiTensorProduct.tprod k (Fin.init v)) ⊗ₜ[k] v (Fin.last m) := by
  have h : (lpowEquiv q n (m + 1)).toLinearMap.compMultilinearMap (PiTensorProduct.tprod k) =
      MultilinearMap.uncurryRight ((TensorProduct.mk k _ (Fin n → k)).compMultilinearMap
        ((lpowEquiv q n m).toLinearMap.compMultilinearMap (PiTensorProduct.tprod k))) := by
    refine Module.Basis.ext_multilinear (fun _ => Pi.basisFun k (Fin n)) fun f => ?_
    change TensorProduct.map (FDComod.Hom.toLinearMap (OqSL.wordLpowIso q n m).hom) LinearMap.id
        (OqSL.wordSuccEquiv n m (wordEquiv k n (m + 1) _)) =
      FDComod.Hom.toLinearMap (OqSL.wordLpowIso q n m).hom (wordEquiv k n m
        (PiTensorProduct.tprod k fun j => Pi.basisFun k (Fin n) (Fin.init f j))) ⊗ₜ _
    rw [wordEquiv_tprod, wordEquiv_tprod, TensorRep.bas, OqSL.wordSuccEquiv_single,
      TensorProduct.map_tmul]
    simp [TensorRep.bas]
  exact congrArg (fun F => F v) h

/-- **The action on the tensor powers** of the vector comodule is Jimbo's representation. -/
theorem lpowHecke_eq (x : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) m) :
    FDComod.Hom.toLinearMap (OqSL.lpowHecke q n m x) =
      (lpowEquiv q n m).conj (tensorRep q n m (heckeEquiv q m x)) := by
  rw [OqSL.lpowHecke_apply]
  refine LinearMap.ext fun t => ?_
  change FDComod.Hom.toLinearMap (OqSL.wordLpowIso q n m).hom (OqSL.wordRep q n m x
    (FDComod.Hom.toLinearMap (OqSL.wordLpowIso q n m).inv t)) = _
  rw [wordRep_eq]
  rfl

end Published3.Links.WordHecke
