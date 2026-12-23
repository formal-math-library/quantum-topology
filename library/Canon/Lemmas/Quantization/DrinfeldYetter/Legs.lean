/-
Legs of iterated tensor products of dimodules.
-/
import Canon.Lemmas.Quantization.DrinfeldYetter.Tensor

/-!
# Legs of iterated tensor products

Compatibility of the structures of the factors of a tensor product with sums, with the zero
structure and with the infinitesimal braiding.

## Main results

* `LieBialgebra.Dimodule.casimir_rTensor`, `LieBialgebra.Dimodule.casimir_lTensor`: whiskering
  commutes with the infinitesimal braiding.
* `LieBialgebra.Dimodule.endomorphisms`: the algebra of endomorphisms of a dimodule.
-/

open TensorProduct

universe u v w w'

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace LieBialgebra.Dimodule

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {L : LieBialgebra k g}
  {V : Type w} [AddCommGroup V] [Module k V] {W : Type w'} [AddCommGroup W] [Module k W]

/-- Two structures with the same action and coaction are equal. -/
theorem ext' {a b : Dimodule L V} (h : a.act = b.act) (h' : a.coact = b.coact) : a = b := by
  cases a
  cases b
  cases h
  cases h'
  rfl

/-- Letting a structure act on the left factor of `V ⊗ W` respects sums of commuting structures. -/
theorem add_rTensor {a b : Dimodule L V} (h : Commutes a b) :
    (a.add b h).rTensor W = (a.rTensor W).add (b.rTensor W) h.rTensor :=
  ext' (by ext x : 1; simp [LinearMap.rTensor_add])
    (by simp [rTensor_coact, LinearMap.rTensor_add, LinearMap.comp_add])

/-- Commuting structures on `W` still commute when they act on the right factor of `V ⊗ W`. -/
theorem Commutes.lTensor {a b : Dimodule L W} (h : Commutes a b) :
    Commutes (a.lTensor V) (b.lTensor V) := by
  refine ⟨fun x y => TensorProduct.ext' fun v w => by
      simpa using congrArg (v ⊗ₜ[k] ·) (LinearMap.congr_fun (h.act_act x y) w),
    fun x => TensorProduct.ext' fun v w => ?_, fun x => TensorProduct.ext' fun v w => ?_,
    TensorProduct.ext' fun v w => ?_⟩
  · have e := LinearMap.congr_fun (h.coact_act x) w
    simp only [LinearMap.comp_apply] at e
    simp only [lTensor_act, lTensor_coact, LinearMap.comp_apply, LinearMap.lTensor_tmul,
      LinearEquiv.coe_coe, e]
    induction b.coact w using TensorProduct.induction_on with
    | zero => simp
    | tmul z u => simp
    | add z u hz hu => simp only [map_add, tmul_add, hz, hu]
  · have e := LinearMap.congr_fun (h.coact_act' x) w
    simp only [LinearMap.comp_apply] at e
    simp only [lTensor_act, lTensor_coact, LinearMap.comp_apply, LinearMap.lTensor_tmul,
      LinearEquiv.coe_coe, e]
    induction a.coact w using TensorProduct.induction_on with
    | zero => simp
    | tmul z u => simp
    | add z u hz hu => simp only [map_add, tmul_add, hz, hu]
  · have hA : ∀ (c : Dimodule L W) (z : g ⊗[k] W),
        ((TensorProduct.leftComm k V g W).toLinearMap ∘ₗ c.coact.lTensor V).lTensor g
            (TensorProduct.leftComm k V g W (v ⊗ₜ[k] z)) =
          (TensorProduct.leftComm k V g W).toLinearMap.lTensor g
            (TensorProduct.leftComm k V g (g ⊗[k] W) (v ⊗ₜ[k] c.coact.lTensor g z)) := fun c z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul z u => simp
      | add z u hz hu => simp only [map_add, tmul_add, hz, hu]
    have e := LinearMap.congr_fun h.coact_coact w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at e
    simp only [lTensor_coact, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe]
    rw [hA, hA, e]
    induction a.coact.lTensor g (b.coact w) using TensorProduct.induction_on with
    | zero => simp
    | tmul z u =>
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul p q => simp
      | add p q hp hq => simp only [map_add, tmul_add, hp, hq]
    | add z u hz hu => simp only [map_add, tmul_add, hz, hu]

/-- Letting a structure act on the right factor of `V ⊗ W` respects sums of commuting structures. -/
theorem add_lTensor {a b : Dimodule L W} (h : Commutes a b) :
    (a.add b h).lTensor V = (a.lTensor V).add (b.lTensor V) h.lTensor :=
  ext' (by ext x : 1; simp [LinearMap.lTensor_add])
    (by simp [lTensor_coact, LinearMap.lTensor_add, LinearMap.comp_add])

/-- The zero structure on `V` gives the zero structure on `V ⊗ W`. -/
theorem trivial_rTensor : (trivial L V).rTensor W = trivial L (V ⊗[k] W) :=
  ext' (by ext x : 1; simp) (by simp [rTensor_coact])

/-- The zero structure on `W` gives the zero structure on `V ⊗ W`. -/
theorem trivial_lTensor : (trivial L W).lTensor V = trivial L (V ⊗[k] W) :=
  ext' (by ext x : 1; simp) (by simp [lTensor_coact])

/-- Sums of three pairwise commuting structures are associative. -/
theorem add_assoc' {a b c : Dimodule L V} (hab : Commutes a b) (hac : Commutes a c)
    (hbc : Commutes b c) :
    (a.add b hab).add c (hab.add_left hac hbc) =
      a.add (b.add c hbc) ((hbc.add_left hab.symm hac.symm).symm) :=
  ext' (by simp [_root_.add_assoc]) (by simp [_root_.add_assoc])

/-- The contraction of two structures acting on the left factor of `V ⊗ W` is their contraction on
`V`, whiskered with `W`. -/
theorem contract_rTensor (a b : Dimodule L V) :
    contract (a.rTensor W) (b.rTensor W) = (contract a b).rTensor W :=
  TensorProduct.ext' fun v w => by
    simp only [contract, rTensor_coact, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      LinearEquiv.coe_coe]
    induction b.coact v using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp
    | add p q hp hq => simp only [map_add, add_tmul, hp, hq]

/-- The contraction of two structures acting on the right factor of `V ⊗ W` is their contraction on
`W`, whiskered with `V`. -/
theorem contract_lTensor (a b : Dimodule L W) :
    contract (a.lTensor V) (b.lTensor V) = (contract a b).lTensor V :=
  TensorProduct.ext' fun v w => by
    simp only [contract, lTensor_coact, LinearMap.comp_apply, LinearMap.lTensor_tmul,
      LinearEquiv.coe_coe]
    induction b.coact w using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp
    | add p q hp hq => simp only [map_add, tmul_add, hp, hq]

/-- The infinitesimal braiding of two structures acting on the left factor of `V ⊗ W` is that of the
structures on `V`, whiskered with `W`. -/
theorem casimir_rTensor (a b : Dimodule L V) :
    casimir (a.rTensor W) (b.rTensor W) = (casimir a b).rTensor W := by
  rw [casimir, casimir, contract_rTensor, contract_rTensor, LinearMap.rTensor_add]

/-- The infinitesimal braiding of two structures acting on the right factor of `V ⊗ W` is that of
the structures on `W`, whiskered with `V`. -/
theorem casimir_lTensor (a b : Dimodule L W) :
    casimir (a.lTensor V) (b.lTensor V) = (casimir a b).lTensor V := by
  rw [casimir, casimir, contract_lTensor, contract_lTensor, LinearMap.lTensor_add]

/-- The algebra of endomorphisms of a dimodule. -/
def endomorphisms (a : Dimodule L V) : Subalgebra k (Module.End k V) where
  carrier := {T | IsHom LinearMap.id a a T}
  mul_mem' {S T} hS hT := by
    have h := IsHom.comp hS hT
    rw [LinearMap.id_comp] at h
    exact h
  add_mem' hS hT := hS.map_add hT
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (IsHom.id a).smul r

end LieBialgebra.Dimodule
