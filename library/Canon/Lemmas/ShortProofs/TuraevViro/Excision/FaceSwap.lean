/-
Maps of state spaces that trade some 2-cells for others and keep the rest.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.TensorSwap
import Canon.Lemmas.StringNet.ExtendedCylinderUnit

/-!
# Trading 2-cells

Two cell decompositions with discs have some 2-cells in common, in the sense that these have the
same words under one labelling of each decomposition.  The vectors of the common 2-cells are
kept, those of the other 2-cells of the first decomposition are paired with functionals and those
of the second are given: this is a map of the state spaces supported on the two labellings.

## Main definitions

* `TuraevViro.Excision.faceSwap`: this map.

## Main results

* `TuraevViro.Excision.faceSwap_tprod`, `TuraevViro.Excision.faceSwap_tprod_of_ne`: its values on
  pure tensors.
-/

universe w v u t

noncomputable section

namespace TuraevViro.Excision

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open scoped TensorProduct

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  (M : CombinatorialMapB D V E F) (o : Orientation M) (base : {b : F → D // ∀ f, M.face (b f) = f})
  (M' : CombinatorialMapB D' V' E' F') (o' : Orientation M')
  (base' : {b : F' → D' // ∀ f, M'.face (b f) = f})

/-- The word of a 2-cell under a labelling. -/
abbrev cellWord (Y : F → Option (Center C)) (l : E → SimpleClass C) (f : F) : C :=
  discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f)

open Classical in
/-- The summand of a labelling of a vector, as a tensor product over the 2-cells. -/
def labelPart (Y : F → Option (Center C)) (l : E → SimpleClass C) :
    extendedStateSpace k C M o base Y →ₗ[k] ⨂[k] f, (𝟙_ C ⟶ cellWord M o base Y l f) :=
  DirectSum.component k (E → SimpleClass C)
    (fun l => extendedLabelledStateSpace k M o base Y fun e => (l e).out) l

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] in
/-- The summand of a vector of the labelling. -/
theorem labelPart_discLabelIncl (Y : F → Option (Center C)) (l : E → SimpleClass C)
    (y : ⨂[k] f, (𝟙_ C ⟶ cellWord M o base Y l f)) :
    labelPart k M o base Y l (discLabelIncl k M o base Y l y) = y := by
  classical
  exact DirectSum.component.lof_self k l _

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] in
/-- The summand of a vector of another labelling is zero. -/
theorem labelPart_discLabelIncl_of_ne (Y : F → Option (Center C)) {l m : E → SimpleClass C}
    (h : m ≠ l) (y : ⨂[k] f, (𝟙_ C ⟶ cellWord M o base Y m f)) :
    labelPart k M o base Y l (discLabelIncl k M o base Y m y) = 0 := by
  classical
  exact (DirectSum.component.of (R := k) l m _).trans (dif_neg h)

variable {G A A' : Type t} [Fintype A] {eG : G → F} {eA : A → F} {eG' : G → F'} {eA' : A' → F'}
  (hg : Function.Bijective (Sum.elim eG eA)) (hg' : Function.Bijective (Sum.elim eG' eA'))
  (Y : F → Option (Center C)) (Y' : F' → Option (Center C))
  (l : E → SimpleClass C) (l' : E' → SimpleClass C)
  (hw : ∀ g, cellWord M o base Y l (eG g) = cellWord M' o' base' Y' l' (eG' g))
  (α : ∀ a, (𝟙_ C ⟶ cellWord M o base Y l (eA a)) →ₗ[k] k)
  (β : ∀ a, 𝟙_ C ⟶ cellWord M' o' base' Y' l' (eA' a))

/-- The vectors of the common 2-cells kept, those of the others traded, at two labellings. -/
def faceSwap : extendedStateSpace k C M o base Y →ₗ[k] extendedStateSpace k C M' o' base' Y' :=
  discLabelIncl k M' o' base' Y' l' ∘ₗ
    tensorSwap hg hg' (fun g => Linear.rightComp k (𝟙_ C) (eqToHom (hw g))) α β ∘ₗ
    labelPart k M o base Y l

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] in
/-- The value at the vertices of the labelling. -/
theorem faceSwap_tprod (ψ : ∀ f, 𝟙_ C ⟶ cellWord M o base Y l f)
    (ψ' : ∀ f, 𝟙_ C ⟶ cellWord M' o' base' Y' l' f)
    (hG : ∀ g, ψ' (eG' g) = ψ (eG g) ≫ eqToHom (hw g)) (hA : ∀ a, ψ' (eA' a) = β a) :
    faceSwap k M o base M' o' base' hg hg' Y Y' l l' hw α β
        (discLabelIncl k M o base Y l (PiTensorProduct.tprod k ψ)) =
      (∏ a, α a (ψ (eA a))) • discLabelIncl k M' o' base' Y' l' (PiTensorProduct.tprod k ψ') := by
  rw [faceSwap, LinearMap.comp_apply, LinearMap.comp_apply, labelPart_discLabelIncl,
    tensorSwap_tprod hg hg' _ α β ψ ψ' hG hA, map_smul]

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] in
/-- The value at the vertices of another labelling is zero. -/
theorem faceSwap_tprod_of_ne {m : E → SimpleClass C} (h : m ≠ l)
    (y : ⨂[k] f, (𝟙_ C ⟶ cellWord M o base Y m f)) :
    faceSwap k M o base M' o' base' hg hg' Y Y' l l' hw α β
        (discLabelIncl k M o base Y m y) = 0 := by
  rw [faceSwap, LinearMap.comp_apply, LinearMap.comp_apply,
    labelPart_discLabelIncl_of_ne k M o base Y h, map_zero, map_zero]

end TuraevViro.Excision
