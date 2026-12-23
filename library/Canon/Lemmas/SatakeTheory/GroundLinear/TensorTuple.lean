import Canon.Lemmas.DerivedGeometry.DG.GradedMultilinearRegroup
import Canon.Lemmas.DerivedGeometry.DG.SemifreeTensor
import Canon.Lemmas.SatakeTheory.GroundLinear.TupleMaps
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian

/-!
# Tensor products of semifree modules among all dg modules

Along a pointed map, a tuple of semifree modules over one algebra maps to the tuple of the tensor
products over the fibres, and this map is strongly coCartesian in the operator category of all dg
modules.

## Main definitions and results

* `SatakeTheory.toTensorTuple M α`, with `SatakeTheory.isStronglyCocartesian_toTensorTuple`.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry DerivedGeometry.Koszul

namespace SatakeTheory

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {n : FinPtd.{u}} {m : ℕ}
  (M : Fin n.card → SemifreeModule R.obj) (α : n ⟶ FinPtd.of.{u} m)

/-- The tuple of tensor products over the fibres of a pointed map. -/
noncomputable abbrev tensorTuple : ModuleTuple.{u} k :=
  ⟨R, FinPtd.of m, fun j => (semifreeTensor (𝟙 R.obj) M (fibre α j)).toDGModule⟩

/-- The map to the tuple of tensor products. -/
noncomputable def toTensorTuple :
    (⟨R, n, fun a => (M a).toDGModule⟩ : ModuleTuple.{u} k) ⟶ tensorTuple M α where
  algHom := 𝟙 R
  indexHom := α
  maps j := semifreeTensorMap (𝟙 R.obj) M (fibre α j)

/-- Maps out of a tuple factor uniquely through the tensor products over a factor of their maps
of positions. -/
theorem existsUnique_toTensorTuple_comp {Z : ModuleTuple.{u} k} (β : FinPtd.of.{u} m ⟶ Z.index)
    (F : (⟨R, n, fun a => (M a).toDGModule⟩ : ModuleTuple.{u} k) ⟶ Z)
    (hF : F.indexHom = α ≫ β) :
    ∃! G : tensorTuple M α ⟶ Z, G.indexHom = β ∧ toTensorTuple M α ≫ G = F := by
  obtain ⟨ψ, γ, f⟩ := F
  obtain rfl : γ = α ≫ β := hF
  let f₀ : ∀ j, MultilinearMap (𝟙 R.obj) (fun a => (M a).toDGModule) (fibre α j)
      (semifreeTensor (𝟙 R.obj) M (fibre α j)).toDGModule :=
    fun j => semifreeTensorMap (𝟙 R.obj) M (fibre α j)
  have hval : ∀ j b, (f₀ j).value (genTuple b) =
      (semifreeTensor (𝟙 R.obj) M (fibre α j)).gen b := fun j b =>
    DGModule.Homog.ext (sum_degree_genTuple b) (semifreeTensorMap_genTuple _ _ _ b)
  have key : ∀ l, ∃! G : MultilinearMap ψ.hom
      (fun j => (semifreeTensor (𝟙 R.obj) M (fibre α j)).toDGModule) (fibre β l) (Z.obj l), ∀ x,
        regroupValue f₀ G.toFun (fibre (α ≫ β : n ⟶ Z.index) l) x = (f l).toFun x := by
    intro l
    let f' : MultilinearMap (𝟙 R.obj ≫ ψ.hom) (fun a => (M a).toDGModule)
      (fibre (α ≫ β : n ⟶ Z.index) l) (Z.obj l) := f l
    obtain ⟨G, hG, huniq⟩ := existsUnique_comp_eq (ψ := ψ.hom) (M₀ := M)
      (Y := fun j => semifreeTensor (𝟙 R.obj) M (fibre α j)) f₀ (fun j => Equiv.refl _) hval
      (isPreimage_fibre α β l) f'
    exact ⟨G, fun x => congrArg (fun H => H.toFun x) hG,
      fun G' hG' => huniq G' (DerivedGeometry.MultilinearMap.ext hG')⟩
  choose G hG huniq using key
  refine ⟨⟨ψ, β, G⟩, ⟨rfl, ModuleTuple.Hom.ext (Category.id_comp _) rfl fun l x => hG l x⟩, ?_⟩
  rintro ⟨ψ', β', G'⟩ ⟨hβ, hcomp⟩
  obtain rfl : β' = β := hβ
  obtain rfl : ψ' = ψ := (Category.id_comp ψ').symm.trans (congrArg ModuleTuple.Hom.algHom hcomp)
  obtain rfl : G' = G := funext fun l => huniq l (G' l) fun x =>
    congrArg (fun K : (⟨R, n, fun a => (M a).toDGModule⟩ : ModuleTuple.{u} k) ⟶ Z =>
      (K.maps l).toFun x) hcomp
  rfl

/-- The map to the tuple of tensor products is strongly coCartesian. -/
theorem isStronglyCocartesian_toTensorTuple :
    (ModuleTuple.toFinPtd (k := k)).IsStronglyCocartesian
      (show (ModuleTuple.toFinPtd (k := k)).obj ⟨R, n, fun a => (M a).toDGModule⟩ ⟶
        FinPtd.of.{u} m from α) (toTensorTuple M α) := by
  refine { toIsHomLift := IsHomLift.map (ModuleTuple.toFinPtd (k := k)) (toTensorTuple M α),
           universal_property' := fun {Z} g F hF => ?_ }
  have h : F.indexHom = α ≫ g := (IsHomLift.eq_of_isHomLift (ModuleTuple.toFinPtd (k := k))
    ((show (ModuleTuple.toFinPtd (k := k)).obj ⟨R, n, fun a => (M a).toDGModule⟩ ⟶
      FinPtd.of.{u} m from α) ≫ g) F).symm
  obtain ⟨G, ⟨hG, hcomp⟩, huniq⟩ := existsUnique_toTensorTuple_comp M α g F h
  refine ⟨G, ⟨?_, hcomp⟩, fun G' h' => huniq G' ⟨?_, h'.2⟩⟩
  · rw [show g = (ModuleTuple.toFinPtd (k := k)).map G from hG.symm]
    exact IsHomLift.map (ModuleTuple.toFinPtd (k := k)) G
  · have := h'.1
    exact (@IsHomLift.eq_of_isHomLift _ _ _ _ (ModuleTuple.toFinPtd (k := k)) (tensorTuple M α) Z
      g G' this).symm

end SatakeTheory
