import Canon.Lemmas.FurtherTheory.IndCompletion.Proofs.Representable
import Canon.Lemmas.InfinityCat.CompactObjects.CompactColimits
import Canon.Lemmas.InfinityCat.Generation.CompactFactor
import Canon.Lemmas.SatakeTheory.IndCompletion.Proofs.Cardinal.FilteredSlices
import Canon.Bridge.Proofs.InfinityCat.Presheaves.RepresentableCompact
import Canon.Bridge.Proofs.InfinityCat.Presheaves.RepresentableIso
import Canon.Bridge.Proofs.InfinityCat.Presheaves.RestrictionInputs

/-!
# Slices of a Yoneda embedding over Ind-objects

An arrow from a `κ`-compact presheaf to an object of the Ind-category for `κ` factors through a
representable one: this passes to `κ`-filtered colimits.  Presheaves that are colimits of fewer than
`κ` representable ones are `κ`-compact, so the slices of a Yoneda embedding over the objects of the
Ind-category are `κ`-filtered.

See more: Lurie, *Higher topos theory*, Corollary 5.3.5.4.

## Main results

* `SatakeTheory.IndCompletion.exists_factor_of_mem_indCategory`
* `SatakeTheory.IndCompletion.isCardinalFiltered_comma_of_mem_indCategory`
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
open InfinityCat InfinityFoundations
open InfinityCat.KanExtensions (comma)

namespace SatakeTheory.IndCompletion

variable {C : SSet.{w + 1}} [Quasicategory C] [∀ n, Small.{w} (C.obj n)] {κ : Cardinal.{w}}
  {j : C ⟶ presheaves.{w} C}

/-- An arrow from a compact presheaf to an Ind-object factors through a value of a Yoneda
embedding. -/
theorem exists_factor_of_mem_indCategory (hj : IsYonedaEmbedding j) (hκ : κ.IsRegular)
    {X Y : (presheaves.{w} C) _⦋0⦌} (hX : X ∈ (indCategory C κ hκ).obj (op ⦋0⦌))
    (hY : SSet.IsCardinalCompact.{w} κ Y) (v : Edge Y X) :
    ∃ (c : C _⦋0⦌) (a : Edge Y (j.app _ c)) (b : Edge (j.app _ c) X),
      Nonempty (Edge.CompStruct a b v) := by
  have := SSet.kanComplexNerve_isQuasicategory.{w}
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  revert v
  refine (FurtherTheory.IndCompletion.mem_indCategory_iff_forall_of_isYonedaEmbedding hj hκ).1 hX
    (fun X ↦ ∀ v : Edge Y X, ∃ (c : C _⦋0⦌) (a : Edge Y (j.app _ c)) (b : Edge (j.app _ c) X),
      Nonempty (Edge.CompStruct a b v)) (fun c v ↦ ⟨c, v, Edge.id _, ⟨Edge.CompStruct.compId v⟩⟩) ?_
  intro K hKs p d hK hd hk v
  obtain ⟨k, g, ℓ, -, hg⟩ := (isColimitCocone_of_sset hd).exists_factor_of_isCardinalCompact hY hKs
    hK (hK.nonempty_vertex hκ.aleph0_le) v
  have hk' : ∀ g : Edge Y ((ι₀ ≫ coconeCylinder d).app _ k), ∃ (c : C _⦋0⦌)
      (a : Edge Y (j.app _ c)) (b : Edge (j.app _ c) ((ι₀ ≫ coconeCylinder d).app _ k)),
      Nonempty (Edge.CompStruct a b g) := by
    rw [ι₀_coconeCylinder]
    exact hk k
  obtain ⟨c, a, b, hab⟩ := hk' g
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (E := presheaves.{w} C)
    (Truncated.HomotopyCategory.homMk b.toTruncated ≫
      Truncated.HomotopyCategory.homMk ℓ.toTruncated)
  refine ⟨c, a, e, (TwoCells.nonempty_compStruct_iff _ _ _).2 ?_⟩
  rw [he, ← Category.assoc, (TwoCells.nonempty_compStruct_iff _ _ _).1 hab, hg]

/-- **The slices of a Yoneda embedding over Ind-objects are filtered.** -/
theorem isCardinalFiltered_comma_of_mem_indCategory (hj : IsYonedaEmbedding j) (hκ : κ.IsRegular)
    {X : (presheaves.{w} C) _⦋0⦌} (hX : X ∈ (indCategory C κ hκ).obj (op ⦋0⦌)) :
    SSet.IsCardinalFiltered.{w} κ (comma j X) := by
  have := SSet.kanComplexNerve_isQuasicategory.{w}
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  refine isCardinalFiltered_comma_of_factors (isFullyFaithful_of_isYonedaEmbedding_small hj) X
    fun A hA p ↦ ?_
  obtain ⟨k, y, k₀, hk⟩ := hasColimitsOfShape_of_hasSmallColimits (hasSmallColimits_presheaves C)
    (fun n ↦ small_obj_of_hasCardinalLT hA n) (p ≫ j)
  refine ⟨k, y, k₀, hk, exists_factor_of_mem_indCategory hj hκ hX
    (hk.isCardinalCompact hκ hA fun a ↦ ?_)⟩
  rw [k₀]
  exact isCardinalCompact_app_of_isYonedaEmbedding hj hκ.aleph0_le (p.app _ a)

end SatakeTheory.IndCompletion
