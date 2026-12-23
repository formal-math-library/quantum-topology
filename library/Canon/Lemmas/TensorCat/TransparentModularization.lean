/-
The modularization of a category whose objects are all transparent has dimension one.
-/
import Canon.Lemmas.TensorCat.Centralizer
import Canon.Lemmas.TensorCat.Modularization
import Canon.Lemmas.TensorCat.RibbonScalarDim

/-!
# Dominant functors from a category of transparent objects

Let `F` be a dominant braided functor to a modular category with split simple objects, from a
category all of whose objects are transparent: a symmetric category.  Then every object of the
target is transparent, so it is a finite direct sum of copies of the unit object; the unit
object is the only simple object up to isomorphism, and the dimension of the target is `1`.

## Main results

* `TensorCat.mugerCenter_of_dominant`: every object of the target is transparent.
* `TensorCat.nonempty_iso_unit_of_dominant`: every simple object of the target is isomorphic to
  the unit object.
* `TensorCat.premodularDim_eq_one_of_dominant`: the target has dimension `1`.
-/

universe w v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]

omit [Preadditive D] [RightRigidCategory D] in
/-- A braided functor for which every object of the target is a retract of a value, from a
category all of whose objects are transparent, has a target all of whose objects are
transparent. -/
theorem mugerCenter_of_dominant (F : C ⥤ D) [F.Braided]
    (hdom : ∀ Y : D, ∃ X : C, Nonempty (Retract Y (F.obj X)))
    (hC : ∀ X : C, mugerCenter C X) (Y : D) : mugerCenter D Y := by
  obtain ⟨X, ⟨r⟩⟩ := hdom Y
  rw [mugerCenter_iff]
  intro Z
  exact (((mugerCenter_iff D).1 (mugerCenter_map_of_dominant F hdom (hC X)) Z).symm.of_retract_right
    r).symm

variable {θ' : 𝟭 D ≅ 𝟭 D}

/-- In a modular category with split simple objects that receives a dominant braided functor
from a category all of whose objects are transparent, every simple object is isomorphic to the
unit object. -/
theorem nonempty_iso_unit_of_dominant (F : C ⥤ D) [F.Braided] (hD : IsModular k θ')
    (hsplit : ∀ Y : D, Simple Y → Function.Bijective (algebraMap k (End Y)))
    (hdom : ∀ Y : D, ∃ X : C, Nonempty (Retract Y (F.obj X)))
    (hC : ∀ X : C, mugerCenter C X) (Y : D) [Simple Y] : Nonempty (Y ≅ 𝟙_ D) := by
  have hT : HasTrivialMugerCenter D :=
    ((isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ' hD.1 hsplit).1 hD).2
  have hfus : IsFusion k D := hD.1.1
  have h1 : 𝟙 (𝟙_ D) ≠ 0 :=
    id_ne_zero_of_bijective_algebraMap (IsTensor.unit_end (k := k) (C := D))
  obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := hT Y (mugerCenter_of_dominant F hdom hC Y)
  rcases n with _ | n
  · exfalso
    have h0 : 𝟙 b.pt = 0 := by
      rw [← IsBilimit.total hb]
      exact Finset.sum_of_isEmpty _
    apply id_nonzero Y
    rw [← e.hom_inv_id, ← Category.comp_id e.hom, h0, comp_zero, zero_comp]
  · have hι : b.ι 0 ≫ b.π 0 = 𝟙 (𝟙_ D) := bicone_ι_π_self b 0
    have hf : b.ι 0 ≫ e.inv ≠ 0 := by
      intro h
      apply h1
      rw [← hι, ← Category.comp_id (b.ι 0), ← e.inv_hom_id, ← Category.assoc, h, zero_comp,
        zero_comp]
    have hm : Mono (b.ι 0 ≫ e.inv) :=
      (SplitMono.mk (e.hom ≫ b.π 0) (by
        rw [Category.assoc, e.inv_hom_id_assoc, hι])).mono
    have := isIso_of_mono_of_nonzero hf
    exact ⟨(asIso (b.ι 0 ≫ e.inv)).symm⟩

/-- A modular category with split simple objects that receives a dominant braided functor from
a category all of whose objects are transparent has dimension `1`. -/
theorem premodularDim_eq_one_of_dominant (F : C ⥤ D) [F.Braided] (hD : IsModular k θ')
    (hsplit : ∀ Y : D, Simple Y → Function.Bijective (algebraMap k (End Y)))
    (hdom : ∀ Y : D, ∃ X : C, Nonempty (Retract Y (F.obj X)))
    (hC : ∀ X : C, mugerCenter C X) : premodularDim k θ' = 1 := by
  have hfus : IsFusion k D := hD.1.1
  have h1 : 𝟙 (𝟙_ D) ≠ 0 :=
    id_ne_zero_of_bijective_algebraMap (IsTensor.unit_end (k := k) (C := D))
  have hs : Simple (𝟙_ D) := simple_unit_of_isSemisimple k
  rw [hD.1.premodularDim_eq, premodularDimAux_eq_sum_of_complete k (fun _ : Unit => 𝟙_ D)
    (fun _ _ _ => rfl) (fun Y _ => ⟨(), nonempty_iso_unit_of_dominant k F hD hsplit hdom hC Y⟩),
    Fintype.sum_unique, hD.1.2.1.ribbonScalarDim_unit k h1, one_pow]

end TensorCat
