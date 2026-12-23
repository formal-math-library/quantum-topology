/-
Minimal extensions by the centralizer of the image.
-/
import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.ModularExtension.Minimal.Model
import Canon.Lemmas.TensorCat.DoubleCentralizerBraided

/-!
# Minimal extensions by the centralizer of the image

A non-degenerate braided fusion category that contains a braided fusion category `B` is a minimal
extension of it exactly when its objects that centralize `B` are those of the Müger centre of `B`.

## Main results

* `TensorCat.map_mugerCenter_eq_inf`: the image of the Müger centre.
* `TensorCat.exists_minimalExtension_iff`: the minimal extensions.
-/

open CategoryTheory MonoidalCategory

namespace TensorCat

universe v u u₂

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]

/-- The objects of the image of the Müger centre are those of the image that centralize it. -/
theorem map_mugerCenter_eq_inf {M : Type*} [Category* M] [MonoidalCategory M] [BraidedCategory M]
    (ι : B ⥤ M) [ι.Braided] [ι.Faithful] :
    (mugerCenter B).map ι = ι.essImage ⊓ centralizer ι.essImage := by
  ext Y
  constructor
  · rintro ⟨X, hX, ⟨e⟩⟩
    exact ⟨⟨X, ⟨e⟩⟩, fun Z ⟨W, ⟨i⟩⟩ =>
      (centralize_congr e i).1 (((mugerCenter_iff B).1 hX W).map ι)⟩
  · rintro ⟨⟨X, ⟨e⟩⟩, hY⟩
    exact ⟨X, (mugerCenter_iff B).2 fun W =>
      .of_map ι ((hY _ (ι.obj_mem_essImage W)).of_iso_left e.symm), ⟨e⟩⟩

variable [Preadditive B] [Linear ℂ B] [RightRigidCategory B] [IsFusion ℂ B]

/-- A braided fusion category `M` with trivial Müger centre that contains the braided fusion
category `B` is equivalent to a minimal extension of `B` exactly when the objects that centralize
all objects of `B` are those of the Müger centre of `B`. -/
theorem exists_minimalExtension_iff {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear ℂ M]
    [MonoidalCategory M] [BraidedCategory M] [RightRigidCategory M] [IsFusion ℂ M]
    (hM : HasTrivialMugerCenter M) (ι : B ⥤ M) [ι.Braided] [ι.Additive] [ι.Linear ℂ] [ι.Full]
    [ι.Faithful] : (∃ E : MinimalExtension B, IsEquivalentExtension E.ι ι) ↔
      centralizer ι.essImage = (mugerCenter B).map ι := by
  rw [map_mugerCenter_eq_inf ι, right_eq_inf]
  constructor
  · rintro ⟨E, F, hF, hFe, hFa, hFl, e, -⟩
    have h := ((E.isMinimalExtension.comp_equivalence F).of_iso e).centralizer_map_mugerCenter
    exact (centralizer_anti (map_mugerCenter_eq_inf ι ▸ inf_le_left)).trans h.le
  · intro h
    obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := ℂ) (C := B)
    have : IsIdempotentComplete B := Idempotents.isIdempotentComplete_of_abelian B
    have : IsThickMonoidal ι.essImage := isThickMonoidal_essImage ι
    refine IsMinimalExtension.exists_minimalExtension_isEquivalentExtension
      ⟨inferInstance, hM, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
    rw [map_mugerCenter_eq_inf, inf_eq_right.2 h]
    exact centralizer_centralizer_of_hasTrivialMugerCenter ℂ hM _ fun X X' p hX =>
      ObjectProperty.prop_of_iso _ (rightDualIso inferInstance p) (essImage_rightDual ι hX)

end TensorCat
