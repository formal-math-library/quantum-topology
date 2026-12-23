/-
Frobenius–Perron dimensions and integrality under tensor equivalences.
-/
import Canon.Lemmas.TensorCat.Equivalence.Simples
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.Functor
import Canon.TensorCat.Integral

/-!
# Integrality is invariant under tensor equivalences

A tensor equivalence between linear monoidal categories carries fusion categories to fusion
categories and preserves Frobenius–Perron dimensions of objects, hence the Frobenius–Perron
dimension of the category, integrality and weak integrality, and the dimensions of the simple
objects.

## Main results

* `TensorCat.IsTensorEquivalent.FPdimCat_eq`: tensor equivalent fusion categories have the same
  Frobenius–Perron dimension.
* `TensorCat.IsTensorEquivalent.isIntegral_iff`, `TensorCat.IsTensorEquivalent.isWeaklyIntegral_iff`:
  integrality and weak integrality are invariant.
* `TensorCat.IsTensorEquivalent.exists_simple_FPdim_eq`: the two categories have simple objects
  of the same Frobenius–Perron dimensions.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory FrobeniusPerron

universe w v₁ v₂ u₁ u₂

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

namespace IsTensorEquivalent

/-- A tensor equivalence between fusion categories preserves Frobenius–Perron dimensions: there
is an equivalence `F` with `FPdim (F X) = FPdim X` for every object `X`. -/
theorem exists_equivalence_FPdim (h : IsTensorEquivalent k C D) [IsFusion k C] [IsFusion k D] :
    ∃ (F : C ⥤ D) (_ : F.IsEquivalence), ∀ X : C, FPdim (F.obj X) = FPdim X := by
  obtain ⟨F, _, hF, _⟩ := h
  have := hF.additive
  exact ⟨F, inferInstance, fun X => FPdim_map_obj k k F X⟩

/-- Tensor equivalent fusion categories have the same Frobenius–Perron dimension. -/
theorem FPdimCat_eq [IsAlgClosed k] (h : IsTensorEquivalent k C D) [IsFusion k C]
    [IsFusion k D] : FPdimCat k C = FPdimCat k D := by
  obtain ⟨F, _, hF⟩ := h.exists_equivalence_FPdim
  unfold FPdimCat
  refine finsum_eq_of_bijective (SimpleClass.map F) (SimpleClass.map_bijective F) fun a => ?_
  obtain ⟨e⟩ := SimpleClass.nonempty_out_map_iso F a
  rw [FPdim_eq_of_iso e, hF]

/-- Integrality passes along a tensor equivalence. -/
theorem isIntegral (h : IsTensorEquivalent k C D) (hC : IsIntegral k C) : IsIntegral k D := by
  obtain ⟨_, hC⟩ := hC
  have := h.isFusion
  obtain ⟨F, _, hF⟩ := h.exists_equivalence_FPdim
  refine ⟨inferInstance, fun Y => ?_⟩
  obtain ⟨n, hn⟩ := hC (F.objPreimage Y)
  exact ⟨n, by rw [← FPdim_eq_of_iso (F.objObjPreimageIso Y), hF, hn]⟩

/-- Integrality is invariant under tensor equivalences. -/
theorem isIntegral_iff (h : IsTensorEquivalent k C D) : IsIntegral k C ↔ IsIntegral k D :=
  ⟨h.isIntegral, h.symm.isIntegral⟩

/-- Weak integrality passes along a tensor equivalence. -/
theorem isWeaklyIntegral [IsAlgClosed k] (h : IsTensorEquivalent k C D)
    (hC : IsWeaklyIntegral k C) : IsWeaklyIntegral k D := by
  obtain ⟨_, n, hn⟩ := hC
  have := h.isFusion
  exact ⟨inferInstance, n, by rw [← h.FPdimCat_eq, hn]⟩

/-- Weak integrality is invariant under tensor equivalences. -/
theorem isWeaklyIntegral_iff [IsAlgClosed k] (h : IsTensorEquivalent k C D) :
    IsWeaklyIntegral k C ↔ IsWeaklyIntegral k D :=
  ⟨h.isWeaklyIntegral, h.symm.isWeaklyIntegral⟩

/-- A simple object of a fusion category gives a simple object of the same Frobenius–Perron
dimension in every tensor equivalent fusion category. -/
theorem exists_simple_FPdim_eq (h : IsTensorEquivalent k C D) [IsFusion k C] [IsFusion k D]
    {r : ℝ} (hC : ∃ X : C, Simple X ∧ FPdim X = r) : ∃ Y : D, Simple Y ∧ FPdim Y = r := by
  obtain ⟨X, hX, hr⟩ := hC
  obtain ⟨F, _, hF⟩ := h.exists_equivalence_FPdim
  exact ⟨F.obj X, simple_obj F X, by rw [hF, hr]⟩

end IsTensorEquivalent

end TensorCat
