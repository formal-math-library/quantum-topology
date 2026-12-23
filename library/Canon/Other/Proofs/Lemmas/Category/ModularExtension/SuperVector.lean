import Canon.Other.Proofs.Category.Fusion.GrothendieckRing
import Canon.Other.Proofs.Category.ModularExtension
import Canon.Other.Proofs.Lemmas.Category.MuegerCentre
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The fermion of a minimal modular extension of super vector spaces

The image of an odd simple object of super vector spaces in a minimal modular extension is a
fermion, and the simple objects centralizing it are the unit and itself.
-/

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe v u

variable {E : Type u} [Category.{v} E] [Abelian E] [Linear ℂ E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RigidCategory E] [BraidedCategory E]
  [IsFusionCategory ℂ E]

omit [Linear ℂ E] [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RigidCategory E]
  [IsFusionCategory ℂ E] in
/-- A simple object of super vector spaces other than the unit is a fermion, and the only one. -/
theorem IsSuperVectorCategory.isFermion (hE : IsSuperVectorCategory E) (ψ : E) [Simple ψ]
    (h1 : ¬ Nonempty (ψ ≅ 𝟙_ E)) :
    IsFermion ψ ∧ ∀ X : E, Simple X → Nonempty (X ≅ 𝟙_ E) ∨ Nonempty (X ≅ ψ) := by
  obtain ⟨f, hf, hall⟩ := hE.exists_fermion
  obtain ⟨e⟩ := (hall ψ inferInstance).resolve_left h1
  refine ⟨⟨inferInstance, hf.tensor_self.map fun i => (e ⊗ᵢ e) ≪≫ i, ?_⟩,
    fun X hX => (hall X hX).imp_right fun ⟨i⟩ => ⟨i ≪≫ e.symm⟩⟩
  rw [← cancel_mono (e.hom ⊗ₘ e.hom), ← BraidedCategory.braiding_naturality, hf.braiding_self]
  simp

namespace MinimalModularExtension

variable (M : MinimalModularExtension E)

omit [IsFusionCategory ℂ E] [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RigidCategory E] in
/-- The embedding carries fermions to fermions. -/
theorem isFermion_incl_obj {ψ : E} (h : IsFermion ψ)
    (hend : Module.finrank ℂ (ψ ⟶ ψ) = 1) : IsFermion (M.incl.obj ψ) := by
  refine ⟨?_, h.tensor_self.map fun e =>
    Functor.Monoidal.μIso M.incl ψ ψ ≪≫ M.incl.mapIso e ≪≫ (Functor.Monoidal.εIso M.incl).symm, ?_⟩
  · have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := M.carrier)
    refine GrothendieckRing.simple_of_finrank_end_eq_one ℂ ?_
    rw [← hend]
    exact (LinearEquiv.ofBijective (M.incl.mapLinearMap ℂ)
      ⟨M.incl.map_injective, M.incl.map_surjective⟩).finrank_eq.symm
  · have hm := Functor.map_braiding M.incl ψ ψ
    rw [h.braiding_self, M.incl.map_neg, M.incl.map_id] at hm
    rw [← cancel_epi (Functor.OplaxMonoidal.δ M.incl ψ ψ),
      ← cancel_mono (Functor.LaxMonoidal.μ M.incl ψ ψ), Category.assoc, ← hm]
    simp

/-- A simple object centralizing the image of the fermion is the unit or that image. -/
theorem nonempty_iso_of_centralizes (hE : IsSuperVectorCategory E) (ψ : E) [Simple ψ]
    (h1 : ¬ Nonempty (ψ ≅ 𝟙_ E)) (X : M.carrier) [Simple X]
    (hX : Centralizes X (M.incl.obj ψ)) :
    Nonempty (X ≅ 𝟙_ M.carrier) ∨ Nonempty (X ≅ M.incl.obj ψ) := by
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := E)
  obtain ⟨-, hall⟩ := hE.isFermion ψ h1
  have hmem : centralizer ((muegerCentre E).map M.incl) X := by
    rintro Y ⟨Z, -, ⟨e⟩⟩
    refine Centralizes.of_iso_right e ?_
    obtain ⟨n, f, hf, b, ⟨hb⟩, ⟨i⟩⟩ := IsSemisimpleCategory.isSemisimpleObject Z
    refine Centralizes.of_iso_right (M.incl.mapIso i.symm) ?_
    refine Centralizes.of_isBilimit_right (b := M.incl.mapBicone b)
      (isBilimitOfPreserves M.incl hb) fun j => ?_
    rcases hall (f j) (hf j) with h | h
    · exact (Centralizes.unit_right X).of_iso_right
        (Functor.Monoidal.εIso M.incl ≪≫ M.incl.mapIso h.some.symm)
    · exact hX.of_iso_right (M.incl.mapIso h.some.symm)
  rw [M.centralizer_eq] at hmem
  obtain ⟨Z, ⟨e⟩⟩ := hmem
  have : Simple Z := by
    refine GrothendieckRing.simple_of_finrank_end_eq_one ℂ ?_
    rw [(LinearEquiv.ofBijective (M.incl.mapLinearMap ℂ)
      ⟨M.incl.map_injective, M.incl.map_surjective⟩).finrank_eq, HomFinrank.finrank_hom_congr e e]
    exact finrank_endomorphism_simple_eq_one ℂ X
  rcases hall Z this with h | h
  · exact Or.inl ⟨e.symm ≪≫ M.incl.mapIso h.some ≪≫ (Functor.Monoidal.εIso M.incl).symm⟩
  · exact Or.inr ⟨e.symm ≪≫ M.incl.mapIso h.some⟩

end MinimalModularExtension

end Canon
