import Canon.Lemmas.TensorCat.Centralizer
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.TensorCat.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Trivial Müger centre, tested on simple objects

In a semisimple locally finite braided monoidal category whose unit object is simple, the Müger
centre is trivial if and only if every transparent simple object is isomorphic to the unit
object.  This is the form in which triviality of the Müger centre enters the modularity
criterion (Müger, *On the structure of modular categories*, Corollary 2.16).
-/

universe w v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- In a semisimple locally finite braided monoidal category over a field with simple unit
object, the Müger centre is trivial if and only if every transparent simple object is
isomorphic to the unit object. -/
theorem hasTrivialMugerCenter_iff_forall_simple (k : Type w) [Field k] [Preadditive C]
    [Linear k C] [IsLocallyFinite k C] [IsSemisimple C] [Simple (𝟙_ C)] :
    HasTrivialMugerCenter C ↔
      ∀ X : C, Simple X → mugerCenter C X → Nonempty (X ≅ 𝟙_ C) := by
  constructor
  · intro h X hX hT
    obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := h X hT
    rcases n with _ | n
    · exfalso
      have hid : 𝟙 b.pt = 0 := by
        rw [← IsBilimit.total hb]
        simp
      have hX0 : 𝟙 X = 0 := by
        rw [← e.hom_inv_id, ← Category.comp_id e.hom, Category.assoc, hid]
        simp
      exact id_nonzero X hX0
    · have h1 : (b.ι 0 ≫ e.inv) ≫ e.hom ≫ b.π 0 = 𝟙 (𝟙_ C) := by
        simp
      have hmono : Mono (b.ι 0 ≫ e.inv) := (SplitMono.mk _ h1).mono
      have hf : b.ι 0 ≫ e.inv ≠ 0 := by
        intro h0
        rw [h0, zero_comp] at h1
        exact id_nonzero (𝟙_ C) h1.symm
      have hiso : IsIso (b.ι 0 ≫ e.inv) := (Simple.mono_isIso_iff_nonzero _).mpr hf
      exact ⟨(asIso (b.ι 0 ≫ e.inv)).symm⟩
  · intro h X hT
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k X
    have hiso : ∀ i, Nonempty (S i ≅ 𝟙_ C) := fun i =>
      h (S i) (hS i)
        (centralizer_of_retract ⟨b.ι i ≫ e.inv, e.hom ≫ b.π i, by simp⟩ hT)
    let φ : ∀ i, S i ≅ 𝟙_ C := fun i => Classical.choice (hiso i)
    refine ⟨n, ⟨b.pt, fun i => b.π i ≫ (φ i).hom, fun i => (φ i).inv ≫ b.ι i, ?_⟩, ⟨?_⟩, ⟨e⟩⟩
    · intro i j
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij, bicone_ι_π_ne_assoc b hij]
    · refine isBilimitOfTotal _ ?_
      simpa using IsBilimit.total hb

end TensorCat
