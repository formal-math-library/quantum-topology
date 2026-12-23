import Canon.Lemmas.CategoryTheory.Monoidal.OfTensor
import Canon.Lemmas.MainEquivalence.Reducible.DualFunctors

/-!
# Functors with dual values are unique

Let a monoidal functor `V` be given.  Any two functors whose values are dual to those of `V` are
isomorphic: the isomorphism is the mate of the identity of `V`.

## Main results

* `SatakeTheory.MainEquivalence.DualPairing.areMates_μ`: the products of dual values.
* `SatakeTheory.MainEquivalence.DualPairing.exists_iso`
-/

open CategoryTheory MonoidalCategory Opposite Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {𝒱 𝒮 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] [Category* 𝒮] [MonoidalCategory 𝒮]
  [BraidedCategory 𝒮] {V : 𝒱 ⥤ 𝒮} [V.Monoidal] {V' V'' : 𝒱ᵒᵖ ⥤ 𝒮} [V'.Monoidal] [V''.Monoidal]

/-- The products of the functor with dual values are mates of those of the functor. -/
theorem DualPairing.areMates_μ (h : DualPairing V V') (U W : 𝒱) :
    AreMates (h.exact (U ⊗ W)).evaluation'
      (mulPairing (h.exact U).evaluation' (h.exact W).evaluation') (δ V U W)
        (μ V' (op U) (op W)) := by
  rw [AreMates, ← h.μ_evaluation, tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc,
    Functor.Monoidal.δ_μ, id_whiskerRight, Category.id_comp]

/-- **Functors with dual values are unique** up to monoidal isomorphism. -/
theorem DualPairing.exists_iso (h : DualPairing V V') (h' : DualPairing V V'') :
    ∃ i : V' ≅ V'', NatTrans.IsMonoidal i.hom := by
  let _ (U : 𝒱) := h'.exact U
  choose i hi using fun U : 𝒱 =>
    let _ := h.exact U
    exists_iso_areMates (A' := V''.obj (op U)) (B' := V'.obj (op U)) (Iso.refl (V.obj U))
  let j : V' ≅ V'' := NatIso.ofComponents (fun U => i U.unop) fun {U W} f =>
    ((hi W.unop).comp (h.map_evaluation f.unop)).unique
      (AreMates.comp (h'.map_evaluation f.unop) (hi U.unop)) (by simp)
  exact ⟨j, TensorCat.isMonoidal_of_tensor j fun U W =>
    ((hi (U.unop ⊗ W.unop)).comp (h.areMates_μ U.unop W.unop)).unique
      ((h'.areMates_μ U.unop W.unop).comp ((hi U.unop).tensor (hi W.unop))) (by simp)⟩

end SatakeTheory.MainEquivalence
