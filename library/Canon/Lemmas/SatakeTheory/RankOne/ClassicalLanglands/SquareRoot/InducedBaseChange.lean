import Canon.Lemmas.RingTheory.BaseChangeMap
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Change of base of submodules that span after base change

Let `M ⊆ B ⊗ V` be an `A`-submodule with `B ⊗_A M = B ⊗ V`, and `M' ⊆ B' ⊗ V'` one over `A'`
likewise, as for equivariant elements of torsors. If `B'` is faithfully flat over `A'`, a map of
the data with `V → V'` bijective exhibits `M'` as the base change of `M` along `A → A'`.
-/

noncomputable section

universe u

open TensorProduct

namespace SatakeTheory.RankOne.RingHom.IsBaseChangeMap

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {M N : Type u} [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]

/-- A base change is a base change map along the algebra map. -/
theorem of_isBaseChange {f : M →ₗ[R] N} (hf : IsBaseChange S f) {φ : R →+* S}
    (hφ : algebraMap R S = φ) {u : M →+ N} (hu : ∀ x, f x = u x) : φ.IsBaseChangeMap u where
  map_smul r x := by
    rw [← hu, ← hu, ← hφ, f.map_smul]
    exact (algebraMap_smul S r (f x)).symm
  existsUnique P _ _ v hv := by
    subst hφ
    let : Module R P := Module.compHom P (algebraMap R S)
    have : IsScalarTower R S P := .of_algebraMap_smul fun _ _ ↦ rfl
    let g : M →ₗ[R] P := { v with map_smul' := hv }
    exact ⟨hf.lift g, fun x ↦ by rw [← hu]; exact hf.lift_eq g x,
      fun w hw ↦ hf.algHom_ext _ _ fun x ↦
        ((congrArg w (hu x)).trans (hw x)).trans (hf.lift_eq g x).symm⟩

end SatakeTheory.RankOne.RingHom.IsBaseChangeMap
