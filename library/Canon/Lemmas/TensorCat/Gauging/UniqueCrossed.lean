/-
The braided crossed structure of a de-equivariantization is unique.
-/
import Canon.Lemmas.TensorCat.Gauging.DeEquivBridge

/-!
# Existence and uniqueness of the structure of a de-equivariantization

For a braided tensor functor `ι` from the representations of a finite group `G` to an idempotent
complete braided linear category `D`, the category of modules over the functions on `G` has exactly
one braided `G`-crossed structure that is the one of the de-equivariantization.

## Main results

* `TensorCat.existsUnique_isDeEquivariantization`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

universe v w u

namespace TensorCat

variable {k : Type v} [Field k] {G : Type v} [Group G] [Finite G] {D : Type u} [Category.{w} D]
  [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D]
  (ι : Rep.FinDim k G ⥤ D) [ι.Braided]

/-- The modules over the functions on `G` have exactly one braided `G`-crossed structure with the
translations as action, the double braiding as grading and the braiding of `D` as crossed
braiding. -/
theorem existsUnique_isDeEquivariantization [IsIdempotentComplete D] [MonoidalPreadditive D]
    [MonoidalLinear k D] (hι : IsTensorFunctor k ι) :
    letI := deEquivTensorCategory ι
    ∃! S : BraidedGCrossed k G (Mod D (deEquivAlgebra ι).X), IsDeEquivariantization ι S := by
  let := deEquivTensorCategory ι
  refine existsUnique_of_exists_of_unique ?_ ?_
  · refine Gauging.braidedViaCenter_eq ι ▸ ?_
    obtain ⟨S, hS⟩ := Gauging.exists_isModuleCrossed_ofBraided ι hι
    exact ⟨S, hS.isDeEquivariantization hι⟩
  · intro S S' h h'
    obtain ⟨gr, ac, br, _⟩ := S
    obtain ⟨gr', ac', br', _⟩ := S'
    obtain rfl : ac = deEquivAction ι := h.action_eq
    obtain rfl : ac' = deEquivAction ι := h'.action_eq
    obtain rfl : gr = gr' := by
      obtain ⟨c, _⟩ := gr
      obtain ⟨c', _⟩ := gr'
      obtain rfl : c = c' :=
        funext fun g => funext fun M =>
          propext ((h.component_iff g M).trans (h'.component_iff g M).symm)
      rfl
    obtain rfl : br = br' := by
      funext g M hM N
      have e := (h.braiding_eq g M hM N).trans (h'.braiding_eq g M hM N).symm
      obtain ⟨_, ⟨hc⟩⟩ := (deEquivTensorCategory_spec ι hι).1.2.2 M N
      have : Epi ((deEquivProjection ι).μ M N) := Cofork.IsColimit.epi hc
      have e' := Mod.hom_ext _ _ ((cancel_epi ((deEquivProjection ι).μ M N)).1 e)
      rw [eqToHom_refl, id_whiskerRight] at e'
      exact Iso.ext ((Category.comp_id _).symm.trans (e'.trans (Category.comp_id _)))
    rfl

end TensorCat

end
