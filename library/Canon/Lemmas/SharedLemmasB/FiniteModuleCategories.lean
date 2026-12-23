import Canon.CategoryTheory.Monoidal.Module.Finite
import Canon.Lemmas.TensorCat.ActionExact
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Lemmas.TensorCat.ModuleEndRegular

/-!
# Finite module categories: the two definitions agree

Let `C` be a rigid linear abelian monoidal category.  For `TensorCat.IsModuleCategory` the product
`c ⊙ₗ m` of a module category `M` is exact in `c`, and `M` is locally finite.  For
`IsFiniteLeftModuleCategory` it is right exact in `c` and in `m`, and `M` is finite.  For finite `M`
the two conditions agree, by the duals of `C`.

## Main results

* `SharedLemmasB.isFiniteAbelian_iff`: the two notions of a finite linear category agree.
* `SharedLemmasB.isFiniteLeftModuleCategory_iff`: the comparison.
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits TensorCat

namespace SharedLemmasB

/-- Finite linear categories in the two senses are the same: finite length is the ascending and the
descending chain condition on subobjects. -/
theorem isFiniteAbelian_iff (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Abelian C]
    [Linear k C] : TensorCat.IsFiniteAbelian k C ↔ CategoryTheory.IsFiniteAbelian k C := by
  classical
  constructor
  · intro h
    obtain ⟨n, S, -, hS⟩ := h.finite_simples
    exact
      { finiteDimensional_hom := h.finite_hom
        isFiniteLengthObject := fun X =>
          have hX := (hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject X).1
            (h.hasFiniteLength X)
          ⟨hX.1, hX.2⟩
        enoughProjectives := h.enoughProjectives
        exists_finset_simple := ⟨Finset.univ.image S, fun X hX => by
          obtain ⟨i, hi⟩ := hS X hX
          exact ⟨S i, Finset.mem_image_of_mem S (Finset.mem_univ i), hi⟩⟩ }
  · intro h
    obtain ⟨s, hs⟩ := h.exists_finset_simple
    let t : Finset C := s.filter fun X => Simple X
    exact
      { abelian := ⟨inferInstance, rfl⟩
        finite_hom := h.finiteDimensional_hom
        hasFiniteLength := fun X =>
          (hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject X).2
            ⟨(h.isFiniteLengthObject X).1, (h.isFiniteLengthObject X).2⟩
        enoughProjectives := h.enoughProjectives
        finite_simples := ⟨t.card, fun i => (t.equivFin.symm i : C),
          fun i => (Finset.mem_filter.1 (t.equivFin.symm i).2).2, fun X hX => by
            obtain ⟨Y, hY, ⟨e⟩⟩ := hs X hX
            have hY' : Y ∈ t := Finset.mem_filter.2 ⟨hY, Simple.of_iso e.symm⟩
            exact ⟨t.equivFin ⟨Y, hY'⟩, ⟨by simpa using e⟩⟩⟩ }

/-- Over a rigid category `C`, a finite module category with a product that is right exact in each
variable is the same as a finite linear category that is a module category with a product exact in
the first variable. -/
theorem isFiniteLeftModuleCategory_iff (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] (M : Type u₂) [Category.{v₂} M] [Abelian M] [Linear k M]
    [MonoidalLeftAction C M] :
    IsFiniteLeftModuleCategory k C M ↔
      IsModuleCategory k C M ∧ TensorCat.IsFiniteAbelian k M := by
  refine ⟨fun h => ?_, fun ⟨h, hM⟩ => ?_⟩
  · have hM := (isFiniteAbelian_iff k M).2 h.toIsFiniteAbelian
    refine ⟨{ hM.toIsLocallyFinite with
      add_actionHomLeft := h.add_actionHomLeft
      actionHomRight_add := h.actionHomRight_add
      smul_actionHomLeft := h.smul_actionHomLeft
      actionHomRight_smul := h.actionHomRight_smul
      preservesFiniteLimits_actionRight := fun m => ?_
      preservesFiniteColimits_actionRight := h.preservesFiniteColimits_actionRight }, hM⟩
    have hc := h.preservesFiniteColimits_actionRight
    have : (actionRight C m).Additive := ⟨fun {_ _ f g} => h.add_actionHomLeft f g m⟩
    have : (actionRight C m).PreservesMonomorphisms := ⟨fun f _ => by
      have : Epi (fᘁ) := epi_rightAdjointMate f fun Z =>
        have := preservesFiniteLimits_tensorRight Z
        (tensorRight Z).map_mono f
      exact mono_actionHomLeft_of_epi_rightAdjointMate f
        (fun n => (actionRight C n).map_epi (fᘁ)) m⟩
    exact preservesFiniteLimits_of_preservesMonomorphisms ⟨_, rfl⟩ ⟨_, rfl⟩ _
  · exact
      { (isFiniteAbelian_iff k M).1 hM with
        add_actionHomLeft := h.add_actionHomLeft
        actionHomRight_add := h.actionHomRight_add
        smul_actionHomLeft := h.smul_actionHomLeft
        actionHomRight_smul := h.actionHomRight_smul
        preservesFiniteColimits_actionLeft := preservesFiniteColimits_actionLeft M
        preservesFiniteColimits_actionRight := h.preservesFiniteColimits_actionRight }

end SharedLemmasB
