import Canon.Lemmas.MainEquivalence.SingularSupport.ShiftedPower
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Shift.Adjunction

/-!
# Nilpotent endomorphisms and fully faithful right adjoints

Let `r` be a fully faithful right adjoint of a functor that commutes with shifts.  If the
endomorphisms of `M` of degree `m` are nilpotent, so are those of `r M`.

## Main results

* `SatakeTheory.MainEquivalence.exists_shiftedPow_eq_zero_of_rightAdjoint`
-/

open CategoryTheory Limits

namespace SatakeTheory.MainEquivalence

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [HasZeroMorphisms D]
  [HasShift C ℤ] [HasShift D ℤ] {c : C ⥤ D} [c.CommShift ℤ] {r : D ⥤ C}

/-- **Endomorphisms of the values of a fully faithful right adjoint** are nilpotent if those of
their images are. -/
theorem exists_shiftedPow_eq_zero_of_rightAdjoint (adj : c ⊣ r) [r.Full] [r.Faithful] {Z : C}
    (hZ : r.essImage Z) {m : ℤ}
    (h : ∀ φ : ShiftedHom (c.obj Z) (c.obj Z) m, ∃ n, shiftedPow φ n = 0) (φ : ShiftedHom Z Z m) :
    ∃ n, shiftedPow φ n = 0 := by
  let : r.CommShift ℤ := adj.rightAdjointCommShift ℤ
  obtain ⟨M, ⟨e⟩⟩ := hZ
  obtain ⟨n, hn⟩ := h (φ.map c)
  rw [← map_shiftedPow] at hn
  have h' : c.map (shiftedPow φ n) = 0 :=
    (cancel_mono ((c.commShiftIso (n * m : ℤ)).hom.app Z)).1 (hn.trans zero_comp.symm)
  have : IsIso (adj.unit.app (Z⟦(n * m : ℤ)⟧)) := adj.isIso_unit_app_iff_mem_essImage.2
    ⟨M⟦(n * m : ℤ)⟧, ⟨(r.commShiftIso _).app M ≪≫ (shiftFunctor _ _).mapIso e⟩⟩
  refine ⟨n, (cancel_mono (adj.unit.app (Z⟦(n * m : ℤ)⟧))).1
    ((adj.unit.naturality (shiftedPow φ n)).trans ?_)⟩
  have := adj.isRightAdjoint
  rw [Functor.comp_map, h', r.map_zero, comp_zero, zero_comp]

end SatakeTheory.MainEquivalence
