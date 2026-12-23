import Canon.Lemmas.MainEquivalence.Centre.IsotypicMaps
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.CentralParts
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.Values

/-!
# Values that come from the ground field

The values of a Langlands functor at a sheaf `N` are the maps from the vacuum object to the shifts
of the image of `N`.  Sections of `N` and maps from the vacuum object to its shifts give some of
them.  Let the centre act on the values by a character, and let the part of the vacuum object of
this character have no such maps but scalars.  Then these values are those of the sections.

## Main definitions

* `SatakeTheory.MainEquivalence.LanglandsDatum.constants`: the values that come from the ground field.

## Main results

* `SatakeTheory.MainEquivalence.constants_eq_bot`: they have degree zero.
* `SatakeTheory.MainEquivalence.constants_le`: they are the values of sections.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  MonoidalCategory HopfAlgebra
open scoped MonObj

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {P : Pinning k H Λ}
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (D : LanglandsDatum X P Pd) {N : D.Sheaves}

/-- **The values that come from the ground field**: the sums of composites of maps from the vacuum
object to its shifts with the values of sections. -/
def LanglandsDatum.constants (N : D.Sheaves) (i : ℤ) : Submodule k (D.Value N i) :=
  Submodule.span k {a | ∃ (g : D.vacuum ⟶ D.vacuum⟦i⟧) (v : D.unit ⟶ N), a = g ≫ (D.e.map v)⟦i⟧' }

variable {hZ : SchemeTorsor.IsCentralPoint (centreMap P)}
  {α : (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ centre P) →* kˣ}
  (hα : ∀ (i : ℤ) (a : D.Value N i) z, (D.centreAction hZ z).app D.vacuum ≫ a = (α z : k) • a)

include hα

theorem app_vacuum_comp (v : D.unit ⟶ N) (z) :
    (D.centreAction hZ z).app D.vacuum ≫ D.e.map v = (α z : k) • D.e.map v := by
  have h := hα 0 (LanglandsDatum.ofSection v) z =≫ (shiftFunctorZero D.Crystals ℤ).hom.app _
  simpa using h

variable [Finite (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ centre P)]

/-- If the part of the vacuum object of a character has no maps to its shifts, the values that come
from the ground field have degree zero. -/
theorem constants_eq_bot {i : ℤ}
    (h : ∀ g : D.vacuumPart hZ α ⟶ (D.vacuumPart hZ α)⟦i⟧, g = 0) : D.constants N i = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨g, v, rfl⟩
  exact comp_shift_eq_zero _ α g (app_vacuum_comp D hα v) (hα i _) h

/-- If the part of the vacuum object of a character has no endomorphisms but scalars, and the values
of the sections are multiples of one of them, so are the values that come from the ground field. -/
theorem constants_le (h : ∀ g : D.vacuumPart hZ α ⟶ D.vacuumPart hZ α, ∃ c : k, g = c • 𝟙 _)
    {v : D.unit ⟶ N} (hv : ∀ w : D.unit ⟶ N, ∃ c : k,
      LanglandsDatum.ofSection w = c • LanglandsDatum.ofSection v) :
    D.constants N 0 ≤ k ∙ LanglandsDatum.ofSection v := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨g, w, rfl⟩
  obtain ⟨c, hc⟩ := exists_comp_shift_eq_smul _ α (app_vacuum_comp D hα w) (hα 0 _) h
  obtain ⟨c', hc'⟩ := hv w
  exact Submodule.mem_span_singleton.2 ⟨c * c', by rw [hc, mul_smul, ← hc']⟩

end SatakeTheory.MainEquivalence

end
