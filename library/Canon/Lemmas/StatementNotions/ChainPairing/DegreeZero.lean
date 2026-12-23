/-
Homotopic maps to a complex in degree zero agree.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.Monoidal

/-!
# Homotopies into complexes that are concentrated in degree zero

## Main results

* `StatementNotions.ChainPairing.eq_of_homotopy`: homotopic maps to such a complex agree.
* `StatementNotions.ChainPairing.isEmpty_homotopy_zero`: the unit complex is not contractible.
-/

open CategoryTheory Limits MonoidalCategory

universe u

noncomputable section

namespace StatementNotions.ChainPairing

/-- Homotopic maps to a complex that is concentrated in degree zero agree. -/
theorem eq_of_homotopy {C : Type*} [Category* C] [Preadditive C] {X Y : ChainComplex C ℕ}
    (hY : ∀ n, n ≠ 0 → IsZero (Y.X n)) {f g : X ⟶ Y} (h : Homotopy f g) : f = g := by
  ext n : 1
  obtain rfl | hn := eq_or_ne n 0
  · have h0 := h.comm 0
    rwa [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex,
      (hY 1 one_ne_zero).eq_of_src (Y.d 1 0) 0, comp_zero, zero_add, zero_add] at h0
  · exact (hY n hn).eq_of_tgt _ _

variable (R : Type u) [CommRing R]

/-- The unit complex is concentrated in degree zero. -/
theorem isZero_unit_X {n : ℕ} (hn : n ≠ 0) : IsZero ((𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ)).X n) :=
  HomologicalComplex.isZero_single_obj_X _ _ _ _ hn

/-- The unit complex is not contractible. -/
theorem isEmpty_homotopy_zero [Nontrivial R] :
    IsEmpty (Homotopy (0 : 𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ) ⟶ 𝟙_ _) (𝟙 _)) := ⟨fun h => by
  have h0 := (IsZero.iff_id_eq_zero _).2 (eq_of_homotopy (fun _ => isZero_unit_X R) h).symm
  have h1 := ((HomologicalComplex.eval _ _ 0).map_isZero h0).of_iso
    (HomologicalComplex.singleObjXSelf (.down ℕ) 0 (ModuleCat.of R R)).symm
  exact not_subsingleton R (ModuleCat.subsingleton_of_isZero h1)⟩

end StatementNotions.ChainPairing

end
