/-
Homotopies between elements of degree zero of chain complexes.
-/
import Canon.Lemmas.StatementNotions.ChainPairing.Units
import Mathlib.Algebra.Homology.Homotopy

/-!
# Homotopies between elements of degree zero

## Main results

* `StatementNotions.ChainPairing.nonempty_homotopy_unitHom_iff`: the chain maps of two elements of
  degree zero are homotopic if and only if the elements are homologous.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Limits
open ChainFactorization

universe u

namespace StatementNotions.ChainPairing

variable {R : Type u} [CommRing R] {X : ChainComplex (ModuleCat.{u} R) ℕ}

/-- The chain maps of two elements of degree zero are **homotopic** if and only if the elements are
homologous. -/
theorem nonempty_homotopy_unitHom_iff {e e' : X.X 0} :
    Nonempty (Homotopy (unitHom e) (unitHom e')) ↔ e - e' ∈ LinearMap.range (X.d 1 0).hom := by
  let i := HomologicalComplex.singleObjXSelf (.down ℕ) 0 (ModuleCat.of R R)
  have hf (e : X.X 0) : (unitHom e).f 0 =
      i.hom ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton R _ e) :=
    HomologicalComplex.mkHomFromSingle_f _ _
  constructor
  · rintro ⟨h⟩
    have h0 := h.comm 0
    rw [Homotopy.dNext_zero_chainComplex, zero_add, Homotopy.prevD_chainComplex, hf, hf,
      ← sub_eq_iff_eq_add, ← Preadditive.comp_sub] at h0
    have h1 := congr(ModuleCat.Hom.hom ($((Iso.inv_comp_eq i).2 h0.symm)) 1)
    exact ⟨(h.hom 0 1).hom (i.inv.hom 1), h1.trans (by simp)⟩
  · rintro ⟨w, hw⟩
    refine ⟨Homotopy.equivSubZero.symm (Homotopy.mkInductive _
      (i.hom ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton R _ w)) ?_ 0 ?_ fun n f => ⟨0, ?_⟩)⟩
    · rw [HomologicalComplex.sub_f_apply, hf, hf, ← Preadditive.comp_sub, Category.assoc]
      congr 1
      exact ModuleCat.hom_ext (LinearMap.ext_ring (by simp [hw]))
    · exact (HomologicalComplex.isZero_single_obj_X (.down ℕ) 0 (ModuleCat.of R R) 1
        one_ne_zero).eq_of_src _ _
    · exact (HomologicalComplex.isZero_single_obj_X (.down ℕ) 0 (ModuleCat.of R R) (n + 2)
        (Nat.succ_ne_zero _)).eq_of_src _ _

end StatementNotions.ChainPairing
