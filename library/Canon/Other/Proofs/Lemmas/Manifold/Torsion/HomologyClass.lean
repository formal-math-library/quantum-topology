import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Homology classes of cycles in chain complexes of modules

Elementwise access to the projection of the cycles of a chain complex of modules onto its
homology: every class has a cycle, and the classes that vanish are those of boundaries.
-/

noncomputable section

open CategoryTheory

namespace Canon.ChainHomology

variable {R : Type} [CommRing R] (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ)

theorem iCycles_injective : Function.Injective (K.iCycles n).hom :=
  (ModuleCat.mono_iff_injective _).mp inferInstance

theorem homologyπ_surjective : Function.Surjective (K.homologyπ n).hom :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

theorem d_iCycles (z : K.cycles n) (j : ℕ) : (K.d n j).hom ((K.iCycles n).hom z) = 0 :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (K.iCycles_d n j)) z

theorem exists_iCycles_eq {c : K.X n} (hc : (K.d n (n - 1)).hom c = 0) :
    ∃ z, (K.iCycles n).hom z = c :=
  have hn : (ComplexShape.down ℕ).next n = n - 1 := by cases n <;> simp
  ⟨K.cyclesMk c (n - 1) hn hc, K.i_cyclesMk c (n - 1) hn hc⟩

theorem homologyπ_eq_zero_iff (z : K.cycles n) :
    (K.homologyπ n).hom z = 0 ↔ ∃ w, (K.d (n + 1) n).hom w = (K.iCycles n).hom z := by
  constructor
  · intro h
    have h1 : (K.pOpcycles n).hom ((K.iCycles n).hom z) = 0 := by
      refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (K.homology_π_ι n)) z).symm.trans ?_
      exact (congrArg (K.homologyι n).hom h).trans (map_zero _)
    have key : ∀ j, j = n + 1 → (∃ w, (K.d j n).hom w = (K.iCycles n).hom z) →
        ∃ w, (K.d (n + 1) n).hom w = (K.iCycles n).hom z := by
      rintro j rfl hw
      exact hw
    exact key _ (ChainComplex.prev ℕ n)
      ((ShortComplex.moduleCat_pOpcycles_eq_zero_iff (K.sc n) _).mp h1)
  · rintro ⟨w, hw⟩
    rw [show z = (K.toCycles (n + 1) n).hom w from iCycles_injective K n
      (hw.symm.trans (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (K.toCycles_i (n + 1) n))
        w).symm)]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (K.toCycles_comp_homologyπ (n + 1) n)) w

end Canon.ChainHomology

end
