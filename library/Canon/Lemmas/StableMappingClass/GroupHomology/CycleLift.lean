/-
Lifting cycles along a map inducing an isomorphism in homology.
-/
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ConcreteCategory

/-!
# Cycles along homology isomorphisms, elementwise

For a map of complexes of modules that induces an isomorphism in homology in degree `j + 1`,
every cycle of the target is the image of a cycle up to a boundary.
-/

universe u v

open CategoryTheory HomologicalComplex

namespace StableMappingClass

variable {R : Type u} [Ring R] {K L : ChainComplex (ModuleCat.{v} R) ℕ} (φ : K ⟶ L) (j : ℕ)

/-- A cycle has zero class exactly when it is a boundary. -/
theorem homologyπ_eq_zero_iff_exists_d (i : ℕ) (y : L.cycles i) :
    L.homologyπ i y = 0 ↔ ∃ x, L.d (i + 1) i x = L.iCycles i y := by
  have hex : (ShortComplex.mk (L.toCycles (i + 1) i) (L.homologyπ i)
      (L.toCycles_comp_homologyπ (i + 1) i)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (L.homologyIsCokernel (i + 1) i (by simp))
  rw [ShortComplex.moduleCat_exact_iff] at hex
  have hti : ∀ x, L.iCycles i (L.toCycles (i + 1) i x) = L.d (i + 1) i x := fun x =>
    ConcreteCategory.congr_hom (L.toCycles_i (i + 1) i) x
  refine ⟨fun hy => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := hex y hy
    exact ⟨x, (hti x).symm⟩
  · rintro ⟨x, hx⟩
    rw [show y = L.toCycles (i + 1) i x from
      (ModuleCat.mono_iff_injective (L.iCycles i)).1 inferInstance (hx.symm.trans (hti x).symm)]
    exact ConcreteCategory.congr_hom (L.toCycles_comp_homologyπ (i + 1) i) x

/-- The image of a cycle, with its inclusion. -/
theorem iCycles_cyclesMap (i : ℕ) (z : K.cycles i) :
    L.iCycles i (cyclesMap φ i z) = φ.f i (K.iCycles i z) :=
  ConcreteCategory.congr_hom (cyclesMap_i φ i) z

/-- The differential vanishes on the inclusion of a cycle. -/
theorem d_iCycles_apply (i : ℕ) (z : K.cycles (i + 1)) : K.d (i + 1) i (K.iCycles (i + 1) z) = 0 :=
  ConcreteCategory.congr_hom (K.iCycles_d (i + 1) i) z

/-- An element with zero differential is the inclusion of a cycle. -/
theorem exists_iCycles_eq {c : L.X (j + 1)} (hc : L.d (j + 1) j c = 0) :
    ∃ z, L.iCycles (j + 1) z = c :=
  ⟨L.cyclesMk c j (by simp) hc, L.i_cyclesMk c j (by simp) hc⟩

/-- Every cycle of the target is an image of a cycle up to a boundary. -/
theorem exists_cycle_lift (h : IsIso (homologyMap φ (j + 1))) {c : L.X (j + 1)}
    (hc : L.d (j + 1) j c = 0) :
    ∃ z : K.X (j + 1), K.d (j + 1) j z = 0 ∧
      ∃ b, L.d (j + 2) (j + 1) b = c - φ.f (j + 1) z := by
  obtain ⟨c', rfl⟩ := exists_iCycles_eq j hc
  obtain ⟨a, ha⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 h).2 (L.homologyπ (j + 1) c')
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ (j + 1))).1 inferInstance a
  refine ⟨K.iCycles (j + 1) z, d_iCycles_apply j z, ?_⟩
  have h0 : L.homologyπ (j + 1) (c' - cyclesMap φ (j + 1) z) = 0 := by
    rw [map_sub, sub_eq_zero, ← ha]
    exact ConcreteCategory.congr_hom (homologyπ_naturality φ (j + 1)) z
  obtain ⟨b, hb⟩ := (homologyπ_eq_zero_iff_exists_d (j + 1) _).1 h0
  exact ⟨b, by rw [hb, map_sub, iCycles_cyclesMap]⟩

end StableMappingClass
