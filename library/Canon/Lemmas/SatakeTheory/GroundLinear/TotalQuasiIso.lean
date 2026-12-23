import Canon.Lemmas.ClassicalLanglands.PerfectComplex.QuasiIso
import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIso
import Canon.Lemmas.SatakeTheory.GroundLinear.SemifreeOverField
import Canon.SatakeTheory.ActionTuple

/-!
# Quasi-isomorphisms and sums of terms

A quasi-isomorphism of complexes of left `A`-modules is one of the sums of their terms, as complexes
of `k`-modules.

## Main definitions and results

* `SatakeTheory.totalHom f`, with `SatakeTheory.quasiIsomorphisms_totalHom`
-/

universe u

open CategoryTheory DirectSum DerivedGeometry

namespace SatakeTheory

variable {k : Type u} [CommRing k] {A : Type u} [Ring A] [Algebra k A]
  {K L : ChainComplex (ModuleCat.{u} A) ℤ}

/-- A chain map of complexes of left `A`-modules, as a map of complexes of `k`-modules. -/
noncomputable def totalHom (f : K ⟶ L) : total k K ⟶ total k L :=
  dgModuleHom (totalMap f).toAddMonoidHom (fun r x => (totalMap f).map_smul (algebraMap k A r) x)
    (by
      rintro n _ ⟨x, rfl⟩
      exact ⟨f.f n x, (totalMap_term f n x).symm⟩)
    (totalMap_totalDifferential f)

/-- The differential of a term, in any spelling of its degree. -/
theorem totalDifferential_term' {i j : ℤ} (h : j + 1 = i) (x : K.X i) :
    totalDifferential K (term K i x) = term K j (K.d i j x) := by
  obtain rfl : j = i - 1 := eq_sub_of_add_eq h
  exact totalDifferential_term K i x

/-- A term with zero differential is a cycle. -/
theorem d_eq_zero_of_mem_cycles {n : ℤ} {x : K.X n} (h : term K n x ∈ (total k K).cycles n) :
    K.d n (n - 1) x = 0 :=
  DirectSum.of_injective (β := fun n => K.X n) (n - 1)
    (((totalDifferential_term K n x).symm.trans h.2).trans (map_zero _).symm)

/-- **Quasi-isomorphisms of complexes of `A`-modules** are quasi-isomorphisms of the underlying
complexes of `k`-modules. -/
theorem quasiIsomorphisms_totalHom (f : K ⟶ L) [hf : QuasiIso f] :
    DGModule.quasiIsomorphisms (groundAlgebra k).obj (totalHom (k := k) f) := by
  intro n
  obtain ⟨h₁, h₂⟩ := (HomologicalComplex.moduleCat_quasiIsoAt_iff f (n + 1) n (n - 1)
    (by simp) (by simp)).1 (hf.quasiIsoAt n)
  refine ⟨?_, ?_⟩
  · rintro _ ⟨⟨y, rfl⟩, hy⟩
    obtain ⟨x, w, hx, rfl⟩ := h₁ y (d_eq_zero_of_mem_cycles ⟨⟨y, rfl⟩, hy⟩)
    refine ⟨term K n x, ⟨⟨x, rfl⟩, (totalDifferential_term K n x).trans
      ((congrArg (term K (n - 1)) hx).trans (map_zero _))⟩,
      -term L (n + 1) w, neg_mem ⟨w, rfl⟩, ?_⟩
    change totalDifferential L (-term L (n + 1) w) =
      totalMap f (term K n x) - term L n (f.f n x + L.d (n + 1) n w)
    rw [map_neg, totalDifferential_term' rfl, totalMap_term, map_add, sub_add_cancel_left]
  · rintro _ ⟨⟨x, rfl⟩, hx⟩ ⟨_, ⟨w, rfl⟩, hw⟩
    obtain ⟨y, rfl⟩ := h₂ x w (d_eq_zero_of_mem_cycles ⟨⟨x, rfl⟩, hx⟩)
      (DirectSum.of_injective (β := fun n => L.X n) n
        ((totalMap_term f n x).symm.trans (hw.symm.trans (totalDifferential_term' rfl w))))
    exact ⟨term K (n + 1) y, ⟨y, rfl⟩, totalDifferential_term' rfl y⟩

end SatakeTheory
