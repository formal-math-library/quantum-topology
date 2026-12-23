import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.ModelFibre
import Canon.Lemmas.StatementNotions.GromovWitten.FibrewiseInjective

/-!
# The top cohomology of a complex of modules and change of rings

Where the next term of a complex of modules vanishes, its cohomology is the quotient by the
coboundaries. So it commutes with extension of scalars.

## Main results

* `CochainComplex.exists_top_homology`: the quotient map.
* `CochainComplex.nonempty_homology_extendScalars_equiv`: **extension of scalars**.
-/

universe u

open CategoryTheory Limits TensorProduct ModuleCat

namespace CochainComplex

attribute [local instance] ModuleCat.extendScalars_additive_of_adj

variable {R : Type u} [CommRing R] (K : CochainComplex (ModuleCat.{u} R) ℤ)

/-- The cohomology in a degree after which the complex vanishes is the quotient by the
coboundaries. -/
theorem exists_top_homology {i j l : ℤ} (hij : i + 1 = j) (hjl : j + 1 = l)
    (h : K.d j l = 0) : ∃ p : K.X j →ₗ[R] K.homology j,
      Function.Surjective p ∧ LinearMap.ker p = LinearMap.range (K.d i j).hom := by
  have : IsIso (K.iCycles j) := K.isIso_iCycles j l (by simp; omega) h
  refine ⟨(inv (K.iCycles j) ≫ K.homologyπ j).hom,
    (ModuleCat.epi_iff_surjective _).1 inferInstance, ?_⟩
  have hS : (ShortComplex.mk (K.toCycles i j) (K.homologyπ j) (by simp)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel i j (by simp; omega))
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker] at hS
  ext x
  rw [← K.toCycles_i i j]
  refine (show x ∈ _ ↔ inv (K.iCycles j) x ∈ LinearMap.ker (K.homologyπ j).hom from Iff.rfl).trans ?_
  refine (Iff.of_eq (congrArg (inv (K.iCycles j) x ∈ ·) hS.symm)).trans
    (exists_congr fun y => ⟨fun hy => ?_, fun hy => ?_⟩)
  · refine (congrArg (K.iCycles j) hy).trans ?_
    exact ConcreteCategory.congr_hom (IsIso.inv_hom_id (K.iCycles j)) x
  · refine Eq.trans ?_ (congrArg (inv (K.iCycles j)) hy)
    exact (ConcreteCategory.congr_hom (IsIso.hom_inv_id (K.iCycles j)) _).symm

/-- **Extension of scalars** commutes with the top cohomology. -/
theorem nonempty_homology_extendScalars_equiv {S : Type u} [CommRing S] (f : R →+* S) {i j l : ℤ}
    (hij : i + 1 = j) (hjl : j + 1 = l) (h : IsZero (K.X l)) :
    letI := f.toAlgebra
    Nonempty ((((extendScalars.{u, u, u} f).mapHomologicalComplex _).obj K).homology j ≃ₗ[S]
      S ⊗[R] K.homology j) := by
  let := f.toAlgebra
  obtain ⟨p, hp, hpk⟩ := K.exists_top_homology hij hjl (h.eq_of_tgt _ _)
  let K' : CochainComplex (ModuleCat.{u} S) ℤ :=
    ((extendScalars.{u, u, u} f).mapHomologicalComplex _).obj K
  obtain ⟨q, hq, hqk⟩ := K'.exists_top_homology hij hjl
    (((extendScalars.{u, u, u} f).map_isZero h).eq_of_tgt _ _)
  let p' : S ⊗[R] K.X j →ₗ[S] S ⊗[R] K.homology j := p.baseChange S
  have hp' : Function.Surjective p' := LinearMap.lTensor_surjective S hp
  have hpk' : LinearMap.ker p' = LinearMap.range ((K.d i j).hom.baseChange S) := by
    ext z
    exact (lTensor_exact S (LinearMap.exact_iff.2 hpk) hp) z
  let q' : S ⊗[R] K.X j →ₗ[S] K'.homology j := q
  have e : LinearMap.ker q' = LinearMap.ker p' := hqk.trans hpk'.symm
  exact ⟨(q'.quotKerEquivOfSurjective hq).symm.trans ((Submodule.quotEquivOfEq _ _ e).trans
    (p'.quotKerEquivOfSurjective hp'))⟩

end CochainComplex
