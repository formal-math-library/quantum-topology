import Canon.Lemmas.MainEquivalence.DeepBundles.UniversalFamily

/-!
# Maps out of families over polynomial rings

Let `u : F ⟶ U` be a map of families of torsors on a curve with two charts. The maps out of `U` that
extend a given map out of `F` are given by their maps of parameters. If the parameters of `U` are
those of `F` with free variables, then they are given by the values of the variables.

## Main results

* `LanglandsSpectral.ChartFamily.hom_ext_of_comp`, `LanglandsSpectral.ChartFamily.exists_comp_eq`
* `LanglandsSpectral.ChartFamily.hom_ext_of_polynomial`,
  `LanglandsSpectral.ChartFamily.exists_comp_eq_of_polynomial`
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra
open ClassicalLanglands.Picard (TwoChartCurve)

namespace LanglandsSpectral.ChartFamily

variable {k L : Type u} [Field k] [CommRing L] [HopfAlgebra k L] {C : TwoChartCurve k}

/-- Maps out of a base change are determined by the map of algebras and the composite. -/
theorem hom_ext_of_comp {F U D : ChartFamily L C} (u : F ⟶ U) {ψ ψ' : U ⟶ D}
    (h : ψ.base = ψ'.base) (h' : u ≫ ψ = u ≫ ψ') : ψ = ψ' := by
  refine ChartFamily.hom_ext_of_agrees (u.map.agrees_of_comp (congrArg CommAlgCat.Hom.hom h) ?_)
  exact ⟨congrArg (fun f : F ⟶ D ↦ f.base.hom) h', congrArg (fun f : F ⟶ D ↦ f.map.map₀) h',
    congrArg (fun f : F ⟶ D ↦ f.map.map₁) h', congrArg (fun f : F ⟶ D ↦ f.map.map) h'⟩

/-- Maps out of a base change exist over every map of algebras. -/
theorem exists_comp_eq {F U D : ChartFamily L C} (u : F ⟶ U) (φ : F ⟶ D)
    {g : U.base ⟶ D.base} (hg : u.base ≫ g = φ.base) : ∃ ψ : U ⟶ D, ψ.base = g ∧ u ≫ ψ = φ := by
  obtain ⟨e, he⟩ := u.map.exists_agrees_factor (χ := g.hom) (congrArg CommAlgCat.Hom.hom hg) φ.map
  exact ⟨⟨g, e⟩, rfl, ChartFamily.hom_ext_of_agrees he⟩

variable {F U D : ChartFamily L C} {u : F ⟶ U} {J : Type} {e : MvPolynomial J F.base ≃ₐ[k] U.base}
  (he : ∀ a, e (MvPolynomial.C a) = u.base.hom a)
include he

/-- Maps out of a base change to a polynomial ring exist for all values of the variables. -/
theorem exists_comp_eq_of_polynomial (φ : F ⟶ D) (y : J → D.base) :
    ∃ ψ : U ⟶ D, u ≫ ψ = φ ∧ ∀ j, ψ.base.hom (e (MvPolynomial.X j)) = y j := by
  let g : U.base →ₐ[k] D.base := (MvPolynomial.aevalTower φ.base.hom y).comp e.symm.toAlgHom
  have hg (p : MvPolynomial J F.base) : g (e p) = MvPolynomial.aevalTower φ.base.hom y p :=
    congrArg (MvPolynomial.aevalTower φ.base.hom y) (e.symm_apply_apply p)
  obtain ⟨ψ, hψ, hψ'⟩ := exists_comp_eq u φ (g := CommAlgCat.ofHom g)
    (CommAlgCat.hom_ext (AlgHom.ext fun a ↦ by
      change g (u.base.hom a) = φ.base.hom a
      rw [← he, hg, MvPolynomial.aevalTower_C]))
  refine ⟨ψ, hψ', fun j ↦ ?_⟩
  rw [hψ]
  exact (hg _).trans (MvPolynomial.aevalTower_X _ _ _)

/-- Maps out of a base change to a polynomial ring are determined by the values of the variables. -/
theorem hom_ext_of_polynomial {ψ ψ' : U ⟶ D} (h : u ≫ ψ = u ≫ ψ')
    (h' : ∀ j, ψ.base.hom (e (MvPolynomial.X j)) = ψ'.base.hom (e (MvPolynomial.X j))) :
    ψ = ψ' := by
  refine hom_ext_of_comp u (CommAlgCat.hom_ext (AlgHom.ext fun a ↦ ?_)) h
  obtain ⟨p, rfl⟩ := e.surjective a
  refine congrArg (fun f : MvPolynomial J F.base →+* D.base ↦ f p) (MvPolynomial.ringHom_ext
    (f := (ψ.base.hom : U.base →+* D.base).comp (e : _ →+* U.base))
    (g := (ψ'.base.hom : U.base →+* D.base).comp (e : _ →+* U.base)) (fun a ↦ ?_) h')
  change ψ.base.hom (e (MvPolynomial.C a)) = ψ'.base.hom (e (MvPolynomial.C a))
  rw [he]
  exact congrArg (fun f : F ⟶ D ↦ f.base.hom a) h

end LanglandsSpectral.ChartFamily
