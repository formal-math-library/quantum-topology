import Canon.Lemmas.OblomkovRozansky.ChartRepresentation

/-!
# Equivariant sheaves on the free flag Hilbert scheme from systems of modules

Every system of modules on the charts of the free flag Hilbert scheme with compatible rational
actions of the torus `T_sc` is that of an equivariant quasi-coherent sheaf.

## Main results

* `OblomkovRozansky.exists_chartRep_eq`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MatrixFactorization ComplementaryLemmas

namespace OblomkovRozansky

variable {n : ℕ} (E : (freeHilbertScheme n).Modules) [E.IsQuasicoherent]
  (N : EquivariantQuotientSheaf n) (e : N.toQuotientSheaf ≅ chartSheaf E)

/-- The isomorphism on the sections over an intersection of charts. -/
def chartSectionsEquiv (J : ChartSet n) :
    N.sections J ≃ₗ[quotientFunctions J.1] ChartSections E J :=
  LinearEquiv.ofLinearMap (e.hom.linear J) (e.inv.linear J)
    congr(($(e.inv_hom_id)).linear J) congr(($(e.hom_inv_id)).linear J)

/-- The action of `T_sc` carried over to the sections of the sheaf. -/
def transportRep (J : ChartSet n) : Representation ℂ (EquivGroup Unit n 0) (ChartSections E J) :=
  (((chartSectionsEquiv E N e J).restrictScalars ℂ).conjAlgEquiv ℂ).toMonoidHom.comp (N.rep J)

theorem transportRep_apply (J : ChartSet n) (t) (m : N.sections J) :
    transportRep E N e J t (e.hom.linear J m) = e.hom.linear J (N.rep J t m) :=
  congrArg (fun m => e.hom.linear J (N.rep J t m)) ((chartSectionsEquiv E N e J).symm_apply_apply m)

theorem isRationalRep_transportRep (J : ChartSet n) :
    IsRationalRep unitFunctions (transportRep E N e J) := fun m =>
  linearMap_comp_mem_regularMaps ((e.hom.linear J).restrictScalars ℂ)
    (N.rational J (e.inv.linear J m))

theorem transportRep_smul (J : ChartSet n) (t : EquivGroup Unit n 0) (a : quotientFunctions J.1)
    (m : ChartSections E J) :
    transportRep E N e J t (a • m) = quotientTranslate J.1 t a • transportRep E N e J t m := by
  obtain ⟨m, rfl⟩ := (chartSectionsEquiv E N e J).surjective m
  refine (congrArg (transportRep E N e J t) ((e.hom.linear J).map_smul a m).symm).trans ?_
  refine (transportRep_apply E N e J t _).trans ?_
  refine (congrArg _ (N.rep_smul J t a m)).trans (((e.hom.linear J).map_smul _ _).trans ?_)
  exact congrArg _ (transportRep_apply E N e J t m).symm

theorem restrict_transportRep {J K : ChartSet n} (h : J ≤ K) (t : EquivGroup Unit n 0)
    (m : ChartSections E J) : ChartSections.restrict h (transportRep E N e J t m) =
      transportRep E N e K t (ChartSections.restrict h m) := by
  obtain ⟨m, rfl⟩ := (chartSectionsEquiv E N e J).surjective m
  refine (congrArg (ChartSections.restrict h) (transportRep_apply E N e J t m)).trans ?_
  refine (e.hom.map_restrict h _).symm.trans ?_
  rw [N.restrict_rep]
  refine (transportRep_apply E N e K t _).symm.trans ?_
  exact congrArg _ (e.hom.map_restrict h m)

/-- **Every equivariant system of modules on the charts comes from an equivariant sheaf.** -/
theorem exists_chartRep_eq : ∃ φ : SheafEquivariance scalingTorus (freeHilbertOver n) E, ∀ J t m,
    e.hom.linear J (N.rep J t m) = (equivariantChartSheaf E φ).rep J t (e.hom.linear J m) := by
  obtain ⟨φ, hφ⟩ := exists_chartEquivariance E (transportRep E N e)
    (isRationalRep_transportRep E N e) (transportRep_smul E N e) (restrict_transportRep E N e)
  refine ⟨φ, fun J t m => ?_⟩
  have h : chartOrbit E φ J (e.hom.linear J m) t⁻¹ =
      transportRep E N e J t⁻¹⁻¹ (e.hom.linear J m) := hφ J t⁻¹ _
  rw [inv_inv] at h
  exact ((chartRep_eq_chartOrbit E φ J t _).trans (h.trans (transportRep_apply E N e J t m))).symm

end OblomkovRozansky
