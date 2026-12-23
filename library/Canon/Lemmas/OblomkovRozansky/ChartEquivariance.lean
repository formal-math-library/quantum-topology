import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.Structure
import Canon.Lemmas.OblomkovRozansky.TorusPoints
import Canon.Lemmas.FurtherNotions.QuasicoherentCharts.FreeHilbert

/-!
# Equivariant structures on the free flag Hilbert scheme from the charts

Compatible rational actions of the torus `T_sc` on the sections of a quasi-coherent sheaf over the
charts of the free flag Hilbert scheme come from an equivariant structure on the sheaf.

## Main results

* `OblomkovRozansky.torusPoint_surjective`: the complex points of the torus are the elements of
  `T_sc`.
* `OblomkovRozansky.exists_chartEquivariance`: the equivariant structure.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MatrixFactorization
open ComplementaryLemmas MonObj

namespace OblomkovRozansky

variable {n : ℕ}

/-! ### The points of the torus -/

section Points

open LaurentPolynomial TensorProduct ComplementaryLemmas.CameralPresentation

/-- An algebra map takes the powers of the variable to the powers of a number. -/
theorem exists_apply_T_eq_zpow (f : ℂ[T;T⁻¹] →ₐ[ℂ] ℂ) :
    ∃ u : ℂˣ, ∀ i : ℤ, f (T i) = (u ^ i : ℂˣ) := by
  let ψ : Multiplicative ℤ →* ℂ :=
    { toFun := fun i => f (T i.toAdd)
      map_one' := by rw [toAdd_one, T_zero, map_one]
      map_mul' := fun i j => by rw [toAdd_mul, T_add, map_mul] }
  refine ⟨ψ.toHomUnits (Multiplicative.ofAdd 1), fun i => ?_⟩
  rw [← map_zpow, ← ofAdd_zsmul, MonoidHom.coe_toHomUnits]
  simp [ψ]

/-- The maps from the functions on the torus to the numbers are the values at its points. -/
theorem exists_torusEval_eq (g : TorusRing →ₐ[ℂ] ℂ) :
    ∃ t : EquivGroup Unit n 0, torusEval t = g := by
  obtain ⟨u, hu⟩ := exists_apply_T_eq_zpow
    (g.comp (Algebra.TensorProduct.includeLeft : ℂ[T;T⁻¹] →ₐ[ℂ] TorusRing))
  obtain ⟨v, hv⟩ := exists_apply_T_eq_zpow
    (g.comp (Algebra.TensorProduct.includeRight : ℂ[T;T⁻¹] →ₐ[ℂ] TorusRing))
  refine ⟨(1, 1, u, v), AlgHom.toLinearMap_injective (torusBasis.ext fun i => ?_)⟩
  have h : (T i.1 ⊗ₜ T i.2 : TorusRing) =
      (Algebra.TensorProduct.includeLeft : ℂ[T;T⁻¹] →ₐ[ℂ] TorusRing) (T i.1) *
        (Algebra.TensorProduct.includeRight : ℂ[T;T⁻¹] →ₐ[ℂ] TorusRing) (T i.2) := by simp
  rw [torusBasis_apply]
  refine (torusEval_T _ _ _).trans ?_
  refine ((congrArg g h).trans ((map_mul g _ _).trans ?_)).symm
  exact (congrArg₂ (· * ·) (hu i.1) (hv i.2)).trans (Units.val_mul _ _).symm

/-- Every complex point of the torus is an element of `T_sc`. -/
theorem torusPoint_surjective :
    Function.Surjective (torusPoint (n := n) (𝟙_ (Over (Spec (.of ℂ))))) := fun y => by
  obtain ⟨χ, hχ⟩ := SpecAction.constantPoint_surjective (y ≫ torusIso.hom)
  obtain ⟨t, rfl⟩ := exists_torusEval_eq (n := n) χ
  exact ⟨t, (cancel_mono torusIso.hom).1 ((torusPoint_torusIso t).trans hχ)⟩

end Points

/-! ### The charts -/

open Scheme.Modules GluedSpectra

variable (E : (freeHilbertScheme n).Modules) [hE : E.IsQuasicoherent]

/-- The constant functions on a chart. -/
theorem constants_openChart (J : ChartSet n) (c : ℂ) :
    constants (X := freeHilbertOver n) (openChart J) c =
      chartFunctions J (algebraMap ℂ (quotientFunctions J.1) c) :=
  congrArg (fun g => g.hom c) (appLE_chart (quotientRings n) (f := (freeHilbertOver n).hom)
    (φ := CommRingCat.ofHom (algebraMap ℂ ((quotientRings n).obj J))) (Over.w (chartIncl J)))

instance : IsAffine scalingTorus.left :=
  have : IsIso torusIso.hom.left := inferInstanceAs (IsIso ((Over.forget _).map torusIso.hom))
  have : IsAffine (CameralPresentation.specOver ℂ TorusRing).left :=
    inferInstanceAs (IsAffine (Spec _))
  .of_isIso torusIso.hom.left

/-- Compatible rational actions of `T_sc` on the sections over the charts come from an equivariant
structure. -/
theorem exists_chartEquivariance
    (ρ : ∀ J, Representation ℂ (EquivGroup Unit n 0) (ChartSections E J))
    (rational : ∀ J, IsRationalRep unitFunctions (ρ J))
    (rep_smul : ∀ J t (a : quotientFunctions J.1) m,
      ρ J t (a • m) = quotientTranslate J.1 t a • ρ J t m)
    (restrict_rep : ∀ {J K : ChartSet n} (h : J ≤ K) t m,
      ChartSections.restrict h (ρ J t m) = ρ K t (ChartSections.restrict h m)) :
    ∃ φ : SheafEquivariance scalingTorus (freeHilbertOver n) E,
      ∀ (J : ChartSet n) t (m : Γ(E, openChart J)),
        actionAtPoint φ.iso.hom (isStableOpen_chart J) (torusPoint _ t) m = ρ J t⁻¹ m := by
  refine exists_sheafEquivariance (X := freeHilbertOver n) E torusPoint_surjective
    (torusFunctionEquiv n) torusFunctionEquiv_apply
    (V := openChart (n := n)) (isAffineOpen_chart _) exists_mem_openChart (fun h => chart_mono _ h)
    exists_openChart isStableOpen_chart (hE := hE)
    (hM := fun J => (inferInstance : Module ℂ (ChartSections E J))) (fun J c m => ?_) (ρ := ρ)
    rational (fun J m => ?_) (fun J t a m => ?_) fun h t m => (restrict_rep h t m).symm
  · exact congrArg (fun a : Γ(freeHilbertScheme n, openChart J) =>
      a • (show Γ(E, openChart J) from m)) (constants_openChart J c).symm
  · exact comp_mem_regularMaps (·⁻¹) (fun _ ha => MatrixFactorization.inv_mem_equivGroupRing
      (fun _ _ => Algebra.mem_top) ha) (rational J m)
  · obtain ⟨a, rfl⟩ := (chartFunctions J).surjective a
    refine (rep_smul J t⁻¹ a m).trans ?_
    exact congrArg (fun a : Γ(freeHilbertScheme n, openChart J) =>
      a • (show Γ(E, openChart J) from ρ J t⁻¹ m)) (chartIso_translation t J _ a).symm

end OblomkovRozansky
