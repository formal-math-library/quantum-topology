import Canon.DerivedGeometry.SchemePoints
import Canon.Lemmas.ClassicalLanglands.CurveBridge.AffineOpen
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.GermDifferential
import Canon.Lemmas.RingTheory.Nilpotent.Log
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.DiscreteSections.PointCategory
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.TopDeRhamCover

/-!
# The degree class of the de Rham space of a curve does not vanish

On the points of finite type of the de Rham space of a smooth projective curve the obstruction
cocycle of the line of a rational function with one pole is not a coboundary: a bounding cochain
would write the logarithmic differential of the function as a form regular off the pole, one
regular at it and an exact one, and its residue at the pole is the order of the pole.

## Main results

* `CurveField.placeResidue_inv_smul_D_eq_ord`
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite
open KaehlerDifferential (D)
open AlgebraicSet (functionFieldAlgebra)
open ClassicalLanglands (germAlgHom germDifferential germDifferential_mem_regularForms)
open DerivedGeometry (restrictSections restrictSections_self sectionsAlgebra)

noncomputable section

namespace SatakeTheory.RankOne.CurveField

open _root_.CurveField
open AlgebraicSet

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]

/-- **The residue of a logarithmic differential is the order.** -/
theorem placeResidue_inv_smul_D_eq_ord (x : Place k K) {h : K} (hh : h ≠ 0) :
    placeResidue x (h⁻¹ • D k K h) = (ord x h : k) := by
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
  let u := h * π ^ (-ord x h)
  have hu0 : u ≠ 0 := mul_ne_zero hh (zpow_ne_zero _ hπ0)
  have hord : ord x u = 0 := by
    rw [ord_mul x hh (zpow_ne_zero _ hπ0), ord_zpow, hπ]
    ring
  have hreg : u⁻¹ • D k K u ∈ regularForms x :=
    smul_mem_regularForms (mem_ring_of_ord_nonneg x (by rw [ord_inv, hord, neg_zero]))
      (D_mem_regularForms (mem_ring_of_ord_nonneg x hord.ge))
  have hD : u⁻¹ • D k K u =
      h⁻¹ • D k K h - (ord x h : k) • (π⁻¹ • D k K π) := by
    rw [Derivation.leibniz, Derivation.leibniz_zpow, smul_add, smul_smul, smul_smul,
      ← algebraMap_smul K (ord x h : k), ← Int.cast_smul_eq_zsmul K, smul_smul, smul_smul,
      smul_smul, map_intCast]
    have e₁ : u⁻¹ * h * ((-ord x h : ℤ) : K) * π ^ (-ord x h - 1) =
        -((ord x h : K) * π⁻¹) := by
      rw [zpow_sub₀ hπ0, zpow_one]
      simp only [u]
      push_cast
      field_simp
    have e₂ : u⁻¹ * π ^ (-ord x h) = h⁻¹ := by
      simp only [u]
      field_simp
    rw [e₁, e₂, neg_smul, add_comm, sub_eq_add_neg]
  have h0 := placeResidue_eq_zero hreg
  rwa [hD, map_sub, LinearMap.map_smul, placeResidue_inv_smul_D x hπ, smul_eq_mul, mul_one,
    sub_eq_zero] at h0

end SatakeTheory.RankOne.CurveField

end
