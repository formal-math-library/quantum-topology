/-
Complex cochains of the pair formed by the complex line and the punctured line.
-/
import Canon.Lemmas.Duality.ConvexChartHomology
import Canon.Lemmas.Duality.OrientationGenerator
import Canon.Lemmas.Duality.Oriented.ConvexChartTop
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Relative
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The pair of the line and the punctured line

A cocycle on `ℂ` which vanishes off `0` kills the chains with boundary off `0` in every degree
but two, and in degree two as soon as it vanishes on one positive triangle around `0`.

## Main definitions

* `StableMappingClass.Moduli.IsPositiveTriangle a`: the vertices of a positive triangle round `0`.
* `StableMappingClass.Moduli.triangleChain a`: its chain.

## Main results

* `StableMappingClass.Moduli.killsRelCycles_line`: the vanishing.
-/

open AlgebraicTopology Set Module

noncomputable section

namespace StableMappingClass.Moduli

/-- The vertices of a positively oriented triangle with `0` in its interior. -/
def IsPositiveTriangle (a : Fin 3 → ℂ) : Prop :=
  (∃ w : Fin 3 → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ ∑ i, (w i : ℂ) * a i = 0) ∧
    0 < (a 1 - a 0).re * (a 2 - a 0).im - (a 1 - a 0).im * (a 2 - a 0).re

/-- The chain of the triangle with the given vertices. -/
def triangleChain (a : Fin 3 → ℂ) : singularChain ℂ 2 :=
  Finsupp.single (SingularSimplex.ofMap (SingularSimplex.affine a)) 1

/-- The identification of the line with the Euclidean plane. -/
def planeCoord : C(ℂ, EuclideanSpace ℝ (Fin 2)) :=
  ⟨Complex.orthonormalBasisOneI.repr, Complex.orthonormalBasisOneI.repr.continuous⟩

/-- A positive triangle represents the orientation of the plane at `0`. -/
theorem isOrientationCycleAt_triangleChain {a : Fin 3 → ℂ} (ha : IsPositiveTriangle a) :
    IsOrientationCycleAt planeCoord (triangleChain a) 0 := by
  obtain ⟨⟨w, hw, hw1, hw0⟩, hdet⟩ := ha
  let Φ := Complex.orthonormalBasisOneI.repr
  let e : OpenPartialHomeomorph ℂ (EuclideanSpace ℝ (Fin 2)) :=
    Φ.toHomeomorph.toOpenPartialHomeomorph
  let a' : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i => Φ (a i)
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => a' i.succ - a' 0
  have hdetv : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det v =
      (a 1 - a 0).re * (a 2 - a 0).im - (a 1 - a 0).im * (a 2 - a 0).re := by
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, v, a', ← map_sub, Φ]
    simp [mul_comm]
  obtain ⟨hli, hsp⟩ := (Basis.is_basis_iff_det (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis).2
    (isUnit_iff_ne_zero.2 (ne_of_gt (hdetv ▸ hdet)))
  refine ⟨e, a', fun _ => mem_univ _, ⟨w, fun i => (hw i).le, hw1⟩, Basis.mk hli hsp.ge,
    mem_univ _, fun _ _ => rfl, hw, ?_, fun i => Basis.mk_apply hli hsp.ge i, ?_, ?_⟩
  · change ∑ i, w i • Φ (a i) = Φ 0
    simp only [← Φ.map_smul, ← map_sum, Complex.real_smul, hw0]
  · rw [Basis.coe_mk, hdetv]
    exact hdet
  · refine HomologousRel.trans ?_ (HomologousRel.refl _ _)
    convert HomologousRel.refl ({0}ᶜ : Set ℂ) (triangleChain a) using 1
    refine congrArg (fun σ => Finsupp.single σ (1 : ℤ)) (congrArg SingularSimplex.ofMap
      (ContinuousMap.ext fun t => ?_))
    change Φ.symm (∑ i, t i • Φ (a i)) = ∑ i, t i • a i
    simp only [← Φ.map_smul, ← map_sum, LinearIsometryEquiv.symm_apply_apply]

/-- **The pair of the line and the punctured line.**  A cocycle on `ℂ` vanishing off `0` kills
the relative cycles, in degree two if it vanishes on a positive triangle. -/
theorem killsRelCycles_line {k : ℕ} {T : singularCochain ℂ ℂ k}
    (hT : IsRelCocycleOn {0} univ T)
    (h2 : ∀ hk : k = 2, ∃ a, IsPositiveTriangle a ∧
      Finsupp.linearCombination ℤ (hk ▸ T) (triangleChain a) = 0) :
    KillsRelCycles {0} univ T := by
  intro c _ hc
  have hT0 : IsVanishingOn T ({0}ᶜ : Set ℂ) := hT.1.mono (compl_eq_univ_sdiff _).le
  have hTd : singularCoboundary ℂ ℂ ℂ k T = 0 :=
    isVanishingOn_univ_iff.1 hT.2
  rw [← compl_eq_univ_sdiff] at hc
  by_cases hk : k = 2
  · subst hk
    obtain ⟨a, ha, ha0⟩ := h2 rfl
    obtain ⟨m, hm⟩ := (isOrientationCycleAt_triangleChain ha).exists_homologousRel_zsmul
      two_ne_zero c hc
    rw [hm.linearCombination_eq hT0 hTd, map_zsmul, ha0, smul_zero]
  · have hemb : Topology.IsOpenEmbedding ((univ : Set ℂ).domRestrict planeCoord) :=
      Complex.orthonormalBasisOneI.repr.toHomeomorph.isOpenEmbedding.comp
        isOpen_univ.isOpenEmbedding_subtypeVal
    rw [(homologousRel_compl_zero_of_isOpenEmbedding isOpen_univ hemb isCompact_singleton
      (subset_univ _) (by rw [image_singleton]; exact convex_singleton _)
      hk c hc).linearCombination_eq
        hT0 hTd, map_zero]

end StableMappingClass.Moduli
