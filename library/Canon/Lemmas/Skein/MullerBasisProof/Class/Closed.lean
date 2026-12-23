/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Lead.Height
import Canon.Lemmas.Skein.Bridge.Algebra
import Canon.Lemmas.Skein.CurveClassInterior
import Canon.Lemmas.Skein.RibbonGrid
import Canon.Lemmas.Skein.StatedAlgebra
import Canon.Lemmas.Surface.NormalCurve
import Canon.Skein.CurveClass

/-!
# Vertical bands over a curve system of a surface without boundary

On a surface without boundary the class in the stated skein module of the vertical bands over a
system of simple closed curves, at any heights, is the image of the class of the curves in the
skein algebra of the thickened surface under one linear map.

## Main statement

* `Skein.exists_linearMap_forall_mk_eq_apply_curveClass`: the linear map.
-/

open scoped Manifold ContDiff
open Set Surface

universe u

namespace Skein

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- **The class of vertical bands over closed curves depends only on the class of the curves.**
On a surface without boundary there is a linear map `Ψ` from the skein algebra of the thickened
surface to the stated skein module such that for every curve system `γ`, every smooth function
`g` on the surface and every stated tangle `U` whose points are those over the curves at a height
within `1` of `g`, the class of `U` is `Ψ` of the class of the curves. -/
theorem exists_linearMap_forall_mk_eq_apply_curveClass [T2Space S]
    [BoundarylessManifold (𝓡∂ 2) S] (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*) [CommRing R]
    (r : Rˣ) :
    ∃ Ψ : SkeinModule (thickenedOrientation o) R (r ^ 2) →ₗ[R] StatedSkein o R r,
      ∀ {n : ℕ} {γ : Fin n → ℝ → S}, IsCurveSystem γ → ∀ g : S → ℝ,
        ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g → ∀ U : StatedSurfaceTangle (𝓡∂ 2) S,
          U.1.1 = {p | p.1 ∈ ⋃ i, range (γ i) ∧ |p.2 - g p.1| ≤ 1} →
          StatedSkein.mk o R r U = Ψ (curveClass o R (r ^ 2) (⋃ i, range (γ i))) := by
  obtain ⟨B, -, hB⟩ := exists_algHom_skeinModule_coarseStatedSkein o R (r ^ 2)
  refine ⟨StatedSkein.ofTangleSkein o R r ∘ₗ B.toLinearMap, fun {n γ} hγ g hg U hU => ?_⟩
  have hb : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      fun i => verticalBand (γ i) (fun _ => (0 : ℝ)) 1 :=
    isBandFamily_verticalBand_const (m := fun _ => (0 : ℝ)) (r := fun _ => (1 : ℝ))
      (fun _ => one_pos) hγ.contMDiff hγ.periodic hγ.mfderiv_ne_zero
      (fun i t t' e => (hγ.eq_imp i i t t' e).2)
      (fun i j hij hmeet => absurd (hγ.eq_imp i j _ _ hmeet.choose_spec.choose_spec).1 hij)
      hγ.isInteriorPoint
  let L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
    ⟨bandSet fun i => verticalBand (γ i) (fun _ => (0 : ℝ)) 1, n, _, hb, rfl⟩
  have hL : (L : Set (S × ℝ)) = (⋃ i, range (γ i)) ×ˢ Icc (-1 : ℝ) 1 := by
    change bandSet (fun i => verticalBand (γ i) (fun _ => (0 : ℝ)) 1) = _
    rw [bandSet_verticalBand_const_const γ 0 one_pos]
    norm_num
  obtain ⟨K, hK⟩ := L.exists_statedSurfaceTangle
  obtain ⟨hpar, hiso⟩ := exists_isotopicB_verticalBand_height hγ.contMDiff hγ.periodic
    hγ.mfderiv_ne_zero hγ.eq_imp (hK.trans hL) hg
  have hUeq : U = StatedTangle.ofParam hpar fun j _ => j.elim0 := by
    refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
    · rw [hU]
      change _ = bandSystemSet _ _
      rw [bandSystemSet_fin_zero_right]
      ext p
      constructor
      · rintro ⟨hp, hs⟩
        obtain ⟨i, t, ht⟩ := mem_iUnion.1 hp
        refine ⟨i, t, p.2 - g p.1, hs, Prod.ext ht ?_⟩
        simp [verticalBand, ht]
      · rintro ⟨i, t, s, hs, rfl⟩
        refine ⟨mem_iUnion.2 ⟨i, t, rfl⟩, ?_⟩
        simpa [verticalBand] using hs
    · rw [U.ends_eq_empty_of_isInteriorPoint
        (fun p _ => isInteriorPoint_prod_real_iff.2 BoundarylessManifold.isInteriorPoint) l]
      change ∅ = bandEnds (fun j : Fin 0 => j.elim0) (fun j _ => j.elim0) l
      exact (bandEnds_fin_zero _ _ l).symm
  have hmk : CoarseStatedSkein.mk o R (r ^ 2) K =
      CoarseStatedSkein.mk o R (r ^ 2) (StatedTangle.ofParam hpar fun j _ => j.elim0) :=
    TangleSkein.mk_eq_of_isotopicB o _ _ R _ hiso
  rw [hUeq, curveClass_eq_mk_of_coe_eq o R _ hL, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    hB L K hK, hmk]
  rfl

end Skein
