/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Boundary.PlusNormalHeights
import Canon.Lemmas.QuantumTrace.Injective
import Canon.Lemmas.Skein.StatedAlgebra

/-!
# A spanning family of plus normal tangles on a surface without boundary

On a smooth triangulated surface without boundary every isotopy class of smooth multicurves has
a member in normal position, whose numbers of points on the edges determine the class; the
classes of the multicurves form a basis of the skein module, which maps onto the stated skein
module.  So the plus normal stated tangles of the normal multicurves
(`Surface.IdealTriangulation.IsNormalCurve.exists_isotopicB_isPlusNormal_of_injOn`), one for
every class, span the stated skein module, and they have pairwise different types.

## Main statements

* `Skein.exists_isPlusNormal_span_eq_top`: the spanning family of plus normal tangles, with
  heights which increase along every edge in the order of a given coordinate of the edge.
-/

open scoped Manifold ContDiff
open Set Surface Skein

noncomputable section

universe u v t

namespace Skein

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  {lam : IdealTriangulation S F E} {χ : F → ModelTriangle.{u} → S}

/-- **The plus normal tangles of the normal multicurves span the stated skein module of a
surface without boundary.**  Let `lam` be a smooth ideal triangulation of a surface without
boundary and `pos e` a real function which is injective on the edge `e`, for every edge.  Every
isotopy class `c` of smooth multicurves has a member `C c` in normal position, with the edge
numbers `k c`, which determine the class, and a plus normal stated tangle `x c` of the type
`(k c, 0)`: its points are the points over `C c` at a height which differs by at most `1` from
the value of a function `g c` which, on the points of `C c` on every edge `e`, increases by more
than `2` from a point to the next one in the order of `pos e`.  The classes of the tangles `x c`
span the stated skein module over every commutative ring. -/
theorem exists_isPlusNormal_span_eq_top [T2Space S] [BoundarylessManifold (𝓡∂ 2) S]
    (h : lam.IsSmooth (𝓡∂ 2) o)
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ) (R : Type*) [CommRing R]
    (r : Rˣ) (pos : E → S → ℝ) (hpos : ∀ e, InjOn (pos e) (lam.edgeSet e)) :
    ∃ (x : SmoothMulticurveClass S → StatedSurfaceTangle (𝓡∂ 2) S)
      (k : SmoothMulticurveClass S → E → ℕ) (C : SmoothMulticurveClass S → Set S)
      (g : SmoothMulticurveClass S → S → ℝ),
      Function.Injective k ∧
      (∀ c, C c ∈ c ∧ lam.IsNormalCurve (C c) fun e => k c e) ∧
      (∀ c, (x c).1.1 = {p | p.1 ∈ C c ∧ |p.2 - g c p.1| ≤ 1}) ∧
      (∀ c e, ∀ p ∈ C c ∩ lam.edgeSet e, ∀ q ∈ C c ∩ lam.edgeSet e,
        pos e p < pos e q → g c p + 2 < g c q) ∧
      (∀ c, IsPlusNormal lam χ (x c) fun e => (k c e, 0)) ∧
      Submodule.span R (Set.range fun c => StatedSkein.mk o R r (x c)) = ⊤ := by
  classical
  obtain ⟨b, hb⟩ := exists_basis_curveClass_smoothMulticurveClass o R (r ^ 2)
  obtain ⟨B, hBs, hB⟩ := exists_algHom_skeinModule_coarseStatedSkein o R (r ^ 2)
  -- a normal member of every class, its stated tangle and the plus normal tangle
  have hex : ∀ c : Surface.SmoothMulticurveClass S, ∃ (C : Set S) (k : E → ℤ)
      (K' : StatedSurfaceTangle (𝓡∂ 2) S) (g : S → ℝ), C ∈ c ∧ lam.IsNormalCurve C k ∧
      K'.1.1 = {p | p.1 ∈ C ∧ |p.2 - g p.1| ≤ 1} ∧
      (∀ e, ∀ p ∈ C ∩ lam.edgeSet e, ∀ q ∈ C ∩ lam.edgeSet e,
        pos e p < pos e q → g p + 2 < g q) ∧
      IsPlusNormal lam χ K' (fun e => ((k e).toNat, 0)) ∧
      StatedSkein.ofTangleSkein o R r (B (b c)) = StatedSkein.mk o R r K' := by
    intro c
    obtain ⟨C, hCc, k, hk⟩ := Surface.IdealTriangulation.IsNormalCurve.exists_mem h c
    obtain ⟨n, γ, hγ, hd, rfl⟩ := Surface.SmoothMulticurveClass.isSmoothMulticurve_of_mem hCc
    obtain ⟨L, hL, -⟩ := exists_framedLink_isFramingOf_prod_Icc (fun i => (hγ i).1) hd
    obtain ⟨K, hK⟩ := L.exists_statedSurfaceTangle
    obtain ⟨K', g, hiso, -, hK', hord, hplus⟩ :=
      hk.exists_isotopicB_isPlusNormal_of_injOn h hχ (hK.trans hL) pos hpos
    refine ⟨_, k, K', g, hCc, hk, hK', hord, hplus, ?_⟩
    have hmk : CoarseStatedSkein.mk o R (r ^ 2) K = CoarseStatedSkein.mk o R (r ^ 2) K' :=
      TangleSkein.mk_eq_of_isotopicB o _ _ R _ hiso
    rw [hb c _ hCc, curveClass_eq_mk_of_coe_eq o R _ hL, hB L K hK, hmk]
    rfl
  choose C k x g hCc hk hx hord hplus hBb using hex
  have hnat : ∀ c e, ((k c e).toNat : ℤ) = k c e := fun c e => by
    obtain ⟨n, γ, -, -, hk'⟩ := hk c
    rw [hk' e, Int.toNat_natCast]
  have hk' : ∀ c, lam.IsNormalCurve (C c) fun e => ((k c e).toNat : ℤ) := fun c => by
    have : (fun e => ((k c e).toNat : ℤ)) = k c := funext (hnat c)
    rw [this]
    exact hk c
  refine ⟨x, fun c e => (k c e).toNat, C, g, fun c c' hcc' => ?_, fun c => ⟨hCc c, hk' c⟩,
    hx, hord, hplus, ?_⟩
  · obtain ⟨h₁, e₁⟩ := hCc c
    obtain ⟨h₂, e₂⟩ := hCc c'
    rw [← e₁, ← e₂]
    have hkk : k c = k c' := funext fun e => by
      have h1 : (k c e).toNat = (k c' e).toNat := congrFun hcc' e
      rw [← hnat c e, ← hnat c' e, h1]
    exact Surface.IdealTriangulation.IsNormalCurve.mk_eq_mk h h₁ h₂ (hk c) (hkk ▸ hk c')
  · let Ψ : SkeinModule (thickenedOrientation o) R (r ^ 2) →ₗ[R] StatedSkein o R r :=
      StatedSkein.ofTangleSkein o R r ∘ₗ B.toLinearMap
    have hΨ : Function.Surjective Ψ :=
      (StatedSkein.ofTangleSkein_surjective o R r).comp hBs
    have hrange : (Set.range fun c => StatedSkein.mk o R r (x c)) = Ψ '' Set.range b := by
      rw [← Set.range_comp]
      congr 1
      funext c
      exact (hBb c).symm
    rw [hrange, ← Submodule.map_span, b.span_eq, Submodule.map_top, LinearMap.range_eq_top]
    exact hΨ

end Skein
