/-
Edge cocycles of a gluing with trivial first homology are exact.
-/
import Canon.AlgebraicTopology.SingularChainComplex.Homology
import Canon.Lemmas.Covering.TwoSheets
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.NormalSurfaces.Cocycle.Cover
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# Exactness of edge cocycles

If every homomorphism from the fundamental group of a connected glued space to a commutative
group is trivial, the covering of an edge cocycle has a section.  The sheet that the section takes
in each tetrahedron makes the cocycle exact.  This applies when the first integral homology
vanishes, and to the 3-sphere.
-/

open Metric

namespace NormalSurfaces

open TetrahedralGluing

variable {τ : Type} [Finite τ] {g : TetrahedralGluing τ} {A : Type} [AddCommGroup A] [Finite A]
  {c : τ → Fin 4 → Fin 4 → A}

/-- The sheets of a section of the covering make the cocycle exact. -/
theorem IsEdgeCocycle.isExactCocycle_of_section (hc : IsEdgeCocycle g c)
    (hrev : g.HasNoReversedEdge) (s : C(g.space, hc.cover.space)) (hs : ∀ p, hc.proj (s p) = p) :
    IsExactCocycle g c := by
  let _ := hc.deckAction
  have hp := (hc.isQuotientCoveringMap_proj hrev).isCoveringMap
  let x₀ : stdSimplex ℝ (Fin 4) := stdSimplex.vertex 0
  have hex : ∀ t, ∃ a, s (Quot.mk _ ⟨t, x₀⟩) = hc.sheetPoint t a x₀ := fun t => by
    obtain ⟨⟨⟨u, b⟩, y⟩, hy⟩ := Quot.exists_rep (s (Quot.mk _ ⟨t, x₀⟩))
    have h := congrArg hc.proj hy
    rw [hs] at h
    obtain ⟨a, ha⟩ := hc.exists_eq_sheetPoint (p := ⟨u, y⟩) (q := ⟨t, x₀⟩) h b
    exact ⟨a, hy.symm.trans ha⟩
  choose e he using hex
  have hlift : ∀ t x, s (Quot.mk _ ⟨t, x⟩) = hc.sheetPoint t (e t) x := fun t => congrFun
    (hp.eq_of_comp_eq (g₁ := fun x => s (Quot.mk _ ⟨t, x⟩))
      (g₂ := fun x => hc.sheetPoint t (e t) x)
      (s.continuous.comp (continuous_quot_mk.comp
        (continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4)))))
      (continuous_quot_mk.comp
        (continuous_sigmaMk (σ := fun _ : τ × A => stdSimplex ℝ (Fin 4))))
      (funext fun x => hs _) x₀ (he t))
  refine ⟨fun t i => e t + c t 0 i, fun f i hi => ?_, fun t i j => ?_⟩
  · let x : stdSimplex ℝ (Fin 4) := stdSimplex.vertex i
    let y : stdSimplex ℝ (Fin 4) := relabelPoint (g.vertexMap f)⁻¹ x
    have hx0 : (x : Fin 4 → ℝ) f.2 = 0 := Pi.single_eq_of_ne hi.symm 1
    have hg : g.Glued ⟨f.1, x⟩ ⟨(g.partner f).1, y⟩ := ⟨f.2, hx0, rfl, fun k => by simp [y]⟩
    have hg' : hc.cover.Glued ⟨(f.1, e f.1), x⟩
        ⟨((g.partner f).1, e f.1 + hc.shift f), y⟩ :=
      ⟨f.2, hx0, rfl, fun k => by simp [y, cover]⟩
    have h : hc.sheetPoint (g.partner f).1 (e (g.partner f).1) y =
        hc.sheetPoint (g.partner f).1 (e f.1 + hc.shift f) y := by
      rw [← hlift, ← Quot.sound hg, hlift]
      exact Quot.sound hg'
    simp only
    rw [hc.eq_of_sheetPoint_eq hrev h, hc.shift_eq hi]
    abel
  · simp only
    rw [← hc.add t 0 i j]
    abel

/-- **Edge cocycles are exact when the fundamental group has no homomorphism to a commutative
group but the trivial one.** -/
theorem IsEdgeCocycle.isExactCocycle [ConnectedSpace g.space] (hc : IsEdgeCocycle g c)
    (hrev : g.HasNoReversedEdge)
    (hπ : ∀ (x : g.space) (χ : FundamentalGroup g.space x →* (Multiplicative A)ᵐᵒᵖ), χ = 1) :
    IsExactCocycle g c := by
  let _ := hc.deckAction
  have hp := hc.isQuotientCoveringMap_proj hrev
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin 4)) :=
    (convex_stdSimplex ℝ (Fin 4)).locallyPathConnectedSpace
  have : PathConnectedSpace g.space := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨x⟩ := (inferInstance : Nonempty g.space)
  obtain ⟨p, hx⟩ := hp.surjective x
  obtain ⟨s, -, hs⟩ := hp.isCoveringMap.exists_continuousMap_section_of_forall_monodromy_eq
    (⟨p, hx⟩ : hc.proj ⁻¹' {x}) fun γ => hp.fundamentalGroupToMulOpposite_eq_one_iff.1
      (DFunLike.congr_fun (hπ x _) γ)
  exact hc.isExactCocycle_of_section hrev s hs

/-- **Edge cocycles of a gluing of the 3-sphere are exact.** -/
theorem IsEdgeCocycle.isExactCocycle_of_homeomorph_sphere (hc : IsEdgeCocycle g c)
    (hrev : g.HasNoReversedEdge)
    (e : g.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : IsExactCocycle g c := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : SimplyConnectedSpace g.space := e.toHomotopyEquiv.simplyConnectedSpace
  refine hc.isExactCocycle hrev fun x χ => MonoidHom.ext fun γ => ?_
  rw [Subsingleton.elim γ 1, map_one]
  rfl

end NormalSurfaces
