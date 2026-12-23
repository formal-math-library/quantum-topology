import Canon.Other.Proofs.Manifold.Triangulation.SingularPL
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Relabelled complexes are piecewise-linearly homeomorphic

A bijection of vertices that matches the faces of two finite complexes gives a linear, so
piecewise-linear, homeomorphism of their realisations.
-/

namespace Canon

open Set

universe u u'

variable {V : Type u} {W : Type u'} [Fintype V] [Fintype W]

theorem mapsTo_geometricRealization_of_equiv {K : AbstractSimplicialComplex V}
    {L : AbstractSimplicialComplex W} (e : V ≃ W)
    (h : ∀ s ∈ K.faces, s.map e.toEmbedding ∈ L.faces) :
    MapsTo (fun x : V → ℝ => x ∘ e.symm) (geometricRealization K) (geometricRealization L) := by
  intro x hx
  simp only [geometricRealization, mem_iUnion] at hx ⊢
  obtain ⟨s, hs, ⟨h0, h1⟩, hsup⟩ := hx
  refine ⟨s.map e.toEmbedding, h s hs, ⟨fun w => h0 _, (Equiv.sum_comp e.symm x).trans h1⟩,
    fun w hw => hsup _ fun hm => hw ?_⟩
  exact Finset.mem_map.2 ⟨e.symm w, hm, e.apply_symm_apply w⟩

/-- A bijection of vertices that matches the faces gives a piecewise-linear homeomorphism. -/
noncomputable def PLHomeomorph.ofVertexEquiv {K : AbstractSimplicialComplex V}
    {L : AbstractSimplicialComplex W} (e : V ≃ W)
    (h : ∀ s, s.map e.toEmbedding ∈ L.faces ↔ s ∈ K.faces) : PLHomeomorph K L where
  toFun x := x ∘ e.symm
  invFun y := y ∘ e
  mapsTo := mapsTo_geometricRealization_of_equiv e fun s hs => (h s).2 hs
  mapsTo_inv := by
    have := mapsTo_geometricRealization_of_equiv (K := L) (L := K) e.symm fun t ht => by
      rw [← h, Finset.map_map]
      simpa using ht
    simpa using this
  leftInvOn x _ := funext fun v => congrArg x (e.symm_apply_apply v)
  rightInvOn y _ := funext fun w => congrArg y (e.apply_symm_apply w)
  isPiecewiseAffineOn := isPiecewiseAffineOn_continuousAffineMap
    (LinearMap.funLeft ℝ ℝ e.symm).toContinuousLinearMap.toContinuousAffineMap _
  isPiecewiseAffineOn_inv := isPiecewiseAffineOn_continuousAffineMap
    (LinearMap.funLeft ℝ ℝ e).toContinuousLinearMap.toContinuousAffineMap _

end Canon
