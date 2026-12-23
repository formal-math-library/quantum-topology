/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Closure.CutFactor
import Canon.Lemmas.QuantumTrace.Boundary.Degree
import Canon.Lemmas.QuantumTrace.StatedTraceExists
import Canon.Lemmas.QuantumTrace.TriangleStateDegree
import Canon.Lemmas.Skein.EndCount

/-!
# The plus normal tangles of an expansion in the closure: the bound on the fans

Let `P` be a closure pattern of a labelling of the sides of a family of ideal triangles
(`Surface.ClosurePattern`), `S^` the glued space of the closure, a surface without boundary,
and `S_c` the cut closure, the disjoint union of the surface and of the triangles of the fans.
The triangular decomposition of `S^` is the triangular decomposition of `S_c` after the cut map
along the wall of the fans
(`Surface.ClosurePattern.apply_eq_apply_of_isTriangularDecomposition`).  So
the leading terms bound the plus normal tangles of an expansion of an element of the stated
skein module of `S^` by the pieces, in the triangles of the fans, of the tangles of `S_c` which
its image under the cut map is the sum of
(`Skein.IsTriangularDecomposition.tot_le_of_apply_eq_sum_mk`).

## Main statements

* `Surface.ClosurePattern.exists_forall_tot_le_stateSum`: a plus normal tangle of an expansion
  has at most as many points on every side of every triangle of the fans as one of the tangles
  of the cut closure.
* `Surface.ClosurePattern.tot_le_of_endCount_boundaryPart_eq`: if the parts of those tangles
  over the triangles of the fans all have the same numbers of ends on the sides, these numbers
  bound the points of the plus normal tangle on the sides of the triangles of the fans.
-/

open scoped Manifold ContDiff TensorProduct
open Set Skein

universe u t

noncomputable section

namespace Surface

open IdealRealization

namespace ClosurePattern

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} (P : ClosurePattern side₀)
  [Finite F] [hs₀ : Fact (SideLeTwo side₀)]

/-- **The bound on the fans.**  Let `ρ` be the triangular decomposition of the stated skein
algebra of the closure of a glued space of ideal triangles, read on the model triangle, and
`x i` plus normal stated tangles of the closure of pairwise different types `ν i`.  Let the cut
map along the wall of the fans send a linear combination of their classes to the sum of the
classes of finitely many stated tangles `W j` of the cut closure, each vertically transverse to
all the inner edges of the cut closure at once.  Then for every `x i` with a nonzero
coefficient there is a `j` such that `x i` has at most as many points on every side of every
triangle `y` of the fans as `W j`: the sum of the two components of `ν i` at the label of the
side `e` of `y` is at most the number of the ends on the side `e` of every stated tangle `Q` of
the model triangle with the bands of the piece of `W j` in `y` all of whose states are `+`.
The cut map enters through its defining property: the hypothesis is asked of every linear map
which sends the class of a stated tangle transverse to the wall to the sum of the classes of its
lifts. -/
theorem exists_forall_tot_le_stateSum (hsurj : ∀ e, ∃ f k, side₀ f k = e) {R : Type*}
    [CommRing R] {w : Rˣ}
    {ρ : StatedSkein (orientation (side := P.side)) R w⁻¹ →ₐ[R]
      ⨂[R] _ : P.Face, StatedSkein ModelTriangle.orientation.{u} R w⁻¹}
    (hρ : IsTriangularDecomposition (P.triangulation hsurj) ModelTriangle.triangulation.{u} ρ)
    {χ : P.Face → ModelTriangle.{u} → IdealRealization P.side}
    (hχ : (P.triangulation hsurj).IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    {ι : Type*} (x : ι → StatedSurfaceTangle (𝓡∂ 2) (IdealRealization P.side))
    (ν : ι → P.Label → ℕ × ℕ) (hν : Function.Injective ν)
    (hx : ∀ i, IsPlusNormal (P.triangulation hsurj) χ (x i) (ν i))
    (a : ι →₀ R) {J : Type*} [Fintype J]
    (W : J → StatedSurfaceTangle (𝓡∂ 2) (IdealRealization P.cutSide))
    (hW : ∀ j, (W j).IsJointlyVerticallyTransverse
      fun e : {e : E ⊕ P.Ear × Fin 3 // ¬ (P.cutTriangulation hsurj).IsBoundaryEdge e} =>
        (P.cutTriangulation hsurj).edgeSet e.1)
    (hsum : ∀ θ : StatedSkein (orientation (side := P.side)) R w⁻¹ →ₗ[R]
        StatedSkein (orientation (side := P.cutSide)) R w⁻¹,
      (∀ T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization P.side), T.IsWallTransverse P.wall →
        θ (StatedSkein.mk _ R w⁻¹ T) =
          ∑ᶠ T₁ ∈ IsSplittingHom.lifts P.proj T, StatedSkein.mk _ R w⁻¹ T₁) →
      θ (a.sum fun i r => r • StatedSkein.mk _ R w⁻¹ (x i)) =
        ∑ j, StatedSkein.mk _ R w⁻¹ (W j))
    {i : ι} (hi : a i ≠ 0) :
    ∃ j, ∀ (y : P.Ear) (Q : StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}),
      Q.1.1 = Prod.map (P.earMap y) id ⁻¹' (W j).1.1 → Q.1.2 (-1) = ∅ →
      ∀ e, ((ν i (P.side (Sum.inr y) e)).1 : ℤ) + (ν i (P.side (Sum.inr y) e)).2 ≤
        Q.stateSum (ModelTriangle.triangulation.{u}.edgeSet e) := by
  classical
  have : Fintype P.Face := Fintype.ofFinite _
  have := (P.triangulation hsurj).t2Space
  have := (P.triangulation hsurj).secondCountableTopology
  have := (P.cutTriangulation hsurj).t2Space
  -- the characteristic maps of the faces of the closure and of the cut closure
  have hχ₀ := IdealTriangulation.isFaceMapFamily_ofSide.{u} (P.side_surjective hsurj)
    (P.sideLeTwo_side hs₀.out)
  obtain rfl := hχ.eq hχ₀
  have hχ₁ := IdealTriangulation.isFaceMapFamily_ofSide.{u} (P.cutSide_surjective hsurj)
    (P.sideLeTwo_cutSide hs₀.out)
  -- the cut map and the triangular decomposition of the cut closure
  obtain ⟨θ, hθ, -⟩ :=
    (P.isWallCut hsurj).existsUnique_linearMap_finsum_lifts (R := R) (r := w⁻¹)
  obtain ⟨ρ₁, hρ₁⟩ := exists_isTriangularDecomposition_of_isSmooth R w⁻¹
    ModelTriangle.isSmooth_triangulation.{u}
    (IdealTriangulation.isSmooth_ofSide (side := P.cutSide) (P.cutSide_surjective hsurj))
  have hfac : ∀ z, ρ z = ρ₁ (θ z) :=
    P.apply_eq_apply_of_isTriangularDecomposition hsurj hρ hρ₁ hθ
  obtain ⟨j, -, hj⟩ := hρ.tot_le_of_apply_eq_sum_mk hχ₀ hρ₁ hχ₁ θ hfac x ν hν hx a W hW
    (hsum θ hθ) hi
  exact ⟨j, fun y Q hQ hplus e => hj (Sum.inr y) Q hQ hplus e⟩

/-- **The bound on the fans by the numbers of the ends of the ears.**  Let `ρ` be the triangular
decomposition of the stated skein algebra of the closure of a glued space of ideal triangles,
read on the model triangle, and `x i` plus normal stated tangles of the closure of pairwise
different types `ν i`.  Let the cut map along the wall of the fans send a linear combination of
their classes to the sum of the classes of finitely many stated tangles `W j` of the cut
closure, whose parts over every triangle `y` of the fans all have the same number `k y e` of
ends on the side `e`.  Then every `x i` with a nonzero coefficient has at most `k y e` points
on the side `e` of the triangle `y`: the sum of the two components of `ν i` at the label of
that side is at most `k y e`.  The tangles `W j` need not be transverse to the edges: the
number of the ends on a side is invariant under isotopy. -/
theorem tot_le_of_endCount_boundaryPart_eq (hsurj : ∀ e, ∃ f k, side₀ f k = e) {R : Type*}
    [CommRing R] {w : Rˣ}
    {ρ : StatedSkein (orientation (side := P.side)) R w⁻¹ →ₐ[R]
      ⨂[R] _ : P.Face, StatedSkein ModelTriangle.orientation.{u} R w⁻¹}
    (hρ : IsTriangularDecomposition (P.triangulation hsurj) ModelTriangle.triangulation.{u} ρ)
    {χ : P.Face → ModelTriangle.{u} → IdealRealization P.side}
    (hχ : (P.triangulation hsurj).IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    {ι : Type*} (x : ι → StatedSurfaceTangle (𝓡∂ 2) (IdealRealization P.side))
    (ν : ι → P.Label → ℕ × ℕ) (hν : Function.Injective ν)
    (hx : ∀ i, IsPlusNormal (P.triangulation hsurj) χ (x i) (ν i))
    (a : ι →₀ R) {J : Type*} [Finite J]
    (W : J → StatedSurfaceTangle (𝓡∂ 2) (IdealRealization P.cutSide))
    {rE : P.Ear → IdealRealization P.cutSide → ModelTriangle.{u}}
    (hear : ∀ y, IsSummand ModelTriangle.orientation.{u} (orientation (side := P.cutSide))
      (P.earMap y) (rE y))
    (k : P.Ear → Fin 3 → ℕ)
    (hk : ∀ j y e, ((W j).boundaryPart (hear y)).endCount
      (ModelTriangle.triangulation.{u}.edgeSet e) = k y e)
    (hsum : ∀ θ : StatedSkein (orientation (side := P.side)) R w⁻¹ →ₗ[R]
        StatedSkein (orientation (side := P.cutSide)) R w⁻¹,
      (∀ T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization P.side), T.IsWallTransverse P.wall →
        θ (StatedSkein.mk _ R w⁻¹ T) =
          ∑ᶠ T₁ ∈ IsSplittingHom.lifts P.proj T, StatedSkein.mk _ R w⁻¹ T₁) →
      θ (a.sum fun i r => r • StatedSkein.mk _ R w⁻¹ (x i)) =
        ∑ᶠ j, StatedSkein.mk _ R w⁻¹ (W j))
    {i : ι} (hi : a i ≠ 0) (y : P.Ear) (e : Fin 3) :
    (ν i (P.side (Sum.inr y) e)).1 + (ν i (P.side (Sum.inr y) e)).2 ≤ k y e := by
  classical
  have : Fintype J := Fintype.ofFinite J
  have := (P.cutTriangulation hsurj).t2Space
  have := ModelTriangle.triangulation.{u}.t2Space
  -- isotopic tangles transverse to all the inner edges of the cut closure
  choose W' hiso htr using fun j =>
    StatedTangle.exists_isotopicB_isJointlyVerticallyTransverse_interiorEdges
      (IdealTriangulation.isSmooth_ofSide (side := P.cutSide) (P.cutSide_surjective hsurj)) (W j)
  obtain ⟨j, hj⟩ := P.exists_forall_tot_le_stateSum hsurj hρ hχ x ν hν hx a W' htr
    (fun θ hθ => by
      rw [hsum θ hθ, finsum_eq_sum_of_fintype]
      exact Finset.sum_congr rfl fun j _ => StatedSkein.mk_eq_of_isotopic (hiso j)) hi
  -- the piece of `W' j` in the triangle `y` with all states `+`
  obtain ⟨Q, hQ, hplus⟩ :=
    StatedTangle.exists_eq_fst_and_snd_eq_empty ((W' j).boundaryPart (hear y))
  have h1 := hj y Q (hQ.trans (StatedTangle.boundaryPart_fst _ _)) hplus e
  rw [Q.stateSum_eq_endCount hplus, StatedTangle.endCount_congr hQ,
    ← ((hiso j).boundaryPart (hear y)).endCount_eq fun z hz hze =>
      ModelTriangle.triangulation.{u}.connectedComponentIn_boundary_subset_edgeSet e hz hze,
    hk] at h1
  exact_mod_cast h1

end ClosurePattern

end Surface
