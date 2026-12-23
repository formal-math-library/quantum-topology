/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Boundary.ClosedFamily
import Canon.Lemmas.QuantumTrace.Boundary.EndBound
import Canon.Lemmas.QuantumTrace.TriangleIso
import Canon.Lemmas.Skein.Closure.EarBound
import Canon.Lemmas.Skein.Closure.EarContract
import Canon.Lemmas.Skein.Closure.Existence
import Canon.Lemmas.Skein.Closure.FamilyInjective
import Canon.Lemmas.Skein.Closure.FewerEnds
import Canon.Lemmas.Skein.Closure.PartCount
import Canon.Lemmas.Skein.Closure.Reopen
import Canon.Lemmas.Skein.Closure.SortSpan
import Canon.Lemmas.Skein.StateGrading

/-!
# The members of the family span the stated skein module

Let `S` be the glued space of a labelling of the sides of finitely many ideal triangles.  The
*members* (`Surface.ClosurePattern.IsMember`) are the stated tangles of `S` cut out of the plus
normal tangles of the normal multicurves of the closures of `S`, with sorted states; they are
plus normal, of pairwise different types.  Here their classes are shown to span the stated skein
module of `S`, by induction on the number of arcs of a stated tangle `T`:

* the ends of `T` are numbered on every boundary side by decreasing height, which gives a
  closure pattern `P`, and `T` is closed up in the fans of `P` to a stated tangle `U` of the
  closure (`Surface.ClosurePattern.exists_closure_tangle`);
* the class of `U` is a combination of the classes of the plus normal tangles `x c` of the
  closure, and the triangular decomposition of the closure bounds the numbers of points of the
  `x c` which occur on the sides of the triangles of the fans
  (`Surface.ClosurePattern.tot_le_of_endCount_boundaryPart_eq`);
* the cut map along the sides of the fans followed by the contraction of the fans by the ear
  forms sends the class of `U` to the class of `T` (`Surface.ClosurePattern.contract_cut_eq_mk`)
  and the class of every `x c` to a combination of classes of tangles with the bands of the
  part of `x c` in `S`;
* such a tangle has fewer arcs than `T`, or its numbers are those of a closure
  (`Surface.ClosurePattern.isClosed_or_endCount_lt`), and then sorting its states leaves
  members and tangles with fewer arcs (`Surface.ClosurePattern.mk_ofParam_mem_of_sorted`).

With the leading terms of the plus normal tangles
(`Skein.IsTriangularDecomposition.injective_of_span_isPlusNormal`) this gives the injectivity of
the triangular decomposition of `S`.

The expansion of a stated tangle `T` in members can be read on the boundary edges: the state
sums on the boundary edges grade the stated skein module, and the leading terms bound the
numbers of the ends of the members which occur, so only members with the state sums of `T` and
with at most as many ends as `T` on every boundary edge are needed.

## Main statements

* `Surface.ClosurePattern.exists_normal_family`: the plus normal tangles of a closure, over
  sets in normal position, span its stated skein module.
* `Surface.ClosurePattern.mk_ofParam_mem_span_isMember`: the class of every stated tangle is a
  combination of classes of members.
* `Surface.ClosurePattern.mk_mem_span_isMember_of_mem_span`: the members of an expansion of a
  stated tangle can be taken with its state sums and at most its numbers of ends on the boundary
  edges.
* `Surface.ClosurePattern.exists_forall_mk_mem_span_isMember`,
  `Surface.ClosurePattern.exists_forall_mk_mem_span_isMember_sideSet`: the family of the
  members, with the expansion of every stated tangle read on the boundary edges, or on the
  boundary sides.
* `Skein.IsTriangularDecomposition.injective_ofSide`: the triangular decomposition of a glued
  space of ideal triangles is injective.
-/

universe u t w

open scoped Manifold ContDiff TensorProduct
open Set Skein

noncomputable section

namespace Surface

open IdealRealization

namespace ClosurePattern

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} [Finite F]
  [hs₀ : Fact (SideLeTwo side₀)]

/-- **The classes of the members span.**  For every closure pattern `P` of the labelling let
`x P c` be plus normal stated tangles of the closure, of types `(k P c, 0)` which determine `c`,
whose bands are the points over sets `C P c` at heights within `1` of functions `g P c` which
increase by more than `2` along every edge, in the order of the coordinate of the closure, and
whose classes span the stated skein module of the closure.  Then the class of every stated
tangle of the glued space is a linear combination of classes of members of the family which
comes from the `x P c`. -/
theorem mk_ofParam_mem_span_isMember (hsurj : ∀ e, ∃ f k, side₀ f k = e) {R : Type*}
    [CommRing R] (r : Rˣ) {χ : F → ModelTriangle.{u} → IdealRealization side₀}
    (hχ : (IdealTriangulation.ofSide side₀ hsurj hs₀.out).IsFaceMapFamily
      ModelTriangle.triangulation.{u} χ)
    {χ' : ∀ P : ClosurePattern side₀, P.Face → ModelTriangle.{u} → IdealRealization P.side}
    (hχ' : ∀ P : ClosurePattern side₀, (P.triangulation hsurj).IsFaceMapFamily
      ModelTriangle.triangulation.{u} (χ' P))
    {ι : ClosurePattern side₀ → Type w}
    {x : ∀ P : ClosurePattern side₀, ι P →
      StatedSurfaceTangle (𝓡∂ 2) (IdealRealization P.side)}
    {k : ∀ P : ClosurePattern side₀, ι P → P.Label → ℕ}
    {C : ∀ P : ClosurePattern side₀, ι P → Set (IdealRealization P.side)}
    {g : ∀ P : ClosurePattern side₀, ι P → IdealRealization P.side → ℝ}
    (hk : ∀ P, Function.Injective (k P))
    (hbands : ∀ P c, (x P c).1.1 = {p | p.1 ∈ C P c ∧ |p.2 - g P c p.1| ≤ 1})
    (hmono : ∀ P c e, ∀ p ∈ C P c ∩ (P.triangulation hsurj).edgeSet e,
      ∀ q ∈ C P c ∩ (P.triangulation hsurj).edgeSet e,
        P.sidePos hsurj e p < P.sidePos hsurj e q → g P c p + 2 < g P c q)
    (hplus : ∀ P c, IsPlusNormal (P.triangulation hsurj) (χ' P) (x P c) fun e => (k P c e, 0))
    (hspan : ∀ P : ClosurePattern side₀, Submodule.span R
      (Set.range fun c => StatedSkein.mk (orientation (side := P.side)) R r (x P c)) = ⊤)
    {n m : ℕ} {c : Fin n → ℝ × ℝ → IdealRealization side₀ × ℝ}
    {a : Fin m → ℝ × ℝ → IdealRealization side₀ × ℝ}
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀)) c a)
    (σ : Fin m → Bool → ℤˣ) :
    StatedSkein.mk orientation R r (StatedTangle.ofParam h σ) ∈ Submodule.span R
      {z | ∃ (X : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side₀)) (ν : E → ℕ × ℕ),
        IsMember hsurj χ x k X ν ∧ StatedSkein.mk orientation R r X = z} := by
  classical
  obtain ⟨w, rfl⟩ : ∃ w : Rˣ, r = w⁻¹ := ⟨r⁻¹, (inv_inv r).symm⟩
  have := Fintype.ofFinite (BoundarySide side₀)
  have := (IdealTriangulation.ofSide side₀ hsurj hs₀.out).t2Space
  induction m using Nat.strong_induction_on generalizing n c with
  | _ m ih =>
  -- the numbering of the ends and the pattern
  obtain ⟨num, e, hside, hheight⟩ := exists_numbering h
  have hcard : Nat.card (Σ b : BoundarySide side₀, Fin (num b)) = 2 * m := by
    rw [← Nat.card_congr e, Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card,
      Fintype.card_bool, mul_comm]
  have hev : Even (Nat.card (Σ b : BoundarySide side₀, Fin (num b))) := ⟨m, by omega⟩
  set P : ClosurePattern side₀ := ofNum num hev with hP
  have := Fintype.ofFinite P.Ear
  have := (P.triangulation hsurj).t2Space
  have := (P.triangulation hsurj).secondCountableTopology
  have := (P.cutTriangulation hsurj).t2Space
  obtain ⟨r₀, hincl⟩ := P.exists_isSummand_cutIncl
  choose rE hear using P.exists_isSummand_earMap
  obtain ⟨U, Wt, ha, hb, hc, hd, he⟩ :=
    P.exists_closure_tangle (P.isWallCut hsurj) hincl hear h e hside hheight
  -- the closed-up tangle is a combination of the closed family
  have hUmem : StatedSkein.mk (orientation (side := P.side)) R w⁻¹ U ∈ Submodule.span R
      (Set.range fun c => StatedSkein.mk (orientation (side := P.side)) R w⁻¹ (x P c)) := by
    rw [hspan P]
    trivial
  obtain ⟨coef, hcoef⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hUmem
  -- the cut map along the wall, and the bound on the fans
  obtain ⟨θ, hθ, -⟩ :=
    (P.isWallCut hsurj).existsUnique_linearMap_finsum_lifts (R := R) (r := w⁻¹)
  have := Fintype.ofFinite P.Face
  obtain ⟨ρ', hρ'⟩ := exists_isTriangularDecomposition_of_isSmooth R w⁻¹
    ModelTriangle.isSmooth_triangulation.{u}
    (IdealTriangulation.isSmooth_ofSide (side := P.side) (P.side_surjective hsurj))
  have hνinj : Function.Injective fun (i : ι P) (e : P.Label) => (k P i e, 0) :=
    fun i i' hii' => hk P (funext fun e => (Prod.ext_iff.1 (congrFun hii' e)).1)
  have hle : ∀ i, coef i ≠ 0 → ∀ y e, k P i (P.side (Sum.inr y) e) ≤ P.earNum y e := by
    intro i hi y e
    have h1 := P.tot_le_of_endCount_boundaryPart_eq hsurj hρ' (hχ' P) (x P)
      (fun i e => (k P i e, 0)) hνinj (hplus P) coef Wt hear P.earNum (fun κ y e => hb κ y e)
      (fun θ' hθ' => by rw [hcoef]; exact he w⁻¹ θ' hθ') hi y e
    simpa using h1
  -- the reopening map
  obtain ⟨ψ, hψ⟩ := exists_isCornerArcPresentation.{u} R w⁻¹
  set s : P.End → ℤˣ := fun y => σ (e.symm y).1 (e.symm y).2 with hs
  obtain ⟨Λ, hΛ⟩ := P.exists_earForms R w⁻¹ ψ s
  obtain ⟨Cm, hC⟩ := StatedSkein.exists_linearMap_smul_boundaryPart
    (orientation (side := P.cutSide)) (orientation (side := side₀))
    ModelTriangle.orientation.{u} R w⁻¹ hincl hear P.mem_range_cutIncl_or
    P.disjoint_range_cutIncl_earMap (fun y y' hyy' => P.disjoint_range_earMap hyy') Λ
  have hCθ : Cm (θ (StatedSkein.mk _ R w⁻¹ U)) =
      StatedSkein.mk _ R w⁻¹ ((Wt (P.stateOf s)).boundaryPart hincl) :=
    P.contract_cut_eq_mk hC s (fun κ => hΛ κ (fun y => (Wt κ).boundaryPart (hear y))
      (fun y => hc w⁻¹ ψ hψ κ y) (fun b => hd κ b)) (he w⁻¹ θ hθ)
  have hT : (Wt (P.stateOf s)).boundaryPart hincl = StatedTangle.ofParam h σ := by
    rw [ha]
    congr 1
    funext j ε
    change σ (e.symm (e (j, ε))).1 (e.symm (e (j, ε))).2 = σ j ε
    rw [e.symm_apply_apply]
  rw [hT] at hCθ
  -- the tangle is a combination of the reopened tangles of the closed family
  have hsum : StatedSkein.mk _ R w⁻¹ (StatedTangle.ofParam h σ) =
      coef.sum fun i a => a • Cm (θ (StatedSkein.mk _ R w⁻¹ (x P i))) := by
    rw [← hCθ, ← hcoef, map_finsuppSum, map_finsuppSum]
    simp only [map_smul]
  rw [hsum]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
  have hi' : coef i ≠ 0 := Finsupp.mem_support_iff.1 hi
  refine Submodule.span_le.2 ?_ (hincl.apply_apply_mk_mem_span_preimage P.proj_cutIncl hθ
    (fun T => ⟨_, hC T⟩)
    (P.isWallTransverse_of_isJointlyVerticallyTransverse hsurj (hplus P i).1))
  rintro _ ⟨X, hX, rfl⟩
  obtain ⟨nX, mX, cX, aX, σX, hpX, hBX, heX⟩ := X.2
  obtain rfl : X = StatedTangle.ofParam hpX σX := Subtype.ext (Prod.ext hBX heX)
  -- the numbers of ends
  have hnum : ∑ b, P.num b = 2 * m := by
    rw [← sum_paramEndCount_sideSet h]
    exact Finset.sum_congr rfl fun b _ => (paramEndCount_sideSet e hside b).symm
  have hendX : (StatedTangle.ofParam hpX σX).endCount univ = 2 * mX :=
    StatedTangle.endCount_ofParam_univ hpX σX
  rcases P.isClosed_or_endCount_lt hsurj (hχ' P) (hplus P i) (hle i hi') hX with hcl | hlt
  · -- the edge numbers of a closure: sort the states
    have hmle : mX ≤ m := by
      have h1 : (StatedTangle.ofParam hpX σX).endCount univ ≤ ∑ b, P.num b := by
        rw [← sum_endCount_sideSet]
        exact Finset.sum_le_sum fun b _ =>
          (P.endCount_sideSet_le hsurj (hχ' P) (hplus P i) (hle i hi') hX b).2
      omega
    refine P.mk_ofParam_mem_of_sorted hsurj w⁻¹ _ (C := C P i) (g := g P i)
      (fun b => hmono P i _) hpX ?_ ?_ ?_ σX
    · rw [← hbands P i]
      exact hX
    · intro n₃ m₃ c₃ a₃ h₃ σ₃ hm
      exact ih m₃ (by omega) h₃ σ₃
    · intro σ' hsorted
      obtain ⟨ν, hν⟩ := IsMember.of_sorted hχ hev i (hχ' P) (hplus P i) hcl
        (X := StatedTangle.ofParam hpX σ') hX hsorted
      exact Submodule.subset_span ⟨_, ν, hν, rfl⟩
  · -- fewer ends: the induction hypothesis
    exact ih mX (by omega) hpX σX

/-- **The members of an expansion on the boundary edges.**  Let the types `k P` of a family of
stated tangles `x P c` of the closures determine `c`.  If the class of a stated tangle `T` of
the glued space is a linear combination of classes of members of the family which comes from
the `x P c`, then it is a linear combination of classes of members `X` with, on every boundary
edge, the state sum of `T` and at most as many ends as `T`: the state sums on the boundary
edges grade the stated skein module, and the triangular decomposition bounds the numbers of
the ends of the plus normal tangles of an expansion. -/
theorem mk_mem_span_isMember_of_mem_span {hsurj : ∀ e, ∃ f k, side₀ f k = e}
    {χ : F → ModelTriangle.{u} → IdealRealization side₀}
    (hχ : (IdealTriangulation.ofSide side₀ hsurj hs₀.out).IsFaceMapFamily
      ModelTriangle.triangulation.{u} χ) {ι : ClosurePattern side₀ → Type w}
    {x : ∀ P : ClosurePattern side₀, ι P →
      StatedSurfaceTangle (𝓡∂ 2) (IdealRealization P.side)}
    {k : ∀ P : ClosurePattern side₀, ι P → P.Label → ℕ} (hk : ∀ P, Function.Injective (k P))
    {R : Type*} [CommRing R] {r : Rˣ}
    {T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side₀)}
    (hT : StatedSkein.mk orientation R r T ∈ Submodule.span R
      {z | ∃ (X : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side₀)) (ν : E → ℕ × ℕ),
        IsMember hsurj χ x k X ν ∧ StatedSkein.mk orientation R r X = z}) :
    StatedSkein.mk orientation R r T ∈ Submodule.span R
      {z | ∃ (X : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side₀)) (ν : E → ℕ × ℕ),
        IsMember hsurj χ x k X ν ∧
          (∀ e, (IdealTriangulation.ofSide side₀ hsurj hs₀.out).IsBoundaryEdge e →
            X.endCount ((IdealTriangulation.ofSide side₀ hsurj hs₀.out).edgeSet e) ≤
                T.endCount ((IdealTriangulation.ofSide side₀ hsurj hs₀.out).edgeSet e) ∧
              X.stateSum ((IdealTriangulation.ofSide side₀ hsurj hs₀.out).edgeSet e) =
                T.stateSum ((IdealTriangulation.ofSide side₀ hsurj hs₀.out).edgeSet e)) ∧
            StatedSkein.mk orientation R r X = z} := by
  classical
  obtain ⟨w, rfl⟩ : ∃ w : Rˣ, r = w⁻¹ := ⟨r⁻¹, (inv_inv r).symm⟩
  have := Fintype.ofFinite F
  have := (IdealTriangulation.ofSide side₀ hsurj hs₀.out).t2Space
  -- the part of the degree of the tangle, for the state sums on the boundary edges, of its
  -- combination of members
  have hD : ∀ i : {e : E // (IdealTriangulation.ofSide side₀ hsurj hs₀.out).IsBoundaryEdge e},
      ∀ z ∈ (𝓡∂ 2).boundary (IdealRealization side₀),
        z ∈ (IdealTriangulation.ofSide side₀ hsurj hs₀.out).edgeSet i.1 →
        connectedComponentIn ((𝓡∂ 2).boundary (IdealRealization side₀)) z ⊆
          (IdealTriangulation.ofSide side₀ hsurj hs₀.out).edgeSet i.1 := fun i z hz hzi =>
    (IdealTriangulation.ofSide side₀ hsurj hs₀.out).connectedComponentIn_boundary_subset_edgeSet
      i.1 hz hzi
  have h1 := Submodule.apply_mem_span_image_of_mem_span
    (StatedSkein.stateSumPart orientation R w⁻¹
      (fun i : {e : E // (IdealTriangulation.ofSide side₀ hsurj hs₀.out).IsBoundaryEdge e} =>
        (IdealTriangulation.ofSide side₀ hsurj hs₀.out).edgeSet i.1) hD
      (StatedTangle.stateDegree
        (fun i : {e : E // (IdealTriangulation.ofSide side₀ hsurj hs₀.out).IsBoundaryEdge e} =>
          (IdealTriangulation.ofSide side₀ hsurj hs₀.out).edgeSet i.1) T)) hT
  rw [StatedSkein.stateSumPart_mk_self] at h1
  have h2 : StatedSkein.mk orientation R w⁻¹ T ∈ Submodule.span R
      (Set.range fun p : {p : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side₀) ×
          (E → ℕ × ℕ) // IsMember hsurj χ x k p.1 p.2 ∧
            ∀ e, (IdealTriangulation.ofSide side₀ hsurj hs₀.out).IsBoundaryEdge e →
              p.1.stateSum ((IdealTriangulation.ofSide side₀ hsurj hs₀.out).edgeSet e) =
                T.stateSum ((IdealTriangulation.ofSide side₀ hsurj hs₀.out).edgeSet e)} =>
        StatedSkein.mk orientation R w⁻¹ p.1.1) := by
    refine Submodule.span_le.2 ?_ h1
    rintro _ ⟨_, ⟨X, ν, hX, rfl⟩, rfl⟩
    rw [StatedSkein.stateSumPart_mk]
    split_ifs with hd
    · exact Submodule.subset_span ⟨⟨(X, ν), hX, fun e he => congrFun hd ⟨e, he⟩⟩, rfl⟩
    · exact zero_mem _
  obtain ⟨coef, hcoef⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h2
  -- the triangular decomposition bounds the numbers of the ends of the members which occur
  obtain ⟨ρ, hρ⟩ := exists_isTriangularDecomposition_of_isSmooth R w⁻¹
    ModelTriangle.isSmooth_triangulation.{u}
    (IdealTriangulation.isSmooth_ofSide (side := side₀) hsurj)
  have hpn : ∀ p : {p : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side₀) ×
      (E → ℕ × ℕ) // IsMember hsurj χ x k p.1 p.2 ∧
        ∀ e, (IdealTriangulation.ofSide side₀ hsurj hs₀.out).IsBoundaryEdge e →
          p.1.stateSum ((IdealTriangulation.ofSide side₀ hsurj hs₀.out).edgeSet e) =
            T.stateSum ((IdealTriangulation.ofSide side₀ hsurj hs₀.out).edgeSet e)},
      IsPlusNormal (IdealTriangulation.ofSide side₀ hsurj hs₀.out) χ p.1.1 p.1.2 := fun p => by
    obtain ⟨num, hev, c, -, -, -, hpn, -⟩ := p.2.1
    exact hpn
  have hinj : Function.Injective fun p : {p : StatedSurfaceTangle (𝓡∂ 2)
      (IdealRealization side₀) × (E → ℕ × ℕ) // IsMember hsurj χ x k p.1 p.2 ∧
        ∀ e, (IdealTriangulation.ofSide side₀ hsurj hs₀.out).IsBoundaryEdge e →
          p.1.stateSum ((IdealTriangulation.ofSide side₀ hsurj hs₀.out).edgeSet e) =
            T.stateSum ((IdealTriangulation.ofSide side₀ hsurj hs₀.out).edgeSet e)} =>
      p.1.2 := by
    rintro ⟨⟨X, ν⟩, hX⟩ ⟨⟨X', ν'⟩, hX'⟩ h
    obtain rfl : ν = ν' := h
    obtain rfl : X = X' := IsMember.eq hχ hk hX.1 hX'.1
    rfl
  rw [← hcoef]
  refine Submodule.sum_mem _ fun p hp' => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨p.1.1, p.1.2, p.2.1, fun e he => ⟨?_, p.2.2 e he⟩, rfl⟩)
  rw [(hpn p).endCount_edgeSet hχ (X := p.1.1) rfl he]
  exact hρ.tot_le_endCount_of_sum_eq_mk hχ _ _ hinj hpn coef T hcoef
    (Finsupp.mem_support_iff.1 hp') he

/-- **The plus normal tangles of a closure.**  The closure has plus normal stated tangles
`x c`, standing within height `1` of functions `g c` over sets `C c` in normal position with
the numbers `k c`, which determine `c`, such that their classes span the stated skein module. -/
theorem exists_normal_family (P : ClosurePattern side₀) (hsurj : ∀ e, ∃ f k, side₀ f k = e)
    {χ' : P.Face → ModelTriangle.{u} → IdealRealization P.side}
    (hχ' : (P.triangulation hsurj).IsFaceMapFamily ModelTriangle.triangulation.{u} χ')
    (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ (ι : Type u) (x : ι → StatedSurfaceTangle (𝓡∂ 2) (IdealRealization P.side))
      (k : ι → P.Label → ℕ) (C : ι → Set (IdealRealization P.side))
      (g : ι → IdealRealization P.side → ℝ),
      Function.Injective k ∧
      (∀ c, (P.triangulation hsurj).IsNormalCurve (C c) fun e => (k c e : ℤ)) ∧
      (∀ c, (x c).1.1 = {p | p.1 ∈ C c ∧ |p.2 - g c p.1| ≤ 1}) ∧
      (∀ c e, ∀ p ∈ C c ∩ (P.triangulation hsurj).edgeSet e,
        ∀ q ∈ C c ∩ (P.triangulation hsurj).edgeSet e,
          P.sidePos hsurj e p < P.sidePos hsurj e q → g c p + 2 < g c q) ∧
      (∀ c, IsPlusNormal (P.triangulation hsurj) χ' (x c) fun e => (k c e, 0)) ∧
      Submodule.span R (Set.range fun c =>
        StatedSkein.mk (orientation (side := P.side)) R r (x c)) = ⊤ := by
  have := (P.triangulation hsurj).t2Space
  have : BoundarylessManifold (𝓡∂ 2) (IdealRealization P.side) :=
    ModelWithCorners.Boundaryless.iff_boundary_eq_empty.1 P.boundary_eq_empty
  have := Fintype.ofFinite P.Face
  obtain ⟨x, k, C, g, hk, hC, hbands, hmono, hplus, hspan⟩ :=
    exists_isPlusNormal_span_eq_top
      (IdealTriangulation.isSmooth_ofSide (side := P.side) (P.side_surjective hsurj))
      hχ' R r (P.sidePos hsurj) (P.injOn_sidePos hsurj)
  exact ⟨_, x, k, C, g, hk, fun c => (hC c).2, hbands, hmono, hplus, hspan⟩

/-- **The family of the members.**  There are plus normal stated tangles `x P c` of the
closures of the glued space of a labelling, with edge numbers `k P c` which determine `c`, such
that the class of every stated tangle `T` of the glued space is a linear combination of classes
of members `X` of the family which comes from the `x P c` with, on every boundary edge, at most
as many ends as `T` and the state sum of `T`. -/
theorem exists_forall_mk_mem_span_isMember (hsurj : ∀ e, ∃ f k, side₀ f k = e)
    {χ : F → ModelTriangle.{u} → IdealRealization side₀}
    (hχ : (IdealTriangulation.ofSide side₀ hsurj hs₀.out).IsFaceMapFamily
      ModelTriangle.triangulation.{u} χ) (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ (ι : ClosurePattern side₀ → Type u)
      (x : ∀ P : ClosurePattern side₀, ι P →
        StatedSurfaceTangle (𝓡∂ 2) (IdealRealization P.side))
      (k : ∀ P : ClosurePattern side₀, ι P → P.Label → ℕ),
      (∀ P, Function.Injective (k P)) ∧
      ∀ T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side₀),
        StatedSkein.mk orientation R r T ∈ Submodule.span R
          {z | ∃ (X : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side₀)) (ν : E → ℕ × ℕ),
            IsMember hsurj χ x k X ν ∧
              (∀ e, (IdealTriangulation.ofSide side₀ hsurj hs₀.out).IsBoundaryEdge e →
                X.endCount ((IdealTriangulation.ofSide side₀ hsurj hs₀.out).edgeSet e) ≤
                    T.endCount ((IdealTriangulation.ofSide side₀ hsurj hs₀.out).edgeSet e) ∧
                  X.stateSum ((IdealTriangulation.ofSide side₀ hsurj hs₀.out).edgeSet e) =
                    T.stateSum ((IdealTriangulation.ofSide side₀ hsurj hs₀.out).edgeSet e)) ∧
                StatedSkein.mk orientation R r X = z} := by
  classical
  have := (IdealTriangulation.ofSide side₀ hsurj hs₀.out).t2Space
  obtain ⟨χ', hχ'⟩ : ∃ χ' : ∀ P : ClosurePattern side₀,
      P.Face → ModelTriangle.{u} → IdealRealization P.side,
      ∀ P : ClosurePattern side₀, (P.triangulation hsurj).IsFaceMapFamily
        ModelTriangle.triangulation.{u} (χ' P) :=
    ⟨_, fun P : ClosurePattern side₀ => IdealTriangulation.isFaceMapFamily_ofSide.{u}
      (P.side_surjective hsurj) (P.sideLeTwo_side hs₀.out)⟩
  choose ι x k C g hk _hC hbands hmono hplus hspan using fun P : ClosurePattern side₀ =>
    P.exists_normal_family hsurj (hχ' P) R r
  refine ⟨ι, x, k, hk, fun T => mk_mem_span_isMember_of_mem_span hχ hk ?_⟩
  obtain ⟨n, m, c, a, σ, hp, hB, he⟩ := T.2
  obtain rfl : T = StatedTangle.ofParam hp σ := Subtype.ext (Prod.ext hB he)
  exact mk_ofParam_mem_span_isMember hsurj r hχ hχ' hk hbands hmono hplus hspan hp σ

/-- **The family of the members, read on the boundary sides.**  There are plus normal stated
tangles `x P c` of the closures of the glued space of a labelling, with edge numbers `k P c`
which determine `c`, such that the class of every stated tangle `T` of the glued space is a
linear combination of classes of members `X` of the family which comes from the `x P c` with,
on every boundary side, at most as many ends as `T` and the state sum of `T`. -/
theorem exists_forall_mk_mem_span_isMember_sideSet (hsurj : ∀ e, ∃ f k, side₀ f k = e)
    {χ : F → ModelTriangle.{u} → IdealRealization side₀}
    (hχ : (IdealTriangulation.ofSide side₀ hsurj hs₀.out).IsFaceMapFamily
      ModelTriangle.triangulation.{u} χ) (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ (ι : ClosurePattern side₀ → Type u)
      (x : ∀ P : ClosurePattern side₀, ι P →
        StatedSurfaceTangle (𝓡∂ 2) (IdealRealization P.side))
      (k : ∀ P : ClosurePattern side₀, ι P → P.Label → ℕ),
      (∀ P, Function.Injective (k P)) ∧
      ∀ T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side₀),
        StatedSkein.mk orientation R r T ∈ Submodule.span R
          {z | ∃ (X : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side₀)) (ν : E → ℕ × ℕ),
            IsMember hsurj χ x k X ν ∧
              (∀ b : BoundarySide side₀, X.endCount (sideSet b) ≤ T.endCount (sideSet b) ∧
                X.stateSum (sideSet b) = T.stateSum (sideSet b)) ∧
                StatedSkein.mk orientation R r X = z} := by
  obtain ⟨ι, x, k, hk, h⟩ := exists_forall_mk_mem_span_isMember hsurj hχ R r
  refine ⟨ι, x, k, hk, fun T => Submodule.span_mono ?_ (h T)⟩
  rintro _ ⟨X, ν, hX, hb, rfl⟩
  refine ⟨X, ν, hX, fun b => ?_, rfl⟩
  rw [← edgeSet_ofSide_side hsurj b]
  exact hb _ (isBoundaryEdge_ofSide_side hsurj b)

end ClosurePattern

end Surface

namespace Skein

open Surface Surface.IdealRealization Surface.ClosurePattern

/-- **The triangular decomposition of a glued space of ideal triangles is injective.**  Let `ρ₀`
be the triangular decomposition of the stated skein algebra of the glued space of a labelling of
the sides of finitely many ideal triangles, for its triangulation by its triangles, read on the
model triangle.  Then `ρ₀` is injective: the members of the family which comes from the plus
normal tangles of the normal multicurves of the closures are plus normal of pairwise different
types, and their classes span the stated skein module. -/
theorem IsTriangularDecomposition.injective_ofSide {ι : Type u} [Finite ι] {E : Type t}
    {side : ι → Fin 3 → E} [hs : Fact (SideLeTwo side)] {hsurj : ∀ e, ∃ i k, side i k = e}
    {R : Type*} [CommRing R] {r : Rˣ}
    {ρ₀ : StatedSkein (IdealRealization.orientation (side := side)) R r →ₐ[R]
      ⨂[R] _ : ι, StatedSkein ModelTriangle.orientation.{u} R r}
    (hρ₀ : IsTriangularDecomposition (IdealTriangulation.ofSide side hsurj hs.out)
      ModelTriangle.triangulation.{u} ρ₀) : Function.Injective ρ₀ := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨w, rfl⟩ : ∃ w : Rˣ, r = w⁻¹ := ⟨r⁻¹, (inv_inv r).symm⟩
  have hχ := IdealTriangulation.isFaceMapFamily_ofSide.{u} hsurj hs.out
  obtain ⟨ι', x, k, hk, hmem⟩ := exists_forall_mk_mem_span_isMember hsurj hχ R w⁻¹
  -- the members of the family
  refine hρ₀.injective_of_span_isPlusNormal hχ
    (ι := {p : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side) × (E → ℕ × ℕ) //
      IsMember hsurj _ x k p.1 p.2})
    (fun p => p.1.1) (fun p => p.1.2)
    (fun p p' h => by
      have h' : p.1.2 = p'.1.2 := h
      exact Subtype.ext (Prod.ext (IsMember.eq hχ hk p.2 (h'.symm ▸ p'.2)) h'))
    (fun p => by
      obtain ⟨num, hev, c, -, -, -, hpn, -⟩ := p.2
      exact hpn) ?_
  rw [eq_top_iff, ← StatedSkein.span_range_mk orientation R w⁻¹]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨T, rfl⟩
  refine Submodule.span_mono ?_ (hmem T)
  rintro _ ⟨X, ν, hX, -, rfl⟩
  exact ⟨⟨(X, ν), hX⟩, rfl⟩

end Skein
