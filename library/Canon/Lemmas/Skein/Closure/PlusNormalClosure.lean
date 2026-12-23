/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Closure.Cut
import Canon.Lemmas.Skein.Closure.PlusNormalCount
import Canon.Lemmas.Skein.Closure.PlusNormalCut

/-!
# The parts of a plus normal tangle of the closure

Let `P` be a closure pattern of a labelling `side₀` of the sides of finitely many ideal
triangles, with glued space `S`, and let `U` be a plus normal stated tangle
(`Skein.IsPlusNormal`) of the closure, a surface without boundary triangulated by the triangles
of `S` and of the fans.  Every stated tangle of `S` whose bands are the part of the bands of `U`
in `S`, whatever the states of its ends, is plus normal for the triangulation of `S` by its
triangles: its type has the same total numbers as that of `U` on the edges of `S`, and on a
boundary edge it is given by the state sum.

## Main statements

* `Surface.ClosurePattern.exists_isPlusNormal_of_eq_preimage_incl`: the part in the surface of
  a plus normal tangle of the closure is plus normal.
-/

universe u t

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace Surface

open IdealRealization

namespace ClosurePattern

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} (P : ClosurePattern side₀)
  [Finite F] [hs₀ : Fact (SideLeTwo side₀)]

/-- No edge of the closure is a boundary edge. -/
theorem not_isBoundaryEdge_triangulation (hsurj : ∀ e, ∃ f k, side₀ f k = e) (e : P.Label) :
    ¬ (P.triangulation hsurj).IsBoundaryEdge e := by
  obtain ⟨f, k, rfl⟩ := P.side_surjective hsurj e
  rintro ⟨p, -, huniq⟩
  exact P.not_isBoundarySide_side f k fun q hq => (huniq q hq).trans (huniq (f, k) rfl).symm

omit [Finite F] in
/-- The boundary points of the surface are its points which are boundary points of the cut
closure. -/
theorem preimage_cutIncl_boundary :
    P.cutIncl ⁻¹' (𝓡∂ 2).boundary (IdealRealization P.cutSide) =
      (𝓡∂ 2).boundary (IdealRealization side₀) := by
  ext z
  obtain ⟨f, x, rfl⟩ := exists_rep z
  rw [mem_preimage, cutIncl_mk, mk_mem_boundary_iff, mk_mem_boundary_iff]
  simp only [P.isBoundarySide_cutSide_inl_iff]

/-- **The part in the surface of a plus normal tangle of the closure is plus normal.**  Let `U`
be a plus normal stated tangle of type `ν` of the closure of the glued space `S` of a labelling,
and `X` a stated tangle of `S` whose bands are the preimage of the bands of `U`.  Then `X` is
plus normal, of a type `ν₁` with the total numbers of `ν` on the edges of `S`; on a boundary
edge the difference of the two numbers of `ν₁` is the state sum of `X`, and their sum is the
state sum of every stated tangle with the bands of `X` and all states `+`. -/
theorem exists_isPlusNormal_of_eq_preimage_incl (hsurj : ∀ e, ∃ f k, side₀ f k = e)
    {χ' : P.Face → ModelTriangle.{u} → IdealRealization P.side}
    (hχ' : (P.triangulation hsurj).IsFaceMapFamily ModelTriangle.triangulation.{u} χ')
    {χ : F → ModelTriangle.{u} → IdealRealization side₀}
    (hχ : (IdealTriangulation.ofSide side₀ hsurj hs₀.out).IsFaceMapFamily
      ModelTriangle.triangulation.{u} χ)
    {U : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization P.side)} {ν : P.Label → ℕ × ℕ}
    (hU : IsPlusNormal (P.triangulation hsurj) χ' U ν)
    {X : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side₀)}
    (hX : X.1.1 = Prod.map P.incl id ⁻¹' U.1.1) :
    ∃ ν₁ : E → ℕ × ℕ, IsPlusNormal (IdealTriangulation.ofSide side₀ hsurj hs₀.out) χ X ν₁ ∧
      (∀ e, (ν₁ e).1 + (ν₁ e).2 = (ν (Label.old e)).1 + (ν (Label.old e)).2) ∧
      (∀ e, (IdealTriangulation.ofSide side₀ hsurj hs₀.out).IsBoundaryEdge e →
        X.stateSum ((IdealTriangulation.ofSide side₀ hsurj hs₀.out).edgeSet e) =
          ((ν₁ e).1 : ℤ) - (ν₁ e).2) ∧
      ∀ X' : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side₀), X'.1.1 = X.1.1 →
        X'.1.2 (-1) = ∅ → ∀ e, (IdealTriangulation.ofSide side₀ hsurj hs₀.out).IsBoundaryEdge e →
        X'.stateSum ((IdealTriangulation.ofSide side₀ hsurj hs₀.out).edgeSet e) =
          ((ν₁ e).1 : ℤ) + (ν₁ e).2 := by
  have : T2Space (IdealRealization P.cutSide) := (P.cutTriangulation hsurj).t2Space
  obtain ⟨r₀, hr₀⟩ := P.exists_isSummand_cutIncl
  have hcomp : P.proj ∘ P.cutIncl = P.incl := funext P.proj_cutIncl
  have hW : ⋃ e ∈ {e : P.Label | ∃ y k, P.side (Sum.inr y) k = e},
      (P.triangulation hsurj).edgeSet e = P.wall := by
    rw [P.wall_eq_iUnion hsurj, biUnion_eq_iUnion]
    rfl
  -- the inclusion carries the faces of the surface to faces of the closure
  have hJ : ∀ f d, P.proj (P.cutIncl (χ f d)) = χ' (Sum.inl f) d := by
    intro f d
    obtain ⟨x, rfl⟩ := (IdealTriangulation.isHomeomorph_faceMap_unit
      ModelTriangle.triangulation.{u}).surjective d
    rw [P.proj_cutIncl, hχ f x, hχ' (Sum.inl f) x]
    rfl
  -- an inner edge of the surface is no side of a triangle of a fan
  have hint : ∀ e, ¬ (IdealTriangulation.ofSide side₀ hsurj hs₀.out).IsBoundaryEdge e →
      ¬ (P.triangulation hsurj).IsBoundaryEdge (Label.old e) ∧
        Label.old e ∉ {e : P.Label | ∃ y k, P.side (Sum.inr y) k = e} ∧
          ∀ e', (Label.old e' : P.Label) = Label.old e → e' = e := by
    intro e he
    refine ⟨P.not_isBoundaryEdge_triangulation hsurj _, ?_, fun e' h => Label.old.inj h⟩
    rintro ⟨y, k, hyk⟩
    rcases (P.side_eq_old_iff (p := (Sum.inr y, k))).1 hyk with ⟨f, k', h1, -⟩ | ⟨b, -, hb⟩
    · simp at h1
    · exact he ⟨b.1, hb, fun p hp => b.2 p (hp.trans hb.symm)⟩
  obtain ⟨ν₁, hν₁, htot, hsum⟩ := IsPlusNormal.of_isCutMap_comp hχ' hχ
    (P.isWallCut hsurj).isCutMap hr₀ P.preimage_cutIncl_boundary
    (fun e _ => P.not_isBoundaryEdge_triangulation hsurj e) hW (φ := Sum.inl) (ψ := Label.old)
    hJ (fun _ _ => rfl) hint hU (by rw [hcomp]; exact hX)
  exact ⟨ν₁, hν₁, htot, hsum, fun X' hX' hplus e he =>
    hν₁.stateSum_edgeSet_of_plus hχ hX' hplus he⟩

end ClosurePattern

end Surface
