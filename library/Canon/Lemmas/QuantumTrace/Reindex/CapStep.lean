/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Reindex.ArcInduction
import Canon.Lemmas.QuantumTrace.Reindex.CapDatum
import Canon.Lemmas.QuantumTrace.Reindex.CapReduction
import Canon.Lemmas.QuantumTrace.Reindex.EnlargeDatum
import Canon.Lemmas.QuantumTrace.Reindex.EnlargeTriangle
import Canon.Lemmas.QuantumTrace.Reindex.TriangleReparam

/-!
# The cap step

Let `lam` be a flat and `lam'` a smooth ideal triangulation of an oriented surface, which are
face-homotopic, and let a tangle with arcs have two ends over two different boundary edges of
`lam`.  A triangle is glued to each of the two edges, and the sides `1` of the two new
triangles are glued to each other; the two triangulations extend to the resulting surface, the
first one flat and the second one smooth, and remain face-homotopic.  The cap reduction
`Skein.IsQuantumTrace.relabelDefect_eq_zero_of_cap` then derives the relabelling relation for
the given tangle from the relabelling relation for the tangles of the capped surface with one
arc fewer.

## Main statements

* `Skein.IsQuantumTrace.relabelDefect_reparamTriangulation`: a quantum trace does not see a
  smooth re-parametrisation of the model triangle.
* `Skein.IsQuantumTrace.relabelsArcs_succ_of_cap`: the cap step of
  `Skein.IsQuantumTrace.relabelsArcs_of_steps`.
-/

open scoped Manifold ContDiff
open Set MulOpposite Function

noncomputable section

universe u v t

namespace Skein

namespace IsQuantumTrace

open Surface Surface.IdealTriangulation

variable {R : Type*} [CommRing R] {w : Rˣ}
  {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))}

/-- **A quantum trace does not see a smooth re-parametrisation of the model triangle.**  For a
smooth re-parametrisation `β` of the triangle which maps every side onto itself, the relabelling
defect of the model triangle and of the model triangle parametrised through `β`, for the
identity of the face and of the edges and no rotation, vanishes at every stated tangle. -/
theorem relabelDefect_reparamTriangulation (hTr : IsQuantumTrace w Tr)
    {β : idealTriangle ≃ₜ idealTriangle} (hβs : IsTriangleReparam β)
    (hβside : ∀ (i : Fin 3) (x : idealTriangle),
      (x : Fin 3 → ℝ) i = 0 ↔ ((β x : idealTriangle) : Fin 3 → ℝ) i = 0)
    (hside : ∀ f k, (ModelTriangle.reparamTriangulation.{u, v, t} β).side (Equiv.refl _ f)
      (k + (fun _ => (0 : Fin 3)) f) =
        Equiv.refl _ (ModelTriangle.triangulationULift.{u, v, t}.side f k))
    (L : StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}) :
    relabelDefect Tr ModelTriangle.isSmooth_triangulationULift.{u, v, t}
      (ModelTriangle.isSmooth_reparamTriangulation.{u, v, t} hβs) (Equiv.refl _) (Equiv.refl _)
      (fun _ => 0) hside L = 0 :=
  hTr.relabelDefect_eq_zero_of_faceMap_eq_comp _ _ (b := ModelTriangle.reparam β)
    (c := (ModelTriangle.reparam β).symm) (ModelTriangle.reparam β).symm_apply_apply
    (ModelTriangle.reparam β).apply_symm_apply (ModelTriangle.contMDiff_reparam hβs)
    (ModelTriangle.contMDiff_reparam_symm hβs) (ModelTriangle.preserves_reparam hβs)
    (ModelTriangle.preserves_reparam_symm hβs) (fun _ => ⟨β, fun _ => rfl, hβside⟩)
    (fun _ _ => rfl) hside L

/-- **The cap step.**  If a quantum trace relabels the tangles with `m` arcs, then it relabels
the tangles with `m + 1` arcs that have two ends over two different boundary edges of the first
triangulation. -/
theorem relabelsArcs_succ_of_cap (hTr : IsQuantumTrace w Tr) (m : ℕ)
    (ih : RelabelsArcs Tr m fun _ _ => True) :
    RelabelsArcs Tr (m + 1) fun lam a =>
      ∃ (q₁ q₂ : Fin (m + 1) × Bool) (e₁ e₂ : _), e₁ ≠ e₂ ∧ lam.IsBoundaryEdge e₁ ∧
        lam.IsBoundaryEdge e₂ ∧ (a q₁.1 (endParam q₁.2, 0)).1 ∈ lam.edgeSet e₁ ∧
        (a q₂.1 (endParam q₂.2, 0)).1 ∈ lam.edgeSet e₂ := by
  intro S _ _ _ o F F' E E' _ _ lam lam' h h' σ τ r hside hflat hhom n c a hp hP st
  obtain ⟨q₁, q₂, e₁, e₂, hne, he₁, he₂, hq₁, hq₂⟩ := hP
  obtain ⟨f₁, k₁, rfl⟩ := lam.side_surjective e₁
  obtain ⟨f₂, k₂, rfl⟩ := lam.side_surjective e₂
  -- the first triangle
  have : Fact (SideLeTwo (lam.addTriangleSide (lam.side f₁ k₁))) :=
    ⟨sideLeTwo_addTriangleSide _ he₁⟩
  obtain ⟨hb₁', β₁, hβ₁, hβ₁s, hβ₁side, hβ₁fix, hT₁', hhom₁⟩ :=
    hhom.exists_enlarge σ hside h hflat h' he₁
  set lam₁ := addTriangle (lam.side f₁ k₁) he₁ with hlam₁
  set lam₁' := IdealTriangulation.enlarge lam lam' β₁ he₁ hb₁' hβ₁ with hlam₁'
  have hT₁ : lam₁.IsSmooth (𝓡∂ 2) IdealRealization.orientation := isSmooth_addTriangle _ he₁
  have hflat₁ : lam₁.IsFlat IdealRealization.orientation := isFlat_addTriangle _ he₁
  have hside₁ : ∀ f k, lam₁'.side (Equiv.optionCongr τ f) (k + f.elim 0 r) =
      Equiv.sumCongr σ (Equiv.refl Bool) (lam₁.side f k) :=
    enlarge_side_optionCongr he₁ hb₁' hβ₁ σ τ r (hside f₁ k₁).symm hside
  -- the second triangle
  have hb₂ : lam₁.IsBoundaryEdge (lam₁.side (some f₂) k₂) :=
    isBoundaryEdge_addTriangle_side_some he₁ he₂ hne.symm
  have : Fact (SideLeTwo (lam₁.addTriangleSide (lam₁.side (some f₂) k₂))) :=
    ⟨sideLeTwo_addTriangleSide _ hb₂⟩
  have hhom₁' : lam₁.IsFaceHomotopic lam₁' (Equiv.optionCongr τ) fun f => f.elim 0 r := hhom₁
  obtain ⟨hb₂', β₂, hβ₂, hβ₂s, hβ₂side, hβ₂fix, hT₂', hhom₂⟩ :=
    hhom₁'.exists_enlarge (Equiv.sumCongr σ (Equiv.refl Bool)) hside₁ hT₁ hflat₁ hT₁' hb₂
  set lam₂ := addTriangle (lam₁.side (some f₂) k₂) hb₂ with hlam₂
  set lam₂' := IdealTriangulation.enlarge lam₁ lam₁' β₂ hb₂ hb₂' hβ₂ with hlam₂'
  have hT₂ : lam₂.IsSmooth (𝓡∂ 2) IdealRealization.orientation := isSmooth_addTriangle _ hb₂
  have hflat₂ : lam₂.IsFlat IdealRealization.orientation := isFlat_addTriangle _ hb₂
  have hside₂ : ∀ f k, lam₂'.side (Equiv.optionCongr (Equiv.optionCongr τ) f)
      (k + f.elim 0 fun f => f.elim 0 r) =
      Equiv.sumCongr (Equiv.sumCongr σ (Equiv.refl Bool)) (Equiv.refl Bool) (lam₂.side f k) :=
    enlarge_side_optionCongr hb₂ hb₂' hβ₂ _ _ _ (hside₁ (some f₂) k₂).symm hside₁
  -- the cap
  obtain ⟨hneC, hneC', h₁, h₂, h₁', h₂', hp₁, hp₂, hhomC⟩ :=
    exists_isFaceHomotopic_capGlued_enlarge_enlarge hhom he₁ hb₁' hβ₁ hβ₁side hβ₁fix hb₂ hb₂'
      hβ₂ hβ₂side hβ₂fix (addTriangle_side_some_ne_side_none_one he₁ f₂ k₂).symm
      (enlarge_side_some_ne_side_none_one he₁ hb₁' hβ₁ _ _).symm
  have : Fact (SideLeTwo (lam₂.shrinkGluedSide hneC)) :=
    ⟨lam₂.sideLeTwo_shrinkGluedSide hneC h₁ h₂⟩
  set lamC := lam₂.shrinkGlued hneC h₁ h₂ with hlamC
  set lamC' := capGlued lam₂ lam₂' hneC hneC' h₁ h₂ h₁' h₂' hp₁ hp₂ with hlamC'
  have hTC : lamC.IsSmooth (𝓡∂ 2) IdealRealization.orientation :=
    isSmooth_shrinkGlued hneC h₁ h₂
  have hflatC : lamC.IsFlat IdealRealization.orientation := isFlat_shrinkGlued hneC h₁ h₂
  have hTC' : lamC'.IsSmooth (𝓡∂ 2) IdealRealization.orientation :=
    isSmooth_capGlued hneC hneC' h₁ h₂ h₁' h₂' hp₁ hp₂ hflat₂ hT₂'
  have hσ₁ : Equiv.sumCongr (Equiv.sumCongr σ (Equiv.refl Bool)) (Equiv.refl Bool)
      (lam₂.side (some none) 1) = lam₂'.side (some none) 1 := by
    rw [hlam₂, hlam₂', addTriangle_side_some, enlarge_side_some]
    rfl
  have hσ₂ : Equiv.sumCongr (Equiv.sumCongr σ (Equiv.refl Bool)) (Equiv.refl Bool)
      (lam₂.side none 1) = lam₂'.side none 1 := rfl
  have hsideC : ∀ f k, lamC'.side (Equiv.optionCongr (Equiv.optionCongr τ) f)
      (k + f.elim 0 fun f => f.elim 0 r) = glueEdgeEquiv _ hσ₂ (lamC.side f k) :=
    capGlued_side_add hneC hneC' h₁ h₂ h₁' h₂' hp₁ hp₂ _ _ _ hσ₁ hσ₂ hside₂
  have hhomC' : lamC.IsFaceHomotopic lamC' (Equiv.optionCongr (Equiv.optionCongr τ))
      fun f => f.elim 0 fun f => f.elim 0 r := hhomC
  -- the identity relabelling of the triangles
  have hsT : ∀ β : idealTriangle ≃ₜ idealTriangle, ∀ f k,
      (ModelTriangle.reparamTriangulation.{u, v, t} β).side (Equiv.refl _ f)
        (k + (fun _ => (0 : Fin 3)) f) =
      Equiv.refl _ (ModelTriangle.triangulationULift.{u, v, t}.side f k) := fun β f k => by
    rw [Equiv.refl_apply, Equiv.refl_apply, add_zero]
    rfl
  exact relabelDefect_eq_zero_of_cap hTr h h' σ τ r hside
    -- the first triangle
    ModelTriangle.isSmooth_triangulationULift.{u, v, t}
    (ModelTriangle.isSmooth_reparamTriangulation.{u, v, t} hβ₁s) (Equiv.refl _) (Equiv.refl _)
    (fun _ => 0) (hsT β₁) PUnit.unit (fun _ _ hkl => ULift.up_injective hkl)
    (hTr.relabelDefect_reparamTriangulation hβ₁s hβ₁side (hsT β₁))
    hT₁ hT₁' _ _ _ hside₁
    (addTriangleGluing (lam.side f₁ k₁) he₁) (enlargeTriangleGluing lam lam' β₁ he₁ hb₁' hβ₁)
    rfl rfl (hflat.contMDiff_addTriangleMap _) (hflat.preserves_addTriangleMap _)
    (contMDiff_newTriangleMap _) (preserves_newTriangleMap _) (fun _ => rfl)
    (by
      rintro ⟨k⟩
      fin_cases k
      · exact congrArg Sum.inl (hside f₁ k₁).symm
      · rfl
      · rfl)
    rfl
    -- the second triangle
    ModelTriangle.isSmooth_triangulationULift.{u, v, t}
    (ModelTriangle.isSmooth_reparamTriangulation.{u, v, t} hβ₂s) (Equiv.refl _) (Equiv.refl _)
    (fun _ => 0) (hsT β₂) PUnit.unit (fun _ _ hkl => ULift.up_injective hkl)
    (hTr.relabelDefect_reparamTriangulation hβ₂s hβ₂side (hsT β₂))
    hT₂ hT₂' _ _ _ hside₂
    (addTriangleGluing (lam₁.side (some f₂) k₂) hb₂)
    (enlargeTriangleGluing lam₁ lam₁' β₂ hb₂ hb₂' hβ₂)
    rfl rfl (hflat₁.contMDiff_addTriangleMap _) (hflat₁.preserves_addTriangleMap _)
    (contMDiff_newTriangleMap _) (preserves_newTriangleMap _) (fun _ => rfl)
    (by
      rintro ⟨k⟩
      fin_cases k
      · exact congrArg Sum.inl (hside₁ (some f₂) k₂).symm
      · rfl
      · rfl)
    rfl
    -- the two sides `1` glued to each other
    hTC hTC' _ _ _ hsideC (lam₂.shrinkGluedSelfGluing hneC h₁ h₂)
    (capGluedSelfGluing lam₂ lam₂' hneC hneC' h₁ h₂ h₁' h₂' hp₁ hp₂) rfl
    (hflat₂.contMDiff_shrinkGluedMap hneC) (hflat₂.preserves_shrinkGluedMap hneC)
    (fun a => glueEdgeEquiv_glueEdge _ hneC hneC' hσ₁ hσ₂ a)
    -- the edges
    (lam.side f₂ k₂) hne.symm (addTriangle_side_some _ he₁ f₂ k₂)
    (addTriangle_side_some _ hb₂ none 1) rfl
    -- the tangle
    hp st ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
    fun {n' m' c' a'} hpar' st' hm' => by
      obtain rfl : m' = m := Nat.succ_injective hm'
      exact ih _ _ _ _ _ _ lamC lamC' hTC hTC' _ _ _ hsideC hflatC hhomC' n' c' a' hpar' trivial
        st'

end IsQuantumTrace

end Skein
