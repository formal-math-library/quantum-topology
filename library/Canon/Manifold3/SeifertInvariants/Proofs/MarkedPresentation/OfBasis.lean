/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.FibreClass
import Canon.Lemmas.NormalSurfaces.SeifertClass.MarkedEnds
import Canon.Manifold3.SeifertInvariants.Proofs.DiscPart.Defs

/-!
# The group over the punctured base from a basis

A basis of the group of the base less the centres, in which the lassos of the chart are the cones
and a conjugate of the inverse word of the base, is carried by the section into the space over it.
When these loops and the fibre present that space as twisted free, so do the loops of the cones
and the fibre of the part over the disc.

## Main results

* `NormalSurfaces.SeifertClass.DiscPart.exists_twistedFree_of_basis`: the generators.
-/

open Set Manifold3 FundamentalGroup
open Canon.AxisPunctures (complement base lasso)
open scoped Manifold

universe u

namespace NormalSurfaces.SeifertClass

/-- An isomorphic copy of a twisted free group is twisted free. -/
theorem IsTwistedFree.map_mulEquiv {ε : Bool} {g r : ℕ} {E E' : Type*} [Group E] [Group E']
    {x : Option (Gen ε g r) → E} (h : IsTwistedFree x) (e : E ≃* E') :
    IsTwistedFree fun a => e (x a) where
  closure_eq := by
    have h1 := congrArg (Subgroup.map (e : E →* E')) h.closure_eq
    rw [MonoidHom.map_closure, ← range_comp, Subgroup.map_top_of_surjective _ e.surjective] at h1
    exact h1
  conj a := by rw [← map_inv, ← map_mul, ← map_mul, h.conj, map_zpow]
  exists_hom f hf := by
    obtain ⟨ψ, hψ⟩ := h.exists_hom f hf
    exact ⟨ψ.comp (e.symm : E' →* E), fun a => by simp [hψ]⟩

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M}
  {J : ℂ → Quotient S.fibres} {s : Quotient S.fibres → M}

/-- **The generators of the part over the disc from a basis of the punctured base.** -/
theorem DiscPart.exists_twistedFree_of_basis {r : ℕ} {α : Fin (r + 1) → ℕ}
    {β : Fin (r + 1) → ℤ} (D : DiscPart o S J s α β) {R : Set (Quotient S.fibres)}
    (sR : C(R, ↥(S.fibreMk ⁻¹' R)))
    (hsR : ∀ b, (sR b : M) = s b) (Jc : C(complement (r + 1), R))
    (hJc : ∀ z, (Jc z : Quotient S.fibres) = J z) (hsub : discSpace S J (r + 1) ⊆ S.fibreMk ⁻¹' R)
    {ε : Bool} {g : ℕ} (ψ : FundamentalGroup R (Jc (base (r + 1))) ≃* FreeGroup (Gen ε g r))
    (hψcone : ∀ i : Fin r,
      ψ (FundamentalGroup.map Jc _ (lasso (r + 1) i.castSucc)) = FreeGroup.of (cone i))
    (hψlast : ψ (FundamentalGroup.map Jc _ (lasso (r + 1) (Fin.last r))) =
      surfaceWord ε g r * (baseWord ε g r)⁻¹ * (surfaceWord ε g r)⁻¹)
    {x : Option (Gen ε g r) → FundamentalGroup ↥(S.fibreMk ⁻¹' R) (sR (Jc (base (r + 1))))}
    (hx : IsTwistedFree x)
    (hsome : ∀ a, x (some a) = FundamentalGroup.map sR _ (ψ.symm (FreeGroup.of a)))
    (heq : (ContinuousMap.id _) (sR (Jc (base (r + 1)))) =
      ContinuousMap.inclusion hsub (D.sectionMap (base (r + 1))))
    (hnone : mapOfEq (ContinuousMap.id _) heq (x none) =
      FundamentalGroup.map (ContinuousMap.inclusion hsub) _ D.fibreClass ∨
      mapOfEq (ContinuousMap.id _) heq (x none) =
      (FundamentalGroup.map (ContinuousMap.inclusion hsub) _ D.fibreClass)⁻¹) :
    ∃ y : Option (Gen ε g r) → FundamentalGroup ↥(S.fibreMk ⁻¹' R)
        (ContinuousMap.inclusion hsub (D.sectionMap (base (r + 1)))),
      IsTwistedFree y ∧
      y none = FundamentalGroup.map (ContinuousMap.inclusion hsub) _ D.fibreClass ∧
      (∀ i : Fin r, y (some (cone i)) =
        FundamentalGroup.map (ContinuousMap.inclusion hsub) _ (coneLoop D.sectionMap i.castSucc)) ∧
      FundamentalGroup.map (ContinuousMap.inclusion hsub) _
          (coneLoop D.sectionMap (Fin.last r)) =
        FreeGroup.lift y (liftWord (surfaceWord ε g r)) *
          (FreeGroup.lift y (liftWord (baseWord ε g r)))⁻¹ *
          (FreeGroup.lift y (liftWord (surfaceWord ε g r)))⁻¹ := by
  let incl : C(discSpace S J (r + 1), ↥(S.fibreMk ⁻¹' R)) := ContinuousMap.inclusion hsub
  have hbij : Function.Bijective (mapOfEq (ContinuousMap.id _) heq) :=
    bijective_mapOfEq_of_homotopicRel _ (ContinuousMap.id _) heq heq.symm
      (ContinuousMap.HomotopicRel.refl _) (ContinuousMap.HomotopicRel.refl _)
  let e := MulEquiv.ofBijective _ hbij
  have hcomp : sR.comp Jc = incl.comp D.sectionMap := ContinuousMap.ext fun z => Subtype.ext
    ((hsR _).trans ((congrArg s (hJc z)).trans (D.coe_sectionMap z).symm))
  have hloop : ∀ c, e (FundamentalGroup.map sR _ (FundamentalGroup.map Jc _ c)) =
      FundamentalGroup.map incl _ (FundamentalGroup.map D.sectionMap _ c) := fun c => by
    show mapOfEq (ContinuousMap.id _) heq _ = _
    rw [← map_comp_apply sR Jc, ← map_comp_apply incl D.sectionMap, ← mapOfEq_rfl (sR.comp Jc) c,
      mapOfEq_mapOfEq, ← mapOfEq_rfl (incl.comp D.sectionMap) c]
    exact mapOfEq_congr hcomp _ _ c
  -- the fibre with the direction of the chart
  obtain ⟨y, hy, hysome, hynone⟩ : ∃ y : Option (Gen ε g r) →
      FundamentalGroup ↥(S.fibreMk ⁻¹' R) (incl (D.sectionMap (base (r + 1)))),
      IsTwistedFree y ∧ (∀ a, y (some a) = e (FundamentalGroup.map sR _ (ψ.symm (FreeGroup.of a))))
      ∧ y none = FundamentalGroup.map incl _ D.fibreClass := by
    rcases hnone with h | h
    · exact ⟨_, hx.map_mulEquiv e, fun a => congrArg e (hsome a), h⟩
    · refine ⟨_, hx.invFibre.map_mulEquiv e, fun a => congrArg e (hsome a), ?_⟩
      show e (x none)⁻¹ = _
      rw [map_inv, show e (x none) = _ from h, inv_inv]
  have hword : ∀ W, FreeGroup.lift y (liftWord W) =
      e (FundamentalGroup.map sR _ (ψ.symm W)) := fun W =>
    DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift y).comp liftWord)
      (e.toMonoidHom.comp ((FundamentalGroup.map sR _).comp ψ.symm.toMonoidHom)) fun a => by
        simp [liftWord, hysome]) W
  refine ⟨y, hy, hynone, fun i => ?_, ?_⟩
  · rw [hysome, ← hψcone, MulEquiv.symm_apply_apply, hloop]
    rfl
  · rw [hword, hword, ← map_inv, ← map_inv, ← map_inv, ← map_inv, ← map_inv, ← map_inv,
      ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← hψlast,
      MulEquiv.symm_apply_apply, hloop]
    rfl

end NormalSurfaces.SeifertClass
