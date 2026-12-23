/-
Gluing one mapping cylinder to two 3-manifolds keeps the value of their union.
-/
import Canon.Lemmas.LinearAlgebra.MaslovCocycle
import Canon.Lemmas.WRT.PointStateSpace.MappedFilling

/-!
# Mapping cylinders and the pairing of 3-manifolds with boundary a surface

Two 3-manifolds with boundary one extended surface pair to the value of the first glued to the
reverse of the second, which gives the Hermitian form of `V_p`.  Gluing the mapping cylinder of
one extended mapping class to both changes neither the glued manifold nor its weight: the
operators of extended mapping classes are isometries of that form.

## Main results

* `StatementNotions.isGluedValue_mapped_reverse_iff`: the invariance.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set WRT

noncomputable section

namespace StatementNotions

variable {S : ExtendedSurface}

/-- The Maslov index of two equal outer subspaces vanishes. -/
private theorem maslovIndexB_outer_self {β : LinearMap.BilinForm ℝ
      (singularCohomologyB ℝ S.surface.carrier ℝ 1)} (hβ : β.IsAlt)
    {x b : Submodule ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)}
    (hx : β.IsLagrangianB x) (hb : β.IsLagrangianB b) : β.maslovIndexB x b x = 0 := by
  have : FiniteDimensional ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  rw [LinearMap.BilinForm.maslovIndexB_rotate hβ hx hx hb,
    LinearMap.BilinForm.maslovIndexB_rotate hβ hb hx hx,
    LinearMap.BilinForm.maslovIndexB_self_right_of_isotropic β b hx.1]

/-- The gluing predicate sees the second bordism only up to equality. -/
private theorem exists_isGluing_congr {M N P : ClosedOrientedManifold 2} {W : BordismB M N}
    {X : BordismB M P} {V V' : BordismB N P} (h : V = V') (j₁ : W.carrier → X.carrier)
    (j₂ : V.carrier → X.carrier) (j₂' : V'.carrier → X.carrier) (hj : HEq j₂ j₂') :
    BordismB.IsGluing W V X j₁ j₂ ↔ BordismB.IsGluing W V' X j₁ j₂' := by
  subst h
  cases hj
  rfl

/-- **The pairing is invariant.**  With the mapping cylinder of one extended mapping class glued
to both, two 3-manifolds with banded points have the same values on the gluing of the first with
the reverse of the second. -/
theorem isGluedValue_mapped_reverse_iff {P Q : BandedPoints S}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    (hf : S.surface.orientation.Preserves S.surface.orientation f) (hfP : P.IsCarried Q f)
    (n : ℤ) (p : ℕ) (A : ℂˣ) (F G : PointFilling P) (z : ℂ) :
    (F.mapped hf hfP n).IsGluedValue p A (G.mapped hf hfP n).2.1.reverse
        (G.mapped hf hfP n).2.2.1 z ↔
      F.IsGluedValue p A G.2.1.reverse G.2.2.1 z := by
  set β := S.intersectionForm with hβdef
  have hβ := S.isIntersectionForm_intersectionForm
  set C := (ExtendedBordismB.mappingCylinder (S' := S) f hf).toBordismB with hC
  set b := S.lagrangian with hb
  set aF := F.2.1.toBordismB.pushLagrangian F.1.1.lagrangian with haF
  set aG := G.2.1.toBordismB.pushLagrangian G.1.1.lagrangian with haG
  have lag : ∀ H : PointFilling P,
      β.IsLagrangianB (H.2.1.toBordismB.pushLagrangian H.1.1.lagrangian) := fun H => by
    obtain ⟨β₀, hβ₀, hL₀⟩ := H.1.1.isLagrangian
    exact H.2.1.toBordismB.isLagrangianB_pushLagrangian hβ₀ hβ hL₀
  have push : ∀ H : PointFilling P,
      (H.mapped hf hfP n).2.1.toBordismB.pushLagrangian H.1.1.lagrangian =
        C.pushLagrangian (H.2.1.toBordismB.pushLagrangian H.1.1.lagrangian) := fun H => by
    obtain ⟨k₁, k₂, hk, -⟩ := H.exists_isGluing_mapped hf hfP n
    exact hk.1.pushLagrangian_eq H.1.1.lagrangian
  have heL : β.IsLagrangianB (C.pushLagrangian aG) := by
    rw [← push G]
    obtain ⟨β₀, hβ₀, hL₀⟩ := G.1.1.isLagrangian
    exact (G.mapped hf hfP n).2.1.toBordismB.isLagrangianB_pushLagrangian hβ₀ hβ hL₀
  have hbL : β.IsLagrangianB b := S.isLagrangian.of_isCupPairing hβ
  have hback : (G.mapped hf hfP n).2.1.toBordismB.reverse.relabelIn f hf =
      G.2.1.toBordismB.reverse :=
    relabelIn_symm_relabelIn G.2.1.toBordismB.reverse f hf (preserves_symm f hf)
  have hpull : C.pullLagrangian (C.pushLagrangian aG) = aG := by
    rw [← push G]
    refine ((map_comap_map_outEnd_relabelIn_cylinder f hf _).trans
      (map_comap_map_outEnd_relabelIn (G.mapped hf hfP n).2.1.toBordismB.reverse f hf
        G.1.1.lagrangian).symm).trans ?_
    show ((G.mapped hf hfP n).2.1.toBordismB.reverse.relabelIn f hf).pullLagrangian
      G.1.1.lagrangian = aG
    rw [hback]
    rfl
  have h₁ : β.maslovIndexB aF b (C.pullLagrangian b) +
      β.maslovIndexB (C.pushLagrangian aF) b (C.pushLagrangian aG) =
      β.maslovIndexB (C.pushLagrangian b) b (C.pushLagrangian aG) +
        β.maslovIndexB aF b (C.pullLagrangian (C.pushLagrangian aG)) :=
    C.maslovIndexB_exchange hβ hβ (lag F) hbL hbL heL
  have h₂ : β.maslovIndexB aG b (C.pullLagrangian b) +
      β.maslovIndexB (C.pushLagrangian aG) b (C.pushLagrangian aG) =
      β.maslovIndexB (C.pushLagrangian b) b (C.pushLagrangian aG) +
        β.maslovIndexB aG b (C.pullLagrangian (C.pushLagrangian aG)) :=
    C.maslovIndexB_exchange hβ hβ (lag G) hbL hbL heL
  rw [hpull] at h₁ h₂
  rw [maslovIndexB_outer_self hβ.isAlt heL hbL, maslovIndexB_outer_self hβ.isAlt (lag G) hbL]
    at h₂
  have weight : (F.2.1.weight + n - β.maslovIndexB aF b (C.pullLagrangian b)) +
      -(G.2.1.weight + n - β.maslovIndexB aG b (C.pullLagrangian b)) -
      β.maslovIndexB (C.pushLagrangian aF) b (C.pushLagrangian aG) =
      F.2.1.weight + -G.2.1.weight - β.maslovIndexB aF b aG := by omega
  constructor
  · rintro ⟨X, LX, j₁, j₂, ⟨hg, β', hβ', hw⟩, hLX, hz⟩
    refine ⟨X, LX, j₁, j₂, ⟨(exists_isGluing_congr (W := F.2.1.toBordismB) (X := X.toBordismB)
      hback j₁ j₂ j₂ HEq.rfl).1
      ((IsGluing.relabelOut_left_iff f hf).1 hg), β, hβ, ?_⟩, hLX, hz⟩
    rw [hw, hβ'.eq (k := 1) hβ]
    change (F.2.1.weight + n - β.maslovIndexB aF b (C.pullLagrangian b)) +
      -(G.2.1.weight + n - β.maslovIndexB aG b (C.pullLagrangian b)) -
      β.maslovIndexB ((F.mapped hf hfP n).2.1.toBordismB.pushLagrangian F.1.1.lagrangian) b
        ((G.mapped hf hfP n).2.1.toBordismB.pushLagrangian G.1.1.lagrangian) =
      F.2.1.weight + -G.2.1.weight - β.maslovIndexB aF b aG
    rw [push F, push G]
    exact weight
  · rintro ⟨X, LX, j₁, j₂, ⟨hg, β', hβ', hw⟩, hLX, hz⟩
    refine ⟨X, LX, j₁, j₂, ⟨(IsGluing.relabelOut_left_iff f hf).2
      ((exists_isGluing_congr (W := F.2.1.toBordismB) (X := X.toBordismB) hback j₁ j₂ j₂
        HEq.rfl).2 hg), β, hβ, ?_⟩, hLX, hz⟩
    rw [hw, hβ'.eq (k := 1) hβ]
    change F.2.1.weight + -G.2.1.weight - β.maslovIndexB aF b aG =
      (F.2.1.weight + n - β.maslovIndexB aF b (C.pullLagrangian b)) +
      -(G.2.1.weight + n - β.maslovIndexB aG b (C.pullLagrangian b)) -
      β.maslovIndexB ((F.mapped hf hfP n).2.1.toBordismB.pushLagrangian F.1.1.lagrangian) b
        ((G.mapped hf hfP n).2.1.toBordismB.pushLagrangian G.1.1.lagrangian)
    rw [push F, push G]
    exact weight.symm

end StatementNotions
