/-
The 3-manifold obtained by gluing the mapping cylinder of a diffeomorphism of banded points.
-/
import Canon.Lemmas.Bordism.CarriedLagrangian
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.CylinderUnitProduct
import Canon.Lemmas.Bordism.Relabel
import Canon.Lemmas.WRT.PointStateSpace.Relabel

/-!
# Gluing a mapping cylinder to a 3-manifold with a tangle

Let a diffeomorphism `f` of the surface carry the banded points `P` onto `Q`.  A 3-manifold `F` with
boundary the surface and its tangle, glued to the mapping cylinder of `f` of weight `n` with the
straight strands, is `F` itself with the boundary read through `f` and with the weight corrected
by a Maslov index.  Gluing a test manifold to it is gluing `F` to the test manifold read through
`f`, with a weight which does not depend on `F`: the exchange identity of the Maslov index.

## Main definitions

* `WRT.PointFilling.mapped`: the 3-manifold after gluing the mapping cylinder.

## Main results

* `WRT.PointFilling.exists_isGluing_mapped`: it is a gluing with the mapping cylinder.
* `WRT.PointFilling.exists_isGluedValue_mapped_iff`: its glued values.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

noncomputable section

namespace WRT.PointFilling

variable {S : ExtendedSurface} {P Q : BandedPoints S}
  {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
  (hf : S.surface.orientation.Preserves S.surface.orientation f) (hfP : P.IsCarried Q f)

/-- The Maslov index correcting the weight when the mapping cylinder of `f` is glued to `F`. -/
def mappedCorrection (F : PointFilling P) : ℤ :=
  S.intersectionForm.maslovIndexB (F.2.1.toBordismB.pushLagrangian F.1.1.lagrangian) S.lagrangian
    ((ExtendedBordismB.mappingCylinder (S' := S) f hf).toBordismB.pullLagrangian S.lagrangian)

/-- The 3-manifold `F` glued to the mapping cylinder of `f` of weight `n`: the manifold of `F`
with the boundary read through `f`. -/
def mapped (F : PointFilling P) (n : ℤ) : PointFilling Q :=
  F.relabelOut hf hfP (F.2.1.weight + n - F.mappedCorrection hf)

/-- The mapped 3-manifold is a gluing with the mapping cylinder, its tangle the union of the
images of the tangle and of the straight strands. -/
theorem exists_isGluing_mapped (F : PointFilling P) (n : ℤ) :
    ∃ (j₁ : F.2.1.toBordismB.carrier → (F.mapped hf hfP n).2.1.toBordismB.carrier)
      (j₂ : (BordismB.cylinder S.surface).carrier →
        (F.mapped hf hfP n).2.1.toBordismB.carrier),
      F.2.1.IsGluing { ExtendedBordismB.mappingCylinder f hf with weight := n }
          (F.mapped hf hfP n).2.1 j₁ j₂ ∧
        (F.mapped hf hfP n).2.2.1 = j₁ '' F.2.2.1 ∪ j₂ '' Q.strands := by
  obtain ⟨j₁, j₂, hg, hset⟩ :=
    exists_isGluing_cylinder_of_product (F.2.1.toBordismB.relabelOut f hf)
      (F.mapped hf hfP n).2.2.2.2
  refine ⟨j₁, j₂, ⟨?_, S.intersectionForm, S.isIntersectionForm_intersectionForm, ?_⟩, hset.symm⟩
  · exact (IsGluing.relabelOut_left_iff f hf).1 hg
  · simp only [mapped, relabelOut, mappedCorrection]

/-- The glued values of the mapped 3-manifolds with a test manifold are the glued values of the
3-manifolds with the test manifold read through `f`, its weight shifted by a number which depends
only on the underlying bordism. -/
theorem exists_forall_isGluedValue_mapped_iff (n : ℤ) {E' : ExtendedSurface}
    (B : BordismB S.surface E'.surface) :
    ∃ c : ℤ, ∀ (m : ℤ) (p : ℕ) (A : ℂˣ) (F : PointFilling P) (K : Set B.carrier) (z : ℂ),
      (F.mapped hf hfP n).IsGluedValue p A (⟨B, m⟩ : ExtendedBordismB S E') K z ↔
        F.IsGluedValue p A (⟨B.relabelIn f hf, m + c⟩ : ExtendedBordismB S E') K z := by
  set β := S.intersectionForm with hβdef
  have hβ := S.isIntersectionForm_intersectionForm
  set C := (ExtendedBordismB.mappingCylinder (S' := S) f hf).toBordismB with hC
  set b := S.lagrangian with hb
  set e := B.pullLagrangian E'.lagrangian with he
  refine ⟨n - β.maslovIndexB (C.pushLagrangian b) b e, fun m p A F K z => ?_⟩
  obtain ⟨k₁, k₂, hk, -⟩ := F.exists_isGluing_mapped hf hfP n
  set a := F.2.1.toBordismB.pushLagrangian F.1.1.lagrangian with ha
  obtain ⟨β₀, hβ₀, hL₀⟩ := F.1.1.isLagrangian
  obtain ⟨β₁, hβ₁, hL₁⟩ := E'.isLagrangian
  have haL : β.IsLagrangianB a :=
    F.2.1.toBordismB.isLagrangianB_pushLagrangian hβ₀ hβ hL₀
  have heL : β.IsLagrangianB e := B.isLagrangianB_pullLagrangian hβ hβ₁ hL₁
  have hbL : β.IsLagrangianB b := S.isLagrangian.of_isCupPairing hβ
  have hex : β.maslovIndexB a b (C.pullLagrangian b) +
      β.maslovIndexB (C.pushLagrangian a) b e =
      β.maslovIndexB (C.pushLagrangian b) b e + β.maslovIndexB a b (C.pullLagrangian e) :=
    C.maslovIndexB_exchange hβ hβ haL hbL hbL heL
  have hpush : (F.mapped hf hfP n).2.1.toBordismB.pushLagrangian F.1.1.lagrangian =
      C.pushLagrangian a := hk.1.pushLagrangian_eq F.1.1.lagrangian
  have hpull : (B.relabelIn f hf).pullLagrangian E'.lagrangian =
      C.pullLagrangian e :=
    (map_comap_map_outEnd_relabelIn B f hf E'.lagrangian).trans
      (map_comap_map_outEnd_relabelIn_cylinder f hf e).symm
  constructor
  · rintro ⟨X, LX, j₁, j₂, ⟨hg, β', hβ', hw⟩, hLX, hz⟩
    refine ⟨X, LX, j₁, j₂, ⟨(IsGluing.relabelOut_left_iff f hf).1 hg, β, hβ, ?_⟩, hLX, hz⟩
    rw [hw, hβ'.eq (k := 1) hβ]
    change F.2.1.weight + n - β.maslovIndexB a b (C.pullLagrangian b) + m -
      β.maslovIndexB ((F.mapped hf hfP n).2.1.toBordismB.pushLagrangian F.1.1.lagrangian) b e =
      F.2.1.weight + (m + (n - β.maslovIndexB (C.pushLagrangian b) b e)) -
      β.maslovIndexB a b ((B.relabelIn f hf).pullLagrangian E'.lagrangian)
    rw [hpush, hpull]
    linarith
  · rintro ⟨X, LX, j₁, j₂, ⟨hg, β', hβ', hw⟩, hLX, hz⟩
    refine ⟨X, LX, j₁, j₂, ⟨(IsGluing.relabelOut_left_iff f hf).2 hg, β, hβ, ?_⟩, hLX, hz⟩
    rw [hw, hβ'.eq (k := 1) hβ]
    change F.2.1.weight + (m + (n - β.maslovIndexB (C.pushLagrangian b) b e)) -
      β.maslovIndexB a b ((B.relabelIn f hf).pullLagrangian E'.lagrangian) =
      F.2.1.weight + n - β.maslovIndexB a b (C.pullLagrangian b) + m -
      β.maslovIndexB ((F.mapped hf hfP n).2.1.toBordismB.pushLagrangian F.1.1.lagrangian) b e
    rw [hpush, hpull]
    linarith

/-- The glued values of the mapped 3-manifolds with a test manifold are the glued values of the
3-manifolds with one other test manifold. -/
theorem exists_isGluedValue_mapped_iff (n : ℤ) {E' : ExtendedSurface}
    (N : ExtendedBordismB S E') :
    ∃ w : ℤ, ∀ (p : ℕ) (A : ℂˣ) (F : PointFilling P) (K : Set N.toBordismB.carrier) (z : ℂ),
      (F.mapped hf hfP n).IsGluedValue p A N K z ↔
        F.IsGluedValue p A (⟨N.toBordismB.relabelIn f hf, w⟩ : ExtendedBordismB S E') K z :=
  let ⟨c, hc⟩ := exists_forall_isGluedValue_mapped_iff hf hfP n N.toBordismB
  ⟨N.weight + c, hc N.weight⟩

/-- A turnback stays a turnback after gluing the mapping cylinder. -/
theorem HasTurnback.mapped {F : PointFilling P} (h : F.HasTurnback) (n : ℤ) :
    (F.mapped hf hfP n).HasTurnback :=
  h.relabelOut hf hfP _

end WRT.PointFilling
