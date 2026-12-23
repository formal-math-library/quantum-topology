/-
Moves of a singular manifold along the levels of a collar.
-/
import Canon.Lemmas.Topology.Conical.CylinderReparam
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Moves along the levels of a collar

Let `f` be a real function on a singular manifold `Y` whose part over `(-1, 1)` is a cylinder
`φ : ℝ × X → Y`, the function being `ψ t` at `φ (t, x)`.  A family `L` of changes of levels, which
fixes a neighbourhood of the levels outside `(-1, 1)` that it meets, gives a family of maps of `Y`
that changes the level by `L` and keeps the other coordinate of the cylinder.  It is conically
smooth and keeps the strata, and changes of levels inverse to each other give inverse maps.

## Main definitions

* `Topology.IsLevelCylinder`, `Topology.IsLevelMap`: the data.
* `Topology.levelMove`: the move.

## Main results

* `Topology.IsLevelCylinder.isConicallySmoothFamilyOn_levelMove`: the move is conically smooth.
* `Topology.IsLevelCylinder.levelMove_levelMove`: inverse changes give inverse moves.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace Topology

variable {X Y : ConicallySmoothStratifiedSpace}

/-- The function `f` is `ψ t` at the points `φ (t, x)` of a cylinder with image the part of `Y`
over `(-1, 1)`, `ψ` being a diffeomorphism of the line onto `(-1, 1)` of positive derivative. -/
structure IsLevelCylinder (φ : ℝ × X.carrier → Y.carrier) (f : Y.carrier → ℝ)
    (ψ : ℝ ≃o Ioo (-1 : ℝ) 1) : Prop where
  /-- An embedded cylinder. -/
  cylinder : IsOpenCylinderEmbedding φ
  /-- The level function is continuous. -/
  continuous : Continuous f
  /-- The image of the cylinder. -/
  range_eq : range φ = f ⁻¹' Ioo (-1 : ℝ) 1
  /-- The level at a point of the cylinder. -/
  level : ∀ t x, f (φ (t, x)) = ψ t
  /-- The reparametrisation is smooth. -/
  contDiff : ContDiff ℝ (⊤ : ℕ∞) fun t => (ψ t : ℝ)
  /-- The reparametrisation has positive derivative. -/
  deriv_pos : ∀ t, 0 < deriv (fun t => (ψ t : ℝ)) t

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth family of changes of levels on an open set of parameters and levels: it keeps
`(-1, 1)` and is the identity near the other levels. -/
structure IsLevelMap (L : E × ℝ → ℝ) (D : Set (E × ℝ)) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen D
  /-- The change is smooth. -/
  contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) L D
  /-- The inner levels stay inner. -/
  mem_Ioo : ∀ z ∈ D, z.2 ∈ Ioo (-1 : ℝ) 1 → L z ∈ Ioo (-1 : ℝ) 1
  /-- Near the other levels nothing moves. -/
  fixed : ∀ z ∈ D, z.2 ∉ Ioo (-1 : ℝ) 1 → L =ᶠ[𝓝 z] Prod.snd

/-- The line coordinate of a level in `(-1, 1)`. -/
def levelInv (ψ : ℝ ≃o Ioo (-1 : ℝ) 1) : ℝ → ℝ :=
  Function.invFun fun t => (ψ t : ℝ)

theorem levelInv_apply (ψ : ℝ ≃o Ioo (-1 : ℝ) 1) (t : ℝ) : levelInv ψ (ψ t) = t :=
  Function.leftInverse_invFun (Subtype.val_injective.comp ψ.injective) t

theorem coe_apply_levelInv (ψ : ℝ ≃o Ioo (-1 : ℝ) 1) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    (ψ (levelInv ψ s) : ℝ) = s :=
  Function.invFun_eq (f := fun t => (ψ t : ℝ)) ⟨ψ.symm ⟨s, hs⟩, by simp⟩

/-- The move of `Y` that changes the level by `L` and keeps the other coordinate of the
cylinder; it fixes the points outside the cylinder. -/
def levelMove (φ : ℝ × X.carrier → Y.carrier) (f : Y.carrier → ℝ) (ψ : ℝ ≃o Ioo (-1 : ℝ) 1)
    (L : E × ℝ → ℝ) (z : E × Y.carrier) : Y.carrier :=
  Function.extend φ (fun w => φ (levelInv ψ (L (z.1, f (φ w))), w.2)) id z.2

namespace IsLevelCylinder

variable {φ : ℝ × X.carrier → Y.carrier} {f : Y.carrier → ℝ} {ψ : ℝ ≃o Ioo (-1 : ℝ) 1}
  (hφ : IsLevelCylinder φ f ψ)

include hφ

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The move on the cylinder. -/
theorem levelMove_apply (L : E × ℝ → ℝ) (e : E) (t : ℝ) (x : X.carrier) :
    levelMove φ f ψ L (e, φ (t, x)) = φ (levelInv ψ (L (e, ψ t)), x) := by
  rw [levelMove, hφ.cylinder.1.injective.extend_apply, hφ.level]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The move off the cylinder. -/
theorem levelMove_of_notMem (L : E × ℝ → ℝ) (e : E) {y : Y.carrier}
    (hy : f y ∉ Ioo (-1 : ℝ) 1) : levelMove φ f ψ L (e, y) = y :=
  Function.extend_apply' _ _ _ fun h => hy (hφ.range_eq.subset h)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The move keeps the strata. -/
theorem strat_levelMove (L : E × ℝ → ℝ) (z : E × Y.carrier) :
    Y.toStratifiedSpace.strat (levelMove φ f ψ L z) = Y.toStratifiedSpace.strat z.2 := by
  obtain ⟨e, y⟩ := z
  by_cases hy : f y ∈ Ioo (-1 : ℝ) 1
  · obtain ⟨⟨t, x⟩, rfl⟩ := hφ.range_eq.symm.subset hy
    rw [hφ.levelMove_apply]
    exact hφ.cylinder.strat_eq _ _ x
  · rw [hφ.levelMove_of_notMem L e hy]

/-- The move changes the level by `L`. -/
theorem level_levelMove {L : E × ℝ → ℝ} {D : Set (E × ℝ)} (hL : IsLevelMap L D) (e : E)
    {y : Y.carrier} (hy : (e, f y) ∈ D) : f (levelMove φ f ψ L (e, y)) = L (e, f y) := by
  by_cases hy' : f y ∈ Ioo (-1 : ℝ) 1
  · obtain ⟨⟨t, x⟩, rfl⟩ := hφ.range_eq.symm.subset hy'
    rw [hφ.levelMove_apply, hφ.level, hφ.level]
    rw [hφ.level] at hy hy'
    exact coe_apply_levelInv ψ (hL.mem_Ioo _ hy hy')
  · rw [hφ.levelMove_of_notMem L e hy']
    exact (hL.fixed _ hy hy').eq_of_nhds.symm

/-- Changes of levels inverse to each other give moves inverse to each other. -/
theorem levelMove_levelMove {L L' : E × ℝ → ℝ} {D : Set (E × ℝ)} (hL : IsLevelMap L D) (e : E)
    {y : Y.carrier} (hy : (e, f y) ∈ D) (h : L' (e, L (e, f y)) = f y) :
    levelMove φ f ψ L' (e, levelMove φ f ψ L (e, y)) = y := by
  by_cases hy' : f y ∈ Ioo (-1 : ℝ) 1
  · obtain ⟨⟨t, x⟩, rfl⟩ := hφ.range_eq.symm.subset hy'
    rw [hφ.level] at hy hy' h
    rw [hφ.levelMove_apply, hφ.levelMove_apply, coe_apply_levelInv ψ (hL.mem_Ioo _ hy hy'), h,
      levelInv_apply]
  · rw [hφ.levelMove_of_notMem L e hy', hφ.levelMove_of_notMem L' e hy']

/-- The line coordinate is smooth in the level. -/
theorem contDiffOn_levelInv : ContDiffOn ℝ (⊤ : ℕ∞) (levelInv ψ) (Ioo (-1 : ℝ) 1) := by
  have hmono : StrictMono fun t => (ψ t : ℝ) := fun a b h => ψ.strictMono h
  have hr : range (fun t => (ψ t : ℝ)) = Ioo (-1 : ℝ) 1 := by
    rw [range_comp' Subtype.val ψ, ψ.surjective.range_eq, image_univ, Subtype.range_coe]
  have hemb : IsOpenEmbedding fun t => (ψ t : ℝ) :=
    isOpen_Ioo.isOpenEmbedding_subtypeVal.comp ψ.toHomeomorph.isOpenEmbedding
  intro s hs
  let P := hemb.toOpenPartialHomeomorph (fun t => (ψ t : ℝ))
  have hP : ⇑P = fun t => (ψ t : ℝ) := hemb.toOpenPartialHomeomorph_apply _
  have hPt : P.target = Ioo (-1 : ℝ) 1 := (hemb.toOpenPartialHomeomorph_target _).trans hr
  have hsymm : ∀ a ∈ Ioo (-1 : ℝ) 1, P.symm a = levelInv ψ a := fun a ha => by
    have h := P.right_inv (hPt.symm.subset ha)
    rw [hP] at h
    exact hemb.injective (h.trans (coe_apply_levelInv ψ ha).symm)
  have hd : HasDerivAt P (deriv (fun t => (ψ t : ℝ)) (P.symm s)) (P.symm s) := by
    rw [hP]
    exact (hφ.contDiff.differentiable (by simp) _).hasDerivAt
  have hc : ContDiffAt ℝ (⊤ : ℕ∞) P (P.symm s) := by
    rw [hP]
    exact hφ.contDiff.contDiffAt
  have h := P.contDiffAt_symm_deriv (hφ.deriv_pos _).ne' (hPt.symm.subset hs) hd hc
  exact h.contDiffWithinAt.congr_of_mem (fun a ha => (hsymm a ha).symm) hs

/-- The move is a conically smooth family where it is defined. -/
theorem isConicallySmoothFamilyOn_levelMove {L : E × ℝ → ℝ} {D : Set (E × ℝ)}
    (hL : IsLevelMap L D) :
    IsConicallySmoothFamilyOn E {z | (z.1, f z.2) ∈ D} (levelMove φ f ψ L) := by
  let S : Set (E × ℝ) := {w | (w.1, (ψ w.2 : ℝ)) ∈ D}
  have hS : IsOpen S :=
    hL.isOpen.preimage (continuous_fst.prodMk (hφ.contDiff.continuous.comp continuous_snd))
  have hθ : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : E × ℝ => levelInv ψ (L (w.1, ψ w.2))) S :=
    hφ.contDiffOn_levelInv.comp
      (hL.contDiffOn.comp (contDiff_fst.prodMk (hφ.contDiff.comp contDiff_snd)).contDiffOn
        fun w hw => hw)
      fun w hw => hL.mem_Ioo _ hw (ψ w.2).2
  refine .of_local fun z hz => ?_
  by_cases hy : f z.2 ∈ Ioo (-1 : ℝ) 1
  · obtain ⟨⟨t, x⟩, hx⟩ := hφ.range_eq.symm.subset hy
    refine ⟨_, hφ.cylinder.isOpen_image_coordinates hS, ⟨(z.1, t, x), ?_, Prod.ext rfl hx⟩,
      (hφ.cylinder.isConicallySmoothFamilyOn_reparam hS hθ fun e t x _ =>
        hφ.levelMove_apply L e t x).mono inter_subset_right⟩
    show (z.1, (ψ t : ℝ)) ∈ D
    rw [← hφ.level t x, hx]
    exact hz
  · obtain ⟨N, hN, hNo, hzN⟩ := eventually_nhds_iff.1 (hL.fixed _ hz hy)
    refine ⟨{w | (w.1, f w.2) ∈ N},
      hNo.preimage (continuous_fst.prodMk (hφ.continuous.comp continuous_snd)), hzN,
      ((isConicallySmoothFamilyOn_snd _).congr fun w hw => ?_)⟩
    by_cases hw' : f w.2 ∈ Ioo (-1 : ℝ) 1
    · obtain ⟨⟨t, x⟩, hx⟩ := hφ.range_eq.symm.subset hw'
      obtain ⟨e, y⟩ := w
      subst hx
      rw [hφ.levelMove_apply]
      show φ (levelInv ψ (L (e, ψ t)), x) = φ (t, x)
      rw [hN _ (hφ.level t x ▸ hw.2 : (e, (ψ t : ℝ)) ∈ N), levelInv_apply]
    · exact hφ.levelMove_of_notMem L w.1 hw'

end IsLevelCylinder

end Topology
