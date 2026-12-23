/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.GraphHQFT.Tiles.Basic
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.EndPatch

/-!
# Tiles from the boxes of a ribbon graph

The boxes of the arcs that end on a surface meet it in tiles.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.FitsTiles`: the boxes end in given tiles.

## Main results

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.exists_squares`: the boxes end in squares.
* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.exists_tiles`: they end in tiles off base points.
-/

open Set Filter Topology CategoryTheory MonoidalCategory TensorCat HQFT RibbonGraphB Module
open FurtherTheorems.GraphHQFT (unitTile IsTile planeOrientation)
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

/-- The coordinates of the unit tile. -/
def planeEquiv : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm

theorem planeEquiv_apply (q : ℝ × ℝ) : planeEquiv q = !₂[q.1, q.2] := by
  ext i
  fin_cases i <;> rfl

theorem planeEquiv_mem {q : ℝ × ℝ} (hq : q ∈ unitTile) : planeEquiv q ∈ tile :=
  ⟨hq.1, hq.2⟩

/-- **A parametrised part of a surface is a tile**, whose sign tells whether the parametrisation
preserves the orientation. -/
theorem IsPatch.isTile {M : PointedClosedManifold.{0} 2} {ε : Bool}
    {Q : EuclideanSpace ℝ (Fin 2) → M.M} {U : Set (EuclideanSpace ℝ (Fin 2))}
    {D : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hQ : IsPatch (𝓡 2) Q U) (hU : tile ⊆ U) (hD : ∀ q ∈ U, HasMFDerivAt (𝓡 2) (𝓡 2) Q q (D q))
    (h : ∀ q ∈ tile, 0 < cond ε (-1) 1 * (((M.orientation.sign (Q q) : ℤ) : ℝ) *
      LinearMap.det (D q).toLinearMap)) : IsTile M ε (Q ∘ planeEquiv) := by
  have h2 : finrank ℝ (ℝ × ℝ) = 2 := by simp
  have h2' : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (Q ∘ planeEquiv) (planeEquiv ⁻¹' U) :=
    hQ.contMDiffOn.comp planeEquiv.contDiff.contMDiff.contMDiffOn fun q hq => hq
  have ho : IsOpen (planeEquiv ⁻¹' U) := hQ.isOpen.preimage planeEquiv.continuous
  have hU' : unitTile ⊆ planeEquiv ⁻¹' U := fun q hq => hU (planeEquiv_mem hq)
  set o : Manifold.Orientation (𝓡 2) M.M :=
    bif ε then -M.orientation.toOrientation else M.orientation.toOrientation
  set S : Set (ℝ × ℝ) := {q | (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ)
    planeOrientation).PreservesAt o (Q ∘ planeEquiv) q}
  have hS : ∀ q ∈ unitTile, q ∈ S := by
    intro q hq
    have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (Q ∘ planeEquiv) q
        ((D (planeEquiv q)).comp (planeEquiv : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))) :=
      HasMFDerivAt.comp (g := Q) q (hD _ (hU' hq)) planeEquiv.hasFDerivAt.hasMFDerivAt
    have hdet : ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det fun i =>
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (Q ∘ planeEquiv) q (Basis.finTwoProd ℝ i)) =
          LinearMap.det (D (planeEquiv q)).toLinearMap := by
      have h₁ : ∀ i, planeEquiv (Basis.finTwoProd ℝ i) =
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i := fun i => by
        ext j
        fin_cases i <;> fin_cases j <;> simp [planeEquiv_apply]
      have h₂ : (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (Q ∘ planeEquiv) q (Basis.finTwoProd ℝ i)) =
          (D (planeEquiv q)).toLinearMap ∘ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis :=
        funext fun i => (DFunLike.congr_fun hd.mfderiv _).trans (congrArg (D _) (h₁ i))
      exact (congrArg _ h₂).trans ((Basis.det_comp _ _ _).trans (by rw [Basis.det_self, mul_one]))
    have hpos := h _ (planeEquiv_mem hq)
    -- the orientation there is that of the basis or the opposite one
    let e := ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (finCongr h2'.symm)).orientation
    have ho : (o.toFun (Q (planeEquiv q)) = e ∧ 0 < LinearMap.det (D (planeEquiv q)).toLinearMap) ∨
        (-o).toFun (Q (planeEquiv q)) = e ∧ LinearMap.det (D (planeEquiv q)).toLinearMap < 0 := by
      generalize LinearMap.det (D (planeEquiv q)).toLinearMap = d at hpos
      rcases Int.units_eq_one_or (M.orientation.sign (Q (planeEquiv q))) with h₁ | h₁
      · have h₂ : M.orientation.toOrientation.toFun (Q (planeEquiv q)) = e := if_pos h₁
        rw [h₁] at hpos
        cases ε
        · exact .inl ⟨h₂, by simpa using hpos⟩
        · exact .inr ⟨(congrFun (congrArg _ (Manifold.Orientation.neg_neg _)) _).trans h₂,
            by simpa using hpos⟩
      · have h₂ : (-M.orientation.toOrientation).toFun (Q (planeEquiv q)) = e :=
          (congrArg Neg.neg (if_neg (by simp [h₁]))).trans (@neg_neg (Orientation ℝ
            (EuclideanSpace ℝ (Fin 2)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) _ _)
        rw [h₁] at hpos
        cases ε
        · exact .inr ⟨h₂, by simpa using hpos⟩
        · exact .inl ⟨h₂, by simpa using hpos⟩
    rw [← hdet] at ho
    rcases ho with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Manifold.Orientation.preservesAt_of_basis_det_pos h2 h2' (Basis.finTwoProd ℝ)
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis rfl h₁ h₂
    · refine (congrArg (fun o => (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ)
        planeOrientation).PreservesAt o _ q) (Manifold.Orientation.neg_neg o)).mp ?_
      exact Manifold.Orientation.preservesAt_neg_of_basis_det_neg h2 h2' (Basis.finTwoProd ℝ)
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis rfl h₁ h₂
  refine ⟨planeEquiv ⁻¹' U ∩ interior S, ho.inter isOpen_interior, fun q hq => ⟨hU' hq,
    mem_interior_iff_mem_nhds.2 (Manifold.Orientation.PreservesAt.eventually (hS q hq)
      ((hs.contMDiffAt (ho.mem_nhds (hU' hq))).of_le (by simp)))⟩, hs.mono inter_subset_left,
        (hQ.injOn.comp planeEquiv.injective.injOn fun q hq => hq).mono inter_subset_left,
          fun q hq => ?_⟩
  have h₁ : q ∈ S := interior_subset hq.2
  exact h₁

end FurtherTheorems.GraphHQFT.Thickening

namespace FurtherTheory.GraphHQFT.ColouredSurface

open FurtherTheorems.GraphHQFT.Thickening

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {M : ColouredSurface S φ} {P : ColouredXGraph S φ} {o : Bool}

/-- **The boxes of the arcs end in the tiles** `T`. -/
def EndIso.FitsTiles (f : M.EndIso P o) (T : Tiles M.toMarkedSurface) : Prop :=
  ∀ m : M.marks, ∀ᶠ q in 𝓝ˢ unitTile, f.toFun (T.tile m q) =
    P.graph.arc (f.tip m).1 (q.1, level (f.tip m).2, q.2)

/-- **The squares of an end**: the boxes of the arcs meet the surface in disjoint squares around the
marked points. -/
theorem EndIso.exists_squares (f : M.EndIso P o) : ∃ T : M.marks → ℝ × ℝ → M.M,
    (∀ a, IsTile M.toPointedClosedManifold (M.sign a) (T a)) ∧ (∀ a, T a (1 / 2, 0) = a) ∧
    (∀ a, SameRay ℝ (show EuclideanSpace ℝ (Fin 2) from
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (T a) (1 / 2, 0) ((0, 1) : ℝ × ℝ))
      (show EuclideanSpace ℝ (Fin 2) from (M.direction a).someVector)) ∧
    (Pairwise fun a b => Disjoint (T a '' unitTile) (T b '' unitTile)) ∧
    ∀ a, ∀ᶠ q in 𝓝ˢ unitTile, f.toFun (T a q) =
      P.graph.arc (f.tip a).1 (q.1, level (f.tip a).2, q.2) := by
  choose Q U D hQ hU hm hQU hD hl hs using f.exists_isPatch
  have hc : planeEquiv (1 / 2, 0) = tileMid := planeEquiv_apply _
  refine ⟨fun a => Q a ∘ planeEquiv, fun a => (hQ a).isTile (hU a) (hD a) (hs a),
    fun a => (congrArg (Q a) hc).trans (hm a), fun a => ?_, fun a b hab => ?_, fun a => ?_⟩
  · have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (Q a ∘ planeEquiv) (1 / 2, 0)
        ((D a tileMid).comp (planeEquiv : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))) :=
      HasMFDerivAt.comp (g := Q a) _ (hc.symm ▸ hD a _ (hU a tileMid_mem))
        planeEquiv.hasFDerivAt.hasMFDerivAt
    obtain ⟨l, hl, h⟩ := hl a
    have h₁ : planeEquiv (0, 1) = EuclideanSpace.single 1 1 := by
      ext i
      fin_cases i <;> simp [planeEquiv_apply]
    rw [h, ← h₁]
    refine (congrArg (SameRay ℝ · _) (DFunLike.congr_fun hd.mfderiv _)).mpr ?_
    exact SameRay.sameRay_nonneg_smul_right _ hl.le
  · refine disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', h⟩
    have h₁ := (hQU b _ (hU b (planeEquiv_mem hq'))).symm.trans
      ((congrArg f.toFun h).trans (hQU a _ (hU a (planeEquiv_mem hq))))
    have hd := disjoint_endHalf P.graph (f.injective_tip.ne hab)
    rw [face_endHalf, face_endHalf] at hd
    exact hd.ne_of_mem (mem_image_of_mem _ (planeEquiv_mem hq))
      (mem_image_of_mem _ (planeEquiv_mem hq')) h₁.symm
  · exact mem_of_superset (((hQ a).isOpen.preimage planeEquiv.continuous).mem_nhdsSet.2 fun q hq =>
      hU a (planeEquiv_mem hq)) fun q hq => hQU a _ hq

/-- **The tiles of an end**: the boxes of the arcs meet the surface in tiles, if these are off the
base points. -/
theorem EndIso.exists_tiles (f : M.EndIso P o)
    (h : ∀ m, ∀ q ∈ unitTile, P.graph.arc (f.tip m).1 (q.1, level (f.tip m).2, q.2) ∉
      f.toFun '' M.basepoints) :
    ∃ T, f.FitsTiles T := by
  obtain ⟨T, h₁, h₂, h₃, h₄, h₅⟩ := f.exists_squares
  refine ⟨⟨T, h₁, h₂, h₃, h₄, fun a => disjoint_left.2 ?_⟩, h₅⟩
  rintro _ ⟨q, hq, rfl⟩ hb
  exact h a q hq ((h₅ a).self_of_nhdsSet q hq ▸ mem_image_of_mem _ hb)

end FurtherTheory.GraphHQFT.ColouredSurface

end
