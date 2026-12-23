/-
Reflecting a point of a collapse in the middle of two of its neighbours.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricFaces.EdgeSymmetry
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricFaces.SliceInvolution
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The reflection of a point of a collapse

Any point `v` of a collapse may be reflected in the middle of two others, `a` and `c`, positions
being taken up to translation.  This is an involution of determinant `(-1) ^ (n + 1)`; on a slice
it carries the form of the edge from `a` to `v` to the form of a base point less that from `c` to
`v`, and the forms of the edges away from `v` to themselves.

## Main definitions

* `QuantisationTheory.BVBFV.clusterReflection`: the reflection.

## Main results

* `QuantisationTheory.BVBFV.det_clusterReflection`: its determinant.
* `QuantisationTheory.BVBFV.comp_reflectionTransport_of_ne`,
  `QuantisationTheory.BVBFV.comp_reflectionTransport_left`: **the edges under the reflection.**

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Module
open scoped Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV _root_.QuantisationTheory.BVBFV.Union

variable {n j : ℕ}

/-- The position of a point relative to the first. -/
def relativePoint (w : Fin (j + 2)) :
    (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (Fin.cons 0 (fun i => ContinuousLinearMap.proj i) : Fin (j + 2) →
    ((Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))) w

/-- The positions with `v` replaced by its reflection in the middle of `a` and `c`. -/
def reflectedPoint (v a c w : Fin (j + 2)) :
    (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  if w = v then relativePoint a + relativePoint c - relativePoint v else relativePoint w

/-- The reflection of the point `v` in the middle of `a` and `c`, up to translation. -/
def clusterReflection (v a c : Fin (j + 2)) :
    (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ]
      (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) :=
  ContinuousLinearMap.pi fun i => reflectedPoint v a c i.succ - reflectedPoint v a c 0

variable {v a c : Fin (j + 2)}

/-- The position of a point as an entry. -/
theorem relativePoint_apply (s : Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) (w : Fin (j + 2)) :
    relativePoint w s = (Fin.cons 0 s : Fin (j + 2) → EuclideanSpace ℝ (Fin (n + 1))) w := by
  obtain rfl | ⟨i, rfl⟩ := w.eq_zero_or_eq_succ <;> simp [relativePoint]

/-- The positions of the reflected configuration. -/
theorem relativePoint_clusterReflection (s : Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1)))
    (w : Fin (j + 2)) :
    relativePoint w (clusterReflection v a c s) =
      reflectedPoint v a c w s - reflectedPoint v a c 0 s := by
  obtain rfl | ⟨i, rfl⟩ := w.eq_zero_or_eq_succ <;> simp [relativePoint, clusterReflection]

/-- Reflecting twice gives the configuration back. -/
theorem clusterReflection_involutive (ha : a ≠ v) (hc : c ≠ v)
    (s : Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) :
    clusterReflection v a c (clusterReflection v a c s) = s := by
  have key : ∀ w, reflectedPoint v a c w (clusterReflection v a c s) =
      relativePoint w s - reflectedPoint v a c 0 s := by
    intro w
    by_cases hw : w = v
    · subst hw
      simp only [reflectedPoint, ↓reduceIte, add_apply, sub_apply,
        relativePoint_clusterReflection, if_neg ha, if_neg hc]
      abel
    · simp only [reflectedPoint, if_neg hw, relativePoint_clusterReflection]
  funext i
  show reflectedPoint v a c i.succ (clusterReflection v a c s) -
    reflectedPoint v a c 0 (clusterReflection v a c s) = s i
  rw [key, key, sub_sub_sub_cancel_right]
  simp [relativePoint]

/-- The reflection reverses the orientation for even `n`. -/
theorem det_clusterReflection (hn : Even n) (ha : a ≠ v) (hc : c ≠ v) :
    LinearMap.det (clusterReflection (n := n) v a c).toLinearMap = -1 := by
  classical
  let κ : Fin (j + 1) → ℝ := fun i => (if i.succ = v then 1 else 0) - (if 0 = v then 1 else 0)
  let x : (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (relativePoint a + relativePoint c - relativePoint v - relativePoint v).toLinearMap
  let ι' : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) :=
    LinearMap.pi fun i => κ i • LinearMap.id
  have hL : (clusterReflection (n := n) v a c).toLinearMap = LinearMap.id + ι' ∘ₗ x := by
    refine LinearMap.ext fun s => funext fun i => ?_
    have h : ∀ w, reflectedPoint v a c w s =
        relativePoint w s + (if w = v then (1 : ℝ) else 0) • x s := by
      intro w
      by_cases hw : w = v
      · subst hw; simp [reflectedPoint, x]
      · simp [reflectedPoint, hw]
    show reflectedPoint v a c i.succ s - reflectedPoint v a c 0 s = _
    rw [h, h]
    have h0 : relativePoint (0 : Fin (j + 2)) s = 0 := by simp [relativePoint]
    have hi : relativePoint i.succ s = s i := by simp [relativePoint]
    rw [h0, hi]
    by_cases h1 : i.succ = v <;> by_cases h2 : 0 = v <;> simp [ι', κ, h1, h2]
    abel
  have hxι : x ∘ₗ ι' = (-2 : ℝ) • LinearMap.id := by
    refine LinearMap.ext fun z => ?_
    have h : ∀ w, relativePoint w (ι' z) =
        ((if w = v then (1 : ℝ) else 0) - (if 0 = v then 1 else 0)) • z := by
      intro w
      obtain rfl | ⟨i, rfl⟩ := w.eq_zero_or_eq_succ <;> simp [relativePoint, ι', κ]
    simp only [x, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, sub_apply, add_apply, h,
      if_neg ha, if_neg hc, if_pos, LinearMap.smul_apply, LinearMap.id_apply]
    module
  let bS := Pi.basis fun _ : Fin (j + 1) => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  let bE := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  rw [hL, ← LinearMap.det_toMatrix bS, map_add, LinearMap.toMatrix_id,
    LinearMap.toMatrix_comp bS bE bS, Matrix.det_one_add_mul_comm,
    ← LinearMap.toMatrix_comp bE bS bE, ← LinearMap.toMatrix_id bE, ← map_add,
    LinearMap.det_toMatrix, hxι,
    show LinearMap.id + (-2 : ℝ) • LinearMap.id =
      (-1 : ℝ) • (LinearMap.id : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] _) by module,
    LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace, Fintype.card_fin,
    hn.add_one.neg_one_pow]

section Edges

variable {ε ε' : ℝ} {u : ConfigurationVector n j 1}

/-- Relative positions are entries of slices. -/
theorem relativePoint_interiorSlice (ε : ℝ) (u : ConfigurationVector n j 1) (w : Fin (j + 2)) :
    relativePoint w (interiorSlice ε u) = interiorRelative ε u w := by
  rw [relativePoint_apply]
  obtain rfl | ⟨i, rfl⟩ := w.eq_zero_or_eq_succ <;> simp [interiorSlice, interiorRelative]

/-- The relative positions on the changed slice. -/
theorem interiorRelative_positionsChange
    {L : (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ]
      (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1)))}
    (hε' : ε' * ε' = 1) (hu : positionsScale L ε ε' u ≠ 0) (w : Fin (j + 2)) :
    interiorRelative ε' (positionsChange L ε ε' u) w =
      (positionsScale L ε ε' u)⁻¹ • relativePoint w (L (interiorSlice ε u)) := by
  rw [eq_inv_smul_iff₀ hu, ← relativePoint_interiorSlice, ← map_smul]
  exact congrArg _ (smul_interiorSlice_coordinates hε' hu)

/-- Base points stay and relative positions change with the slices. -/
def reflectionTransport (L : (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ]
    (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1)))) (ε ε' : ℝ) (u : ConfigurationVector n j 1) :
    InteriorSpace n j →L[ℝ] InteriorSpace n j :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    ((positionsChangeDeriv L ε ε' u).comp (ContinuousLinearMap.snd ℝ _ _))

variable {m : ℕ}
  {α : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin m]→L[ℝ] ℝ}
  {δ : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin m]→L[ℝ] ℝ}

/-- An edge on the changed slice is the form at the unscaled positions. -/
theorem comp_reflectionTransport
    (hrad : ∀ w, w ≠ 0 → ∀ (v : Fin m → EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin (n + 1))) (i : Fin m) (c : ℝ), v i = (0, c • w) → α w v = 0)
    (hhom : ∀ w, w ≠ 0 → ∀ c : ℝ, 0 < c → (α (c • w)).compContinuousLinearMap
      ((ContinuousLinearMap.fst ℝ _ _).prod (c • ContinuousLinearMap.snd ℝ _ _)) = α w)
    {L : (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ]
      (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1)))}
    (hε' : ε' * ε' = 1) (hu : 0 < positionsScale L ε ε' u) {p p' : Fin (j + 2)}
    (hW : relativePoint p' (L (interiorSlice ε u)) - relativePoint p (L (interiorSlice ε u)) ≠ 0) :
    (edgeTerm α ε' (positionsChange L ε ε' u) (p, p')).compContinuousLinearMap
        (reflectionTransport L ε ε' u) =
      (α (relativePoint p' (L (interiorSlice ε u)) - relativePoint p (L (interiorSlice ε u)))
        ).compContinuousLinearMap ((ContinuousLinearMap.fst ℝ _ _).prod
          ((((relativePoint p' - relativePoint p).comp L).comp
            ((interiorSliceCone 0).comp (ContinuousLinearMap.inr ℝ ℝ _))).comp
            (ContinuousLinearMap.snd ℝ _ _))) := by
  set ρ := positionsScale L ε ε' u with hρ
  set W := relativePoint p' (L (interiorSlice ε u)) - relativePoint p (L (interiorSlice ε u))
  have hr := interiorRelative_positionsChange (ε := ε) (u := u) (L := L) hε' hu.ne'
  have hW' : interiorRelative ε' (positionsChange L ε ε' u) p' -
      interiorRelative ε' (positionsChange L ε ε' u) p = ρ⁻¹ • W := by
    rw [hr, hr, ← smul_sub]
  have hW0 : ρ⁻¹ • W ≠ 0 := smul_ne_zero (inv_ne_zero hu.ne') hW
  show ((α (interiorRelative ε' (positionsChange L ε ε' u) p' -
      interiorRelative ε' (positionsChange L ε ε' u) p)).compContinuousLinearMap
    (interiorEdgeDeriv p p')).compContinuousLinearMap _ = _
  rw [hW', ← hhom W hW ρ⁻¹ (inv_pos.2 hu)]
  set T' : InteriorSpace n j →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((((relativePoint p' - relativePoint p).comp L).comp
        ((interiorSliceCone 0).comp (ContinuousLinearMap.inr ℝ ℝ _))).comp
        (ContinuousLinearMap.snd ℝ _ _)) with hT'
  suffices key : (α (ρ⁻¹ • W)).compContinuousLinearMap
      ((interiorEdgeDeriv p p').comp (reflectionTransport L ε ε' u)) =
      (α (ρ⁻¹ • W)).compContinuousLinearMap
        (((ContinuousLinearMap.fst ℝ _ _).prod (ρ⁻¹ • ContinuousLinearMap.snd ℝ _ _)).comp T') by
    ext z
    have h := DFunLike.congr_fun key z
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply] at h ⊢
    exact h
  refine comp_eq_of_sub_radial hrad hW0 fun z => ?_
  set S := L (interiorSliceCone 0 ((0 : ℝ), z.2))
  have hS : (reflectionTransport L ε ε' u z).2 =
      sliceVariation ε' ρ (positionsChange L ε ε' u) S := by
    simp [S, reflectionTransport, positionsChangeDeriv, sliceVariation, projectiveDeriv, ρ]
  refine ⟨-(ε' * sliceHeight S * ρ⁻¹), Prod.ext ?_ ?_⟩
  · simp [interiorEdgeDeriv, reflectionTransport, hT']
  · simp only [Prod.snd_add, ContinuousLinearMap.comp_apply, interiorEdgeDeriv,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd', sub_apply, hS,
      interiorRelativeDeriv_sliceVariation hε' ρ, ← relativePoint_apply, ← hW', smul_apply, hT',
      ContinuousLinearMap.inr_apply]
    module

/-- An edge with the direction of another edge before the change is this edge. -/
theorem comp_reflectionTransport_of_sub_eq
    (hrad : ∀ w, w ≠ 0 → ∀ (v : Fin m → EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin (n + 1))) (i : Fin m) (c : ℝ), v i = (0, c • w) → α w v = 0)
    (hhom : ∀ w, w ≠ 0 → ∀ c : ℝ, 0 < c → (α (c • w)).compContinuousLinearMap
      ((ContinuousLinearMap.fst ℝ _ _).prod (c • ContinuousLinearMap.snd ℝ _ _)) = α w)
    {L : (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ]
      (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1)))}
    (hε' : ε' * ε' = 1) (hu : 0 < positionsScale L ε ε' u)
    (hinj : Injective (interiorRelative ε u)) {p p' q q' : Fin (j + 2)} (hq : q ≠ q')
    (hL : ∀ s, relativePoint p' (L s) - relativePoint p (L s) =
      relativePoint q' s - relativePoint q s) :
    (edgeTerm α ε' (positionsChange L ε ε' u) (p, p')).compContinuousLinearMap
      (reflectionTransport L ε ε' u) = edgeTerm α ε u (q, q') := by
  rw [comp_reflectionTransport hrad hhom hε' hu (by
    rw [hL, relativePoint_interiorSlice, relativePoint_interiorSlice]
    exact sub_ne_zero.2 (hinj.ne hq.symm))]
  rw [hL, relativePoint_interiorSlice, relativePoint_interiorSlice]
  refine ContinuousAlternatingMap.ext fun z => ?_
  show α _ _ = α _ _
  refine congrArg (α _) (funext fun i => Prod.ext rfl ?_)
  show relativePoint p' (L (interiorSliceCone 0 ((0 : ℝ), (z i).2))) -
      relativePoint p (L (interiorSliceCone 0 ((0 : ℝ), (z i).2))) =
    interiorRelativeDeriv q' (z i).2 - interiorRelativeDeriv q (z i).2
  rw [hL, relativePoint_apply, relativePoint_apply, slice_apply, slice_apply]

/-- An edge away from `v` is kept by the reflection. -/
theorem comp_reflectionTransport_of_ne (hα : IsSymmetricEdgeForm α δ) (hε' : ε' * ε' = 1)
    (hu : 0 < positionsScale (clusterReflection (n := n) v a c) ε ε' u)
    (hinj : Injective (interiorRelative ε u)) {p p' : Fin (j + 2)} (hpp : p ≠ p') (hp : p ≠ v)
    (hp' : p' ≠ v) :
    (edgeTerm α ε' (positionsChange (clusterReflection v a c) ε ε' u) (p, p')
      ).compContinuousLinearMap (reflectionTransport (clusterReflection v a c) ε ε' u) =
      edgeTerm α ε u (p, p') :=
  comp_reflectionTransport_of_sub_eq hα.radial hα.homogeneous hε' hu hinj hpp fun s => by
    simp [relativePoint_clusterReflection, reflectedPoint, hp, hp']

/-- An edge to `v` becomes the form of the base point less the other edge to `v`. -/
theorem comp_reflectionTransport_left (hα : IsSymmetricEdgeForm α δ) (hε' : ε' * ε' = 1)
    (hu : 0 < positionsScale (clusterReflection (n := n) v a c) ε ε' u)
    (hinj : Injective (interiorRelative ε u)) (ha : a ≠ v) (hc : c ≠ v) :
    (edgeTerm α ε' (positionsChange (clusterReflection v a c) ε ε' u) (a, v)
      ).compContinuousLinearMap (reflectionTransport (clusterReflection v a c) ε ε' u) =
      baseForm δ - edgeTerm α ε u (c, v) := by
  have hR : ∀ s, relativePoint v (clusterReflection (n := n) v a c s) -
      relativePoint a (clusterReflection v a c s) = -(relativePoint v s - relativePoint c s) := by
    intro s
    simp [relativePoint_clusterReflection, reflectedPoint, ha]
    abel
  have hW : interiorRelative ε u v - interiorRelative ε u c ≠ 0 := sub_ne_zero.2 (hinj.ne hc.symm)
  rw [comp_reflectionTransport hα.radial hα.homogeneous hε' hu (by
    rw [hR, relativePoint_interiorSlice, relativePoint_interiorSlice]
    exact neg_ne_zero.2 hW), hR, relativePoint_interiorSlice, relativePoint_interiorSlice]
  refine eq_sub_iff_add_eq'.2 ?_
  ext z
  have h := congrArg (fun f : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
    [⋀^Fin m]→L[ℝ] ℝ => f fun i => interiorEdgeDeriv c v (z i)) (hα.symmetric _ hW)
  simp only [ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply] at h
  refine Eq.trans ?_ (h.trans (congrArg δ (funext fun i => rfl)))
  refine congrArg (α (interiorRelative ε u v - interiorRelative ε u c)
      (fun i => interiorEdgeDeriv c v (z i)) + ·)
    (congrArg (α _) (funext fun i => Prod.ext rfl ?_))
  show relativePoint v (clusterReflection v a c (interiorSliceCone 0 ((0 : ℝ), (z i).2))) -
      relativePoint a (clusterReflection v a c (interiorSliceCone 0 ((0 : ℝ), (z i).2))) =
    -(interiorRelativeDeriv v (z i).2 - interiorRelativeDeriv c (z i).2)
  rw [hR, relativePoint_apply, relativePoint_apply, slice_apply, slice_apply]

/-- The product on the changed slice is the determinant times the product pulled back. -/
theorem det_mul_wedgeValue_eq {L : (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ]
    (Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1)))} (l : List (HomForm (InteriorSpace n j)))
    {q : ℕ} (z : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    (positionsChangeDeriv L ε ε' u).det *
        wedgeValue l (Fin.append (fun i => ((z i, 0) : InteriorSpace n j))
          fun i => (0, interiorFrame n j i)) =
      wedgeValue (l.map (·.comp (reflectionTransport L ε ε' u)))
        (Fin.append (fun i => ((z i, 0) : InteriorSpace n j))
          fun i => (0, interiorFrame n j i)) := by
  rw [wedgeValue_map_comp]
  have hfr : reflectionTransport L ε ε' u ∘ Fin.append (fun i => ((z i, 0) : InteriorSpace n j))
      (fun i => (0, interiorFrame n j i)) =
      Fin.append (fun i => ((z i, 0) : InteriorSpace n j)) (LinearMap.inr ℝ
        (EuclideanSpace ℝ (Fin (n + 1))) (ConfigurationVector n j 1) ∘
          (positionsChangeDeriv L ε ε' u).toLinearMap ∘ coordinateBasis n j 1) := by
    rw [coordinateBasis_eq_interiorFrame]
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [reflectionTransport]
  rw [hfr, ← wedgeForm_apply, ← wedgeForm_apply, apply_append_eq_det_mul,
    coordinateBasis_eq_interiorFrame]
  rfl

end Edges

end QuantisationTheory.BVBFV
