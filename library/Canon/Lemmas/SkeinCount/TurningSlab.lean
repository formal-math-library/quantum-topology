/-
The four-manifold [0, 1] × ℝ³ and its oriented boundary.
-/
import Canon.Lemmas.Manifold.OrientedBoundaryGerms
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.OutwardMinimum
import Canon.Lemmas.SkeinCount.FlatModel
import Canon.Manifold.ModelChangeEuclidean
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# The slab `[0, 1] × ℝ³`

The slab as a manifold with boundary over the half-space of dimension four, and its two ends as an
oriented boundary.  The ends are parametrised by `y ↦ (0, y)` and `y ↦ (1, -y)`, and the slab has
the orientation for which both preserve the orientation of `ℝ³`.

## Main definitions

* `SkeinsOnBranes.Slab`: the slab.
* `SkeinsOnBranes.Slab.coords`: the coordinates, in `ℝ × ℝ³`.
* `SkeinsOnBranes.Slab.ends`: the two ends.
* `SkeinsOnBranes.Slab.orientation`: the orientation.

## Main results

* `SkeinsOnBranes.Slab.isBoundary_ends`: the ends are the oriented boundary.
* `SkeinsOnBranes.Slab.dCoords_neg`, `SkeinsOnBranes.Slab.dCoords_pos`: the time in the outward
  directions.
-/

open Set Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace SkeinsOnBranes

/-- The slab `[0, 1] × ℝ³`, over the half-space. -/
abbrev Slab : Type :=
  Manifold.ProdOverHalfSpace 3 (Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin 3))

namespace Slab

/-- The points of the slab. -/
def point : (Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin 3)) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 3), 𝓡∂ 4⟯ Slab :=
  Manifold.ProdOverHalfSpace.diffeomorph 3 _ ∞

/-- The coordinates of a point, in `ℝ × ℝ³`. -/
def coords (w : Slab) : ℝ × EuclideanSpace ℝ (Fin 3) :=
  ((point.symm w).1, (point.symm w).2)

/-- The time is between `0` and `1`. -/
theorem coords_mem (w : Slab) : (coords w).1 ∈ Icc (0 : ℝ) 1 := (point.symm w).1.2

/-- The coordinates are smooth. -/
theorem contMDiff_coords :
    ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞ coords :=
  (contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp point.symm.contMDiff)).prodMk_space
    (contMDiff_snd.comp point.symm.contMDiff)

/-- The coordinates form a local diffeomorphism, up to the boundary. -/
theorem bijective_mfderiv_coords (w : Slab) : Function.Bijective
    (mfderiv (𝓡∂ 4) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) coords w) := by
  let q := point.symm w
  let A : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) q.1
  let K : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) →L[ℝ]
      ℝ × EuclideanSpace ℝ (Fin 3) :=
    (A.comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)
  have h1 : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun p : Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin 3) => (p.1 : ℝ)) q _ :=
    ((contMDiff_subtypeVal_Icc (n := 1) q.1).mdifferentiableAt one_ne_zero).hasMFDerivAt.comp q
      (hasMFDerivAt_fst q)
  have h2 : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 3)) (𝓡 3)
      (fun p : Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin 3) => p.2) q _ := hasMFDerivAt_snd q
  have h3 : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 3)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
      (fun p : Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin 3) => ((p.1 : ℝ), p.2)) q K :=
    ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
  have h4 := (h3.comp w (point.symm.mdifferentiable (by simp) w).hasMFDerivAt).mfderiv
  let L : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
    (mfderiv (𝓡∂ 4) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) coords w).toLinearMap
  have hs : Function.Surjective L := by
    rintro ⟨s, v⟩
    let e := point.symm.mfderivToContinuousLinearEquiv (by simp) w
    let u : TangentSpace (𝓡∂ 1) q.1 := s • (1 : TangentSpace (𝓡∂ 1) q.1)
    have hu : A u = s := by
      refine (map_smul A s (1 : TangentSpace (𝓡∂ 1) q.1)).trans ?_
      exact (congrArg (s • ·) (mfderiv_subtypeVal_Icc_one q.1)).trans (mul_one s)
    exact ⟨e.symm (u, v), (DFunLike.congr_fun h4 _).trans
      ((congrArg K (e.apply_symm_apply (u, v))).trans (Prod.ext hu rfl))⟩
  have hi : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).2 hs
  exact ⟨hi, hs⟩

/-- The linear isomorphism of `ℝ × ℝ³` with `ℝ⁴`. -/
def join : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 0 1)).coprod Flat.edgeLinear

/-- Its coordinates. -/
theorem join_apply (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    (join p : Fin 4 → ℝ) = ![p.1, p.2 0, p.2 1, p.2 2] := by
  funext k
  fin_cases k <;> simp [join, Flat.edgeLinear_apply]

/-- The line goes to the first coordinate. -/
theorem join_one : join (1, 0) = EuclideanSpace.single 0 1 := by
  ext k
  rw [join_apply]
  fin_cases k <;> simp

/-- The space goes to the others. -/
theorem join_single (j : Fin 3) :
    join (0, EuclideanSpace.single j 1) = EuclideanSpace.single j.succ 1 := by
  ext k
  rw [join_apply]
  fin_cases j <;> fin_cases k <;> simp

/-- The identity of `ℝ × ℝ³`, from the product of manifolds to the vector space. -/
theorem hasMFDerivAt_id (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
      (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q) p
      (ContinuousLinearMap.id ℝ (ℝ × EuclideanSpace ℝ (Fin 3))) :=
  have h1 := hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) p
  have h2 := hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) p
  ⟨continuousAt_id, h1.2.prodMk h2.2⟩

/-- The isomorphism, or its negative, followed by a translation preserves orientation. -/
theorem preservesAt_join {σ : ℝ} (hσ : σ ^ 4 = 1) (c : EuclideanSpace ℝ (Fin 4))
    (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    (Manifold.lineOrientation.prod (Manifold.Orientation.euclidean 3)).PreservesAt
      (Manifold.Orientation.euclidean 4) (fun q => σ • join q + c) p := by
  have hd : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4)
      (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => σ • join q + c) p (σ • join) :=
    (((σ • join).hasFDerivAt (x := p)).add_const c).hasMFDerivAt.comp p (hasMFDerivAt_id p)
  let e : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ :=
    (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)
  obtain ⟨B, hB, hB1, hB2⟩ := Manifold.Orientation.exists_basis_prod Manifold.lineOrientation
    (Manifold.Orientation.euclidean 3) p.1 p.2 e rfl b (Basis.orientation_reindex _ _)
  have hdim : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 := by simp
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hv : ∀ j : Fin 4, join (B (Fin.cast hdim.symm j)) = EuclideanSpace.single j 1 := by
    refine Fin.cases ?_ fun j => ?_
    · have he : e ⟨0, by simp⟩ = 1 := by simp [e]
      exact (congrArg join ((hB1 ⟨0, by simp⟩ _ rfl).trans
        (congrArg (fun s : ℝ => (s, (0 : EuclideanSpace ℝ (Fin 3)))) he))).trans join_one
    · have hb : b (Fin.cast h3.symm j) = EuclideanSpace.single j 1 := by simp [b]
      exact (congrArg join ((hB2 (Fin.cast h3.symm j) _ (by simp [add_comm])).trans
        (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => ((0 : ℝ), v)) hb))).trans (join_single j)
  rw [Manifold.Orientation.preservesAt_euclidean_iff_det_pos hdim B hB, hd.mfderiv]
  have hw : (fun j : Fin 4 => σ • join (B (Fin.cast hdim.symm j))) =
      fun j => σ • (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j := by
    funext j
    rw [hv j]
    simp
  refine lt_of_lt_of_eq one_pos (Eq.trans ?_ (congrArg _ hw.symm))
  rw [AlternatingMap.map_smul_univ, Basis.det_self]
  simp [hσ]

/-- The isomorphism is injective. -/
theorem join_injective : Function.Injective join := fun p q h => by
  have h' := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => (v : Fin 4 → ℝ)) h
  simp only [join_apply] at h'
  refine Prod.ext (congrFun h' 0) ?_
  ext k
  fin_cases k
  exacts [congrFun h' 1, congrFun h' 2, congrFun h' 3]

/-- The place of a point in `ℝ⁴`, with the time reversed. -/
def place (w : Slab) : EuclideanSpace ℝ (Fin 4) :=
  join (-(coords w).1, (coords w).2)

/-- The linear map from the coordinates to the place. -/
def placeLinear : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  join.comp ((-ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).prod
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3))))

/-- The place is a smooth function of the point. -/
theorem contMDiff_place : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ place :=
  placeLinear.contDiff.contMDiff.comp contMDiff_coords

/-- The place is a local diffeomorphism, up to the boundary. -/
theorem bijective_mfderiv_place (w : Slab) :
    Function.Bijective (mfderiv (𝓡∂ 4) (𝓡 4) place w) := by
  have h := (placeLinear.hasFDerivAt (x := coords w)).hasMFDerivAt.comp w
    (contMDiff_coords.mdifferentiable (by simp) w).hasMFDerivAt
  let L : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (mfderiv (𝓡∂ 4) (𝓡 4) place w).toLinearMap
  let D : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡∂ 4) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) coords w
  have hi : Function.Injective L := by
    intro u v huv
    have h1 := (DFunLike.congr_fun h.mfderiv u).symm.trans
      (huv.trans (DFunLike.congr_fun h.mfderiv v))
    have h2 : (-(D u).1, (D u).2) = (-(D v).1, (D v).2) := join_injective h1
    have h3 : D u = D v := Prod.ext (neg_injective (Prod.mk.inj h2).1) (Prod.mk.inj h2).2
    exact (bijective_mfderiv_coords w).1 h3
  have hs : Function.Surjective L := LinearMap.injective_iff_surjective.1 hi
  exact ⟨hi, hs⟩

/-- The orientation of the slab for which both ends have the orientation of `ℝ³`. -/
def orientation : Manifold.Orientation (𝓡∂ 4) Slab :=
  (Manifold.Orientation.euclidean 4).comap place (contMDiff_place.of_le (by simp))
    bijective_mfderiv_place

/-- The two ends of the slab, the second by `y ↦ (1, -y)`. -/
def ends : EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3) → Slab :=
  Sum.elim (fun y => point (⊥, y)) (fun y => point (⊤, -y))

/-- The ends are smooth. -/
theorem contMDiff_ends : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ ends :=
  ContMDiff.sumElim (point.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
    (point.contMDiff.comp (contMDiff_const.prodMk contDiff_neg.contMDiff))

/-- The first end is at the time `0`. -/
theorem coords_inl (y : EuclideanSpace ℝ (Fin 3)) : coords (ends (Sum.inl y)) = (0, y) := by
  show (((point.symm (point (⊥, y))).1 : ℝ), (point.symm (point (⊥, y))).2) = _
  rw [point.symm_apply_apply]
  rfl

/-- The second end is at the time `1`. -/
theorem coords_inr (y : EuclideanSpace ℝ (Fin 3)) : coords (ends (Sum.inr y)) = (1, -y) := by
  show (((point.symm (point (⊤, -y))).1 : ℝ), (point.symm (point (⊤, -y))).2) = _
  rw [point.symm_apply_apply]
  rfl

/-- The ends are disjoint and closed. -/
theorem isClosedEmbedding_ends : Topology.IsClosedEmbedding ends := by
  have hc : Continuous coords := contMDiff_coords.continuous
  refine Topology.IsClosedEmbedding.sumElim ?_ ?_ ?_
  · exact Function.LeftInverse.isClosedEmbedding (f := fun w => (coords w).2)
      (fun y => congrArg Prod.snd (coords_inl y)) hc.snd
      (contMDiff_ends.continuous.comp continuous_inl)
  · exact Function.LeftInverse.isClosedEmbedding (f := fun w => -(coords w).2)
      (fun y => (congrArg (fun p => -p.2) (coords_inr y)).trans (neg_neg y)) hc.snd.neg
      (contMDiff_ends.continuous.comp continuous_inr)
  · rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (congrArg Prod.snd ((coords_inl x).symm.trans
        ((congrArg coords h).trans (coords_inl y))))
    · exact absurd (congrArg Prod.fst ((coords_inl x).symm.trans
        ((congrArg coords h).trans (coords_inr y)))) zero_ne_one
    · exact absurd (congrArg Prod.fst ((coords_inr x).symm.trans
        ((congrArg coords h).trans (coords_inl y)))) one_ne_zero
    · exact congrArg Sum.inr (neg_injective (congrArg Prod.snd ((coords_inr x).symm.trans
        ((congrArg coords h).trans (coords_inr y)))))

/-- The ends are the boundary. -/
theorem range_ends : range ends = (𝓡∂ 4).boundary Slab := by
  rw [← point.image_boundary (by simp), ModelWithCorners.boundary_of_boundaryless_right,
    boundary_Icc]
  ext w
  constructor
  · rintro ⟨y | y, rfl⟩
    · exact ⟨(⊥, y), ⟨Or.inl rfl, mem_univ _⟩, rfl⟩
    · exact ⟨(⊤, -y), ⟨Or.inr rfl, mem_univ _⟩, rfl⟩
  · rintro ⟨⟨t, y⟩, ⟨rfl | rfl, -⟩, rfl⟩
    · exact ⟨Sum.inl y, rfl⟩
    · exact ⟨Sum.inr (-y), congrArg (fun v => point (⊤, v)) (neg_neg y)⟩

/-- A point is given by its coordinates. -/
theorem coords_injective : Function.Injective coords := fun _ _ h =>
  have h' := Prod.mk.inj h
  point.symm.injective (Prod.ext (Subtype.ext h'.1) h'.2)

/-- Away from the ends the time is strictly between `0` and `1`. -/
theorem coords_mem_Ioo {w : Slab} (hw : w ∉ range ends) : (coords w).1 ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨(coords_mem w).1.lt_of_ne fun h => hw ⟨Sum.inl (coords w).2, coords_injective ?_⟩,
    (coords_mem w).2.lt_of_ne fun h => hw ⟨Sum.inr (-(coords w).2), coords_injective ?_⟩⟩
  · exact (coords_inl _).trans (Prod.ext h rfl)
  · exact (coords_inr _).trans (Prod.ext h.symm (neg_neg _))

/-- The function `-z₀ (1 + z₀)` on `ℝ⁴`, which defines the boundary. -/
def depth (z : EuclideanSpace ℝ (Fin 4)) : ℝ := -(z 0) * (1 + z 0)

/-- At the place of a point of time `t` it is `t (1 - t)`. -/
theorem depth_place (w : Slab) : depth (place w) = (coords w).1 * (1 - (coords w).1) := by
  have h : place w 0 = -(coords w).1 := congrFun (join_apply _) 0
  rw [depth, h, neg_neg, sub_eq_add_neg]

/-- **The two ends are the oriented boundary** of the slab. -/
theorem isBoundary_ends :
    ((Manifold.Orientation.euclidean 3).sum (Manifold.Orientation.euclidean 3)).IsBoundary ends
      orientation := by
  have hm : ∀ (σ : ℝ) (c : EuclideanSpace ℝ (Fin 4)) (p : ℝ × EuclideanSpace ℝ (Fin 3)),
      MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) (fun q => σ • join q + c) p := fun σ c p =>
    ((((σ • join).hasFDerivAt (x := p)).add_const c).hasMFDerivAt.comp p
      (hasMFDerivAt_id p)).mdifferentiableAt
  have hd : HasDerivAt (fun t : ℝ => -t * (1 + t)) (-1) 0 := by
    refine ((hasDerivAt_id (0 : ℝ)).neg.mul ((hasDerivAt_id (0 : ℝ)).const_add 1)).congr_deriv ?_
    simp
  have h0 : Differentiable ℝ fun z : EuclideanSpace ℝ (Fin 4) => z 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).differentiable
  refine Manifold.Orientation.IsBoundary.of_productGerms (m := 3) (H := depth) _
    bijective_mfderiv_place (h0.neg.mul (h0.const_add 1)).mdifferentiable (fun w => ?_)
    (contMDiff_ends.of_le (by simp)) isClosedEmbedding_ends.isEmbedding range_ends ?_
    (oN := Manifold.Orientation.euclidean 3) ?_
  · rw [depth_place]
    exact mul_nonneg (coords_mem w).1 (sub_nonneg.2 (coords_mem w).2)
  · rintro (y | y)
    · rw [depth_place, coords_inl, zero_mul]
    · rw [depth_place, coords_inr, sub_self, mul_zero]
  · rintro (y | y)
    · refine ⟨y, Sum.inl, fun q => (1 : ℝ) • join q + 0, rfl,
        (ContMDiff.inl (n := 1)).mdifferentiable one_ne_zero y,
        Manifold.Orientation.preserves_inl _ _ y, hm _ _ _, .of_forall fun x => ?_,
        preservesAt_join (by simp) _ _, -1, by norm_num,
        hd.congr_of_eventuallyEq (.of_forall fun t => ?_)⟩
      · show (1 : ℝ) • join (0, x) + 0 = join (-(coords (ends (Sum.inl x))).1,
          (coords (ends (Sum.inl x))).2)
        rw [coords_inl, neg_zero, one_smul, add_zero]
      · simp [depth, join_apply]
    · refine ⟨y, Sum.inr, fun q => (-1 : ℝ) • join q + join (-1, 0), rfl,
        (ContMDiff.inr (n := 1)).mdifferentiable one_ne_zero y,
        Manifold.Orientation.preserves_inr _ _ y, hm _ _ _, .of_forall fun x => ?_,
        preservesAt_join (by norm_num) _ _, -1, by norm_num,
        hd.congr_of_eventuallyEq (.of_forall fun t => ?_)⟩
      · show (-1 : ℝ) • join (0, x) + join (-1, 0) = join (-(coords (ends (Sum.inr x))).1,
          (coords (ends (Sum.inr x))).2)
        rw [coords_inr, ← map_smul, ← map_add]
        simp
      · simp only [depth, PiLp.add_apply, PiLp.smul_apply, join_apply]
        simp
        ring

/-- The differential of the coordinates. -/
abbrev dCoords (w : Slab) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
  mfderiv (𝓡∂ 4) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) coords w

/-- The differential of the composite of the coordinates and a map of vector spaces. -/
theorem mfderiv_comp_coords {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ × EuclideanSpace ℝ (Fin 3) → V} {w : Slab} {f' : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] V}
    (hf : HasFDerivAt f f' (coords w)) (ν : EuclideanSpace ℝ (Fin 4)) :
    mfderiv (𝓡∂ 4) 𝓘(ℝ, V) (fun w => f (coords w)) w ν = f' (dCoords w ν) :=
  DFunLike.congr_fun (hf.hasMFDerivAt.comp w
    (contMDiff_coords.mdifferentiable (by simp) w).hasMFDerivAt).mfderiv ν

/-- At a point where `a t + b` is least, `a t` decreases in the outward directions. -/
theorem mul_dCoords_neg {a b : ℝ} (ha : a ≠ 0) {w : Slab}
    (hmin : ∀ w', a * (coords w).1 + b ≤ a * (coords w').1 + b) {ν : EuclideanSpace ℝ (Fin 4)}
    (hν : Manifold.IsOutwardPointing (𝓡∂ 4) w ν) : a * (dCoords w ν).1 < 0 := by
  have hf : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => a * p.1 + b)
      (a • ContinuousLinearMap.fst ℝ ℝ _) (coords w) :=
    (hasFDerivAt_fst.const_mul a).add_const b
  have hd : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, ℝ) (fun w' => a * (coords w').1 + b) w :=
    (hf.hasMFDerivAt.comp w
      (contMDiff_coords.mdifferentiable (by simp) w).hasMFDerivAt).mdifferentiableAt
  refine lt_of_eq_of_lt (mfderiv_comp_coords hf ν).symm
    (hν.mfderiv_neg hd hmin fun h0 => ha ?_)
  obtain ⟨v, hv⟩ := (bijective_mfderiv_coords w).2 (1, 0)
  have h1 := (mfderiv_comp_coords hf v).symm.trans (DFunLike.congr_fun h0 v)
  have h2 : dCoords w v = (1, 0) := hv
  rw [h2] at h1
  exact (mul_one a).symm.trans h1

/-- The time decreases in the outward directions at the end `0`. -/
theorem dCoords_neg {y : EuclideanSpace ℝ (Fin 3)} {ν : EuclideanSpace ℝ (Fin 4)}
    (hν : Manifold.IsOutwardPointing (𝓡∂ 4) (ends (Sum.inl y)) ν) :
    (dCoords (ends (Sum.inl y)) ν).1 < 0 := by
  have h := mul_dCoords_neg (a := 1) (b := 0) one_ne_zero (fun w' => ?_) hν
  · rwa [one_mul] at h
  · rw [coords_inl]
    simpa using (coords_mem w').1

/-- The time increases in the outward directions at the end `1`. -/
theorem dCoords_pos {y : EuclideanSpace ℝ (Fin 3)} {ν : EuclideanSpace ℝ (Fin 4)}
    (hν : Manifold.IsOutwardPointing (𝓡∂ 4) (ends (Sum.inr y)) ν) :
    0 < (dCoords (ends (Sum.inr y)) ν).1 := by
  have h := mul_dCoords_neg (a := -1) (b := 0) (by norm_num) (fun w' => ?_) hν
  · linarith
  · rw [coords_inr]
    simpa using (coords_mem w').2

end Slab

end SkeinsOnBranes
