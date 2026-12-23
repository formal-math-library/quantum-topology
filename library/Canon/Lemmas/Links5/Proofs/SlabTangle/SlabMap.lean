/-
The slab off the fixed lines as the thickened plane off their feet.
-/
import Canon.Lemmas.Clasper.RestrictOpens
import Canon.Lemmas.Links5.Proofs.SlabTangle.Vertical
import Canon.Lemmas.Links5.Proofs.StringLinks.VerticalPosition
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Skein.SurfaceChart
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.Criterion

/-!
# The slab map of the plane

A point of the slab off the fixed lines has a projection to the plane off their feet and a height.
This identifies the slab with the thickened plane, orientations included, and carries every tangle
to its string link.

## Main definitions

* `Links5.slabPoint`: the point of the thickened plane at a point of the slab.
* `Links5.slabMap`: the identification as a slab map.
* `Links5.surfaceLink`: the string link of a tangle over the model on space.

## Main results

* `Links5.isImage_surfaceLink`: the image of a tangle under the slab map is its string link.
* `Links5.isIsotopic_surfaceLink_iff`: tangles with isotopic string links are isotopic.
-/

open Set Filter TopologicalSpace
open Canon (SlabTangle SlabMap fixedLines slabDomain isOpen_slabDomain)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5

variable {n h : ℕ}

instance : Nonempty (planeOffLines n h) := ⟨⟨!₂[0, 1], fun j hj => by simpa using hj.2⟩⟩

variable (n h) in
/-- The point of the thickened plane at a point of the slab off the fixed lines. -/
def slabPoint (p : Space) : planeOffLines n h × unitInterval :=
  (Clasper.opensLift (planeOffLines n h) (fun p : Space => (!₂[p 0, p 1] : Plane)) p,
    projIcc 0 1 zero_le_one (p 2))

/-- The point of the thickened plane at a point over a given one. -/
theorem slabPoint_spacePoint (q : planeOffLines n h) (z : ℝ) :
    slabPoint n h (spacePoint q z) = (q, projIcc 0 1 zero_le_one z) := by
  refine Prod.ext ?_ rfl
  refine (Clasper.opensLift_eq_iff (g := fun p : Space => (!₂[p 0, p 1] : Plane)) ?_ q).2
    (coord_spacePoint _ _)
  rw [coord_spacePoint]
  exact q.2

/-- A point of the closed slab off the fixed lines is recovered from the thickened plane. -/
theorem spacePoint_slabPoint {p : Space} (hp : p ∉ fixedLines n h) (h2 : p 2 ∈ Icc (0 : ℝ) 1) :
    spacePoint (slabPoint n h p).1 (slabPoint n h p).2 = p := by
  have h1 : ((slabPoint n h p).1 : Plane) = !₂[p 0, p 1] :=
    Clasper.coe_opensLift (g := fun p : Space => (!₂[p 0, p 1] : Plane))
      (mem_planeOffLines_iff.2 hp)
  rw [h1]
  show spacePoint _ (projIcc (0 : ℝ) 1 zero_le_one (p 2) : ℝ) = p
  rw [projIcc_of_mem _ h2]
  exact spacePoint_coord p

/-- The projection to the plane is smooth off the fixed lines. -/
theorem contMDiffOn_slabPoint :
    ContMDiffOn (𝓡 3) ((𝓡 2).prod (𝓡∂ 1)) ∞ (slabPoint n h) (slabDomain n h) := by
  refine ContMDiffOn.prodMk ?_ ?_
  · refine Clasper.contMDiffOn_opensLift ?_ fun p hp => mem_planeOffLines_iff.2 hp.2
    exact (Skein.planeCoordinates.contDiff (n := ∞)).contMDiff.contMDiffOn
  · exact contMDiffOn_projIcc.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contMDiff.contMDiffOn)
      fun p hp => Ioo_subset_Icc_self hp.1

variable (n h) in
/-- The plane off the feet with the orientation of the plane. -/
def planeOrientation : Manifold.Orientation (𝓡 2) (planeOffLines n h) :=
  (Manifold.Orientation.euclidean 2).restrictOpens (planeOffLines n h)

/-- The passage to the thickened plane preserves the orientation. -/
theorem preservesAt_slabPoint {p : Space} (hp : p ∈ slabDomain n h) :
    (Manifold.Orientation.euclidean 3).PreservesAt ((planeOrientation n h).prod (.icc 0 1))
      (slabPoint n h) p := by
  have hq : (!₂[p 0, p 1] : Plane) ∈ planeOffLines n h := mem_planeOffLines_iff.2 hp.2
  have hU : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (Clasper.opensLift (planeOffLines n h) id)
      (planeOffLines n h) := Clasper.contMDiffOn_opensLift contMDiffOn_id fun _ hq => hq
  have hpr : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (p 2) :=
    ((contMDiffOn_projIcc (p 2) (Ioo_subset_Icc_self hp.1)).contMDiffAt
      (Icc_mem_nhds hp.1.1 hp.1.2)).mdifferentiableAt one_ne_zero
  have hd : MDifferentiableAt (𝓡 2) (𝓡 2) (Clasper.opensLift (planeOffLines n h) id)
      (!₂[p 0, p 1] : Plane) :=
    (hU.contMDiffAt ((planeOffLines n h).isOpen.mem_nhds hq)).mdifferentiableAt (by simp)
  have h1 : ((Manifold.Orientation.euclidean 2).prod Manifold.lineOrientation).PreservesAt
      ((planeOrientation n h).prod (.icc 0 1))
      (Prod.map (Clasper.opensLift (planeOffLines n h) id) (projIcc (0 : ℝ) 1 zero_le_one))
      ((!₂[p 0, p 1] : Plane), p 2) :=
    (Clasper.preservesAt_opensLift (planeOffLines n h).isOpen hq contMDiffOn_id (fun _ hq => hq)
      (Manifold.Orientation.preservesAt_id _ _)).prodMap
      (Manifold.Orientation.preservesAt_projIcc hp.1.1 hp.1.2) hd hpr
  exact Manifold.Orientation.PreservesAt.comp
    (f := fun p : Space => ((!₂[p 0, p 1] : Plane), p 2)) h1 (Skein.preserves_splitEuclidean p)
    (hd.prodMap' hpr) (Skein.hasMFDerivAt_splitEuclidean p).mdifferentiableAt

/-- The slab off the fixed lines is an open part of the thickened plane. -/
theorem isOpenEmbedding_slabPoint :
    Topology.IsOpenEmbedding ((slabDomain n h).domRestrict (slabPoint n h)) := by
  have hg : Continuous fun y : planeOffLines n h × unitInterval => spacePoint y.1 (y.2 : ℝ) :=
    (contDiff_spacePoint_iff.2 ⟨contDiff_fst, contDiff_snd⟩ :
      ContDiff ℝ ∞ fun y : Plane × ℝ => spacePoint y.1 y.2).continuous.comp
      (continuous_subtype_val.prodMap continuous_subtype_val)
  refine .of_continuous_injective_isOpenMap contMDiffOn_slabPoint.continuousOn.domRestrict
    (fun p q e => Subtype.ext ?_) fun V hV => ?_
  · rw [← spacePoint_slabPoint p.2.2 (Ioo_subset_Icc_self p.2.1),
      ← spacePoint_slabPoint q.2.2 (Ioo_subset_Icc_self q.2.1)]
    exact congrArg (fun y : planeOffLines n h × unitInterval => spacePoint y.1 (y.2 : ℝ)) e
  · have hV' : IsOpen ((↑) '' V : Set Space) := (isOpen_slabDomain n h).isOpenMap_subtype_val V hV
    convert hV'.preimage hg using 1
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (spacePoint_slabPoint p.2.2 (Ioo_subset_Icc_self p.2.1)).symm⟩
    · rintro ⟨p, hp, e⟩
      refine ⟨p, hp, ?_⟩
      show slabPoint n h p = y
      rw [e, slabPoint_spacePoint, projIcc_val]

variable (n h) in
/-- **The slab off the fixed lines is the thickened plane off their feet.** -/
def slabMap : SlabMap (spaceOrientation (planeOrientation n h)).toOther
    (fun i => (feet n h i : planeOffLines n h)) h where
  toFun := slabPoint n h
  isPositiveEmbeddingOn := by
    refine ⟨isOpenEmbedding_slabPoint,
      (ContinuousLinearEquiv.contMDiffOn_transContinuousLinearEquiv_right _).2
        contMDiffOn_slabPoint,
      finrank_euclideanSpace_fin, fun p hp =>
        Canon.PreservesOrientationAt.isPositiveFrame_single ?_ finrank_euclideanSpace_fin⟩
    have h1 : (Manifold.Orientation.euclidean 3).PreservesAt
        (spaceOrientation (planeOrientation n h)) (slabPoint n h) p :=
      Manifold.Orientation.PreservesAt.comp (g := spaceModel (𝓡 2) (planeOffLines n h))
        (preserves_spaceModel _ _) (preservesAt_slabPoint hp)
        ((spaceModel (𝓡 2) (planeOffLines n h)).mdifferentiable (by simp) _)
        ((contMDiffOn_slabPoint.contMDiffAt
          ((isOpen_slabDomain n h).mem_nhds hp)).mdifferentiableAt (by simp))
    rw [← Manifold.Orientation.toOther_euclidean]
    exact ((Manifold.Orientation.euclidean 3).preservesAt_iff_other _ _ _).1 h1
  straight := ⟨1, one_pos, fun i t _ _ =>
    slabPoint_spacePoint (feet n h i : planeOffLines n h) t⟩

/-- The string link of a tangle over the model on space. -/
def surfaceLink (X : SlabTangle n h) :
    Canon.SurfaceStringLink (𝓡 2) fun i => (feet n h i : planeOffLines n h) :=
  (spaceLink (verticalEquiv n h X).toStringLink).toSurface

/-- **The image of a tangle under the slab map is its string link.** -/
theorem isImage_surfaceLink (X : SlabTangle n h) : (slabMap n h).IsImage X (surfaceLink X) := by
  intro i t ht
  show ((verticalEquiv n h X).strand i (projIcc (0 : ℝ) 1 zero_le_one t),
    projIcc 0 1 zero_le_one ((verticalEquiv n h X).height i (projIcc (0 : ℝ) 1 zero_le_one t))) =
      slabPoint n h (X.toFun i t)
  rw [projIcc_of_mem _ ht, ← slabPoint_spacePoint]
  exact congrArg (slabPoint n h) (spacePoint_coord _)

/-- **Tangles with isotopic string links are isotopic.** -/
theorem isIsotopic_surfaceLink_iff {X Y : SlabTangle n h} :
    (surfaceLink X).IsIsotopic (surfaceLink Y) ↔ X.IsIsotopic Y := by
  rw [← isotopic_verticalEquiv_iff, isotopic_iff_equivalent, ← equivalent_spaceLink_iff]
  exact ⟨Clasper.CylinderLink.equivalent_of_isIsotopic (fun i => (feet n h i).2)
    fun i j e => (feet n h).injective (Subtype.ext e), Clasper.CylinderLink.isIsotopic_toSurface⟩

end Links5
