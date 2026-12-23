/-
Finitely many circles as a closed oriented manifold of dimension one.
-/
import Canon.Bordism.Circle
import Canon.Bordism.Empty
import Canon.Lemmas.Bordism.MorsePeel
import Canon.Lemmas.Manifold.DiscreteCopies
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.PreservesId

/-!
# Finitely many circles

The outgoing end of a planar surface bounded by `n` circles is the manifold `Fin n × Circle`,
oriented copy by copy as the circle.

## Main definitions and results

* `TopologicalFour.Lasagna.circles n`: this closed oriented manifold.
* `TopologicalFour.Lasagna.circleCylinder`: the inclusion of a copy of the half-infinite cylinder
  into the one over the `n` circles, an orientation-preserving local diffeomorphism.
* `TopologicalFour.Lasagna.card_connectedComponents_circles`: there are `n` components.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace TopologicalFour.Lasagna

/-- The closed oriented manifold made of `n` circles, each with the counterclockwise
orientation. -/
def circles (n : ℕ) : BordismB.ClosedOrientedManifold 1 :=
  letI := Manifold.copiesChartedSpace (Fin n) (EuclideanSpace ℝ (Fin 1)) Circle
  haveI : IsManifold (𝓡 1) ∞ (Fin n × Circle) := Manifold.isManifold_copies
  { carrier := Fin n × Circle
    orientation := Surface.circleOrientation.comap Prod.snd Manifold.contMDiff_snd_copies
      fun p => (Manifold.isLocalDiffeomorphAt_snd_copies p).bijective_mfderiv
        (one_ne_zero : (1 : WithTop ℕ∞) ≠ 0) }

variable {n : ℕ}

/-- The point with the angle `θ` of the `j`-th circle. -/
def circlePoint (j : Fin n) (z : Circle) : (circles n).carrier := (j, z)

/-- The number of the circle of a point. -/
def circleIndex (p : (circles n).carrier) : Fin n := p.1

/-- The point of its circle of a point of the `n` circles. -/
def circleAngle (p : (circles n).carrier) : Circle := p.2

@[simp] theorem circleIndex_circlePoint (j : Fin n) (z : Circle) :
    circleIndex (circlePoint j z) = j := rfl

@[simp] theorem circleAngle_circlePoint (j : Fin n) (z : Circle) :
    circleAngle (circlePoint j z) = z := rfl

theorem circlePoint_circleIndex (p : (circles n).carrier) :
    circlePoint (circleIndex p) (circleAngle p) = p := rfl

theorem continuous_circlePoint (j : Fin n) : Continuous (circlePoint j) :=
  (Manifold.isOpenEmbedding_copy (ι := Fin n) (M := Circle) j).continuous

theorem continuous_circleIndex : Continuous (circleIndex (n := n)) :=
  (continuous_fst : Continuous (Prod.fst : Fin n × Circle → Fin n))

theorem contMDiff_circleAngle : ContMDiff (𝓡 1) (𝓡 1) ∞ (circleAngle (n := n)) :=
  Manifold.contMDiff_snd_copies (ι := Fin n) (M := Circle)

theorem isLocalDiffeomorphAt_circlePoint (j : Fin n) (z : Circle) :
    IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ (circlePoint j) z :=
  Manifold.isLocalDiffeomorphAt_copy j z

/-- The angle preserves the orientations. -/
theorem preserves_circleAngle :
    (circles n).orientation.Preserves Surface.circleOrientation (circleAngle (n := n)) :=
  letI := Manifold.copiesChartedSpace (Fin n) (EuclideanSpace ℝ (Fin 1)) Circle
  haveI : IsManifold (𝓡 1) ∞ (Fin n × Circle) := Manifold.isManifold_copies
  Manifold.Orientation.preserves_comap Surface.circleOrientation Prod.snd
    Manifold.contMDiff_snd_copies fun p =>
      (Manifold.isLocalDiffeomorphAt_snd_copies p).bijective_mfderiv
        (one_ne_zero : (1 : WithTop ℕ∞) ≠ 0)

/-- The inclusion of the `j`-th circle preserves the orientations. -/
theorem preserves_circlePoint (j : Fin n) :
    Surface.circleOrientation.Preserves (circles n).orientation (circlePoint j) := fun z =>
  Manifold.Orientation.PreservesAt.of_comp_left (g := circleAngle)
    (preserves_circleAngle (circlePoint j z))
    (Surface.circleOrientation.preservesAt_id z)
    ((contMDiff_circleAngle _).mdifferentiableAt (by simp))
    ((isLocalDiffeomorphAt_circlePoint j z).mdifferentiableAt (by simp))

/-- The inclusion of the half-infinite cylinder over the `j`-th circle. -/
def circleCylinder (j : Fin n) (p : EuclideanHalfSpace 1 × Circle) :
    EuclideanHalfSpace 1 × (circles n).carrier := (p.1, circlePoint j p.2)

theorem isLocalDiffeomorph_circleCylinder (j : Fin n) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞ (circleCylinder j) := fun p =>
  IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph p.1)
    (isLocalDiffeomorphAt_circlePoint j p.2)

theorem preserves_circleCylinder (j : Fin n) :
    (BordismB.halfLine.prod Surface.circleOrientation).Preserves
      (BordismB.halfLine.prod (circles n).orientation) (circleCylinder j) :=
  Manifold.Orientation.Preserves.prodMap (fun x => BordismB.halfLine.preservesAt_id x) (preserves_circlePoint j) mdifferentiable_id fun z =>
    (isLocalDiffeomorphAt_circlePoint j z).mdifferentiableAt (by simp)

instance (n : ℕ) [NeZero n] : Nonempty (circles n).carrier := ⟨circlePoint 0 1⟩

/-- The component of a point of the `n` circles is its circle. -/
theorem connectedComponent_eq_range (p : (circles n).carrier) :
    connectedComponent p = range (circlePoint (circleIndex p)) := by
  refine Subset.antisymm (fun q hq => ⟨circleAngle q, ?_⟩)
    ((isPreconnected_range (continuous_circlePoint _)).subset_connectedComponent
      ⟨circleAngle p, rfl⟩)
  have h : circleIndex q = circleIndex p :=
    (isPreconnected_connectedComponent.image _ continuous_circleIndex.continuousOn).subsingleton
      (mem_image_of_mem _ hq) (mem_image_of_mem _ mem_connectedComponent)
  rw [← h]
  rfl

/-- The components of the `n` circles are numbered by `Fin n`. -/
def circlesComponents (n : ℕ) : Fin n ≃ ConnectedComponents (circles n).carrier :=
  Equiv.ofBijective (fun j => ConnectedComponents.mk (circlePoint j 1)) <| by
    refine ⟨fun i j h => ?_, fun c => ?_⟩
    · have h1 : circlePoint j (1 : Circle) ∈ connectedComponent (circlePoint i 1) := by
        rw [ConnectedComponents.coe_eq_coe.1 h]
        exact mem_connectedComponent
      rw [connectedComponent_eq_range] at h1
      obtain ⟨z, hz⟩ := h1
      exact (congrArg circleIndex hz :)
    · obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
      refine ⟨circleIndex p, (ConnectedComponents.coe_eq_coe'.2 ?_)⟩
      rw [connectedComponent_eq_range]
      exact ⟨1, rfl⟩

theorem card_connectedComponents_circles (n : ℕ) :
    Nat.card (ConnectedComponents (circles n).carrier) = n := by
  rw [← Nat.card_congr (circlesComponents n), Nat.card_fin]

end TopologicalFour.Lasagna
