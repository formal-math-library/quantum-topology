import Canon.Lemmas.RiemannSurface.BoundaryCoordinatesSumSurface
import Canon.Lemmas.RiemannSurface.SphereRoundAnnuli

/-!
# A pair of round annuli, and the surface without points

Two copies of the round annulus `1 ≤ |z| ≤ 2`, on two Riemann spheres, form a surface from two
circles to two circles, the first circles on the first sphere; the two inclusions of the sphere
carry the circles of the round annulus to those of the pair.  The surface without points is a
surface from no boundaries to no boundaries.
-/

open Set Topology OnePoint
open scoped Manifold ContDiff
open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace SphereRoundAnnulus

/-- The boundary circles of the last holes of a disjoint union are those of the second family. -/
theorem sum_boundaryParam_natAdd {n m : ℕ} (c : BoundaryCoordinates (OnePoint ℂ) n)
    (d : BoundaryCoordinates (OnePoint ℂ) m) (j : Fin m) (ζ : Circle) :
    (c.sum d).boundaryParam (Fin.natAdd n j) ζ = Sum.inr (d.boundaryParam j ζ) := by
  simp [BoundaryCoordinates.boundaryParam, BoundaryCoordinates.sum]

/-- The object with two closed boundaries. -/
abbrev twoCircles (Λ : Type*) : OpenClosedBoundary Λ := ⟨2, 0, Fin.elim0, Fin.elim0⟩

/-- The disjoint union of two Riemann spheres is a Riemann surface. -/
theorem riemannSurface_sum : RiemannSurface (OnePoint ℂ ⊕ OnePoint ℂ) where

attribute [local instance] riemannSurface_sum

/-- The hole of each closed boundary of the pair: on the sphere of the number of the boundary,
around `0` for an incoming and around `∞` for an outgoing one. -/
def pairHole : Fin 2 ⊕ Fin 2 → Fin (2 + 2) :=
  Sum.elim ![Fin.castAdd 2 0, Fin.natAdd 2 0] ![Fin.castAdd 2 1, Fin.natAdd 2 1]

/-- The pair of round annuli as a surface from two circles to two circles. -/
def pairCapped : CappedOpenClosedSurface 2 2 0 0 where
  carrier := OnePoint ℂ ⊕ OnePoint ℂ
  holes := 2 + 2
  coords := (holes 1 2 one_pos one_lt_two).sum (holes 1 2 one_pos one_lt_two)
  closed := ⟨pairHole, by decide⟩
  openHole o := isEmptyElim o
  openStart _ := 1
  openLength _ := Real.pi
  openLength_mem _ := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  openHole_not_mem o := isEmptyElim o
  disjoint_open o := isEmptyElim o
  standing x := by
    rcases x with x | x
    · refine ⟨Fin.castAdd 2 0, ?_, Or.inl ⟨(0 : Fin 2), rfl⟩⟩
      rw [connectedComponent_inl, BoundaryCoordinates.sum_point_castAdd]
      exact mem_range_self _
    · refine ⟨Fin.natAdd 2 0, ?_, Or.inl ⟨(1 : Fin 2), rfl⟩⟩
      rw [connectedComponent_inr, BoundaryCoordinates.sum_point_natAdd]
      exact mem_range_self _

/-- The pair has no free boundary. -/
theorem pairCapped_freeBoundary : pairCapped.freeBoundary = ∅ := by
  ext x
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨i, -, ⟨hi, -⟩, -⟩
  have h : ∀ i : Fin (2 + 2), ∃ c, pairHole c = i := by decide
  exact hi (h i)

/-- The pair with its empty labelling. -/
def pair (Λ : Type*) : CappedDBraneSurface (twoCircles Λ) (twoCircles Λ) where
  surface := pairCapped
  label x := (Set.eq_empty_iff_forall_notMem.1 pairCapped_freeBoundary x.1 x.2).elim
  isLocallyConstant_label _ := by
    have : IsEmpty pairCapped.freeBoundary := isEmpty_coe_sort.2 pairCapped_freeBoundary
    convert isOpen_empty using 1
    exact Set.eq_empty_of_isEmpty _
  label_start o := isEmptyElim o
  label_end o := isEmptyElim o

/-- The images of the round annulus under the two inclusions cover the pair. -/
theorem inl_union_inr_surface :
    Sum.inl '' (holes 1 2 one_pos one_lt_two).surface ∪
      Sum.inr '' (holes 1 2 one_pos one_lt_two).surface = pairCapped.coords.surface := by
  ext x
  show _ ↔ x ∈ ((holes 1 2 one_pos one_lt_two).sum (holes 1 2 one_pos one_lt_two)).surface
  rcases x with x | x
  · rw [BoundaryCoordinates.inl_mem_surface_sum_iff]
    simp
  · rw [BoundaryCoordinates.inr_mem_surface_sum_iff]
    simp

/-- The boundaries of the two annuli, numbered as those of the pair. -/
def pairIndex : (Fin 1 ⊕ Fin 0) ⊕ (Fin 1 ⊕ Fin 0) ≃ Fin 2 ⊕ Fin 0 where
  toFun := Sum.elim (fun _ => .inl 0) fun _ => .inl 1
  invFun := Sum.elim ![.inl (.inl 0), .inr (.inl 0)] Fin.elim0
  left_inv := by decide
  right_inv := by decide

/-- The surface without points, from no boundaries to no boundaries. -/
def noPoints (Λ : Type*) :
    CappedDBraneSurface (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Λ)
      ⟨0, 0, Fin.elim0, Fin.elim0⟩ :=
  letI : ChartedSpace ℂ Empty := ChartedSpace.empty ℂ Empty
  haveI : IsManifold 𝓘(ℂ) ω Empty := IsManifold.mk' _ _ _ (gr := { compatible := fun h => h.elim })
  haveI : RiemannSurface Empty := { }
  { surface :=
      { carrier := Empty
        holes := 0
        coords :=
          { point := Fin.elim0
            coord := Fin.elim0
            coord_mem := fun i => i.elim0
            point_mem := fun i => i.elim0
            coord_point := fun i => i.elim0
            closedBall_subset := fun i => i.elim0
            pairwise_disjoint := fun i => i.elim0 }
        closed := Function.Embedding.ofIsEmpty
        openHole := fun o => isEmptyElim o
        openStart := fun _ => 1
        openLength := fun _ => Real.pi
        openLength_mem := fun _ => ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
        openHole_not_mem := fun o => isEmptyElim o
        disjoint_open := fun o => isEmptyElim o
        standing := fun x => x.elim }
    label := fun x => x.1.elim
    isLocallyConstant_label := fun _ => by
      convert isOpen_empty using 1
      exact Set.eq_empty_of_forall_notMem fun x _ => x.1.elim
    label_start := fun o => isEmptyElim o
    label_end := fun o => isEmptyElim o }

/-- The surface without points has no points. -/
theorem isEmpty_noPoints (Λ : Type*) : IsEmpty (noPoints Λ).surface.carrier :=
  inferInstanceAs (IsEmpty Empty)

end SphereRoundAnnulus
