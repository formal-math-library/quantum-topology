import Canon.Lemmas.Checks.Homfly.FramedPolynomial
import Canon.Lemmas.Checks.Homfly.PlaneDiagrams
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Homfly.LinkInvariant
import Canon.LinkPoly.FramedHomfly

/-!
# The framed HOMFLY polynomial of framed links and of diagrams

The value of a framed link over a region of the plane that the proofs use
(`Homfly.planeInvariant`) is the value of the official framed HOMFLY polynomial on every diagram
whose blackboard framing gives the framed link, and every framed link over the plane has such a
diagram. It is also the value of the official linear form on the skein of three-space.
-/

noncomputable section

open Set Homfly
open Diagram (PD PlaneDiagram)
open scoped Manifold

namespace Published3.Links.FramedHomfly

/-- A framed link over a region of the plane is one over the plane. -/
theorem isSurfaceTangle_univ {F : Set ℂ} {L : FramedCurves} (h : IsSurfaceTangle F ∅ ∅ L) :
    IsSurfaceTangle univ ∅ ∅ L :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun _ _ _ => by simp [thickening],
    fun _ _ => by simp [thickening], h.2.2.2.2.2.2.2⟩

/-- A framed link over a region of the plane, as a framed link over the plane. -/
def toPlane {F : Set ℂ} (L : ClosedLink F) : ClosedLink (univ : Set ℂ) :=
  ⟨L.1, isSurfaceTangle_univ L.2⟩

/-- The oriented code `(P, o)` is a diagram of the framed link `L` over the plane with the
blackboard framing: up to isotopy `L` is a framed link of three-space with the vertical field, and
`(P, o)` is the code of its projection. -/
def IsFramedDiagram (P : PD) (o : P.Orientation) (L : ClosedLink (univ : Set ℂ)) : Prop :=
  ∃ (m : ℕ) (D : PlaneDiagram m) (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m),
    P.Presents o D ∧ D.IsProjectionOf K.toLink ∧ K.IsBlackboard ∧
      Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle univ ∅ ∅)) L = Quot.mk _ (ofFramedLink K)

/-- Every framed link over the plane has a diagram with the blackboard framing. -/
theorem exists_isFramedDiagram (L : ClosedLink (univ : Set ℂ)) :
    ∃ (P : PD) (o : P.Orientation), IsFramedDiagram P o L := by
  obtain ⟨m, D, K, hD, hK, hL⟩ := Checks.HomflyDiagrams.exists_isProjectionOf L
  obtain ⟨P, o, hP⟩ := PD.exists_presents D
  exact ⟨P, o, m, D, K, hP, hD, hK, hL⟩

variable {R : Type*} [CommRing R]

/-- The code of a plane diagram is empty exactly when the diagram has no component. -/
theorem numCrossings_add_loops_eq_zero_iff {P : PD} {o : P.Orientation} {m : ℕ}
    {D : PlaneDiagram m} (h : P.Presents o D) : P.numCrossings + P.loops = 0 ↔ m = 0 := by
  rw [h.numCrossings_eq, h.loops_eq, PlaneDiagram.crossingNumber, Nat.add_eq_zero_iff,
    Set.ncard_eq_zero D.finite_crossings]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hm
    have : NeZero m := ⟨hm⟩
    have : Nonempty {i : Fin m // ∀ t, D i t ∉ D.crossings} := ⟨0, by simp [h1]⟩
    exact Nat.card_pos.ne' h2
  · rintro rfl
    exact ⟨Set.eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => i.elim0, by simp⟩

/-- The value of a framed link over a region of the plane is the value of the framed HOMFLY
polynomial on each of its diagrams with the blackboard framing. -/
theorem planeInvariant_agreement (x v z : Rˣ) {X : (Σ D : PD, D.Orientation) → R}
    (hX : LinkPoly.IsFramedHomfly x v z X) {F : Set ℂ} (L : ClosedLink F) {P : PD}
    {o : P.Orientation} (h : IsFramedDiagram P o (toPlane L)) :
    planeInvariant x v z.isUnit L = X ⟨P, o⟩ := by
  obtain ⟨m, D, K, hP, hD, hK, hL⟩ := h
  obtain ⟨G, hG, hG0, hG1⟩ := hX
  have h1 : planeInvariant x v z.isUnit L = planeInvariant x v z.isUnit (ofFramedLink K) :=
    congrArg (Quot.lift (planeInvariant x v z.isUnit)
      fun _ _ h => planeInvariant_eq_of_isotopic x v z.isUnit h) hL
  have h2 : planeInvariant x v z.isUnit (ofFramedLink K) =
      ((x * v⁻¹) ^ P.writhe o : Rˣ) * linkValue v z.isUnit K.toLink := by
    rw [planeInvariant, Checks.HomflyDiagrams.writhe_ofFramedLink hD hK, hP.writhe_eq,
      Checks.HomflyDiagrams.link_ofFramedLink]
    rfl
  rw [h1, h2]
  rcases m with _ | k
  · have h0 := (numCrossings_add_loops_eq_zero_iff hP).2 rfl
    have : IsEmpty P.Crossing := ⟨fun c => by
      have := c.isLt
      omega⟩
    rw [hG0 P o h0, show K.toLink = Knot.unlink 0 from Knot.Link.ext fun i => i.elim0,
      linkValue_unlink_zero, PD.writhe, Fintype.sum_empty, zpow_zero, Units.val_one, mul_one]
  · obtain ⟨Q, hQ, hQG⟩ := exists_isHomflyPolynomial_of_isHomflyPT z.isUnit.isRegular.left hG
    rw [linkValue_eq_mul_homfly v z.isUnit hQ, hG1 P o
      fun h => absurd ((numCrossings_add_loops_eq_zero_iff hP).1 h) k.succ_ne_zero,
      hQG k K.toLink.toSphere ⟨P, o⟩ (hP.isDiagramOf hD).toSphere,
      show z.isUnit.unit = z from Units.ext rfl]
    ring

/-- The value of a framed link over a region of the plane is the value of the official linear form
on its class in the skein of three-space. -/
theorem planeInvariant_agreement_skein (x v : Rˣ) {z : R} (hz : IsUnit z)
    {X : ClosedSkein (univ : Set ℂ) x v z →ₗ[R] R} (hX : IsFramedHomflyPolynomial x v z X)
    {F : Set ℂ} (L : ClosedLink F) :
    planeInvariant x v hz L = X (ClosedSkein.mk x v z (toPlane L)) :=
  (Checks.FramedHomfly.apply_mk hz hX (toPlane L)).symm

end Published3.Links.FramedHomfly
