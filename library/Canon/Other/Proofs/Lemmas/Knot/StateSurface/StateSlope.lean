import Canon.Other.Proofs.Lemmas.Knot.MirrorSurface
import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.SignCount
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.MeridianModel
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Parity
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Spine
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.StraightTube
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Sweep
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CrossinglessSlope

/-!
# The boundary slopes of semi-adequate diagrams of knots

The surface of the all-`A` state of an `A`-adequate knot diagram is essential and its slope is
`writhe - c = -2 c₋`; by mirroring, a `B`-adequate one has the slope `2 c₊`.

## Main results

* `Canon.LinkDiagram.Represents.neg_two_numNegative_mem_boundarySlopes`
* `Canon.LinkDiagram.Represents.two_numPositive_mem_boundarySlopes`
-/

noncomputable section

open Set Filter Topology
open scoped Real

namespace Canon

namespace StateSurface.Crossings

variable {D : LinkDiagram} {K : Knot} (X : Crossings D K.1)

include X in
/-- The surface of the all-`A` state of an `A`-adequate knot diagram with crossings gives the
boundary slope `-2 c₋`. -/
theorem neg_two_numNegative_mem_boundarySlopes [Nonempty (Fin D.numCrossings)]
    (hP : D.toUnorientedDiagram.IsPlanar) (hA : D.toUnorientedDiagram.IsAAdequate)
    (hconn : D.toUnorientedDiagram.IsConnected) :
    ((-2 * D.numNegative : ℚ) : OnePoint ℚ) ∈ boundarySlopes K.1.sphereImage := by
  have : Subsingleton (Fin K.1.numComponents) := by
    rw [show K.1.numComponents = 1 from K.2]; infer_instance
  have hfree : ∀ i, ∃ x, X.comp x = i :=
    fun i => ⟨(Classical.arbitrary _, true), Subsingleton.elim _ _⟩
  have hpc := X.isPathConnected_openStateSurface hfree hA hconn
  obtain ⟨δ, ⟨⟨e, he, hsweep, hdeg⟩, heven⟩, hδ⟩ := (((X.eventually_exists_sweep hfree).and
    (X.eventually_map_loop_eq_one hfree (X.stateCircle_cornerSlot_ne hfree hA) hpc)).and
      self_mem_nhdsWithin).exists
  have hδ : (0 : ℝ) < δ := hδ
  -- the directions turn once back for each crossing
  set d : ℤ := -(D.numCrossings : ℤ)
  obtain ⟨η, hη⟩ := hdeg 1 one_pos
  let u₀ : C(Circle, Circle) := ⟨fun z => Circle.exp (η z) * z ^ d, by fun_prop⟩
  have hd : (⟨fun z => z ^ d, by fun_prop⟩ : C(Circle, Circle)).Homotopic u₀ :=
    ⟨{  toFun := fun p => Circle.exp ((p.1 : ℝ) * η p.2) * p.2 ^ d
        continuous_toFun := by fun_prop
        map_zero_left := fun z => by simp
        map_one_left := fun z => by simp [u₀] }⟩
  -- the tube in whose discs the surface is a ray
  obtain ⟨ε, hε, hN⟩ := Metric.continuousAt_iff.1
    (slopeGauge.continuous.continuousAt (x := (0 : ℂ))) (min δ (1 / 2)) (lt_min hδ one_half_pos)
  obtain ⟨f, -, hsmall, hf0, ⟨δ', hδ', rfl⟩, hdir, hf, τ, hτf, hτ, ho, hsf, hK⟩ :=
    X.exists_seifertTube_straight slopeGauge he one_pos (u₀ := u₀) (fun z => (hη z).symm) hd
      (lt_min hε hδ)
  set f := slopeGauge.straightening e δ' (-D.writhe - d) with hfdef
  have hgauge : ∀ p, slopeGauge (f p).2 ≤ min δ (1 / 2) := fun p => by
    have h := hN (x := (f p).2) (by simpa using (hsmall p).2.trans_le (min_le_left _ _))
    rw [Real.dist_eq, slopeGauge.map_zero, sub_zero] at h
    exact (le_abs_self _).trans h.le
  let u : C(Circle, Circle) := ⟨fun z => z ^ (D.writhe + d), by fun_prop⟩
  have hray : ∀ (z : Circle) (w : ℂ), ‖w‖ < 2 →
      (toSphereThree (X.ribbonMap (f (z, w))) ∈ planeHeightToSphere '' X.stateSurface ↔
        w = ‖w‖ * (u z : ℂ)) := by
    intro z w _
    have hT : toSphereThree (X.ribbonMap (f (z, w))) ∈ planeHeightToSphere '' X.stateSurface ↔
        f (z, w) ∈ X.sweptSet :=
      ⟨fun ⟨q, hq, e⟩ => by
        show planeHeightHomeomorph.symm _ ∈ X.stateSurface
        rw [← toSphereThree_injective e, planeHeightHomeomorph.symm_apply_apply]
        exact hq,
      fun h => ⟨_, h, congrArg toSphereThree (planeHeightHomeomorph.apply_symm_apply _)⟩⟩
    rw [hT]
    rcases eq_or_ne w 0 with rfl | hw
    · simp [hf0, X.zero_mem_sweptSet hfree]
    obtain ⟨hne, hiff⟩ := hdir z w hw
    have hfw : f (z, w) = (z, (f (z, w)).2) := Prod.ext (hsmall (z, w)).1 rfl
    conv_lhs => rw [hfw]
    rw [hsweep z _ hne ((hgauge (z, w)).trans (min_le_left _ _)), hiff, ← Circle.coe_inj,
        Gauge.coe_direction hw,
      div_eq_iff (by simpa using hw), mul_comm]
    exact Iff.rfl
  have hslope := mem_boundarySlopes_of_spatialSurface (K := K) (X.isCompact_stateSurface hfree)
    hτ ho hsf hK hf hτf (m := D.writhe + d) (u := u) (.refl _) hray
    (fun q hq => X.exists_flatChart hfree hq) hpc
    (X.injective_map_openSurfaceMap hfree hP hA hconn) ?hmer ?heven
  case hmer =>
    exact X.eq_zero_of_straightened_meridian hfree hP hA hconn (min_le_right δ (1 / 2))
      (fun z x hx h => hsweep z x hx (h.trans (min_le_left _ _))) hδ' _ hgauge hf hτf hK
      (u := u) (fun z => by simp [u, add_comm]) hray
  case heven =>
    refine fun z ℓ hℓ φ => heven z ℓ (fun t => ?_) φ
    refine ⟨(f (Circle.exp (2 * π * t), u (Circle.exp (2 * π * t)))).2,
      (hsmall _).2.trans_le (min_le_right _ _), ?_⟩
    refine toSphereThree_injective ((hℓ t).trans ?_)
    rw [hτf]
    exact congrArg (fun p => toSphereThree (X.ribbonMap p)) (Prod.ext (hsmall _).1 rfl)
  convert hslope using 3
  have h : (D.numPositive : ℚ) + D.numNegative = D.numCrossings := by
    exact_mod_cast D.numPositive_add_numNegative
  simp only [d, LinkDiagram.writhe_eq_sub]
  push_cast
  linarith

end StateSurface.Crossings

namespace LinkDiagram.Represents

variable {D : LinkDiagram} {K : Knot}

/-- An `A`-adequate diagram of a knot has the boundary slope `-2 c₋`. -/
theorem neg_two_numNegative_mem_boundarySlopes (hD : D.Represents K.1) (hA : D.IsAAdequate) :
    ((-2 * D.numNegative : ℚ) : OnePoint ℚ) ∈ boundarySlopes K.1.sphereImage := by
  rcases Nat.eq_zero_or_pos D.numCrossings with h | h
  · exact hD.neg_two_numNegative_mem_of_numCrossings_eq_zero h
  · have : Nonempty (Fin D.numCrossings) := ⟨⟨0, h⟩⟩
    obtain ⟨K', hiso, ⟨X⟩⟩ := StateSurface.exists_crossings K hD
    exact boundarySlopes_eq_of_isIsotopic hiso ▸ X.neg_two_numNegative_mem_boundarySlopes
      hD.choose_spec.2.isPlanar hA (hD.isKnotDiagram_iff.2 K.2).isConnected

/-- A `B`-adequate diagram of a knot has the boundary slope `2 c₊`. -/
theorem two_numPositive_mem_boundarySlopes (hD : D.Represents K.1) (hB : D.IsBAdequate) :
    ((2 * D.numPositive : ℚ) : OnePoint ℚ) ∈ boundarySlopes K.1.sphereImage := by
  have h := neg_mem_boundarySlopes_mirror
    (neg_two_numNegative_mem_boundarySlopes (K := ⟨K.1.mirror, K.2⟩) hD.mirror
      (isAAdequate_mirror_iff.2 hB))
  simpa [Link.mirror_mirror, numNegative_mirror] using h

end LinkDiagram.Represents

end Canon

end
