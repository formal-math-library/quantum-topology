/-
The fibre surface of the trefoil as a witness for the strong slope conjecture.
-/
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Slope.TrefoilSeifertSlope
import Canon.Lemmas.Surface.EulerType
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.TopManifold.SubmanifoldBoundary
import Canon.Surface.BoundaryComponents

/-!
# The Euler characteristic and the boundary of the fibre surface of the trefoil

The level `-i` of the angle map in the exterior of the trefoil is a deformation retract of the
level in the complement, which is the open Milnor fibre, a torus with one puncture.  So its Euler
characteristic is `-1`.  Its boundary is the parallel, one circle.

## Main results

* `Knot.TrefoilAngle.eulerCharacteristic_fibre`: the Euler characteristic is `-1`.
* `Knot.TrefoilAngle.numBoundaryComponents_fibre`: there is one boundary circle.
-/

open scoped Manifold ContDiff
open Set Metric Topology Real Knot.TorusKnotTube

noncomputable section

namespace Knot.TrefoilAngle

open Knot.Milnor

variable (h : Int.gcd 2 3 = 1)

/-- Shrinking towards the exterior keeps the angle map. -/
theorem angleMap_shrink {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {x y : ↥((zeroSet 2 3)ᶜ)}
    (hy : y.1 = (trefoilTube h).shrink s x.1) : angleMap h y = angleMap h x := by
  by_cases hex : ∃ p, trefoilTube h 0 p = x.1
  swap
  · refine congrArg (angleMap h) (Subtype.ext (hy.trans ((trefoilTube h).shrink_of_forall_ne s
      fun i p hp => hex ⟨p, ?_⟩)))
    rwa [Subsingleton.elim i 0] at hp
  obtain ⟨⟨t, w⟩, hp⟩ := hex
  rw [← hp, Tube.shrink_apply] at hy
  rcases le_or_gt s ‖w‖ with hw | hw
  · rw [Tube.radial_max_of_le hw, hp] at hy
    exact congrArg (angleMap h) (Subtype.ext hy)
  · have hw0 : w ≠ 0 := fun h0 => x.2 (hp ▸ (tube_mem_zeroSet_iff h).2 h0)
    have hs : 0 < s := (norm_nonneg w).trans_lt hw
    have hn : ‖Tube.radial (fun r => max r s) w‖ = s := by
      rw [Tube.norm_radial_max hs0 hw0, max_eq_right hw.le]
    refine Circle.ext ?_
    rw [coe_angleMap_tube h hy.symm (by rw [hn]; linarith),
      coe_angleMap_tube h hp (by linarith), hn, Tube.radial, max_eq_right hw.le, Complex.real_smul]
    push_cast
    have : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    field_simp

/-- The surface is a deformation retract of the level of the angle map in the complement. -/
def fibreEquivLevel : ContinuousMap.HomotopyEquiv (fibre h) ↥(angleMap h ⁻¹' {base}) where
  toFun := ⟨fun z => ⟨incl h z.1, z.2⟩,
    ((incl h).continuous.comp continuous_subtype_val).subtype_mk _⟩
  invFun := ⟨fun z => ⟨retract h z.1, (proj_retract h z.1).trans z.2⟩,
    ((retract h).continuous.comp continuous_subtype_val).subtype_mk _⟩
  left_inv := by
    convert ContinuousMap.Homotopic.refl (ContinuousMap.id (fibre h))
    ext1 z
    exact Subtype.ext (retract_incl h z.1)
  right_inv := by
    have hmem : ∀ (s : unitInterval) (z : ↥(angleMap h ⁻¹' {base})),
        (trefoilTube h).shrink s z.1.1 ∈ (zeroSet 2 3)ᶜ := fun s z => by
      have := (trefoilTube h).shrink_mem_complement s.2.1 (mem_complement_of_notMem_zeroSet h z.1)
      exact fun hz => this ((congrArg (_ ∈ ·) (carrier_eq_zeroSet h)).mpr hz)
    have hc : Continuous fun q : unitInterval × ↥(angleMap h ⁻¹' {base}) =>
        (trefoilTube h).shrink q.1 q.2.1.1 :=
      continuous_iff_continuousAt.2 fun q =>
        ContinuousAt.comp (g := fun r : unitInterval × _ => (trefoilTube h).shrink r.1 r.2)
          (f := fun r : unitInterval × ↥(angleMap h ⁻¹' {base}) => (r.1, r.2.1.1))
          ((trefoilTube h).continuousAt_shrink q.1
            (mem_complement_of_notMem_zeroSet h q.2.1))
          (continuous_fst.prodMk
            (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).continuousAt
    refine ContinuousMap.Homotopic.symm ⟨⟨⟨fun q => ⟨⟨_, hmem q.1 q.2⟩,
      (angleMap_shrink h q.1.2.1 q.1.2.2 (x := q.2.1) rfl).trans q.2.2⟩,
      (hc.subtype_mk _).subtype_mk _⟩, fun z => ?_, fun z => ?_⟩⟩
    · exact Subtype.ext (Subtype.ext ((trefoilTube h).shrink_zero z.1.1))
    · rfl

/-- A point of the open Milnor fibre is one of the closed fibre off the zero set. -/
theorem mem_milnorFibre_iff (θ : Circle) (x : ↥((zeroSet 2 3)ᶜ)) :
    milnorMap 2 3 x = θ ↔ x.1 ∈ closedFibre 2 3 θ := by
  constructor
  · intro hx
    have : x.1 ∈ closedFibre 2 3 θ \ zeroSet 2 3 := by
      rw [closedFibre_diff_zeroSet]
      exact mem_image_of_mem _ hx
    exact this.1
  · intro hx
    have h1 : x.1 ∈ closedFibre 2 3 θ \ zeroSet 2 3 := ⟨hx, x.2⟩
    rw [closedFibre_diff_zeroSet] at h1
    obtain ⟨y, hy, hyx⟩ := h1
    rwa [Subtype.ext hyx] at hy

/-- The planar points of the closed Milnor fibre are those off the zero set. -/
theorem isPlanarAt_closedFibre_iff (θ : Circle) (x : ↥(closedFibre 2 3 θ)) :
    Surface.IsPlanarAt x ↔ x.1 ∉ zeroSet 2 3 := by
  rw [← not_isPlanarAt_closedFibre_iff (by norm_num) (by norm_num) θ x, not_not]

/-- The open Milnor fibre is the set of planar points of the closed one. -/
def milnorFibreHomeomorph (θ : Circle) :
    {y : ↥((zeroSet 2 3)ᶜ) // milnorMap 2 3 y = θ} ≃ₜ
      {x : ↥(closedFibre 2 3 θ) // Surface.IsPlanarAt x} where
  toFun z := ⟨⟨z.1.1, (mem_milnorFibre_iff θ z.1).1 z.2⟩,
    (isPlanarAt_closedFibre_iff θ _).2 z.1.2⟩
  invFun x := ⟨⟨x.1.1, (isPlanarAt_closedFibre_iff θ x.1).1 x.2⟩,
    (mem_milnorFibre_iff θ _).2 x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

/-- The level of the angle map in the complement is the open Milnor fibre. -/
def levelHomeomorph :
    ↥(angleMap h ⁻¹' {base}) ≃ₜ {x : ↥(closedFibre 2 3 base) // Surface.IsPlanarAt x} :=
  ((straighten h).subtype (q := fun y => milnorMap 2 3 y = base) fun y =>
    Iff.of_eq (congrArg (· = base) (angleMap_eq_milnorMap_flow h y))).trans
    (milnorFibreHomeomorph base)

/-- The Euler characteristic of the surface is `-1`. -/
theorem eulerCharacteristic_fibre : AlgebraicTopology.eulerCharacteristic ↥(fibre h) = -1 := by
  rw [AlgebraicTopology.eulerCharacteristic_eq_of_homotopyEquiv (fibreEquivLevel h),
    AlgebraicTopology.eulerCharacteristic_congr (levelHomeomorph h),
    ((isOfType_closedFibre_of_coprime (p := 2) (q := 3) (by norm_num) (by norm_num) h
      base).setOf_isPlanarAt).eulerCharacteristic_eq_of_punctured]
  norm_num

/-- The boundary of the surface is one circle. -/
theorem numBoundaryComponents_fibre : Surface.numBoundaryComponents ↥(fibre h) = 1 := by
  unfold Surface.numBoundaryComponents
  rw [(isProperSubmanifold_fibre h).boundary_subtype, (trefoilTube h).boundary_exterior_knot]
  have hS : IsConnected (Subtype.val ⁻¹' (Subtype.val ⁻¹' (trefoilTube h).boundaryTorus 0) :
      Set (fibre h)) := by
    have hemb : IsInducing fun z : fibre h => (z.1.1 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      IsInducing.subtypeVal.comp IsInducing.subtypeVal
    refine ⟨?_, hemb.isPreconnected_image.1 ?_⟩
    · obtain ⟨⟨x, hx, hxy⟩, hT⟩ := (fibre_inter_boundaryTorus h).ge (mem_range_self (0 : ℝ))
      exact ⟨⟨x, hx⟩, by rwa [mem_preimage, mem_preimage, hxy]⟩
    · convert (((trefoilTube h).parallel 0).isConnected_range 0).isPreconnected using 1
      rw [← fibre_inter_boundaryTorus h]
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z.1, z.2, rfl⟩, hz⟩
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩
        exact ⟨⟨x, hx⟩, hy, rfl⟩
  have := Subtype.connectedSpace hS
  exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩

end Knot.TrefoilAngle
