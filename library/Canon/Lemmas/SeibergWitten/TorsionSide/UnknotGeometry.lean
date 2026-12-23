/-
The exterior of the unknot as a product of a torus and a line with one end filled.
-/
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Kirby.BraidExterior.BraidPiece
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.CylinderGluing
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.DrillFilling
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.LinkDrilling
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.SurgeryDrilling
import Canon.Lemmas.SeibergWitten.TorsionSide.UnknotGeometry.Tubes

/-!
# The exterior of the unknot

The complement of the unknot with a narrow tube, drilled along a tube of the axis, is the product
of a torus and the line.  So the complement is that product with one end filled, the core being
a meridian; and the narrow tube is chosen for the closure of the braid on one strand.

## Main definitions

* `SeibergWitten.TorsionSide.Unknot.piece`: the complement of the unknot with the narrow tube.
* `SeibergWitten.TorsionSide.Unknot.cylinder`: that piece drilled along the axis.
* `SeibergWitten.TorsionSide.Unknot.filling`: the filling of the one to the other.
* `SeibergWitten.TorsionSide.Unknot.cylinderCoordinates`: its product coordinates.
* `SeibergWitten.TorsionSide.Unknot.closure`: closures of braids with tubes, the narrow tube
  for the braid on one strand.

## Main results

* `SeibergWitten.TorsionSide.Unknot.core_filling`: the core is the meridian.
* `SeibergWitten.TorsionSide.Unknot.closure_one`: at the braid on one strand it is the piece.
-/

open scoped Manifold ContDiff
open Set Metric Knot Knot.SphereTube SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide.Unknot

/-- A point is off the unknot when its second coordinate is not zero. -/
theorem mem_complement_of_wCoord_ne_zero {x : S3}
    (h : wCoord (x : EuclideanSpace ℝ (Fin 4)) ≠ 0) : x ∈ Knot.unknot.toSphere.complement := by
  rw [Link.mem_complement]
  rintro i t rfl
  refine h ?_
  rw [← narrowTube.core, narrowTube_apply, radialShrink_zero, wCoord_tubeMap, mul_zero]

/-- A point off the unknot has its second coordinate not zero. -/
theorem wCoord_ne_zero (x : Knot.unknot.toSphere.complement) :
    wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun h => by
  have hz : zCoord ((x : S3) : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun hz => by
    simpa [hz, h] using norm_sq_add_norm_sq (x : S3)
  obtain ⟨t, v, hx⟩ := exists_tubeMap_eq hz
  have hv : v = 0 := by
    rw [← hx, wCoord_tubeMap] at h
    exact (mul_eq_zero.1 h).resolve_left (Complex.ofReal_ne_zero.2 (by positivity))
  refine (Link.mem_complement _ _).1 x.2 0 t ?_
  rw [← narrowTube.core, narrowTube_apply, radialShrink_zero, ← hv]
  exact hx

/-- The complement of the unknot with its narrow tube. -/
abbrev piece : TorusManifold :=
  linkPiece narrowTube (Manifold.sphereOrientation 3)

theorem isLocalDiffeomorph_exchange_solid :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞
      fun q : Circle × ℂ => exchange (narrowTube 0 (Complex.arg (q.1 : ℂ), q.2)) := fun q =>
  IsLocalDiffeomorphAt.comp (𝓡 3) S3 (isLocalDiffeomorph_apply_arg narrowTube 0 q)
    (exchange.isLocalDiffeomorph _)

theorem exchange_solid_mem_complement (q : Circle × ℂ) :
    exchange (narrowTube 0 (Complex.arg (q.1 : ℂ), q.2)) ∈ Knot.unknot.toSphere.complement :=
  mem_complement_of_wCoord_ne_zero (by
    rw [wCoord_exchange, narrowTube_apply]
    exact zCoord_tubeMap_ne_zero _ _)

/-- The solid torus around the axis. -/
def axisTube : C(Circle × ℂ, piece.carrier) :=
  ⟨fun q => ⟨_, exchange_solid_mem_complement q⟩,
    isLocalDiffeomorph_exchange_solid.contMDiff.continuous.subtype_mk _⟩

theorem coe_axisTube (q : Circle × ℂ) :
    (axisTube q).1 = exchange (narrowTube 0 (Complex.arg (q.1 : ℂ), q.2)) :=
  rfl

theorem isLocalDiffeomorph_axisTube :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ axisTube :=
  isLocalDiffeomorph_of_comp_left axisTube.continuous
    (Manifold.isLocalDiffeomorph_subtype_val _) isLocalDiffeomorph_exchange_solid

/-- The solid torus around the axis, away from the end. -/
def axisTubes : TorusTubes piece 1 where
  tube _ := axisTube
  isOpenEmbedding_tube _ := isLocalDiffeomorph_axisTube.isOpenEmbedding' fun p q h => by
    obtain ⟨-, hw, m, hm⟩ := narrowTube.injective (exchange.injective (congrArg Subtype.val h))
    refine Prod.ext ?_ hw
    rw [← Circle.exp_arg p.1, ← Circle.exp_arg q.1]
    exact Circle.exp_eq_exp.2 ⟨m, by linarith⟩
  isLocalDiffeomorph_tube _ := isLocalDiffeomorph_axisTube
  disjoint_tube i j h := absurd (Subsingleton.elim i j) h
  disjoint_tube_torusEnd _ j := disjoint_left.2 fun _ ⟨q, hq⟩ ⟨p, hp⟩ => by
    have e : exchange (narrowTube 0 (Complex.arg (q.1 : ℂ), q.2)) = punctMap narrowTube j p :=
      congrArg Subtype.val (hq.trans hp.symm)
    have h1 := two_mul_norm_wCoord_narrowTube 0 (Complex.arg (q.1 : ℂ), q.2)
    have h2 := two_mul_norm_wCoord_narrowTube j
      (Complex.arg (p.1.1 : ℂ), Real.exp (-p.2) • (p.1.2 : ℂ))
    rw [← zCoord_exchange (narrowTube 0 (Complex.arg (q.1 : ℂ), q.2)),
      ← wCoord_exchange (narrowTube 0 (Complex.arg (q.1 : ℂ), q.2)), e] at h1
    simp only [punctMap] at h1
    linarith [norm_nonneg (zCoord (narrowTube j
      (Complex.arg (p.1.1 : ℂ), Real.exp (-p.2) • (p.1.2 : ℂ)) : EuclideanSpace ℝ (Fin 4)))]

/-- The piece drilled along the axis. -/
abbrev cylinder : TorusManifold :=
  axisTubes.drill

/-- **The product of a torus and the line fills to the exterior of the unknot.** -/
def filling : TorusFilling cylinder piece :=
  (Drilling.drill axisTubes).filling (Drilling.refl axisTubes.tail)

theorem linePoint_mem_complement (p : Torus × ℝ) :
    linePoint p ∈ Knot.unknot.toSphere.complement :=
  mem_complement_of_wCoord_ne_zero (wCoord_punctMap_ne_zero p)

theorem linePoint_notMem_coreSet (p : Torus × ℝ) :
    (⟨linePoint p, linePoint_mem_complement p⟩ : piece.carrier) ∉ axisTubes.coreSet := fun h => by
  obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 h
  refine zCoord_punctMap_ne_zero p ?_
  have e' : exchange (narrowTube 0 (Complex.arg (q.1 : ℂ), q.2)) = linePoint p :=
    congrArg Subtype.val e
  rw [← e', zCoord_exchange, show q.2 = 0 from hq, narrowTube_apply, radialShrink_zero,
    wCoord_tubeMap, mul_zero]

/-- The coordinates of the drilled piece. -/
def cylinderMap : C(Torus × ℝ, cylinder.carrier) :=
  ⟨fun p => ⟨⟨linePoint p, linePoint_mem_complement p⟩, linePoint_notMem_coreSet p⟩,
    ((isLocalDiffeomorph_punctMap (tube 0) 0).contMDiff.continuous.subtype_mk _).subtype_mk _⟩

theorem isLocalDiffeomorph_cylinderMap :
    IsLocalDiffeomorph endModel (𝓡 3) ∞ cylinderMap :=
  isLocalDiffeomorph_of_comp_left cylinderMap.continuous
    (Manifold.isLocalDiffeomorph_subtype_val axisTubes.complement)
    (isLocalDiffeomorph_of_comp_left (continuous_subtype_val.comp cylinderMap.continuous)
      (Manifold.isLocalDiffeomorph_subtype_val _) (isLocalDiffeomorph_punctMap (tube 0) 0))

theorem bijective_cylinderMap : Function.Bijective cylinderMap := by
  refine ⟨fun p q h => (punctMap_injective (i := 0) (j := 0) (tube 0)
    (congrArg (fun z : axisTubes.complement =>
      z.1.1) h)).2, ?_⟩
  rintro ⟨⟨x, hx⟩, hxc⟩
  have hz : zCoord (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun hz => by
    obtain ⟨t, v, ht⟩ := exists_tubeMap_eq (x := exchange x)
      (by rw [zCoord_exchange]; exact wCoord_ne_zero ⟨x, hx⟩)
    have hv : v = 0 := by
      have h := wCoord_exchange x
      rw [hz, ← ht, wCoord_tubeMap] at h
      exact (mul_eq_zero.1 h).resolve_left (Complex.ofReal_ne_zero.2 (by positivity))
    refine hxc (mem_iUnion.2 ⟨0, (Circle.exp t, 0), rfl, Subtype.ext ?_⟩)
    show exchange (narrowTube 0 (Complex.arg (Circle.exp t : ℂ), 0)) = x
    rw [narrowTube.apply_arg_exp, narrowTube_apply, radialShrink_zero, ← hv, ht,
      exchange_exchange]
  obtain ⟨p, hp⟩ := exists_punctMap_eq hz (wCoord_ne_zero ⟨x, hx⟩)
  exact ⟨p, Subtype.ext (Subtype.ext hp)⟩

/-- **The drilled piece is the product of a torus and the line.** -/
def cylinderCoordinates : cylinder.CylinderCoordinates where
  coord := isLocalDiffeomorph_cylinderMap.diffeomorphOfBijective bijective_cylinderMap
  ends := (Equiv.swap (0 : Fin 2) 1).trans (finCongr rfl)
  torusMap := ![Diffeomorph.refl _ _ _, Diffeomorph.prodComm _ _ _ _ _]
  height := ![height, fun t => -height t]
  contDiff_height k := by
    fin_cases k
    · exact contDiff_height
    · exact contDiff_height.neg
  deriv_height_pos := deriv_height_pos
  deriv_height_neg t := by
    show deriv (fun t => -height t) t < 0
    rw [deriv.fun_neg]
    exact neg_neg_of_pos (deriv_height_pos t)
  upper := Real.log 2
  lower := -Real.log 2
  lower_lt_upper := neg_lt_self (Real.log_pos one_lt_two)
  range_height_upper := range_height
  range_height_lower := by
    show range (Neg.neg ∘ height) = _
    rw [range_comp, range_height, image_neg_Ioi]
  torusEnd_ends k p := by
    refine Subtype.ext (Subtype.ext ?_)
    obtain ⟨⟨a, b⟩, t⟩ := p
    fin_cases k
    · exact punctMap_narrowTube ((a, b), t)
    · show exchange (punctMap narrowTube 0 ((a, b), t)) = linePoint ((b, a), -height t)
      rw [punctMap_narrowTube, exchange_punctMap]

/-- The coordinates of its two tori are automorphisms. -/
theorem torusMap_cylinderCoordinates_mul (k : Fin 2) (a b : Torus) :
    cylinderCoordinates.torusMap k (a * b) =
      cylinderCoordinates.torusMap k a * cylinderCoordinates.torusMap k b := by
  fin_cases k <;> rfl

instance : Nonempty cylinder.carrier :=
  ⟨cylinderMap Classical.ofNonempty⟩

theorem connectedSpace_cylinder : ConnectedSpace cylinder.carrier :=
  bijective_cylinderMap.2.connectedSpace cylinderMap.continuous

theorem pathConnectedSpace_piece : PathConnectedSpace piece.carrier :=
  have : PathConnectedSpace cylinder.carrier :=
    bijective_cylinderMap.2.pathConnectedSpace cylinderMap.continuous
  filling.pathConnectedSpace

/-- **The core of the filling is the meridian** of the unknot. -/
theorem core_filling : filling.core = narrowTube.pieceMeridian 0 := by
  have hsolid : filling.solidTorus = axisTube :=
    (Drilling.refl axisTubes.tail).incl_comp_firstTube
  rw [Tube.pieceMeridian_eq, ← integralH1.map_comp_apply, TorusFilling.core, hsolid]
  refine congrArg piece.classMap (LinearMap.congr_fun (integralH1.map_eq_of_homotopic ?_) _)
  let r : ℝ := Real.exp (height 0)
  have hmem : ∀ x : unitInterval × Circle,
      exchange (tubeMap 0 (Complex.arg (x.2 : ℂ), (((x.1 : ℝ) * r : ℝ) : ℂ))) ∈
        Knot.unknot.toSphere.complement := fun x =>
    mem_complement_of_wCoord_ne_zero (by
      rw [wCoord_exchange]
      exact zCoord_tubeMap_ne_zero _ _)
  have hcont : Continuous fun x : unitInterval × Circle =>
      exchange (tubeMap 0 (Complex.arg (x.2 : ℂ), (((x.1 : ℝ) * r : ℝ) : ℂ))) :=
    exchange.continuous.comp ((isLocalDiffeomorph_apply_arg (tube 0) 0).contMDiff.continuous.comp
      (f := fun x : unitInterval × Circle => (x.2, (((x.1 : ℝ) * r : ℝ) : ℂ))) (by fun_prop))
  refine ⟨{ toFun := fun x => ⟨_, hmem x⟩
            continuous_toFun := hcont.subtype_mk _
            map_zero_left := fun z => Subtype.ext ?_
            map_one_left := fun z => Subtype.ext ?_ }⟩
  · show exchange (tubeMap 0 (Complex.arg (z : ℂ), (((0 : ℝ) * r : ℝ) : ℂ))) =
      exchange (narrowTube 0 (Complex.arg (z : ℂ), 0))
    rw [narrowTube_apply, radialShrink_zero, zero_mul, Complex.ofReal_zero]
  · show exchange (tubeMap 0 (Complex.arg (z : ℂ), (((1 : ℝ) * r : ℝ) : ℂ))) =
      punctMap narrowTube 0 ((1, z), 0)
    rw [punctMap_narrowTube, show linePoint ((1, z), height 0) =
      exchange (linePoint ((z, 1), -height 0)) by rw [exchange_punctMap, neg_neg]]
    refine congrArg exchange ?_
    show _ = tubeMap 0 (Complex.arg (z : ℂ), Real.exp (- -height 0) • ((1 : Circle) : ℂ))
    rw [one_mul, neg_neg, Circle.coe_one, Complex.real_smul, mul_one]

/-- A class which is one on the meridian is admissible on the piece and, through the filling, on
the product. -/
theorem isAdmissible_cylinder (c : piece.H →+ ℤ) (hc : c (narrowTube.pieceMeridian 0) = 1) :
    piece.IsAdmissible c ∧ cylinder.IsAdmissible (c.comp filling.inclH) := by
  have h : piece.IsAdmissible c :=
    narrowTube.isAdmissible_of_pieceMeridian c fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [hc]
      exact one_ne_zero
  exact ⟨h, (filling.isAdmissible_comp_iff c).2 ⟨h, by rw [core_filling, hc]; exact one_ne_zero⟩⟩

/-- The narrow tube, as the tube of a closure of the braid on one strand. -/
def closureTube : Braid.ClosureTube (1 : Braid.BraidGroup 1) :=
  ⟨1, Knot.unknot, Braid.ClosedBraid.isClosure_one_unknot, narrowTube,
    preservesOrientation_narrowTube⟩

open Classical in
/-- A closure with a tube of each padded braid, the narrow one for the braid on one strand. -/
def closure (x : Σ n, Braid.BraidGroup n) : Braid.ClosureTube (Braid.padStrand x).2 :=
  Function.update Braid.closureTube ⟨1, 1⟩ closureTube x

/-- At the braid on one strand the chosen closure has the narrow tube. -/
theorem closure_one : closure ⟨1, 1⟩ = closureTube := by
  classical exact Function.update_self ..

end SeibergWitten.TorsionSide.Unknot

end
