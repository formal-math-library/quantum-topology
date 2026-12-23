/-
The exterior of the trefoil less two axes as a pair of pants times a circle.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.EndMatching
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.LinkDrilling
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Trefoil.Coordinates
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Transport.Slope

/-!
# The trefoil less its axes

In the coordinates of the trefoil the pair of pants times the circle is the exterior of the
trefoil drilled along the two axes, the ends at small and large `z` being read around the axes
after integral changes of the coordinates of their tori.

## Main definitions

* `SeibergWitten.TorsionSide.Trefoil.piece`: the exterior of the trefoil.
* `SeibergWitten.TorsionSide.Trefoil.axisTubes`: the solid tori about the axes.
* `SeibergWitten.TorsionSide.Trefoil.drilling`: the drilling by the pair of pants times a circle.
* `SeibergWitten.TorsionSide.Trefoil.matching`: the coordinates of the tori changed back.

## Main results

* `SeibergWitten.TorsionSide.Trefoil.isLinear_matching`: the changes are linear.
-/

open scoped Manifold ContDiff
open Set Knot Knot.SphereTube

noncomputable section

namespace SeibergWitten.TorsionSide.Trefoil

open Unknot (S3 exchange linePoint cylinderCoordinates narrowTube)

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The exterior of the trefoil. -/
abbrev piece : TorusManifold :=
  linkPiece tube (Manifold.sphereOrientation 3)

/-! ### The axes -/

/-- In the narrow tube the second coordinate is less than half the first. -/
theorem norm_wCoord_narrowTube_lt (x : ℝ × ℂ) :
    2 * ‖wCoord (narrowTube 0 x : EuclideanSpace ℝ (Fin 4))‖ <
      ‖zCoord (narrowTube 0 x : EuclideanSpace ℝ (Fin 4))‖ := by
  rw [Unknot.narrowTube_apply, Unknot.wCoord_tubeMap, Unknot.zCoord_tubeMap, norm_mul, norm_mul,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  have h := mul_normSq_radialShrink_lt (by norm_num : (0 : ℝ) ≤ 4) x.2
  rw [Complex.normSq_eq_norm_sq] at h
  set u := ‖radialShrink 4 x.2‖
  have hu : 2 * u < 1 := by nlinarith [norm_nonneg (radialShrink 4 x.2)]
  have hc : 0 < ‖(((√(1 + u ^ 2))⁻¹ : ℝ) : ℂ)‖ :=
    norm_pos_iff.2 (Complex.ofReal_ne_zero.2 (by positivity))
  calc 2 * (‖(((√(1 + u ^ 2))⁻¹ : ℝ) : ℂ)‖ * u) = ‖(((√(1 + u ^ 2))⁻¹ : ℝ) : ℂ)‖ * (2 * u) := by
        ring
    _ < ‖(((√(1 + u ^ 2))⁻¹ : ℝ) : ℂ)‖ * 1 := mul_lt_mul_of_pos_left hu hc
    _ = _ := mul_one _

/-- In the tube of the trefoil the two coordinates are within a factor two. -/
theorem norm_coord_tube (x : ℝ × ℂ) :
    ‖zCoord (tube 0 x : EuclideanSpace ℝ (Fin 4))‖ <
        2 * ‖wCoord (tube 0 x : EuclideanSpace ℝ (Fin 4))‖ ∧
      ‖wCoord (tube 0 x : EuclideanSpace ℝ (Fin 4))‖ <
        2 * ‖zCoord (tube 0 x : EuclideanSpace ℝ (Fin 4))‖ := by
  set z := (Pants.tubeModel (Circle.exp x.1, x.2)).2
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (Pants.tubeModel_snd_ne_zero _)
  have hz : ‖z - 1‖ < 1 / 4 := Pants.norm_tubeModel_sub_one _
  have hl := norm_sub_norm_le (1 : ℂ) z
  have hu := norm_add_le (z - 1) 1
  rw [norm_one, norm_sub_rev] at hl
  rw [sub_add_cancel, norm_one] at hu
  rw [tube_apply, show angleTube x = cylinderCoordinates.coord
    ((Pants.direction z, Circle.exp x.1), Real.log ‖z‖) from rfl, place_coord, slope_apply,
    Unknot.zCoord_punctMap, Unknot.wCoord_punctMap, norm_mul, norm_mul, Circle.norm_coe,
    Circle.norm_coe, mul_one, mul_one, Complex.norm_real, Complex.norm_real, Real.exp_neg,
    Real.exp_log hz0, norm_mul, norm_inv ‖z‖, norm_norm]
  set c := ‖(√(1 + ‖z‖⁻¹ ^ 2))⁻¹‖
  have hc : 0 < c := norm_pos_iff.2 (by positivity)
  have hmul : ‖z‖ * ‖z‖⁻¹ = 1 := mul_inv_cancel₀ hz0.ne'
  constructor
  · have : 1 < 2 * ‖z‖⁻¹ := by nlinarith
    nlinarith
  · have : ‖z‖⁻¹ < 2 := by nlinarith
    nlinarith

/-- A point with one coordinate less than half the other is off the trefoil. -/
theorem mem_complement_of_lt {p : S3}
    (h : 2 * ‖wCoord (p : EuclideanSpace ℝ (Fin 4))‖ <
        ‖zCoord (p : EuclideanSpace ℝ (Fin 4))‖ ∨
      2 * ‖zCoord (p : EuclideanSpace ℝ (Fin 4))‖ <
        ‖wCoord (p : EuclideanSpace ℝ (Fin 4))‖) :
    p ∈ (Knot.torusKnot 3 2 (by decide)).complement := by
  rw [Link.mem_complement]
  intro i t ht
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have h' := norm_coord_tube (t, 0)
  rw [tube.core, ht] at h'
  rcases h with h | h <;> linarith [h'.1, h'.2]

/-- A narrow tube of one of the axes, in the sphere. -/
def axisModel : Fin 2 → Circle × ℂ → S3 :=
  ![fun q => exchange (narrowTube 0 (Complex.arg (q.1 : ℂ), q.2)),
    fun q => narrowTube 0 (Complex.arg (q.1 : ℂ), q.2)]

theorem isLocalDiffeomorph_axisModel (i : Fin 2) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (axisModel i) := by
  fin_cases i
  · exact Unknot.isLocalDiffeomorph_exchange_solid
  · exact isLocalDiffeomorph_apply_arg narrowTube 0

theorem axisModel_lt (i : Fin 2) (q : Circle × ℂ) :
    2 * ‖wCoord (axisModel i q : EuclideanSpace ℝ (Fin 4))‖ <
        ‖zCoord (axisModel i q : EuclideanSpace ℝ (Fin 4))‖ ∧ i = 1 ∨
      2 * ‖zCoord (axisModel i q : EuclideanSpace ℝ (Fin 4))‖ <
        ‖wCoord (axisModel i q : EuclideanSpace ℝ (Fin 4))‖ ∧ i = 0 := by
  fin_cases i
  · refine Or.inr ⟨?_, rfl⟩
    show 2 * ‖zCoord (exchange _ : S3).1‖ < ‖wCoord (exchange _ : S3).1‖
    rw [Unknot.zCoord_exchange, Unknot.wCoord_exchange]
    exact norm_wCoord_narrowTube_lt _
  · exact Or.inl ⟨norm_wCoord_narrowTube_lt _, rfl⟩

theorem axisModel_mem_complement (i : Fin 2) (q : Circle × ℂ) :
    axisModel i q ∈ (Knot.torusKnot 3 2 (by decide)).complement :=
  mem_complement_of_lt ((axisModel_lt i q).imp And.left And.left)

theorem injective_axisModel (i : Fin 2) : Function.Injective (axisModel i) := by
  have h : Function.Injective fun q : Circle × ℂ => narrowTube 0 (Complex.arg (q.1 : ℂ), q.2) :=
    fun p q h => by
      obtain ⟨-, hw, m, hm⟩ := narrowTube.injective h
      refine Prod.ext ?_ hw
      rw [← Circle.exp_arg p.1, ← Circle.exp_arg q.1]
      exact Circle.exp_eq_exp.2 ⟨m, by linarith⟩
  fin_cases i
  · exact exchange.injective.comp h
  · exact h

/-- **The solid tori about the axes**: first that of core class two, then that of class three. -/
def axisTubes : TorusTubes piece 2 where
  tube i := ⟨fun q => ⟨axisModel i q, axisModel_mem_complement i q⟩,
    (isLocalDiffeomorph_axisModel i).contMDiff.continuous.subtype_mk _⟩
  isOpenEmbedding_tube i := .of_comp _
    (Knot.torusKnot 3 2 (by decide)).complement.2.isOpenEmbedding_subtypeVal
    ((isLocalDiffeomorph_axisModel i).isOpenEmbedding' (injective_axisModel i))
  isLocalDiffeomorph_tube i := isLocalDiffeomorph_of_comp_left
    ((isLocalDiffeomorph_axisModel i).contMDiff.continuous.subtype_mk _)
    (Manifold.isLocalDiffeomorph_subtype_val _) (isLocalDiffeomorph_axisModel i)
  disjoint_tube i j hij := disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ => by
    have e : axisModel i p = axisModel j q := congrArg Subtype.val (hp.trans hq.symm)
    have hi := axisModel_lt i p
    have hj := axisModel_lt j q
    rw [← e] at hj
    have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 2 * u < v → 2 * v < u → False := by
      intros
      linarith
    rcases hi with ⟨hi, rfl⟩ | ⟨hi, rfl⟩ <;> rcases hj with ⟨hj, rfl⟩ | ⟨hj, rfl⟩
    · exact hij rfl
    · exact key _ _ (norm_nonneg _) (norm_nonneg _) hi hj
    · exact key _ _ (norm_nonneg _) (norm_nonneg _) hj hi
    · exact hij rfl
  disjoint_tube_torusEnd i j := disjoint_left.2 fun _ ⟨q, hq⟩ ⟨p, hp⟩ => by
    obtain rfl : j = (0 : Fin 1) := Fin.ext (Nat.lt_one_iff.1 j.2)
    have e : axisModel i q = tube 0 (Complex.arg (p.1.1 : ℂ), Real.exp (-p.2) • (p.1.2 : ℂ)) :=
      congrArg Subtype.val (hq.trans hp.symm)
    have h' := norm_coord_tube (Complex.arg (p.1.1 : ℂ), Real.exp (-p.2) • (p.1.2 : ℂ))
    rw [← e] at h'
    rcases axisModel_lt i q with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith [h'.1, h'.2]

/-! ### The drilling -/

/-- The change of coordinates at the axis of core class two. -/
def zeroSlope : TorusDiffeomorph :=
  slopeDiffeomorph 1 1 2 3 (by norm_num)

theorem slope_swap_zeroSlope_symm (q : Torus) :
    slope ((zeroSlope.symm q).2, (zeroSlope.symm q).1) = (q.2, q.1) := by
  conv_rhs => rw [← zeroSlope.apply_symm_apply q]
  obtain ⟨a, b⟩ := zeroSlope.symm q
  show slope (b, a) = ((a ^ (2 : ℤ) * b ^ (1 : ℤ)), (a ^ (3 : ℤ) * b ^ (1 : ℤ)))
  rw [slope_apply, zpow_one, zpow_ofNat, zpow_ofNat, mul_comm b, mul_comm b]

/-- The changes of coordinates of the tori: the identity at the knot. -/
def endSlope (i : Fin Pants.piece.numEnds) : TorusDiffeomorph :=
  Sum.elim (fun _ => slopeDiffeomorph 1 0 0 1 (by norm_num)) ![zeroSlope, slope]
    (Pants.endIndex.symm i)

theorem endSlope_endIndex (x : Fin 1 ⊕ Fin 2) :
    endSlope (Pants.endIndex x) =
      Sum.elim (fun _ => slopeDiffeomorph 1 0 0 1 (by norm_num)) ![zeroSlope, slope] x := by
  rw [endSlope, Equiv.symm_apply_apply]

/-- The pair of pants times the circle in the coordinates of the trefoil. -/
abbrev drilled : TorusManifold :=
  Pants.piece.reparam fun i => (endSlope i).symm

theorem place_val_mem_complement (x : Pants.piece.carrier) :
    place x.1 ∈ (Knot.torusKnot 3 2 (by decide)).complement := by
  rw [Link.mem_complement]
  intro i t ht
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [← tube.core, tube_apply] at ht
  exact x.2 (mem_iUnion.2 ⟨0, (Circle.exp t, 0), rfl, injective_place ht⟩)

/-- The inclusion of the drilled piece. -/
def drilledIncl : C(drilled.carrier, piece.carrier) :=
  ⟨fun x : Pants.piece.carrier => ⟨place x.1, place_val_mem_complement x⟩,
    (place.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem isLocalDiffeomorph_place_val :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun x : Pants.piece.carrier => place x.1 :=
  isLocalDiffeomorph_place.comp' (Manifold.isLocalDiffeomorph_subtype_val Pants.tubes.complement)

theorem isLocalDiffeomorph_drilledIncl :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ drilledIncl :=
  isLocalDiffeomorph_of_comp_left drilledIncl.continuous
    (Manifold.isLocalDiffeomorph_subtype_val _) isLocalDiffeomorph_place_val

/-- The inclusion preserves the orientation. -/
theorem preserves_drilledIncl :
    drilled.orientation.Preserves piece.orientation drilledIncl := by
  have hval : piece.orientation.Preserves (Manifold.sphereOrientation 3) Subtype.val :=
    (Manifold.sphereOrientation 3).restrictOpens_preserves _
  refine preserves_of_comp_left (G := closedPiece (Manifold.sphereOrientation 3))
    (g := ⟨Subtype.val, continuous_subtype_val⟩) isLocalDiffeomorph_drilledIncl
    (Manifold.isLocalDiffeomorph_subtype_val _) hval ?_
  exact preserves_place.comp
    (Unknot.cylinder.orientation.restrictOpens_preserves Pants.tubes.complement)
    (isLocalDiffeomorph_place.contMDiff.mdifferentiable (by simp))
    ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞)
      Pants.tubes.complement).contMDiff.mdifferentiable (by simp))

theorem range_drilledIncl : range drilledIncl = axisTubes.coreSetᶜ := by
  refine Subset.antisymm ?_ fun p hp => ?_
  · rintro _ ⟨x, rfl⟩ h
    obtain ⟨i, ⟨a, w⟩, hw, e⟩ := mem_iUnion.1 h
    obtain rfl : w = 0 := hw
    obtain ⟨r, hr⟩ := cylinderCoordinates.coord.surjective x.1
    have e' : axisModel i (a, 0) = linePoint (slope r.1, r.2) := by
      rw [← place_coord]
      exact (congrArg Subtype.val e).trans (congrArg place hr.symm)
    fin_cases i
    · have h0 := congrArg (fun s : S3 => zCoord (s : EuclideanSpace ℝ (Fin 4))) e'
      refine Unknot.zCoord_punctMap_ne_zero (slope r.1, r.2) (h0.symm.trans ?_)
      show zCoord (exchange (narrowTube 0 (_, (0 : ℂ))) : S3).1 = 0
      rw [Unknot.zCoord_exchange, Unknot.narrowTube_apply, radialShrink_zero,
        Unknot.wCoord_tubeMap, mul_zero]
    · have h0 := congrArg (fun s : S3 => wCoord (s : EuclideanSpace ℝ (Fin 4))) e'
      refine Unknot.wCoord_punctMap_ne_zero (slope r.1, r.2) (h0.symm.trans ?_)
      show wCoord (narrowTube 0 (_, (0 : ℂ))).1 = 0
      rw [Unknot.narrowTube_apply, radialShrink_zero, Unknot.wCoord_tubeMap, mul_zero]
  · have hw : wCoord (p.1 : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun hw => by
      have hz : zCoord (p.1 : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun hz => by
        simpa [hz, hw] using Unknot.norm_sq_add_norm_sq p.1
      obtain ⟨t, v, ht⟩ := Unknot.exists_tubeMap_eq hz
      have hv : v = 0 := by
        rw [← ht, Unknot.wCoord_tubeMap] at hw
        exact (mul_eq_zero.1 hw).resolve_left (Complex.ofReal_ne_zero.2 (by positivity))
      refine hp (mem_iUnion.2 ⟨1, (Circle.exp t, 0), rfl, Subtype.ext ?_⟩)
      show narrowTube 0 (Complex.arg (Circle.exp t : ℂ), 0) = p.1
      rw [narrowTube.apply_arg_exp, Unknot.narrowTube_apply, radialShrink_zero, ← hv, ht]
    have hz : zCoord (p.1 : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun hz => by
      obtain ⟨t, v, ht⟩ := Unknot.exists_tubeMap_eq (x := exchange p.1)
        (by rw [Unknot.zCoord_exchange]; exact hw)
      have hv : v = 0 := by
        have h := Unknot.wCoord_exchange p.1
        rw [hz, ← ht, Unknot.wCoord_tubeMap] at h
        exact (mul_eq_zero.1 h).resolve_left (Complex.ofReal_ne_zero.2 (by positivity))
      refine hp (mem_iUnion.2 ⟨0, (Circle.exp t, 0), rfl, Subtype.ext ?_⟩)
      show exchange (narrowTube 0 (Complex.arg (Circle.exp t : ℂ), 0)) = p.1
      rw [narrowTube.apply_arg_exp, Unknot.narrowTube_apply, radialShrink_zero, ← hv, ht,
        Unknot.exchange_exchange]
    obtain ⟨r, hr⟩ := Unknot.exists_punctMap_eq hz hw
    have hx : place (cylinderCoordinates.coord (slope.symm r.1, r.2)) = p.1 := by
      rw [place_coord, slope.apply_symm_apply]
      exact hr
    refine ⟨⟨cylinderCoordinates.coord (slope.symm r.1, r.2), fun h => ?_⟩, Subtype.ext hx⟩
    obtain ⟨i, ⟨a, w⟩, hw0, e⟩ := mem_iUnion.1 h
    obtain rfl : w = 0 := hw0
    refine (Link.mem_complement _ _).1 p.2 0 (Complex.arg (a : ℂ)) ?_
    rw [← tube.core, tube_apply, ← hx, ← e]
    exact congrArg (fun b => place (Pants.tube (b, 0))) (Circle.exp_arg a)

theorem drilledIncl_torusEnd (x : Fin 2 ⊕ Fin 1) (p : Torus × ℝ) :
    drilledIncl (drilled.torusEnd (Pants.endIndex x.swap) p) = axisTubes.endMap x p := by
  refine Subtype.ext ?_
  show place (Pants.piece.torusEnd (Pants.endIndex x.swap)
    ((endSlope (Pants.endIndex x.swap)).symm p.1, p.2)).1 = _
  rw [endSlope_endIndex, Pants.val_torusEnd_endIndex]
  obtain ⟨⟨c, d⟩, t⟩ := p
  rcases x with x | x
  · fin_cases x
    · show place (Unknot.cylinder.torusEnd (cylinderCoordinates.ends 1)
        (zeroSlope.symm (c, d), t)) =
          exchange (narrowTube 0 (Complex.arg (c : ℂ), Real.exp (-t) • (d : ℂ)))
      rw [cylinderCoordinates.torusEnd_ends, place_coord,
        show narrowTube 0 (Complex.arg (c : ℂ), Real.exp (-t) • (d : ℂ)) =
          punctMap narrowTube 0 ((c, d), t) from rfl,
        Unknot.punctMap_narrowTube, Unknot.exchange_punctMap]
      exact congrArg (fun r => linePoint (r, -Unknot.height t)) (slope_swap_zeroSlope_symm (c, d))
    · show place (Unknot.cylinder.torusEnd (cylinderCoordinates.ends 0)
        (slope.symm (c, d), t)) = narrowTube 0 (Complex.arg (c : ℂ), Real.exp (-t) • (d : ℂ))
      rw [cylinderCoordinates.torusEnd_ends, place_coord,
        show narrowTube 0 (Complex.arg (c : ℂ), Real.exp (-t) • (d : ℂ)) =
          punctMap narrowTube 0 ((c, d), t) from rfl, Unknot.punctMap_narrowTube]
      exact congrArg (fun r => linePoint (r, Unknot.height t)) (slope.apply_symm_apply (c, d))
  · obtain rfl : x = 0 := Subsingleton.elim _ _
    have h1 : (slopeDiffeomorph 1 0 0 1 (by norm_num)).symm (c, d) = (c, d) := by
      show (c ^ (1 : ℤ) * d ^ (-0 : ℤ), c ^ (-0 : ℤ) * d ^ (1 : ℤ)) = (c, d)
      simp
    show place (Pants.tube (coreCoordinates ((slopeDiffeomorph 1 0 0 1 (by norm_num)).symm
      (c, d), t))) = place (angleTube (Complex.arg (c : ℂ), Real.exp (-t) • (d : ℂ)))
    rw [h1, angleTube, Circle.exp_arg]
    rfl

/-- **The exterior of the trefoil drilled along the two axes.** -/
def drilling : Drilling axisTubes drilled where
  incl := drilledIncl
  isOpenEmbedding_incl := isLocalDiffeomorph_drilledIncl.isOpenEmbedding' fun _ _ h =>
    Subtype.val_injective (injective_place (congrArg Subtype.val h :))
  isLocalDiffeomorph_incl := isLocalDiffeomorph_drilledIncl
  preserves_incl := preserves_drilledIncl
  range_incl := range_drilledIncl
  endEquiv := (Equiv.sumComm _ _).trans Pants.endIndex
  incl_torusEnd := drilledIncl_torusEnd

/-- **The coordinates of the tori changed back.** -/
def matching : EndMatching drilled Pants.piece where
  diffeo := Diffeomorph.refl (𝓡 3) Pants.piece.carrier ∞
  preserves := Manifold.Orientation.preserves_diffeomorph_refl _
  ends := Equiv.refl _
  torusMap := endSlope
  diffeo_torusEnd i q s _ :=
    congrArg (fun r => Pants.piece.torusEnd i (r, s)) ((endSlope i).symm_apply_apply q)

/-- The changes of coordinates are linear. -/
theorem isLinear_matching : ∃ L, matching.IsLinear L :=
  EndMatching.exists_isLinear_of_slope _ fun i => by
    obtain ⟨x, rfl⟩ := Pants.endIndex.surjective i
    show ∃ (p q r s : ℤ) (h : s * p - q * r = 1),
      endSlope (Pants.endIndex x) = slopeDiffeomorph p q r s h
    rw [endSlope_endIndex]
    rcases x with x | x <;> fin_cases x
    exacts [⟨1, 0, 0, 1, by norm_num, rfl⟩, ⟨1, 1, 2, 3, by norm_num, rfl⟩,
      ⟨3, 2, 1, 1, by norm_num, rfl⟩]

end SeibergWitten.TorsionSide.Trefoil

end
