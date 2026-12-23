/-
A pair of pants times a circle as a piece with torus ends.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Pants.Turns
import Canon.Lemmas.SeibergWitten.TorsionSide.UnknotGeometry
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A pair of pants times a circle

The product of a torus and a line is the circle times the plane less `0`; drilled along the
circle over `1` it is the circle times the plane less `0` and `1`.  Its ends lie over
`‖z - 1‖ < 1/4`, `‖z‖ < 1/2` and `2 < ‖z‖`.

## Main definitions

* `SeibergWitten.TorsionSide.Pants.piece`: the piece.
* `SeibergWitten.TorsionSide.Pants.plane`: its coordinates in the circle times the plane.
* `SeibergWitten.TorsionSide.Pants.filling`: the filling of the end over `1` by the product of
  the torus and the line.

## Main results

* `SeibergWitten.TorsionSide.Pants.range_plane`: the range of the coordinates.
* `SeibergWitten.TorsionSide.Pants.plane_tubeEnd`, `SeibergWitten.TorsionSide.Pants.plane_zeroEnd`,
  `SeibergWitten.TorsionSide.Pants.plane_farEnd`: the ends.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace SeibergWitten.TorsionSide.Pants

attribute [local instance] finrank_real_complex_fact'

/-- The exchange of the circles and the reversal of the line. -/
def flip : Diffeomorph endModel endModel (Torus × ℝ) (Torus × ℝ) ∞ :=
  (Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞).prodCongr
    (ContinuousLinearEquiv.neg ℝ).toDiffeomorph

theorem flip_apply (p : Torus × ℝ) : flip p = ((p.1.2, p.1.1), -p.2) :=
  rfl

/-- The circle times the plane as coordinates of the product of the torus and the line: the
circle is the second one, and `0` lies towards the filled end of the exterior of the unknot. -/
def cylinderPlane : C(Unknot.cylinder.carrier, Circle × ℂ) :=
  coreCoordinates.comp ⟨Unknot.cylinderCoordinates.coord.symm.trans flip,
    (Unknot.cylinderCoordinates.coord.symm.trans flip).continuous⟩

theorem cylinderPlane_coord (p : Torus × ℝ) :
    cylinderPlane (Unknot.cylinderCoordinates.coord p) =
      coreCoordinates ((p.1.2, p.1.1), -p.2) := by
  rw [← flip_apply]
  exact congrArg (fun q => coreCoordinates (flip q))
    (Unknot.cylinderCoordinates.coord.symm_apply_apply p)

theorem isLocalDiffeomorph_cylinderPlane :
    IsLocalDiffeomorph (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ cylinderPlane :=
  isLocalDiffeomorph_coreCoordinates.comp'
    (Unknot.cylinderCoordinates.coord.symm.trans flip).isLocalDiffeomorph

theorem injective_cylinderPlane : Function.Injective cylinderPlane :=
  injective_coreCoordinates.comp (Unknot.cylinderCoordinates.coord.symm.trans flip).injective

theorem range_cylinderPlane : range cylinderPlane = {q | q.2 ≠ 0} :=
  (Function.Surjective.range_comp
    (f := ⇑(Unknot.cylinderCoordinates.coord.symm.trans flip))
    (Unknot.cylinderCoordinates.coord.symm.trans flip).surjective coreCoordinates).trans
    range_coreCoordinates

theorem isOpenEmbedding_cylinderPlane : Topology.IsOpenEmbedding cylinderPlane :=
  isLocalDiffeomorph_cylinderPlane.isOpenEmbedding' injective_cylinderPlane

/-- The open disc about `1` of radius `1/4` in coordinates of the plane, times the circle. -/
def tubeModel : C(Circle × ℂ, Circle × ℂ) :=
  ⟨fun q => (q.1, OpenPartialHomeomorph.univBall (1 : ℂ) (1 / 4) q.2), continuous_fst.prodMk
    ((OpenPartialHomeomorph.continuous_univBall _ _).comp continuous_snd)⟩

theorem norm_tubeModel_sub_one (q : Circle × ℂ) : ‖(tubeModel q).2 - 1‖ < 1 / 4 := by
  rw [← dist_eq_norm, ← mem_ball]
  rw [← OpenPartialHomeomorph.univBall_target (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)]
  exact (OpenPartialHomeomorph.univBall (1 : ℂ) (1 / 4)).map_source (by simp)

theorem tubeModel_snd_ne_zero (q : Circle × ℂ) : (tubeModel q).2 ≠ 0 := fun h => by
  have := norm_tubeModel_sub_one q
  rw [h, zero_sub, norm_neg, norm_one] at this
  norm_num at this

theorem tubeModel_snd_eq_one_iff (q : Circle × ℂ) : (tubeModel q).2 = 1 ↔ q.2 = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [tubeModel, h]⟩
  refine (OpenPartialHomeomorph.univBall (1 : ℂ) (1 / 4)).injOn (by simp) (by simp) ?_
  rw [OpenPartialHomeomorph.univBall_apply_zero]
  exact h

theorem range_tubeModel : range tubeModel = {q | ‖q.2 - 1‖ < 1 / 4} := by
  refine Subset.antisymm (range_subset_iff.2 norm_tubeModel_sub_one) fun q hq => ?_
  have hq' : q.2 ∈ (OpenPartialHomeomorph.univBall (1 : ℂ) (1 / 4)).target := by
    rw [OpenPartialHomeomorph.univBall_target _ (by norm_num), mem_ball, dist_eq_norm]
    exact hq
  exact ⟨(q.1, (OpenPartialHomeomorph.univBall (1 : ℂ) (1 / 4)).symm q.2),
    Prod.ext rfl ((OpenPartialHomeomorph.univBall (1 : ℂ) (1 / 4)).right_inv hq')⟩

/-- A point of the small disc has its direction from `1` in that of the plane. -/
theorem direction_tubeModel_sub_one (q : Circle × ℂ) :
    direction ((tubeModel q).2 - 1) = direction q.2 := by
  have h : ∃ r : ℝ, 0 < r ∧ (tubeModel q).2 - 1 = r • q.2 := by
    refine ⟨1 / 4 * (√(1 + ‖q.2‖ ^ 2))⁻¹, by positivity, ?_⟩
    show OpenPartialHomeomorph.univBall (1 : ℂ) (1 / 4) q.2 - 1 = _
    rw [OpenPartialHomeomorph.univBall, dif_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    simp [OpenPartialHomeomorph.univUnitBall_apply, mul_smul]
  obtain ⟨r, hr, h⟩ := h
  rw [h, direction, direction, Complex.real_smul, Complex.arg_real_mul _ hr]

theorem isLocalDiffeomorph_tubeModel :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ tubeModel := by
  let Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞ :=
    { toPartialEquiv := (OpenPartialHomeomorph.univBall (1 : ℂ) (1 / 4)).toPartialEquiv
      open_source := (OpenPartialHomeomorph.univBall (1 : ℂ) (1 / 4)).open_source
      open_target := (OpenPartialHomeomorph.univBall (1 : ℂ) (1 / 4)).open_target
      contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
      contMDiffOn_invFun := by
        rw [OpenPartialHomeomorph.univBall_target _ (by norm_num : (0 : ℝ) < 1 / 4)]
        exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn }
  have h : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (OpenPartialHomeomorph.univBall (1 : ℂ) (1 / 4)) :=
    fun w => ⟨Φ, (OpenPartialHomeomorph.univBall_source (1 : ℂ) (1 / 4)).ge (mem_univ w),
      fun _ _ => rfl⟩
  exact (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph.prodMap' h

/-- A point of the product of the torus and the line over a point of the circle times the plane
less zero. -/
private def point (q : Circle × ℂ) : Unknot.cylinder.carrier :=
  Unknot.cylinderCoordinates.coord ((direction q.2, q.1), Real.log ‖q.2‖)

private theorem cylinderPlane_point {q : Circle × ℂ} (hq : q.2 ≠ 0) :
    cylinderPlane (point q) = q := by
  rw [point, cylinderPlane_coord]
  refine Prod.ext rfl ?_
  show Real.exp (- -Real.log ‖q.2‖) • (direction q.2 : ℂ) = q.2
  rw [neg_neg, Real.exp_log (norm_pos_iff.2 hq), norm_smul_direction]

/-- The solid torus around the circle over `1`. -/
def tube : C(Circle × ℂ, Unknot.cylinder.carrier) :=
  ⟨fun q => point (tubeModel q), by
    rw [isOpenEmbedding_cylinderPlane.isInducing.continuous_iff]
    exact tubeModel.continuous.congr fun q => (cylinderPlane_point (tubeModel_snd_ne_zero q)).symm⟩

theorem cylinderPlane_tube (q : Circle × ℂ) : cylinderPlane (tube q) = tubeModel q :=
  cylinderPlane_point (tubeModel_snd_ne_zero q)

theorem isLocalDiffeomorph_tube : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ tube :=
  isLocalDiffeomorph_of_comp_left tube.continuous isLocalDiffeomorph_cylinderPlane
    (by rw [show cylinderPlane ∘ tube = tubeModel from funext cylinderPlane_tube]
        exact isLocalDiffeomorph_tubeModel)

/-- The height of the end over small `z`. -/
def zeroHeight (t : ℝ) : ℝ :=
  -Unknot.cylinderCoordinates.height 1 t

/-- The height of the end over large `z`. -/
def farHeight (t : ℝ) : ℝ :=
  -Unknot.cylinderCoordinates.height 0 t

theorem log_two_lt_zeroHeight (t : ℝ) : Real.log 2 < zeroHeight t := by
  have h : Unknot.cylinderCoordinates.height 1 t < -Real.log 2 :=
    Unknot.cylinderCoordinates.range_height_lower.le (mem_range_self t)
  rw [zeroHeight]
  linarith

theorem farHeight_lt_neg_log_two (t : ℝ) : farHeight t < -Real.log 2 := by
  have h : Real.log 2 < Unknot.cylinderCoordinates.height 0 t :=
    Unknot.cylinderCoordinates.range_height_upper.le (mem_range_self t)
  rw [farHeight]
  linarith

theorem exp_neg_zeroHeight_lt (t : ℝ) : Real.exp (-zeroHeight t) < 1 / 2 :=
  calc Real.exp (-zeroHeight t) < Real.exp (-Real.log 2) :=
        Real.exp_lt_exp.2 (by linarith [log_two_lt_zeroHeight t])
    _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log two_pos, one_div]

theorem two_lt_exp_neg_farHeight (t : ℝ) : 2 < Real.exp (-farHeight t) :=
  calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
    _ < Real.exp (-farHeight t) := Real.exp_lt_exp.2 (by linarith [farHeight_lt_neg_log_two t])

/-- The two ends lie in `2 < ‖z‖` and in `‖z‖ < 1/2`. -/
theorem norm_cylinderPlane_torusEnd (k : Fin 2) (p : Torus × ℝ) :
    ‖(cylinderPlane (Unknot.cylinder.torusEnd (Unknot.cylinderCoordinates.ends k) p)).2‖ < 1 / 2 ∨
      2 < ‖(cylinderPlane
        (Unknot.cylinder.torusEnd (Unknot.cylinderCoordinates.ends k) p)).2‖ := by
  rw [Unknot.cylinderCoordinates.torusEnd_ends, cylinderPlane_coord, norm_snd_coreCoordinates]
  fin_cases k
  · exact Or.inr (two_lt_exp_neg_farHeight p.2)
  · exact Or.inl (exp_neg_zeroHeight_lt p.2)

/-- The solid torus, away from the two ends. -/
def tubes : TorusTubes Unknot.cylinder 1 where
  tube _ := tube
  isOpenEmbedding_tube _ := isLocalDiffeomorph_tube.isOpenEmbedding' fun p q h => by
    have h' := congrArg cylinderPlane h
    rw [cylinderPlane_tube, cylinderPlane_tube] at h'
    refine Prod.ext ?_ ?_
    · exact (congrArg Prod.fst h' : _)
    · exact (OpenPartialHomeomorph.univBall (1 : ℂ) (1 / 4)).injOn (by simp) (by simp)
        (congrArg Prod.snd h')
  isLocalDiffeomorph_tube _ := isLocalDiffeomorph_tube
  disjoint_tube i j h := absurd (Subsingleton.elim i j) h
  disjoint_tube_torusEnd _ j := disjoint_left.2 fun _ ⟨q, hq⟩ ⟨p, hp⟩ => by
    obtain ⟨k, rfl⟩ := Unknot.cylinderCoordinates.ends.surjective j
    have e : tubeModel q =
        cylinderPlane (Unknot.cylinder.torusEnd (Unknot.cylinderCoordinates.ends k) p) := by
      rw [hp, ← hq, cylinderPlane_tube]
    have h1 := norm_tubeModel_sub_one q
    have h2 := norm_cylinderPlane_torusEnd k p
    rw [← e] at h2
    have h3 := norm_sub_norm_le (1 : ℂ) (tubeModel q).2
    have h4 := norm_add_le ((tubeModel q).2 - 1) 1
    rw [norm_one, norm_sub_rev] at h3
    rw [sub_add_cancel, norm_one] at h4
    rcases h2 with h2 | h2 <;> linarith

/-- **A pair of pants times a circle.** -/
abbrev piece : TorusManifold :=
  tubes.drill

/-- **The product of the torus and the line is the piece filled at the end over `1`.** -/
def filling : TorusFilling piece Unknot.cylinder :=
  (Drilling.drill tubes).filling (Drilling.refl tubes.tail)

/-- **The coordinates of the piece.** -/
def plane : C(piece.carrier, Circle × ℂ) :=
  cylinderPlane.comp ⟨Subtype.val, continuous_subtype_val⟩

theorem isLocalDiffeomorph_plane :
    IsLocalDiffeomorph (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ plane :=
  isLocalDiffeomorph_cylinderPlane.comp'
    (Manifold.isLocalDiffeomorph_subtype_val tubes.complement)

theorem injective_plane : Function.Injective plane :=
  injective_cylinderPlane.comp Subtype.val_injective

theorem isOpenEmbedding_plane : Topology.IsOpenEmbedding plane :=
  isLocalDiffeomorph_plane.isOpenEmbedding' injective_plane

theorem range_plane : range plane = {q | q.2 ≠ 0 ∧ q.2 ≠ 1} := by
  ext q
  constructor
  · rintro ⟨⟨x, hx⟩, rfl⟩
    refine ⟨range_cylinderPlane.le (mem_range_self x), fun h => hx ?_⟩
    obtain ⟨r, hr⟩ := range_tubeModel.ge (show ‖(cylinderPlane x).2 - 1‖ < 1 / 4 by
      rw [show (cylinderPlane x).2 = 1 from h, sub_self, norm_zero]; norm_num)
    refine mem_iUnion.2 ⟨0, r, (tubeModel_snd_eq_one_iff r).1 (by rw [hr]; exact h), ?_⟩
    exact injective_cylinderPlane ((cylinderPlane_tube r).trans hr)
  · rintro ⟨h0, h1⟩
    obtain ⟨x, rfl⟩ := range_cylinderPlane.ge h0
    refine ⟨⟨x, fun hx => ?_⟩, rfl⟩
    obtain ⟨i, r, hr, rfl⟩ := mem_iUnion.1 hx
    exact h1 (by rw [show tubes.tube i r = tube r from rfl, cylinderPlane_tube]
                 exact (tubeModel_snd_eq_one_iff r).2 hr)

/-- The three ends: over `1`, over small and over large `z`. -/
def endIndex : Fin 1 ⊕ Fin 2 ≃ Fin piece.numEnds :=
  (Equiv.sumCongr (Equiv.refl _)
    ((Equiv.swap 0 1).trans Unknot.cylinderCoordinates.ends)).trans finSumFinEquiv

theorem val_torusEnd_endIndex (x : Fin 1 ⊕ Fin 2) (p : Torus × ℝ) :
    (piece.torusEnd (endIndex x) p).1 =
      tubes.endMap (Sum.map id ((Equiv.swap 0 1).trans Unknot.cylinderCoordinates.ends) x) p :=
  congrArg (fun y => tubes.endMap y p) (finSumFinEquiv.symm_apply_apply _)

/-- The end over `1`. -/
theorem plane_tubeEnd (p : Torus × ℝ) :
    plane (piece.torusEnd (endIndex (Sum.inl 0)) p) = tubeModel (coreCoordinates p) :=
  (congrArg cylinderPlane (val_torusEnd_endIndex (Sum.inl 0) p)).trans
    (cylinderPlane_tube (coreCoordinates p))

/-- The end over small `z`. -/
theorem plane_zeroEnd (a b : Circle) (t : ℝ) :
    plane (piece.torusEnd (endIndex (Sum.inr 0)) ((a, b), t)) =
      coreCoordinates ((a, b), zeroHeight t) :=
  (congrArg cylinderPlane ((val_torusEnd_endIndex (Sum.inr 0) ((a, b), t)).trans
    (Unknot.cylinderCoordinates.torusEnd_ends 1 ((a, b), t)))).trans (cylinderPlane_coord _)

/-- The end over large `z`, whose first circle turns around it. -/
theorem plane_farEnd (a b : Circle) (t : ℝ) :
    plane (piece.torusEnd (endIndex (Sum.inr 1)) ((a, b), t)) =
      coreCoordinates ((b, a), farHeight t) :=
  (congrArg cylinderPlane ((val_torusEnd_endIndex (Sum.inr 1) ((a, b), t)).trans
    (Unknot.cylinderCoordinates.torusEnd_ends 0 ((a, b), t)))).trans (cylinderPlane_coord _)

end SeibergWitten.TorsionSide.Pants

end
