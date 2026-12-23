/-
The first homology of a pair of pants times a circle and its admissible classes.
-/
import Canon.Lemmas.Manifold3.EightResolution.FreePieceHomology
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Pants.Piece

/-!
# The homology of a pair of pants times a circle

The piece is a retract of the circle times the plane less two points with the circle widened to
the punctured plane, so the windings of the three coordinates `z`, `z - 1` and the circle identify
its first homology modulo torsion with `ℤ³`.  The torus of an end contains the fibre and the turn
around its puncture, so a class is admissible when it does not vanish on both of them at any of
the three ends.

## Main definitions

* `SeibergWitten.TorsionSide.Pants.homologyEquiv`: the identification with `ℤ³`.

## Main results

* `SeibergWitten.TorsionSide.Pants.classMap_tubeEnd_torusAxisSnd`,
  `SeibergWitten.TorsionSide.Pants.classMap_zeroEnd_torusAxisSnd`,
  `SeibergWitten.TorsionSide.Pants.classMap_farEnd_torusAxisFst`: the turns on the ends.
* `SeibergWitten.TorsionSide.Pants.isAdmissible_of_ne_zero`: the admissible classes.
-/

open scoped Manifold ContDiff
open Set SingularHomology Manifold3.EightResolution

noncomputable section

namespace SeibergWitten.TorsionSide.Pants

/-- The piece, into the circle widened to the punctured plane times the plane less `0` and `1`. -/
def toFreePiece : C(piece.carrier, FreePiece) :=
  ⟨fun x => ⟨(((plane x).1 : ℂ), (plane x).2), Circle.coe_ne_zero _,
      (range_plane.le (mem_range_self x)).1, (range_plane.le (mem_range_self x)).2⟩,
    ((continuous_subtype_val.comp (continuous_fst.comp plane.continuous)).prodMk
      (continuous_snd.comp plane.continuous)).subtype_mk _⟩

/-- The point of the circle times the plane of a point of the free piece. -/
private def shadow : C(FreePiece, Circle × ℂ) :=
  (Circle.unitDirection (freeCoordinate 0) (freeCoordinate_ne_zero 0)).prodMk
    ⟨fun p => p.1.2, by fun_prop⟩

private theorem shadow_mem_range (p : FreePiece) : shadow p ∈ range plane :=
  range_plane.ge p.2.2

/-- The retraction to the piece. -/
def ofFreePiece : C(FreePiece, piece.carrier) :=
  ⟨fun p => isOpenEmbedding_plane.isEmbedding.toHomeomorph.symm ⟨_, shadow_mem_range p⟩,
    isOpenEmbedding_plane.isEmbedding.toHomeomorph.symm.continuous.comp
      (shadow.continuous.subtype_mk _)⟩

theorem plane_ofFreePiece (p : FreePiece) :
    plane (ofFreePiece p) =
      (Circle.unitDirection (freeCoordinate 0) (freeCoordinate_ne_zero 0) p, p.1.2) :=
  congrArg Subtype.val
    (isOpenEmbedding_plane.isEmbedding.toHomeomorph.apply_symm_apply ⟨_, shadow_mem_range p⟩)

private theorem unitDirection_of_eq_coe (p : FreePiece) (a : Circle) (h : p.1.1 = a) :
    Circle.unitDirection (freeCoordinate 0) (freeCoordinate_ne_zero 0) p = a := by
  refine Subtype.ext ?_
  rw [Circle.coe_unitDirection]
  show p.1.1 / (‖p.1.1‖ : ℂ) = a
  rw [h, Circle.norm_coe, Complex.ofReal_one, div_one]

theorem ofFreePiece_comp_toFreePiece :
    ofFreePiece.comp toFreePiece = ContinuousMap.id piece.carrier :=
  ContinuousMap.ext fun x => injective_plane <| by
    show plane (ofFreePiece (toFreePiece x)) = plane x
    rw [plane_ofFreePiece, unitDirection_of_eq_coe _ (plane x).1 rfl]
    rfl

theorem toFreePiece_ofFreePiece {p : FreePiece} {a : Circle} (h : p.1.1 = a) :
    toFreePiece (ofFreePiece p) = p := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · show (((plane (ofFreePiece p)).1 : Circle) : ℂ) = _
    rw [plane_ofFreePiece, unitDirection_of_eq_coe p a h, h]
  · show (plane (ofFreePiece p)).2 = _
    rw [plane_ofFreePiece]

/-- The three windings of a class of the piece: around `0`, around `1` and of the fibre. -/
def turns : integralH1 piece.carrier →+ ℤ × ℤ × ℤ where
  toFun c := (winding (integralH1.map toFreePiece c) 1, winding (integralH1.map toFreePiece c) 2,
    winding (integralH1.map toFreePiece c) 0)
  map_zero' := by simp
  map_add' c c' := by simp [map_add]

theorem injective_turns : Function.Injective turns := fun c c' h => by
  have hw : winding (integralH1.map toFreePiece c) = winding (integralH1.map toFreePiece c') := by
    funext k
    fin_cases k
    exacts [congrArg (fun v : ℤ × ℤ × ℤ => v.2.2) h, congrArg (fun v : ℤ × ℤ × ℤ => v.1) h,
      congrArg (fun v : ℤ × ℤ × ℤ => v.2.1) h]
  have h' := congrArg (integralH1.map ofFreePiece) (injective_winding hw)
  rwa [← integralH1.map_comp_apply, ← integralH1.map_comp_apply, ofFreePiece_comp_toFreePiece,
    integralH1.map_id, LinearMap.id_apply, LinearMap.id_apply] at h'

private theorem turns_map_ofFreePiece (γ : C(Circle, FreePiece))
    (h : ∀ w, ∃ a : Circle, (γ w).1.1 = a) {v : Fin 3 → ℤ}
    (hv : winding (integralH1.map γ circleGenerator) = v) :
    turns (integralH1.map (ofFreePiece.comp γ) circleGenerator) = (v 1, v 2, v 0) := by
  have e : toFreePiece.comp (ofFreePiece.comp γ) = γ := ContinuousMap.ext fun w => by
    obtain ⟨a, ha⟩ := h w
    exact toFreePiece_ofFreePiece ha
  show (winding (integralH1.map toFreePiece _) 1, _, _) = _
  rw [← integralH1.map_comp_apply, e, hv]

theorem surjective_turns : Function.Surjective turns := fun ⟨x, y, z⟩ => by
  have h0 := turns_map_ofFreePiece ((halfIncl 0).comp (halfTorus.comp torusAxisSnd))
    (fun _ => ⟨1, rfl⟩) winding_halfIncl_zero_snd
  have h1 := turns_map_ofFreePiece ((halfIncl 1).comp (halfTorus.comp torusAxisSnd))
    (fun _ => ⟨1, rfl⟩) winding_halfIncl_one_snd
  have hs := turns_map_ofFreePiece ((halfIncl 0).comp (halfTorus.comp torusAxisFst))
    (fun w => ⟨w, rfl⟩) winding_halfIncl_fst
  refine ⟨x • integralH1.map (ofFreePiece.comp ((halfIncl 0).comp (halfTorus.comp torusAxisSnd)))
      circleGenerator + y • integralH1.map
        (ofFreePiece.comp ((halfIncl 1).comp (halfTorus.comp torusAxisSnd))) circleGenerator +
    z • integralH1.map (ofFreePiece.comp ((halfIncl 0).comp (halfTorus.comp torusAxisFst)))
      circleGenerator, ?_⟩
  rw [map_add, map_add, map_zsmul, map_zsmul, map_zsmul, h0, h1, hs]
  simp

/-- **The first homology modulo torsion of the piece**, by the windings around `0`, around `1`
and of the fibre. -/
def homologyEquiv : piece.H ≃+ ℤ × ℤ × ℤ :=
  AddEquiv.ofBijective
    (QuotientAddGroup.lift _ turns fun c hc => (isOfFinAddOrder_iff_eq_zero _).1
      (turns.isOfFinAddOrder hc))
    ⟨(injective_iff_map_eq_zero _).2 fun x hx => by
      obtain ⟨c, rfl⟩ := piece.surjective_classMap x
      rw [injective_turns (show turns c = turns 0 by rw [map_zero]; exact hx), map_zero],
    fun v => (surjective_turns v).imp' piece.classMap fun _ h => h⟩

theorem homologyEquiv_classMap (c : integralH1 piece.carrier) :
    homologyEquiv (piece.classMap c) = turns c :=
  rfl

private theorem classMap_torus_eq (x : Fin 1 ⊕ Fin 2) (γ : C(Circle, Torus))
    (n : Fin 3 → ℤ) (c : Fin 3 → ℂ) (hc : ∀ k, c k ≠ 0)
    (h : ∀ (k : Fin 3) (w : Circle), ‖freeCoordinate k
      (toFreePiece (piece.torusEnd (endIndex x) (γ w, 0))) - c k * (w : ℂ) ^ n k‖ < ‖c k‖) :
    piece.classMap (integralH1.map (piece.torus (endIndex x))
      (integralH1.map γ circleGenerator)) = homologyEquiv.symm (n 1, n 2, n 0) := by
  refine homologyEquiv.injective ?_
  rw [AddEquiv.apply_symm_apply, homologyEquiv_classMap, ← integralH1.map_comp_apply]
  have hw : ∀ k, winding (integralH1.map toFreePiece
      (integralH1.map ((piece.torus (endIndex x)).comp γ) circleGenerator)) k = n k := fun k => by
    rw [← integralH1.map_comp_apply]
    exact winding_map_generator _ k (hc k) (n k) (h k)
  exact Prod.ext (hw 1) (Prod.ext (hw 2) (hw 0))

/-- The turn around `1` lies on the end over `1`. -/
theorem classMap_tubeEnd_torusAxisSnd :
    piece.classMap (integralH1.map (piece.torus (endIndex (Sum.inl 0)))
      (integralH1.map torusAxisSnd circleGenerator)) = homologyEquiv.symm (0, 1, 0) := by
  refine classMap_torus_eq (Sum.inl 0) torusAxisSnd ![0, 0, 1] ![1, 1, 1 / 4]
    (fun k => by fin_cases k <;> norm_num) fun k w => ?_
  set t := (tubeModel (coreCoordinates ((((1 : Circle), w) : Torus), (0 : ℝ)))).2 with ht
  have h1 : ‖t - 1‖ < 1 / 4 := norm_tubeModel_sub_one _
  have hd : ‖t - 1‖ • (w : ℂ) = t - 1 := by
    conv_rhs => rw [← norm_smul_direction (t - 1)]
    rw [ht, direction_tubeModel_sub_one]
    exact congrArg (fun u : Circle => ‖t - 1‖ • (u : ℂ))
      (direction_smul (Real.exp_pos _) w).symm
  fin_cases k
  · simp [freeCoordinate, toFreePiece, plane_tubeEnd, torusAxisSnd, tubeModel, coreCoordinates]
  · simpa [freeCoordinate, toFreePiece, plane_tubeEnd, torusAxisSnd, ← ht] using
      h1.trans (by norm_num)
  · have hne : t - 1 ≠ 0 := sub_ne_zero.2 fun h =>
      snd_coreCoordinates_ne_zero ((((1 : Circle), w) : Torus), (0 : ℝ))
        ((tubeModel_snd_eq_one_iff _).1 h)
    have hpos : 0 < ‖t - 1‖ := norm_pos_iff.2 hne
    show ‖(plane (piece.torusEnd (endIndex (Sum.inl 0)) (((1 : Circle), w), 0))).2 - 1 -
      1 / 4 * (w : ℂ) ^ (1 : ℤ)‖ < ‖(1 / 4 : ℂ)‖
    rw [plane_tubeEnd, ← ht, zpow_one, ← hd, Complex.real_smul,
      show (‖t - 1‖ : ℂ) * w - 1 / 4 * w = ((‖t - 1‖ - 1 / 4 : ℝ) : ℂ) * w by push_cast; ring,
      norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num, abs_lt]
    exact ⟨by linarith, by linarith⟩

/-- The fibre lies on the end over `1`. -/
theorem classMap_tubeEnd_torusAxisFst :
    piece.classMap (integralH1.map (piece.torus (endIndex (Sum.inl 0)))
      (integralH1.map torusAxisFst circleGenerator)) = homologyEquiv.symm (0, 0, 1) := by
  set t := (tubeModel (coreCoordinates ((((1 : Circle), (1 : Circle)) : Torus), (0 : ℝ)))).2
    with ht
  have hmodel : ∀ w : Circle,
      (tubeModel (coreCoordinates ((((w : Circle), (1 : Circle)) : Torus), (0 : ℝ)))).2 = t :=
    fun _ => rfl
  refine classMap_torus_eq (Sum.inl 0) torusAxisFst ![1, 0, 0] ![1, t, t - 1]
    (fun k => by
      fin_cases k
      · exact one_ne_zero
      · exact tubeModel_snd_ne_zero _
      · exact sub_ne_zero.2 fun h => snd_coreCoordinates_ne_zero _
          ((tubeModel_snd_eq_one_iff _).1 h)) fun k w => ?_
  fin_cases k
  · simp [freeCoordinate, toFreePiece, plane_tubeEnd, torusAxisFst, tubeModel, coreCoordinates]
  · simpa [freeCoordinate, toFreePiece, plane_tubeEnd, torusAxisFst, hmodel, ← ht] using
      norm_pos_iff.2 (tubeModel_snd_ne_zero _ : t ≠ 0)
  · simpa [freeCoordinate, toFreePiece, plane_tubeEnd, torusAxisFst, hmodel, ← ht] using
      norm_pos_iff.2 (sub_ne_zero.2 fun h => snd_coreCoordinates_ne_zero _
        ((tubeModel_snd_eq_one_iff _).1 h) : t - 1 ≠ 0)

/-- The turn around `0` lies on the end over small `z`. -/
theorem classMap_zeroEnd_torusAxisSnd :
    piece.classMap (integralH1.map (piece.torus (endIndex (Sum.inr 0)))
      (integralH1.map torusAxisSnd circleGenerator)) = homologyEquiv.symm (1, 0, 0) := by
  set r := Real.exp (-zeroHeight 0) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := (exp_neg_zeroHeight_lt 0).trans (by norm_num)
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
  have hr1ne : (r : ℂ) - 1 ≠ 0 := sub_ne_zero.2 fun h => hr1.ne (by exact_mod_cast h)
  refine classMap_torus_eq (Sum.inr 0) torusAxisSnd ![0, 1, 0] ![1, (r : ℂ), -1]
    (fun k => by fin_cases k <;> first | exact hrne | norm_num) fun k w => ?_
  fin_cases k <;>
    simp [-Complex.ofReal_exp, freeCoordinate, toFreePiece, plane_zeroEnd, torusAxisSnd,
      coreCoordinates, ← hr, hr1, hr0, abs_of_pos hr0, Circle.norm_coe, Complex.norm_real]

/-- The fibre lies on the end over small `z`. -/
theorem classMap_zeroEnd_torusAxisFst :
    piece.classMap (integralH1.map (piece.torus (endIndex (Sum.inr 0)))
      (integralH1.map torusAxisFst circleGenerator)) = homologyEquiv.symm (0, 0, 1) := by
  set r := Real.exp (-zeroHeight 0) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := (exp_neg_zeroHeight_lt 0).trans (by norm_num)
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
  have hr1ne : (r : ℂ) - 1 ≠ 0 := sub_ne_zero.2 fun h => hr1.ne (by exact_mod_cast h)
  refine classMap_torus_eq (Sum.inr 0) torusAxisFst ![1, 0, 0] ![1, (r : ℂ), (r : ℂ) - 1]
    (fun k => by fin_cases k <;> first | exact hrne | exact hr1ne | norm_num) fun k w => ?_
  fin_cases k <;>
    simp [-Complex.ofReal_exp, freeCoordinate, toFreePiece, plane_zeroEnd, torusAxisFst,
      coreCoordinates, ← hr, hr1ne, hr0.ne']

/-- The sum of the two turns lies on the end over large `z`. -/
theorem classMap_farEnd_torusAxisFst :
    piece.classMap (integralH1.map (piece.torus (endIndex (Sum.inr 1)))
      (integralH1.map torusAxisFst circleGenerator)) = homologyEquiv.symm (1, 1, 0) := by
  set r := Real.exp (-farHeight 0) with hr
  have hr1 : 1 < r := one_lt_two.trans (two_lt_exp_neg_farHeight 0)
  have hr0 : 0 < r := Real.exp_pos _
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
  have hr1ne : (r : ℂ) - 1 ≠ 0 := sub_ne_zero.2 fun h => hr1.ne' (by exact_mod_cast h)
  refine classMap_torus_eq (Sum.inr 1) torusAxisFst ![0, 1, 1] ![1, (r : ℂ), (r : ℂ)]
    (fun k => by fin_cases k <;> first | exact hrne | norm_num) fun k w => ?_
  fin_cases k <;>
    simp [-Complex.ofReal_exp, freeCoordinate, toFreePiece, plane_farEnd, torusAxisFst,
      coreCoordinates, ← hr, hr1, hr0, abs_of_pos hr0, Complex.norm_real]

/-- The fibre lies on the end over large `z`. -/
theorem classMap_farEnd_torusAxisSnd :
    piece.classMap (integralH1.map (piece.torus (endIndex (Sum.inr 1)))
      (integralH1.map torusAxisSnd circleGenerator)) = homologyEquiv.symm (0, 0, 1) := by
  set r := Real.exp (-farHeight 0) with hr
  have hr1 : 1 < r := one_lt_two.trans (two_lt_exp_neg_farHeight 0)
  have hr0 : 0 < r := Real.exp_pos _
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
  have hr1ne : (r : ℂ) - 1 ≠ 0 := sub_ne_zero.2 fun h => hr1.ne' (by exact_mod_cast h)
  refine classMap_torus_eq (Sum.inr 1) torusAxisSnd ![1, 0, 0] ![1, (r : ℂ), (r : ℂ) - 1]
    (fun k => by fin_cases k <;> first | exact hrne | exact hr1ne | norm_num) fun k w => ?_
  fin_cases k <;>
    simp [-Complex.ofReal_exp, freeCoordinate, toFreePiece, plane_farEnd, torusAxisSnd,
      coreCoordinates, ← hr, hr1ne, hr0.ne']

/-- **The admissible classes**: those which at none of the three ends vanish on both the fibre
and the turn around the puncture. -/
theorem isAdmissible_of_ne_zero (α : piece.H →+ ℤ)
    (h0 : α (homologyEquiv.symm (1, 0, 0)) ≠ 0 ∨ α (homologyEquiv.symm (0, 0, 1)) ≠ 0)
    (h1 : α (homologyEquiv.symm (0, 1, 0)) ≠ 0 ∨ α (homologyEquiv.symm (0, 0, 1)) ≠ 0)
    (hfar : α (homologyEquiv.symm (1, 1, 0)) ≠ 0 ∨ α (homologyEquiv.symm (0, 0, 1)) ≠ 0) :
    piece.IsAdmissible α := by
  refine ⟨fun h => by rcases h0 with h0 | h0 <;> exact h0 (by rw [h]; rfl), fun i => ?_⟩
  obtain ⟨x, rfl⟩ := endIndex.surjective i
  rcases x with x | x <;> fin_cases x
  · rcases h1 with h | h
    exacts [⟨_, classMap_tubeEnd_torusAxisSnd ▸ h⟩, ⟨_, classMap_tubeEnd_torusAxisFst ▸ h⟩]
  · rcases h0 with h | h
    exacts [⟨_, classMap_zeroEnd_torusAxisSnd ▸ h⟩, ⟨_, classMap_zeroEnd_torusAxisFst ▸ h⟩]
  · rcases hfar with h | h
    exacts [⟨_, classMap_farEnd_torusAxisFst ▸ h⟩, ⟨_, classMap_farEnd_torusAxisSnd ▸ h⟩]

end SeibergWitten.TorsionSide.Pants

end
