import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternBystanderImages
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternModel.TripleClasses
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.MotionPaths

/-!
# The image of the loop of two discs when the moving disc is split

The halves of a round disc which goes round a handle stand side by side in the leg at the start and
cross the cocore side by side when they are turned with the bend of the band. So, read between
standard families, the loop of the pair with the moving disc in halves is the simultaneous crossing
of two points followed by a half turn back, that is the loop of the second point beneath the first
and the loop of the first.

## Main results

* `Canon.GluingPattern.centres_precomp_eq_unfold_band`: smaller discs along a band.
* `Canon.GluingPattern.readClass_pair_discFrontLoop`: the reading of the split loop.
* `Canon.GluingPattern.map_pair_discFrontLoop`: the split loop as a composite of loops of three
  discs.
-/

open CategoryTheory Set Topology Complex Metric
open scoped unitInterval Real

noncomputable section

namespace Canon.GluingPattern

open ModuleCocone (standard)

variable {n : ℕ} (P : GluingPattern n) {r : ℕ}

/-! ### Bands -/

/-- The places of a band, prolonged along its legs, are positions; there the developing map is the
immersion of the band. -/
theorem develop_unfold_bandPosition (a : Fin n) {w : ℂ} (hw : w.re ∈ Ioo (0 : ℝ) 1) :
    P.bandPosition a w ∈ range P.position ∧
      P.develop (P.unfold (P.bandPosition a w)) = P.bandDevelop a w := by
  obtain ⟨h₁, h₂⟩ := hw
  rcases le_or_gt w.im (-2) with h | h
  · have hmem : P.lowerEnd a w ∈ gluingDisc n := mem_gluingDisc_of_column (P.fst a)
      (by simp [lowerEnd]; linarith) (by simp [lowerEnd]; linarith) (by simp [lowerEnd]; linarith)
    rw [P.bandPosition_of_nonpos (by linarith), P.unfold_of_mem_gluingDisc hmem,
      P.bandDevelop_of_le_neg_one a (by linarith)]
    exact ⟨⟨P.discMap ⟨_, hmem⟩, rfl⟩, rfl⟩
  rcases le_or_gt 2 w.im with h' | h'
  · have hmem : P.upperEnd a w ∈ gluingDisc n := mem_gluingDisc_of_column (P.snd a)
      (by simp [upperEnd]; linarith) (by simp [upperEnd]; linarith) (by simp [upperEnd]; linarith)
    rw [P.bandPosition_of_pos (by linarith), P.unfold_of_mem_gluingDisc hmem,
      P.bandDevelop_of_one_le a (by linarith)]
    exact ⟨⟨P.discMap ⟨_, hmem⟩, rfl⟩, rfl⟩
  · exact ⟨⟨P.bandMap (a, ⟨w, ⟨h₁, h₂⟩, h, h'⟩), rfl⟩,
      congrArg P.develop (P.unfold_position (P.bandMap (a, ⟨w, ⟨h₁, h₂⟩, h, h'⟩)))⟩

/-- Across a band the immersion is affine, in the direction of the bend. -/
theorem bandDevelop_add_real (a : Fin n) (w : ℂ) (x : ℝ) :
    P.bandDevelop a (w + x) = P.bandDevelop a w + x * exp (bendAngle w.im * Complex.I) := by
  simp only [bandDevelop, add_im, add_re, ofReal_re, ofReal_im, add_zero]
  push_cast
  ring

/-- Across a band at one height the position is affine. -/
theorem bandPosition_add_real (a : Fin n) (w : ℂ) (x : ℝ) :
    P.bandPosition a (w + x) = P.bandPosition a w + (if w.im ≤ 0 then -(x : ℂ) else x) := by
  simp only [bandPosition, add_im, ofReal_im, add_zero]
  split_ifs <;> simp [lowerEnd, upperEnd] <;> ring

variable {P} in
/-- The centre of a smaller disc in a round disc in a band, across the band. -/
theorem centres_precomp_eq_unfold_band {s : ℕ} {e : DiscEmbeddings P.orientation r} {ε : ℝ}
    (h : P.IsRound e fun _ => (ε : ℂ)) (hε : 0 ≤ ε) (c : DiscConfiguration s r) (j : Fin s)
    (a : Fin n) {w : ℂ} (hw : e.centres (c.target j) = P.unfold (P.bandPosition a w))
    (hl : ε < w.re) (hr : w.re < 1 - ε) {x : ℝ}
    (hx : c.centre j = x * exp (bendAngle w.im * Complex.I)) :
    (c.precomp e).centres j = P.unfold (P.bandPosition a (w + (ε * x : ℝ))) := by
  have hc : ‖c.centre j‖ < 1 := by
    linarith [c.inside j, norm_pos_iff.2 (c.scale_ne_zero j)]
  have hx' : |x| < 1 := by
    simpa [hx, norm_exp_ofReal_mul_I, Real.norm_eq_abs] using hc
  have hball (v : I) : ((v : ℝ) : ℂ) * c.centre j ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg v.2.1]
    exact mul_lt_one_of_nonneg_of_lt_one_right v.2.2 (norm_nonneg _) hc
  have hmem (v : I) : (w + ((v : ℝ) * (ε * x) : ℝ)).re ∈ Ioo (0 : ℝ) 1 := by
    have : |(v : ℝ) * (ε * x)| ≤ ε := by
      rw [abs_mul, abs_mul, abs_of_nonneg v.2.1, abs_of_nonneg hε]
      exact (mul_le_of_le_one_left (by positivity) v.2.2).trans (mul_le_of_le_one_right hε hx'.le)
    rw [abs_le] at this
    rw [add_re, ofReal_re, mem_Ioo]
    constructor <;> linarith
  have hzero : w + (((0 : I) : ℝ) * (ε * x) : ℝ) = w := by simp
  have := eqOn_of_develop_eq P.isLocalHomeomorph_develop (A := I) (s := univ)
    (f := fun v : I => e.1 (c.target j, ⟨_, hball v⟩))
    (g := fun v : I => P.unfold (P.bandPosition a (w + ((v : ℝ) * (ε * x) : ℝ))))
    isPreconnected_univ (e.1.continuous.comp (by fun_prop)).continuousOn
    (P.continuousOn_unfold.comp_continuous
      (by simp only [bandPosition_add_real]; split_ifs <;> fun_prop)
      fun v => (P.develop_unfold_bandPosition a (hmem v)).1).continuousOn
    (fun v _ => by
      have h₀ := (P.develop_unfold_bandPosition a (hmem 0)).2
      rw [hzero] at h₀
      rw [h, hw, h₀, (P.develop_unfold_bandPosition a (hmem v)).2, bandDevelop_add_real]
      simp only [hx]
      push_cast
      ring)
    (mem_univ 0) (by
      rw [hzero, ← hw]
      exact congrArg e.1 (Prod.ext rfl (Subtype.ext (by simp [planeDiscCentre]))))
    (mem_univ 1)
  simp only at this
  refine (congrArg e.1 (show c.toFun (j, planeDiscCentre) = (c.target j, ⟨_, hball 1⟩) from
    Prod.ext rfl (Subtype.ext ?_))).trans (this.trans ?_)
  · simp [DiscConfiguration.toFun, planeDiscCentre]
  · simp

/-- The time of the half turn at which the halves lie across a band at a given height. -/
def turnTime (y : ℝ) : I :=
  projIcc 0 1 zero_le_one ((1 + y) / 2)

theorem continuous_turnTime : Continuous turnTime :=
  continuous_projIcc.comp (by fun_prop)

theorem exp_bendAngle_mul_I (y : ℝ) :
    exp (bendAngle y * Complex.I) = -exp ((π * (turnTime y : ℝ) : ℝ) * Complex.I) := by
  have e : bendAngle y = π + π * (turnTime y : ℝ) := by
    simp only [bendAngle, turnTime, projIcc]
    rcases le_total (-1) y with h | h <;> rcases le_total y 1 with h' | h' <;>
      simp only [max_def, min_def] <;> split_ifs <;> nlinarith [Real.pi_pos]
  rw [e, ofReal_add, add_mul, exp_add, exp_pi_mul_I, neg_one_mul]

/-! ### Turned pairs -/

theorem halfTurn_target (τ : I) :
    ((DiscMotion.halfTurn 1).config τ).target = ![0, 0, 1] := by
  funext i
  fin_cases i <;> rfl

theorem halfTurn_centre (τ : I) : ((DiscMotion.halfTurn 1).config τ).centre =
    ![-exp ((π * (τ : ℝ) : ℝ) * Complex.I) / 2, exp ((π * (τ : ℝ) : ℝ) * Complex.I) / 2, 0] := by
  funext i
  fin_cases i <;> rfl

theorem halfTurn_scale_pos (τ : I) (j : Fin 3) :
    ∃ u : ℝ, 0 < u ∧ ((DiscMotion.halfTurn 1).config τ).scale j = u := by
  fin_cases j
  exacts [⟨1 / 2, by norm_num, by simp [DiscMotion.halfTurn]⟩,
    ⟨1 / 2, by norm_num, by simp [DiscMotion.halfTurn]⟩, ⟨1, one_pos, rfl⟩]

variable {P}

theorem centres_halfTurn_two (τ : I) (e : DiscEmbeddings P.orientation 2) :
    (((DiscMotion.halfTurn 1).config τ).precomp e).centres 2 = e.centres 1 := by
  refine congrArg e.1 (Prod.ext ?_ (Subtype.ext ?_))
  · simp [DiscConfiguration.toFun, halfTurn_target]
  · simp [DiscConfiguration.toFun, halfTurn_centre, planeDiscCentre]

/-- The halves turned up to a time. -/
def turnTo (τ : I) (e : DiscEmbeddings P.orientation 2) :
    Path ((DiscConfiguration.pair 1).precomp e)
      (((DiscMotion.halfTurn 1).config τ).precomp e) where
  toFun s := ((DiscMotion.halfTurn 1).config (s * τ)).precomp e
  continuous_toFun := (DiscMotion.halfTurn 1).continuous_config_precomp.comp
    (f := fun s : I => (s * τ, e)) (by fun_prop)
  source' := by rw [zero_mul, DiscMotion.halfTurn_zero]
  target' := by rw [one_mul]

/-- Moving pairs whose halves are turned by given times. -/
def turnedPath {e e' : DiscEmbeddings P.orientation 2} (E : Path e e') (θ : C(I, I)) :
    Path (((DiscMotion.halfTurn 1).config (θ 0)).precomp e)
      (((DiscMotion.halfTurn 1).config (θ 1)).precomp e') where
  toFun t := ((DiscMotion.halfTurn 1).config (θ t)).precomp (E t)
  continuous_toFun := (DiscMotion.halfTurn 1).continuous_config_precomp.comp
    (f := fun t => (θ t, E t)) (by fun_prop)
  source' := by rw [E.source]
  target' := by rw [E.target]

/-- The halves of moving pairs, turned, move as the pairs turned. -/
theorem pair_comp_turnTo {e e' : DiscEmbeddings P.orientation 2} (E : Path e e') (θ : C(I, I)) :
    pathHom ((E.map (DiscConfiguration.pair 1).precomp.continuous).map (P.shadow 3).continuous) ≫
        pathHom ((turnTo (θ 1) e').map (P.shadow 3).continuous) =
      pathHom ((turnTo (θ 0) e).map (P.shadow 3).continuous) ≫
        pathHom ((turnedPath E θ).map (P.shadow 3).continuous) := by
  rw [← pathHom_trans, ← pathHom_trans, ← Path.map_trans, ← Path.map_trans]
  refine pathHom_eq (Path.Homotopic.map ?_ (P.shadow 3))
  exact trans_homotopic_trans_of_square
    ⟨fun x : I × I => ((DiscMotion.halfTurn 1).config (x.2 * θ x.1)).precomp (E x.1),
      (DiscMotion.halfTurn 1).continuous_config_precomp.comp
        (f := fun x : I × I => (x.2 * θ x.1, E x.1)) (by fun_prop)⟩
    _ _ _ _ (fun t => by simp [DiscMotion.halfTurn_zero]) (fun t => by simp [turnedPath])
    (fun s => by simp [turnTo]) fun s => by simp [turnTo]

theorem hasPositiveFramings_halfTurn {e : DiscEmbeddings P.orientation 2} {u : ℝ} (hu : 0 < u)
    (h : P.IsRound e fun _ => (u : ℂ)) (τ : I) :
    P.HasPositiveFramings (((DiscMotion.halfTurn 1).config τ).precomp e) :=
  IsRound.hasPositiveFramings_precomp (b := fun _ => u) h (fun _ => hu) _ (halfTurn_scale_pos τ)

/-- The halves of a round disc in the half plane, turned. -/
theorem position_centres_halfTurn {e : DiscEmbeddings P.orientation 2} {u : ℝ} (hu : 0 ≤ u)
    (h : P.IsRound e fun _ => (u : ℂ)) (him : u ≤ (P.position (e.centres 0)).im)
    (hpos : 0 < (P.position (e.centres 0)).im) (τ : I) :
    P.position ((((DiscMotion.halfTurn 1).config τ).precomp e).centres 0) =
        P.position (e.centres 0) - (u : ℂ) * (exp ((π * (τ : ℝ) : ℝ) * Complex.I) / 2) ∧
      P.position ((((DiscMotion.halfTurn 1).config τ).precomp e).centres 1) =
        P.position (e.centres 0) + (u : ℂ) * (exp ((π * (τ : ℝ) : ℝ) * Complex.I) / 2) := by
  constructor
  · obtain ⟨e', hp⟩ := centres_precomp_eq_unfold h ((DiscMotion.halfTurn 1).config τ) 0
      (w := P.position (e.centres 0)) (by simp [halfTurn_target]) hpos
      (by simpa [Real.norm_of_nonneg hu] using him)
    rw [e', P.position_unfold_of_im_pos hp, halfTurn_centre, Matrix.cons_val_zero]
    ring
  · obtain ⟨e', hp⟩ := centres_precomp_eq_unfold h ((DiscMotion.halfTurn 1).config τ) 1
      (w := P.position (e.centres 0)) (by simp [halfTurn_target]) hpos
      (by simpa [Real.norm_of_nonneg hu] using him)
    rw [e', P.position_unfold_of_im_pos hp, halfTurn_centre, Matrix.cons_val_one,
      Matrix.cons_val_zero]

/-- Two points left of a third are in the order of their real parts. -/
theorem order_eq_one_of_re {c : P.PointFamily 3}
    (h : (P.position (c.point 0)).re < (P.position (c.point 1)).re)
    (h' : (P.position (c.point 1)).re < (P.position (c.point 2)).re) : P.order c = 1 :=
  order_eq_of_strictlyOrdered <| Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i <;> simpa [raisedTuple]

/-- Two exchanged points left of a third are in the exchanged order. -/
theorem order_eq_swap_of_re {c : P.PointFamily 3}
    (h : (P.position (c.point 1)).re < (P.position (c.point 0)).re)
    (h' : (P.position (c.point 0)).re < (P.position (c.point 2)).re) :
    P.order c = Equiv.swap 0 1 :=
  order_eq_of_strictlyOrdered <| Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i <;> simpa [raisedTuple, Equiv.swap_apply_def]

/-! ### The five pieces -/

/-- The height in the band of the approach from an end. -/
private def approachHeight (s t : I) : ℝ := (s : ℝ) / 2 + (2 * (s : ℝ) - 1) * (6 * (t : ℝ))

/-- The times of the turn along the approach from an end. -/
private def approachTimes (s : I) : C(I, I) :=
  ⟨fun t => turnTime (approachHeight s t), continuous_turnTime.comp (by
    unfold approachHeight
    fun_prop)⟩

private theorem approachTimes_eq {s t : I} (hs : s = 0 ∨ s = 1) (ht : 1 / 2 ≤ (t : ℝ)) :
    approachTimes s t = s := by
  rcases hs with rfl | rfl
  · refine projIcc_of_le_left zero_le_one ?_
    simp [approachHeight]
    linarith
  · refine projIcc_of_right_le zero_le_one ?_
    simp [approachHeight]
    linarith

variable {a : Fin n} {ε : ℝ} {x y : DiscEmbeddings P.orientation 2} {E : Path x y} {s : I}

/-- Along an approach the halves stand side by side, horizontally. -/
private theorem position_turned_approach (hε : 0 < ε) (hε' : ε < 1 / 2)
    (hE : IsRoundLift ε E (P.frontApproach a s)) (hs : s = 0 ∨ s = 1) (t : I) :
    P.position ((turnedPath E (approachTimes s) t).centres 0) =
        P.position ((P.frontApproach a s t).point 0) + ((2 * (s : ℝ) - 1) * ε / 2 : ℝ) ∧
      P.position ((turnedPath E (approachTimes s) t).centres 1) =
        P.position ((P.frontApproach a s t).point 0) - ((2 * (s : ℝ) - 1) * ε / 2 : ℝ) ∧
      P.position ((turnedPath E (approachTimes s) t).centres 2) =
        P.position ((P.frontApproach a s t).point 1) := by
  obtain ⟨hround, hcen⟩ := hE t
  refine ⟨?_, ?_, congrArg P.position ((centres_halfTurn_two _ _).trans (hcen 1))⟩
  all_goals
    by_cases ht : (t : ℝ) ≤ 1 / 2
    swap
    · -- in the half plane
      have him : 1 ≤ (P.position ((E t).centres 0)).im := by
        rw [hcen, position_frontApproach, if_neg ht]
        have h₀ := P.neg_two_le_im_position
          ((P.crossingFamily a (isBystander_frontBystanders n 1) s).point 0)
        simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat,
          Fin.val_zero, Nat.cast_zero, zero_im]
        nlinarith [t.2.2, lt_of_not_ge ht]
      obtain ⟨e₀, e₁⟩ := position_centres_halfTurn hε.le hround (by linarith) (by linarith)
        (approachTimes s t)
      simp only [turnedPath, Path.coe_mk', ContinuousMap.coe_mk, e₀, e₁]
      rw [approachTimes_eq hs (lt_of_not_ge ht).le, hcen]
      rcases hs with rfl | rfl <;> simp [exp_pi_mul_I] <;> ring
    · -- in the band
      let w : ℂ := ((1 / 2 : ℝ) : ℂ) + (approachHeight s t : ℂ) * Complex.I
      have hpos : P.position ((P.frontApproach a s t).point 0) = P.bandPosition a w := by
        rw [position_frontApproach, if_pos ht, point_crossingFamily_self, position_bandMap]
        rcases hs with rfl | rfl
        · rw [P.bandPosition_of_nonpos (by simp [bandMiddle]),
            P.bandPosition_of_nonpos (by simp [w, approachHeight]; exact t.2.1)]
          simp [lowerEnd, w, bandMiddle, approachHeight]
          ring
        · rw [P.bandPosition_of_pos (by simp [bandMiddle]),
            P.bandPosition_of_pos (by simp [w, approachHeight]; linarith [t.2.1])]
          simp [upperEnd, w, bandMiddle, approachHeight]
          ring
      have hbranch : (if w.im ≤ 0 then -(1 : ℝ) else 1) = 2 * (s : ℝ) - 1 := by
        rcases hs with rfl | rfl
        · rw [if_pos (by simp [w, approachHeight]; exact t.2.1)]
          simp
        · rw [if_neg (by simp [w, approachHeight]; linarith [t.2.1])]
          norm_num
      have key (j : Fin 3) (x : ℝ)
          (hj : ((DiscMotion.halfTurn 1).config (approachTimes s t)).target j = 0)
          (hx : ((DiscMotion.halfTurn 1).config (approachTimes s t)).centre j =
            x * exp (bendAngle w.im * Complex.I)) :
          P.position ((turnedPath E (approachTimes s) t).centres j) =
            P.position ((P.frontApproach a s t).point 0) +
              ((2 * (s : ℝ) - 1) * (ε * x) : ℝ) := by
        have e' := centres_precomp_eq_unfold_band hround hε.le _ j a (w := w) (by
          rw [hj, hcen, ← hpos, P.unfold_position]) (by simp [w]; linarith)
          (by simp [w]; linarith) hx
        refine (congrArg P.position e').trans ?_
        rw [P.position_unfold (P.develop_unfold_bandPosition a ?_).1, hpos, bandPosition_add_real,
          ← hbranch]
        · split_ifs <;> simp
        · have hc := congrArg (‖·‖) hx
          simp only [norm_mul, norm_exp_ofReal_mul_I, norm_real, mul_one] at hc
          have h₁ : |x| < 1 := by
            rw [← Real.norm_eq_abs, ← hc]
            linarith [((DiscMotion.halfTurn 1).config (approachTimes s t)).inside j, norm_pos_iff.2
              (((DiscMotion.halfTurn 1).config (approachTimes s t)).scale_ne_zero j)]
          rw [abs_lt] at h₁
          simp [w]
          constructor <;> nlinarith
      first
      | refine (key 0 (1 / 2) ?_ ?_).trans ?_
        · simp [halfTurn_target]
        · simp [halfTurn_centre, exp_bendAngle_mul_I, w, approachTimes]
          ring
        · congr 1
          push_cast
          ring
      | refine (key 1 (-1 / 2) ?_ ?_).trans ?_
        · simp [halfTurn_target]
        · simp [halfTurn_centre, exp_bendAngle_mul_I, w, approachTimes]
          ring
        · push_cast
          ring

/-- The turned approaches are absorbed. -/
private theorem turned_approach_absorbed (hε : 0 < ε) (hε' : ε < 1 / 2)
    (hE : IsRoundLift ε E (P.frontApproach a s)) (hs : s = 0 ∨ s = 1)
    {ν : Equiv.Perm (Fin 3)} (hν : s = 0 ∧ ν = 1 ∨ s = 1 ∧ ν = Equiv.swap 0 1) :
    ∃ (h₀ : P.order (P.shadow 3
        (((DiscMotion.halfTurn 1).config (approachTimes s 0)).precomp x)) = ν)
      (h₁ : P.order (P.shadow 3
        (((DiscMotion.halfTurn 1).config (approachTimes s 1)).precomp y)) = ν),
      pathHom ((turnedPath E (approachTimes s)).map (P.shadow 3).continuous) ≫
        P.canonicalHom _ h₁ = P.canonicalHom _ h₀ := by
  have hpos := position_turned_approach hε hε' hE hs
  have hord (t : I) : P.order (P.centreFamily 3 (turnedPath E (approachTimes s) t)) = ν := by
    obtain ⟨e₀, e₁, e₂⟩ := hpos t
    obtain ⟨-, hc⟩ := P.isFrontClear_frontApproach a s t
    rcases hν with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine order_eq_one_of_re ?_ ?_ <;> simp [e₀, e₁, e₂] <;> linarith
    · refine order_eq_swap_of_re ?_ ?_ <;> simp [e₀, e₁, e₂] <;> linarith
  have h₀ := (P.order_centreFamily _).symm.trans
    ((congrArg (fun e => P.order (P.centreFamily 3 e)) (Path.source _).symm).trans (hord 0))
  have h₁ := (P.order_centreFamily _).symm.trans
    ((congrArg (fun e => P.order (P.centreFamily 3 e)) (Path.target _).symm).trans (hord 1))
  refine ⟨h₀, h₁, pathHom_map_shadow_absorbed _
    (fun t => hasPositiveFramings_halfTurn hε (hE t).1 _) (fun i => ?_) hord h₀ h₁⟩
  have hc := P.continuous_position_canonicalPath
    (P.crossingFamily a (isBystander_frontBystanders n 1) s)
  have hc' (k : Fin 2) : Continuous fun t => P.position ((P.frontApproach a s t).point k) := hc k
  fin_cases i
  · exact ((hc' 0).add continuous_const).congr fun t => (hpos t).1.symm
  · exact ((hc' 0).sub continuous_const).congr fun t => (hpos t).2.1.symm
  · exact (hc' 1).congr fun t => (hpos t).2.2.symm

/-- The places of the third point on its way from the second place to the third. -/
private def farPoints (x : I) (_ : Fin 3) : P.Surface :=
  P.unfold (((4 * n + 1 + (x : ℝ) : ℝ) : ℂ) + Complex.I)

private theorem position_farPoints (x : I) (i : Fin 3) :
    P.position (farPoints (P := P) x i) = ((4 * n + 1 + (x : ℝ) : ℝ) : ℂ) + Complex.I :=
  P.position_unfold_of_im_pos (by simp)

private theorem isDoubleTuple_farPoints (a : Fin n) {u v : Ioo (0 : ℝ) 1}
    (hu : 1 / 2 < (u : ℝ)) (hv : (v : ℝ) < 1 / 2) (x : I) :
    P.IsDoubleTuple a u (0 : Fin 3) a v 1 (farPoints x) := by
  have hclear (w : Ioo (0 : ℝ) 1) (i : Fin 3) : P.IsClearOf a w (farPoints x i) := fun t side => by
    have := P.column_lt_four_mul (a, side) (slideOffset_mem w t)
    rw [position_farPoints]
    refine (this.trans_le ?_).ne'
    simp
    linarith [x.2.1]
  have h := P.isDoubleTuple_frontPoints_self a hu hv
  refine ⟨h.ne, fun i hi j hj _ => ?_, fun i _ _ => hclear u i, fun i _ _ => hclear v i,
    h.clear_left_right, h.clear_right_left⟩
  fin_cases i <;> fin_cases j <;> simp_all

/-- The real parts of the two climbing points and the third. -/
private theorem re_position_doubleFamily_far {u v : Ioo (0 : ℝ) 1} {x : I}
    (h : P.IsDoubleTuple a u (0 : Fin 3) a v 1 (farPoints x)) (t : I) :
    (P.position ((doubleFamily h t t).point 0)).re = P.column (a, climbSide t) u ∧
      (P.position ((doubleFamily h t t).point 1)).re = P.column (a, climbSide t) v ∧
      P.position ((doubleFamily h t t).point 2) = ((4 * n + 1 + (x : ℝ) : ℝ) : ℂ) + Complex.I := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [point_doubleFamily]
  · rw [if_pos rfl, position_slidePoint]
    simp
  · rw [if_neg (by decide), if_pos rfl, position_slidePoint]
    simp
  · rw [if_neg (by decide), if_neg (by decide), position_farPoints]

/-- Moving the third point does not change the order of the two climbing ones and it. -/
private theorem order_doubleFamily_far {u v : Ioo (0 : ℝ) 1} {x : I}
    (h : P.IsDoubleTuple a u (0 : Fin 3) a v 1 (farPoints x)) (t : I) :
    (P.column (a, climbSide t) u < P.column (a, climbSide t) v →
        P.order (doubleFamily h t t) = 1) ∧
      (P.column (a, climbSide t) v < P.column (a, climbSide t) u →
        P.order (doubleFamily h t t) = Equiv.swap 0 1) := by
  obtain ⟨e₀, e₁, e₂⟩ := re_position_doubleFamily_far h t
  have hu := P.column_lt_four_mul (a, climbSide t) u.2
  have hv := P.column_lt_four_mul (a, climbSide t) v.2
  have := x.2.1
  constructor <;> intro hlt
  · refine order_eq_one_of_re ?_ ?_ <;> simp [e₀, e₁, e₂] <;> linarith
  · refine order_eq_swap_of_re ?_ ?_ <;> simp [e₀, e₁, e₂] <;> linarith

/-- The simultaneous crossing with the third point at the second place, read between standard
families. -/
private theorem doubleDiagonal_far (a : Fin n) {u v : Ioo (0 : ℝ) 1} (hu : 1 / 2 < (u : ℝ))
    (hv : (v : ℝ) < 1 / 2)
    (h₀ : P.order (doubleFamily (isDoubleTuple_farPoints (P := P) a hu hv 0) 0 0) = 1)
    (h₁ : P.order (doubleFamily (isDoubleTuple_farPoints (P := P) a hu hv 0) 1 1) =
      Equiv.swap 0 1) :
    pathHom (doubleDiagonal (isDoubleTuple_farPoints (P := P) a hu hv 0)) ≫ P.canonicalHom _ h₁ =
      P.canonicalHom _ h₀ ≫ P.beneathPointLoop a ≫ pathHom (P.frontLoop a 2) ≫
        P.frontTurn 1 (one_mul _) := by
  have hfar := isDoubleTuple_farPoints (P := P) a hu hv
  have h := P.isDoubleTuple_frontPoints_self a hu hv
  let H : C(I × I, P.PointFamily 3) := ⟨fun x => doubleFamily (hfar x.2) x.1 x.1, by
    refine Continuous.subtype_mk (continuous_pi fun i => Continuous.prodMk ?_ continuous_const) _
    simp only [liftedPoint_zero, doublePlace]
    fin_cases i <;> simp [farPoints]
    · exact P.bandMap.continuous.comp (continuous_const.prodMk
        ((continuous_slidePoint u).comp (continuous_const.prodMk continuous_fst)))
    · exact P.bandMap.continuous.comp (continuous_const.prodMk
        ((continuous_slidePoint v).comp (continuous_const.prodMk continuous_fst)))
    · exact P.continuousOn_unfold.comp_continuous (by fun_prop)
        fun x => P.mem_range_position_of_im_pos (by simp)⟩
  have hone (t : I) : doubleFamily h t t = doubleFamily (hfar 1) t t := by
    refine Subtype.ext (funext fun i => Prod.ext ?_ rfl)
    show (doubleFamily h t t).point i = (doubleFamily (hfar 1) t t).point i
    rw [point_doubleFamily, point_doubleFamily]
    fin_cases i <;> try rfl
    refine P.injective_position ?_
    simp [position_farPoints, position_frontPoints, frontBystanders]
    ring
  let side (t : I) : Path (doubleFamily (hfar 0) t t) (doubleFamily h t t) :=
    ⟨⟨fun x => H (t, x), H.continuous.comp (Continuous.prodMk_right t)⟩, rfl, (hone t).symm⟩
  have hside (t : I) {ν : Equiv.Perm (Fin 3)}
      (hν : ∀ x, P.order (doubleFamily (hfar x) t t) = ν) (k' : P.order (doubleFamily h t t) = ν) :
      pathHom (side t) ≫ P.canonicalHom _ k' = P.canonicalHom _ (hν 0) := by
    refine P.pathHom_comp_canonicalHom _ (fun i => ?_) (fun _ _ => one_mem_slitPlane)
      (fun x => (congrArg P.order (show side t x = doubleFamily (hfar x) t t from rfl)).trans
        (hν x)) _ _
    show Continuous fun x => P.position ((doubleFamily (hfar x) t t).point i)
    simp only [point_doubleFamily]
    fin_cases i
    · exact continuous_const
    · exact continuous_const
    · simp [position_farPoints]
      fun_prop
  have hc₀ : P.column (a, climbSide 0) u < P.column (a, climbSide 0) v := by
    simp [column, climbSide_zero]; exact Subtype.coe_lt_coe.1 (hv.trans hu)
  have hc₁ : P.column (a, climbSide 1) v < P.column (a, climbSide 1) u := by
    simp [column, climbSide_one]; exact Subtype.coe_lt_coe.1 (hv.trans hu)
  have k₀ : P.order (doubleFamily h 0 0) = 1 :=
    (congrArg P.order (hone 0)).trans ((order_doubleFamily_far (hfar 1) 0).1 hc₀)
  have k₁ : P.order (doubleFamily h 1 1) = Equiv.swap 0 1 :=
    (congrArg P.order (hone 1)).trans ((order_doubleFamily_far (hfar 1) 1).2 hc₁)
  have hsq : pathHom (doubleDiagonal (hfar 0)) ≫ pathHom (side 1) =
      pathHom (side 0) ≫ pathHom (doubleDiagonal h) := by
    rw [← pathHom_trans, ← pathHom_trans]
    exact pathHom_eq (trans_homotopic_trans_of_square H _ _ _ _ (fun t => rfl) hone
      (fun x => rfl) fun x => rfl)
  have e := P.conjugateClass_doubleDiagonal h (by linarith) k₀ k₁
  rw [IsIso.comp_inv_eq, conjugateClass, IsIso.inv_comp_eq, Category.assoc] at e
  rw [← hside 1 (fun x => (order_doubleFamily_far (hfar x) 1).2 hc₁) k₁, reassoc_of% hsq, e,
    ← Category.assoc, hside 0 (fun x => (order_doubleFamily_far (hfar x) 0).1 hc₀) k₀]

/-- The turned crossing moves the centres as the simultaneous crossing. -/
private theorem centreFamily_turnedPath {z z' : DiscEmbeddings P.orientation 2} {C : Path z z'}
    (hε : 0 < ε) (hε' : ε < 1 / 2)
    (hC : IsRoundLift ε C (P.crossingPath a (isBystander_frontBystanders n 1)))
    (θ : C(I, I)) (hθ : ∀ t, θ t = turnTime ((t : ℝ) / 2)) {u v : Ioo (0 : ℝ) 1}
    (hu : (u : ℝ) = 1 / 2 + ε / 2) (hv : (v : ℝ) = 1 / 2 - ε / 2)
    (h : P.IsDoubleTuple a u (0 : Fin 3) a v 1 (farPoints 0)) (t : I) :
    P.centreFamily 3 (turnedPath C θ t) = doubleFamily h t t := by
  obtain ⟨hround, hcen⟩ := hC t
  let w : ℂ := ((1 / 2 : ℝ) : ℂ) + (((t : ℝ) / 2 : ℝ) : ℂ) * Complex.I
  have hw : (C t).centres 0 = P.unfold (P.bandPosition a w) := by
    rw [hcen]
    exact ((P.point_crossingFamily_self a (isBystander_frontBystanders n 1) t).trans
      (P.unfold_position (P.bandMap (a, bandMiddle t))).symm).trans
        (congrArg (fun z => P.unfold (P.bandPosition a z)) (by simp [w, bandMiddle]))
  have hchild (j : Fin 3) (z : Ioo (0 : ℝ) 1) (k : ℝ) (hz : (z : ℝ) = 1 / 2 + ε * k)
      (hj : ((DiscMotion.halfTurn 1).config (θ t)).target j = 0)
      (hx : ((DiscMotion.halfTurn 1).config (θ t)).centre j =
        k * exp (bendAngle w.im * Complex.I)) :
      (turnedPath C θ t).centres j = P.bandMap (a, slidePoint z 0 t) := by
    refine (centres_precomp_eq_unfold_band hround hε.le _ j a (w := w) (by rw [hj, hw])
      (by simp [w]; linarith) (by simp [w]; linarith) hx).trans ?_
    refine Eq.trans ?_ (P.unfold_position _)
    rw [position_bandMap]
    refine congrArg (fun z => P.unfold (P.bandPosition a z)) ?_
    simp [w, slidePoint, hz]
    ring
  refine Subtype.ext (funext fun i => Prod.ext ?_ rfl)
  show (turnedPath C θ t).centres i = (doubleFamily h t t).point i
  rw [point_doubleFamily]
  fin_cases i
  · refine (hchild 0 u (1 / 2) (by rw [hu]; ring) (by simp [halfTurn_target]) ?_).trans rfl
    simp [halfTurn_centre, exp_bendAngle_mul_I, w, hθ]
    ring
  · refine (hchild 1 v (-1 / 2) (by rw [hv]; ring) (by simp [halfTurn_target]) ?_).trans rfl
    simp [halfTurn_centre, exp_bendAngle_mul_I, w, hθ]
    ring
  · refine (centres_halfTurn_two _ _).trans ((hcen 1).trans (P.injective_position ?_))
    refine (P.position_crossingFamily_of_ne a (isBystander_frontBystanders n 1) t
      (by decide : (1 : Fin 2) ≠ 0)).trans ?_
    simp [position_farPoints, frontBystanders]

/-- The turned crossing is read as the crossing of two points at once. -/
private theorem turned_cross {z z' : DiscEmbeddings P.orientation 2} {C : Path z z'} (hε : 0 < ε)
    (hε' : ε < 1 / 2) (hC : IsRoundLift ε C (P.crossingPath a (isBystander_frontBystanders n 1)))
    (θ : C(I, I)) (hθ : ∀ t, θ t = turnTime ((t : ℝ) / 2))
    (h₀ : P.order (P.shadow 3 (((DiscMotion.halfTurn 1).config (θ 0)).precomp z)) = 1)
    (h₁ : P.order (P.shadow 3 (((DiscMotion.halfTurn 1).config (θ 1)).precomp z')) =
      Equiv.swap 0 1) :
    pathHom ((turnedPath C θ).map (P.shadow 3).continuous) ≫ P.canonicalHom _ h₁ =
      P.canonicalHom _ h₀ ≫ P.beneathPointLoop a ≫ pathHom (P.frontLoop a 2) ≫
        P.frontTurn 1 (one_mul _) := by
  let u : Ioo (0 : ℝ) 1 := ⟨1 / 2 + ε / 2, by linarith, by linarith⟩
  let v : Ioo (0 : ℝ) 1 := ⟨1 / 2 - ε / 2, by linarith, by linarith⟩
  have hu : 1 / 2 < (u : ℝ) := by simp [u]; linarith
  have hv : (v : ℝ) < 1 / 2 := by simp [v]; linarith
  have h := isDoubleTuple_farPoints (P := P) a hu hv 0
  have hc₀ : P.column (a, climbSide 0) u < P.column (a, climbSide 0) v := by
    simp [column, climbSide_zero, u, v]; linarith
  have hc₁ : P.column (a, climbSide 1) v < P.column (a, climbSide 1) u := by
    simp [column, climbSide_one, u, v]; linarith
  refine pathHom_map_shadow_comp_canonicalHom
    (fun t => hasPositiveFramings_halfTurn hε (hC t).1 _)
    ((P.order_centreFamily _).trans h₀) ((P.order_centreFamily _).trans h₁)
    (pathHom_comp_canonicalHom_congr
      (fun t => centreFamily_turnedPath hε hε' hC θ hθ rfl rfl h t)
      (doubleDiagonal_far a hu hv ((order_doubleFamily_far h 0).1 hc₀)
        ((order_doubleFamily_far h 1).2 hc₁)))

variable (P)

/-- The loop of the standard pair with the moving disc in halves is read as the loop of the second
point beneath the first followed by the loop of the first. -/
theorem readClass_pair_discFrontLoop (a : Fin n) :
    P.readClass (P.order_shadow_standard 3) (P.order_shadow_standard 3)
        ((FundamentalGroupoid.map (DiscConfiguration.pair 1).precomp).map (P.discFrontLoop a)) =
      P.beneathPointLoop a ≫ pathHom (P.frontLoop a 2) := by
  obtain ⟨L, hε'⟩ := P.nonempty_frontLift a (δ := 1 / 2) (by norm_num)
  have hε := L.pos
  refine (IsIso.inv_comp_eq _).2 ?_
  rw [L.eq_discFrontLoop]
  refine (congrArg (· ≫ _) (P.map_map_pieces (DiscConfiguration.pair 1).precomp L.shrink L.lower
    L.cross L.upper)).trans ?_
  -- shrinking, turned and not
  have hshrink (τ : I) {ν : Equiv.Perm (Fin 3)} (hτ : τ = 0 ∧ ν = 1 ∨ τ = 1 ∧ ν = Equiv.swap 0 1)
      (k : P.order (P.shadow 3 (((DiscMotion.halfTurn 1).config τ).precomp
        (standard P.frontDisc 2).as)) = ν) :
      ∃ k' : P.order (P.shadow 3 (((DiscMotion.halfTurn 1).config τ).precomp L.base)) = ν,
        pathHom ((L.shrink.map (DiscConfiguration.pair 1).precomp.continuous).map
            (P.shadow 3).continuous) ≫ pathHom ((turnTo τ L.base).map (P.shadow 3).continuous) ≫
          P.canonicalHom _ k' =
        pathHom ((turnTo τ (standard P.frontDisc 2).as).map (P.shadow 3).continuous) ≫
          P.canonicalHom _ k := by
    have hu (t : I) := L.isHalfPlaneRound_shrink t
    have hord (t : I) :
        P.order (P.centreFamily 3 (((DiscMotion.halfTurn 1).config τ).precomp (L.shrink t))) =
          ν := by
      obtain ⟨⟨u, hu', hr⟩, hc⟩ := hu t
      obtain ⟨e₀, e₁⟩ := position_centres_halfTurn hu'.1.le hr.isRound
        (by rw [hc]; simp; linarith [hu'.2]) (by rw [hc]; simp) τ
      have e₂ := congrArg P.position (centres_halfTurn_two τ (L.shrink t))
      rcases hτ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine order_eq_one_of_re ?_ ?_ <;>
          simp [e₀, e₁, e₂, hc] <;> linarith [hu'.1, hu'.2]
      · refine order_eq_swap_of_re ?_ ?_ <;>
          simp [e₀, e₁, e₂, hc, exp_pi_mul_I] <;> linarith [hu'.1, hu'.2]
    refine ⟨(P.order_centreFamily _).symm.trans (by simpa using hord 1), ?_⟩
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (pair_comp_turnTo L.shrink (ContinuousMap.const I τ)))).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
    refine pathHom_map_shadow_absorbed _ (fun t => ?_) (fun i => ?_)
        (fun t => (congrArg (fun e => P.order (P.centreFamily 3 e))
          (show turnedPath L.shrink (ContinuousMap.const I τ) t =
            ((DiscMotion.halfTurn 1).config τ).precomp (L.shrink t) from rfl)).trans (hord t)) _ _
    · obtain ⟨⟨u, hu', hr⟩, -⟩ := hu t
      exact hasPositiveFramings_halfTurn hu'.1 hr.isRound _
    · refine P.continuous_position_of_im_pos ((P.continuous_eval_embedding i).comp
        ((turnedPath L.shrink (ContinuousMap.const I τ)).continuous.prodMk continuous_const))
        fun t => ?_
      obtain ⟨⟨u, hu', hr⟩, hc⟩ := hu t
      obtain ⟨e₀, e₁⟩ := position_centres_halfTurn hu'.1.le hr.isRound
        (by rw [hc]; simp; linarith [hu'.2]) (by rw [hc]; simp) τ
      have e₂ := congrArg P.position (centres_halfTurn_two τ (L.shrink t))
      show 0 < (P.position ((((DiscMotion.halfTurn 1).config τ).precomp (L.shrink t)).centres
        i)).im
      rcases hτ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> fin_cases i <;> simp [e₀, e₁, e₂, hc, exp_pi_mul_I]
  -- the turn by nothing
  have hzero {e : DiscEmbeddings P.orientation 2}
      (g : P.order (P.shadow 3 ((DiscConfiguration.pair 1).precomp e)) = 1)
      (g' : P.order (P.shadow 3 (((DiscMotion.halfTurn 1).config 0).precomp e)) = 1) :
      pathHom ((turnTo 0 e).map (P.shadow 3).continuous) ≫ P.canonicalHom _ g' =
        P.canonicalHom _ g := by
    have key : pathHom (Path.refl (P.shadow 3 ((DiscConfiguration.pair 1).precomp e))) ≫
        P.canonicalHom _ g = P.canonicalHom _ g ≫ 𝟙 _ := by
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    refine (pathHom_comp_canonicalHom_congr (fun t => ?_) key).trans (Category.comp_id _)
    show P.shadow 3 (((DiscMotion.halfTurn 1).config (t * 0)).precomp e) = _
    rw [mul_zero, DiscMotion.halfTurn_zero]
    rfl
  -- the half turn of the small pair
  have hstd : P.order (P.shadow 3 (((DiscMotion.halfTurn 1).config 0).precomp
      (standard P.frontDisc 2).as)) = 1 := by
    rw [DiscMotion.halfTurn_zero]; exact P.order_shadow_standard 3
  have hstd' : P.order (P.shadow 3 (((DiscMotion.halfTurn 1).config 1).precomp
      (standard P.frontDisc 2).as)) = Equiv.swap 0 1 := by
    rw [DiscMotion.halfTurn_one]; exact P.order_shadow_exchanged
  obtain ⟨kb₀, hS₀⟩ := hshrink 0 (.inl ⟨rfl, rfl⟩) hstd
  obtain ⟨kb₁, hS₁⟩ := hshrink 1 (.inr ⟨rfl, rfl⟩) hstd'
  have kb : P.order (P.shadow 3 ((DiscConfiguration.pair 1).precomp L.base)) = 1 := by
    rwa [DiscMotion.halfTurn_zero] at kb₀
  have hshr : pathHom ((L.shrink.map (DiscConfiguration.pair 1).precomp.continuous).map
      (P.shadow 3).continuous) ≫ P.canonicalHom _ kb =
        P.canonicalHom _ (P.order_shadow_standard 3) := by
    rw [← hzero kb kb₀]
    exact hS₀.trans (hzero _ hstd)
  have hturn : pathHom ((turnTo 1 L.base).map (P.shadow 3).continuous) ≫ P.canonicalHom _ kb₁ =
      P.canonicalHom _ kb ≫ P.frontTurn 1 (one_mul _) := by
    have t₀ : pathHom ((turnTo 1 (standard P.frontDisc 2).as).map (P.shadow 3).continuous) ≫
        P.canonicalHom _ hstd' =
          P.canonicalHom _ (P.order_shadow_standard 3) ≫ P.frontTurn 1 (one_mul _) := by
      refine pathHom_comp_canonicalHom_congr (fun t => ?_)
        ((congrArg (· ≫ _) (map_pathHom (P.shadow 3) _).symm).trans
          ((IsIso.inv_comp_eq _).1 P.readClass_loopTurn))
      show P.shadow 3 (((DiscMotion.halfTurn 1).config (t * 1)).precomp _) = _
      rw [mul_one]
      rfl
    have h := hS₁.trans t₀
    exact (cancel_epi (pathHom ((L.shrink.map
      (DiscConfiguration.pair 1).precomp.continuous).map (P.shadow 3).continuous))).1
      (h.trans ((congrArg (· ≫ _) hshr.symm).trans (Category.assoc _ _ _)))
  -- the approaches and the crossing
  obtain ⟨l₀, l₁, hlow⟩ := turned_approach_absorbed hε hε' L.isRoundLift_lower (.inl rfl)
    (.inl ⟨rfl, rfl⟩)
  obtain ⟨u₀, u₁, hup⟩ := turned_approach_absorbed hε hε' L.isRoundLift_upper (.inr rfl)
    (.inr ⟨rfl, rfl⟩)
  let θ : C(I, I) := ⟨fun t => turnTime ((t : ℝ) / 2), continuous_turnTime.comp (by fun_prop)⟩
  have θ₀ : approachTimes 0 0 = θ 0 := by simp [approachTimes, approachHeight, θ]
  have θ₁ : approachTimes 1 0 = θ 1 := by simp [approachTimes, approachHeight, θ]
  have w₀ : approachTimes 0 1 = 0 := approachTimes_eq (.inl rfl) (by norm_num)
  have w₁ : approachTimes 1 1 = 1 := approachTimes_eq (.inr rfl) (by norm_num)
  have m₀ : P.order (P.shadow 3 (((DiscMotion.halfTurn 1).config (θ 0)).precomp L.start)) = 1 :=
    θ₀ ▸ l₀
  have m₁ : P.order (P.shadow 3 (((DiscMotion.halfTurn 1).config (θ 1)).precomp L.stop)) =
      Equiv.swap 0 1 := θ₁ ▸ u₀
  have hcross := turned_cross hε hε' L.isRoundLift_cross θ (fun _ => rfl) m₀ m₁
  have key := comp_eq_comp_of_squares (C := FundamentalGroupoid (P.PointFamily 3))
    (f := pathHom ((L.shrink.map (DiscConfiguration.pair 1).precomp.continuous).map
      (P.shadow 3).continuous))
    (k := P.canonicalHom _ (P.order_shadow_standard 3)) (k' := P.canonicalHom _ kb)
    (k₀ := pathHom ((turnTo (θ 0) L.start).map (P.shadow 3).continuous) ≫ P.canonicalHom _ m₀)
    (k₁ := pathHom ((turnTo (θ 1) L.stop).map (P.shadow 3).continuous) ≫ P.canonicalHom _ m₁)
    (X := P.beneathPointLoop a ≫ pathHom (P.frontLoop a 2) ≫ P.frontTurn 1 (one_mul _))
    (Y := inv (P.frontTurn 1 (one_mul _)))
    (g₀ := pathHom ((L.lower.map (DiscConfiguration.pair 1).precomp.continuous).map
      (P.shadow 3).continuous))
    (g₁ := pathHom ((L.upper.map (DiscConfiguration.pair 1).precomp.continuous).map
      (P.shadow 3).continuous))
    hshr ?_
    (by rw [reassoc_of% pair_comp_turnTo L.cross θ, hcross, Category.assoc]) ?_
  · refine key.trans (congrArg (P.canonicalHom _ (P.order_shadow_standard 3) ≫ ·) ?_)
    rw [Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · suffices ∀ (τ : I) (_ : approachTimes 0 0 = τ) (τ' : I) (_ : approachTimes 0 1 = τ')
        (h : P.order (P.shadow 3 (((DiscMotion.halfTurn 1).config τ).precomp L.start)) = 1)
        (h' : P.order (P.shadow 3 (((DiscMotion.halfTurn 1).config τ').precomp L.base)) = 1),
        pathHom ((L.lower.map (DiscConfiguration.pair 1).precomp.continuous).map
            (P.shadow 3).continuous) ≫ pathHom ((turnTo τ' L.base).map (P.shadow 3).continuous) ≫
          P.canonicalHom _ h' =
        pathHom ((turnTo τ L.start).map (P.shadow 3).continuous) ≫ P.canonicalHom _ h by
      rw [← hzero kb kb₀]
      exact this _ θ₀ _ w₀ m₀ kb₀
    rintro _ rfl _ rfl h h'
    rw [reassoc_of% pair_comp_turnTo L.lower (approachTimes 0), hlow]
  · suffices ∀ (τ : I) (_ : approachTimes 1 0 = τ) (τ' : I) (_ : approachTimes 1 1 = τ')
        (h : P.order (P.shadow 3 (((DiscMotion.halfTurn 1).config τ).precomp L.stop)) =
          Equiv.swap 0 1)
        (h' : P.order (P.shadow 3 (((DiscMotion.halfTurn 1).config τ').precomp L.base)) =
          Equiv.swap 0 1),
        pathHom ((L.upper.map (DiscConfiguration.pair 1).precomp.continuous).map
            (P.shadow 3).continuous) ≫ pathHom ((turnTo τ' L.base).map (P.shadow 3).continuous) ≫
          P.canonicalHom _ h' =
        pathHom ((turnTo τ L.stop).map (P.shadow 3).continuous) ≫ P.canonicalHom _ h by
      rw [← this _ θ₁ _ w₁ m₁ kb₁, hturn, Category.assoc, Category.assoc,
        IsIso.hom_inv_id, Category.comp_id]
    rintro _ rfl _ rfl h h'
    rw [reassoc_of% pair_comp_turnTo L.upper (approachTimes 1), hup]

/-- With the moving disc in halves, the loop of the pair is the loop of the second disc beneath the
first followed by that of the first. -/
theorem map_pair_discFrontLoop (a : Fin n) :
    (FundamentalGroupoid.map (DiscConfiguration.pair 1).precomp).map (P.discFrontLoop a) =
      DiscCocone.beneathLoop P.frontDisc (P.tripleFrontLoop a) ≫ P.tripleFrontLoop a :=
  P.eq_beneathLoop_comp_tripleFrontLoop P.readClass_loopTurn a (P.readClass_pair_discFrontLoop a)

end Canon.GluingPattern

end
