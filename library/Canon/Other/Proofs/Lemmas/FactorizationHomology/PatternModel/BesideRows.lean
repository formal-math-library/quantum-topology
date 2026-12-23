import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternFrontLift
import Canon.Other.Proofs.Lemmas.FactorizationHomology.RowConfigurations

/-!
# Rows beside the loop of two discs

Smaller discs in a row, one at the centre of the looping disc of the pair and all the others inside
the waiting one, go along the representatives of the loop. On the approaches they keep one order,
the looping disc first, so these are straight; over the crossing their shadow is, up to the
lengths of the framings, the crossing with the others at their places in the half plane.

## Main definitions

* `Canon.DiscConfiguration.IsBesideRow`: such rows.
* `Canon.GluingPattern.besidePlaces`: the places of the bystanders of the crossing.

## Main results

* `Canon.GluingPattern.FrontLift.order_beside_base`: the common order.
* `Canon.GluingPattern.FrontLift.pathHom_beside_shrink`, with `_lower` and `_upper`: straight.
* `Canon.GluingPattern.FrontLift.pathHom_beside_cross`: the crossing.
-/

open CategoryTheory Set Topology Complex
open scoped unitInterval

noncomputable section

namespace Canon

/-- A row with one disc about the centre of the disc `0` and the others in the disc `1`, increasing
there. -/
structure DiscConfiguration.IsBesideRow {s : ℕ} (K : DiscConfiguration (s + 1) 2)
    (j : Fin (s + 1)) : Prop extends K.IsRow where
  /-- The disc `j` is in the looping one. -/
  target_self : K.target j = 0
  /-- It is at its centre. -/
  centre_self : K.centre j = 0
  /-- The others are in the waiting one. -/
  target_of_ne : ∀ i, i ≠ j → K.target i = 1
  /-- They are in the order of their numbers. -/
  re_centre_lt : ∀ i l, i ≠ j → l ≠ j → i < l → (K.centre i).re < (K.centre l).re

namespace GluingPattern

open ModuleCocone (standard)

variable {n : ℕ} (P : GluingPattern n) {r : ℕ}

/-- A point with position in the upper half plane is off the cocores. -/
theorem notMem_cocore_of_im_pos {x : P.Surface} (hx : 0 < (P.position x).im) (a : Fin n) :
    x ∉ P.cocore a := by
  rintro ⟨w, hw, rfl⟩
  simp only [mem_ofPred_eq] at hw
  rw [position_bandMap, P.bandPosition_of_nonpos hw.le] at hx
  simp [lowerEnd, hw] at hx
  linarith

/-- A moving point in the half plane has continuous positions. -/
theorem continuous_position_of_im_pos {Z : Type*} [TopologicalSpace Z] {f : Z → P.Surface}
    (hf : Continuous f) (him : ∀ z, 0 < (P.position (f z)).im) :
    Continuous fun z => P.position (f z) :=
  continuous_iff_continuousAt.2 fun z => ContinuousAt.comp (g := P.position)
    (P.continuousAt_position (P.notMem_cocore_of_im_pos (him z))) hf.continuousAt

variable {P} in
/-- The centre of a smaller disc in a round disc in the half plane. -/
theorem centres_precomp_eq_unfold {m : ℕ} {e : DiscEmbeddings P.orientation r} {a : Fin r → ℂ}
    (h : P.IsRound e a) (c : DiscConfiguration m r) (i : Fin m) {w : ℂ}
    (hw : P.position (e.centres (c.target i)) = w) (hpos : 0 < w.im)
    (ha : ‖a (c.target i)‖ ≤ w.im) :
    (c.precomp e).centres i = P.unfold (w + a (c.target i) * c.centre i) ∧
      0 < (w + a (c.target i) * c.centre i).im := by
  have := P.eq_unfold_of_isRound h ((P.unfold_position _).symm.trans (congrArg P.unfold hw)) hpos ha
    (c.toFun (i, planeDiscCentre)).2
  show e.1 (c.toFun (i, planeDiscCentre)) = _ ∧ _
  simpa [DiscConfiguration.toFun, planeDiscCentre] using this

/-- Round discs of one radius at most one half, the second clear of the first. -/
def IsBesideStage (e : DiscEmbeddings P.orientation 2) : Prop :=
  (∃ u : ℝ, u ∈ Ioc 0 (1 / 2) ∧ P.IsRound e fun _ => (u : ℂ)) ∧
    P.IsFrontClear (P.centreFamily 2 e)

/-- The places of the bystanders of the crossing beside a row. -/
def besidePlaces (n : ℕ) (ε : ℝ) {s : ℕ} (K : DiscConfiguration (s + 1) 2) (i : Fin (s + 1)) :
    ℂ :=
  frontBystanders n 1 1 + (ε : ℂ) * K.centre i

variable {P}

/-- Equal paths agree between straight classes. -/
theorem pathHom_comp_straightHom_of_eq {c c' d d' : P.PointFamily r} {p : Path c c'}
    {q : Path d d'} (hpq : ∀ t, p t = q t) (h₀ : P.order c = P.order d)
    (h₁ : P.order c' = P.order d') :
    pathHom p ≫ P.straightHom c' d' h₁ = P.straightHom c d h₀ ≫ pathHom q := by
  obtain rfl : c = d := by rw [← p.source, hpq, q.source]
  obtain rfl : c' = d' := by rw [← p.target, hpq, q.target]
  obtain rfl : p = q := Path.ext (funext hpq)
  rw [straightHom_self, straightHom_self]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

variable {s : ℕ} {K : DiscConfiguration (s + 1) 2} {j : Fin (s + 1)}
  {e e' : DiscEmbeddings P.orientation 2}

/-- The disc beside the row is about the centre of the looping one. -/
theorem centres_precomp_self (hK : K.IsBesideRow j) (e : DiscEmbeddings P.orientation 2) :
    (K.precomp e).centres j = e.centres 0 :=
  congrArg e.1 (Prod.ext hK.target_self (Subtype.ext (by
    simp [DiscConfiguration.toFun, planeDiscCentre, hK.centre_self])))

/-- The positions of the others. -/
theorem position_centres_precomp_beside (hK : K.IsBesideRow j) {u : ℝ} (hu : u ∈ Ioc 0 (1 / 2))
    (he : P.IsRound e fun _ => (u : ℂ)) (h₁ : 1 ≤ (P.position (e.centres 1)).im)
    {i : Fin (s + 1)} (hi : i ≠ j) :
    P.position ((K.precomp e).centres i) = P.position (e.centres 1) + (u : ℂ) * K.centre i := by
  obtain ⟨h, hp⟩ := centres_precomp_eq_unfold he K i (w := P.position (e.centres 1))
    (by rw [hK.target_of_ne i hi]) (by linarith)
    (by rw [norm_real, Real.norm_of_nonneg hu.1.le]; linarith [hu.2])
  rw [h, P.position_unfold_of_im_pos hp]

/-- The bystanders of the crossing beside a row. -/
theorem isBystander_besidePlaces (hK : K.IsBesideRow j) {ε : ℝ} (hε : 0 < ε) :
    IsBystander j (besidePlaces n ε K) := by
  have hlt {i l : Fin (s + 1)} (hi : i ≠ j) (hl : l ≠ j) (hil : i < l) :
      (besidePlaces n ε K i).re < (besidePlaces n ε K l).re := by
    simp only [besidePlaces, add_re, re_ofReal_mul]
    nlinarith [hK.re_centre_lt i l hi hl hil]
  refine ⟨fun i hi l hl h => ?_, fun i _ => ?_⟩
  · rcases lt_trichotomy i l with hil | hil | hil
    · exact absurd (congrArg re h) (hlt hi hl hil).ne
    · exact hil
    · exact absurd (congrArg re h) (hlt hl hi hil).ne'
  · simp [besidePlaces, frontBystanders, hK.im_centre]

/-- The bystanders stand in the order of their numbers. -/
theorem lexKey_besidePlaces_lt (hK : K.IsBesideRow j) {ε : ℝ} (hε : 0 < ε) {i l : Fin (s + 1)}
    (hi : i ≠ j) (hl : l ≠ j) (hil : i < l) :
    lexKey (besidePlaces n ε K i) < lexKey (besidePlaces n ε K l) := by
  refine lexKey_lt_lexKey.2 (.inl ?_)
  simp only [besidePlaces, add_re, re_ofReal_mul]
  nlinarith [hK.re_centre_lt i l hi hl hil]

/-- Inside a stage the looping disc is first and then the others are by their numbers. -/
theorem IsBesideStage.order_shadow_precomp (hK : K.IsBesideRow j) (he : P.IsBesideStage e) :
    P.order (P.shadow (s + 1) (K.precomp e)) = j.cycleRange.symm := by
  obtain ⟨⟨u, hu, hr⟩, hi, hre⟩ := he
  simp only [point_centreFamily] at hi hre
  rw [← order_centreFamily]
  refine P.order_eq_iff.2 fun x y hxy => lexKey_lt_lexKey.2 (.inl ?_)
  show (P.position ((K.precomp e).centres (j.cycleRange.symm x))).re <
    (P.position ((K.precomp e).centres (j.cycleRange.symm y))).re
  revert hxy
  refine Fin.cases ?_ (fun l => ?_) y <;> intro hxy
  · exact absurd hxy (Fin.not_lt_zero _)
  rw [Fin.cycleRange_symm_succ,
    position_centres_precomp_beside hK hu hr hi (Fin.succAbove_ne j l)]
  revert hxy
  refine Fin.cases ?_ (fun i => ?_) x <;> intro hxy
  · rw [Fin.cycleRange_symm_zero, centres_precomp_self hK]
    have h₁ := abs_le.1 ((abs_re_le_norm (K.centre (j.succAbove l))).trans
      ((le_add_of_nonneg_right (norm_nonneg _)).trans (K.inside (j.succAbove l))))
    simp only [add_re, re_ofReal_mul]
    nlinarith [hu.1, hu.2, h₁.1]
  · rw [Fin.cycleRange_symm_succ,
      position_centres_precomp_beside hK hu hr hi (Fin.succAbove_ne j i)]
    simp only [add_re, re_ofReal_mul]
    nlinarith [hu.1, hK.re_centre_lt _ _ (Fin.succAbove_ne j i) (Fin.succAbove_ne j l)
      (Fin.strictMono_succAbove j (Fin.succ_lt_succ_iff.1 hxy))]

/-- The standard pair beside a row has that order. -/
theorem order_beside_standard (hK : K.IsBesideRow j) :
    P.order (P.shadow (s + 1) (K.precomp (standard P.frontDisc 2).as)) = j.cycleRange.symm := by
  refine IsBesideStage.order_shadow_precomp hK ⟨⟨1 / 2, by norm_num, ?_⟩, ?_⟩
  · simpa using P.isHalfPlaneRound_standard_two.isRound
  · simp [IsFrontClear, position_centres_standard_two]

/-- Inside a stage the framings are positive. -/
theorem IsBesideStage.hasPositiveFramings_precomp (hK : K.IsBesideRow j) (he : P.IsBesideStage e) :
    P.HasPositiveFramings (K.precomp e) := by
  obtain ⟨⟨u, hu, hr⟩, -⟩ := he
  exact hr.hasPositiveFramings_precomp (b := fun _ => u) (fun _ => hu.1) K fun j =>
    ⟨_, hK.re_scale_pos j, hK.scale_eq j⟩

/-- A motion through stages on which the looping centre has continuous position is straight beside
a row. -/
theorem exists_pathHom_beside_eq_straightHom (hK : K.IsBesideRow j) (E : Path e e')
    (hE : ∀ t, P.IsBesideStage (E t))
    (hpos : Continuous fun t => P.position ((E t).centres 0)) :
    ∃ h : P.order (P.shadow (s + 1) (K.precomp e)) = P.order (P.shadow (s + 1) (K.precomp e')),
      pathHom ((E.map K.precomp.continuous).map (P.shadow (s + 1)).continuous) =
        P.straightHom _ _ h := by
  refine ⟨_, pathHom_eq_straightHom _ (fun i => ?_) (fun t i => ?_) fun t => ?_⟩
  · show Continuous fun t => P.position ((K.precomp (E t)).centres i)
    rcases eq_or_ne i j with rfl | hi
    · simp only [centres_precomp_self hK]
      exact hpos
    refine P.continuous_position_of_im_pos ((PointFamily.continuous_point i).comp
      ((P.centreFamily (s + 1)).continuous.comp (K.precomp.continuous.comp E.continuous)))
      fun t => ?_
    obtain ⟨⟨u, hu, hr⟩, h₁, -⟩ := hE t
    rw [point_centreFamily] at h₁
    show 0 < (P.position ((K.precomp (E t)).centres i)).im
    rw [position_centres_precomp_beside hK hu hr h₁ hi]
    simp [hK.im_centre]
    linarith
  · obtain ⟨v, hv, h⟩ := (hE t).hasPositiveFramings_precomp hK i
    show (P.shadow (s + 1) (K.precomp (E t))).framing i ∈ slitPlane
    rw [h]
    exact ofReal_mem_slitPlane.2 hv
  · show P.order (P.shadow (s + 1) (K.precomp (E t))) = _
    rw [(hE t).order_shadow_precomp hK]
    have := hE 0
    rw [E.source] at this
    rw [this.order_shadow_precomp hK]

namespace FrontLift

variable {a : Fin n} (L : P.FrontLift a)

/-- The discs of the representatives have radius at most one half. -/
theorem ε_le_half : L.ε ≤ 1 / 2 := by
  obtain ⟨⟨u, hu, hr⟩, -⟩ := L.isHalfPlaneRound_shrink 1
  have hr₁ := hr.isRound
  have hr₂ := (L.isRoundLift_lower 1).1
  rw [Path.target] at hr₁ hr₂
  let z : PlaneDisc := ⟨1 / 2, by simp; norm_num⟩
  have h := (hr₁ 0 z).symm.trans (hr₂ 0 z)
  have : (u : ℂ) = (L.ε : ℂ) := mul_right_cancel₀ (by simp [z]) (add_left_cancel h)
  rw [← Complex.ofReal_inj.1 this]
  exact hu.2

/-- A family over a front clear one is a stage. -/
theorem isBesideStage_of_isRoundLift {f f' : DiscEmbeddings P.orientation 2} {E : Path f f'}
    {c c' : P.PointFamily 2} {γ : Path c c'} (hE : IsRoundLift L.ε E γ)
    (hγ : ∀ t, P.IsFrontClear (γ t)) (t : I) : P.IsBesideStage (E t) := by
  refine ⟨⟨L.ε, ⟨L.pos, L.ε_le_half⟩, (hE t).1⟩, ?_⟩
  simp only [IsFrontClear, point_centreFamily, (hE t).2]
  exact hγ t

/-- The shrinking goes through stages. -/
theorem isBesideStage_shrink (t : I) : P.IsBesideStage (L.shrink t) := by
  obtain ⟨⟨u, hu, hr⟩, hc⟩ := L.isHalfPlaneRound_shrink t
  refine ⟨⟨u, hu, hr.isRound⟩, ?_⟩
  simp only [IsFrontClear, point_centreFamily, hc]
  simp

/-- The approach to the start goes through stages. -/
theorem isBesideStage_lower (t : I) : P.IsBesideStage (L.lower t) :=
  L.isBesideStage_of_isRoundLift L.isRoundLift_lower (P.isFrontClear_frontApproach a 0) t

/-- The approach to the end goes through stages. -/
theorem isBesideStage_upper (t : I) : P.IsBesideStage (L.upper t) :=
  L.isBesideStage_of_isRoundLift L.isRoundLift_upper (P.isFrontClear_frontApproach a 1) t

/-- The crossing goes through stages. -/
theorem isBesideStage_cross (t : I) : P.IsBesideStage (L.cross t) :=
  L.isBesideStage_of_isRoundLift L.isRoundLift_cross (P.isFrontClear_crossingFamily a) t

variable (hK : K.IsBesideRow j)

include L hK

/-- The order of the small pair beside a row. -/
theorem order_beside_base :
    P.order (P.shadow (s + 1) (K.precomp L.base)) = j.cycleRange.symm := by
  have h := L.isBesideStage_shrink 1
  rw [Path.target] at h
  exact h.order_shadow_precomp hK

/-- The order at the start of the crossing beside a row. -/
theorem order_beside_start :
    P.order (P.shadow (s + 1) (K.precomp L.start)) = j.cycleRange.symm := by
  have h := L.isBesideStage_cross 0
  rw [Path.source] at h
  exact h.order_shadow_precomp hK

/-- The order at the end of the crossing beside a row. -/
theorem order_beside_stop :
    P.order (P.shadow (s + 1) (K.precomp L.stop)) = j.cycleRange.symm := by
  have h := L.isBesideStage_cross 1
  rw [Path.target] at h
  exact h.order_shadow_precomp hK

/-- The shrinking is straight beside a row. -/
theorem pathHom_beside_shrink :
    pathHom ((L.shrink.map K.precomp.continuous).map (P.shadow (s + 1)).continuous) =
      P.straightHom _ _ ((order_beside_standard hK).trans (L.order_beside_base hK).symm) := by
  obtain ⟨_, e⟩ := exists_pathHom_beside_eq_straightHom hK L.shrink L.isBesideStage_shrink
    ((continuous_const (y := ((((0 : Fin 2) : ℕ) : ℂ) + Complex.I))).congr fun t =>
      ((L.isHalfPlaneRound_shrink t).2 0).symm)
  exact e

/-- The approach to the start is straight beside a row. -/
theorem pathHom_beside_lower :
    pathHom ((L.lower.map K.precomp.continuous).map (P.shadow (s + 1)).continuous) =
      P.straightHom _ _ ((L.order_beside_start hK).trans (L.order_beside_base hK).symm) := by
  obtain ⟨_, e⟩ := exists_pathHom_beside_eq_straightHom hK L.lower L.isBesideStage_lower
    ((P.continuous_position_canonicalPath _ 0).congr fun t => by
      rw [(L.isRoundLift_lower t).2]
      rfl)
  exact e

/-- The approach to the end is straight beside a row. -/
theorem pathHom_beside_upper :
    pathHom ((L.upper.map K.precomp.continuous).map (P.shadow (s + 1)).continuous) =
      P.straightHom _ _ ((L.order_beside_stop hK).trans (L.order_beside_base hK).symm) := by
  obtain ⟨_, e⟩ := exists_pathHom_beside_eq_straightHom hK L.upper L.isBesideStage_upper
    ((P.continuous_position_canonicalPath _ 0).congr fun t => by
      rw [(L.isRoundLift_upper t).2]
      rfl)
  exact e

/-- The centres over the crossing are the crossing beside the bystanders. -/
theorem centreFamily_precomp_cross (t : I) :
    P.centreFamily (s + 1) (K.precomp (L.cross t)) =
      P.crossingFamily a (isBystander_besidePlaces (n := n) hK L.pos) t := by
  have hc := (L.isRoundLift_cross t).2
  refine Subtype.ext (funext fun i => Prod.ext ?_ rfl)
  show (K.precomp (L.cross t)).centres i =
    (P.crossingFamily a (isBystander_besidePlaces (n := n) hK L.pos) t).point i
  rcases eq_or_ne i j with rfl | hi
  · rw [centres_precomp_self hK, hc, point_crossingFamily_self]
    exact P.point_crossingFamily_self a (isBystander_frontBystanders n 1) t
  · have hw : P.position ((L.cross t).centres 1) = frontBystanders n 1 1 := by
      rw [hc]
      exact P.position_crossingFamily_of_ne a (isBystander_frontBystanders n 1) t (by decide)
    refine P.injective_position ?_
    rw [P.position_crossingFamily_of_ne a _ t hi,
      position_centres_precomp_beside hK ⟨L.pos, L.ε_le_half⟩ (L.isRoundLift_cross t).1
        (by rw [hw]; simp [frontBystanders]) hi, hw]
    rfl

/-- The crossing beside a row is the crossing with the bystanders. -/
theorem pathHom_beside_cross :
    ∃ h₀ h₁, pathHom ((L.cross.map K.precomp.continuous).map (P.shadow (s + 1)).continuous) ≫
        P.straightHom _ (P.crossingFamily a (isBystander_besidePlaces (n := n) hK L.pos) 1) h₁ =
      P.straightHom _ (P.crossingFamily a (isBystander_besidePlaces (n := n) hK L.pos) 0) h₀ ≫
        pathHom (P.crossingPath a (isBystander_besidePlaces (n := n) hK L.pos)) := by
  have e (t : I) := L.centreFamily_precomp_cross hK t
  have e₀ := e 0
  have e₁ := e 1
  rw [Path.source] at e₀
  rw [Path.target] at e₁
  have g₀ := (congrArg P.order e₀).symm.trans (P.order_centreFamily _)
  have g₁ := (congrArg P.order e₁).symm.trans (P.order_centreFamily _)
  refine ⟨g₀.symm, g₁.symm, ?_⟩
  rw [← straightHom_trans (P.order_centreFamily _).symm (congrArg P.order e₁),
    ← straightHom_trans (P.order_centreFamily _).symm (congrArg P.order e₀)]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (pathHom_map_shadow_comp_scaleHom (L.cross.map K.precomp.continuous)
    fun t => (L.isBesideStage_cross t).hasPositiveFramings_precomp hK)).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
  exact pathHom_comp_straightHom_of_eq e _ _

end FrontLift

end GluingPattern

end Canon

end
