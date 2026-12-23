/-
A cobordism with tubes and solid tubes.
-/
import Canon.Lemmas.BordismPresentation.Model.TimeReverse
import Canon.Lemmas.Supplements.TuraevViro.CirclePoint
import Canon.Lemmas.Supplements.TuraevViro.Circles
import Canon.Lemmas.Supplements.TuraevViro.TubeSpaces

/-!
# The cobordism with tubes is a cobordism with solid tubes

The space `Supplements.Tubes.TubedCobordism W` has its sides collapsed and tubes in a collar of
the target.  It is homeomorphic to `W` itself with a solid tube `D² × [0, 1]` glued to each side.

## Main result

* `Supplements.Tubes.exists_homeomorph_withSolidTubes`
-/

open BordismB ShortProofs.TuraevViroExtended Set Function Manifold Topology

noncomputable section

namespace Supplements.Tubes

variable {N : ClosedOrientedManifold 1} {S S' : BordismB (ClosedOrientedManifold.empty 1) N}
  (W : TwoBordism S S')

/-! ### Solid tubes -/

variable {ι : Type}

/-- The cobordism `W` with a solid tube `D² × [0, 1]` glued to each of its sides. -/
abbrev WithSolidTubes (c : ι × Circle → N.carrier) : Type :=
  Quot fun a b : W.carrier ⊕ (ι × Metric.closedBall (0 : ℂ) 1) × unitInterval =>
    ∃ (j : ι) (z : Metric.closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ = 1) (t : unitInterval),
      a = .inl (sidePoint W t (c (j, ⟨z, mem_sphere_zero_iff_norm.2 hz⟩))) ∧ b = .inr ((j, z), t)

open Classical in
/-- The normal form of a point: a point of a rim is taken in the cobordism. -/
def tubeForm (c : ι × Circle → N.carrier) :
    W.carrier ⊕ (ι × Metric.closedBall (0 : ℂ) 1) × unitInterval →
      W.carrier ⊕ (ι × Metric.closedBall (0 : ℂ) 1) × unitInterval
  | .inl w => .inl w
  | .inr ((j, z), t) => if hz : ‖(z : ℂ)‖ = 1 then
      .inl (sidePoint W t (c (j, ⟨z, mem_sphere_zero_iff_norm.2 hz⟩))) else .inr ((j, z), t)

variable (c : ι × Circle → N.carrier)

/-- Two points agree if and only if they have the same normal form. -/
theorem solid_mk_eq_iff {a b : W.carrier ⊕ (ι × Metric.closedBall (0 : ℂ) 1) × unitInterval} :
    (Quot.mk _ a : WithSolidTubes W c) = Quot.mk _ b ↔ tubeForm W c a = tubeForm W c b := by
  constructor
  · intro h
    refine congrArg (Quot.lift (tubeForm W c) fun a b hab => ?_) h
    obtain ⟨j, z, hz, t, rfl, rfl⟩ := hab
    simp [tubeForm, hz]
  · have key : ∀ a, (Quot.mk _ a : WithSolidTubes W c) = Quot.mk _ (tubeForm W c a) := by
      rintro (w | ⟨⟨j, z⟩, t⟩)
      · rfl
      · simp only [tubeForm]
        split_ifs with hz
        · refine Eq.symm (Quot.sound ?_)
          exact ⟨j, z, hz, t, rfl, rfl⟩
        · rfl
    intro h
    rw [key a, key b, h]

/-- The cobordism is a part of itself with solid tubes. -/
theorem solid_inl_eq_inl {a b : W.carrier} :
    (Quot.mk _ (.inl a) : WithSolidTubes W c) = Quot.mk _ (.inl b) ↔ a = b :=
  (solid_mk_eq_iff W c).trans Sum.inl_injective.eq_iff

/-- A solid tube meets the cobordism in its side. -/
theorem solid_inl_eq_inr {a : W.carrier} {j : ι} {z : Metric.closedBall (0 : ℂ) 1}
    {t : unitInterval} : (Quot.mk _ (.inl a) : WithSolidTubes W c) = Quot.mk _ (.inr ((j, z), t)) ↔
      ∃ hz : ‖(z : ℂ)‖ = 1, a = sidePoint W t (c (j, ⟨z, mem_sphere_zero_iff_norm.2 hz⟩)) := by
  rw [solid_mk_eq_iff]
  simp only [tubeForm]
  split_ifs with hz <;> simp [hz]

/-- The solid tubes are embedded. -/
theorem solid_inr_eq_inr {c : ι × Circle → N.carrier} (hc : Injective c)
    {b b' : (ι × Metric.closedBall (0 : ℂ) 1) × unitInterval} :
    (Quot.mk _ (.inr b) : WithSolidTubes W c) = Quot.mk _ (.inr b') ↔ b = b' := by
  obtain ⟨⟨j, z⟩, t⟩ := b
  obtain ⟨⟨j', z'⟩, t'⟩ := b'
  rw [solid_mk_eq_iff]
  simp only [tubeForm]
  split_ifs with hz hz' hz'
  · rw [Sum.inl_injective.eq_iff]
    constructor
    · intro h
      obtain ⟨rfl, h'⟩ := sidePoint_injective W h
      obtain ⟨rfl, h₂⟩ := Prod.mk.inj (hc h')
      obtain rfl : z = z' := Subtype.ext (congrArg (fun w : Circle => (w : ℂ)) h₂)
      rfl
    · intro h
      simp_all
  · simp only [Prod.mk.injEq, false_iff]
    rintro ⟨⟨-, rfl⟩, -⟩
    exact hz' hz
  · simp only [Prod.mk.injEq, false_iff]
    rintro ⟨⟨-, rfl⟩, -⟩
    exact hz hz'
  · exact Sum.inr_injective.eq_iff

/-! ### The comparison -/

/-- The pieces of the cobordism with tubes. -/
abbrev Pieces : Type :=
  W.carrier ⊕ S'.carrier × unitInterval ⊕ (N.carrier × unitInterval) × unitInterval

/-- The pieces in the collapsed model. -/
def toTubed : Pieces W → TubedCobordism W
  | .inl w => ⟨(Quot.mk _ (.inl (Quot.mk _ w)), 0), Or.inl rfl⟩
  | .inr (.inl (q, t)) => ⟨(Quot.mk _ (.inl (Quot.mk _ (W.targetCollar (⟨0, le_rfl⟩, q)))), t),
      Or.inr ⟨_, Or.inl ⟨_, ⟨q, rfl⟩, rfl⟩, rfl⟩⟩
  | .inr (.inr (z, t)) => ⟨(Quot.mk _ (.inr z), t), Or.inr ⟨_, Or.inr ⟨z, rfl⟩, rfl⟩⟩

theorem continuous_toTubed : Continuous (toTubed W) := by
  refine continuous_sum_dom.2 ⟨?_, continuous_sum_dom.2 ⟨?_, ?_⟩⟩ <;>
    refine Continuous.subtype_mk ?_ _
  · exact (continuous_quot_mk.comp (continuous_inl.comp continuous_quot_mk)).prodMk
      continuous_const
  · refine (continuous_quot_mk.comp (continuous_inl.comp (continuous_quot_mk.comp ?_))).prodMk
      continuous_snd
    exact W.isLocalDiffeomorph_targetCollar.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_fst)
  · exact (continuous_quot_mk.comp (continuous_inr.comp continuous_fst)).prodMk continuous_snd

theorem surjective_toTubed : Surjective (toTubed W) := by
  rintro ⟨⟨x, t⟩, h⟩
  rcases id h with h₀ | ⟨_, ⟨_, ⟨q, rfl⟩, rfl⟩ | ⟨z, rfl⟩, rfl⟩
  · obtain rfl : t = 0 := h₀
    rcases x with ⟨⟨⟨w⟩⟩ | z⟩
    · exact ⟨.inl w, rfl⟩
    · exact ⟨.inr (.inr (z, 0)), rfl⟩
  · exact ⟨.inr (.inl (q, t)), rfl⟩
  · exact ⟨.inr (.inr (z, t)), rfl⟩

theorem norm_mul_circle (s : unitInterval) (z : Circle) : ‖((s : ℝ) : ℂ) * z‖ = s := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg s.2.1]

/-- The point of the disc at distance `s` from the centre in the direction `z`. -/
def discPoint (s : unitInterval) (z : Circle) : Metric.closedBall (0 : ℂ) 1 :=
  ⟨(s : ℝ) * z, mem_closedBall_zero_iff.2 ((norm_mul_circle s z).trans_le s.2.2)⟩

/-- Polar coordinates are unique away from the centre. -/
theorem discPoint_eq_iff {s s' : unitInterval} {z z' : Circle} :
    discPoint s z = discPoint s' z' ↔ s = s' ∧ (s = 0 ∨ z = z') := by
  constructor
  · intro h
    have h' := congrArg Subtype.val h
    obtain rfl : s = s' := Subtype.ext
      ((norm_mul_circle s z).symm.trans ((congrArg norm h').trans (norm_mul_circle s' z')))
    refine ⟨rfl, or_iff_not_imp_left.2 fun hs => Subtype.ext ?_⟩
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 fun h₀ => hs (Subtype.ext h₀)) h'
  · rintro ⟨rfl, rfl | rfl⟩
    · exact Subtype.ext (by simp [discPoint])
    · rfl

/-- Every point of the disc has polar coordinates. -/
theorem exists_discPoint_eq (z : Metric.closedBall (0 : ℂ) 1) : ∃ s u, discPoint s u = z := by
  have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  by_cases h0 : (z : ℂ) = 0
  · exact ⟨0, 1, Subtype.ext (by simp [discPoint, h0])⟩
  · refine ⟨⟨‖(z : ℂ)‖, norm_nonneg _, hz⟩, ⟨z / ‖(z : ℂ)‖, ?_⟩, Subtype.ext ?_⟩
    · refine mem_sphere_zero_iff_norm.2 ?_
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)]
    · exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0))

variable [TopologicalSpace ι] (e a δ : ℝ) (c : ι × Circle ≃ₜ N.carrier)

/-- The pieces in the disjoint union of the cobordism and the solid tubes. -/
def preSolid : Pieces W → W.carrier ⊕ (ι × Metric.closedBall (0 : ℂ) 1) × unitInterval
  | .inl w => .inl (sourcePush (BordismPresentation.timeReverse W) e a δ w)
  | .inr (.inl (q, t)) => .inl (sourceSink (BordismPresentation.timeReverse W) e a δ
      (unitInterval.symm t, q))
  | .inr (.inr ((y, s), t)) => .inr (((c.symm y).1, discPoint s (c.symm y).2), t)

/-- The pieces in the cobordism with solid tubes. -/
def toSolid (x : Pieces W) : WithSolidTubes W c :=
  Quot.mk _ (preSolid W e a δ c x)

/-- The sides of the cobordism read backwards. -/
theorem sidePoint_timeReverse (u : unitInterval) (y : N.carrier) :
    sidePoint (BordismPresentation.timeReverse W) u y = sidePoint W (unitInterval.symm u) y := by
  show W.outCollar (halfLineMk 0, BordismPresentation.cylinderFlip N
    ((cylinderDiffeomorph N).symm (u, y))) = W.outCollar _
  refine congrArg (fun q => W.outCollar (halfLineMk 0, q)) ?_
  show (cylinderDiffeomorph N).symm (BordismPresentation.segmentFlip
    (cylinderDiffeomorph N ((cylinderDiffeomorph N).symm (u, y))).1,
      (cylinderDiffeomorph N ((cylinderDiffeomorph N).symm (u, y))).2) = _
  rw [(cylinderDiffeomorph N).apply_symm_apply]
  exact congrArg (fun v => (cylinderDiffeomorph N).symm (v, y))
    (Subtype.ext (BordismPresentation.coe_segmentFlip u))

/-- The same sides are collapsed in the cobordism read backwards. -/
theorem mk_timeReverse_eq_iff {x x' : W.carrier} :
    Quot.mk (BordismPresentation.timeReverse W).SameSegment x = Quot.mk _ x' ↔
      Quot.mk W.SameSegment x = Quot.mk _ x' := by
  refine (collapsed_mk_eq_iff (BordismPresentation.timeReverse W)).trans
    (Iff.trans ?_ (collapsed_mk_eq_iff W).symm)
  simp only [sidePoint_timeReverse]
  refine or_congr Iff.rfl (exists_congr fun y => ⟨?_, ?_⟩)
  · exact fun ⟨u, u', h⟩ => ⟨_, _, h⟩
  · exact fun ⟨u, u', h, h'⟩ => ⟨unitInterval.symm u, unitInterval.symm u',
      h.trans (congrArg (sidePoint W · y) (unitInterval.symm_symm u).symm),
      h'.trans (congrArg (sidePoint W · y) (unitInterval.symm_symm u').symm)⟩

/-- A point of a tube lies in the cobordism if and only if it lies on the rim. -/
theorem solid_inl_eq_disc {x : W.carrier} {y : N.carrier} {s t : unitInterval} :
    (Quot.mk _ (.inl x) : WithSolidTubes W c) =
        Quot.mk _ (.inr (((c.symm y).1, discPoint s (c.symm y).2), t)) ↔
      s = 1 ∧ x = sidePoint W t y := by
  have key : ∀ v : Circle, (v : ℂ) = discPoint 1 (c.symm y).2 → c ((c.symm y).1, v) = y := by
    intro v hv
    obtain rfl : v = (c.symm y).2 := Subtype.ext (hv.trans (by simp [discPoint]))
    exact c.apply_symm_apply y
  refine (solid_inl_eq_inr W c).trans ?_
  constructor
  · rintro ⟨hz, rfl⟩
    obtain rfl : s = 1 := Subtype.ext ((norm_mul_circle s (c.symm y).2).symm.trans hz)
    exact ⟨rfl, congrArg (sidePoint W t) (key _ rfl)⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨norm_mul_circle 1 _, congrArg (sidePoint W t) (key _ rfl).symm⟩

variable {W e a δ} (h : IsPushData (BordismPresentation.timeReverse W) e a δ)
include h

theorem continuous_preSolid : Continuous (preSolid W e a δ c) := by
  refine continuous_sum_dom.2 ⟨?_, continuous_sum_dom.2 ⟨?_, ?_⟩⟩
  · exact continuous_inl.comp h.continuous_sourcePush
  · exact continuous_inl.comp (h.continuous_sourceSink.comp
      ((unitInterval.continuous_symm.comp continuous_snd).prodMk continuous_fst))
  · refine continuous_inr.comp (Continuous.prodMk (Continuous.prodMk
      ?_ (Continuous.subtype_mk ?_ _)) continuous_snd)
    · exact continuous_fst.comp (c.symm.continuous.comp (continuous_fst.comp continuous_fst))
    · exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp
        (continuous_snd.comp continuous_fst))).mul (continuous_subtype_val.comp
          (continuous_snd.comp (c.symm.continuous.comp (continuous_fst.comp continuous_fst))))

theorem surjective_preSolid : Surjective (preSolid W e a δ c) := by
  rintro (w | ⟨⟨j, z⟩, t⟩)
  · rcases h.range_sourceSink_union_range_sourcePush.ge (mem_univ w) with ⟨⟨t, q⟩, rfl⟩ | ⟨x, rfl⟩
    · refine ⟨.inr (.inl (q, unitInterval.symm t)), ?_⟩
      simp [preSolid]
    · exact ⟨.inl x, rfl⟩
  · obtain ⟨s, u, rfl⟩ := exists_discPoint_eq z
    refine ⟨.inr (.inr ((c (j, u), s), t)), ?_⟩
    simp [preSolid]

theorem isQuotientMap_toSolid [DiscreteTopology ι] : IsQuotientMap (toSolid W e a δ c) :=
  isQuotientMap_quot_mk.comp
    (IsQuotientMap.of_compact_t2 (continuous_preSolid c h) (surjective_preSolid c h))

/-- The pieces are glued in the same way in both spaces. -/
theorem toTubed_eq_iff [DiscreteTopology ι] (x x' : Pieces W) :
    toTubed W x = toTubed W x' ↔ toSolid W e a δ c x = toSolid W e a δ c x' := by
  have hσ : ∀ {t : unitInterval}, unitInterval.symm t = 1 ↔ t = 0 := fun {t} => by
    rw [← unitInterval.symm_zero, unitInterval.symm_inj]
  have hC : ∀ y, circlePoint W y =
      Quot.mk _ (W.targetCollar (halfLineMk 0, S'.outCollar (halfLineMk 0, y))) := fun y => by
    rw [circlePoint_eq_targetCollar, zero_eq_halfLineMk]
  have hT : ∀ q, (Quot.mk _ (W.targetCollar (⟨0, le_rfl⟩, q)) : W.Collapsed) =
      Quot.mk _ (W.targetCollar (halfLineMk 0, q)) := fun q => by rw [zero_eq_halfLineMk]
  have hside : ∀ (t : unitInterval) (y : N.carrier), sidePoint W t y =
      sourceSink (BordismPresentation.timeReverse W) e a δ
        (unitInterval.symm t, S'.outCollar (halfLineMk 0, y)) := fun t y => by
    rw [h.sourceSink_end, sidePoint_timeReverse, unitInterval.symm_symm]
  have h11 : ∀ w w' : W.carrier, toTubed W (.inl w) = toTubed W (.inl w') ↔
      toSolid W e a δ c (.inl w) = toSolid W e a δ c (.inl w') := by
    intro w w'
    refine Subtype.ext_iff.trans (Prod.ext_iff.trans ((and_iff_left rfl).trans
      (mk_inl_eq_inl.trans (Iff.trans ?_ (solid_inl_eq_inl W c).symm))))
    refine mk_timeReverse_eq_iff W |>.symm.trans
      ((collapsed_mk_eq_iff (BordismPresentation.timeReverse W)).trans ⟨?_, ?_⟩)
    · rintro (rfl | ⟨y, u, u', rfl, rfl⟩)
      · rfl
      · rw [h.sourcePush_sidePoint, h.sourcePush_sidePoint]
    · exact h.sourcePush_eq_sourcePush
  have h12 : ∀ (w : W.carrier) q, toTubed W (.inl w) = toTubed W (.inr (.inl q)) ↔
      toSolid W e a δ c (.inl w) = toSolid W e a δ c (.inr (.inl q)) := by
    rintro w ⟨q, t⟩
    refine Subtype.ext_iff.trans (Prod.ext_iff.trans ((and_congr mk_inl_eq_inl
      (eq_comm.trans hσ.symm)).trans (and_comm.trans (Iff.trans ?_
        (h.sourcePush_eq_sourceSink_iff.symm.trans (solid_inl_eq_inl W c).symm)))))
    rw [hT]
    exact and_congr_right fun _ => (mk_timeReverse_eq_iff W).symm
  have h13 : ∀ (w : W.carrier) z, toTubed W (.inl w) = toTubed W (.inr (.inr z)) ↔
      toSolid W e a δ c (.inl w) = toSolid W e a δ c (.inr (.inr z)) := by
    rintro w ⟨⟨y, s⟩, t⟩
    refine Subtype.ext_iff.trans (Prod.ext_iff.trans ((and_congr mk_inl_eq_inr
      (eq_comm.trans hσ.symm)).trans (Iff.trans ?_ (solid_inl_eq_disc W c).symm)))
    refine and_assoc.trans (and_congr_right fun _ => and_comm.trans (Iff.trans ?_
      (h.sourcePush_eq_sourceSink_iff.symm.trans (Eq.congr_right (hside t y).symm))))
    exact and_congr_right fun _ => (Eq.congr_right (hC y)).trans
      (mk_timeReverse_eq_iff W).symm
  have h22 : ∀ q q', toTubed W (.inr (.inl q)) = toTubed W (.inr (.inl q')) ↔
      toSolid W e a δ c (.inr (.inl q)) = toSolid W e a δ c (.inr (.inl q')) := by
    rintro ⟨q, t⟩ ⟨q', t'⟩
    refine Subtype.ext_iff.trans (Prod.ext_iff.trans ((and_congr_left' mk_inl_eq_inl).trans
      (Iff.trans ?_ ((solid_inl_eq_inl W c).trans h.sourceSink_injective.eq_iff).symm)))
    rw [hT, hT, Prod.mk.injEq, unitInterval.symm_inj, and_comm]
    exact and_congr_right fun _ => (injective_mk_targetCollar W).eq_iff
  have h23 : ∀ q z, toTubed W (.inr (.inl q)) = toTubed W (.inr (.inr z)) ↔
      toSolid W e a δ c (.inr (.inl q)) = toSolid W e a δ c (.inr (.inr z)) := by
    rintro ⟨q, t⟩ ⟨⟨y, s⟩, t'⟩
    refine Subtype.ext_iff.trans (Prod.ext_iff.trans ((and_congr_left' mk_inl_eq_inr).trans
      (Iff.trans ?_ (solid_inl_eq_disc W c).symm)))
    refine and_assoc.trans (and_congr_right fun _ => and_comm.trans (Iff.trans ?_
      (h.sourceSink_injective.eq_iff.symm.trans (Eq.congr_right (hside t' y).symm))))
    refine Iff.trans ?_ Prod.mk_inj.symm
    refine and_congr unitInterval.symm_inj.symm
      ((Eq.congr_right (hC y)).trans ?_)
    rw [zero_eq_halfLineMk]
    exact (injective_mk_targetCollar W).eq_iff
  have h33 : ∀ z z', toTubed W (.inr (.inr z)) = toTubed W (.inr (.inr z')) ↔
      toSolid W e a δ c (.inr (.inr z)) = toSolid W e a δ c (.inr (.inr z')) := by
    rintro ⟨⟨y, s⟩, t⟩ ⟨⟨y', s'⟩, t'⟩
    refine Subtype.ext_iff.trans (Prod.ext_iff.trans ((and_congr_left'
      (mk_inr_eq_inr (circlePoint_injective W))).trans
      (Iff.trans ?_ (solid_inr_eq_inr W c.injective).symm)))
    rw [Prod.mk.injEq, Prod.mk.injEq, discPoint_eq_iff, component_eq_iff c]
    refine and_congr_left' ?_
    constructor
    · rintro ⟨rfl, rfl | ⟨rfl, h⟩⟩
      · exact ⟨rfl, rfl, Or.inr rfl⟩
      · exact ⟨h, rfl, Or.inl rfl⟩
    · rintro ⟨h, rfl, h' | h'⟩
      · exact ⟨rfl, Or.inr ⟨h', h⟩⟩
      · exact ⟨rfl, Or.inl (c.symm.injective (Prod.ext h h'))⟩
  rcases x with w | q | z <;> rcases x' with w' | q' | z'
  · exact h11 w w'
  · exact h12 w q'
  · exact h13 w z'
  · exact eq_comm.trans ((h12 w' q).trans eq_comm)
  · exact h22 q q'
  · exact h23 q z'
  · exact eq_comm.trans ((h13 w' z).trans eq_comm)
  · exact eq_comm.trans ((h23 q' z).trans eq_comm)
  · exact h33 z z'

omit h in
/-- **The tubes.**  The cobordism with tubes is `W` with a solid tube `D² × [0, 1]` glued to each of
its sides.  The homeomorphism keeps the source and the target and takes discs to discs, at every
height. -/
theorem exists_homeomorph_withSolidTubes [DiscreteTopology ι] :
    ∃ f : TubedCobordism W ≃ₜ WithSolidTubes W c,
      (∀ q h, f ⟨(Quot.mk _ (.inl (Quot.mk _ (W.sourceCollar (⟨0, le_rfl⟩, q)))), 0), h⟩ =
        Quot.mk _ (.inl (W.sourceCollar (⟨0, le_rfl⟩, q)))) ∧
      (∀ q h, f ⟨(Quot.mk _ (.inl (Quot.mk _ (W.targetCollar (⟨0, le_rfl⟩, q)))), 1), h⟩ =
        Quot.mk _ (.inl (W.targetCollar (⟨0, le_rfl⟩, q)))) ∧
      ∀ (j : ι) (t : unitInterval), f '' layer (openDisc (c (j, 1))) {t} =
        (fun z => Quot.mk _ (.inr ((j, z), t))) '' {z | ‖z.1‖ < 1} := by
  obtain ⟨e, a, δ, h⟩ := exists_isPushData (BordismPresentation.timeReverse W)
  have := t2Space_withDiscs (continuous_circlePoint W) (circlePoint_injective W)
  let f := (IsQuotientMap.of_compact_t2 (continuous_toTubed W)
    (surjective_toTubed W)).homeomorphOfKerEq (isQuotientMap_toSolid c h) (toTubed_eq_iff c h)
  have hf : ∀ x, f (toTubed W x) = toSolid W e a δ c x :=
    IsQuotientMap.homeomorphOfKerEq_apply _ _ _
  refine ⟨f, fun q _ => ?_, fun q _ => ?_, fun j t => ?_⟩
  · refine (hf (.inl _)).trans (congrArg (fun x => Quot.mk _ (Sum.inl x)) ?_)
    rw [zero_eq_halfLineMk]
    exact h.sourcePush_targetCollar q
  · refine (hf (.inr (.inl (q, 1)))).trans (congrArg (fun x => Quot.mk _ (Sum.inl x)) ?_)
    rw [unitInterval.symm_one, zero_eq_halfLineMk]
    exact h.sourceSink_zero q
  have hcomp : ∀ {y}, y ∈ connectedComponent (c (j, 1)) ↔ (c.symm y).1 = j := fun {y} => by
    rw [← ConnectedComponents.coe_eq_coe', component_eq_iff c, c.symm_apply_apply]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨⟨_, _⟩, hx⟩, ⟨⟨_, ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    refine ⟨discPoint s (c.symm y).2, (norm_mul_circle s _).trans_lt hs, ?_⟩
    refine Eq.symm ((hf (.inr (.inr ((y, s), _)))).trans ?_)
    rw [← hcomp.1 hy]
    rfl
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨s, u, rfl⟩ := exists_discPoint_eq z
    refine ⟨toTubed W (.inr (.inr ((c (j, u), s), t))),
      ⟨⟨_, ⟨_, ⟨hcomp.2 ?_, ?_⟩, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    · rw [c.symm_apply_apply]
    · exact (norm_mul_circle s u).symm.trans_lt hz
    · refine (hf _).trans ?_
      simp [toSolid, preSolid]

end Supplements.Tubes
