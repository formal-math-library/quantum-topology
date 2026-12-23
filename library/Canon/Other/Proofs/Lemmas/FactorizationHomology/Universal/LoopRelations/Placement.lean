import Canon.Other.Proofs.FactorizationHomology.PunctureInterval
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.LoopRelations.Shrink

/-!
# Two round discs placed near a puncture

Two discs near a puncture, each round in the coordinates before being pushed radially for some time,
beside a family pushed off the marked disc. Their parameters form a convex set in a vector space, so
paths of such families are compared by deforming the parameters while the two centres stay apart.

## Main definitions

* `Canon.PairPlace`, `Canon.PairPlace.IsPlaced`: the parameters and their bounds.
* `Canon.DiscEmbeddings.Places`: a path of parameters describes a path of embeddings.

## Main results

* `Canon.DiscEmbeddings.homotopic_of_places`, `Canon.DiscEmbeddings.Places.homotopic_segment`
-/

open Set Metric Topology
open scoped unitInterval Real

noncomputable section

namespace Canon

/-- The parameters of a disc near the origin: the distance of the centre, the angle from west, the
radius, and the time for which the disc is pushed. -/
abbrev DiscPlace : Type := ℝ × ℝ × ℝ × ℝ

namespace DiscPlace

/-- The distance of the centre from the origin, before pushing. -/
abbrev dist (P : DiscPlace) : ℝ := P.1

/-- The angle of the centre, anticlockwise from west. -/
abbrev angle (P : DiscPlace) : ℝ := P.2.1

/-- The radius, before pushing. -/
abbrev size (P : DiscPlace) : ℝ := P.2.2.1

/-- The time for which the disc is pushed. -/
abbrev time (P : DiscPlace) : ℝ := P.2.2.2

/-- The centre, before pushing. -/
def centre (P : DiscPlace) : ℂ := -((P.dist : ℂ) * Complex.exp ((P.angle : ℂ) * Complex.I))

/-- The bounds: the round disc lies within the annulus of radii `0` and `3/8`, and is pushed
forwards. -/
def IsPlaced (P : DiscPlace) : Prop :=
  0 < P.size ∧ P.size ≤ P.dist ∧ P.dist + P.size ≤ 3 / 8 ∧ 0 ≤ P.time ∧ P.time ≤ 1

theorem IsPlaced.dist_pos {P : DiscPlace} (h : P.IsPlaced) : 0 < P.dist :=
  h.1.trans_le h.2.1

theorem norm_centre {P : DiscPlace} (h : P.IsPlaced) : ‖P.centre‖ = P.dist := by
  rw [centre, norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg h.dist_pos.le]

theorem IsPlaced.mem {P : DiscPlace} (h : P.IsPlaced) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    P.centre + (P.size : ℂ) * z ∈ ball (0 : ℂ) 1 ∧ P.centre + (P.size : ℂ) * z ≠ 0 := by
  have hz' := mem_ball_zero_iff.1 hz
  have hs : ‖(P.size : ℂ) * z‖ < P.size := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h.1.le]
    exact mul_lt_of_lt_one_right h.1 hz'
  refine ⟨mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt ?_), fun e => ?_⟩
  · rw [norm_centre h]
    linarith [h.2.2.1]
  · have := norm_centre h
    rw [eq_neg_of_add_eq_zero_left e, norm_neg] at this
    linarith [h.2.1]

/-- The centre after pushing. -/
def pushedCentre (P : DiscPlace) : ℂ := radialPush P.time P.centre

theorem pushedCentre_eq {P : DiscPlace} (h : P.IsPlaced) :
    P.pushedCentre =
      -((pushRadius P.time P.dist : ℂ) * Complex.exp ((P.angle : ℂ) * Complex.I)) := by
  have hd : (P.dist : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.dist_pos.ne'
  rw [pushedCentre, radialPush, norm_centre h, centre, mul_neg, ← mul_assoc, Complex.ofReal_div,
    div_mul_cancel₀ _ hd]

theorem norm_pushedCentre {P : DiscPlace} (h : P.IsPlaced) :
    ‖P.pushedCentre‖ = pushRadius P.time P.dist := by
  rw [pushedCentre_eq h, norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (pushRadius_pos h.2.2.2.1 h.dist_pos).le]

/-- Centres at different distances are different. -/
theorem pushedCentre_ne_of_dist {P Q : DiscPlace} (hP : P.IsPlaced) (hQ : Q.IsPlaced)
    (h : pushRadius P.time P.dist ≠ pushRadius Q.time Q.dist) :
    P.pushedCentre ≠ Q.pushedCentre :=
  fun e => h (by rw [← norm_pushedCentre hP, ← norm_pushedCentre hQ, e])

/-- Centres at angles differing by less than a full turn are different. -/
theorem pushedCentre_ne_of_angle {P Q : DiscPlace} (hP : P.IsPlaced) (hQ : Q.IsPlaced)
    (h₀ : P.angle ≠ Q.angle) (h₁ : |P.angle - Q.angle| < 2 * π) :
    P.pushedCentre ≠ Q.pushedCentre := fun e => by
  have hg : pushRadius P.time P.dist = pushRadius Q.time Q.dist := by
    rw [← norm_pushedCentre hP, ← norm_pushedCentre hQ, e]
  rw [pushedCentre_eq hP, pushedCentre_eq hQ, neg_inj, hg] at e
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (pushRadius_pos hQ.2.2.2.1 hQ.dist_pos).ne') e)
  have hn' : P.angle - Q.angle = n * (2 * π) := by
    have := congrArg Complex.im hn
    simp at this
    linarith
  rw [hn', abs_mul, abs_of_pos Real.two_pi_pos] at h₁
  have hn0 : |(n : ℝ)| < 1 := lt_of_mul_lt_mul_right (by rwa [one_mul]) Real.two_pi_pos.le
  have : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hn0)
  simp [this, sub_eq_zero] at hn'
  exact h₀ hn'

end DiscPlace

/-- The parameters of two discs near the origin and the time for which a family beside them is
pushed. -/
abbrev PairPlace : Type := (DiscPlace × DiscPlace) × ℝ

namespace PairPlace

/-- The bounds: both discs are placed, and the family is pushed at least as far as either. -/
def IsPlaced (v : PairPlace) : Prop :=
  v.1.1.IsPlaced ∧ v.1.2.IsPlaced ∧ v.1.1.time ≤ v.2 ∧ v.1.2.time ≤ v.2 ∧ v.2 ≤ 1

theorem convex_setOf_isPlaced : Convex ℝ {v : PairPlace | v.IsPlaced} := by
  rintro ⟨⟨⟨a, b, c, e⟩, a', b', c', e'⟩, f⟩ ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, ⟨k₁, k₂, k₃, k₄, k₅⟩,
    l₁, l₂, l₃⟩ ⟨⟨⟨A, B, C, D⟩, A', B', C', D'⟩, F⟩ ⟨⟨H₁, H₂, H₃, H₄, H₅⟩,
    ⟨K₁, K₂, K₃, K₄, K₅⟩, L₁, L₂, L₃⟩ x y hx hy hxy
  have hpos : ∀ {p q : ℝ}, 0 < p → 0 < q → 0 < x * p + y * q := fun {p q} hp hq => by
    rcases hx.eq_or_lt with rfl | hx'
    · simp only [zero_add] at hxy
      simp [hxy, hq]
    · nlinarith [mul_pos hx' hp, mul_nonneg hy hq.le]
  have hle : ∀ {p q p' q' : ℝ}, p ≤ p' → q ≤ q' → x * p + y * q ≤ x * p' + y * q' :=
    fun hp hq => add_le_add (mul_le_mul_of_nonneg_left hp hx) (mul_le_mul_of_nonneg_left hq hy)
  have hc : ∀ p : ℝ, x * p + y * p = p := fun p => by rw [← add_mul, hxy, one_mul]
  refine ⟨⟨hpos h₁ H₁, hle h₂ H₂, ?_, ?_, ?_⟩, ⟨hpos k₁ K₁, hle k₂ K₂, ?_, ?_, ?_⟩,
    hle l₁ L₁, hle l₂ L₂, ?_⟩ <;>
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  · linarith [hle h₃ H₃, hc (3 / 8)]
  · linarith [hle h₄ H₄, hc 0]
  · linarith [hle h₅ H₅, hc 1]
  · linarith [hle k₃ K₃, hc (3 / 8)]
  · linarith [hle k₄ K₄, hc 0]
  · linarith [hle k₅ K₅, hc 1]
  · linarith [hle l₃ L₃, hc 1]

/-- The two centres differ. -/
def Apart (v : PairPlace) : Prop :=
  v.1.1.pushedCentre ≠ v.1.2.pushedCentre

/-- The first disc of admissible parameters. -/
def first : C({v : PairPlace // v.IsPlaced}, {P : DiscPlace // P.IsPlaced}) :=
  ⟨fun v => ⟨v.1.1.1, v.2.1⟩, Continuous.subtype_mk (by fun_prop) _⟩

/-- The second disc of admissible parameters. -/
def second : C({v : PairPlace // v.IsPlaced}, {P : DiscPlace // P.IsPlaced}) :=
  ⟨fun v => ⟨v.1.1.2, v.2.2.1⟩, Continuous.subtype_mk (by fun_prop) _⟩

/-- The time for which the family of admissible parameters is pushed. -/
def familyTime : C({v : PairPlace // v.IsPlaced}, I) :=
  ⟨fun v => ⟨v.1.2, v.2.1.2.2.2.1.trans v.2.2.2.1, v.2.2.2.2.2⟩,
    Continuous.subtype_mk (by fun_prop) _⟩

/-- The two discs exchanged. -/
def swap : C(PairPlace, PairPlace) := ⟨fun v => ((v.1.2, v.1.1), v.2), by fun_prop⟩

theorem swap_apply (v : PairPlace) : swap v = ((v.1.2, v.1.1), v.2) :=
  rfl

theorem IsPlaced.swap {v : PairPlace} (h : v.IsPlaced) : (swap v).IsPlaced :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2⟩

end PairPlace

namespace DiscEmbeddings

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S] {o : SurfaceOrientation S}
  (d : DiscEmbeddings o 1) {r : ℕ}
  (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)

/-- One round disc, pushed. -/
def placedDisc (P : DiscPlace) (h : P.IsPlaced) :
    DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) 1 :=
  d.punctureInterval.pushStage ⟨P.time, h.2.2.2⟩
    (d.planeDiscs (fun _ z => P.centre + (P.size : ℂ) * z) (fun _ => by fun_prop)
      (fun _ _ hz => h.mem hz)
      (fun i j z _ w _ hzw => ⟨Subsingleton.elim i j,
        mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h.1.ne') (add_left_cancel hzw)⟩)
      fun _ z _ => (isPlaneOrientationPreservingAt_affine
        (Complex.ofReal_ne_zero.2 h.1.ne') _ z).congr
          (Filter.Eventually.of_forall fun u => add_comm _ _))

/-- A point of one round disc, pushed. -/
def placedPoint (w : {v : DiscPlace // v.IsPlaced} × PlaneDisc) : ({d.centrePoint}ᶜ : Set S) :=
  d.puncturePush (⟨w.1.1.time, w.1.2.2.2.2⟩, ⟨d.coord.symm (w.1.1.centre + (w.1.1.size : ℂ) * w.2),
    d.coord_symm_ne_centrePoint (w.1.2.mem w.2.2).1 (w.1.2.mem w.2.2).2⟩)

theorem continuous_placedPoint : Continuous d.placedPoint := by
  refine d.puncturePush.continuous.comp (Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _)
    (Continuous.subtype_mk ?_ _))
  refine d.continuousOn_coord_symm.comp_continuous ?_ fun w => (w.1.2.mem w.2.2).1
  unfold DiscPlace.centre
  fun_prop

theorem coe_placedPoint (w : {v : DiscPlace // v.IsPlaced} × PlaneDisc) :
    (d.placedPoint w : S) =
      d.coord.symm (radialPush w.1.1.time (w.1.1.centre + (w.1.1.size : ℂ) * w.2)) := by
  have hm := (w.1.2.mem w.2.2).1
  show d.pushPoint w.1.1.time (d.coord.symm _) = _
  rw [d.pushPoint_of_mem _ (d.coord.map_target (d.coord_target.symm ▸ hm)),
    d.coord.right_inv (d.coord_target.symm ▸ hm)]

/-- The discs of the configuration at given parameters, one by one. -/
def placedSlot : Fin (r + 2) →
    C({v : PairPlace // v.IsPlaced} × PlaneDisc, ({d.centrePoint}ᶜ : Set S)) :=
  Fin.cases ⟨fun w => d.placedPoint (PairPlace.first w.1, w.2),
      d.continuous_placedPoint.comp (by fun_prop)⟩
    (Fin.cases ⟨fun w => d.placedPoint (PairPlace.second w.1, w.2),
        d.continuous_placedPoint.comp (by fun_prop)⟩
      fun i => d.puncturePush.comp ((PairPlace.familyTime.comp ⟨Prod.fst, continuous_fst⟩).prodMk
        (d.punctureInterval.push.comp (e.1.comp ⟨fun w => (i, w.2), by fun_prop⟩))))

/-- Two round pushed discs and a family pushed off the marked disc, then pushed further. -/
def placedMap : C({v : PairPlace // v.IsPlaced} × (Fin (r + 2) × PlaneDisc),
    ({d.centrePoint}ᶜ : Set S)) :=
  (⟨fun q : Fin (r + 2) × ({v : PairPlace // v.IsPlaced} × PlaneDisc) => d.placedSlot e q.1 q.2,
      continuous_prod_of_discrete_left.2 fun i => (d.placedSlot e i).continuous⟩ :
    C(Fin (r + 2) × ({v : PairPlace // v.IsPlaced} × PlaneDisc),
      ({d.centrePoint}ᶜ : Set S))).comp ⟨fun w => (w.2.1, (w.1, w.2.2)), by fun_prop⟩

theorem isPositiveEmbedding_placedMap (v : {v : PairPlace // v.IsPlaced}) (i : Fin (r + 2)) :
    IsPositiveEmbedding (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl)
      (singleDisc ((d.placedMap e).curry v) i) := by
  revert i
  refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_)
  · have h : singleDisc ((d.placedMap e).curry v) 0 = (d.placedDisc v.1.1.1 v.2.1).1 :=
      ContinuousMap.ext fun q => rfl
    rw [h]
    exact (d.placedDisc v.1.1.1 v.2.1).2
  · have h : singleDisc ((d.placedMap e).curry v) (Fin.succ 0) =
        (d.placedDisc v.1.1.2 v.2.2.1).1 :=
      ContinuousMap.ext fun q => rfl
    rw [h]
    exact (d.placedDisc v.1.1.2 v.2.2.1).2
  · have h : singleDisc ((d.placedMap e).curry v) i.succ.succ =
        (d.punctureInterval.pushStage
          ⟨v.1.2, v.2.1.2.2.2.1.trans v.2.2.2.1, v.2.2.2.2.2⟩
          (d.punctureInterval.pushStage 1 ((DiscConfiguration.select i).precomp e))).1 :=
      ContinuousMap.ext fun q => congrArg
        (fun a => d.puncturePush (_, d.puncturePush (1, e.1 a)))
        (DiscConfiguration.toFun_select i q).symm
    rw [h]
    exact (d.punctureInterval.pushStage _ _).2

/-- A pushed round disc stays off a family pushed off the marked disc and pushed at least as
far. -/
theorem placedPoint_centre_ne_push {P : DiscPlace} (h : P.IsPlaced) {t : I} (ht : P.time ≤ t)
    (x : ({d.centrePoint}ᶜ : Set S)) :
    d.placedPoint (⟨P, h⟩, planeDiscCentre) ≠
      d.puncturePush (t, d.punctureInterval.push x) := fun hc => by
  have hc' := congrArg Subtype.val hc
  rw [coe_placedPoint] at hc'
  simp only [planeDiscCentre, mul_zero, add_zero] at hc'
  set y := d.punctureInterval.push x with hy
  change d.coord.symm (radialPush P.time P.centre) = d.pushPoint t (y : S) at hc'
  have hm := (h.mem (mem_ball_self one_pos)).1
  rw [mul_zero, add_zero] at hm
  have hb := radialPush_mem ⟨h.2.2.2.1, h.2.2.2.2⟩ hm
  have hsrc : d.pushPoint t (y : S) ∈ d.coord.source :=
    hc' ▸ d.coord.map_target (d.coord_target.symm ▸ hb)
  have hys : (y : S) ∈ d.coord.source := by
    by_contra hn
    rw [d.pushPoint_of_notMem t hn] at hsrc
    exact hn hsrc
  rw [d.pushPoint_of_mem t hys] at hc'
  have e := congrArg norm (d.injOn_coord_symm hb (radialPush_mem t.2 (d.coord_mem_ball hys)) hc')
  have h0 := d.coord_ne_zero hys y.2
  rw [norm_radialPush t.2.1 h0, ← DiscPlace.pushedCentre, DiscPlace.norm_pushedCentre h] at e
  have hy' : 3 / 8 < ‖d.coord (y : S)‖ := by
    have hye : (y : S) = d.pushPoint 1 (x : S) := rfl
    by_cases hx : (x : S) ∈ d.coord.source
    · have hmx := radialPush_mem (t := 1) (by simp) (d.coord_mem_ball hx)
      rw [hye, d.pushPoint_of_mem 1 hx, d.coord.right_inv (d.coord_target.symm ▸ hmx),
        norm_radialPush zero_le_one (d.coord_ne_zero hx x.2)]
      exact lt_pushRadius_one (norm_pos_iff.2 (d.coord_ne_zero hx x.2))
    · exact absurd (hye ▸ hys) (by rw [d.pushPoint_of_notMem 1 hx]; exact hx)
  have hmono : pushRadius P.time P.dist ≤ pushRadius t P.dist :=
    add_le_add_right (mul_le_mul_of_nonneg_right ht (le_max_left _ _)) _
  have := strictMono_pushRadius t.2.1 t.2.2 (show P.dist < ‖d.coord (y : S)‖ by
    linarith [h.1, h.2.2.1])
  linarith

theorem placedMap_centre_ne (v : {v : PairPlace // v.IsPlaced}) (hv : v.1.Apart) :
    ∀ i j : Fin (r + 2), i ≠ j →
      d.placedMap e (v, (i, planeDiscCentre)) ≠ d.placedMap e (v, (j, planeDiscCentre)) := by
  have hAB : d.placedPoint (⟨v.1.1.1, v.2.1⟩, planeDiscCentre) ≠
      d.placedPoint (⟨v.1.1.2, v.2.2.1⟩, planeDiscCentre) := fun h => hv <| by
    have h' := congrArg Subtype.val h
    rw [coe_placedPoint, coe_placedPoint] at h'
    simp only [planeDiscCentre, mul_zero, add_zero] at h'
    have hb : ∀ {P : DiscPlace}, P.IsPlaced → radialPush P.time P.centre ∈ ball (0 : ℂ) 1 :=
      fun {P} hP => radialPush_mem ⟨hP.2.2.2.1, hP.2.2.2.2⟩
        (by simpa using (hP.mem (mem_ball_self one_pos)).1)
    exact d.injOn_coord_symm (hb v.2.1) (hb v.2.2.1) h'
  intro i j
  revert i j
  refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) <;>
    refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_) <;> intro hij
  · exact absurd rfl hij
  · exact hAB
  · exact d.placedPoint_centre_ne_push v.2.1 (t := ⟨v.1.2, _⟩) v.2.2.2.1 _
  · exact hAB.symm
  · exact absurd rfl hij
  · exact d.placedPoint_centre_ne_push v.2.2.1 (t := ⟨v.1.2, _⟩) v.2.2.2.2.1 _
  · exact (d.placedPoint_centre_ne_push v.2.1 (t := ⟨v.1.2, _⟩) v.2.2.2.1 _).symm
  · exact (d.placedPoint_centre_ne_push v.2.2.1 (t := ⟨v.1.2, _⟩) v.2.2.2.2.1 _).symm
  · intro h
    have h1 := (d.isOpenEmbedding_puncturePush _).injective h
    have h2 := (d.isOpenEmbedding_puncturePush 1).injective h1
    exact hij (congrArg (fun a : Fin r × PlaneDisc => a.1.succ.succ) (e.2.1.injective h2))

variable {x y : DiscEmbeddings
  (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) (r + 2)}

/-- A path of parameters describes a path of families of discs. -/
def Places (v : I → PairPlace) (p : Path x y) : Prop :=
  ∃ h : ∀ t, (v t).IsPlaced, ∀ t z, d.placedMap e (⟨v t, h t⟩, z) = (p t).1 z

/-- Paths are homotopic when some deformation of their parameters keeps the two centres apart. -/
theorem homotopic_of_places {p q : Path x y} {v w : I → PairPlace}
    (hp : d.Places e v p) (hq : d.Places e w q)
    (V : C(I × I, PairPlace)) (hV : ∀ s, (V s).IsPlaced)
    (hA : ∀ s : I × I, 0 < s.1 → s.1 < 1 → 0 < s.2 → s.2 < 1 → (V s).Apart)
    (h0 : ∀ t, V (0, t) = v t) (h1 : ∀ t, V (1, t) = w t)
    (hl : ∀ u, V (u, 0) = v 0) (hr : ∀ u, V (u, 1) = v 1) : p.Homotopic q := by
  obtain ⟨hv, hp⟩ := hp
  obtain ⟨hw, hq⟩ := hq
  let H : C((I × I) × (Fin (r + 2) × PlaneDisc), ({d.centrePoint}ᶜ : Set S)) :=
    (d.placedMap e).comp ⟨fun a => (⟨V a.1, hV a.1⟩, a.2), by fun_prop⟩
  have h₀ : ∀ t z, H ((0, t), z) = (p t).1 z := fun t z =>
    (congrArg (fun a => d.placedMap e (a, z)) (Subtype.ext (h0 t))).trans (hp t z)
  have h₁ : ∀ t z, H ((1, t), z) = (q t).1 z := fun t z =>
    (congrArg (fun a => d.placedMap e (a, z)) (Subtype.ext (h1 t))).trans (hq t z)
  have h₂ : ∀ u z, H ((u, 0), z) = x.1 z := fun u z =>
    (congrArg (fun a => d.placedMap e (a, z)) (Subtype.ext (hl u))).trans
      ((hp 0 z).trans (by rw [p.source]))
  have h₃ : ∀ u z, H ((u, 1), z) = y.1 z := fun u z =>
    (congrArg (fun a => d.placedMap e (a, z)) (Subtype.ext (hr u))).trans
      ((hp 1 z).trans (by rw [p.target]))
  refine homotopic_of_distinct_centres p q H
    (fun s i => d.isPositiveEmbedding_placedMap e ⟨V s, hV s⟩ i) (fun s i j hij h => ?_)
    h₀ h₁ h₂ h₃
  obtain ⟨u, t⟩ := s
  have hend : ∀ {a : DiscEmbeddings
      (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) (r + 2)},
      (∀ z, H ((u, t), z) = a.1 z) → False := fun {a} ha => by
    rw [ha, ha] at h
    exact hij (congrArg Prod.fst (a.2.1.injective h))
  rcases eq_or_ne u 0 with rfl | hu
  · exact hend (h₀ t)
  rcases eq_or_ne u 1 with rfl | hu'
  · exact hend (h₁ t)
  rcases eq_or_ne t 0 with rfl | ht
  · exact hend (h₂ u)
  rcases eq_or_ne t 1 with rfl | ht'
  · exact hend (h₃ u)
  have hA' := hA (u, t) (unitInterval.pos_iff_ne_zero.2 hu) (unitInterval.lt_one_iff_ne_one.2 hu')
    (unitInterval.pos_iff_ne_zero.2 ht) (unitInterval.lt_one_iff_ne_one.2 ht')
  exact d.placedMap_centre_ne e ⟨V (u, t), hV _⟩ hA' i j hij h

variable {d e}

/-- Paths with parameters of the same ends are homotopic when the segments between the parameters
keep the two centres apart. -/
theorem Places.homotopic_segment {p q : Path x y} {a b : PairPlace} {v w : Path a b}
    (hp : d.Places e v p) (hq : d.Places e w q)
    (hA : ∀ u t : I, 0 < u → u < 1 → 0 < t → t < 1 →
      ((1 - (u : ℝ)) • v t + (u : ℝ) • w t).Apart) : p.Homotopic q :=
  d.homotopic_of_places e hp hq
    ⟨fun s => (1 - (s.1 : ℝ)) • v s.2 + (s.1 : ℝ) • w s.2, by fun_prop⟩
    (fun s => PairPlace.convex_setOf_isPlaced (hp.1 s.2) (hq.1 s.2) (by linarith [s.1.2.2])
      s.1.2.1 (sub_add_cancel _ _))
    (fun s => hA s.1 s.2) (fun t => by simp) (fun t => by simp)
    (fun u => by simp [← add_smul]) (fun u => by simp [← add_smul])

theorem Places.symm {p : Path x y} {v : I → PairPlace} (h : d.Places e v p) :
    d.Places e (v ∘ σ) p.symm :=
  ⟨fun t => h.1 (σ t), fun t z => h.2 (σ t) z⟩

theorem Places.trans {z₀ : DiscEmbeddings
      (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) (r + 2)}
    {p : Path x y} {q : Path y z₀} {a b c : PairPlace} {v : Path a b} {w : Path b c}
    (h : d.Places e v p) (h' : d.Places e w q) : d.Places e (v.trans w) (p.trans q) := by
  have hp : ∀ t, ((v.trans w) t).IsPlaced := fun t => by
    rw [Path.trans_apply]
    split_ifs
    exacts [h.1 _, h'.1 _]
  refine ⟨hp, fun t z => ?_⟩
  have hc : ∀ {i j : PairPlace} (hi : i.IsPlaced) (hj : j.IsPlaced), i = j →
      d.placedMap e (⟨i, hi⟩, z) = d.placedMap e (⟨j, hj⟩, z) := by
    rintro i _ hi hj rfl
    rfl
  rw [Path.trans_apply p q]
  split_ifs with ht
  · exact (hc (hp t) (h.1 _) (by rw [Path.trans_apply, dif_pos ht])).trans (h.2 _ z)
  · exact (hc (hp t) (h'.1 _) (by rw [Path.trans_apply, dif_neg ht])).trans (h'.2 _ z)

theorem Places.congr {p : Path x y} {x' y' : DiscEmbeddings
      (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) (r + 2)}
    {q : Path x' y'} {v : I → PairPlace} (h : d.Places e v p) (hpq : ∀ t, p t = q t) :
    d.Places e v q :=
  ⟨h.1, fun t z => (h.2 t z).trans (by rw [hpq t])⟩

theorem placedMap_swap (v : PairPlace) (h : v.IsPlaced) (z : Fin (r + 2) × PlaneDisc) :
    d.placedMap e (⟨v, h⟩, (DiscConfiguration.relabel (swapFirst r)).toFun z) =
      d.placedMap e (⟨PairPlace.swap v, h.swap⟩, z) := by
  obtain ⟨i, z⟩ := z
  have hz : (DiscConfiguration.relabel (swapFirst r)).toFun (i, z) = (swapFirst r i, z) :=
    Prod.ext rfl (Subtype.ext (by simp [DiscConfiguration.toFun, DiscConfiguration.relabel]))
  rw [hz]
  revert i
  exact Fin.cases (fun _ => rfl) (Fin.cases (fun _ => rfl) fun _ _ => rfl)

theorem Places.swap {p : Path x y} {v : I → PairPlace} (h : d.Places e v p) :
    d.Places e (PairPlace.swap ∘ v)
      (p.map (DiscConfiguration.relabel (swapFirst r)).precomp.continuous) :=
  ⟨fun t => (h.1 t).swap, fun t z => (placedMap_swap (v t) (h.1 t) z).symm.trans (h.2 t _)⟩

end DiscEmbeddings

end Canon

end
