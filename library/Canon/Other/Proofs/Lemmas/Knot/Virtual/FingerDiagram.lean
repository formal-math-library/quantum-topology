import Canon.Other.Proofs.Lemmas.Knot.Virtual.FingerMove
import Canon.Other.Proofs.Lemmas.Knot.Virtual.GaussPlaces
import Canon.Other.Proofs.Lemmas.Knot.Virtual.SideChart

/-!
# The diagram of a finger move

The link at the end of a finger move is isotopic to the old one. Its double points are the old
ones, at which nothing has changed, and the two edges of the finger, which are crossings of
opposite signs.

## Main definitions

* `Canon.SurfaceLink.FingerStrip.link`: the link with the finger.
* `Canon.SurfaceLink.FingerStrip.places`, `signs`: its crossings, the new ones added to the old.

## Main results

* `Canon.SurfaceLink.FingerStrip.isIsotopic_link`;
* `Canon.SurfaceLink.FingerStrip.isGaussDiagramOf_link`.
-/

noncomputable section

open Set Filter Module Real
open scoped Manifold ContDiff Topology

namespace Canon

namespace SurfaceLink

variable {S : ClosedOrientedManifold 2} {L : SurfaceLink S}

namespace FingerStrip

variable (F : L.FingerStrip) (above : Bool)

/-- The link with the finger. -/
@[reducible] def link : SurfaceLink S where
  numComponents := L.numComponents
  curve i t := F.moveCurve above i (1, t)
  isFamily :=
    { smooth := fun i => (F.contMDiff_moveCurve above i).comp
        (f := fun t : ℝ => ((1, t) : ℝ × ℝ)) (contDiff_const.prodMk contDiff_id).contMDiff
      periodic := fun i t => F.periodic_moveCurve above i 1 t
      velocity_ne_zero := fun i t => F.moveCurve_immersed above i 1 t
      eq_imp := fun _ _ _ _ h => F.moveCurve_injective above h }

/-- A finger move is an isotopy. -/
theorem isIsotopic_link : L.IsIsotopic (F.link above) := by
  refine ⟨Equiv.refl _, fun _ => CircleReparam.id, F.moveCurve above, F.contMDiff_moveCurve above,
    fun s => ⟨fun i => (F.contMDiff_moveCurve above i).comp
      (f := fun t : ℝ => ((s, t) : ℝ × ℝ)) (contDiff_const.prodMk contDiff_id).contMDiff,
      fun i t => F.periodic_moveCurve above i s t, fun i t => F.moveCurve_immersed above i s t,
      fun _ _ _ _ h => F.moveCurve_injective above h⟩, fun i t => ?_, fun i t => rfl⟩
  have hw : ∀ y, levelWeight 0 y = 0 := fun y => by
    simp [levelWeight, smoothTransition.zero_of_nonpos]
  have hb : ∀ (a : Bool) (y : ℝ) (h : openUnitInterval), blend a 0 y h = h := fun a y h =>
    Subtype.ext (by simp [blend, hw])
  rcases F.cases i t with ⟨rfl, y, m, hy, rfl⟩ | ⟨rfl, y, m, hy, rfl⟩ | ⟨hA, hB⟩
  · have hper := (L.isFamily.periodic F.compA).int_mul m (F.paramA + F.rateA * y)
    rw [mul_one] at hper
    rw [F.moveCurve_A hy, hper]
    refine Prod.ext ?_ (hb _ _ _)
    show F.toFun (reach 0 y, y) = _
    rw [show reach 0 y = 0 by simp [reach, smoothTransition.zero_of_nonpos], ← F.left y hy]
    rfl
  · have hper := (L.isFamily.periodic F.compB).int_mul m (F.paramB + F.rateB * y)
    rw [mul_one] at hper
    rw [F.moveCurve_B hy, hper]
    exact Prod.ext rfl (hb _ _ _)
  · exact F.moveCurve_else hA hB 0

/-- The two edges of the finger. -/
def edge (k : Bool) : ℝ := if k then fingerEdge else -fingerEdge

lemma abs_edge_lt (k : Bool) : |edge k| < 1 / 2 := by
  cases k <;> simp only [edge, if_true, Bool.false_eq_true, if_false, abs_neg,
    abs_of_pos fingerEdge_pos] <;> exact fingerEdge_lt

lemma abs_edge_lt_one (k : Bool) : |edge k| < 1 := (abs_edge_lt k).trans (by norm_num)

lemma edge_injective : Function.Injective edge := by
  intro a b h
  have := fingerEdge_pos
  cases a <;> cases b <;> simp [edge] at h ⊢ <;> linarith

lemma reach_one_eq_one_iff {y : ℝ} : reach 1 y = 1 ↔ ∃ k, y = edge k := by
  rw [reach, smoothTransition.one_of_one_le (by norm_num), mul_one]
  constructor
  · intro h
    rcases fingerBump_eq_half_iff.1 (show fingerBump y = 1 / 2 by linarith) with e | e
    exacts [⟨true, e⟩, ⟨false, e⟩]
  · rintro ⟨k, rfl⟩
    rw [fingerBump_eq_half_iff.2 (by cases k; exacts [.inr rfl, .inl rfl])]
    norm_num

/-- The places of the two visits at an edge of the finger, the upper one first. -/
def newPlace (x : Bool × Bool) : Fin L.numComponents × ℝ :=
  if x.2 = above then F.placeA (edge x.1) else F.placeB (edge x.1)

/-- The upper and the lower visit at an edge are those on the two stretches. -/
lemma newPlace_cases (k β : Bool) :
    (β = above ∧ F.newPlace above (k, β) = F.placeA (edge k)) ∨
      (β = !above ∧ F.newPlace above (k, β) = F.placeB (edge k)) := by
  cases β <;> cases above <;> simp [newPlace]

/-- The new visits are different parameters. -/
lemma eq_of_sameParam_newPlace {x x' : Bool × Bool}
    (h : SameParam (F.newPlace above x) (F.newPlace above x')) : x = x' := by
  obtain ⟨k, β⟩ := x
  obtain ⟨k', β'⟩ := x'
  rcases F.newPlace_cases above k β with ⟨hb, e⟩ | ⟨hb, e⟩ <;>
    rcases F.newPlace_cases above k' β' with ⟨hb', e'⟩ | ⟨hb', e'⟩ <;> rw [e, e'] at h
  · rw [hb, hb', edge_injective (F.placeA_inj (abs_edge_lt_one k) (abs_edge_lt_one k') h)]
  · exact absurd h (F.not_sameParam (abs_edge_lt_one k) (abs_edge_lt_one k'))
  · exact absurd h.symm (F.not_sameParam (abs_edge_lt_one k') (abs_edge_lt_one k))
  · rw [hb, hb', edge_injective (F.placeB_inj (abs_edge_lt_one k) (abs_edge_lt_one k') h)]

variable {F above}

/-- A double point of the old projection lies on neither stretch. -/
lemma off_of_isDoublePoint {p : Fin L.numComponents × ℝ} (hp : L.IsDoublePoint p) :
    (∀ y : ℝ, |y| < 1 → ¬ SameParam p (F.placeA y)) ∧
      ∀ y : ℝ, |y| < 1 → ¬ SameParam p (F.placeB y) := by
  obtain ⟨q, -, hne, hs⟩ := hp
  have key : ∀ y : ℝ, |y| < 1 → ∀ x : ℝ, x = 0 ∨ x = 1 →
      L.shadow p.1 p.2 = F.toFun (x, y) →
      SameParam p (if x = 0 then F.placeA y else F.placeB y) → False := by
    intro y hy x hx he hsame
    have hbox : (x, y) ∈ fingerBox :=
      mem_box (by rcases hx with rfl | rfl <;> norm_num) hy
    rcases F.only q.1 q.2 _ hbox (hs.trans he) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · simp only at h₁
      rw [if_pos h₁] at hsame
      exact hne (h₂.trans hsame.symm)
    · simp only at h₁
      rw [if_neg (by rw [h₁]; exact one_ne_zero)] at hsame
      exact hne (h₂.trans hsame.symm)
  refine ⟨fun y hy h => key y hy 0 (.inl rfl) ?_ (by simpa using h),
    fun y hy h => key y hy 1 (.inr rfl) ?_ (by simpa using h)⟩
  · rw [L.shadow_eq_of_sameParam h]
    exact F.left y hy
  · rw [L.shadow_eq_of_sameParam h]
    exact F.right y hy

variable {i : Fin L.numComponents} {t : ℝ}

/-- Off the stretches the point of the link is the old one. -/
lemma link_curve_of_off (hA : ∀ y : ℝ, |y| < 1 → ¬ SameParam (i, t) (F.placeA y))
    (hB : ∀ y : ℝ, |y| < 1 → ¬ SameParam (i, t) (F.placeB y)) :
    (F.link above).curve i t = L.curve i t :=
  F.moveCurve_else hA hB 1

/-- Off the stretches the velocity of the projection is the old one. -/
lemma link_shadowVelocity_of_off (hA : ∀ y : ℝ, |y| < 1 → ¬ SameParam (i, t) (F.placeA y))
    (hB : ∀ y : ℝ, |y| < 1 → ¬ SameParam (i, t) (F.placeB y)) :
    (F.link above).shadowVelocity i t = L.shadowVelocity i t := by
  have he : (F.link above).shadow i =ᶠ[𝓝 t] L.shadow i :=
    (F.moveCurve_eventuallyEq (above := above) hA hB 1).mono fun u hu => congrArg Prod.fst hu
  rw [shadowVelocity, shadowVelocity, curveVelocity, curveVelocity, he.mfderiv_eq]
  rfl

variable (F above)

/-- At an edge of the finger the upper visit is higher, both lie over one point and their
velocities are known. -/
lemma link_newPlace (k : Bool) :
    (∀ β, (F.link above).shadow (F.newPlace above (k, β)).1 (F.newPlace above (k, β)).2 =
        F.toFun (1, edge k)) ∧
      (F.link above).height (F.newPlace above (k, false)).1 (F.newPlace above (k, false)).2 <
        (F.link above).height (F.newPlace above (k, true)).1 (F.newPlace above (k, true)).2 ∧
      ∀ β, (F.link above).shadowVelocity (F.newPlace above (k, β)).1 (F.newPlace above (k, β)).2 =
        F.deriv₂ (1, edge k) (if β = above then F.rateA⁻¹ • (reachSlope 1 (edge k), (1 : ℝ))
          else F.rateB⁻¹ • ((0 : ℝ), (1 : ℝ))) := by
  have hy := abs_edge_lt_one k
  have hr : reach 1 (edge k) = 1 := reach_one_eq_one_iff.2 ⟨k, rfl⟩
  have hw : levelWeight 1 (edge k) = 1 := levelWeight_eq_one (by rw [hr]; exact one_ne_zero)
  have hA : (F.link above).curve F.compA (F.paramA + F.rateA * edge k) =
      F.pieceA above (1, edge k) := by
    have := F.moveCurve_A (above := above) (s := 1) (m := 0) hy
    simpa using this
  have hB : (F.link above).curve F.compB (F.paramB + F.rateB * edge k) =
      F.pieceB above (1, edge k) := by
    have := F.moveCurve_B (above := above) (s := 1) (m := 0) hy
    simpa using this
  have hsA : (F.link above).shadow F.compA (F.paramA + F.rateA * edge k) = F.toFun (1, edge k) := by
    rw [shadow, hA]
    show F.toFun (reach 1 (edge k), edge k) = _
    rw [hr]
  have hsB : (F.link above).shadow F.compB (F.paramB + F.rateB * edge k) = F.toFun (1, edge k) := by
    rw [shadow, hB]
    exact F.right _ hy
  have hzA : (F.link above).height F.compA (F.paramA + F.rateA * edge k) = target above := by
    rw [height, hA]
    simp [pieceA, blend, hw]
  have hzB : (F.link above).height F.compB (F.paramB + F.rateB * edge k) = target (!above) := by
    rw [height, hB]
    simp [pieceB, blend, hw]
  have hvA := F.shadowVelocity_A above 1 (m := 0) hy
  have hvB := F.shadowVelocity_B above 1 (m := 0) hy
  rw [Int.cast_zero, add_zero] at hvA hvB
  rw [hr] at hvA
  refine ⟨fun β => ?_, ?_, fun β => ?_⟩
  · rcases F.newPlace_cases above k β with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    exacts [hsA, hsB]
  · cases above <;> simp only [newPlace, if_true, Bool.false_eq_true, if_false, placeA, placeB,
      reduceCtorEq]
    · exact hzA.trans_lt (lt_of_lt_of_eq (by norm_num [target]) hzB.symm)
    · exact hzB.trans_lt (lt_of_lt_of_eq (by norm_num [target]) hzA.symm)
  · rcases F.newPlace_cases above k β with ⟨hb, e⟩ | ⟨hb, e⟩ <;> rw [e, hb]
    · rw [if_pos rfl]
      exact hvA
    · rw [if_neg (Bool.not_ne_self above)]
      exact hvB

/-- The sign of the crossing at an edge of the finger. -/
def newSign (k : Bool) : Bool := (k ^^ above) == decide (0 < F.rateA * F.rateB)

/-- The sign is that of the velocities. -/
lemma newSign_iff (k : Bool) :
    F.newSign above k = true ↔ IsPositiveFrame
      (S.orientation.orient ((F.link above).shadow (F.newPlace above (k, true)).1
        (F.newPlace above (k, true)).2))
      (planeFrame ((F.link above).shadowVelocity (F.newPlace above (k, true)).1
          (F.newPlace above (k, true)).2)
        ((F.link above).shadowVelocity (F.newPlace above (k, false)).1
          (F.newPlace above (k, false)).2)) := by
  obtain ⟨hs, -, hv⟩ := F.link_newPlace above k
  rw [hs, hv, hv, isPositiveFrame_map_iff (A := F.deriv₂ (1, edge k))
    (F.positive _ (mem_box ⟨zero_le_one, by norm_num⟩ (abs_edge_lt_one k)))]
  obtain ⟨hpos, hneg⟩ := deriv_fingerBump_sign (abs_edge_lt k)
  have hsl : reachSlope 1 (edge k) = 2 * deriv fingerBump (edge k) := by
    rw [reachSlope, smoothTransition.one_of_one_le (by norm_num), mul_one]
  have hd : if k then deriv fingerBump (edge k) < 0 else 0 < deriv fingerBump (edge k) := by
    cases k
    · exact hpos (by simp [edge, fingerEdge_pos])
    · exact hneg (by simp [edge, fingerEdge_pos])
  have hAB : 0 < F.rateA * F.rateB ↔ 0 < F.rateA⁻¹ * F.rateB⁻¹ := by
    rw [← mul_inv]
    exact inv_pos.symm
  set d := deriv fingerBump (edge k)
  set c := F.rateA⁻¹ * F.rateB⁻¹ with hc
  clear_value c
  have hc0 : c ≠ 0 := hc ▸ mul_ne_zero (inv_ne_zero F.rateA_ne) (inv_ne_zero F.rateB_ne)
  have key : (0 < c * d ↔ (0 < c ↔ 0 < d)) := by
    rcases lt_or_gt_of_ne hc0 with h | h
    · have hd0 : d ≠ 0 := by
        split_ifs at hd
        exacts [hd.ne, hd.ne']
      rcases lt_or_gt_of_ne hd0 with h' | h'
      · simp [mul_pos_of_neg_of_neg h h', h.not_gt, h'.not_gt]
      · simp [(mul_neg_of_neg_of_pos h h').not_gt, h.not_gt, h']
    · simp [mul_pos_iff_of_pos_left h, h]
  rw [newSign, hsl, beq_iff_eq, Bool.eq_iff_iff, decide_eq_true_iff, hAB]
  have main : ∀ E : ℝ, E = (if above then 2 else -2) * (c * d) →
      (((k ^^ above) = true ↔ 0 < c) ↔ 0 < E) := by
    rintro E rfl
    have hcd : c * d ≠ 0 := mul_ne_zero hc0 (by split_ifs at hd; exacts [hd.ne, hd.ne'])
    cases above
    · rw [if_neg (by simp), mul_pos_iff]
      have : ¬ (0 < (-2 : ℝ)) := by norm_num
      have h2 : (-2 : ℝ) < 0 := by norm_num
      rw [show (0 < (-2 : ℝ) ∧ 0 < c * d ∨ (-2 : ℝ) < 0 ∧ c * d < 0) ↔ ¬ 0 < c * d from
        ⟨fun h => (h.resolve_left fun h => this h.1).2.not_gt,
          fun h => .inr ⟨h2, lt_of_le_of_ne (not_lt.1 h) hcd⟩⟩, key]
      cases k
      · simp [show 0 < d from hd]
      · simp [(show d < 0 from hd).not_gt]
    · rw [if_pos rfl, mul_pos_iff_of_pos_left two_pos, key]
      cases k
      · simp [show 0 < d from hd]
      · simp [(show d < 0 from hd).not_gt]
  refine main _ ?_
  cases above <;> simp [hc] <;> ring

/-- The double points of the link with the finger. -/
theorem isDoublePoint_link_iff (p : Fin L.numComponents × ℝ) :
    (F.link above).IsDoublePoint p ↔
      L.IsDoublePoint p ∨ ∃ x, SameParam (F.newPlace above x) p := by
  constructor
  · rintro ⟨q, -, hne, hs⟩
    rcases F.meeting_cases above hs with h | ⟨y, -, hy, h⟩ | ⟨a, b, a', b', h⟩
    · exact absurd h hne
    · obtain ⟨k, rfl⟩ := reach_one_eq_one_iff.1 hy
      right
      rcases h with ⟨-, hp⟩ | ⟨-, hp⟩
      · refine ⟨(k, !above), ?_⟩
        rw [newPlace, if_neg (Bool.not_ne_self above)]
        exact hp.symm
      · refine ⟨(k, above), ?_⟩
        rw [newPlace, if_pos rfl]
        exact hp.symm
    · exact .inl (L.isDoublePoint_of_shadow_eq h hne)
  · rintro (hp | ⟨⟨k, β⟩, hx⟩)
    · obtain ⟨q, hq, hne, hs⟩ := id hp
      obtain ⟨hA, hB⟩ := off_of_isDoublePoint (F := F) hp
      have hq' : L.IsDoublePoint q := L.isDoublePoint_of_shadow_eq hs.symm fun h => hne h.symm
      obtain ⟨hA', hB'⟩ := off_of_isDoublePoint (F := F) hq'
      refine ⟨q, hq, hne, ?_⟩
      rw [shadow, shadow, link_curve_of_off hA hB, link_curve_of_off hA' hB']
      exact hs
    · refine (F.link above).isDoublePoint_congr hx ((F.link above).isDoublePoint_of_shadow_eq
        (q := F.newPlace above (k, !β)) ?_ fun h => Bool.not_ne_self β
          (congrArg Prod.snd (F.eq_of_sameParam_newPlace above h)))
      rw [(F.link_newPlace above k).1, (F.link_newPlace above k).1]

/-- The projection with the finger is regular. -/
theorem isGeneric_link (hL : L.IsGeneric) : (F.link above).IsGeneric := by
  refine ⟨fun i t => ?_, fun p q r hp hq hr hpq hpr => ?_, fun p q hp hq hne hpq => ?_⟩
  · rcases F.cases i t with ⟨rfl, y, m, hy, rfl⟩ | ⟨rfl, y, m, hy, rfl⟩ | ⟨hA, hB⟩
    · rw [shadowVelocity]
      show (curveVelocity (𝓡 2) (fun u => (F.moveCurve above F.compA (1, u)).1) _ :
        EuclideanSpace ℝ (Fin 2)) ≠ 0
      rw [F.shadowVelocity_A above 1 hy]
      exact (map_ne_zero_iff _ (F.deriv₂_injective (mem_box (reach_mem 1 y) hy))).2
        (smul_ne_zero (inv_ne_zero F.rateA_ne) fun h => one_ne_zero (congrArg Prod.snd h))
    · rw [shadowVelocity]
      show (curveVelocity (𝓡 2) (fun u => (F.moveCurve above F.compB (1, u)).1) _ :
        EuclideanSpace ℝ (Fin 2)) ≠ 0
      rw [F.shadowVelocity_B above 1 hy]
      exact (map_ne_zero_iff _ (F.deriv₂_injective (mem_box ⟨zero_le_one, by norm_num⟩ hy))).2
        (smul_ne_zero (inv_ne_zero F.rateB_ne) fun h => one_ne_zero (congrArg Prod.snd h))
    · rw [link_shadowVelocity_of_off hA hB]
      exact hL.immersed i t
  · -- three parameters over one point
    by_contra! hno
    obtain ⟨npq, npr, nqr⟩ := hno
    have ne : ∀ {a b : Fin L.numComponents × ℝ}, a.2 ∈ Ico (0 : ℝ) 1 → b.2 ∈ Ico (0 : ℝ) 1 →
        a ≠ b → ¬ SameParam a b := fun ha hb h e => h (L.eq_of_sameParam_of_mem ha hb e)
    rcases F.meeting_cases above hpq with h | ⟨y, hy, -, h⟩ | ⟨a, b, a', b', h⟩
    · exact ne hp hq npq h
    · rcases F.meeting_cases above hpr with h' | ⟨y', hy', -, h'⟩ | ⟨c, d, -, -, -⟩
      · exact ne hp hr npr h'
      · refine ne hq hr nqr ?_
        rcases h with ⟨u, v⟩ | ⟨u, v⟩ <;> rcases h' with ⟨u', v'⟩ | ⟨u', v'⟩
        · obtain rfl := F.placeA_inj hy hy' (u.symm.trans u')
          exact v.trans v'.symm
        · exact absurd (u.symm.trans u') (F.not_sameParam hy hy')
        · exact absurd (u'.symm.trans u) (F.not_sameParam hy' hy)
        · obtain rfl := F.placeB_inj hy hy' (u.symm.trans u')
          exact v.trans v'.symm
      · rcases h with ⟨u, -⟩ | ⟨u, -⟩
        exacts [c y hy u, d y hy u]
    · rcases F.meeting_cases above hpr with h' | ⟨y', hy', -, h'⟩ | ⟨-, -, -, -, h'⟩
      · exact ne hp hr npr h'
      · rcases h' with ⟨u, -⟩ | ⟨u, -⟩
        exacts [a y' hy' u, b y' hy' u]
      · rcases hL.double p q r hp hq hr h h' with e | e | e
        exacts [npq e, npr e, nqr e]
  · have hs : ¬ SameParam p q := fun e => hne (L.eq_of_sameParam_of_mem hp hq e)
    rcases F.meeting_cases above hpq with h | ⟨y, hy, hr, h⟩ | ⟨a, b, a', b', h⟩
    · exact absurd h hs
    · have hli : LinearIndependent ℝ
          ![F.deriv₂ (1, y) (F.rateA⁻¹ • (reachSlope 1 y, (1 : ℝ))),
            F.deriv₂ (1, y) (F.rateB⁻¹ • ((0 : ℝ), (1 : ℝ)))] := by
        obtain ⟨k, rfl⟩ := reach_one_eq_one_iff.1 hr
        refine LinearIndependent.pair_iff.2 fun α β hab => ?_
        rw [← map_smul, ← map_smul, ← map_add] at hab
        have h0 := F.deriv₂_injective (mem_box ⟨zero_le_one, by norm_num⟩ hy)
          (hab.trans (map_zero _).symm)
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, add_zero,
          Prod.mk_eq_zero] at h0
        have hsl : reachSlope 1 (edge k) ≠ 0 := by
          rw [reachSlope, smoothTransition.one_of_one_le (by norm_num), mul_one]
          refine mul_ne_zero two_ne_zero (deriv_fingerBump_ne_zero ?_ (abs_edge_lt k))
          have := fingerEdge_pos
          cases k <;> simp [edge] <;> linarith
        have hα : α = 0 := by
          simpa [F.rateA_ne, hsl] using h0.1
        exact ⟨hα, by simpa [hα, F.rateB_ne] using h0.2⟩
      have hvA : ∀ {x : Fin L.numComponents × ℝ}, SameParam x (F.placeA y) →
          (F.link above).shadowVelocity x.1 x.2 =
            F.deriv₂ (1, y) (F.rateA⁻¹ • (reachSlope 1 y, (1 : ℝ))) := fun {x} hx => by
        rw [(F.link above).shadowVelocity_eq_of_sameParam hx]
        have := F.shadowVelocity_A above 1 (m := 0) hy
        rw [Int.cast_zero, add_zero, hr] at this
        exact this
      have hvB : ∀ {x : Fin L.numComponents × ℝ}, SameParam x (F.placeB y) →
          (F.link above).shadowVelocity x.1 x.2 =
            F.deriv₂ (1, y) (F.rateB⁻¹ • ((0 : ℝ), (1 : ℝ))) := fun {x} hx => by
        rw [(F.link above).shadowVelocity_eq_of_sameParam hx]
        have := F.shadowVelocity_B above 1 (m := 0) hy
        rw [Int.cast_zero, add_zero] at this
        exact this
      rcases h with ⟨u, v⟩ | ⟨u, v⟩
      · rw [hvA u, hvB v]
        exact hli
      · rw [hvB u, hvA v]
        exact LinearIndependent.pair_symm_iff.1 hli
    · rw [link_shadowVelocity_of_off a b, link_shadowVelocity_of_off a' b']
      exact hL.transverse p q hp hq hne h

/-- The visits of the link with the finger, the old ones and the new ones. -/
def places {α : Type*} (v : α × Bool → Fin L.numComponents × ℝ) (x : (α ⊕ Bool) × Bool) :
    Fin L.numComponents × ℝ :=
  Sum.elim (fun a => v (a, x.2)) (fun k => F.newPlace above (k, x.2)) x.1

/-- The signs of the crossings of the link with the finger. -/
def signs {α : Type*} (s : α → Bool) : α ⊕ Bool → Bool := Sum.elim s (F.newSign above)

/-- A diagram read from the old crossings and the two edges of the finger is one of the link with
the finger. -/
theorem isGaussDiagramOf_link (hL : L.IsGeneric) {α : Type*}
    {v : α × Bool → Fin L.numComponents × ℝ} {s : α → Bool}
    (hdouble : ∀ p, L.IsDoublePoint p ↔ ∃ x, SameParam (v x) p)
    (harr : ∀ a, L.shadow (v (a, true)).1 (v (a, true)).2 =
        L.shadow (v (a, false)).1 (v (a, false)).2 ∧
      L.height (v (a, false)).1 (v (a, false)).2 < L.height (v (a, true)).1 (v (a, true)).2 ∧
      (s a = true ↔ IsPositiveFrame
        (S.orientation.orient (L.shadow (v (a, true)).1 (v (a, true)).2))
        (planeFrame (L.shadowVelocity (v (a, true)).1 (v (a, true)).2)
          (L.shadowVelocity (v (a, false)).1 (v (a, false)).2))))
    {H : GaussDiagram} (hH : H.IsReadFrom (F.places above v) (F.signs above s)) :
    H.IsGaussDiagramOf (F.link above) := by
  obtain ⟨e, hsign, hfol⟩ := hH
  refine GaussDiagram.isGaussDiagramOf_iff_followsParameters.2
    ⟨F.isGeneric_link above hL, _, hfol, fun p => ?_, fun a => ?_⟩
  · rw [F.isDoublePoint_link_iff, hdouble]
    constructor
    · rintro (⟨⟨a, β⟩, h⟩ | ⟨⟨k, β⟩, h⟩)
      · exact ⟨(e.symm (.inl a), β), by simpa [places] using h⟩
      · exact ⟨(e.symm (.inr k), β), by simpa [places] using h⟩
    · rintro ⟨⟨a, β⟩, h⟩
      simp only [Function.comp_apply, Prod.map_apply, places, id] at h
      rcases hea : e a with c | k <;> rw [hea] at h
      exacts [.inl ⟨(c, β), h⟩, .inr ⟨(k, β), h⟩]
  · rw [hsign]
    simp only [Function.comp_apply, Prod.map_apply, places, signs, id]
    rcases e a with c | k
    · obtain ⟨h₁, h₂, h₃⟩ := harr c
      have hd : ∀ β, L.IsDoublePoint (v (c, β)) := fun β =>
        (hdouble _).2 ⟨(c, β), rfl, 0, by simp⟩
      have hoff := fun β => off_of_isDoublePoint (F := F) (hd β)
      have hcur : ∀ β, (F.link above).curve (v (c, β)).1 (v (c, β)).2 =
          L.curve (v (c, β)).1 (v (c, β)).2 := fun β =>
        link_curve_of_off (hoff β).1 (hoff β).2
      have hsh : ∀ β, (F.link above).shadow (v (c, β)).1 (v (c, β)).2 =
          L.shadow (v (c, β)).1 (v (c, β)).2 := fun β => congrArg Prod.fst (hcur β)
      have hht : ∀ β, (F.link above).height (v (c, β)).1 (v (c, β)).2 =
          L.height (v (c, β)).1 (v (c, β)).2 := fun β =>
        congrArg (fun x : ThickenedSurface S => (x.2 : ℝ)) (hcur β)
      simp only [Sum.elim_inl]
      rw [hsh, hsh, hht, hht, link_shadowVelocity_of_off (hoff true).1 (hoff true).2,
        link_shadowVelocity_of_off (hoff false).1 (hoff false).2]
      exact ⟨h₁, h₂, h₃⟩
    · obtain ⟨hs, hh, -⟩ := F.link_newPlace above k
      simp only [Sum.elim_inr]
      exact ⟨(hs true).trans (hs false).symm, hh, F.newSign_iff above k⟩

end FingerStrip

end SurfaceLink

end Canon
