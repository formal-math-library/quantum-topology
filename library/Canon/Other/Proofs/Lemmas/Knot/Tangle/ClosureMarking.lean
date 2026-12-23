import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.CuspEvent
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.TangencyEvent
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.TripleEvent
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ClosureRim

/-!
# The members of a closed-up motion close up the tangles

The crossings inside the disc are marked as inner, those under the rim as seams and the others as
outer. With these marks each member of the closed-up family closes up the member of the motion,
and every time is joined to the times near it by steps at inner crossings.
-/

noncomputable section

open Set Filter Topology Real
open Canon.Link (planeCross)

namespace Canon.Tangle

variable {n m : ℕ}

/-- The mark of a parameter of the closed-up tangle: a seam within `η / 4` of an end of an arc,
elsewhere inner in the disc and outer outside. -/
def closureMarking (T : Tangle n m) (η : ℝ) (p : Fin (T.numArcs + T.numCircles + 1) × ℝ) :
    TangleMark (n + m) :=
  match T.closureIndex.symm p.1 with
  | none => .outer
  | some (.inr _) => .inner
  | some (.inl i) =>
    if Int.fract (p.2 + η / 4) < η / 2 then .seam (stripBoundaryEquiv n m (T.endpoint (i, 0)))
    else if Int.fract (p.2 + η / 4) < 1 / 2 then .inner
    else if Int.fract (p.2 + η / 4) < 1 / 2 + η / 2 then
      .seam (stripBoundaryEquiv n m (T.endpoint (i, 1)))
    else .outer

variable {T : Tangle n m} {p q : Fin (T.numArcs + T.numCircles + 1) × ℝ} {η : ℝ}

lemma closureMarking_eq_of_sameParam (h : SameParam p q) :
    T.closureMarking η p = T.closureMarking η q := by
  obtain ⟨hc, k, hk⟩ := h
  simp only [closureMarking, hc, hk, show (p.2 + k) + η / 4 = p.2 + η / 4 + k
    by ring, Int.fract_add_intCast]

/-- Near a parameter whose fractional part lies strictly between two bounds it stays there. -/
lemma eventually_fract_add_mem {a b c t : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (h : Int.fract (t + c) ∈ Ioo a b) : ∀ᶠ s in 𝓝 t, Int.fract (s + c) ∈ Ioo a b := by
  have ht : t + c - ⌊t + c⌋ ∈ Ioo a b := by rwa [Int.self_sub_floor]
  filter_upwards [((continuous_add_const c).sub continuous_const).continuousAt.eventually_mem
    (Ioo_mem_nhds ht.1 ht.2)] with s hs
  rw [Int.fract_eq_iff.2 ⟨ha.trans hs.1.le, hs.2.trans_le hb, ⌊t + c⌋, sub_sub_cancel _ _⟩]
  exact hs

namespace Motion

variable {G : T.Motion} {v : Fin T.numArcs × Fin 2 → ℝ} {hG : G.IsStraight η v} {τ : ℝ}
  {x : T.Component × ℝ}

/-- Next to a parameter inside the disc and away from the ends the mark is inner. -/
lemma IsLifted.eventually_inner (hη : 0 < η) (hη' : η < 1 / 4) (hx : IsLifted x p)
    (hmid : ∀ i, x.1 = .inl i → x.2 ∈ Icc η (1 - η)) :
    ∀ᶠ t in 𝓝 p.2, T.closureMarking η (p.1, t) = .inner := by
  obtain ⟨i | i, s⟩ := x
  · obtain ⟨h₀, h₁⟩ := hmid i rfl
    obtain ⟨-, k, hk⟩ := hx.1
    have hf : Int.fract (p.2 + η / 4) = s / 2 + η / 4 := Int.fract_eq_iff.2
      ⟨by linarith, by linarith, k, by simp [liftParam] at hk; linarith⟩
    filter_upwards [eventually_fract_add_mem (a := η / 2) (b := 1 / 2) (c := η / 4) (t := p.2)
      (by linarith) (by norm_num) (by rw [hf]; constructor <;> linarith)] with t ht
    simp only [closureMarking, hx.fst_eq, Equiv.symm_apply_apply]
    rw [if_neg ht.1.le.not_gt, if_pos ht.2]
  · exact Eventually.of_forall fun t => by simp [closureMarking, hx.fst_eq]

/-- Next to an end the mark is its seam. -/
lemma eventually_seam (hη : 0 < η) (hη' : η < 1 / 4) {i : Fin T.numArcs} {b : Fin 2}
    (hp : p.1 = T.closureIndex (some (.inl i))) (hf : Int.fract p.2 = ((b : ℕ) : ℝ) / 2) :
    ∀ᶠ t in 𝓝 p.2,
      T.closureMarking η (p.1, t) = .seam (stripBoundaryEquiv n m (T.endpoint (i, b))) := by
  have hfr : Int.fract (p.2 + η / 4) = ((b : ℕ) : ℝ) / 2 + η / 4 := Int.fract_eq_iff.2
    ⟨by positivity, by fin_cases b <;> simp <;> linarith, ⌊p.2⌋,
      by linarith [Int.fract_add_floor p.2]⟩
  fin_cases b
  · filter_upwards [eventually_fract_add_mem (a := 0) (b := η / 2) (c := η / 4) (t := p.2) le_rfl
      (by linarith) (by rw [hfr]; constructor <;> simp <;> linarith)] with t ht
    simp only [closureMarking, hp, Equiv.symm_apply_apply]
    rw [if_pos ht.2]
    rfl
  · filter_upwards [eventually_fract_add_mem (a := 1 / 2) (b := 1 / 2 + η / 2) (c := η / 4)
      (t := p.2) (by norm_num) (by linarith)
      (by rw [hfr]; constructor <;> simp <;> linarith)] with t ht
    simp only [closureMarking, hp, Equiv.symm_apply_apply]
    rw [if_neg (by linarith [ht.1]), if_neg ht.1.le.not_gt, if_pos ht.2]
    rfl

/-- Next to a parameter outside the disc and away from the ends the mark is outer. -/
lemma eventually_outer (hη : 0 < η) {i : Fin T.numArcs}
    (hp : p.1 = T.closureIndex (some (.inl i)))
    (hf : Int.fract p.2 ∈ Icc (1 / 2 + η / 2) (1 - η / 2)) :
    ∀ᶠ t in 𝓝 p.2, T.closureMarking η (p.1, t) = .outer := by
  have hfr : Int.fract (p.2 + η / 4) = Int.fract p.2 + η / 4 := Int.fract_eq_iff.2
    ⟨by linarith [hf.1], by linarith [hf.2], ⌊p.2⌋, by linarith [Int.fract_add_floor p.2]⟩
  filter_upwards [eventually_fract_add_mem (a := 1 / 2 + η / 2) (b := 1) (c := η / 4) (t := p.2)
    (by linarith) le_rfl (by rw [hfr]; constructor <;> linarith [hf.1, hf.2])] with t ht
  simp only [closureMarking, hp, Equiv.symm_apply_apply]
  rw [if_neg (by linarith [ht.1]), if_neg (by linarith [ht.1]), if_neg ht.1.le.not_gt]

include hG in
/-- The lower parameter of a crossing is inside, at a seam or outside, with that mark near it. -/
theorem lower_cases (hm : (closureFamily hG).IsMeeting τ p q)
    (hlt : (closureFamily hG).height q.1 (τ, q.2) < (closureFamily hG).height p.1 (τ, p.2)) :
    ((∃ y, T.IsInside y ∧ IsLifted y q) ∧
        ∀ᶠ t in 𝓝 q.2, T.closureMarking η (q.1, t) = .inner) ∨
    (∃ i, ∃ b : Fin 2, q.1 = T.closureIndex (some (.inl i)) ∧
      Int.fract q.2 = ((b : ℕ) : ℝ) / 2 ∧ ∀ᶠ t in 𝓝 q.2,
        T.closureMarking η (q.1, t) = .seam (stripBoundaryEquiv n m (T.endpoint (i, b)))) ∨
    ∃ i, q.1 = T.closureIndex (some (.inl i)) ∧ 1 / 2 < Int.fract q.2 ∧
      ∀ᶠ t in 𝓝 q.2, T.closureMarking η (q.1, t) = .outer := by
  rcases meeting_cases hm with ⟨x, y, -, hy⟩ | ⟨⟨i, b, hp, -⟩, hq⟩ | ⟨-, i, b, hq, hf⟩ |
    ⟨i, j, hp, hq, hi, hj⟩
  · exact .inl ⟨hy.exists_isInside, hy.eventually_inner hG.pos hG.lt
      fun i hi => hy.mem_middle (hG := hG) hm.symm hi⟩
  · simp only [hp, hq, Equiv.symm_apply_apply] at hlt
    exact absurd (closureHeight_lt_rim (G := G) (.inl i) τ p.2) hlt.le.not_gt
  · exact .inr (.inl ⟨i, b, hq, hf, eventually_seam hG.pos hG.lt hq hf⟩)
  · exact .inr (.inr ⟨j, hq, hj, eventually_outer hG.pos hq
      (fract_mem_of_lower (hG := hG) hq hp hj hi hm.symm)⟩)

include hG in
/-- The marking does not change near the lower parameter of a crossing. -/
theorem isMarking_closureMarking : (closureFamily hG).IsMarking (T.closureMarking η) := by
  refine ⟨fun _ _ => closureMarking_eq_of_sameParam, fun τ _ p q hm hlt => ?_⟩
  rcases lower_cases hm hlt with ⟨-, h⟩ | ⟨_, _, -, -, h⟩ | ⟨_, -, -, h⟩ <;>
    filter_upwards [h] with t ht <;> rw [ht, ← h.self_of_nhds]

include hG in
/-- Two parameters of the motion that meet are inside. -/
lemma isLifted_of_plane_eq {y : T.Component × ℝ} (hx : x.2 ∈ Icc (0 : ℝ) 1)
    (hy : y.2 ∈ Icc (0 : ℝ) 1) (he : G.plane x.1 (squeezeTime τ, x.2) =
      G.plane y.1 (squeezeTime τ, y.2))
    (hne : G.curve x.1 (squeezeTime τ, x.2) ≠ G.curve y.1 (squeezeTime τ, y.2)) :
    IsLifted x (T.liftParam T.closureIndex x) := by
  have hm : (closureFamily hG).IsMeeting τ (T.liftParam T.closureIndex x)
      (T.liftParam T.closureIndex y) := by
    refine ⟨(plane_liftParam_eq_iff hG hx hy τ).2 he, fun hs => hne ?_⟩
    have hz := CurveFamily.height_eq_of_sameParam (F := closureFamily hG) hs τ
    rw [(plane_liftParam hG hx τ).2, (plane_liftParam hG hy τ).2, neg_inj] at hz
    obtain ⟨h₀, h₂⟩ := Prod.ext_iff.1 he
    ext l
    fin_cases l
    exacts [h₀, hz.symm, h₂]
  refine isLifted_liftParam hx fun i hi => ?_
  rcases meeting_cases hm with ⟨z, -, hz, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨_, _, -, -, h, -⟩
  · obtain ⟨c, t⟩ := x
    obtain rfl : c = .inl i := hi
    have hf : Int.fract (t / 2) = t / 2 :=
      Int.fract_eq_self.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h' := hz.fract_mem (i := i) rfl
    simp only [liftParam, Sum.elim_inl, hf] at h'
    exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
  · simp [liftParam] at h
  · simp [liftParam] at h
  · obtain ⟨c, t⟩ := x
    obtain rfl : c = .inl i := hi
    simp only [liftParam, Sum.elim_inl] at h
    rw [Int.fract_eq_self.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩] at h
    linarith [hx.2]

include hG in
/-- Near an end the projection of the motion is immersed. -/
lemma partialParam_plane_end {i : Fin T.numArcs} {b : Fin 2} {u s : ℝ}
    (hs : |s - ((b : ℕ) : ℝ)| < η) : partialParam (G.plane (.inl i)) (u, s) ≠ 0 := by
  have hd : HasDerivAt (fun x => G.plane (.inl i) (u, x)) ((0 : ℝ), v (i, b)) s := by
    have h₁ : HasDerivAt (fun x => ((tangleBoundaryPoint (T.endpoint (i, b)) 0,
        tangleBoundaryPoint (T.endpoint (i, b)) 2 + v (i, b) * (x - ((b : ℕ) : ℝ))) : ℝ × ℝ))
        ((0 : ℝ), v (i, b)) s := by
      refine (hasDerivAt_const s _).prodMk ?_
      simpa using ((((hasDerivAt_id s).sub_const ((b : ℕ) : ℝ)).const_mul (v (i, b))).const_add
        (tangleBoundaryPoint (T.endpoint (i, b)) 2))
    refine h₁.congr_of_eventuallyEq ?_
    filter_upwards [((continuous_id.sub continuous_const).abs.continuousAt (x := s)).eventually_lt
      continuousAt_const hs] with x hx
    rw [plane, hG.curve_eq i b u x hx]
    simp [frontProjection_apply]
  rw [(hasDerivAt_param ((G.contDiff_plane _).differentiable (by simp) (u, s))).unique hd]
  simp [hG.velocity_ne]

namespace IsStraight

variable (hG) (hg₀ : T.IsGenericOff (fun c t => G.curve c (0, t)) fun _ => ∅)

/-- Each member of the closed-up family closes up the member of the motion. -/
theorem isClosedUp_closure (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (G.member (squeezeTime_mem τ)).IsClosedUp ((closureFamily hG).link hτ) (T.closureMarking η)
      T.closureIndex G.rimPos := by
  set M := G.member (squeezeTime_mem τ)
  have hI : ∀ {p : T.Component × ℝ}, p.2 ∈ T.domain p.1 → p.2 ∈ Icc (0 : ℝ) 1 := fun {p} hp => by
    obtain ⟨i | i, t⟩ := p
    exacts [hp, Ico_subset_Icc_self hp]
  have hy : ∀ (c : T.Component) t, M.curve c t = G.curve c (squeezeTime τ, t) := fun c t => by
    cases c <;> rfl
  have hsh : ∀ (c : T.Component) t, M.shadow c t = G.plane c (squeezeTime τ, t) := fun c t => by
    show frontProjection (M.curve c t) = _
    rw [hy]
    rfl
  have hd : ∀ (c : T.Component) t,
      deriv (M.shadow c) t = partialParam (G.plane c) (squeezeTime τ, t) := fun c t => by
    rw [show M.shadow c = fun t => G.plane c (squeezeTime τ, t) from funext (hsh c)]
    exact (hasDerivAt_param ((G.contDiff_plane _).differentiable (by simp) _)).deriv
  have hmeet : ∀ p q : T.Component × ℝ, M.Meets p q ↔
      G.plane p.1 (squeezeTime τ, p.2) = G.plane q.1 (squeezeTime τ, q.2) := fun p q => by
    show M.shadow p.1 p.2 = M.shadow q.1 q.2 ↔ _
    rw [hsh, hsh]
  have hover : ∀ p q : T.Component × ℝ, M.IsOver p q ↔
      G.curve p.1 (squeezeTime τ, p.2) 1 < G.curve q.1 (squeezeTime τ, q.2) 1 := fun p q => by
    show M.curve p.1 p.2 1 < M.curve q.1 q.2 1 ↔ _
    rw [hy, hy]
  have hbd : ∀ k, M.boundaryParam k = T.boundaryParam k := fun _ => rfl
  have hseam : ∀ k, ∃ i b, k = stripBoundaryEquiv n m (T.endpoint (i, b)) ∧
      M.boundaryParam k = (.inl i, ((b : ℕ) : ℝ)) := fun k => by
    obtain ⟨i, b, rfl⟩ := T.exists_eq_stripBoundaryEquiv_endpoint k
    exact ⟨i, b, rfl, (hbd _).trans (boundaryParam_stripBoundaryEquiv_endpoint T i b)⟩
  have hmark : ∀ p q : Fin (T.numArcs + T.numCircles + 1) × ℝ,
      ((closureFamily hG).link hτ).shadow p.1 p.2 = ((closureFamily hG).link hτ).shadow q.1 q.2 →
      ((closureFamily hG).link hτ).curve q.1 q.2 2 <
        ((closureFamily hG).link hτ).curve p.1 p.2 2 →
      (closureFamily hG).IsMeeting τ p q ∧
        (closureFamily hG).height q.1 (τ, q.2) < (closureFamily hG).height p.1 (τ, p.2) :=
    fun p q h hz => by
      have hz' := (CurveFamily.link_height_lt_iff (F := closureFamily hG) hτ q p).1 hz
      exact ⟨⟨(CurveFamily.link_shadow_eq_iff (F := closureFamily hG) hτ p q).1 h,
        fun hs => hz'.ne (CurveFamily.height_eq_of_sameParam (F := closureFamily hG) hs τ)⟩, hz'⟩
  constructor
  case invariant => exact fun _ _ => closureMarking_eq_of_sameParam
  case strictMono_rimPos => exact G.strictMono_rimPos
  case rimPos_mem =>
    exact fun k => ⟨(rimPos_mem G k).1.le, by linarith [(rimPos_mem G k).2]⟩
  case meets_iff =>
    intro (p : T.Component × ℝ) (q : T.Component × ℝ) hp hq
    exact (CurveFamily.link_shadow_eq_iff (F := closureFamily hG) hτ
      (T.liftParam T.closureIndex p) (T.liftParam T.closureIndex q)).trans
        ((plane_liftParam_eq_iff hG (hI hp) (hI hq) τ).trans (hmeet p q).symm)
  case height_lt_iff =>
    intro (p : T.Component × ℝ) (q : T.Component × ℝ) hp hq _
    refine (CurveFamily.link_height_lt_iff (F := closureFamily hG) hτ
      (T.liftParam T.closureIndex q) (T.liftParam T.closureIndex p)).trans
        (Iff.trans ?_ (hover p q).symm)
    rw [(plane_liftParam hG (hI hp) τ).2, (plane_liftParam hG (hI hq) τ).2, neg_lt_neg_iff]
  case sign_iff =>
    intro (p : T.Component × ℝ) (q : T.Component × ℝ) hp hq hm ho
    have hm' := (hmeet p q).1 hm
    have ho' := (hover p q).1 ho
    have hne : G.curve p.1 (squeezeTime τ, p.2) ≠ G.curve q.1 (squeezeTime τ, q.2) :=
      fun e => ho'.ne (by rw [e])
    obtain ⟨k, hk, hc⟩ := (isLifted_of_plane_eq (hG := hG) (hI hp) (hI hq) hm' hne).cross_eq hG
      (isLifted_of_plane_eq (hG := hG) (hI hq) (hI hp) hm'.symm hne.symm) hm'
    refine (iff_of_eq (congrArg (0 < ·) ((CurveFamily.planeCross_link (F := closureFamily hG) hτ
      (T.liftParam T.closureIndex p) (T.liftParam T.closureIndex q)).trans hc))).trans
        ((mul_pos_iff_of_pos_left hk).trans (iff_of_eq ?_))
    exact congrArg (0 < ·) (congrArg₂ planeCross (hd p.1 p.2).symm (hd q.1 q.2).symm)
  case inside_meet =>
    intro p hp q h
    by_cases hs : SameParam (T.liftParam T.closureIndex p) q
    · exact ⟨p, hp, hs.symm⟩
    · obtain ⟨y, hy⟩ := (isLifted_of_isInside (T := T) hp).exists_of_meeting
        ⟨((CurveFamily.link_shadow_eq_iff (F := closureFamily hG) hτ _ _).1 h).symm, hs⟩
      obtain ⟨y', hy', hy''⟩ := hy.exists_isInside
      exact ⟨y', hy', hy''.1.symm⟩
  case seam =>
    intro k
    obtain ⟨i, b, rfl, hk⟩ := hseam k
    rw [hk]
    obtain ⟨h₁, h₂, h₃⟩ := seam_closure hG τ i b
    refine ⟨(CurveFamily.link_shadow_eq_iff (F := closureFamily hG) hτ
        (T.closureIndex none, G.rimPos _) (T.liftParam T.closureIndex (.inl i, _))).2 h₁,
      (CurveFamily.link_height_lt_iff (F := closureFamily hG) hτ
        (T.liftParam T.closureIndex (.inl i, _)) (T.closureIndex none, G.rimPos _)).2 h₂,
      (iff_of_eq (congrArg (0 < ·) (CurveFamily.planeCross_link (F := closureFamily hG) hτ
        (T.closureIndex none, G.rimPos _) (T.liftParam T.closureIndex (.inl i, _))))).trans
        (h₃.trans ?_)⟩
    fin_cases b <;> simp
  case rim_meet =>
    intro t q h hne
    have hm : (closureFamily hG).IsMeeting τ q (T.closureIndex none, t) :=
      ⟨(CurveFamily.link_shadow_eq_iff (F := closureFamily hG) hτ q (T.closureIndex none, t)).1 h,
        hne⟩
    rcases meeting_cases hm with ⟨_, _, -, h'⟩ | ⟨⟨i, b, hq, hf⟩, -⟩ | ⟨h', -⟩ |
      ⟨_, _, -, h', -⟩
    · simpa using h'.fst_eq
    · refine ⟨stripBoundaryEquiv n m (T.endpoint (i, b)), ?_⟩
      have hs : SameParam (T.liftParam T.closureIndex (.inl i, ((b : ℕ) : ℝ))) q :=
        ⟨hq.symm, ⌊q.2⌋, by
          simp only [liftParam, Sum.elim_inl]
          linarith [Int.fract_add_floor q.2]⟩
      have he := (seam_closure hG τ i b).1.trans
        ((CurveFamily.plane_eq_of_sameParam (F := closureFamily hG) hs τ).symm.trans hm.1)
      simp only [Equiv.symm_apply_apply] at he
      exact ⟨rfl, (closure_injective (G := G) none none τ _ t he rfl).2⟩
    · exact absurd hne (fun hne => by
        obtain ⟨-, h''⟩ := closure_injective (G := G) none none τ q.2 t
          (by simpa [h'] using hm.1) rfl
        exact hne ⟨h', h''⟩)
    · simp at h'
  case mark_inner =>
    intro p q h hz
    obtain ⟨hm, hlt⟩ := hmark p q h hz
    rcases lower_cases hm hlt with ⟨⟨y, hy, hyq⟩, hev⟩ | ⟨i, b, hq, hf, hev⟩ | ⟨i, hq, hf, hev⟩ <;>
      rw [show T.closureMarking η q = _ from hev.self_of_nhds]
    · exact iff_of_true rfl ⟨y, hy, hyq.1⟩
    all_goals refine iff_of_false (by simp) ?_
    all_goals
      rintro ⟨y, hy, hs⟩
      have := ((isLifted_of_isInside (T := T) hy).congr hs).fract_mem hq
    · rw [hf] at this
      fin_cases b <;> simp at this
    · linarith [this.2]
  case mark_seam =>
    intro p q h hz k
    obtain ⟨hm, hlt⟩ := hmark p q h hz
    obtain ⟨j, b', rfl, hk⟩ := hseam k
    rw [hk]
    have hfr : ∀ {r}, SameParam (T.liftParam T.closureIndex (.inl j, ((b' : ℕ) : ℝ))) r →
        r.1 = T.closureIndex (some (.inl j)) ∧ Int.fract r.2 = ((b' : ℕ) : ℝ) / 2 := by
      rintro r ⟨h₁, l, hl⟩
      refine ⟨h₁.symm, ?_⟩
      simp only [liftParam, Sum.elim_inl] at hl
      rw [hl, Int.fract_add_intCast, Int.fract_eq_self]
      fin_cases b' <;> simp; norm_num
    rcases lower_cases hm hlt with ⟨⟨y, hy, hyq⟩, hev⟩ | ⟨i, b, hq, hf, hev⟩ | ⟨i, hq, hf, hev⟩ <;>
      rw [show T.closureMarking η q = _ from hev.self_of_nhds]
    · refine iff_of_false (by simp) fun hs => ?_
      obtain ⟨h₁, h₂⟩ := hfr hs
      have := hyq.fract_mem h₁
      rw [h₂] at this
      fin_cases b' <;> simp at this
    · constructor
      · intro e
        simp only [TangleMark.seam.injEq, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨hq.symm, ⌊q.2⌋, show q.2 = ((b : ℕ) : ℝ) / 2 + ⌊q.2⌋ by
          linarith [Int.fract_add_floor q.2]⟩
      · intro hs
        obtain ⟨h₁, h₂⟩ := hfr hs
        obtain rfl : i = j := by simpa using hq.symm.trans h₁
        obtain rfl : b = b' := Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))
        rfl
    · refine iff_of_false (by simp) fun hs => ?_
      obtain ⟨-, h₂⟩ := hfr hs
      fin_cases b' <;> simp at h₂ <;> linarith

include hg₀

/-- A member of the closed-up family is generic exactly if the member of the motion is. -/
theorem isGeneric_link_iff (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ((closureFamily hG).link hτ).IsGeneric ↔ (G.member (squeezeTime_mem τ)).IsGeneric := by
  refine ⟨fun hgen => (G.isGeneric_member_iff _).2 ⟨fun c t ht _ => ?_,
    fun p q hp hq _ he hne => ?_, fun p q r hp hq hr _ h₁ h₂ => ?_⟩,
    isGeneric_closureFamily_link hg₀ hτ⟩
  · rw [← partialParam_plane]
    by_cases hend : ∀ i, c = .inl i → t ∈ Ioo (0 : ℝ) 1
    · intro h0
      have hl := isLifted_liftParam (x := (c, t)) ht hend
      refine hgen.immersed (T.liftParam T.closureIndex (c, t)).1
        (T.liftParam T.closureIndex (c, t)).2 ?_
      rw [CurveFamily.deriv_link_shadow, (hl.jet hG τ).1, h0, smul_zero, map_zero]
    · simp only [not_forall] at hend
      obtain ⟨i, rfl, hi⟩ := hend
      rcases ht.1.eq_or_lt with rfl | h₀
      · exact partialParam_plane_end (hG := hG) (b := 0) (by simpa using hG.pos)
      · obtain rfl : t = 1 := le_antisymm ht.2 (not_lt.1 fun h => hi ⟨h₀, h⟩)
        exact partialParam_plane_end (hG := hG) (b := 1) (by simpa using hG.pos)
  · have hp' := isLifted_of_plane_eq (hG := hG) hp hq he hne
    have hq' := isLifted_of_plane_eq (hG := hG) hq hp he.symm hne.symm
    obtain ⟨k, -, hc⟩ := hp'.cross_eq hG hq' he
    have hcr := CurveFamily.cross_ne_zero_of_isGeneric hgen _ _
      ⟨(plane_liftParam_eq_iff hG hp hq τ).2 he,
        fun hs => hne ((hp'.sameParam_iff hG τ hq').1 hs)⟩
    rw [← partialParam_plane, ← partialParam_plane]
    exact (mul_ne_zero_iff.1 (hc ▸ hcr)).2
  · by_contra hc
    simp only [not_or] at hc
    obtain ⟨hpq, hpr, hqr⟩ := hc
    have hp' := isLifted_of_plane_eq (hG := hG) hp hq h₁ hpq
    have hq' := isLifted_of_plane_eq (hG := hG) hq hp h₁.symm (Ne.symm hpq)
    have hr' := isLifted_of_plane_eq (hG := hG) hr hp h₂.symm (Ne.symm hpr)
    set F := closureFamily hG
    have hI : ∀ t : ℝ, Int.fract t ∈ Ico (0 : ℝ) 1 := fun t =>
      ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
    have hs := fun a : Fin F.numComponents × ℝ => (F.link hτ).sameParam_fract' a
    have heq : ∀ a b : Fin F.numComponents × ℝ, F.plane a.1 (τ, a.2) = F.plane b.1 (τ, b.2) →
        (F.link hτ).shadow a.1 (Int.fract a.2) = (F.link hτ).shadow b.1 (Int.fract b.2) :=
      fun a b h =>
        (CurveFamily.link_shadow_eq_iff (F := F) hτ (a.1, Int.fract a.2) (b.1, Int.fract b.2)).2
        ((CurveFamily.plane_eq_of_sameParam (hs a) τ).symm.trans
          (h.trans (CurveFamily.plane_eq_of_sameParam (hs b) τ)))
    rcases hgen.double ((T.liftParam T.closureIndex p).1, Int.fract _)
        ((T.liftParam T.closureIndex q).1, Int.fract _)
        ((T.liftParam T.closureIndex r).1, Int.fract _) (hI _) (hI _) (hI _)
        (heq _ _ ((plane_liftParam_eq_iff hG hp hq τ).2 h₁))
        (heq _ _ ((plane_liftParam_eq_iff hG hp hr τ).2 h₂)) with h | h | h
    exacts [hpq ((hp'.sameParam_iff hG τ hq').1 ((hs _).symm.trans (h ▸ hs _))),
      hpr ((hp'.sameParam_iff hG τ hr').1 ((hs _).symm.trans (h ▸ hs _))),
      hqr ((hq'.sameParam_iff hG τ hr').1 ((hs _).symm.trans (h ▸ hs _)))]

/-- Near every time the times of the closed-up family are joined by steps at inner crossings. -/
theorem isJoinedAt_closure (hgp : G.IsInGeneralPosition) :
    ∀ τ ∈ Icc (0 : ℝ) 1,
      (closureFamily hG).IsJoinedAt (T.closureMarking η) TangleMark.inner τ := by
  intro τ hτ
  have hμ := isMarking_closureMarking (hG := hG)
  have hopen : squeezeTime τ ∈ Ioo (0 : ℝ) 1 → τ ∈ Ioo (0 : ℝ) 1 := fun h =>
    ⟨hτ.1.lt_of_ne fun e => by simp [← e] at h, hτ.2.lt_of_ne fun e => by simp [e] at h⟩
  have hfree : ∀ {k} {a : Fin k → T.Component × ℝ}, G.IsEventAt (squeezeTime τ) a →
      ∀ {l l'}, l ≠ l' → ∀ᶠ t in 𝓝 (T.liftParam T.closureIndex (a l)).2,
        T.closureMarking η ((T.liftParam T.closureIndex (a l)).1, t) = .inner := fun {k a} ha
      {l l'} hl =>
    (isLifted_liftParam (ha.mem l) (ha.arc_mem l)).eventually_inner hG.pos hG.lt fun i hi =>
      (isLifted_liftParam (ha.mem l) (ha.arc_mem l)).mem_middle (hG := hG)
        (isMeeting_liftParam ha hl) hi
  rcases hgp _ (squeezeTime_mem τ) with h | ⟨x, h⟩ | ⟨a, b, h⟩ | ⟨a, h⟩
  · exact CurveFamily.isJoinedAt_of_isGeneric hμ hτ
      (isGeneric_closureFamily_link hg₀ hτ h)
  · have hτ' := hopen h.event.time_mem
    refine (h.closure hg₀ hτ').isJoinedAt hτ' hμ
      ((isLifted_liftParam (h.event.mem 0) (h.event.arc_mem 0)).eventually_inner hG.pos hG.lt
        fun i hi => mem_middle_of_forall (h.event.mem 0) fun b => le_of_not_gt fun hb => ?_)
    obtain ⟨c, t⟩ := x
    obtain rfl : c = .inl i := hi
    exact partialParam_plane_end (hG := hG) hb h.eq_zero
  · have hτ' := hopen h.event.time_mem
    exact (h.closure hg₀ hτ').isJoinedAt hτ' hμ
      (hfree h.event (l := 0) (l' := 1) (by simp)) (hfree h.event (l := 1) (l' := 0) (by simp))
  · have hτ' := hopen h.event.time_mem
    exact (h.closure hg₀ hτ').isJoinedAt hτ' hμ
      (hfree h.event (l := 1) (l' := 0) (by decide)).self_of_nhds
      (hfree h.event (l := 2) (l' := 0) (by decide)).self_of_nhds

end IsStraight

end Motion

end Canon.Tangle
