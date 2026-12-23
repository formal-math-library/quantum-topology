import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Degenerations
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ClosedUp
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Closure
import Canon.Other.Proofs.Lemmas.Knot.TangleReidemeister.GenericTimes

/-!
# The events of a closed-up motion

Outside the disc and on its rim the closed-up link of a straight motion stands still and is
generic as soon as the first member is. So it is generic where the motion is, and has a cusp, a
tangency or a triple point where the motion has one.
-/

noncomputable section

open Set Filter Topology Real
open scoped ContDiff
open Canon.Link (planeCross)

namespace Canon.Tangle

variable {n m : ℕ} {T : Tangle n m}

namespace Motion

/-- The parameter `p` of the closed-up tangle shows `x`, strictly inside the disc. -/
def IsLifted (x : T.Component × ℝ) (p : Fin (T.numArcs + T.numCircles + 1) × ℝ) : Prop :=
  SameParam (T.liftParam T.closureIndex x) p ∧ x.2 ∈ Icc (0 : ℝ) 1 ∧
    ∀ i, x.1 = .inl i → x.2 ∈ Ioo (0 : ℝ) 1

variable {x y : T.Component × ℝ} {p q r : Fin (T.numArcs + T.numCircles + 1) × ℝ}

lemma isLifted_liftParam (hx : x.2 ∈ Icc (0 : ℝ) 1)
    (hint : ∀ i, x.1 = .inl i → x.2 ∈ Ioo (0 : ℝ) 1) : IsLifted x (T.liftParam T.closureIndex x) :=
  ⟨⟨rfl, 0, by simp⟩, hx, hint⟩

lemma IsLifted.congr (h : IsLifted x p) (hpq : SameParam p q) : IsLifted x q :=
  ⟨h.1.trans hpq, h.2⟩

lemma IsLifted.fst_eq (h : IsLifted x p) : p.1 = T.closureIndex (some x.1) := h.1.1.symm

lemma IsLifted.isUpperParam (h : IsLifted x p) : IsUpperParam x.1 p.2 x.2 := by
  obtain ⟨⟨-, k, hk⟩, hI, hint⟩ := h
  obtain ⟨i | i, s⟩ := x <;> simp only [liftParam, Sum.elim_inl, Sum.elim_inr] at hk
  · have hs := hint i rfl
    have hf : Int.fract p.2 = s / 2 := Int.fract_eq_iff.2
      ⟨by linarith [hs.1], by linarith [hs.2], k, by rw [hk]; ring⟩
    exact ⟨by rw [hf]; linarith [hs.2], by rw [hf]; ring⟩
  · exact ⟨hI, -k, by push_cast; linarith⟩

lemma isLifted_of_isUpperParam {c : T.Component} {t s : ℝ} (h : IsUpperParam c t s)
    (hint : ∀ i, c = .inl i → s ∈ Ioo (0 : ℝ) 1) :
    IsLifted (c, s) (T.closureIndex (some c), t) := by
  refine ⟨⟨rfl, ?_⟩, h.mem, hint⟩
  rcases c with i | i <;> simp only [liftParam, Sum.elim_inl, Sum.elim_inr]
  · obtain ⟨-, rfl⟩ := h
    exact ⟨⌊t⌋, by linarith [Int.fract_add_floor t]⟩
  · obtain ⟨-, k, rfl⟩ := h
    exact ⟨-k, by push_cast; ring⟩

/-- A parameter is shown inside the disc, at a seam, outside the disc or on the rim. -/
theorem param_cases (p : Fin (T.numArcs + T.numCircles + 1) × ℝ) :
    (∃ x, IsLifted x p) ∨
    (∃ i, ∃ b : Fin 2, p.1 = T.closureIndex (some (.inl i)) ∧
      Int.fract p.2 = ((b : ℕ) : ℝ) / 2) ∨
    (∃ i, p.1 = T.closureIndex (some (.inl i)) ∧ 1 / 2 < Int.fract p.2) ∨
    p.1 = T.closureIndex none := by
  obtain ⟨j, t⟩ := p
  obtain ⟨_ | i | i, rfl⟩ := T.closureIndex.surjective j
  · exact .inr (.inr (.inr rfl))
  · rcases fract_cases t with ⟨b, hb⟩ | ⟨h₀, h₁⟩ | h
    · exact .inr (.inl ⟨i, b, rfl, hb⟩)
    · exact .inl ⟨(.inl i, 2 * Int.fract t), isLifted_of_isUpperParam ⟨h₁.le, rfl⟩
        fun _ _ => ⟨by linarith, by linarith⟩⟩
    · exact .inr (.inr (.inl ⟨i, rfl, h⟩))
  · exact .inl ⟨(.inr i, Int.fract t), isLifted_of_isUpperParam
      ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, -⌊t⌋,
        by rw [Int.fract, Int.cast_neg, sub_eq_add_neg]⟩ (by simp)⟩

lemma IsLifted.fract_mem {i : Fin T.numArcs} (h : IsLifted x p)
    (hp : p.1 = T.closureIndex (some (.inl i))) : Int.fract p.2 ∈ Ioo (0 : ℝ) (1 / 2) := by
  have hx : x.1 = .inl i := by simpa using h.fst_eq.symm.trans hp
  have hu := h.isUpperParam
  rw [hx] at hu
  obtain ⟨-, hs⟩ := hu
  obtain ⟨h₀, h₁⟩ := h.2.2 i hx
  exact ⟨by linarith, by linarith⟩

variable {G : T.Motion} {η : ℝ} {v : Fin T.numArcs × Fin 2 → ℝ} (hG : G.IsStraight η v) {τ : ℝ}

lemma IsLifted.range (h : IsLifted x p) (τ : ℝ) :
    -G.closureRange < (G.plane x.1 (squeezeTime τ, x.2)).1 :=
  G.neg_closureRange_lt (squeezeTime_mem τ) _ (T.Icc_subset_paramSet _ h.2.1)

/-- The point of the closed-up link over a parameter of the motion. -/
lemma plane_liftParam (hx : x.2 ∈ Icc (0 : ℝ) 1) (τ : ℝ) :
    (closureFamily hG).plane (T.liftParam T.closureIndex x).1
        (τ, (T.liftParam T.closureIndex x).2) =
        slabChart G.closureRange (G.plane x.1 (squeezeTime τ, x.2)) ∧
      (closureFamily hG).height (T.liftParam T.closureIndex x).1
        (τ, (T.liftParam T.closureIndex x).2) = -G.curve x.1 (squeezeTime τ, x.2) 1 := by
  obtain ⟨i | i, s⟩ := x
  · have hf : Int.fract (s / 2) = s / 2 :=
      Int.fract_eq_self.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp only [liftParam, Sum.elim_inl, Equiv.symm_apply_apply, closurePlane, closureHeight, hf]
    rw [if_pos (by linarith [hx.2]), if_pos (by linarith [hx.2]), mul_div_cancel₀ _ two_ne_zero]
    exact ⟨rfl, rfl⟩
  · simp [liftParam, closurePlane, closureHeight]

lemma IsLifted.plane_eq (h : IsLifted x p) (τ : ℝ) :
    (closureFamily hG).plane p.1 (τ, p.2) =
        slabChart G.closureRange (G.plane x.1 (squeezeTime τ, x.2)) ∧
      (closureFamily hG).height p.1 (τ, p.2) = -G.curve x.1 (squeezeTime τ, x.2) 1 :=
  ⟨(CurveFamily.plane_eq_of_sameParam (F := closureFamily hG) h.1 τ).trans
      (plane_liftParam hG h.2.1 τ).1,
    (CurveFamily.height_eq_of_sameParam (F := closureFamily hG) h.1 τ).trans
      (plane_liftParam hG h.2.1 τ).2⟩

/-- Two parameters of the motion lie over one point exactly if their lifts do. -/
lemma plane_liftParam_eq_iff (hx : x.2 ∈ Icc (0 : ℝ) 1) (hy : y.2 ∈ Icc (0 : ℝ) 1) (τ : ℝ) :
    (closureFamily hG).plane (T.liftParam T.closureIndex x).1
        (τ, (T.liftParam T.closureIndex x).2) =
      (closureFamily hG).plane (T.liftParam T.closureIndex y).1
        (τ, (T.liftParam T.closureIndex y).2) ↔
      G.plane x.1 (squeezeTime τ, x.2) = G.plane y.1 (squeezeTime τ, y.2) := by
  rw [(plane_liftParam hG hx τ).1, (plane_liftParam hG hy τ).1]
  refine ⟨fun he => ?_, fun he => by rw [he]⟩
  have hu := squeezeTime_mem τ
  obtain ⟨h₁, k, hk⟩ := slabChart_eq_imp
    (G.neg_closureRange_lt hu _ (T.Icc_subset_paramSet _ hx))
    (G.neg_closureRange_lt hu _ (T.Icc_subset_paramSet _ hy)) he
  have hzx := (plane_snd_mem (G := G) hu x.1 hx).1
  have hzy := (plane_snd_mem (G := G) hu y.1 hy).1
  obtain rfl := eq_zero_of_abs_lt_two (k := k) (by
    rw [abs_lt]; constructor <;> linarith [hzx.1, hzx.2, hzy.1, hzy.2])
  exact (Prod.ext h₁ (by simpa using hk)).symm

lemma IsLifted.plane_eq_iff (hx : IsLifted x p) (hy : IsLifted y q) (τ : ℝ) :
    (closureFamily hG).plane p.1 (τ, p.2) = (closureFamily hG).plane q.1 (τ, q.2) ↔
      G.plane x.1 (squeezeTime τ, x.2) = G.plane y.1 (squeezeTime τ, y.2) := by
  rw [← plane_liftParam_eq_iff hG hx.2.1 hy.2.1, (hx.plane_eq hG τ).1, (hy.plane_eq hG τ).1,
    (plane_liftParam hG hx.2.1 τ).1, (plane_liftParam hG hy.2.1 τ).1]

include hG in
lemma IsLifted.sameParam_iff (τ : ℝ) (hx : IsLifted x p) (hy : IsLifted y q) :
    SameParam p q ↔ G.curve x.1 (squeezeTime τ, x.2) = G.curve y.1 (squeezeTime τ, y.2) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hp := (hx.plane_eq_iff hG hy τ).1
      (CurveFamily.plane_eq_of_sameParam (F := closureFamily hG) h τ).symm
    have hz := CurveFamily.height_eq_of_sameParam (F := closureFamily hG) h τ
    rw [(hx.plane_eq hG τ).2, (hy.plane_eq hG τ).2, neg_inj] at hz
    obtain ⟨h₀, h₂⟩ := Prod.ext_iff.1 hp
    ext l
    fin_cases l
    exacts [h₀, hz.symm, h₂]
  · obtain ⟨hc, k, hk, hst⟩ :=
      (G.admits _ (squeezeTime_mem τ)).eq_imp _ _ _ hx.2.1 _ hy.2.1 h
    obtain ⟨l, hl⟩ := hx.isUpperParam.exists_eq_add (hc ▸ hy.isUpperParam) hk hst
    exact ⟨by rw [hx.fst_eq, hy.fst_eq, hc], l, hl⟩

/-- The derivatives of the closed-up link at a parameter inside the disc. -/
lemma IsLifted.jet (h : IsLifted x p) (τ : ℝ) :
    let a := upperSpeed x.1
    let r := deriv squeezeTime τ
    let f := G.plane x.1
    let z := (squeezeTime τ, x.2)
    let J := fderiv ℝ (slabChart G.closureRange) (f z)
    let g := (closureFamily hG).plane p.1
    partialParam g (τ, p.2) = J (a • partialParam f z) ∧
      partialTime g (τ, p.2) = J (r • partialTime f z) ∧
      partialParam (partialParam g) (τ, p.2) = J (a ^ 2 • partialParam (partialParam f) z) +
          fderiv ℝ (fderiv ℝ (slabChart G.closureRange)) (f z) (a • partialParam f z)
            (a • partialParam f z) ∧
      (partialParam f z = 0 →
        partialTime (partialParam g) (τ, p.2) = J ((a * r) • partialTime (partialParam f) z) ∧
        partialParam (partialParam (partialParam g)) (τ, p.2) =
          J (a ^ 3 • partialParam (partialParam (partialParam f)) z)) := by
  intro a r f z J g
  have hg : g = G.closurePlane (some x.1) := by simp [g, h.fst_eq]
  rw [hg]
  exact G.closure_jet h.isUpperParam h.2.2

/-- Over a meeting inside the disc the cross product keeps its sign. -/
lemma IsLifted.cross_eq (hx : IsLifted x p) (hy : IsLifted y q)
    (he : G.plane x.1 (squeezeTime τ, x.2) = G.plane y.1 (squeezeTime τ, y.2)) :
    ∃ k > 0, (closureFamily hG).cross τ p q =
      k * planeCross (partialParam (G.plane x.1) (squeezeTime τ, x.2))
        (partialParam (G.plane y.1) (squeezeTime τ, y.2)) := by
  obtain ⟨k, hk, hJ⟩ := planeCross_fderiv_slabChart (hx.range (G := G) τ)
  refine ⟨k * (upperSpeed x.1 * upperSpeed y.1),
    mul_pos hk (mul_pos (upperSpeed_pos _) (upperSpeed_pos _)), ?_⟩
  rw [CurveFamily.cross, (hx.jet hG τ).1, (hy.jet hG τ).1, ← he, hJ]
  simp [planeCross]
  ring

variable {hG}

/-- An end of an arc meets only the rim. -/
theorem eq_rim_of_meeting_end {i : Fin T.numArcs} {b : Fin 2}
    (hp : p.1 = T.closureIndex (some (.inl i))) (hf : Int.fract p.2 = ((b : ℕ) : ℝ) / 2)
    (hm : (closureFamily hG).IsMeeting τ p q) : q.1 = T.closureIndex none := by
  obtain ⟨j, t'⟩ := q
  obtain ⟨_ | d, rfl⟩ := T.closureIndex.surjective j
  · rfl
  obtain ⟨he, hne⟩ := hm
  simp only [hp, Equiv.symm_apply_apply] at he
  rcases closure_meet he with ⟨s, s', hs, hs', hpl, -, -⟩ | ⟨_, _, -, -, hlow, -⟩
  · obtain ⟨-, rfl⟩ := hs
    have hb : 2 * Int.fract p.2 = ((b : ℕ) : ℝ) := by rw [hf]; ring
    rw [hb] at hpl
    have hbI : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
    obtain ⟨j, rfl, -⟩ := (plane_snd_mem (G := G) (squeezeTime_mem τ) d hs'.mem).2 (by
      rw [← hpl, plane, (G.admits _ (squeezeTime_mem τ)).arc_endpoint i b]
      cases T.endpoint (i, b) <;> simp [tangleBoundaryPoint, frontProjection_apply])
    obtain ⟨hij, hs''⟩ := hG.eq_of_plane_eq _ (squeezeTime_mem τ) i b _ hbI
      (by simpa using hG.pos) (.inl j) s' hs'.mem hpl.symm
    have hend : IsUpperParam (.inl i : T.Component) p.2 ((b : ℕ) : ℝ) :=
      ⟨by fin_cases b <;> simp at hf <;> linarith, hb.symm⟩
    obtain ⟨l, hl⟩ := hend.exists_eq_add (hij ▸ hs') (k := 0) rfl (by simpa using hs'')
    exact absurd ⟨by rw [hp, hij], l, hl⟩ hne
  · fin_cases b <;> simp at hf <;> linarith

/-- Two parameters that meet are both inside the disc, or both outside, or an end and the rim. -/
theorem meeting_cases (hm : (closureFamily hG).IsMeeting τ p q) :
    (∃ x y, IsLifted x p ∧ IsLifted y q) ∨
    ((∃ i, ∃ b : Fin 2, p.1 = T.closureIndex (some (.inl i)) ∧
      Int.fract p.2 = ((b : ℕ) : ℝ) / 2) ∧ q.1 = T.closureIndex none) ∨
    (p.1 = T.closureIndex none ∧ ∃ i, ∃ b : Fin 2, q.1 = T.closureIndex (some (.inl i)) ∧
      Int.fract q.2 = ((b : ℕ) : ℝ) / 2) ∨
    ∃ i j, p.1 = T.closureIndex (some (.inl i)) ∧ q.1 = T.closureIndex (some (.inl j)) ∧
      1 / 2 < Int.fract p.2 ∧ 1 / 2 < Int.fract q.2 := by
  have hrim : ∀ {p q}, (closureFamily hG).IsMeeting τ p q → q.1 = T.closureIndex none →
      ∃ i, p.1 = T.closureIndex (some (.inl i)) ∧
        (Int.fract p.2 = 0 ∨ Int.fract p.2 = 1 / 2) := by
    rintro ⟨j, t⟩ ⟨j', t'⟩ ⟨he, hne⟩ rfl
    obtain ⟨_ | c, rfl⟩ := T.closureIndex.surjective j
    · simp only [Equiv.symm_apply_apply] at he
      obtain ⟨-, k, hk⟩ := closure_injective (G := G) none none τ t t' he rfl
      exact absurd ⟨rfl, k, hk⟩ hne
    · simp only [Equiv.symm_apply_apply] at he
      obtain ⟨i, rfl, h⟩ := closure_meet_rim he
      exact ⟨i, rfl, h⟩
  have hlow : ∀ {p q x}, (closureFamily hG).IsMeeting τ p q → IsLifted x p → ∀ j,
      q.1 = T.closureIndex (some (.inl j)) → 1 / 2 < Int.fract q.2 → False := by
    intro p q x hm hx j hq hj
    have he := hm.1
    simp only [hx.fst_eq, hq, Equiv.symm_apply_apply] at he
    rcases closure_meet he with ⟨_, _, -, ⟨h, -⟩, -⟩ | ⟨i, _, hi, -, h, -⟩
    · linarith
    · linarith [(hx.fract_mem (by rw [hx.fst_eq, hi])).2]
  rcases param_cases p with ⟨x, hx⟩ | ⟨i, b, hp, hf⟩ | ⟨i, hp, hi⟩ | hp
  · rcases param_cases q with ⟨y, hy⟩ | ⟨j, b, hq, hg⟩ | ⟨j, hq, hj⟩ | hq
    · exact .inl ⟨x, y, hx, hy⟩
    · exact .inr (.inr (.inl ⟨eq_rim_of_meeting_end hq hg hm.symm, j, b, hq, hg⟩))
    · exact (hlow hm hx j hq hj).elim
    · obtain ⟨i, hp, h⟩ := hrim hm hq
      have := hx.fract_mem hp
      rcases h with h | h <;> rw [h] at this
      exacts [absurd this.1 (lt_irrefl _), absurd this.2 (lt_irrefl _)]
  · exact .inr (.inl ⟨⟨i, b, hp, hf⟩, eq_rim_of_meeting_end hp hf hm⟩)
  · rcases param_cases q with ⟨y, hy⟩ | ⟨j, b, hq, hg⟩ | ⟨j, hq, hj⟩ | hq
    · exact (hlow hm.symm hy i hp hi).elim
    · exact .inr (.inr (.inl ⟨eq_rim_of_meeting_end hq hg hm.symm, j, b, hq, hg⟩))
    · exact .inr (.inr (.inr ⟨i, j, hp, hq, hi, hj⟩))
    · obtain ⟨_, _, h⟩ := hrim hm hq
      rcases h with h | h <;> linarith
  · obtain ⟨j, hq, h⟩ := hrim hm.symm hp
    refine .inr (.inr (.inl ⟨hp, j, ?_⟩))
    rcases h with h | h
    exacts [⟨0, hq, by simp [h]⟩, ⟨1, hq, by simp [h]⟩]

/-- What meets a parameter inside the disc is inside it too. -/
theorem IsLifted.exists_of_meeting (hx : IsLifted x p)
    (hm : (closureFamily hG).IsMeeting τ p q) : ∃ y, IsLifted y q := by
  rcases meeting_cases hm with ⟨_, y, -, hy⟩ | ⟨⟨i, b, hp, hf⟩, -⟩ | ⟨hp, -⟩ | ⟨i, _, hp, -, h, -⟩
  · exact ⟨y, hy⟩
  · have := hx.fract_mem hp
    rw [hf] at this
    fin_cases b <;> simp at this
  · simp [hx.fst_eq] at hp
  · linarith [(hx.fract_mem hp).2]

/-- The rim crosses the arcs transversally. -/
lemma cross_end_ne_zero {i : Fin T.numArcs} {b : Fin 2}
    (hp : p.1 = T.closureIndex (some (.inl i))) (hf : Int.fract p.2 = ((b : ℕ) : ℝ) / 2)
    (hq : q.1 = T.closureIndex none) (hm : (closureFamily hG).IsMeeting τ p q) :
    (closureFamily hG).cross τ p q ≠ 0 := by
  set e := (tangleBoundaryPoint (T.endpoint (i, b)) 0, tangleBoundaryPoint (T.endpoint (i, b)) 2)
  have hline : seamLine v i b (2 * (p.2 - ⌊p.2⌋)) = e := by
    rw [Int.self_sub_floor, hf, mul_div_cancel₀ _ two_ne_zero]
    simp [seamLine, e]
  have hrange : -G.closureRange < e.1 := seamLine_range (G := G) v i b 0
  have hsin : sin (π * e.2) = 0 := by
    cases h : T.endpoint (i, b) <;> simp [e, h, tangleBoundaryPoint]
  have he := hm.1
  simp only [hp, hq, Equiv.symm_apply_apply] at he
  rw [(hG.closure_eventuallyEq_seam i b τ p.2 hf).self_of_nhds.1, hline] at he
  have hrad := radial_fderiv_slabChart hrange hsin
  rw [he] at hrad
  have hne : -(π * cos (π * e.2)) / cosh (π * (e.1 + G.closureRange)) ≠ 0 :=
    div_ne_zero (neg_ne_zero.2 (mul_ne_zero pi_ne_zero fun hc => by
      simpa [hc, hsin] using sin_sq_add_cos_sq (π * e.2))) (cosh_pos _).ne'
  rw [← hrad] at hne
  have hd : HasDerivAt (fun t => G.closurePlane none (τ, t))
      (cos (2 * π * q.2) * (2 * π), -(-sin (2 * π * q.2) * (2 * π))) q.2 := by
    have hu : HasDerivAt (fun x => 2 * π * x) (2 * π) q.2 := by
      simpa using (hasDerivAt_id q.2).const_mul (2 * π)
    exact hu.sin.prodMk hu.cos.neg
  rw [CurveFamily.cross]
  simp only [hp, hq, Equiv.symm_apply_apply]
  rw [hG.partialParam_closure_seam i b τ p.2 hf, (hasDerivAt_param
    ((hG.contDiff_closure none).1.differentiable (by simp) (τ, q.2))).unique hd,
    show ((0 : ℝ), 2 * v (i, b)) = (2 * v (i, b)) • ((0 : ℝ), (1 : ℝ)) by simp, map_smul]
  simp only [closurePlane] at hne
  intro h0
  simp only [planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h0
  refine hne ((mul_eq_zero.1
    (show (4 * π * v (i, b)) * _ = 0 from ?_)).resolve_left (by simp [hG.velocity_ne, pi_ne_zero]))
  linear_combination h0

section Generic

variable (hg₀ : T.IsGenericOff (fun c t => G.curve c (0, t)) fun _ => ∅)
include hg₀

/-- A meeting is transversal unless it is inside the disc. -/
theorem lifted_or_cross_ne_zero (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hm : (closureFamily hG).IsMeeting τ p q) :
    (∃ x y, IsLifted x p ∧ IsLifted y q) ∨ (closureFamily hG).cross τ p q ≠ 0 := by
  rcases meeting_cases hm with h | ⟨⟨i, b, hp, hf⟩, hq⟩ | ⟨hp, i, b, hq, hf⟩ |
    ⟨i, j, hp, hq, hi, hj⟩
  · exact .inl h
  · exact .inr (cross_end_ne_zero hp hf hq hm)
  · refine .inr fun h => cross_end_ne_zero hq hf hp hm.symm ?_
    rw [CurveFamily.cross_swap, h, neg_zero]
  refine .inr ?_
  have he := hm.1
  have hne := CurveFamily.height_ne_of_isMeeting hτ hm
  simp only [hp, hq, Equiv.symm_apply_apply] at he hne
  rcases closure_meet he with ⟨_, _, ⟨h, -⟩, -⟩ | ⟨_, _, -, -, -, -, hpl, z₁, z₂⟩
  · linarith
  rw [z₁, z₂, Ne, neg_inj] at hne
  have hs : ∀ {t : ℝ}, 1 / 2 < Int.fract t → 2 - 2 * Int.fract t ∈ Icc (0 : ℝ) 1 := fun {t} h =>
    ⟨by linarith [Int.fract_lt_one t], by linarith⟩
  have hc := hg₀.transverse (.inl i, 2 - 2 * Int.fract p.2) (.inl j, 2 - 2 * Int.fract q.2)
    (hs hi) (hs hj) (fun h => h.1.elim) hpl fun h => hne (by rw [h])
  rw [← partialParam_plane, ← partialParam_plane] at hc
  obtain ⟨k, hk, hJ⟩ := planeCross_fderiv_slabChart
    (p := reflectFace (G.plane (.inl i) (0, 2 - 2 * Int.fract p.2)))
    (G.neg_closureRange_lt ⟨le_rfl, zero_le_one⟩ _ (T.Icc_subset_paramSet (.inl i) (hs hi)))
  rw [CurveFamily.cross]
  simp only [hp, hq, Equiv.symm_apply_apply]
  rw [(G.partialParam_closure_lower i τ p.2 hi).1, (G.partialParam_closure_lower j τ q.2 hj).1,
    ← hpl, hJ]
  refine mul_ne_zero hk.ne' fun h => hc ?_
  simp only [planeCross, reflectFace_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h ⊢
  linarith

/-- Over one point there are two parameters only, unless it is inside the disc. -/
theorem lifted_or_sameParam (hτ : τ ∈ Icc (0 : ℝ) 1) (hq : (closureFamily hG).IsMeeting τ p q)
    (hr : (closureFamily hG).IsMeeting τ p r) :
    (∃ x y z, IsLifted x p ∧ IsLifted y q ∧ IsLifted z r) ∨ SameParam q r := by
  by_cases hs : SameParam q r
  · exact .inr hs
  refine .inl ?_
  have hqr : (closureFamily hG).IsMeeting τ q r := ⟨hq.1.symm.trans hr.1, hs⟩
  rcases meeting_cases hq with ⟨x, y, hx, hy⟩ | ⟨⟨i, b, hp, hf⟩, hq'⟩ | ⟨hp, i, b, hq', hf⟩ |
    ⟨i, j, hp, hq', hi, hj⟩
  · obtain ⟨z, hz⟩ := hx.exists_of_meeting hr
    exact ⟨x, y, z, hx, hy, hz⟩
  · have hr' := eq_rim_of_meeting_end hp hf hr
    rcases meeting_cases hqr with ⟨_, _, h, -⟩ | ⟨⟨_, _, h, -⟩, -⟩ | ⟨-, _, _, h, -⟩ |
      ⟨_, _, h, -⟩
    · simp [h.fst_eq] at hq'
    all_goals simp_all
  · have hr' := eq_rim_of_meeting_end hq' hf hqr
    rcases meeting_cases hr with ⟨_, _, h, -⟩ | ⟨⟨_, _, h, -⟩, -⟩ | ⟨-, _, _, h, -⟩ |
      ⟨_, _, h, -⟩
    · simp [h.fst_eq] at hp
    all_goals simp_all
  · obtain ⟨l, hr', hl⟩ : ∃ l, r.1 = T.closureIndex (some (.inl l)) ∧ 1 / 2 < Int.fract r.2 := by
      rcases meeting_cases hr with ⟨_, _, h, -⟩ | ⟨⟨_, b, -, h⟩, -⟩ | ⟨h, -⟩ |
        ⟨_, l, -, h, -, h'⟩
      · linarith [(h.fract_mem hp).2]
      · fin_cases b <;> simp [h] at hi; linarith
      · simp [hp] at h
      · exact ⟨l, h, h'⟩
    have e₁ := hq.1
    have e₂ := hr.1
    have n₁ := CurveFamily.height_ne_of_isMeeting hτ hq
    have n₂ := CurveFamily.height_ne_of_isMeeting hτ hr
    have n₃ := CurveFamily.height_ne_of_isMeeting hτ hqr
    simp only [hp, hq', hr', Equiv.symm_apply_apply] at e₁ e₂ n₁ n₂ n₃
    rcases closure_meet e₁ with ⟨_, _, ⟨h, -⟩, -⟩ | ⟨_, _, -, -, -, -, p₁, z₁, z₂⟩
    · linarith
    rcases closure_meet e₂ with ⟨_, _, ⟨h, -⟩, -⟩ | ⟨_, _, -, -, -, -, p₂, -, z₃⟩
    · linarith
    rw [z₁, z₂, Ne, neg_inj] at n₁
    rw [z₁, z₃, Ne, neg_inj] at n₂
    rw [z₂, z₃, Ne, neg_inj] at n₃
    have hI : ∀ {t : ℝ}, 1 / 2 < Int.fract t → 2 - 2 * Int.fract t ∈ Icc (0 : ℝ) 1 :=
      fun {t} h => ⟨by linarith [Int.fract_lt_one t], by linarith⟩
    rcases hg₀.double (.inl i, _) (.inl j, _) (.inl l, _) (hI hi) (hI hj) (hI hl)
      (fun h => h.1.elim) p₁ p₂ with h | h | h
    exacts [absurd (by rw [h]) n₁, absurd (by rw [h]) n₂, absurd (by rw [h]) n₃]

/-- The projection is immersed where that of the motion is. -/
theorem exists_lifted_of_partialParam_eq_zero
    (h0 : partialParam ((closureFamily hG).plane p.1) (τ, p.2) = 0) :
    ∃ x, IsLifted x p ∧ partialParam (G.plane x.1) (squeezeTime τ, x.2) = 0 := by
  rcases param_cases p with ⟨x, hx⟩ | ⟨i, b, hp, hf⟩ | ⟨i, hp, hi⟩ | hp
  · rw [(hx.jet hG τ).1] at h0
    exact ⟨x, hx, (smul_eq_zero.1 (injective_fderiv_slabChart (hx.range τ)
      (h0.trans (map_zero _).symm))).resolve_left (upperSpeed_pos _).ne'⟩
  all_goals exfalso; simp only [hp, Equiv.symm_apply_apply] at h0
  · rw [hG.partialParam_closure_seam i b τ p.2 hf] at h0
    have := injective_fderiv_slabChart (p := (tangleBoundaryPoint (T.endpoint (i, b)) 0,
      tangleBoundaryPoint (T.endpoint (i, b)) 2)) (seamLine_range (G := G) v i b 0)
      (h0.trans (map_zero _).symm)
    simp [hG.velocity_ne] at this
  · have hs : 2 - 2 * Int.fract p.2 ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [Int.fract_lt_one p.2], by linarith⟩
    rw [(G.partialParam_closure_lower i τ p.2 hi).1] at h0
    have := injective_fderiv_slabChart
      (p := reflectFace (G.plane (.inl i) (0, 2 - 2 * Int.fract p.2)))
      (G.neg_closureRange_lt ⟨le_rfl, zero_le_one⟩ (.inl i) hs) (h0.trans (map_zero _).symm)
    refine hg₀.immersed (.inl i) _ hs (notMem_empty _) ?_
    rw [← partialParam_plane]
    simp [Prod.ext_iff] at this
    exact Prod.ext this.1 this.2
  · rcases hG.immersed_closure none τ p.2 with h | h
    · exact h h0
    · exact h (by simp [show G.closureHeight none = fun _ => G.closureRange from rfl, partialParam])

variable {k : ℕ} {W : T.Component → Set ℝ}

/-- Off the lifts of the exceptional parameters every meeting is transversal. -/
lemma mem_of_cross_eq_zero (hW : T.IsGenericOff (fun c t => G.curve c (squeezeTime τ, t)) W)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hm : (closureFamily hG).IsMeeting τ p q)
    (h0 : (closureFamily hG).cross τ p q = 0) :
    ∃ x y, IsLifted x p ∧ IsLifted y q ∧ x.2 ∈ W x.1 ∧ y.2 ∈ W y.1 := by
  obtain ⟨x, y, hx, hy⟩ := (lifted_or_cross_ne_zero hg₀ hτ hm).resolve_right (not_not.2 h0)
  have he := (hx.plane_eq_iff hG hy τ).1 hm.1
  refine ⟨x, y, hx, hy, ?_⟩
  by_contra hn
  refine hW.transverse x y hx.2.1 hy.2.1 hn he
    (fun h => hm.2 ((hx.sameParam_iff hG τ hy).2 h)) ?_
  obtain ⟨k, hk, hc⟩ := hx.cross_eq hG hy he
  rw [← partialParam_plane, ← partialParam_plane]
  exact (mul_eq_zero.1 (hc ▸ h0)).resolve_left hk.ne'

/-- Three parameters over one point come from exceptional ones. -/
lemma mem_of_not_sameParam (hW : T.IsGenericOff (fun c t => G.curve c (squeezeTime τ, t)) W)
    (hτ : τ ∈ Icc (0 : ℝ) 1) (hq : (closureFamily hG).IsMeeting τ p q)
    (hr : (closureFamily hG).IsMeeting τ p r) (hs : ¬ SameParam q r) :
    ∃ x y z, IsLifted x p ∧ IsLifted y q ∧ IsLifted z r ∧
      x.2 ∈ W x.1 ∧ y.2 ∈ W y.1 ∧ z.2 ∈ W z.1 := by
  obtain ⟨x, y, z, hx, hy, hz⟩ := (lifted_or_sameParam hg₀ hτ hq hr).resolve_right hs
  refine ⟨x, y, z, hx, hy, hz, ?_⟩
  by_contra hn
  rcases hW.double x y z hx.2.1 hy.2.1 hz.2.1 hn ((hx.plane_eq_iff hG hy τ).1 hq.1)
    ((hx.plane_eq_iff hG hz τ).1 hr.1) with h | h | h
  exacts [hq.2 ((hx.sameParam_iff hG τ hy).2 h), hr.2 ((hx.sameParam_iff hG τ hz).2 h),
    hs ((hy.sameParam_iff hG τ hz).2 h)]

/-- Where the projection is not immersed the parameter comes from an exceptional one. -/
lemma mem_of_partialParam_eq_zero
    (hW : T.IsGenericOff (fun c t => G.curve c (squeezeTime τ, t)) W)
    (h0 : partialParam ((closureFamily hG).plane p.1) (τ, p.2) = 0) :
    ∃ x, IsLifted x p ∧ x.2 ∈ W x.1 := by
  obtain ⟨x, hx, h⟩ := exists_lifted_of_partialParam_eq_zero hg₀ h0
  refine ⟨x, hx, ?_⟩
  by_contra hn
  exact hW.immersed x.1 x.2 hx.2.1 hn (by rw [← partialParam_plane]; exact h)

/-- The closed-up link is generic where the motion is. -/
theorem isGeneric_closureFamily_link (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hg : (G.member (squeezeTime_mem τ)).IsGeneric) : ((closureFamily hG).link hτ).IsGeneric := by
  have hW := (G.isGeneric_member_iff _).1 hg
  refine CurveFamily.isGeneric_link_of_hasNoTriple hτ (fun j t h0 => ?_) (fun p q hm h0 => ?_)
    fun p q r hq hr => ?_
  · obtain ⟨x, -, h⟩ := mem_of_partialParam_eq_zero hg₀ (p := (j, t)) hW h0
    exact h
  · obtain ⟨x, y, -, -, h, -⟩ := mem_of_cross_eq_zero hg₀ hW hτ hm h0
    exact h
  · by_contra hs
    obtain ⟨x, y, z, -, -, -, h, -⟩ := mem_of_not_sameParam hg₀ hW hτ hq hr hs
    exact h

variable {a b : T.Component × ℝ}

omit hg₀ in
include hG in
/-- An exceptional parameter of an event is shown at the lift of one of its parameters. -/
lemma IsLifted.sameParam_of_mem_eventSet {l : Fin k → T.Component × ℝ}
    (hl : G.IsEventAt (squeezeTime τ) l) (hy : IsLifted y p)
    (h : y.2 ∈ G.eventSet (squeezeTime τ) l y.1) :
    ∃ j, SameParam (T.liftParam T.closureIndex (l j)) p := by
  obtain ⟨-, j, hj⟩ := h
  exact ⟨j, ((isLifted_liftParam (hl.mem j) (hl.arc_mem j)).sameParam_iff hG τ hy).2 hj.symm⟩

omit hg₀ in
include hG in
/-- The lifts of the parameters of an event meet each other. -/
lemma isMeeting_liftParam {l : Fin k → T.Component × ℝ}
    (hl : G.IsEventAt (squeezeTime τ) l) {j j' : Fin k} (hj : j ≠ j') :
    (closureFamily hG).IsMeeting τ (T.liftParam T.closureIndex (l j))
      (T.liftParam T.closureIndex (l j')) := by
  have h := isLifted_liftParam (hl.mem j) (hl.arc_mem j)
  have h' := isLifted_liftParam (hl.mem j') (hl.arc_mem j')
  exact ⟨(h.plane_eq_iff hG h' τ).2 (hl.meets j j'),
    fun hs => hj (hl.injective j j' ((h.sameParam_iff hG τ h').1 hs))⟩

omit hg₀ in
include hG in
/-- What meets the lift of a parameter of an event is the lift of another. -/
lemma exists_liftParam_of_meeting {l : Fin k → T.Component × ℝ}
    (hl : G.IsEventAt (squeezeTime τ) l) {j : Fin k}
    (hm : (closureFamily hG).IsMeeting τ (T.liftParam T.closureIndex (l j)) q) :
    ∃ j', j' ≠ j ∧ SameParam (T.liftParam T.closureIndex (l j')) q := by
  have h := isLifted_liftParam (hl.mem j) (hl.arc_mem j)
  obtain ⟨y, hy⟩ := h.exists_of_meeting hm
  obtain ⟨j', hj'⟩ := hy.sameParam_of_mem_eventSet (hG := hG) hl (hl.mem_eventSet j y.1 y.2 hy.2.1
    ((h.plane_eq_iff hG hy τ).1 hm.1).symm)
  exact ⟨j', fun e => hm.2 (e ▸ hj'), hj'⟩

/-- A cusp of the motion is a cusp of the closed-up link. -/
theorem IsCuspAt.closure (hx : G.IsCuspAt (squeezeTime τ) a) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    (closureFamily hG).IsCuspAt τ (T.liftParam T.closureIndex a) := by
  have hI := Ioo_subset_Icc_self hτ
  have ha : IsLifted a (T.liftParam T.closureIndex a) :=
    isLifted_liftParam (hx.event.mem 0) (hx.event.arc_mem 0)
  have hW := hx.event.genericOff
  obtain ⟨k, hk, hJ⟩ := planeCross_fderiv_slabChart (ha.range (G := G) τ)
  obtain ⟨h₁, -, h₂, h₃⟩ := ha.jet hG τ
  obtain ⟨ht, h₃⟩ := h₃ hx.eq_zero
  rw [hx.eq_zero, smul_zero, map_zero] at h₁
  rw [hx.eq_zero, smul_zero, map_zero, add_zero] at h₂
  have hlift : ∀ {p y}, IsLifted y p → y.2 ∈ G.eventSet (squeezeTime τ) ![a] y.1 →
      SameParam (T.liftParam T.closureIndex a) p := fun hy h => by
    obtain ⟨j, hj⟩ := hy.sameParam_of_mem_eventSet (hG := hG) hx.event h
    fin_cases j
    exact hj
  refine ⟨h₁, fun p h0 => ?_, ?_, ?_, fun q hm => ?_, fun p q hm h0 => ?_, fun p q r hq hr => ?_⟩
  · obtain ⟨y, hy, h⟩ := mem_of_partialParam_eq_zero hg₀ hW h0
    exact hlift hy h
  · rw [h₂, h₃, hJ]
    refine mul_ne_zero hk.ne' fun h => hx.third_ne ?_
    simp only [planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h ⊢
    exact (mul_eq_zero.1 (show (upperSpeed a.1 ^ 2 * upperSpeed a.1 ^ 3) * _ = 0 by
      linear_combination h)).resolve_left (by simp [(upperSpeed_pos a.1).ne'])
  · rw [h₂, ht, hJ]
    refine mul_ne_zero hk.ne' fun h => hx.speed_ne ?_
    simp only [planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h ⊢
    exact (mul_eq_zero.1 (show (upperSpeed a.1 ^ 2 * (upperSpeed a.1 * deriv squeezeTime τ)) * _ = 0
      by linear_combination h)).resolve_left
      (by simp [(upperSpeed_pos a.1).ne', (deriv_squeezeTime_pos hτ).ne'])
  · obtain ⟨j, hj, -⟩ := exists_liftParam_of_meeting hx.event (j := 0) hm
    exact hj (Subsingleton.elim _ _)
  · obtain ⟨y, z, hy, hz, hyW, hzW⟩ := mem_of_cross_eq_zero hg₀ hW hI hm h0
    exact hm.2 ((hlift hy hyW).symm.trans (hlift hz hzW))
  · by_contra hs
    obtain ⟨-, y, z, -, hy, hz, -, hyW, hzW⟩ := mem_of_not_sameParam hg₀ hW hI hq hr hs
    exact hs ((hlift hy hyW).symm.trans (hlift hz hzW))

/-- A tangency of the motion is a tangency of the closed-up link. -/
theorem IsTangencyAt.closure (hx : G.IsTangencyAt (squeezeTime τ) a b) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    (closureFamily hG).IsTangencyAt τ (T.liftParam T.closureIndex a)
      (T.liftParam T.closureIndex b) := by
  have hI := Ioo_subset_Icc_self hτ
  have ha : IsLifted a (T.liftParam T.closureIndex a) :=
    isLifted_liftParam (hx.event.mem 0) (hx.event.arc_mem 0)
  have hb : IsLifted b (T.liftParam T.closureIndex b) :=
    isLifted_liftParam (hx.event.mem 1) (hx.event.arc_mem 1)
  have hW := hx.event.genericOff
  have hab : G.plane a.1 (squeezeTime τ, a.2) = G.plane b.1 (squeezeTime τ, b.2) :=
    hx.event.meets 0 1
  have hrange := hb.range (G := G) τ
  obtain ⟨k, hk, hJ⟩ := planeCross_fderiv_slabChart hrange
  obtain ⟨a₁, at', a₂, -⟩ := ha.jet hG τ
  obtain ⟨b₁, bt, b₂, -⟩ := hb.jet hG τ
  rw [hab] at a₁ at' a₂
  have hlift : ∀ {p y}, IsLifted y p → y.2 ∈ G.eventSet (squeezeTime τ) ![a, b] y.1 →
      SameParam (T.liftParam T.closureIndex a) p ∨ SameParam (T.liftParam T.closureIndex b) p :=
        fun hy h => by
    obtain ⟨j, hj⟩ := hy.sameParam_of_mem_eventSet (hG := hG) hx.event h
    fin_cases j
    exacts [.inl hj, .inr hj]
  obtain ⟨c₀, hc₀, hcurv⟩ := hx.curvature_ne
  have hua := upperSpeed_pos a.1
  have hub := upperSpeed_pos b.1
  have hmeet : (closureFamily hG).IsMeeting τ (T.liftParam T.closureIndex a)
      (T.liftParam T.closureIndex b) :=
    isMeeting_liftParam (hG := hG) hx.event (j := 0) (j' := 1) (by simp)
  refine ⟨fun i t h0 => ?_, hmeet, ?_,
    fun p q hm h0 => ?_, fun c hc => ?_, ?_, fun p q r hq hr => ?_⟩
  · obtain ⟨y, hy, h⟩ := exists_lifted_of_partialParam_eq_zero hg₀ (p := (i, t)) h0
    have hyW : y.2 ∈ G.eventSet (squeezeTime τ) ![a, b] y.1 := by
      by_contra hn
      exact hW.immersed y.1 y.2 hy.2.1 hn (by rw [← partialParam_plane]; exact h)
    rcases hlift hy hyW with h' | h' <;>
      rw [CurveFamily.partialParam_eq_of_sameParam (F := closureFamily hG) h'] at h0
    · rw [a₁] at h0
      exact hx.left_ne ((smul_eq_zero.1 (injective_fderiv_slabChart hrange
        (h0.trans (map_zero _).symm))).resolve_left hua.ne')
    · rw [b₁] at h0
      exact hx.right_ne ((smul_eq_zero.1 (injective_fderiv_slabChart hrange
        (h0.trans (map_zero _).symm))).resolve_left hub.ne')
  · rw [CurveFamily.cross, a₁, b₁, hJ, hc₀]
    simp [planeCross]
    right
    ring
  · obtain ⟨y, z, hy, hz, hyW, hzW⟩ := mem_of_cross_eq_zero hg₀ hW hI hm h0
    rcases hlift hy hyW with h | h <;> rcases hlift hz hzW with h' | h'
    exacts [absurd (h.symm.trans h') hm.2, .inl ⟨h, h'⟩, .inr ⟨h, h'⟩,
      absurd (h.symm.trans h') hm.2]
  · rw [a₁, b₁, ← map_smul] at hc
    have hv := injective_fderiv_slabChart hrange hc
    set B := fderiv ℝ (fderiv ℝ (slabChart G.closureRange))
      (G.plane b.1 (squeezeTime τ, b.2))
    have hB : ∀ w, B (c • w) (c • w) = c ^ 2 • B w w := fun w => by
      simp [smul_smul, sq]
    rw [a₂, b₂, b₁, hv, hB, smul_add, add_sub_add_right_eq_sub, ← map_smul, ← map_sub, hJ]
    have hc₁ : upperSpeed a.1 * c₀ = c * upperSpeed b.1 := by
      rw [hc₀, smul_smul, smul_smul] at hv
      exact smul_left_injective ℝ hx.right_ne hv
    refine mul_ne_zero hk.ne' fun h => hcurv ?_
    simp only [planeCross, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      smul_eq_mul] at h ⊢
    refine (mul_eq_zero.1 (show upperSpeed b.1 * upperSpeed a.1 ^ 2 * _ = 0 from ?_)).resolve_left
      (by simp [hua.ne', hub.ne'])
    linear_combination h - upperSpeed b.1 * (c * upperSpeed b.1 + upperSpeed a.1 * c₀) *
      ((partialParam (G.plane b.1) (squeezeTime τ, b.2)).1 *
          (partialParam (partialParam (G.plane b.1)) (squeezeTime τ, b.2)).2 -
        (partialParam (G.plane b.1) (squeezeTime τ, b.2)).2 *
          (partialParam (partialParam (G.plane b.1)) (squeezeTime τ, b.2)).1) * hc₁
  · rw [b₁, at', bt, ← map_sub, hJ]
    refine mul_ne_zero hk.ne' fun h => hx.speed_ne ?_
    simp only [planeCross, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      smul_eq_mul] at h ⊢
    exact (mul_eq_zero.1 (show upperSpeed b.1 * deriv squeezeTime τ * _ = 0 by
      linear_combination h)).resolve_left (by simp [hub.ne', (deriv_squeezeTime_pos hτ).ne'])
  · by_contra hs
    obtain ⟨w, y, z, hw, hy, hz, hwW, hyW, hzW⟩ := mem_of_not_sameParam hg₀ hW hI hq hr hs
    rcases hlift hw hwW with h | h <;> rcases hlift hy hyW with h' | h' <;>
      rcases hlift hz hzW with h'' | h''
    all_goals first
      | exact hq.2 (h.symm.trans h')
      | exact hr.2 (h.symm.trans h'')
      | exact hs (h'.symm.trans h'')

/-- A triple point of the motion is a triple point of the closed-up link. -/
theorem IsTripleAt.closure {a : Fin 3 → T.Component × ℝ} (hx : G.IsTripleAt (squeezeTime τ) a)
    (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    (closureFamily hG).IsTripleAt τ (T.liftParam T.closureIndex (a 0))
      (T.liftParam T.closureIndex (a 1))
      (T.liftParam T.closureIndex (a 2)) := by
  have hI := Ioo_subset_Icc_self hτ
  have ha : ∀ j, IsLifted (a j) (T.liftParam T.closureIndex (a j)) := fun j =>
    isLifted_liftParam (hx.event.mem j) (hx.event.arc_mem j)
  have hW := hx.event.genericOff
  have hcross : ∀ i j, i ≠ j →
      (closureFamily hG).cross τ (T.liftParam T.closureIndex (a i))
        (T.liftParam T.closureIndex (a j)) ≠ 0 := fun i j hij => by
    obtain ⟨k, hk, hc⟩ := (ha i).cross_eq hG (ha j) (hx.event.meets i j)
    rw [hc]
    exact mul_ne_zero hk.ne' (hx.cross_ne i j hij)
  have hlt : ∀ i j, i < j → (closureFamily hG).height (T.liftParam T.closureIndex (a j)).1
      (τ, (T.liftParam T.closureIndex (a j)).2) <
        (closureFamily hG).height (T.liftParam T.closureIndex (a i)).1
          (τ, (T.liftParam T.closureIndex (a i)).2) :=
    fun i j hij => by
      rw [((ha i).plane_eq hG τ).2, ((ha j).plane_eq hG τ).2]
      linarith [hx.over i j hij]
  refine ⟨fun i t h0 => ?_, fun p q hm h0 => ?_, isMeeting_liftParam hx.event (by decide),
    isMeeting_liftParam hx.event (by decide), isMeeting_liftParam hx.event (by decide),
    hlt 0 1 (by decide), hlt 1 2 (by decide), fun p q r hq hr hs => ?_, fun q hm => ?_, ?_⟩
  · obtain ⟨y, hy, hyW⟩ := mem_of_partialParam_eq_zero hg₀ (p := (i, t)) hW h0
    obtain ⟨j, hj⟩ := hy.sameParam_of_mem_eventSet (hG := hG) hx.event hyW
    refine hcross j (j + 1) (by fin_cases j <;> decide) ?_
    rw [CurveFamily.cross, ← CurveFamily.partialParam_eq_of_sameParam hj, h0]
    simp [planeCross]
  · obtain ⟨y, z, hy, hz, hyW, hzW⟩ := mem_of_cross_eq_zero hg₀ hW hI hm h0
    obtain ⟨i, hi⟩ := hy.sameParam_of_mem_eventSet (hG := hG) hx.event hyW
    obtain ⟨j, hj⟩ := hz.sameParam_of_mem_eventSet (hG := hG) hx.event hzW
    rw [CurveFamily.cross_eq_of_sameParam hi hj] at h0
    exact hcross i j (fun e => hm.2 (hi.symm.trans (e ▸ hj))) h0
  · obtain ⟨w, -, -, hw, -, -, hwW, -⟩ := mem_of_not_sameParam hg₀ hW hI hq hr hs
    obtain ⟨j, hj⟩ := hw.sameParam_of_mem_eventSet (hG := hG) hx.event hwW
    fin_cases j
    exacts [.inl hj, .inr (.inl hj), .inr (.inr hj)]
  · obtain ⟨j, hj, h⟩ := exists_liftParam_of_meeting hx.event (j := 0) hm
    fin_cases j
    exacts [absurd rfl hj, .inl h, .inr h]
  · rintro ⟨α, β, γ, h₁, h₂⟩
    set r := deriv squeezeTime τ
    have hr : r ≠ 0 := (deriv_squeezeTime_pos hτ).ne'
    have key : ∀ j (δ : ℝ),
        partialTime ((closureFamily hG).plane (T.liftParam T.closureIndex (a 0)).1)
            (τ, (T.liftParam T.closureIndex (a 0)).2) +
          α • partialParam ((closureFamily hG).plane (T.liftParam T.closureIndex (a 0)).1)
            (τ, (T.liftParam T.closureIndex (a 0)).2) =
        partialTime ((closureFamily hG).plane (T.liftParam T.closureIndex (a j)).1)
            (τ, (T.liftParam T.closureIndex (a j)).2) +
          δ • partialParam ((closureFamily hG).plane (T.liftParam T.closureIndex (a j)).1)
            (τ, (T.liftParam T.closureIndex (a j)).2) →
        partialTime (G.plane (a j).1) (squeezeTime τ, (a j).2) + (δ * upperSpeed (a j).1 / r) •
            partialParam (G.plane (a j).1) (squeezeTime τ, (a j).2) =
          partialTime (G.plane (a 0).1) (squeezeTime τ, (a 0).2) + (α * upperSpeed (a 0).1 / r) •
            partialParam (G.plane (a 0).1) (squeezeTime τ, (a 0).2) := by
      intro j δ h
      rw [((ha 0).jet hG τ).1, ((ha 0).jet hG τ).2.1, ((ha j).jet hG τ).1, ((ha j).jet hG τ).2.1,
        hx.event.meets j 0, ← map_smul, ← map_smul, ← map_add, ← map_add] at h
      have h := injective_fderiv_slabChart ((ha 0).range τ) h
      rw [← smul_right_inj hr, smul_add, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hr,
        mul_div_cancel₀ _ hr, mul_smul, mul_smul]
      exact h.symm
    refine hx.speed_ne ⟨![α * upperSpeed (a 0).1 / r, β * upperSpeed (a 1).1 / r,
      γ * upperSpeed (a 2).1 / r], fun j => ?_⟩
    fin_cases j
    exacts [rfl, key 1 β h₁, key 2 γ h₂]

end Generic

end Motion

end Canon.Tangle
