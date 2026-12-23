import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Marks
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Steps
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Family
import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode

/-!
# Times without events

Near a time at which the projection is in general position the code does not change. The general
tools for the times with an event are here as well.
-/

noncomputable section

open Set Filter Topology

namespace Canon

/-- A number that is not a translate by an integer of `t` keeps, with all numbers near it, away
from a short window round `t` and its translates. -/
lemma exists_forall_notMem_window {t a : ℝ} (h : ¬ ∃ k : ℤ, a = t + k) :
    ∃ δ > 0, ∀ ε ≤ δ, ∀ᶠ b : ℝ in 𝓝 a, ∀ k : ℤ, b + k ∉ Icc (t - ε) (t + ε) := by
  set m := ⌊a - t⌋
  have hm : (m : ℝ) < a - t := (Int.floor_le _).lt_of_ne fun e => h ⟨m, by linarith⟩
  have hm' : a - t < m + 1 := Int.lt_floor_add_one _
  refine ⟨min (a - t - m) (m + 1 - (a - t)) / 2,
    div_pos (lt_min (by linarith) (by linarith)) two_pos, fun ε hε => ?_⟩
  have h₁ := min_le_left (a - t - m) (m + 1 - (a - t))
  have h₂ := min_le_right (a - t - m) (m + 1 - (a - t))
  have hlo : t + m + ε < a := by linarith
  have hhi : a < t + m + 1 - ε := by linarith
  filter_upwards [Ioo_mem_nhds hlo hhi] with b hb k hk
  rcases le_or_gt 0 (k + m) with hkm | hkm
  · have : (0 : ℝ) ≤ k + m := by exact_mod_cast hkm
    linarith [hb.1, hk.2]
  · have : (k : ℝ) + m ≤ -1 := by exact_mod_cast (by omega : k + m ≤ -1)
    linarith [hb.2, hk.1]

/-- Parameters in a window shorter than a turn agree up to whole turns only if they are equal. -/
lemma eq_of_sameParam_of_mem_window {n : ℕ} {i i' : Fin n} {l r s t : ℝ}
    (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) (hlr : r < l + 1) (h : SameParam (i, s) (i', t)) :
    s = t := by
  obtain ⟨-, k, hk⟩ := h
  simp only at hk
  have h₁ : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hs.2, ht.1]
  have h₂ : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hs.1, ht.2]
  rw [Int.cast_lt] at h₁ h₂
  obtain rfl : k = 0 := by omega
  simpa using hk.symm

/-- Numbers of the sign of one number have the same sign. -/
lemma pos_iff_pos_of_mul_pos {u v w : ℝ} (h₁ : 0 < u * w) (h₂ : 0 < v * w) : 0 < u ↔ 0 < v :=
  ⟨fun h => pos_of_mul_pos_left h₂ (pos_of_mul_pos_right h₁ h.le).le,
    fun h => pos_of_mul_pos_left h₁ (pos_of_mul_pos_right h₂ h.le).le⟩

namespace CurveFamily

variable {F : CurveFamily}

/-- The code is that of one of the links of the family. -/
def IsCode {κ : Type*} (F : CurveFamily) (μ : Fin F.numComponents × ℝ → κ) (X : MarkedCode κ) :
    Prop :=
  ∃ τ, ∃ hτ : τ ∈ Icc (0 : ℝ) 1, X.IsProjectionOf (F.link hτ) μ

lemma IsCode.isPlanar {κ : Type*} {μ : Fin F.numComponents × ℝ → κ} {X : MarkedCode κ}
    (hX : F.IsCode μ X) : X.diagram.IsPlanar :=
  let ⟨_, _, h⟩ := hX
  h.1.isPlanar

/-- A marking of the parameters for the crossings of all times: it is the same a whole turn
later and does not change near the lower branch of a meeting. -/
structure IsMarking {κ : Type*} (F : CurveFamily) (μ : Fin F.numComponents × ℝ → κ) : Prop where
  invariant : ∀ p q, SameParam p q → μ p = μ q
  eventually_eq : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p q, F.IsMeeting τ p q →
    F.height q.1 (τ, q.2) < F.height p.1 (τ, p.2) → ∀ᶠ t in 𝓝 q.2, μ (q.1, t) = μ q

lemma isMarking_const {κ : Type*} (k : κ) : F.IsMarking fun _ => k :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ => Eventually.of_forall fun _ => rfl⟩

/-- At most two parameters lie over each point at time `τ`. -/
def HasNoTriple (F : CurveFamily) (τ : ℝ) : Prop :=
  ∀ p q r, F.IsMeeting τ p q → F.IsMeeting τ p r → SameParam q r

lemma IsMeeting.symm {τ : ℝ} {p q : Fin F.numComponents × ℝ} (h : F.IsMeeting τ p q) :
    F.IsMeeting τ q p :=
  ⟨h.1.symm, fun h' => h.2 h'.symm⟩

lemma IsMeeting.congr {τ : ℝ} {p p' q q' : Fin F.numComponents × ℝ} (h : F.IsMeeting τ p q)
    (hp : SameParam p p') (hq : SameParam q q') : F.IsMeeting τ p' q' :=
  ⟨(plane_eq_of_sameParam hp τ).trans (h.1.trans (plane_eq_of_sameParam hq τ).symm),
    fun h' => h.2 (hp.trans (h'.trans hq.symm))⟩

lemma cross_eq_of_sameParam {p p' q q' : Fin F.numComponents × ℝ} (hp : SameParam p p')
    (hq : SameParam q q') (τ : ℝ) : F.cross τ p' q' = F.cross τ p q := by
  rw [cross, cross, partialParam_eq_of_sameParam hp, partialParam_eq_of_sameParam hq]

lemma cross_swap (τ : ℝ) (p q : Fin F.numComponents × ℝ) : F.cross τ q p = -F.cross τ p q := by
  simp only [cross, Link.planeCross]
  ring

variable {C : Type*} {τ : ℝ}

/-- Parameters that meet, one higher, list the crossings if every meeting is among them. -/
theorem isCrossingList (hτ : τ ∈ Icc (0 : ℝ) 1) {Q : C × Bool → Fin F.numComponents × ℝ}
    (hmeet : ∀ c, F.plane (Q (c, true)).1 (τ, (Q (c, true)).2) =
      F.plane (Q (c, false)).1 (τ, (Q (c, false)).2))
    (hlt : ∀ c, F.height (Q (c, false)).1 (τ, (Q (c, false)).2) <
      F.height (Q (c, true)).1 (τ, (Q (c, true)).2))
    (hinj : ∀ x y, SameParam (Q x) (Q y) → x = y)
    (hcov : ∀ p q, F.IsMeeting τ p q → F.height q.1 (τ, q.2) < F.height p.1 (τ, p.2) →
      ∃ c, SameParam (Q (c, true)) p ∧ SameParam (Q (c, false)) q) :
    (F.link hτ).IsCrossingList Q where
  shadow_eq c := (link_shadow_eq_iff hτ _ _).2 (hmeet c)
  height_lt c := (link_height_lt_iff hτ _ _).2 (hlt c)
  eq_of_sameParam := hinj
  exists_of_meet p q h hz := by
    have hz' := (link_height_lt_iff hτ q p).1 hz
    exact hcov p q ⟨(link_shadow_eq_iff hτ p q).1 h,
      fun hs => hz'.ne (height_eq_of_sameParam hs τ)⟩ hz'

/-- A link whose projection is immersed and whose listed crossings are transversal is in general
position. -/
theorem isGeneric_link (hτ : τ ∈ Icc (0 : ℝ) 1) {Q : C × Bool → Fin F.numComponents × ℝ}
    (hQ : (F.link hτ).IsCrossingList Q) (himm : ∀ i t, partialParam (F.plane i) (τ, t) ≠ 0)
    (hcr : ∀ c, F.cross τ (Q (c, true)) (Q (c, false)) ≠ 0) : (F.link hτ).IsGeneric :=
  hQ.isGeneric (fun i t => (deriv_link_shadow hτ i t).symm ▸ himm i t)
    fun c => by rw [deriv_link_shadow, deriv_link_shadow]; exact hcr c

/-- The sign of a listed crossing is the sign of the cross product of the velocities. -/
lemma planeCross_link (hτ : τ ∈ Icc (0 : ℝ) 1) (p q : Fin F.numComponents × ℝ) :
    Link.planeCross (deriv ((F.link hτ).shadow p.1) p.2) (deriv ((F.link hτ).shadow q.1) q.2) =
      F.cross τ p q := by
  rw [deriv_link_shadow, deriv_link_shadow]
  rfl

/-- The meetings at a time of general position are transversal. -/
lemma cross_ne_zero_of_isGeneric {τ : ℝ} {hτ : τ ∈ Icc (0 : ℝ) 1} (h : (F.link hτ).IsGeneric)
    (p q : Fin F.numComponents × ℝ) (hm : F.IsMeeting τ p q) : F.cross τ p q ≠ 0 := by
  have hI : ∀ t : ℝ, Int.fract t ∈ Ico (0 : ℝ) 1 := fun t =>
    ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  have hp : SameParam (p.1, Int.fract p.2) p := (F.link hτ).sameParam_fract' p
  have hq : SameParam (q.1, Int.fract q.2) q := (F.link hτ).sameParam_fract' q
  have h' := hm.congr hp.symm hq.symm
  rw [cross_eq_of_sameParam hp hq τ, ← planeCross_link hτ]
  exact h.transverse (p.1, Int.fract p.2) (q.1, Int.fract q.2) (hI _) (hI _)
    (fun e => h'.2 (e ▸ ⟨rfl, 0, by simp⟩)) ((link_shadow_eq_iff hτ _ _).2 h'.1)

variable {τ₀ : ℝ}

/-- The transversal meetings at one time are finitely many, if the other meetings are isolated. -/
theorem exists_transversal_list (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1)
    (hlocal : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      F.plane i (τ₀, s) = F.plane j (τ₀, t) →
      (SameParam (i, s) (j, t) ∧ partialParam (F.plane i) (τ₀, s) ≠ 0) ∨
      F.cross τ₀ (i, s) (j, t) ≠ 0 ∨
      ∀ᶠ w : ℝ × ℝ in 𝓝 (s, t), F.IsMeeting τ₀ (i, w.1) (j, w.2) →
        F.cross τ₀ (i, w.1) (j, w.2) = 0) :
    ∃ (C : Type) (_ : Fintype C) (P₀ : C × Bool → Fin F.numComponents × ℝ),
      (∀ x, (P₀ x).2 ∈ Ico (0 : ℝ) 1) ∧
      (∀ c, F.plane (P₀ (c, true)).1 (τ₀, (P₀ (c, true)).2) =
        F.plane (P₀ (c, false)).1 (τ₀, (P₀ (c, false)).2)) ∧
      (∀ c, F.height (P₀ (c, false)).1 (τ₀, (P₀ (c, false)).2) <
        F.height (P₀ (c, true)).1 (τ₀, (P₀ (c, true)).2)) ∧
      (∀ c, F.cross τ₀ (P₀ (c, true)) (P₀ (c, false)) ≠ 0) ∧
      (∀ p q, F.IsMeeting τ₀ p q → F.cross τ₀ p q ≠ 0 →
        ∃ c b, SameParam (P₀ (c, b)) p ∧ SameParam (P₀ (c, !b)) q) ∧
      ∀ c d, P₀ (c, true) = P₀ (d, true) → P₀ (c, false) = P₀ (d, false) → c = d := by
  classical
  let M : Fin F.numComponents → Fin F.numComponents → Set (ℝ × ℝ) := fun i j =>
    {w | w.1 ∈ Ico (0 : ℝ) 1 ∧ w.2 ∈ Ico (0 : ℝ) 1 ∧ F.IsMeeting τ₀ (i, w.1) (j, w.2) ∧
      F.cross τ₀ (i, w.1) (j, w.2) ≠ 0}
  have hM : ∀ i j, (M i j).Finite := by
    intro i j
    have hfin := (isCompact_Icc.prod isCompact_Icc).induction_on
      (p := fun K : Set (ℝ × ℝ) => (K ∩ M i j).Finite) (by simp)
      (fun K K' hKK' h => h.subset (inter_subset_inter_left _ hKK'))
      (fun K K' h h' => by rw [union_inter_distrib_right]; exact h.union h')
      (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) fun x hx => ?_
    · exact hfin.subset fun y hy => ⟨⟨Ico_subset_Icc_self hy.1, Ico_subset_Icc_self hy.2.1⟩, hy⟩
    suffices hev : ∀ᶠ w in 𝓝 x, w ∈ M i j → w = x by
      exact ⟨_, mem_nhdsWithin_of_mem_nhds hev,
        (finite_singleton x).subset fun w hw => hw.1 hw.2⟩
    by_cases heq : F.plane i (τ₀, x.1) = F.plane j (τ₀, x.2)
    · have hmk : Tendsto (fun w : ℝ × ℝ => (τ₀, w)) (𝓝 x) (𝓝 (τ₀, x)) :=
        (Continuous.prodMk_right τ₀).tendsto x
      rcases hlocal i j x.1 hx.1 x.2 hx.2 heq with ⟨⟨hij, k, hk⟩, hne⟩ | hne | hev
      · simp only at hij hk
        subst hij
        have hev := eventually_eq_of_plane_eq i x.1 k hne
        rw [← hk] at hev
        filter_upwards [hmk.eventually hev] with w hw hm
        exact absurd ⟨rfl, k, hw hm.2.2.1.1⟩ hm.2.2.1.2
      · obtain ⟨S, T, hS, hT, -, -, -, huniq⟩ := exists_meeting_continuation
          (F.contDiff_plane i) (F.contDiff_plane j) heq hne
        filter_upwards [hmk.eventually huniq] with w hw hm
        obtain ⟨e₁, e₂⟩ := hw hm.2.2.1.1
        exact Prod.ext (e₁.trans hS) (e₂.trans hT)
      · filter_upwards [hev] with w hw hm
        exact absurd (hw hm.2.2.1) hm.2.2.2
    · have hc : Continuous fun w : ℝ × ℝ => F.plane i (τ₀, w.1) - F.plane j (τ₀, w.2) := by
        have := (F.contDiff_plane i).continuous
        have := (F.contDiff_plane j).continuous
        fun_prop
      filter_upwards [hc.continuousAt.eventually_ne (sub_ne_zero.2 heq)] with w hw hm
      exact absurd (sub_eq_zero.2 hm.2.2.1.1) hw
  let C := Σ i, Σ j, {w : M i j // F.height j (τ₀, w.1.2) < F.height i (τ₀, w.1.1)}
  have : ∀ i j, Finite (M i j) := fun i j => (hM i j).to_subtype
  have : Finite C := inferInstance
  refine ⟨C, Fintype.ofFinite C, fun x => if x.2 then (x.1.1, x.1.2.2.1.1.1)
    else (x.1.2.1, x.1.2.2.1.1.2), ?_, fun c => c.2.2.1.2.2.2.1.1, fun c => c.2.2.2,
    fun c => c.2.2.1.2.2.2.2, fun p q hm hne => ?_, ?_⟩
  · rintro ⟨c, _ | _⟩
    exacts [c.2.2.1.2.2.1, c.2.2.1.2.1]
  · have hs : ∀ r : Fin F.numComponents × ℝ, SameParam (r.1, Int.fract r.2) r := fun r =>
      ⟨rfl, ⌊r.2⌋, (Int.fract_add_floor r.2).symm⟩
    have hI : ∀ t : ℝ, Int.fract t ∈ Ico (0 : ℝ) 1 := fun t =>
      ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
    have hm' := hm.congr (hs p).symm (hs q).symm
    rw [← cross_eq_of_sameParam (hs p).symm (hs q).symm] at hne
    rcases lt_or_gt_of_ne (height_ne_of_isMeeting hτ₀ hm') with hz | hz
    · refine ⟨⟨q.1, p.1, ⟨(Int.fract q.2, Int.fract p.2), hI _, hI _, hm'.symm, ?_⟩, hz⟩, false,
        hs p, hs q⟩
      rw [cross_swap]
      exact neg_ne_zero.2 hne
    · exact ⟨⟨p.1, q.1, ⟨(Int.fract p.2, Int.fract q.2), hI _, hI _, hm', hne⟩, hz⟩, true,
        hs p, hs q⟩
  · rintro ⟨i, j, ⟨⟨⟨s, t⟩, hw⟩, hz⟩⟩ ⟨i', j', ⟨⟨⟨s', t'⟩, hw'⟩, hz'⟩⟩ h₁ h₂
    simp only [if_true, Prod.mk.injEq] at h₁
    simp only [Bool.false_eq_true, if_false, Prod.mk.injEq] at h₂
    obtain ⟨rfl, rfl⟩ := h₁
    obtain ⟨rfl, rfl⟩ := h₂
    rfl

/-- Distinct followed parameters without a common value at `τ₀` have differences that are not
integers there. -/
lemma not_exists_int_of_injective {Q : C × Bool → Fin F.numComponents × ℝ}
    (hinj : ∀ x y, SameParam (Q x) (Q y) → x = y) {x y : C × Bool} (hc : (Q x).1 = (Q y).1)
    (hne : x ≠ y) : ¬ ∃ k : ℤ, (Q y).2 - (Q x).2 = k := fun ⟨k, hk⟩ =>
  hne (hinj x y ⟨hc, k, by linarith⟩)

/-- A list of meetings names each parameter once, if the partner of each of its parameters is
determined. -/
lemma eq_of_sameParam_of_partner {Q : C × Bool → Fin F.numComponents × ℝ}
    (hu : ∀ c b d b', SameParam (Q (c, b)) (Q (d, b')) → SameParam (Q (c, !b)) (Q (d, !b')))
    (hlt : ∀ c, F.height (Q (c, false)).1 (τ, (Q (c, false)).2) <
      F.height (Q (c, true)).1 (τ, (Q (c, true)).2))
    (hmem : ∀ x, (Q x).2 ∈ Ico (0 : ℝ) 1)
    (hpair : ∀ c d, Q (c, true) = Q (d, true) → Q (c, false) = Q (d, false) → c = d) :
    ∀ x y, SameParam (Q x) (Q y) → x = y := by
  have heq : ∀ x y, SameParam (Q x) (Q y) → Q x = Q y := by
    intro x y h
    obtain ⟨h₁, k, hk⟩ := h
    refine Prod.ext h₁ ?_
    rw [← Int.fract_eq_self.2 (hmem x), ← Int.fract_eq_self.2 (hmem y), hk, Int.fract_add_intCast]
  rintro ⟨c, b⟩ ⟨d, b'⟩ h
  have hoth := heq _ _ (hu c b d b' h)
  have h' := heq _ _ h
  cases b <;> cases b' <;> simp only [Bool.not_false, Bool.not_true] at hoth
  · exact Prod.ext (hpair c d hoth h') rfl
  · have := hlt c
    rw [h', hoth] at this
    exact absurd this (lt_asymm (hlt d))
  · have := hlt c
    rw [h', hoth] at this
    exact absurd this (lt_asymm (hlt d))
  · exact Prod.ext (hpair c d h' hoth) rfl

/-- Two parameters of one point and their branches: if no three branches share a point, a list of
meetings names each parameter once. -/
lemma eq_of_sameParam_of_hasNoTriple (h₃ : F.HasNoTriple τ)
    {Q : C × Bool → Fin F.numComponents × ℝ}
    (hmeet : ∀ c, F.plane (Q (c, true)).1 (τ, (Q (c, true)).2) =
      F.plane (Q (c, false)).1 (τ, (Q (c, false)).2))
    (hlt : ∀ c, F.height (Q (c, false)).1 (τ, (Q (c, false)).2) <
      F.height (Q (c, true)).1 (τ, (Q (c, true)).2))
    (hmem : ∀ x, (Q x).2 ∈ Ico (0 : ℝ) 1)
    (hpair : ∀ c d, Q (c, true) = Q (d, true) → Q (c, false) = Q (d, false) → c = d) :
    ∀ x y, SameParam (Q x) (Q y) → x = y := by
  have hm : ∀ c b, F.IsMeeting τ (Q (c, b)) (Q (c, !b)) := by
    intro c b
    have h₀ : F.IsMeeting τ (Q (c, true)) (Q (c, false)) :=
      ⟨hmeet c, fun h => (hlt c).ne (height_eq_of_sameParam h τ)⟩
    cases b
    exacts [h₀.symm, h₀]
  exact eq_of_sameParam_of_partner (fun c b d b' h =>
    h₃ _ _ _ (hm c b) ((hm d b').congr h.symm ⟨rfl, 0, by simp⟩)) hlt hmem hpair

variable {P : ℝ → C × Bool → Fin F.numComponents × ℝ}

/-- Followed parameters that differ at `τ₀` differ at times that keep their differences off the
integers. -/
lemma IsTracking.eq_of_sameParam (h : F.IsTracking τ₀ P)
    (hinj : ∀ x y, SameParam (P τ₀ x) (P τ₀ y) → x = y)
    (hfl : ∀ x y, (¬ ∃ k : ℤ, (P τ₀ y).2 - (P τ₀ x).2 = k) →
      (¬ ∃ k : ℤ, (P τ y).2 - (P τ x).2 = k) ∧
        ⌊(P τ y).2 - (P τ x).2⌋ = ⌊(P τ₀ y).2 - (P τ₀ x).2⌋)
    (x y : C × Bool) (hs : SameParam (P τ x) (P τ y)) : x = y := by
  obtain ⟨h₁, k, hk⟩ := hs
  by_contra hne
  rw [h.comp, h.comp τ y] at h₁
  exact (hfl x y (not_exists_int_of_injective hinj h₁ hne)).1 ⟨k, by linarith⟩

/-- Two such times give the same whole parts to the differences of followed parameters. -/
lemma IsTracking.floor_eq (h : F.IsTracking τ₀ P)
    (hinj : ∀ x y, SameParam (P τ₀ x) (P τ₀ y) → x = y) {σ : ℝ}
    (hfl : ∀ x y, (¬ ∃ k : ℤ, (P τ₀ y).2 - (P τ₀ x).2 = k) →
      (¬ ∃ k : ℤ, (P τ y).2 - (P τ x).2 = k) ∧
        ⌊(P τ y).2 - (P τ x).2⌋ = ⌊(P τ₀ y).2 - (P τ₀ x).2⌋)
    (hfl' : ∀ x y, (¬ ∃ k : ℤ, (P τ₀ y).2 - (P τ₀ x).2 = k) →
      (¬ ∃ k : ℤ, (P σ y).2 - (P σ x).2 = k) ∧
        ⌊(P σ y).2 - (P σ x).2⌋ = ⌊(P τ₀ y).2 - (P τ₀ x).2⌋)
    {x y : C × Bool} (hc : (P τ x).1 = (P τ y).1) (hne : x ≠ y) :
    ⌊(P τ y).2 - (P τ x).2⌋ = ⌊(P σ y).2 - (P σ x).2⌋ := by
  rw [h.comp, h.comp τ y] at hc
  have hn := not_exists_int_of_injective hinj hc hne
  rw [(hfl x y hn).2, (hfl' x y hn).2]

/-- A followed crossing keeps its mark. -/
lemma IsTracking.eventually_mark_eq {κ : Type*} {μ : Fin F.numComponents × ℝ → κ}
    (h : F.IsTracking τ₀ P) (hμ : F.IsMarking μ) (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) [Finite C] :
    ∀ᶠ τ in 𝓝 τ₀, ∀ c, μ (P τ (c, false)) = μ (P τ₀ (c, false)) := by
  refine eventually_all.2 fun c => ?_
  have hm : F.IsMeeting τ₀ (P τ₀ (c, true)) (P τ₀ (c, false)) :=
    ⟨(h.meet c).self_of_nhds, fun e => (h.height_lt c).ne (height_eq_of_sameParam e τ₀)⟩
  filter_upwards [(h.differentiableAt (c, false)).continuousAt.eventually
    (hμ.eventually_eq τ₀ hτ₀ _ _ hm (h.height_lt c))] with τ hτ
  rw [← hτ, show (P τ (c, false)) = ((P τ₀ (c, false)).1, (P τ (c, false)).2) from
    Prod.ext (h.comp τ _) rfl]

/-- Near a time of general position nothing happens. -/
theorem isJoinedAt_of_isGeneric {κ : Type*} {μ : Fin F.numComponents × ℝ → κ} {free : κ}
    (hμ : F.IsMarking μ) (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) (hgen : (F.link hτ₀).IsGeneric) :
    F.IsJoinedAt μ free τ₀ := by
  obtain ⟨C, _, P₀, hP₀⟩ := hgen.exists_finite_crossingList
  have hm : ∀ c, F.plane (P₀ (c, true)).1 (τ₀, (P₀ (c, true)).2) =
      F.plane (P₀ (c, false)).1 (τ₀, (P₀ (c, false)).2) := fun c =>
    (link_shadow_eq_iff hτ₀ _ _).1 (hP₀.shadow_eq c)
  have hz : ∀ c, F.height (P₀ (c, false)).1 (τ₀, (P₀ (c, false)).2) <
      F.height (P₀ (c, true)).1 (τ₀, (P₀ (c, true)).2) := fun c =>
    (link_height_lt_iff hτ₀ _ _).1 (hP₀.height_lt c)
  have himm : ∀ i t, partialParam (F.plane i) (τ₀, t) ≠ 0 := fun i t => by
    rw [← deriv_link_shadow hτ₀]
    exact hgen.immersed i t
  have htr : ∀ p q, F.IsMeeting τ₀ p q → F.cross τ₀ p q ≠ 0 := fun p q h => by
    have hI : ∀ t : ℝ, Int.fract t ∈ Ico (0 : ℝ) 1 := fun t =>
      ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
    have hp : SameParam (p.1, Int.fract p.2) p := (F.link hτ₀).sameParam_fract' p
    have hq : SameParam (q.1, Int.fract q.2) q := (F.link hτ₀).sameParam_fract' q
    have h' := h.congr hp.symm hq.symm
    rw [cross_eq_of_sameParam hp hq τ₀, ← planeCross_link hτ₀]
    exact hgen.transverse (p.1, Int.fract p.2) (q.1, Int.fract q.2) (hI _) (hI _)
      (fun e => h'.2 (e ▸ ⟨rfl, 0, by simp⟩)) ((link_shadow_eq_iff hτ₀ _ _).2 h'.1)
  obtain ⟨P, hP, htrack⟩ := F.exists_isTracking τ₀ P₀ hm hz fun c =>
    htr _ _ ⟨hm c, fun h => (hz c).ne (height_eq_of_sameParam h τ₀)⟩
  have hcov := htrack.eventually_covered (fun _ _ _ => False) (fun _ _ _ _ _ _ _ h => h)
    fun i j s _ t _ heq => by
      by_cases hs : SameParam (i, s) (j, t)
      · exact Or.inl ⟨hs, himm i s⟩
      · refine Or.inr (Or.inl ?_)
        rcases lt_or_gt_of_ne (height_ne_of_isMeeting hτ₀ ⟨heq, hs⟩) with h | h
        · obtain ⟨c, h₁, h₂⟩ := hP₀.exists_of_meet (j, t) (i, s)
            ((link_shadow_eq_iff hτ₀ (j, t) (i, s)).2 heq.symm)
            ((link_height_lt_iff hτ₀ (i, s) (j, t)).2 h)
          exact ⟨c, false, hP ▸ h₂, hP ▸ h₁⟩
        · obtain ⟨c, h₁, h₂⟩ := hP₀.exists_of_meet (i, s) (j, t)
            ((link_shadow_eq_iff hτ₀ (i, s) (j, t)).2 heq)
            ((link_height_lt_iff hτ₀ (j, t) (i, s)).2 h)
          exact ⟨c, true, hP ▸ h₁, hP ▸ h₂⟩
  have himm' := eventually_immersed (F := F) (τ₀ := τ₀) (Q := fun _ => True) fun i t _ =>
    ((contDiff_partialParam (F.contDiff_plane i)).continuous.continuousAt.eventually_ne
      (himm i t)).mono fun z hz _ => hz
  refine ⟨_, (htrack.eventually_crossing).and ((htrack.eventually_floor_eq).and
    (hcov.and (himm'.and (htrack.eventually_mark_eq hμ hτ₀)))), ?_⟩
  have hlist : ∀ τ, (∀ x y, (¬ ∃ k : ℤ, (P τ₀ y).2 - (P τ₀ x).2 = k) →
      (¬ ∃ k : ℤ, (P τ y).2 - (P τ x).2 = k) ∧
        ⌊(P τ y).2 - (P τ x).2⌋ = ⌊(P τ₀ y).2 - (P τ₀ x).2⌋) →
      ∀ x y, SameParam (P τ x) (P τ y) → x = y := by
    intro τ hfl x y ⟨h₁, k, hk⟩
    by_contra hne
    rw [htrack.comp, htrack.comp τ y, hP] at h₁
    exact (hfl x y (hP ▸ not_exists_int_of_injective hP₀.eq_of_sameParam h₁ hne)).1
      ⟨k, by linarith⟩
  refine ⟨?_, ?_⟩
  · rintro τ ⟨hcr, hfl, hco, hi, -⟩ hτ -
    exact isGeneric_link hτ (isCrossingList hτ (fun c => (hcr c).1) (fun c => (hcr c).2.1)
      (hlist τ hfl) fun p q h hz => (hco p q h hz).resolve_right id) (hi trivial)
      fun c => left_ne_zero_of_mul (hcr c).2.2.ne'
  · rintro τ ⟨hcr, hfl, hco, -, hmk⟩ τ' ⟨hcr', hfl', hco', -, hmk'⟩ hτ hτ' hg hg'
    refine .rel _ _ ⟨hτ, hτ', hg, hg', Or.inl ⟨C, P τ, P τ',
      isCrossingList hτ (fun c => (hcr c).1) (fun c => (hcr c).2.1)
        (hlist τ hfl) fun p q h hz => (hco p q h hz).resolve_right id,
      isCrossingList hτ' (fun c => (hcr' c).1) (fun c => (hcr' c).2.1)
        (hlist τ' hfl') fun p q h hz => (hco' p q h hz).resolve_right id,
      ⟨fun x => by simp only [id_eq, htrack.comp τ, htrack.comp τ'],
        fun c => pos_iff_pos_of_mul_pos (hcr c).2.2 (hcr' c).2.2,
        fun c => (hmk' c).trans (hmk c).symm, fun x y hc hne => ?_⟩⟩⟩
    rw [htrack.comp, htrack.comp τ y, hP] at hc
    have hn : ¬ ∃ k : ℤ, (P τ₀ y).2 - (P τ₀ x).2 = k :=
      hP ▸ not_exists_int_of_injective hP₀.eq_of_sameParam hc hne
    rw [id_eq, id_eq, (hfl x y hn).2, (hfl' x y hn).2]

end CurveFamily

end Canon
