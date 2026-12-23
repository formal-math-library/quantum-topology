/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Insertion
import Canon.Lemmas.Supplements.GraphHQFT.Identity.CollarEnd
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Splice
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Heights

/-!
# Coupons inserted near the free ends of arcs

An arc of a ribbon graph ends on the boundary.  Near this end a coupon of any width is inserted, so
that a short arc is left between it and the boundary.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.Bead`: a place for such a coupon.
* `FurtherTheory.GraphHQFT.RibbonGraph.Bead.graph`: the graph with the coupon.
* `FurtherTheory.GraphHQFT.RibbonGraph.Bead.insertion`: it has the coupon inserted.
-/

open Set RibbonGraphB
open FurtherTheorems.GraphHQFT (inward inward_inward inward_mem inward_level contDiff_inward
  hasDerivAt_inward lift IsHeight isThick_withHeight withHeight wideBox)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box portPlace)
open RibbonGraph (level_mem)

variable {W : HQFT.Cobordism.{0} 2}

/-- An embedded box with other heights is one, if at each end the heights are the same or do not
reach this end. -/
theorem IsThick.comp_lift {F F' : Set Bool} {f : ℝ × ℝ × ℝ → W.W} (hf : IsThick W F f) {τ : ℝ → ℝ}
    (hτ : ContDiff ℝ ∞ τ) (hd : ∀ t, 0 < deriv τ t)
    (h : ∀ i, (i ∉ F' ∧ 0 < inward i (τ (level i))) ∨ ((i ∈ F ↔ i ∈ F') ∧ τ (level i) = level i)) :
    IsThick W F' (f ∘ lift τ) := by
  have hm : StrictMono τ := strictMono_of_deriv_pos hd
  have hc : ∀ i, Continuous fun t => inward i (τ t) := fun i =>
    (contDiff_inward i).continuous.comp hτ.continuous
  have hη : ∀ i, 0 < inward i (τ (level i)) →
      ∃ η > 0, ∀ t ∈ Ioo (-η) (1 + η), 0 < inward i (τ t) := fun i hi => by
    obtain ⟨η, hη, H⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const (hc i)) (level i) hi
    refine ⟨η, hη, fun t ht => ?_⟩
    rcases lt_or_ge |t - level i| η with h₁ | h₁
    · exact H (by rwa [Metric.mem_ball, Real.dist_eq])
    refine lt_of_lt_of_le hi ?_
    cases i
    · rw [level_false, sub_zero] at h₁
      have h₂ : 0 ≤ t := not_lt.1 fun h => (abs_lt.2 ⟨ht.1, h.trans hη⟩).not_ge h₁
      exact hm.monotone h₂
    · rw [level_true] at h₁
      have h₂ : t ≤ 1 := not_lt.1 fun h =>
        (abs_lt.2 ⟨by linarith, by linarith [ht.2]⟩ : |t - 1| < η).not_ge h₁
      exact sub_le_sub_left (hm.monotone h₂) 1
  obtain ⟨η, hη₀, H⟩ : ∃ η > 0, ∀ i, 0 < inward i (τ (level i)) →
      ∀ t ∈ Ioo (-η) (1 + η), 0 < inward i (τ t) := by
    have : ∀ i, ∃ η > 0, 0 < inward i (τ (level i)) → ∀ t ∈ Ioo (-η) (1 + η), 0 < inward i (τ t) :=
      fun i => by
        by_cases hi : 0 < inward i (τ (level i))
        · obtain ⟨η, h₀, h₁⟩ := hη i hi
          exact ⟨η, h₀, fun _ => h₁⟩
        · exact ⟨1, one_pos, fun h => (hi h).elim⟩
    choose η h₀ h₁ using this
    refine ⟨min (η false) (η true), lt_min (h₀ _) (h₀ _), fun i hi t ht => h₁ i hi t ?_⟩
    have h₂ : min (η false) (η true) ≤ η i := by cases i; exacts [min_le_left _ _, min_le_right _ _]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hD : ∀ p : ℝ × ℝ × ℝ, HasFDerivAt (fun p : ℝ × ℝ × ℝ => τ p.2.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv τ p.2.1)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p := fun p =>
    ((hτ.differentiable (by simp) p.2.1).hasDerivAt.hasFDerivAt).comp p
      (hasFDerivAt_fst.comp p hasFDerivAt_snd)
  refine isThick_withHeight hf hη₀ (h := fun p => τ p.2.1) ⟨by fun_prop, fun p _ => ?_⟩ fun i =>
    (h i).imp (fun h => ⟨h.1, fun p hp => H i h.2 _ hp.2.1⟩) fun h => ⟨h.1, fun _ _ => h.2⟩
  rw [(hD p).fderiv]
  simpa using hd p.2.1

/-- Heights that are counted from the end `e`. -/
def fromTip (e : Bool) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  inward e (g (inward e t))

theorem contDiff_fromTip (e : Bool) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fromTip e g) :=
  (contDiff_inward e).comp (hg.comp (contDiff_inward e))

theorem deriv_fromTip_pos (e : Bool) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hd : ∀ t, 0 < deriv g t)
    (t : ℝ) : 0 < deriv (fromTip e g) t := by
  have h := (hasDerivAt_inward e (g (inward e t))).comp t
    (((hg.differentiable (by simp) _).hasDerivAt).comp t (hasDerivAt_inward e t))
  rw [show deriv (fromTip e g) t = _ from h.deriv]
  have := hd (inward e t)
  cases e <;> simpa using this

theorem fromTip_mem {e : Bool} {g : ℝ → ℝ} (hg : MapsTo g (Icc 0 1) (Icc 0 1)) :
    MapsTo (fromTip e g) (Icc 0 1) (Icc 0 1) := fun _ ht => inward_mem (hg (inward_mem ht))

/-- The numbers up to `n`, with `none` for `n`. -/
def lastEquiv (n : ℕ) : Option (Fin n) ≃ Fin (n + 1) where
  toFun o := o.elim (Fin.last n) Fin.castSucc
  invFun := Fin.lastCases none some
  left_inv o := by cases o <;> simp
  right_inv c := by induction c using Fin.lastCases <;> simp

namespace RibbonGraph

variable (Γ : RibbonGraph W)

/-- A place for a coupon near the free end `e` of the arc `r`.  The piece of the arc between the
end and the coupon is on its bottom base, or on its top base if `u` is `true`. -/
structure Bead (r : Fin Γ.arcs) (e u : Bool) where
  free : ∀ c top, (r, e) ∉ Γ.legs c top
  /-- The coupon. -/
  coupon : ℝ × ℝ × ℝ → W.W
  isThick : IsThick W ∅ coupon
  /-- The heights of the piece between the end and the coupon, counted from the end. -/
  near : ℝ → ℝ
  contDiff_near : ContDiff ℝ ∞ near
  deriv_near_pos : ∀ t, 0 < deriv near t
  near_zero : near 0 = 0
  /-- The heights of the other piece, counted from the end. -/
  far : ℝ → ℝ
  contDiff_far : ContDiff ℝ ∞ far
  deriv_far_pos : ∀ t, 0 < deriv far t
  far_eq : ∀ t ≥ 1 / 2, far t = t
  /-- The heights of the middle line of the coupon, counted from the end. -/
  middle : ℝ → ℝ
  continuous_middle : Continuous middle
  middle_near : middle (level u) = near 1
  middle_far : middle (level !u) = far 0
  middle_mem : ∀ t ∈ Icc (0 : ℝ) 1, middle t ∈ Icc (near 1) (far 0)
  near_lt_far : near 1 < far 0
  coupon_middle : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
    coupon (1 / 2, t, z) = Γ.arc r (1 / 2, inward e (middle t), z)
  near_joint : ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, |t| < δ →
    Γ.arc r (s, fromTip e near (level (!e) + t), z) = coupon (joint 1 0 (!e) u s t z)
  far_joint : ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, |t| < δ →
    Γ.arc r (s, fromTip e far (level e + t), z) = coupon (joint 1 0 e (!u) s t z)
  coupon_disjoint : ∀ c, Disjoint (coupon '' box) (Γ.coupon c '' box)
  /-- The coupon meets the arcs only between the pieces. -/
  eq_of_arc_eq : ∀ r', ∀ p ∈ box, ∀ q ∈ box, Γ.arc r' p = coupon q →
    r' = r ∧ inward e p.2.1 ∈ Icc (near 1) (far 0)

namespace Bead

variable {Γ} {r : Fin Γ.arcs} {e u : Bool} (B : Γ.Bead r e u)

/-- The arc of the old graph on which an arc of the new graph runs. -/
def old (r : Fin Γ.arcs) : Fin (Γ.arcs + 1) → Fin Γ.arcs :=
  Fin.lastCases r id

/-- The heights of an arc of the new graph on the arc of the old graph. -/
def height : Fin (Γ.arcs + 1) → ℝ → ℝ :=
  Fin.lastCases (fromTip e B.near) (Function.update (fun _ => id) r (fromTip e B.far))

/-- The ends of arcs on the bases of the coupons of the new graph. -/
def legs (_ : Γ.Bead r e u) : Fin (Γ.coupons + 1) → Bool → List (Fin (Γ.arcs + 1) × Bool) :=
  Fin.lastCases (fun top => [if top = u then (Fin.last _, !e) else (r.castSucc, e)])
    fun c top => (Γ.legs c top).map (Prod.map Fin.castSucc id)

theorem old_last : old r (Fin.last _) = r :=
  Fin.lastCases_last

theorem old_castSucc (r' : Fin Γ.arcs) : old r r'.castSucc = r' :=
  Fin.lastCases_castSucc _

theorem legs_last (top : Bool) :
    B.legs (Fin.last _) top = [if top = u then (Fin.last _, !e) else (r.castSucc, e)] :=
  congrFun (Fin.lastCases_last (motive := fun _ => Bool → List (Fin (Γ.arcs + 1) × Bool))) top

theorem legs_castSucc (c : Fin Γ.coupons) (top : Bool) :
    B.legs c.castSucc top = (Γ.legs c top).map (Prod.map Fin.castSucc id) :=
  congrFun (Fin.lastCases_castSucc (motive := fun _ => Bool → List (Fin (Γ.arcs + 1) × Bool)) c) top

theorem height_last : B.height (Fin.last _) = fromTip e B.near :=
  Fin.lastCases_last

theorem height_self : B.height r.castSucc = fromTip e B.far :=
  (Fin.lastCases_castSucc _).trans (Function.update_self _ _ _)

theorem height_of_ne {r' : Fin Γ.arcs} (h : r' ≠ r) : B.height r'.castSucc = id :=
  (Fin.lastCases_castSucc _).trans (Function.update_of_ne h _ _)

theorem mem_legs_last {a : Fin (Γ.arcs + 1)} {e' top : Bool} : (a, e') ∈ B.legs (Fin.last _) top ↔
    (top = u ∧ a = Fin.last _ ∧ e' = !e) ∨ (top = !u ∧ a = r.castSucc ∧ e' = e) := by
  rw [legs_last, List.mem_singleton]
  cases top <;> cases u <;> simp

theorem last_mem_legs {c : Fin (Γ.coupons + 1)} {e' top : Bool} :
    (Fin.last _, e') ∈ B.legs c top ↔ c = Fin.last _ ∧ top = u ∧ e' = !e := by
  induction c using Fin.lastCases with
  | last =>
    rw [mem_legs_last]
    simp [(Fin.castSucc_lt_last r).ne']
  | cast c =>
    rw [legs_castSucc]
    simp [(Fin.castSucc_lt_last _).ne]

theorem castSucc_mem_legs {c : Fin (Γ.coupons + 1)} {e' top : Bool} {r' : Fin Γ.arcs} :
    (r'.castSucc, e') ∈ B.legs c top ↔ (c = Fin.last _ ∧ top = !u ∧ r' = r ∧ e' = e) ∨
      ∃ c', c = Fin.castSucc c' ∧ (r', e') ∈ Γ.legs c' top := by
  induction c using Fin.lastCases with
  | last =>
    rw [mem_legs_last]
    simp [(Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne']
  | cast c =>
    rw [legs_castSucc]
    simp [(Fin.castSucc_lt_last _).ne]

theorem free_last_iff {e' : Bool} : (∀ c top, (Fin.last _, e') ∉ B.legs c top) ↔ e' = e := by
  simp only [last_mem_legs]
  constructor
  · intro h
    by_contra he
    exact h _ _ ⟨rfl, rfl, by cases e <;> cases e' <;> simp at he ⊢⟩
  · rintro rfl c top ⟨-, -, h⟩
    cases e' <;> simp at h

theorem free_castSucc_iff {r' : Fin Γ.arcs} {e' : Bool} :
    (∀ c top, (r'.castSucc, e') ∉ B.legs c top) ↔
      (∀ c top, (r', e') ∉ Γ.legs c top) ∧ (r', e') ≠ (r, e) := by
  simp only [castSucc_mem_legs]
  constructor
  · refine fun h => ⟨fun c top hc => h _ _ (.inr ⟨c, rfl, hc⟩), fun he => ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
    exact h _ _ (.inl ⟨rfl, rfl, rfl, rfl⟩)
  · rintro ⟨h, h'⟩ c top (⟨-, -, rfl, rfl⟩ | ⟨c, -, hc⟩)
    exacts [h' rfl, h _ _ hc]

theorem strictMono_near : StrictMono B.near :=
  strictMono_of_deriv_pos B.deriv_near_pos

theorem strictMono_far : StrictMono B.far :=
  strictMono_of_deriv_pos B.deriv_far_pos

theorem far_one : B.far 1 = 1 :=
  B.far_eq 1 (by norm_num)

theorem near_one_lt : B.near 1 < 1 :=
  B.near_lt_far.trans ((B.strictMono_far one_pos).trans_eq B.far_one)

theorem near_one_pos : 0 < B.near 1 :=
  B.near_zero.symm.trans_lt (B.strictMono_near one_pos)

theorem mapsTo_near : MapsTo B.near (Icc 0 1) (Icc 0 1) := fun _ ht =>
  ⟨B.near_zero.symm.trans_le (B.strictMono_near.monotone ht.1),
    (B.strictMono_near.monotone ht.2).trans B.near_one_lt.le⟩

theorem mapsTo_far : MapsTo B.far (Icc 0 1) (Icc 0 1) := fun _ ht =>
  ⟨(B.near_one_pos.trans B.near_lt_far).le.trans (B.strictMono_far.monotone ht.1),
    (B.strictMono_far.monotone ht.2).trans_eq B.far_one⟩

theorem mapsTo_height (a : Fin (Γ.arcs + 1)) : MapsTo (B.height a) (Icc 0 1) (Icc 0 1) := by
  induction a using Fin.lastCases with
  | last => exact B.height_last ▸ fromTip_mem B.mapsTo_near
  | cast r' =>
    by_cases h : r' = r
    · subst h
      exact B.height_self ▸ fromTip_mem B.mapsTo_far
    · exact B.height_of_ne h ▸ mapsTo_id _

theorem mapsTo_lift (a : Fin (Γ.arcs + 1)) : MapsTo (lift (B.height a)) box box := fun _ hp =>
  ⟨hp.1, B.mapsTo_height a hp.2.1, hp.2.2⟩

theorem isThick_arc (a : Fin (Γ.arcs + 1)) : IsThick W {e' | ∀ c top, (a, e') ∉ B.legs c top}
    (Γ.arc (old r a) ∘ lift (B.height a)) := by
  induction a using Fin.lastCases with
  | last =>
    rw [old_last, height_last]
    refine (Γ.isThick_arc r).comp_lift (contDiff_fromTip e B.contDiff_near)
      (deriv_fromTip_pos e B.contDiff_near B.deriv_near_pos) fun i => ?_
    simp only [mem_ofPred_eq, free_last_iff, fromTip]
    by_cases hi : i = e
    · subst hi
      refine .inr ⟨iff_of_true B.free rfl, ?_⟩
      rw [inward_level, Bool.xor_self, level_false, B.near_zero, ← level_false, inward_level,
        Bool.xor_false]
    · obtain rfl : i = !e := by cases i <;> cases e <;> simp at hi ⊢
      refine .inl ⟨hi, ?_⟩
      have := B.near_one_lt
      cases e <;> simpa [inward, level] using this
  | cast r' =>
    rw [old_castSucc]
    simp only [free_castSucc_iff]
    by_cases h : r' = r
    · subst h
      rw [height_self]
      refine (Γ.isThick_arc r').comp_lift (contDiff_fromTip e B.contDiff_far)
        (deriv_fromTip_pos e B.contDiff_far B.deriv_far_pos) fun i => ?_
      simp only [mem_ofPred_eq, fromTip, ne_eq, Prod.mk.injEq, true_and]
      by_cases hi : i = e
      · subst hi
        refine .inl ⟨fun h => h.2 rfl, ?_⟩
        rw [inward_inward, inward_level, Bool.xor_self, level_false]
        exact B.near_one_pos.trans B.near_lt_far
      · obtain rfl : i = !e := by cases i <;> cases e <;> simp at hi ⊢
        refine .inr ⟨by simp [hi], ?_⟩
        have := B.far_one
        cases e <;> simp [inward, level, this]
    · rw [B.height_of_ne h]
      have : {e' | (∀ c top, (r', e') ∉ Γ.legs c top) ∧ (r', e') ≠ (r, e)} =
          {e' | ∀ c top, (r', e') ∉ Γ.legs c top} := by
        ext e'
        simp [h]
      rw [this]
      exact Γ.isThick_arc r'

/-- The coupons of the new graph. -/
def coupons : Fin (Γ.coupons + 1) → ℝ × ℝ × ℝ → W.W :=
  Fin.lastCases B.coupon Γ.coupon

theorem coupons_last : B.coupons (Fin.last _) = B.coupon :=
  Fin.lastCases_last

theorem coupons_castSucc (c : Fin Γ.coupons) : B.coupons c.castSucc = Γ.coupon c :=
  Fin.lastCases_castSucc _

theorem height_near_end : fromTip e B.near (level e) = level e := by
  rw [fromTip, inward_level, Bool.xor_self, level_false, B.near_zero, ← level_false, inward_level,
    Bool.xor_false]

/-- The heights are kept near the ends of the old graph, but for the end at the new coupon. -/
theorem height_eq_of_abs {r' : Fin Γ.arcs} {e' : Bool} (h : (r', e') ≠ (r, e)) {t : ℝ}
    (ht : |t - level e'| ≤ 1 / 2) : B.height r'.castSucc t = t := by
  by_cases hr : r' = r
  · subst hr
    obtain rfl : e' = !e := by cases e <;> cases e' <;> simp at h ⊢
    rw [height_self, fromTip, B.far_eq, inward_inward]
    obtain ⟨h₁, h₂⟩ := abs_le.1 ht
    cases e
    · rw [Bool.not_false, level_true] at h₁
      show 1 / 2 ≤ t
      linarith
    · rw [Bool.not_true, level_false] at h₂
      show 1 / 2 ≤ 1 - t
      linarith
  · rw [B.height_of_ne hr, id]

theorem near_lt_height {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) :
    fromTip e B.near p ≠ fromTip e B.far q := fun h => by
  have h₁ := congrArg (inward e) h
  rw [fromTip, fromTip, inward_inward, inward_inward] at h₁
  have h₂ := B.strictMono_near.monotone (inward_mem (e := e) hp).2
  have h₃ := B.strictMono_far.monotone (inward_mem (e := e) hq).1
  linarith [B.near_lt_far]

/-- **The graph with the coupon.** -/
def graph : RibbonGraph W where
  arcs := Γ.arcs + 1
  coupons := Γ.coupons + 1
  legs := B.legs
  arc a := Γ.arc (old r a) ∘ lift (B.height a)
  coupon := B.coupons
  isThick_arc := B.isThick_arc
  isThick_coupon c := by
    induction c using Fin.lastCases with
    | last => exact B.coupons_last ▸ B.isThick
    | cast c => exact B.coupons_castSucc c ▸ Γ.isThick_coupon c
  arc_eq_coupon c top := by
    induction c using Fin.lastCases with
    | last =>
      rw [legs_last, coupons_last]
      intro i
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
      by_cases ht : top = u
      · subst ht
        obtain ⟨δ, hδ, H⟩ := B.near_joint
        refine ⟨δ, hδ, fun s hs z hz t ht => (Eq.trans ?_ (H s hs z hz t ht)).trans ?_⟩
        · simp only [if_true, List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, old_last,
            height_last, Function.comp_apply]
          rfl
        · simp
      · obtain rfl : top = !u := by cases top <;> cases u <;> simp at ht ⊢
        obtain ⟨δ, hδ, H⟩ := B.far_joint
        refine ⟨δ, hδ, fun s hs z hz t ht' => (Eq.trans ?_ (H s hs z hz t ht')).trans ?_⟩
        · simp only [if_neg ht, List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
            old_castSucc, height_self, Function.comp_apply]
          rfl
        · simp
    | cast c =>
      rw [legs_castSucc, coupons_castSucc]
      intro i
      obtain ⟨δ, hδ, H⟩ := Γ.arc_eq_coupon c top (i.cast (List.length_map _))
      set a := (Γ.legs c top).get (i.cast (List.length_map _)) with ha
      have hi : ((Γ.legs c top).map (Prod.map Fin.castSucc id)).get i = (a.1.castSucc, a.2) := by
        simp only [List.get_eq_getElem, List.getElem_map, a]
        rfl
      have hne : a ≠ (r, e) := fun h => B.free c top (h ▸ List.get_mem _ _)
      refine ⟨min δ (1 / 2), by positivity, fun s hs z hz t ht => ?_⟩
      have h := H s hs z hz t (ht.trans_le (min_le_left _ _))
      simp only [hi, List.length_map, old_castSucc, Function.comp_apply]
      refine Eq.trans (congrArg (fun t => Γ.arc a.1 (s, t, z))
        (B.height_eq_of_abs (e' := a.2) hne ?_)) h
      rw [add_sub_cancel_left]
      exact (ht.trans_le (min_le_right _ _)).le
  coupon_disjoint c c' h := by
    induction c using Fin.lastCases with
    | last =>
      induction c' using Fin.lastCases with
      | last => exact (h rfl).elim
      | cast c' =>
        rw [coupons_last, coupons_castSucc]
        exact B.coupon_disjoint c'
    | cast c =>
      induction c' using Fin.lastCases with
      | last =>
        rw [coupons_last, coupons_castSucc]
        exact (B.coupon_disjoint c).symm
      | cast c' =>
        rw [coupons_castSucc, coupons_castSucc]
        exact Γ.coupon_disjoint _ _ fun h' => h (congrArg _ h')
  arc_disjoint a b h := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h'⟩
    have hp' := B.mapsTo_lift a hp
    have hq' := B.mapsTo_lift b hq
    by_cases hab : old r a = old r b
    swap
    · exact (Γ.arc_disjoint _ _ hab).ne_of_mem (mem_image_of_mem _ hp') (mem_image_of_mem _ hq')
        h'.symm
    have h₁ : B.height a p.2.1 = B.height b q.2.1 := by
      refine congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (Γ.injOn_thick (.inl (old r a)) hp' hq' ?_)
      rw [Function.comp_apply, Function.comp_apply, ← hab] at h'
      exact h'.symm
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => exact h rfl
      | cast b =>
        rw [old_last, old_castSucc] at hab
        subst hab
        rw [height_last, height_self] at h₁
        exact B.near_lt_height hp.2.1 hq.2.1 h₁
    | cast a =>
      induction b using Fin.lastCases with
      | last =>
        rw [old_last, old_castSucc] at hab
        subst hab
        rw [height_last, height_self] at h₁
        exact B.near_lt_height hq.2.1 hp.2.1 h₁.symm
      | cast b =>
        rw [old_castSucc, old_castSucc] at hab
        exact h (congrArg _ hab)
  arc_coupon a c p hp q hq h := by
    have hp' := B.mapsTo_lift a hp
    induction c using Fin.lastCases with
    | last =>
      rw [coupons_last] at h
      obtain ⟨ha, h₁, h₂⟩ := B.eq_of_arc_eq _ _ hp' q hq h
      induction a using Fin.lastCases with
      | last =>
        refine ⟨!e, u, B.last_mem_legs.2 ⟨rfl, rfl, rfl⟩, ?_⟩
        change B.near 1 ≤ inward e (B.height _ p.2.1) at h₁
        rw [height_last, fromTip, inward_inward] at h₁
        have h₃ := le_antisymm (inward_mem (e := e) hp.2.1).2 (B.strictMono_near.le_iff_le.1 h₁)
        rw [← inward_inward e p.2.1, h₃]
        cases e <;> simp [inward, level]
      | cast a =>
        rw [old_castSucc] at ha
        subst ha
        refine ⟨e, !u, B.castSucc_mem_legs.2 (.inl ⟨rfl, rfl, rfl, rfl⟩), ?_⟩
        change inward e (B.height _ p.2.1) ≤ B.far 0 at h₂
        rw [height_self, fromTip, inward_inward] at h₂
        have h₃ := le_antisymm (B.strictMono_far.le_iff_le.1 h₂) (inward_mem (e := e) hp.2.1).1
        rw [← inward_inward e p.2.1, h₃]
        cases e <;> simp [inward, level]
    | cast c =>
      rw [coupons_castSucc] at h
      obtain ⟨e', top, hm, he⟩ := Γ.arc_coupon _ c _ hp' q hq h
      have he : B.height a p.2.1 = level e' := he
      have hr : old r a = r → e' = !e := fun hr => by
        have h₁ : e' ≠ e := fun h₁ => B.free c top (h₁ ▸ hr ▸ hm)
        cases e <;> cases e' <;> simp at h₁ ⊢
      induction a using Fin.lastCases with
      | last =>
        obtain rfl := hr old_last
        rw [height_last] at he
        have h₁ := congrArg (inward e) he
        rw [fromTip, inward_inward, inward_level, Bool.xor_not_self, level_true] at h₁
        have h₂ := B.strictMono_near.monotone (inward_mem (e := e) hp.2.1).2
        linarith [B.near_one_lt]
      | cast a =>
        rw [old_castSucc] at hm hr
        refine ⟨e', top, B.castSucc_mem_legs.2 (.inr ⟨c, rfl, hm⟩), ?_⟩
        by_cases ha : a = r
        · subst ha
          obtain rfl := hr rfl
          rw [height_self] at he
          have h₁ := congrArg (inward e) he
          rw [fromTip, inward_inward, inward_level, Bool.xor_not_self, level_true,
            ← B.far_one] at h₁
          rw [← inward_inward e p.2.1, B.strictMono_far.injective h₁]
          cases e <;> simp [inward, level]
        · rwa [B.height_of_ne ha] at he
  end_notMem a e' he := by
    induction a using Fin.lastCases with
    | last =>
      obtain rfl := B.free_last_iff.1 he
      have h : lift (B.height (Fin.last _)) (1 / 2, level e', 0) = (1 / 2, level e', 0) :=
        Prod.ext rfl (Prod.ext (B.height_last ▸ B.height_near_end) rfl)
      rw [Function.comp_apply, h, old_last]
      exact Γ.end_notMem r e' B.free
    | cast a =>
      obtain ⟨h₁, h₂⟩ := B.free_castSucc_iff.1 he
      have h : lift (B.height a.castSucc) (1 / 2, level e', 0) = (1 / 2, level e', 0) :=
        Prod.ext rfl (Prod.ext (B.height_eq_of_abs h₂ (by simp)) rfl)
      rw [Function.comp_apply, h, old_castSucc]
      exact Γ.end_notMem a e' h₁

theorem strictMono_height (a : Fin (Γ.arcs + 1)) : StrictMono (B.height a) := by
  have h : ∀ {g : ℝ → ℝ}, StrictMono g → StrictMono (fromTip e g) := fun {g} hg s t hst => by
    cases e
    · exact hg hst
    · exact sub_lt_sub_left (hg (sub_lt_sub_left hst 1)) 1
  induction a using Fin.lastCases with
  | last => exact B.height_last ▸ h B.strictMono_near
  | cast r' =>
    by_cases hr : r' = r
    · subst hr
      exact B.height_self ▸ h B.strictMono_far
    · exact B.height_of_ne hr ▸ strictMono_id

/-- A height of the old arc is one of a piece or of the middle line of the coupon. -/
theorem exists_height {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∃ t' ∈ Icc (0 : ℝ) 1, fromTip e B.near t' = t) ∨
      (∃ t' ∈ Icc (0 : ℝ) 1, fromTip e B.far t' = t) ∨
        ∃ t' ∈ Icc (0 : ℝ) 1, inward e (B.middle t') = t := by
  have hd := inward_mem (e := e) ht
  have key : ∀ {g : ℝ → ℝ}, Continuous g → inward e t ∈ Icc (g 0) (g 1) →
      ∃ t' ∈ Icc (0 : ℝ) 1, fromTip e g t' = t := fun {g} hg h => by
    obtain ⟨d, hd, h⟩ := intermediate_value_Icc zero_le_one hg.continuousOn h
    exact ⟨inward e d, inward_mem hd, by rw [fromTip, inward_inward, h, inward_inward]⟩
  rcases le_total (inward e t) (B.near 1) with h | h
  · exact .inl (key B.contDiff_near.continuous ⟨B.near_zero.trans_le hd.1, h⟩)
  rcases le_total (B.far 0) (inward e t) with h' | h'
  · exact .inr (.inl (key B.contDiff_far.continuous ⟨h', hd.2.trans_eq B.far_one.symm⟩))
  obtain ⟨t', ht', h⟩ : ∃ t' ∈ Icc (0 : ℝ) 1, B.middle t' = inward e t := by
    have h₁ := B.middle_near
    have h₂ := B.middle_far
    cases u
    · exact intermediate_value_Icc zero_le_one B.continuous_middle.continuousOn
        ⟨(h₁.trans_le h), h'.trans_eq h₂.symm⟩
    · exact intermediate_value_Icc' zero_le_one B.continuous_middle.continuousOn
        ⟨(h₁.trans_le h), h'.trans_eq h₂.symm⟩
  exact .inr (.inr ⟨t', ht', by rw [h, inward_inward]⟩)

/-- **The coupon is inserted in the arc.** -/
def insertion : Γ.Insertion B.graph where
  arc := old r
  coupon := lastEquiv _
  below := if u then (r.castSucc, e) else (Fin.last _, !e)
  above := if u then Fin.last _ else r.castSucc
  arc_eq_of_ne a ha p _ := by
    induction a using Fin.lastCases with
    | last => exact (ha (by cases u <;> simp [old])).elim
    | cast a =>
      have h : a ≠ r := fun h => ha (by cases u <;> simp [old, h])
      exact congrArg (fun g => Γ.arc (old r a.castSucc) (lift g p)) (B.height_of_ne h)
  arc_eq a := ⟨B.height a, (B.strictMono_height a).strictMonoOn _, fun p hp =>
    ⟨B.mapsTo_height a hp.2.1, 1, by norm_num,
      congrArg (Γ.arc (old r a)) (Prod.ext (by simp [lift]) rfl)⟩⟩
  coupon_eq c p _ := congrFun (B.coupons_castSucc c) p
  legs_eq c top := by
    refine Eq.trans ?_ (congrArg (List.map (Prod.map (old r) id)) (B.legs_castSucc c top)).symm
    have h : Prod.map (old r) id ∘ Prod.map Fin.castSucc (id : Bool → Bool) = id :=
      funext fun a => Prod.ext (old_castSucc a.1) rfl
    rw [List.map_map, h, List.map_id]
  legs_false := (B.legs_last false).trans (by cases u <;> rfl)
  legs_true := (B.legs_last true).trans (by
    cases u
    exacts [congrArg (fun b => [(r.castSucc, b)]) (Bool.not_not e).symm, rfl])
  arc_above := by cases u <;> simp [old]
  inserted t ht z hz := by
    refine ⟨inward e (B.middle t), inward_mem ⟨?_, ?_⟩, (congrFun B.coupons_last _).trans
      ((B.coupon_middle t ht z hz).trans ?_)⟩
    · exact B.near_one_pos.le.trans (B.middle_mem t ht).1
    · refine (B.middle_mem t ht).2.trans ?_
      exact (B.strictMono_far one_pos).le.trans_eq B.far_one
    · cases u <;> simp [old]
  arc_subset r' := by
    rintro _ ⟨⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, rfl⟩
    have key : ∀ a : Fin (Γ.arcs + 1), old r a = r' → ∀ t' ∈ Icc (0 : ℝ) 1, B.height a t' = t →
        Γ.arc r' (1 / 2, t, 0) ∈ ⋃ a, B.graph.arc a '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0}) := by
      rintro a rfl t' ht' rfl
      exact mem_iUnion.2 ⟨a, (1 / 2, t', 0), ⟨rfl, ht', rfl⟩, rfl⟩
    by_cases hr : r' = r
    · subst hr
      rcases B.exists_height ht with ⟨t', ht', h⟩ | ⟨t', ht', h⟩ | ⟨t', ht', h⟩
      · exact .inl (key (Fin.last _) old_last t' ht' (B.height_last ▸ h))
      · exact .inl (key r'.castSucc (old_castSucc _) t' ht' (B.height_self ▸ h))
      · refine .inr ⟨(1 / 2, t', 0), ⟨rfl, ht', rfl⟩, ?_⟩
        exact (congrFun B.coupons_last _).trans ((B.coupon_middle t' ht' 0 (by norm_num)).trans
          (congrArg (fun t => Γ.arc r' (1 / 2, t, 0)) h))
    · exact .inl (key r'.castSucc (old_castSucc _) t ht (by rw [B.height_of_ne hr, id]))

end Bead

end RibbonGraph

end FurtherTheory.GraphHQFT

end
