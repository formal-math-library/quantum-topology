import Canon.Topology.Knot.RibbonTangle.Core
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Ribbon tangles of bands

A ribbon tangle without annuli is given by smooth maps of the plane, one for each band, that are
straight near both levels.

## Main definitions

* `RibbonTangle.ofBands`: the ribbon tangle of these bands.

## Main results

* `RibbonTangle.injective_fderiv_of_partial`: bands are immersed where their partial derivatives are
  independent.
-/

open Set Topology
open scoped unitInterval

noncomputable section

universe w

namespace RibbonTangle

/-- A map of the plane to space is immersed where its partial derivatives are independent. -/
theorem injective_fderiv_of_partial {g : ℝ × ℝ → ℝ × ℝ × ℝ} {t s : ℝ} {a b : ℝ × ℝ × ℝ}
    (hg : DifferentiableAt ℝ g (t, s)) (ha : HasDerivAt (fun t' => g (t', s)) a t)
    (hb : HasDerivAt (fun s' => g (t, s')) b s)
    (hab : ∀ u v : ℝ, u • a + v • b = 0 → u = 0 ∧ v = 0) :
    Function.Injective (fderiv ℝ g (t, s)) := by
  have h₁ : fderiv ℝ g (t, s) (1, 0) = a :=
    (hg.hasFDerivAt.comp_hasDerivAt t (HasDerivAt.prodMk (hasDerivAt_id t)
      (hasDerivAt_const t s))).unique ha
  have h₂ : fderiv ℝ g (t, s) (0, 1) = b :=
    (hg.hasFDerivAt.comp_hasDerivAt s (HasDerivAt.prodMk (hasDerivAt_const s t)
      (hasDerivAt_id s))).unique hb
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  have e : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [e, map_add, map_smul, map_smul, h₁, h₂] at hp
  exact Prod.ext (hab _ _ hp).1 (hab _ _ hp).2

variable {Lab : Type w} {n : ℕ}

/-- The bands of smooth maps of the plane. -/
def bandMap (g : Fin n → ℝ × ℝ → ℝ × ℝ × ℝ) :
    (Fin n × I × I) ⊕ (Fin 0 × Circle × I) → ℝ × ℝ × ℝ :=
  Sum.elim (fun x => g x.1 ((x.2.1 : ℝ), (x.2.2 : ℝ))) fun x => x.1.elim0

/-- Bands of continuous maps are continuous. -/
theorem continuous_bandMap {g : Fin n → ℝ × ℝ → ℝ × ℝ × ℝ} (hg : ∀ b, Continuous (g b)) :
    Continuous (bandMap g) := by
  refine continuous_sumElim.2 ⟨continuous_prod_of_discrete_left.2 fun b => ?_,
    (IsEmbedding.of_subsingleton _).continuous⟩
  exact (hg b).comp (by fun_prop)

/-- Near both ends the bands are straight strips over the standard ends of their slots, and run at
unit speed. -/
def IsStraight {m m' : ℕ} (g : Fin n → ℝ × ℝ → ℝ × ℝ × ℝ) (slot : Fin n × Bool → Fin m ⊕ Fin m') :
    Prop :=
  ∀ (b : Fin n) (e : Bool) (t s : I), |(t : ℝ) - (if e then 1 else 0)| < 1 / 8 →
    match slot (b, e) with
    | .inl k => g b ((t : ℝ), (s : ℝ)) = ribbonEnd k (!e) |(t : ℝ) - (if e then 1 else 0)| s
    | .inr k => g b ((t : ℝ), (s : ℝ)) = ribbonEnd k e (1 - |(t : ℝ) - (if e then 1 else 0)|) s

/-- Near an end a band is at the distance of its parameter from one of the levels, and elsewhere it
is far from both. -/
theorem height_cases {m m' : ℕ} {g : Fin n → ℝ × ℝ → ℝ × ℝ × ℝ}
    {slot : Fin n × Bool → Fin m ⊕ Fin m'} (straight : IsStraight g slot)
    (inner : ∀ (b : Fin n) (t s : I), 1 / 8 ≤ (t : ℝ) → (t : ℝ) ≤ 7 / 8 →
      (g b ((t : ℝ), (s : ℝ))).2.2 ∈ Icc (1 / 8) (7 / 8)) (b : Fin n) (t s : I) :
    (g b ((t : ℝ), (s : ℝ))).2.2 ∈ Icc (1 / 8) (7 / 8) ∨
      ∃ e : Bool, |(t : ℝ) - (if e then 1 else 0)| < 1 / 8 ∧
        ((g b ((t : ℝ), (s : ℝ))).2.2 = |(t : ℝ) - (if e then 1 else 0)| ∨
          (g b ((t : ℝ), (s : ℝ))).2.2 = 1 - |(t : ℝ) - (if e then 1 else 0)|) := by
  have key : ∀ e : Bool, |(t : ℝ) - (if e then 1 else 0)| < 1 / 8 →
      (g b ((t : ℝ), (s : ℝ))).2.2 = |(t : ℝ) - (if e then 1 else 0)| ∨
        (g b ((t : ℝ), (s : ℝ))).2.2 = 1 - |(t : ℝ) - (if e then 1 else 0)| := by
    intro e he
    have h := straight b e t s he
    rcases hk : slot (b, e) with k | k <;> rw [hk] at h
    · exact Or.inl (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h)
    · exact Or.inr (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h)
  rcases lt_or_ge (t : ℝ) (1 / 8) with h | h
  · have he : |(t : ℝ) - (if false then 1 else 0)| < 1 / 8 := by
      simpa [abs_of_nonneg t.2.1] using h
    exact Or.inr ⟨false, he, key false he⟩
  rcases le_or_gt (t : ℝ) (7 / 8) with h' | h'
  · exact Or.inl (inner b t s h h')
  · have he : |(t : ℝ) - (if true then 1 else 0)| < 1 / 8 := by
      rw [if_pos rfl, abs_of_nonpos (by linarith [t.2.2])]
      linarith
    exact Or.inr ⟨true, he, key true he⟩

/-- **The ribbon tangle of bands** that are straight near both levels and apart from that far from
them. -/
def ofBands (source target : List (Lab × Bool)) (g : Fin n → ℝ × ℝ → ℝ × ℝ × ℝ)
    (smooth : ∀ b, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g b))
    (immersed : ∀ (b : Fin n) (t s : I), Function.Injective (fderiv ℝ (g b) ((t : ℝ), (s : ℝ))))
    (injective : ∀ (b b' : Fin n) (t s t' s' : I),
      g b ((t : ℝ), (s : ℝ)) = g b' ((t' : ℝ), (s' : ℝ)) → b = b' ∧ t = t' ∧ s = s')
    (label : Fin n → Lab) (slot : Fin n × Bool ≃ Fin source.length ⊕ Fin target.length)
    (slot_label : ∀ (b : Fin n) (e : Bool), match slot (b, e) with
      | .inl k => source[k] = (label b, !e)
      | .inr k => target[k] = (label b, e))
    (straight : IsStraight g slot)
    (inner : ∀ (b : Fin n) (t s : I), 1 / 8 ≤ (t : ℝ) → (t : ℝ) ≤ 7 / 8 →
      (g b ((t : ℝ), (s : ℝ))).2.2 ∈ Icc (1 / 8) (7 / 8)) : RibbonTangle Lab where
  source := source
  target := target
  bands := n
  annuli := 0
  toFun := ⟨bandMap g, continuous_bandMap fun b => (smooth b).continuous⟩
  isEmbedding := by
    refine ((continuous_bandMap fun b => (smooth b).continuous).isClosedEmbedding ?_).isEmbedding
    rintro (⟨b, t, s⟩ | ⟨j, -⟩) (⟨b', t', s'⟩ | ⟨j', -⟩) h
    · obtain ⟨rfl, rfl, rfl⟩ := injective b b' t s t' s' h
      rfl
    all_goals first | exact j.elim0 | exact j'.elim0
  smooth_band b := ⟨g b, smooth b, fun _ _ => rfl, immersed b⟩
  smooth_annulus j := j.elim0
  label := Sum.elim label fun j => j.elim0
  slot := slot
  slot_spec b e := by
    have h₀ : |((if e then 1 else 0 : I) : ℝ) - (if e then 1 else 0)| = 0 := by cases e <;> simp
    have h₁ := slot_label b e
    have h₂ := fun s => straight b e (if e then 1 else 0) s (by rw [h₀]; norm_num)
    rcases hk : slot (b, e) with k | k
    · rw [hk] at h₁
      refine ⟨h₁, fun s => ?_⟩
      have := h₂ s
      rw [hk, h₀] at this
      exact this
    · rw [hk] at h₁
      refine ⟨h₁, fun s => ?_⟩
      have := h₂ s
      rw [hk, h₀, sub_zero] at this
      exact this
  mem_Icc x := by
    rcases x with ⟨b, t, s⟩ | ⟨j, -⟩
    · change (g b ((t : ℝ), (s : ℝ))).2.2 ∈ Icc 0 1
      rcases height_cases straight inner b t s with h | ⟨e, he, h | h⟩
      · exact ⟨by linarith [h.1], by linarith [h.2]⟩
      · exact h ▸ ⟨abs_nonneg _, by linarith⟩
      · exact h ▸ ⟨by linarith, by linarith [abs_nonneg ((t : ℝ) - (if e then 1 else 0))]⟩
    · exact j.elim0
  mem_Ioo x := by
    rcases x with ⟨b, t, s⟩ | ⟨j, -⟩
    · change (g b ((t : ℝ), (s : ℝ))).2.2 ∈ Ioo 0 1 ∨ _
      rcases height_cases straight inner b t s with h | ⟨e, he, h⟩
      · exact Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩
      rcases eq_or_ne (t : ℝ) (if e then 1 else 0) with ht | ht
      · obtain rfl : t = if e then 1 else 0 := Subtype.ext (ht.trans (by cases e <;> rfl))
        exact Or.inr ⟨b, e, s, rfl⟩
      · have hp := abs_pos.2 (sub_ne_zero.2 ht)
        rcases h with h | h
        · exact Or.inl (h ▸ ⟨hp, by linarith⟩)
        · exact Or.inl (h ▸ ⟨by linarith, by linarith⟩)
    · exact j.elim0
  straight := by
    refine ⟨1 / 8, by norm_num, fun b e t s he => ?_, fun x hx => ?_⟩
    · have h := straight b e t s he
      rcases hk : slot (b, e) with k | k <;> rw [hk] at h <;> exact h
    rcases x with ⟨b, t, s⟩ | ⟨j, -⟩
    · rcases height_cases straight inner b t s with h | ⟨e, he, -⟩
      · change (g b ((t : ℝ), (s : ℝ))).2.2 < 1 / 8 ∨ 1 - 1 / 8 < (g b ((t : ℝ), (s : ℝ))).2.2 at hx
        rcases hx with hx | hx
        · exact absurd hx (not_lt.2 h.1)
        · exact absurd hx (not_lt.2 (h.2.trans (by norm_num)))
      · exact ⟨b, e, t, s, he, rfl⟩
    · exact j.elim0

end RibbonTangle

end
