/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Tangle.CarrierInvariance
import Canon.Lemmas.Tangle.FramedNormalForm

/-!
# Isotopies of framed tangles through tangles transversal to the faces

An arc of a framed tangle may be tangent to the face of the box on which it ends.  This file shows
that such tangencies can be avoided during an isotopy: if two framed tangles meet the faces
transversally and are fixed-end isotopic, then they are joined by a family of framed tangles with
fixed end points that all meet the faces transversally
(`Supplements.exists_transversal_framed_family`).

The members of a given family are pushed into the box, near the end points, by small vertical shears
`(x, y, z) ↦ (x, y, z + l g (x, y, z))`, which carry the framing along by their differential.  Near
an end point `g` is a multiple of `x - x₀`, so that the framing vector `(0, -1, 0)` there is kept.
This is enough, because an arc tangent to a face does not leave it in the direction of that vector.

## Main results

* `Supplements.exists_pos_forall_height_mem`: small shears keep all members of a family of tangles
  inside the box.
* `Supplements.exists_framed_shear`: the image of a framed tangle under a vertical shear.
* `Supplements.exists_transversal_framed_family`: transversal families between transversal framed
  tangles.
-/

open Set Filter Topology
open scoped ContDiff

namespace Supplements

variable {a c : ℕ}

/-- The derivative at `0` of a function that is read from one of the ends of `[0, 1]` inwards. -/
theorem deriv_inwards (f : ℝ → ℝ) (b : Bool) :
    deriv (fun t => f (if b then 1 - t else t)) 0 =
      (if b then -1 else 1) * deriv f (if b then 1 else 0) := by
  cases b
  · simp
  · have := deriv_comp_const_sub (f := f) (a := 1) (x := 0)
    simpa using this

/-- **Small vertical pushes keep the members of a family of tangles inside the box.**  Let `F` be a
smooth family of tangles with fixed end points, and let `g s` be a smooth family of functions on
space that vanish at the end points and whose derivative along each arc of `F s` at an end point,
multiplied by the inward sign, is nonnegative, and positive if the arc is tangent to the face there.
Then for all small `l > 0` and all `s ∈ [0, 1]` the points of `F s` stay between the two faces when
their heights grow by `l g s`, and the new vertical velocities do not vanish at the end points. -/
theorem exists_pos_forall_height_mem {F : ℝ → TangleB a c} (hF : TangleB.IsSmoothFamily F)
    (hE : TangleB.HasFixedEnds F) {g : ℝ → ℝ × ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ × ℝ) => g q.1 q.2)
    (hg0 : ∀ s e, g s ((F 0).endPoint e) = 0)
    (hD : ∀ s ∈ Icc (0 : ℝ) 1, ∀ e : Fin a × Bool,
      0 ≤ (F 0).inSign e * deriv (fun t => g s ((F s).arc e.1 t)) (if e.2 then 1 else 0) ∧
      ((deriv ((F s).arc e.1) (if e.2 then 1 else 0)).2.2 = 0 →
        0 < (F 0).inSign e * deriv (fun t => g s ((F s).arc e.1 t)) (if e.2 then 1 else 0))) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l ∈ Ioc 0 l₀, ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ((F s).arc i t).2.2 + l * g s ((F s).arc i t) ∧
        ((F s).arc i t).2.2 + l * g s ((F s).arc i t) < (F s).height) ∧
      (∀ j t, 0 < ((F s).circle j t).2.2 + l * g s ((F s).circle j t) ∧
        ((F s).circle j t).2.2 + l * g s ((F s).circle j t) < (F s).height) ∧
      ∀ e : Fin a × Bool, (deriv ((F s).arc e.1) (if e.2 then 1 else 0)).2.2 +
        l * deriv (fun t => g s ((F s).arc e.1 t)) (if e.2 then 1 else 0) ≠ 0 := by
  have hH (s : ℝ) : (F s).height = (F 0).height := hF.height_eq s 0
  have hend (s : ℝ) (e : Fin a × Bool) :
      (F s).arc e.1 (if e.2 then 1 else 0) = (F 0).endPoint e := by
    obtain ⟨i, b⟩ := e
    cases b
    · exact hE.arc_zero s 0 i
    · exact hE.arc_one s 0 i
  have hzd (s : ℝ) (i : Fin a) (t : ℝ) :
      deriv (fun τ => ((F s).arc i τ).2.2) t = (deriv ((F s).arc i) t).2.2 :=
    (TangleB.hasDerivAt_coords
      ((((F s).arc_contDiff i).differentiable (by simp)) t).hasDerivAt).2.2.deriv
  -- the halves of the arcs, from their ends inwards
  have harc (e : Fin a × Bool) : ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ t ∈ Ioc (0 : ℝ) (1 / 2),
        0 < ((F s).arc e.1 (if e.2 then 1 - t else t)).2.2 +
            l * g s ((F s).arc e.1 (if e.2 then 1 - t else t)) ∧
          ((F s).arc e.1 (if e.2 then 1 - t else t)).2.2 +
            l * g s ((F s).arc e.1 (if e.2 then 1 - t else t)) < (F 0).height) ∧
      (deriv ((F s).arc e.1) (if e.2 then 1 else 0)).2.2 +
        l * deriv (fun t => g s ((F s).arc e.1 t)) (if e.2 then 1 else 0) ≠ 0 := by
    have hpath : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, if e.2 then 1 - p.2 else p.2) := by
      cases e.2
      · exact contDiff_fst.prodMk contDiff_snd
      · exact contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
    have hγ : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        (F p.1).arc e.1 (if e.2 then 1 - p.2 else p.2) := (hF.contDiff_arc e.1).comp hpath
    have hz0 (s : ℝ) : (F s).arc e.1 (if e.2 then 1 - 0 else 0) = (F 0).endPoint e := by
      rw [sub_zero, hend]
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = if e.2 then -1 else 1 := ⟨_, rfl⟩
    have hε1 : ε * ε = 1 := by rw [hε]; split_ifs <;> norm_num
    have hdz (s : ℝ) : deriv (fun t => ((F s).arc e.1 (if e.2 then 1 - t else t)).2.2) 0 =
        ε * (deriv ((F s).arc e.1) (if e.2 then 1 else 0)).2.2 := by
      rw [deriv_inwards (fun τ => ((F s).arc e.1 τ).2.2), hzd, hε]
    have hdβ (s : ℝ) : deriv (fun t => g s ((F s).arc e.1 (if e.2 then 1 - t else t))) 0 =
        ε * deriv (fun t => g s ((F s).arc e.1 t)) (if e.2 then 1 else 0) := by
      rw [deriv_inwards (fun τ => g s ((F s).arc e.1 τ)), hε]
    have hzero {x : ℝ} (h : ε * x = 0) : x = 0 :=
      (mul_eq_zero.1 h).resolve_left (left_ne_zero_of_mul_eq_one hε1)
    obtain ⟨l₀, hl₀, H⟩ := TangleB.exists_pos_forall_mem_Ioo_add_mul
      (z := fun s t => ((F s).arc e.1 (if e.2 then 1 - t else t)).2.2)
      (β := fun s t => g s ((F s).arc e.1 (if e.2 then 1 - t else t))) (h := (F 0).height)
      ((contDiff_snd.comp contDiff_snd).comp hγ) (hg.comp (contDiff_fst.prodMk hγ))
      (fun s _ t ht => by
        have hb := (F s).arc_mem_openBox e.1 (if e.2 then 1 - t else t) (by
          split_ifs
          · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
          · exact ⟨ht.1, by linarith [ht.2]⟩)
        rw [hH s] at hb
        exact ⟨hb.2.2.2.2.1, hb.2.2.2.2.2⟩)
      (F 0).height_pos (fun s _ => by rw [hz0]; exact hg0 s e) (by
        simp only [hz0, hdz, hdβ]
        have hDe := fun s hs => hD s hs e
        rcases ((F 0).endPoint_mem_endLines e).2.2.2 with hb | ht
        · rw [show (F 0).inSign e = ε by simp [TangleB.inSign, hb, hε]] at hDe
          exact .inl fun s hs => ⟨hb, (hDe s hs).1, fun h => (hDe s hs).2 (hzero h)⟩
        · rw [show (F 0).inSign e = -ε by
            simp only [TangleB.inSign, ht, (F 0).height_pos.ne', hε, if_false, neg_one_mul]] at hDe
          exact .inr fun s hs => ⟨ht, by linarith [(hDe s hs).1],
            fun h => by linarith [(hDe s hs).2 (hzero h)]⟩)
    filter_upwards [Ioc_mem_nhdsGT hl₀] with l hl s hs
    refine ⟨(H l hl s hs).1, fun h => (H l hl s hs).2 ?_⟩
    simp only [hdz, hdβ]
    linear_combination ε * h
  -- the closed curves
  have hcirc (j : Fin c) : ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      0 < ((F s).circle j t).2.2 + l * g s ((F s).circle j t) ∧
        ((F s).circle j t).2.2 + l * g s ((F s).circle j t) < (F 0).height := by
    have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    have hz : Continuous fun p : ℝ × ℝ => ((F p.1).circle j p.2).2.2 :=
      (hF.contDiff_circle j).continuous.snd.snd
    have hβ : Continuous fun p : ℝ × ℝ => g p.1 ((F p.1).circle j p.2) :=
      (hg.comp (contDiff_fst.prodMk (hF.contDiff_circle j))).continuous
    have hbox (p : ℝ × ℝ) : 0 < ((F p.1).circle j p.2).2.2 ∧
        0 < (F 0).height - ((F p.1).circle j p.2).2.2 := by
      have hb := (F p.1).circle_mem_openBox j p.2
      rw [hH p.1] at hb
      exact ⟨hb.2.2.2.2.1, sub_pos.2 hb.2.2.2.2.2⟩
    obtain ⟨l₁, hl₁, H₁⟩ := TangleB.exists_pos_forall_add_mul_pos_of_isCompact hK hz hβ
      (fun p _ => (hbox p).1.le) fun p _ h => absurd h (hbox p).1.ne'
    obtain ⟨l₂, hl₂, H₂⟩ := TangleB.exists_pos_forall_add_mul_pos_of_isCompact hK
      (Z := fun p => (F 0).height - ((F p.1).circle j p.2).2.2)
      (B := fun p => -g p.1 ((F p.1).circle j p.2))
      (continuous_const.sub hz) hβ.neg (fun p _ => (hbox p).2.le)
      fun p _ h => absurd h (hbox p).2.ne'
    filter_upwards [Ioc_mem_nhdsGT (lt_min hl₁ hl₂)] with l hl s hs t ht
    have h₁ := H₁ l ⟨hl.1, hl.2.trans (min_le_left _ _)⟩ (s, t) ⟨hs, ht⟩
    have h₂ := H₂ l ⟨hl.1, hl.2.trans (min_le_right _ _)⟩ (s, t) ⟨hs, ht⟩
    exact ⟨h₁, by linarith⟩
  obtain ⟨l₀, hl₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    ((eventually_all.2 harc).and (eventually_all.2 hcirc))
  refine ⟨l₀, hl₀, fun l hl s hs => ⟨fun i t ht => ?_, fun j t => ?_, fun e => ?_⟩⟩
  · rw [hH s]
    rcases le_or_gt t (1 / 2) with h | h
    · exact ((hsub hl).1 (i, false) s hs).1 t ⟨ht.1, h⟩
    · simpa using ((hsub hl).1 (i, true) s hs).1 (1 - t) ⟨by linarith [ht.2], by linarith⟩
  · have e : (F s).circle j t = (F s).circle j (Int.fract t) := by
      conv_lhs => rw [← Int.fract_add_floor t]
      exact (F s).circle_add_int j _ _
    rw [hH s, e]
    exact (hsub hl).2 j s hs _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  · exact ((hsub hl).1 e s hs).2

/-- **The image of a framed tangle under a vertical shear** `(x, y, z) ↦ (x, y, z + l g (x, y, z))`.
Let `g` be smooth with Lipschitz constant `C`, `l C < 1`, and let `g` and its derivative in the
direction `(0, -1, 0)` vanish at the end points.  If the new heights of the points of a framed
tangle stay inside the box, then its image under the shear, with the image of its framing under the
differential of the shear, is a framed tangle. -/
theorem exists_framed_shear (T : FramedTangleB a c) {g : ℝ × ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {C l : ℝ} (hC0 : 0 ≤ C) (hC : ∀ p q, |g p - g q| ≤ C * dist p q) (hl : 0 ≤ l) (hlC : l * C < 1)
    (harc : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (T.arc i t).2.2 + l * g (T.arc i t) ∧
      (T.arc i t).2.2 + l * g (T.arc i t) < T.height)
    (hcirc : ∀ j t, 0 < (T.circle j t).2.2 + l * g (T.circle j t) ∧
      (T.circle j t).2.2 + l * g (T.circle j t) < T.height)
    (h0 : ∀ e, g (T.toTangleB.endPoint e) = 0)
    (hy : ∀ e, fderiv ℝ g (T.toTangleB.endPoint e) (0, -1, 0) = 0) :
    ∃ T' : FramedTangleB a c, T'.width = T.width ∧ T'.height = T.height ∧
      (∀ i t, T'.arc i t = ((T.arc i t).1, (T.arc i t).2.1, (T.arc i t).2.2 + l * g (T.arc i t))) ∧
      (∀ j t, T'.circle j t =
        ((T.circle j t).1, (T.circle j t).2.1, (T.circle j t).2.2 + l * g (T.circle j t))) ∧
      (∀ i t, T'.arcFrame i t = fderiv ℝ (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.2 + l * g q))
        (T.arc i t) (T.arcFrame i t)) ∧
      ∀ j t, T'.circleFrame j t = fderiv ℝ (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.2 + l * g q))
        (T.circle j t) (T.circleFrame j t) := by
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, Ψ = fun q => (q.1, q.2.1, q.2.2 + l * g q) :=
    ⟨_, rfl⟩
  have hΨs : ContDiff ℝ ∞ Ψ := by
    rw [hΨ]
    fun_prop
  have hfr {γ ν : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) (hν : ContDiff ℝ ∞ ν) :
      ContDiff ℝ ∞ fun t => fderiv ℝ Ψ (γ t) (ν t) :=
    ((hΨs.fderiv_right (m := ∞) (by simp)).comp hγ).clm_apply hν
  have hinj {p ν v : ℝ × ℝ × ℝ} {r : ℝ} (h : fderiv ℝ Ψ p ν = r • fderiv ℝ Ψ p v) : ν = r • v := by
    have h' : fderiv ℝ Ψ p (ν - r • v) = 0 := by rw [map_sub, map_smul, h, sub_self]
    rw [hΨ] at h'
    exact sub_eq_zero.1 (FramedTangleB.eq_zero_of_fderiv_zShear_eq_zero hg hC0 hC
      (by rwa [abs_of_nonneg hl]) h')
  have hend (e) : fderiv ℝ Ψ (T.toTangleB.endPoint e) (0, -1, 0) = (0, -1, 0) := by
    rw [hΨ, FramedTangleB.fderiv_zShear_apply ((hg.differentiable (by simp)) _), hy]
    simp
  obtain ⟨P, hPw, hPh, hPa, hPc⟩ := TangleB.exists_shear T.toTangleB (k := fun p => l * g p)
    (contDiff_const.mul hg) (mul_nonneg hl hC0) hlC
    (fun p q => by
      rw [← mul_sub, abs_mul, abs_of_nonneg hl, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC p q) hl) harc hcirc
    (fun i => by rw [show g (T.arc i 0) = 0 from h0 (i, false), mul_zero])
    (fun i => by rw [show g (T.arc i 1) = 0 from h0 (i, true), mul_zero])
  have hd {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) (t : ℝ) :
      deriv (fun s => Ψ (γ s)) t = fderiv ℝ Ψ (γ t) (deriv γ t) :=
    (((hΨs.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t
      ((hγ.differentiable (by simp)) t).hasDerivAt).deriv
  have ha (i) : P.arc i = fun s => Ψ (T.arc i s) := by
    rw [hΨ]
    exact funext (hPa i)
  have hc (j) : P.circle j = fun s => Ψ (T.circle j s) := by
    rw [hΨ]
    exact funext (hPc j)
  rw [← hΨ]
  exact ⟨{
    toTangleB := P
    arcFrame := fun i t => fderiv ℝ Ψ (T.arc i t) (T.arcFrame i t)
    circleFrame := fun j t => fderiv ℝ Ψ (T.circle j t) (T.circleFrame j t)
    arcFrame_not_tangent := fun i t ht r h => by
      rw [ha, hd (T.arc_contDiff i)] at h
      exact T.arcFrame_not_tangent i t ht r (hinj h)
    arcFrame_zero := fun i => by
      rw [T.arcFrame_zero]
      exact hend (i, false)
    arcFrame_one := fun i => by
      rw [T.arcFrame_one]
      exact hend (i, true)
    arcFrame_contDiff := fun i => hfr (T.arc_contDiff i) (T.arcFrame_contDiff i)
    circleFrame_not_tangent := fun j t r h => by
      rw [hc, hd (T.circle_contDiff j)] at h
      exact T.circleFrame_not_tangent j t r (hinj h)
    circleFrame_periodic := fun j t => by
      simp only [T.circle_periodic j t, T.circleFrame_periodic j t]
    circleFrame_contDiff := fun j => hfr (T.circle_contDiff j) (T.circleFrame_contDiff j) },
    hPw, hPh, hPa, hPc, fun _ _ => rfl, fun _ _ => rfl⟩

/-- For finitely many points of space there are smooth functions with a common Lipschitz constant,
one for each point, that vanish at all the points: the derivative of the function of a point is that
of the coordinate `x` at this point, and zero at the others. -/
theorem exists_coordinateFields {ι : Type*} [Fintype ι] {E : ι → ℝ × ℝ × ℝ}
    (hE : Function.Injective E) :
    ∃ ψ : ι → ℝ × ℝ × ℝ → ℝ, (∀ e, ContDiff ℝ ∞ (ψ e)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ e p q, |ψ e p - ψ e q| ≤ C * dist p q) ∧ (∀ e e', ψ e (E e') = 0) ∧
      (∀ e v, fderiv ℝ (ψ e) (E e) v = v.1) ∧ ∀ e e' v, e' ≠ e → fderiv ℝ (ψ e) (E e') v = 0 := by
  classical
  choose ψ hψ hC h0 hd using fun e => TangleB.exists_linearField hE
    (fun e' => (if e' = e then (1 : ℝ) else 0, (0 : ℝ)))
  choose C hC0 hC using hC
  have key (e e' v) : fderiv ℝ (ψ e) (E e') v = (if e' = e then 1 else 0) * v.1 := by
    have hγ : HasDerivAt (fun t : ℝ => E e' + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (E e')
    have h1 := hd e e' _ 0 hγ.differentiableAt (by simp)
    have h2 : HasDerivAt (fun t : ℝ => ψ e (E e' + t • v))
        (fderiv ℝ (ψ e) (E e' + (0 : ℝ) • v) v) 0 :=
      (((hψ e).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt 0 hγ
    rw [h2.deriv, hγ.deriv, zero_smul, add_zero] at h1
    simpa using h1
  refine ⟨ψ, hψ, ⟨∑ e, C e, Finset.sum_nonneg fun e _ => hC0 e, fun e p q => (hC e p q).trans ?_⟩,
    h0, fun e v => by simp [key], fun e e' v h => by simp [key, h]⟩
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun e _ => hC0 e) (Finset.mem_univ e)) dist_nonneg

/-- Another parametrisation of a tangle meets the faces at the same angles. -/
theorem transversal_of_isReparam {T T' : TangleB a c} (h : T.IsReparam T')
    (hT : ∀ i, (deriv (T.arc i) 0).2.2 ≠ 0 ∧ (deriv (T.arc i) 1).2.2 ≠ 0) (i : Fin a) :
    (deriv (T'.arc i) 0).2.2 ≠ 0 ∧ (deriv (T'.arc i) 1).2.2 ≠ 0 := by
  obtain ⟨σ, τ, φ, ψ, h⟩ := h
  obtain ⟨i, rfl⟩ := σ.surjective i
  rw [h.deriv_arc_eq i ⟨le_rfl, zero_le_one⟩, h.deriv_arc_eq i ⟨zero_le_one, le_rfl⟩, h.arc_zero,
    h.arc_one]
  have hφ := (h.arc_diffeo i).2.1
  exact ⟨mul_ne_zero (hφ 0).ne' (hT i).1, mul_ne_zero (hφ 1).ne' (hT i).2⟩

/-- **Isotopies through tangles transversal to the faces.**  If two framed tangles meet the faces of
the box transversally and are fixed-end isotopic, then they are joined by a smooth family of framed
tangles with fixed end points, all of which meet the faces transversally. -/
theorem exists_transversal_framed_family {T T' : FramedTangleB a c} (h : T.FixedEndIsotopic T')
    (hT : ∀ i, (deriv (T.arc i) 0).2.2 ≠ 0 ∧ (deriv (T.arc i) 1).2.2 ≠ 0)
    (hT' : ∀ i, (deriv (T'.arc i) 0).2.2 ≠ 0 ∧ (deriv (T'.arc i) 1).2.2 ≠ 0) :
    ∃ F : ℝ → FramedTangleB a c, FramedTangleB.IsSmoothFamily F ∧
      TangleB.HasFixedEnds (fun s => (F s).toTangleB) ∧ T.IsReparam (F 0) ∧ (F 1).IsReparam T' ∧
      ∀ s i, (deriv ((F s).arc i) 0).2.2 ≠ 0 ∧ (deriv ((F s).arc i) 1).2.2 ≠ 0 := by
  obtain ⟨F, hF, hE, h0, h1⟩ := h
  have hF0 := transversal_of_isReparam h0.toTangleB hT
  have hF1 := transversal_of_isReparam h1.symm.toTangleB hT'
  have hend (s : ℝ) (e : Fin a × Bool) :
      (F s).toTangleB.endPoint e = (F 0).toTangleB.endPoint e := by
    obtain ⟨i, b⟩ := e
    cases b
    · exact hE.arc_zero s 0 i
    · exact hE.arc_one s 0 i
  have hend' (s : ℝ) (e : Fin a × Bool) :
      (F s).arc e.1 (if e.2 then 1 else 0) = (F 0).toTangleB.endPoint e := hend s e
  -- the velocities at the end points in the direction `x`
  obtain ⟨V, hV⟩ : ∃ V : Fin a × Bool → ℝ → ℝ,
      ∀ e s, V e s = (deriv ((F s).arc e.1) (if e.2 then 1 else 0)).1 := ⟨_, fun _ _ => rfl⟩
  have hVs (e) : ContDiff ℝ ∞ (V e) := by
    rw [show V e = _ from funext (hV e)]
    exact contDiff_fst.comp ((Reidemeister.Smooth.contDiff_deriv_moving
      (γ := fun s t => (F s).arc e.1 t) (hF.1.contDiff_arc e.1)).comp
        (contDiff_id.prodMk contDiff_const))
  have hVne (s : ℝ) (e) (hz : (deriv ((F s).arc e.1) (if e.2 then 1 else 0)).2.2 = 0) :
      V e s ≠ 0 := by
    have hτ : (if e.2 then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by split_ifs <;> simp
    have hf : (F s).arcFrame e.1 (if e.2 then 1 else 0) = (0, -1, 0) := by
      split_ifs
      · exact (F s).arcFrame_one e.1
      · exact (F s).arcFrame_zero e.1
    intro hx
    rw [hV] at hx
    have hy : (deriv ((F s).arc e.1) (if e.2 then 1 else 0)).2.1 ≠ 0 := fun hy =>
      (F s).arc_deriv_ne_zero e.1 _ hτ (Prod.ext hx (Prod.ext hy hz))
    refine (F s).arcFrame_not_tangent e.1 _ hτ
      (-(deriv ((F s).arc e.1) (if e.2 then 1 else 0)).2.1⁻¹) ?_
    rw [hf]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [hx]
    · simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
      field_simp
    · simp [hz]
  -- the push
  obtain ⟨ψ, hψ, ⟨C, hC0, hC⟩, hψ0, hψd, hψd'⟩ :=
    exists_coordinateFields (F 0).toTangleB.endPoint_injective
  obtain ⟨A, hA⟩ : ∃ A : Fin a × Bool → ℝ → ℝ,
      ∀ e s, A e s = s * (1 - s) * ((F 0).toTangleB.inSign e * V e s) := ⟨_, fun _ _ => rfl⟩
  have hAs (e) : ContDiff ℝ ∞ (A e) := by
    rw [show A e = _ from funext (hA e)]
    exact (contDiff_id.mul (contDiff_const.sub contDiff_id)).mul (contDiff_const.mul (hVs e))
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ × ℝ × ℝ → ℝ, ∀ s p, g s p = ∑ e, A e s * ψ e p :=
    ⟨_, fun _ _ => rfl⟩
  have hgs : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ × ℝ) => g q.1 q.2 := by
    simp only [hg]
    exact ContDiff.sum fun e _ => ((hAs e).comp contDiff_fst).mul ((hψ e).comp contDiff_snd)
  have hgs' (s) : ContDiff ℝ ∞ (g s) := hgs.comp (contDiff_const.prodMk contDiff_id)
  have hg0 (s e) : g s ((F 0).toTangleB.endPoint e) = 0 := by
    simp [hg, hψ0]
  have hgd (s e v) : fderiv ℝ (g s) ((F 0).toTangleB.endPoint e) v = A e s * v.1 := by
    have h : HasFDerivAt (g s) (∑ e', A e' s • fderiv ℝ (ψ e') ((F 0).toTangleB.endPoint e))
        ((F 0).toTangleB.endPoint e) := by
      rw [show g s = fun p => ∑ e', A e' s * ψ e' p from funext (hg s)]
      exact HasFDerivAt.fun_sum fun e' _ =>
        (((hψ e').differentiable (by simp)) _).hasFDerivAt.const_mul _
    rw [h.fderiv, sum_apply, Finset.sum_eq_single e]
    · simp [hψd]
    · intro e' _ hne
      simp [hψd' e' e v hne.symm]
    · simp
  have hgarc (s) (e : Fin a × Bool) :
      deriv (fun t => g s ((F s).arc e.1 t)) (if e.2 then 1 else 0) = A e s * V e s := by
    have h := (((hgs' s).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt
      (if e.2 then (1 : ℝ) else 0)
      ((((F s).arc_contDiff e.1).differentiable (by simp)) _).hasDerivAt
    rw [hend' s e, hgd, ← hV] at h
    exact h.deriv
  have hsign (s e) : (F 0).toTangleB.inSign e * (A e s * V e s) = s * (1 - s) * V e s ^ 2 := by
    rw [hA]
    linear_combination s * (1 - s) * V e s ^ 2 * (F 0).toTangleB.inSign_mul_self e
  -- a common Lipschitz constant
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∑ e, |A e s| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (f := fun s => ∑ e, |A e s|)
      (continuous_finsetSum _ fun e _ => (hAs e).continuous.abs).continuousOn
    exact ⟨M, fun s hs => (le_abs_self _).trans (hM s hs)⟩
  have hM0 : 0 ≤ M := (Finset.sum_nonneg fun e _ => abs_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hlip (s) (hs : s ∈ Icc (0 : ℝ) 1) (p q) : |g s p - g s q| ≤ M * C * dist p q := by
    rw [hg, hg, ← Finset.sum_sub_distrib]
    calc |∑ e, (A e s * ψ e p - A e s * ψ e q)|
        ≤ ∑ e, |A e s| * (C * dist p q) := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun e _ => by
            rw [← mul_sub, abs_mul]
            exact mul_le_mul_of_nonneg_left (hC e p q) (abs_nonneg _))
      _ ≤ M * (C * dist p q) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hM s hs) (mul_nonneg hC0 dist_nonneg)
      _ = M * C * dist p q := by ring
  -- the size of the push
  obtain ⟨l₀, hl₀, H⟩ := exists_pos_forall_height_mem (F := fun s => (F s).toTangleB) hF.1 hE hgs
    hg0 (fun s hs e => by
      rw [hgarc, hsign]
      refine ⟨mul_nonneg (mul_nonneg hs.1 (sub_nonneg.2 hs.2)) (sq_nonneg _), fun hz => ?_⟩
      have hV0 := hVne s e hz
      have hs0 : s ≠ 0 := by
        rintro rfl
        cases he : e.2 <;> simp only [he] at hz
        · exact (hF0 e.1).1 hz
        · exact (hF0 e.1).2 hz
      have hs1 : s ≠ 1 := by
        rintro rfl
        cases he : e.2 <;> simp only [he] at hz
        · exact (hF1 e.1).1 hz
        · exact (hF1 e.1).2 hz
      have h1 : 0 < s := lt_of_le_of_ne hs.1 hs0.symm
      have h2 : 0 < 1 - s := sub_pos.2 (lt_of_le_of_ne hs.2 hs1)
      positivity)
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = min l₀ (1 / (2 * (M * C + 1))) := ⟨_, rfl⟩
  have hMC : 0 ≤ M * C := mul_nonneg hM0 hC0
  have hlpos : 0 < l := by
    rw [hl]
    exact lt_min hl₀ (by positivity)
  have hlC : l * (M * C) < 1 := by
    have h1 : l ≤ 1 / (2 * (M * C + 1)) := hl ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hHl := H l ⟨hlpos, hl ▸ min_le_left _ _⟩
  -- the pushed tangles
  choose P hPw hPh hPa hPc hPA hPC using fun u : Icc (0 : ℝ) 1 =>
    exists_framed_shear (F u) (hgs' u) hMC (hlip u u.2) hlpos.le hlC (hHl u u.2).1 (hHl u u.2).2.1
      (fun e => by rw [hend]; exact hg0 u e) fun e => by rw [hend, hgd, mul_zero]
  have hσ (s : ℝ) : Real.smoothTransition s ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hΨ : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ × ℝ) =>
      (p.2.1, p.2.2.1, p.2.2.2 + l * g p.1 p.2) := by fun_prop
  have harc (i) : ContDiff ℝ ∞ fun p : ℝ × ℝ => (F (Real.smoothTransition p.1)).arc i p.2 :=
    (hF.1.contDiff_arc i).comp
      ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hcirc (j) : ContDiff ℝ ∞ fun p : ℝ × ℝ => (F (Real.smoothTransition p.1)).circle j p.2 :=
    (hF.1.contDiff_circle j).comp
      ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  -- nothing is pushed at the times `0` and `1`
  have hfix (u : Icc (0 : ℝ) 1) (hu : (u : ℝ) * (1 - u) = 0) : (F u).IsReparam (P u) := by
    have hz (p) : g u p = 0 := by simp [hg, hA, hu]
    have hid : (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.2 + l * g u q)) = fun q => q := by
      funext q
      simp [hz]
    refine FramedTangleB.isReparam_of_eqOn (hPw u).symm (hPh u).symm (fun i t _ => ?_)
      (fun j t => ?_) (fun i t _ => ?_) fun j t => ?_
    · simp [hPa, hz]
    · simp [hPc, hz]
    · rw [hPA, hid, fderiv_fun_id]
      rfl
    · rw [hPC, hid, fderiv_fun_id]
      rfl
  refine ⟨fun s => P ⟨_, hσ s⟩, ⟨TangleB.IsSmoothFamily.of_forall
    (fun s => ?_) (fun s => ?_) (fun i => ?_) fun j => ?_, fun i => ?_, fun j => ?_⟩,
    TangleB.HasFixedEnds.of_forall (fun s i => ?_) fun s i => ?_,
    h0.trans ?_, FramedTangleB.IsReparam.trans ?_ h1, fun s i => ?_⟩
  · rw [hPw, hPw]
    exact hF.1.width_eq _ _
  · rw [hPh, hPh]
    exact hF.1.height_eq _ _
  · simp only [hPa]
    exact hΨ.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk (harc i))
  · simp only [hPc]
    exact hΨ.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk (hcirc j))
  · simp only [hPA]
    exact FramedTangleB.contDiff_fderiv_stage (H := fun s q => (q.1, q.2.1, q.2.2 + l * g s q)) hΨ
      (Real.smoothTransition.contDiff.comp contDiff_fst) (harc i) ((hF.contDiff_arcFrame i).comp
        ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd))
  · simp only [hPC]
    exact FramedTangleB.contDiff_fderiv_stage (H := fun s q => (q.1, q.2.1, q.2.2 + l * g s q)) hΨ
      (Real.smoothTransition.contDiff.comp contDiff_fst) (hcirc j) ((hF.contDiff_circleFrame j).comp
        ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd))
  · have h (s) : (F s).arc i 0 = (F 0).toTangleB.endPoint (i, false) := hend s (i, false)
    simp only [hPa, h, hg0]
  · have h (s) : (F s).arc i 1 = (F 0).toTangleB.endPoint (i, true) := hend s (i, true)
    simp only [hPa, h, hg0]
  · simpa using hfix ⟨_, hσ 0⟩ (by simp)
  · simpa using (hfix ⟨_, hσ 1⟩ (by simp)).symm
  · have key (τ : ℝ) : (deriv ((P ⟨_, hσ s⟩).arc i) τ).2.2 =
        (deriv ((F (Real.smoothTransition s)).arc i) τ).2.2 +
          l * deriv (fun t => g (Real.smoothTransition s)
            ((F (Real.smoothTransition s)).arc i t)) τ := by
      obtain ⟨h1, h2, h3⟩ := TangleB.hasDerivAt_coords
        ((((F (Real.smoothTransition s)).arc_contDiff i).differentiable (by simp)) τ).hasDerivAt
      have h4 := ((((hgs' (Real.smoothTransition s)).comp
        ((F (Real.smoothTransition s)).arc_contDiff i)).differentiable (by simp)) τ).hasDerivAt
      rw [funext (hPa ⟨_, hσ s⟩ i)]
      exact congrArg (fun v : ℝ × ℝ × ℝ => v.2.2)
        (h1.prodMk (h2.prodMk (h3.add (h4.const_mul l)))).deriv
    rw [key, key]
    exact ⟨(hHl _ (hσ s)).2.2 (i, false), (hHl _ (hσ s)).2.2 (i, true)⟩

end Supplements
