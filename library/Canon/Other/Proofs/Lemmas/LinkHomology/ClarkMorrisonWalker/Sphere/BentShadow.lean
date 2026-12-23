import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.ArcTurns
import Canon.Other.Proofs.Knot.Diagram.Projection

/-!
# Projections of bent arcs

The projection of a bent arc scales the offset from the axis by a factor `A` of the place on the
axis. It meets itself only where `A` vanishes off the ball, and the rest only along the image
`y = H A(x)` of the top. So it is in general position as soon as these zeros are simple and away
from the turns and this curve meets the rest transversally away from its double points.

## Main definitions

* `Link.FarArc.HasSimpleZeros`, `Link.FarArc.IsClear`.

## Main results

* `Link.FarArc.IsClear.isGeneric_bentLink`.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology
open Real (sin cos)

namespace Canon

namespace Link

/-- Parameters in one period that differ by a whole period are equal. -/
theorem param_eq_of_mem_Ico {n : ℕ} {p q : Fin n × ℝ} (hp : p.2 ∈ Ico (0 : ℝ) 1)
    (hq : q.2 ∈ Ico (0 : ℝ) 1) (h : p.1 = q.1 ∧ ∃ k : ℤ, q.2 = p.2 + k) : p = q := by
  obtain ⟨h₁, k, hk⟩ := h
  have hk₁ : (-1 : ℝ) < k := by linarith [hp.2, hq.1]
  have hk₂ : (k : ℝ) < 1 := by linarith [hp.1, hq.2]
  norm_cast at hk₁ hk₂
  obtain rfl : k = 0 := by omega
  exact Prod.ext h₁ (by simpa using hk.symm)

namespace FarArc

variable {L : Link} (F : L.FarArc)

/-- The clause of clearness on the zeros of the factor. -/
def HasSimpleZeros (A : ℝ → ℝ) : Prop :=
  ∀ u ∈ Ioo F.first F.last, F.radius < |L.curve F.component u 0| →
    A (L.curve F.component u 0) = 0 →
      deriv A (L.curve F.component u 0) ≠ 0 ∧ deriv (fun s => L.curve F.component s 0) u ≠ 0

/-- The bent projection with the factor `A` has no degeneracy: zeros of `A` off the ball are
simple and away from the turns, and the image of the top meets the rest transversally away from
its double points. -/
structure IsClear (A : ℝ → ℝ) : Prop where
  zero : F.HasSimpleZeros A
  rest : ∀ i t, ¬F.OnArc i t → L.curve i t 1 = F.height * A (L.curve i t 0) →
    deriv (fun s => L.curve i s 1) t -
        F.height * deriv A (L.curve i t 0) * deriv (fun s => L.curve i s 0) t ≠ 0 ∧
      ∀ j t', ¬F.OnArc j t' → L.shadow j t' = L.shadow i t → i = j ∧ ∃ k : ℤ, t' = t + k

theorem exists_eq_of_onArc {i : Fin L.numComponents} {t : ℝ} (h : F.OnArc i t) :
    i = F.component ∧ ∃ k : ℤ, t + k ∈ Ioo F.first F.last ∧
      L.curve i t = L.curve F.component (t + k) := by
  obtain ⟨rfl, k, hk⟩ := h
  exact ⟨rfl, k, hk, (L.curve_add_int _ _ _).symm⟩

theorem abs_apply_zero_le {i : Fin L.numComponents} {t : ℝ} (h : ¬F.OnArc i t) :
    |L.curve i t 0| ≤ F.radius :=
  (PiLp.norm_apply_le (L.curve i t) 0).trans (F.norm_le_of_not_onArc h)

theorem eventually_onArc {i : Fin L.numComponents} {t : ℝ} (h : F.OnArc i t) :
    ∀ᶠ s in 𝓝 t, F.OnArc i s := by
  obtain ⟨hi, k, hk⟩ := h
  filter_upwards [(continuous_add_const (k : ℝ)).continuousAt.preimage_mem_nhds
    (Ioo_mem_nhds hk.1 hk.2)] with s hs using ⟨hi, k, hs⟩

variable {θ : ℝ} {d : ℝ → ℝ} {hd : ContDiff ℝ ∞ d} {hf : F.Fits θ d}

theorem shadow_bentLink_of_onArc {i : Fin L.numComponents} {t : ℝ} (h : F.OnArc i t) :
    (F.bentLink θ d hd hf).shadow i t =
      (L.curve i t 0, (cos θ + d (L.curve i t 0)) * L.curve i t 1) := by
  classical
  show (F.bentCurve θ d i t 0, F.bentCurve θ d i t 1) = _
  rw [bentCurve, if_pos h]
  simp [bendPoint]

theorem shadow_bentLink_of_not_onArc {i : Fin L.numComponents} {t : ℝ} (h : ¬F.OnArc i t) :
    (F.bentLink θ d hd hf).shadow i t = L.shadow i t := by
  classical
  show (F.bentCurve θ d i t 0, F.bentCurve θ d i t 1) = _
  rw [bentCurve, if_neg h]
  rfl

theorem deriv_shadow_bentLink_of_not_onArc {i : Fin L.numComponents} {t : ℝ}
    (h : ¬F.OnArc i t) : deriv ((F.bentLink θ d hd hf).shadow i) t = deriv (L.shadow i) t := by
  rcases F.eventually_bentCurve_eq i t with h' | h'
  · exact EventuallyEq.deriv_eq (h'.mono fun s hs => by
      show (F.bentCurve θ d i s 0, F.bentCurve θ d i s 1) = _
      rw [hs θ d]
      rfl)
  · exact absurd h'.self_of_nhds h

theorem hasDerivAt_shadow_bentLink_of_onArc {i : Fin L.numComponents} {t : ℝ} (h : F.OnArc i t) :
    HasDerivAt ((F.bentLink θ d hd hf).shadow i)
      (deriv (fun s => L.curve i s 0) t,
        deriv (fun x => cos θ + d x) (L.curve i t 0) * deriv (fun s => L.curve i s 0) t *
            L.curve i t 1 +
          (cos θ + d (L.curve i t 0)) * deriv (fun s => L.curve i s 1) t) t := by
  have hc : ∀ j, HasDerivAt (fun s => L.curve i s j) (deriv (fun s => L.curve i s j) t) t :=
    fun j => ((contDiff_euclidean.1 (L.smooth i) j).differentiable (by simp) t).hasDerivAt
  have hA : HasDerivAt (fun x => cos θ + d x) (deriv (fun x => cos θ + d x) (L.curve i t 0))
      (L.curve i t 0) :=
    (((differentiable_const _).add (hd.differentiable (by simp))) _).hasDerivAt
  exact ((hc 0).prodMk ((hA.comp t (hc 0)).mul (hc 1))).congr_of_eventuallyEq
    ((F.eventually_onArc h).mono fun s hs => F.shadow_bentLink_of_onArc hs)

variable {F} {a b : ℝ}

/-- The places where the top passes over a point of the rest. -/
theorem top_of_meets {i j : Fin L.numComponents} {s t : ℝ}
    (hi : F.OnArc i s) (hj : ¬F.OnArc j t)
    (he : (F.bentLink θ d hd hf).shadow i s = (F.bentLink θ d hd hf).shadow j t) :
    L.curve i s 0 = L.curve j t 0 ∧
      L.curve j t 1 = F.height * (cos θ + d (L.curve j t 0)) ∧ L.curve i s 1 = F.height ∧
      deriv (fun r => L.curve i r 0) s ≠ 0 ∧ deriv (fun r => L.curve i r 1) s = 0 := by
  rw [F.shadow_bentLink_of_onArc hi, F.shadow_bentLink_of_not_onArc hj] at he
  obtain ⟨e0, e1⟩ := Prod.ext_iff.1 he
  change L.curve i s 0 = L.curve j t 0 at e0
  change (cos θ + d (L.curve i s 0)) * L.curve i s 1 = L.curve j t 1 at e1
  have hx : |L.curve i s 0| ≤ F.radius := e0 ▸ F.abs_apply_zero_le hj
  obtain ⟨rfl, k, hk, hL⟩ := F.exists_eq_of_onArc hi
  have hx' : |L.curve F.component (s + k) 0| ≤ F.radius := hL ▸ hx
  obtain ⟨hy, hne⟩ := F.straight _ hk hx'
  have hy' : L.curve F.component s 1 = F.height := hL ▸ hy
  have hder : ∀ l, deriv (fun r => L.curve F.component r l) s =
      deriv (fun r => L.curve F.component r l) (s + k) := fun l => by
    rw [← deriv_comp_add_const (f := fun r => L.curve F.component r l) (a := (k : ℝ))]
    exact congrArg (deriv · s) (funext fun r => by rw [L.curve_add_int])
  refine ⟨e0, ?_, hy', hder 0 ▸ hne, ?_⟩
  · rw [← e1, hy', e0, mul_comm]
  · rw [hder 1]
    exact (F.hasDerivAt_apply_one_of_abs_le hk hx').deriv

/-- Two points of the arc in one place of the projection: the factor vanishes there. -/
theorem IsTurnPair.zero_of_meets (hT : F.IsTurnPair a b) {i j : Fin L.numComponents} {s t : ℝ}
    (hi : F.OnArc i s) (hj : F.OnArc j t) (hne : ¬(i = j ∧ ∃ k : ℤ, t = s + k))
    (he : (F.bentLink θ d hd hf).shadow i s = (F.bentLink θ d hd hf).shadow j t) :
    L.curve i s 0 = L.curve j t 0 ∧ cos θ + d (L.curve i s 0) = 0 ∧
      F.radius < |L.curve i s 0| ∧ L.curve i s 1 ≠ L.curve j t 1 := by
  rw [F.shadow_bentLink_of_onArc hi, F.shadow_bentLink_of_onArc hj] at he
  obtain ⟨e0, e1⟩ := Prod.ext_iff.1 he
  change L.curve i s 0 = L.curve j t 0 at e0
  change (cos θ + d (L.curve i s 0)) * L.curve i s 1 =
    (cos θ + d (L.curve j t 0)) * L.curve j t 1 at e1
  rw [← e0] at e1
  have hy : L.curve i s 1 ≠ L.curve j t 1 := fun e => hne (L.eq_imp i j s t (by
    ext l
    fin_cases l
    exacts [e0, e, (F.apply_two_of_onArc hi).trans (F.apply_two_of_onArc hj).symm]))
  refine ⟨e0, ?_, ?_, hy⟩
  · by_contra hA
    exact hy (mul_left_cancel₀ hA e1)
  · by_contra hx
    obtain ⟨rfl, k, hk, hL⟩ := F.exists_eq_of_onArc hi
    obtain ⟨rfl, m, hm, hM⟩ := F.exists_eq_of_onArc hj
    rw [hL, hM] at e0 hy
    rw [hL] at hx
    have hs := hT.mem_Ioo_of_abs_le hk (not_lt.1 hx)
    have ht := hT.mem_Ioo_of_abs_le hm (e0 ▸ not_lt.1 hx)
    rcases hT.strictMonoOn_or_strictAntiOn (p := a) (q := b) hT.first_lt.le hT.lt_last.le
      (fun ha => lt_irrefl _ ha.1) (fun hb => lt_irrefl _ hb.2) with hmono | hmono <;>
      exact hy (by rw [hmono.injOn (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) e0])

/-- Where the zeros of the factor are simple and away from the turns the projection is immersed. -/
theorem IsTurnPair.deriv_shadow_bentLink_ne_zero (hT : F.IsTurnPair a b) (hL : L.IsGeneric)
    (hzero : F.HasSimpleZeros fun x => cos θ + d x) (i : Fin L.numComponents) (t : ℝ) :
    deriv ((F.bentLink θ d hd hf).shadow i) t ≠ 0 := by
  set A := fun x => cos θ + d x
  by_cases h : F.OnArc (L := L) i t
  swap
  · rw [F.deriv_shadow_bentLink_of_not_onArc h]
    exact hL.immersed i t
  rw [(F.hasDerivAt_shadow_bentLink_of_onArc h).deriv]
  intro h0
  obtain ⟨h0x, h0y⟩ := Prod.mk_eq_zero.1 h0
  rw [h0x, mul_zero, zero_mul, zero_add] at h0y
  obtain ⟨rfl, k, hk, hL'⟩ := F.exists_eq_of_onArc h
  have hder : ∀ l, deriv (fun r => L.curve F.component r l) t =
      deriv (fun r => L.curve F.component r l) (t + k) := fun l => by
    rw [← deriv_comp_add_const (f := fun r => L.curve F.component r l) (a := (k : ℝ))]
    exact congrArg (deriv · t) (funext fun r => by rw [L.curve_add_int])
  have hx0 : deriv (fun r => L.curve F.component r 0) (t + k) = 0 := hder 0 ▸ h0x
  have hA0 : A (L.curve F.component (t + k) 0) ≠ 0 := fun hA =>
    (hzero _ hk (by
      rcases (hT.deriv_eq_zero_iff _ hk).1 hx0 with e | e <;> rw [e]
      exacts [(hT.radius_lt_abs_left ⟨hT.first_lt, le_rfl⟩).1,
        (hT.radius_lt_abs_right ⟨le_rfl, hT.lt_last⟩).1]) hA).2 hx0
  rw [← hL'] at hA0
  have hy0 := (mul_eq_zero.1 h0y).resolve_left hA0
  have hc := ((L.smooth F.component).differentiable (by simp) t).hasDerivAt
  refine L.deriv_ne_zero F.component t ?_
  ext l
  have hl : deriv (fun r => L.curve F.component r l) t = deriv (L.curve F.component) t l :=
    ((EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp_hasDerivAt t hc).deriv
  fin_cases l
  · exact hl ▸ h0x
  · exact hl ▸ hy0
  · exact hl ▸ ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      ((F.eventually_onArc h).mono fun r hr => F.apply_two_of_onArc hr)).deriv

/-- Where the zeros of the factor are simple the arc crosses itself transversally. -/
theorem IsTurnPair.planeCross_ne_zero (hT : F.IsTurnPair a b)
    (hzero : F.HasSimpleZeros fun x => cos θ + d x) {p q : Fin L.numComponents × ℝ}
    (hpa : F.OnArc p.1 p.2) (hqa : F.OnArc q.1 q.2)
    (hne : ¬(p.1 = q.1 ∧ ∃ k : ℤ, q.2 = p.2 + k))
    (he : (F.bentLink θ d hd hf).shadow p.1 p.2 = (F.bentLink θ d hd hf).shadow q.1 q.2) :
    planeCross (deriv ((F.bentLink θ d hd hf).shadow p.1) p.2)
      (deriv ((F.bentLink θ d hd hf).shadow q.1) q.2) ≠ 0 := by
  set A := fun x => cos θ + d x
  obtain ⟨e0, hA, hx, hy⟩ := hT.zero_of_meets hpa hqa
    hne he
  rw [(F.hasDerivAt_shadow_bentLink_of_onArc hpa).deriv,
    (F.hasDerivAt_shadow_bentLink_of_onArc hqa).deriv, ← e0, hA, zero_mul, add_zero,
    zero_mul, add_zero]
  have hslope : ∀ {u : Fin L.numComponents × ℝ}, F.OnArc u.1 u.2 →
      L.curve u.1 u.2 0 = L.curve p.1 p.2 0 →
        deriv A (L.curve p.1 p.2 0) ≠ 0 ∧ deriv (fun s => L.curve u.1 s 0) u.2 ≠ 0 := by
    rintro ⟨i, t⟩ hu hux
    obtain ⟨rfl, k, hk, hc⟩ := F.exists_eq_of_onArc hu
    have hxk : L.curve F.component (t + k) 0 = L.curve p.1 p.2 0 := hc ▸ hux
    obtain ⟨h₁, h₂⟩ := hzero (t + k) hk (hxk ▸ hx) (hxk ▸ hA)
    refine ⟨hxk ▸ h₁, fun h0 => h₂ ?_⟩
    rw [← deriv_comp_add_const (f := fun r => L.curve F.component r 0) (a := (k : ℝ))] at *
    rw [← h0]
    exact congrArg (deriv · t) (funext fun r => by rw [L.curve_add_int])
  obtain ⟨hA', hpx⟩ := hslope hpa rfl
  obtain ⟨-, hqx⟩ := hslope hqa e0.symm
  simp only [planeCross]
  intro h0
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero hpx hqx) hA') (sub_ne_zero.2 hy.symm) ?_
  rw [← h0]
  simp only [A]
  ring

namespace IsClear

/-- A clear bend puts the projection in general position. -/
theorem isGeneric_bentLink (hT : F.IsTurnPair a b) (hL : L.IsGeneric)
    (hC : F.IsClear fun x => cos θ + d x) : (F.bentLink θ d hd hf).IsGeneric := by
  set A := fun x => cos θ + d x with hAdef
  refine ⟨hT.deriv_shadow_bentLink_ne_zero hL hC.zero, fun p q r hp hq hr hpq hpr => ?_,
    fun p q hp hq hne he => ?_⟩
  · have three : ∀ (p q r : Fin L.numComponents × ℝ), p.2 ∈ Ico (0 : ℝ) 1 → q.2 ∈ Ico (0 : ℝ) 1 →
        r.2 ∈ Ico (0 : ℝ) 1 →
        (F.bentLink θ d hd hf).shadow p.1 p.2 = (F.bentLink θ d hd hf).shadow q.1 q.2 →
        (F.bentLink θ d hd hf).shadow p.1 p.2 = (F.bentLink θ d hd hf).shadow r.1 r.2 →
        F.OnArc p.1 p.2 → p = q ∨ p = r ∨ q = r := by
      intro p q r hp hq hr hpq hpr hpa
      by_cases hqa : F.OnArc q.1 q.2 <;> by_cases hra : F.OnArc r.1 r.2
      · have ex : ∀ {u : Fin L.numComponents × ℝ}, F.OnArc u.1 u.2 → ∃ k : ℤ,
            u.1 = F.component ∧ u.2 + k ∈ Ioo F.first F.last ∧
              L.curve u.1 u.2 = L.curve F.component (u.2 + k) := fun hu => by
          obtain ⟨h₁, k, hk, h₂⟩ := F.exists_eq_of_onArc hu
          exact ⟨k, h₁, hk, h₂⟩
        obtain ⟨k, hp₁, hpk, hpc⟩ := ex hpa
        obtain ⟨l, hq₁, hql, hqc⟩ := ex hqa
        obtain ⟨m, hr₁, hrm, hrc⟩ := ex hra
        rw [F.shadow_bentLink_of_onArc hpa, F.shadow_bentLink_of_onArc hqa] at hpq
        rw [F.shadow_bentLink_of_onArc hpa, F.shadow_bentLink_of_onArc hra] at hpr
        have e₁ : L.curve F.component (p.2 + k) 0 = L.curve F.component (q.2 + l) 0 := by
          rw [← hpc, ← hqc]
          exact (Prod.ext_iff.1 hpq).1
        have e₂ : L.curve F.component (p.2 + k) 0 = L.curve F.component (r.2 + m) 0 := by
          rw [← hpc, ← hrc]
          exact (Prod.ext_iff.1 hpr).1
        rcases hT.eq_or_eq_or_eq hpk hql hrm e₁ e₂ with e | e | e
        · exact .inl (param_eq_of_mem_Ico hp hq ⟨hp₁.trans hq₁.symm, k - l, by push_cast; linarith⟩)
        · exact .inr (.inl (param_eq_of_mem_Ico hp hr
            ⟨hp₁.trans hr₁.symm, k - m, by push_cast; linarith⟩))
        · exact .inr (.inr (param_eq_of_mem_Ico hq hr
            ⟨hq₁.trans hr₁.symm, l - m, by push_cast; linarith⟩))
      · refine .inl (by_contra fun h => ?_)
        have hz := hT.zero_of_meets hpa hqa (fun e => h (param_eq_of_mem_Ico hp hq e)) hpq
        have := (F.top_of_meets hpa hra hpr).1
        linarith [hz.2.2.1, this ▸ F.abs_apply_zero_le hra]
      · refine .inr (.inl (by_contra fun h => ?_))
        have hz := hT.zero_of_meets hpa hra (fun e => h (param_eq_of_mem_Ico hp hr e)) hpr
        have := (F.top_of_meets hpa hqa hpq).1
        linarith [hz.2.2.1, this ▸ F.abs_apply_zero_le hqa]
      · refine .inr (.inr (param_eq_of_mem_Ico hq hr ?_))
        refine (hC.rest q.1 q.2 hqa (F.top_of_meets hpa hqa hpq).2.1).2 r.1 r.2 hra ?_
        rw [← F.shadow_bentLink_of_not_onArc (hd := hd) (hf := hf) hqa,
          ← F.shadow_bentLink_of_not_onArc (hd := hd) (hf := hf) hra]
        exact hpr.symm.trans hpq
    by_cases hpa : F.OnArc (L := L) p.1 p.2
    · exact three p q r hp hq hr hpq hpr hpa
    by_cases hqa : F.OnArc (L := L) q.1 q.2
    · rcases three q p r hq hp hr hpq.symm (hpq.symm.trans hpr) hqa with e | e | e
      exacts [.inl e.symm, .inr (.inr e), .inr (.inl e)]
    by_cases hra : F.OnArc (L := L) r.1 r.2
    · rcases three r p q hr hp hq hpr.symm (hpr.symm.trans hpq) hra with e | e | e
      exacts [.inr (.inl e.symm), .inr (.inr e.symm), .inl e]
    rw [F.shadow_bentLink_of_not_onArc hpa, F.shadow_bentLink_of_not_onArc hqa] at hpq
    rw [F.shadow_bentLink_of_not_onArc hpa, F.shadow_bentLink_of_not_onArc hra] at hpr
    exact hL.double p q r hp hq hr hpq hpr
  · have mixed : ∀ {p q : Fin L.numComponents × ℝ}, F.OnArc p.1 p.2 → ¬F.OnArc q.1 q.2 →
        (F.bentLink θ d hd hf).shadow p.1 p.2 = (F.bentLink θ d hd hf).shadow q.1 q.2 →
        planeCross (deriv ((F.bentLink θ d hd hf).shadow p.1) p.2)
          (deriv ((F.bentLink θ d hd hf).shadow q.1) q.2) ≠ 0 := by
      intro p q hpa hqa he
      obtain ⟨e0, ey, hy, hx', hy'⟩ := F.top_of_meets hpa hqa he
      rw [(F.hasDerivAt_shadow_bentLink_of_onArc hpa).deriv,
        F.deriv_shadow_bentLink_of_not_onArc hqa]
      have hq' : deriv (L.shadow q.1) q.2 =
          (deriv (fun s => L.curve q.1 s 0) q.2, deriv (fun s => L.curve q.1 s 1) q.2) :=
        (((contDiff_euclidean.1 (L.smooth q.1) 0).differentiable (by simp) _).hasDerivAt.prodMk
          ((contDiff_euclidean.1 (L.smooth q.1) 1).differentiable (by simp) _).hasDerivAt).deriv
      rw [hq', hy, hy']
      have h := (hC.rest q.1 q.2 hqa ey).1
      rw [← e0] at h
      simp only [planeCross]
      intro h0
      refine h ((mul_eq_zero.1 ?_).resolve_left hx')
      rw [← h0]
      ring
    by_cases hpa : F.OnArc (L := L) p.1 p.2 <;> by_cases hqa : F.OnArc (L := L) q.1 q.2
    · exact hT.planeCross_ne_zero hC.zero hpa hqa (fun e => hne (param_eq_of_mem_Ico hp hq e)) he
    · exact mixed hpa hqa he
    · intro h0
      refine mixed hqa hpa he.symm ?_
      simp only [planeCross] at h0 ⊢
      linarith
    · rw [F.deriv_shadow_bentLink_of_not_onArc hpa, F.deriv_shadow_bentLink_of_not_onArc hqa]
      rw [F.shadow_bentLink_of_not_onArc hpa, F.shadow_bentLink_of_not_onArc hqa] at he
      exact hL.transverse p q hp hq hne he

end IsClear

end FarArc

end Link

end Canon

end
