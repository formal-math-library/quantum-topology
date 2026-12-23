/-
Separating the times of the hits of a moving band.
-/
import Canon.Lemmas.Skein.Transparency.BandGermFamily
import Canon.Lemmas.Skein.Transparency.MovingBand
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Cardinality

/-!
# Separating the times of the hits

In a move of a band several hits may happen at one time.  Delaying the point of parameter `s` at
the time `u` by `δ χ(s) u (1 - u)`, with `χ` a periodic function taking distinct values at the
finitely many parameters of the hits and `δ` small, gives a move with the same ends and as many
hits, at pairwise distinct times.

## Main results

* `Skein.exists_cos_injOn`: a phase at which the cosine of period `1` separates finitely many
  parameters of `[0, 1)`.
* `Skein.IsBandMove.exists_separated`: a move with hits at distinct times.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-- For finitely many numbers in `[0, 1)` there is a phase `a` such that `s ↦ cos (2π (s - a))`
takes distinct values at them. -/
theorem exists_cos_injOn (T : Finset ℝ) (hT : ∀ s ∈ T, s ∈ Ico (0 : ℝ) 1) :
    ∃ a : ℝ, InjOn (fun s => Real.cos (2 * Real.pi * (s - a))) T := by
  have hcount : (⋃ s ∈ T, ⋃ s' ∈ T, range fun k : ℤ => (s + s' - k) / 2).Countable :=
    T.countable_toSet.biUnion fun s _ => T.countable_toSet.biUnion fun s' _ => countable_range _
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a ∉ ⋃ s ∈ T, ⋃ s' ∈ T, range fun k : ℤ => (s + s' - k) / 2 := by
    by_contra hall
    push Not at hall
    exact Cardinal.not_countable_real (hcount.mono fun x _ => hall x)
  refine ⟨a, fun s hs s' hs' h => ?_⟩
  obtain ⟨k, hk⟩ := Real.cos_eq_cos_iff.1 h
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  rcases hk with hk | hk
  · have e : s' = s + k := by
      refine mul_left_cancel₀ hpi ?_
      linarith
    have h1 := hT s hs
    have h2 := hT s' hs'
    have hk0 : k = 0 := by
      have l1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [h2.2, h1.1]
      have l2 : ((-1 : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith [h2.1, h1.2]
      have l1' : k < 1 := by exact_mod_cast l1
      have l2' : -1 < k := by exact_mod_cast l2
      omega
    simp [e, hk0]
  · have e : a = (s + s' - k) / 2 := by
      have : 2 * Real.pi * (2 * a) = 2 * Real.pi * (s + s' - k) := by linarith
      linarith [mul_left_cancel₀ hpi this]
    refine absurd ?_ ha
    simp only [mem_iUnion, mem_range]
    exact ⟨s, hs, s', hs', k, e.symm⟩

/-- The delayed time: at the time `u` the point of parameter `s` is where it was at the time
`u + d χ(s) u (1 - u)`. -/
def delayedTime (a d u s : ℝ) : ℝ :=
  u + d * Real.cos (2 * Real.pi * (s - a)) * (u * (1 - u))

/-- The delayed time is smooth in all its variables. -/
theorem contDiff_delayedTime (a : ℝ) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => delayedTime a x.1 x.2.1 x.2.2 := by
  unfold delayedTime
  fun_prop

/-- The delayed time has period `1` in the parameter. -/
theorem delayedTime_add_one (a d u s : ℝ) : delayedTime a d u (s + 1) = delayedTime a d u s := by
  simp only [delayedTime]
  rw [show 2 * Real.pi * (s + 1 - a) = 2 * Real.pi * (s - a) + 2 * Real.pi by ring,
    Real.cos_add_two_pi]

/-- For `|d| < 1` the delayed time is strictly increasing on `[0, 1]`. -/
theorem delayedTime_lt {a d s u v : ℝ} (hd : |d| < 1) (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u < v) :
    delayedTime a d u s < delayedTime a d v s := by
  set c := d * Real.cos (2 * Real.pi * (s - a)) with hc
  have hcb : |c| < 1 := by
    rw [hc, abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg d) (Real.abs_cos_le_one _)) hd
  have hw : |1 - u - v| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hm : |c * (1 - u - v)| < 1 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg c) hw) hcb
  have : delayedTime a d v s - delayedTime a d u s = (v - u) * (1 + c * (1 - u - v)) := by
    simp only [delayedTime, hc]
    ring
  have : 0 < (v - u) * (1 + c * (1 - u - v)) :=
    mul_pos (sub_pos.2 huv) (by linarith [(abs_lt.1 hm).1])
  linarith

/-- For `|d| < 1` the delayed time maps `[0, 1]` into itself. -/
theorem delayedTime_mem {a d s u : ℝ} (hd : |d| < 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    delayedTime a d u s ∈ Icc (0 : ℝ) 1 := by
  have h0 : delayedTime a d 0 s = 0 := by simp [delayedTime]
  have h1 : delayedTime a d 1 s = 1 := by simp [delayedTime]
  constructor
  · rcases hu.1.eq_or_lt with e | l
    · rw [← e, h0]
    · rw [← h0]
      exact (delayedTime_lt hd le_rfl hu.2 l).le
  · rcases hu.2.eq_or_lt with e | l
    · rw [e, h1]
    · rw [← h1]
      exact (delayedTime_lt hd hu.1 le_rfl l).le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {n : ℕ}
  {b : Fin n → ℝ × ℝ → M} {i₀ : Fin n} {F : ℝ → ℝ × ℝ → M} {Q : Fin n → Prop}
  {S : Finset (ℝ × ℝ)}

/-- **Separation of the times.**  A move of a band can be replaced by one with the same ends and
as many hits, no two of them at the same time. -/
theorem IsBandMove.exists_separated (h : IsBandMove I b i₀ F Q S) :
    ∃ (F' : ℝ → ℝ × ℝ → M) (S' : Finset (ℝ × ℝ)), IsBandMove I b i₀ F' Q S' ∧
      F' 0 = F 0 ∧ F' 1 = F 1 ∧ S'.card = S.card ∧ InjOn Prod.fst (S' : Set (ℝ × ℝ)) := by
  classical
  obtain ⟨a, ha⟩ := exists_cos_injOn (S.image Prod.snd) fun s hs => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hs
    exact ((h.mem_iff p).1 hp).2.1
  -- the deformation
  set G : ℝ → ℝ → ℝ × ℝ → M := fun d u q => F (delayedTime a d u q.1) q with hG
  have hGs : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) I ∞
      fun x : (ℝ × ℝ) × (ℝ × ℝ) => G x.1.1 x.1.2 x.2 := by
    have h1 : ContDiff ℝ ∞ fun x : (ℝ × ℝ) × (ℝ × ℝ) =>
        (delayedTime a x.1.1 x.1.2 x.2.1, x.2) :=
      ((contDiff_delayedTime a).comp (f := fun x : (ℝ × ℝ) × (ℝ × ℝ) => (x.1.1, x.1.2, x.2.1))
        (by fun_prop)).prodMk contDiff_snd
    exact h.smooth.comp (contMDiff_iff_contDiff.2 h1)
  have hGp : ∀ d u s t, G d u (s + 1, t) = G d u (s, t) := fun d u s t => by
    simp only [hG, delayedTime_add_one]
    exact h.periodic _ s t
  have hG0 : ∀ u, G 0 u = F u := fun u => by
    funext q
    simp [hG, delayedTime]
  obtain ⟨ε, hε, hgerm⟩ := exists_pos_forall_isBandGerm_deform hGs hGp fun u hu => by
    rw [hG0]
    exact h.germ u hu
  -- a small delay
  set gaps : Finset ℝ := insert (1 : ℝ)
    (((S ×ˢ S).filter fun z => z.1.1 ≠ z.2.1).image fun z => |z.1.1 - z.2.1|) with hgaps
  have hgne : gaps.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  have hg0 : 0 < gaps.min' hgne := by
    refine (Finset.lt_min'_iff _ _).2 fun x hx => ?_
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact one_pos
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
      exact abs_pos.2 (sub_ne_zero.2 (Finset.mem_filter.1 hz).2)
  set d := min ε (gaps.min' hgne) / 2 with hd
  have hdpos : 0 < d := by
    rw [hd]
    exact half_pos (lt_min hε hg0)
  have hdε : |d| ≤ ε := by
    rw [abs_of_pos hdpos, hd]
    linarith [min_le_left ε (gaps.min' hgne)]
  have hdgap : ∀ x ∈ gaps, d < x := fun x hx => by
    have := Finset.min'_le gaps x hx
    rw [hd]
    linarith [min_le_right ε (gaps.min' hgne)]
  have hd1 : |d| < 1 := by
    rw [abs_of_pos hdpos]
    exact hdgap 1 (Finset.mem_insert_self _ _)
  have hcore : coreMap (G d) = coreMap F ∘ fun q : ℝ × ℝ => (delayedTime a d q.1 q.2, q.2) := rfl
  have hcont : ∀ s, Continuous fun u => delayedTime a d u s := fun s => by
    unfold delayedTime
    fun_prop
  -- the new times of the hits
  have hex : ∀ p : ℝ × ℝ, p ∈ S → ∃ v ∈ Icc (0 : ℝ) 1, delayedTime a d v p.2 = p.1 := by
    intro p hp
    have hu := ((h.mem_iff p).1 hp).1
    refine intermediate_value_Icc zero_le_one (hcont p.2).continuousOn ?_
    simpa [delayedTime] using hu
  choose! v hv hvt using hex
  have hend : ∀ u, u = 0 ∨ u = 1 → G d u = F u := fun u hu => by
    funext q
    rcases hu with rfl | rfl <;> simp [hG, delayedTime]
  refine ⟨G d, S.image fun p => (v p, p.2), ⟨?_, hGp d, fun u hu => hgerm d hdε u hu, ?_, ?_,
    fun p => ?_, fun u hu s i r hi heq => ?_, fun u hu s hs i r hi heq => ?_⟩,
    hend 0 (Or.inl rfl), hend 1 (Or.inr rfl), Finset.card_image_of_injOn ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (((d, p.1) : ℝ × ℝ), p.2) := by fun_prop
    exact hGs.comp (contMDiff_iff_contDiff.2 h1)
  · rw [hend 0 (Or.inl rfl)]
    exact h.start
  · rw [hend 1 (Or.inr rfl)]
    exact h.stop
  · rw [Finset.mem_image]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨-, hs, i, hi, r, heq⟩ := (h.mem_iff q).1 hq
      refine ⟨hv q hq, hs, i, hi, r, ?_⟩
      rw [hcore, Function.comp_apply]
      simp only [hvt q hq]
      exact heq
    · rintro ⟨hu, hs, i, hi, r, heq⟩
      have hq : (delayedTime a d p.1 p.2, p.2) ∈ S :=
        (h.mem_iff _).2 ⟨delayedTime_mem hd1 hu, hs, i, hi, r, heq⟩
      refine ⟨_, hq, Prod.ext ?_ rfl⟩
      have e := hvt _ hq
      simp only at e ⊢
      have hv' := hv _ hq
      rcases lt_trichotomy (v (delayedTime a d p.1 p.2, p.2)) p.1 with l | l | l
      · exact absurd e (delayedTime_lt hd1 hv'.1 hu.2 l).ne
      · exact l
      · exact absurd e (delayedTime_lt hd1 hu.1 hv'.2 l).ne'
  · exact h.allowed _ (delayedTime_mem hd1 hu) s i r hi heq
  · set c := Real.cos (2 * Real.pi * (s - a)) with hc
    have hτ : Differentiable ℝ fun q : ℝ × ℝ => delayedTime a d q.1 q.2 := by
      unfold delayedTime
      fun_prop
    set L := (fderiv ℝ (fun q : ℝ × ℝ => delayedTime a d q.1 q.2) (u, s)).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ) with hL
    have hΨ : HasFDerivAt (fun q : ℝ × ℝ => (delayedTime a d q.1 q.2, q.2)) L (u, s) :=
      (hτ (u, s)).hasFDerivAt.prodMk hasFDerivAt_snd
    have hm : 0 < 1 + d * c * (1 - 2 * u) := by
      have h2 : |1 - 2 * u| ≤ 1 := abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have h3 : |d * c * (1 - 2 * u)| < 1 := by
        rw [abs_mul, abs_mul]
        refine lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) h2) ?_
        exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg d) (Real.abs_cos_le_one _)) hd1
      linarith [(abs_lt.1 h3).1]
    have hL1 : (L (1, 0)).1 = 1 + d * c * (1 - 2 * u) := by
      have hline : HasDerivAt (fun x : ℝ => ((x, s) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) u :=
        (hasDerivAt_id u).prodMk (hasDerivAt_const u s)
      have d1 : HasDerivAt (fun x : ℝ => delayedTime a d x s)
          (fderiv ℝ (fun q : ℝ × ℝ => delayedTime a d q.1 q.2) (u, s) (1, 0)) u :=
        HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => ((x, s) : ℝ × ℝ)) u (hτ (u, s)).hasFDerivAt
          hline
      have d2 : HasDerivAt (fun x : ℝ => x + d * c * (x * (1 - x)))
          (1 + d * c * (1 * (1 - u) + u * (-1))) u :=
        (hasDerivAt_id' u).add
          (((hasDerivAt_id' u).mul ((hasDerivAt_id' u).const_sub 1)).const_mul (d * c))
      have e := d1.unique d2
      rw [hL, ContinuousLinearMap.prod_apply, e]
      ring
    refine IsTransverseHit.comp h.smooth hΨ (fun w => ?_) hcore
      (h.transverse _ (delayedTime_mem hd1 hu) s hs i r hi heq)
    set x := (w.1 - (L (0, w.2)).1) / (1 + d * c * (1 - 2 * u)) with hx
    refine ⟨(x, w.2), ?_⟩
    have e : ((x, w.2) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) + (0, w.2) := by simp
    rw [e, map_add, map_smul]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hL1, hx]
      field_simp
      ring
    · simp [hL]
  · intro p hp q hq e
    simp only [Prod.mk.injEq] at e
    refine Prod.ext ?_ e.2
    rw [← hvt p hp, ← hvt q hq, e.1, e.2]
  · rw [Finset.coe_image]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ e
    simp only at e
    have e1 := hvt p hp
    have e2 := hvt q hq
    simp only [delayedTime, ← e] at e2
    simp only [delayedTime] at e1
    have hbd : |p.1 - q.1| ≤ d := by
      have hp' : |v p * (1 - v p)| ≤ 1 / 2 := by
        obtain ⟨l, u⟩ := hv p hp
        rw [abs_le]
        constructor <;> nlinarith
      have c1 := Real.abs_cos_le_one (2 * Real.pi * (p.2 - a))
      have c2 := Real.abs_cos_le_one (2 * Real.pi * (q.2 - a))
      have key : p.1 - q.1 = d * (v p * (1 - v p)) *
          (Real.cos (2 * Real.pi * (p.2 - a)) - Real.cos (2 * Real.pi * (q.2 - a))) := by
        nlinarith [e1, e2]
      rw [key, abs_mul, abs_mul, abs_of_pos hdpos]
      have c3 := abs_sub (Real.cos (2 * Real.pi * (p.2 - a))) (Real.cos (2 * Real.pi * (q.2 - a)))
      calc d * |v p * (1 - v p)| * |Real.cos (2 * Real.pi * (p.2 - a)) -
            Real.cos (2 * Real.pi * (q.2 - a))| ≤ d * (1 / 2) * 2 := by
              gcongr
              linarith
        _ = d := by ring
    have hpq : p.1 = q.1 := by
      by_contra hne
      have := hdgap |p.1 - q.1| (Finset.mem_insert_of_mem (Finset.mem_image.2
        ⟨(p, q), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hq⟩, hne⟩, rfl⟩))
      linarith
    have hv0 : v p * (1 - v p) ≠ 0 := by
      intro hz
      rcases mul_eq_zero.1 hz with z | z
      · have := (h.fst_mem_Ioo hp).1
        rw [← hvt p hp, z] at this
        simp [delayedTime] at this
      · have := (h.fst_mem_Ioo hp).2
        rw [← hvt p hp, show v p = 1 by linarith] at this
        simp [delayedTime] at this
    have hcos : Real.cos (2 * Real.pi * (p.2 - a)) = Real.cos (2 * Real.pi * (q.2 - a)) := by
      refine mul_right_cancel₀ hv0 (mul_left_cancel₀ hdpos.ne' ?_)
      linarith [e1, e2, hpq]
    have hs : p.2 = q.2 := ha (Finset.mem_image.2 ⟨p, hp, rfl⟩) (Finset.mem_image.2 ⟨q, hq, rfl⟩)
      hcos
    exact Prod.ext e hs

end Skein
