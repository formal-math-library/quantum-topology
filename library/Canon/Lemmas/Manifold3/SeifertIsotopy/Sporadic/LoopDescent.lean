/-
A knot with one low and one high stretch over a loop goes into a level.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.LayeredStretch
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.MovingKnot
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.PeriodicGlue
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.TurnedStretch

/-!
# A minimum and a maximum over a loop

A knot falls through a slab, dips below it, rises through it, turns above it and is back. Both
turns are moved into the slab, where their feet run along two curves of the level from a crossing
back to it. If these deform off the crossing to curves which turn, with the time, into a simple
loop through it, then the knot deforms to one over the loop and so into the level.

## Main results

* `Manifold3.SeifertIsotopy.Thin.exists_monotone_degree_one`
* `Manifold3.SeifertIsotopy.Thin.exists_isotopic_level_of_loop_homotopy`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- A monotone function from `0` to `1`, constant at the ends of a window of length one, continues
to a monotone one of degree one. -/
theorem exists_monotone_degree_one {f : ℝ → ℝ} {A p q : ℝ} (hf : ContDiff ℝ ∞ f) (hm : Monotone f)
    (hp : A < p) (hq : q < A + 1) (hl : ∀ u ≤ p, f u = 0) (hr : ∀ u, q ≤ u → f u = 1) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ u, ρ (u + 1) = ρ u + 1) ∧ Monotone ρ ∧
      (∀ u, ρ u = f (A + Int.fract (u - A)) + (⌊u - A⌋ : ℝ)) ∧
      ∀ u ∈ Ioo A (A + 1), deriv ρ u = deriv f u := by
  have hfI : ∀ u, f u ∈ Icc (0 : ℝ) 1 := fun u => by
    constructor
    · rcases le_total u p with h1 | h1
      · rw [hl u h1]
      · exact hl p le_rfl ▸ hm h1
    · rcases le_total q u with h1 | h1
      · rw [hr u h1]
      · exact hr q le_rfl ▸ hm h1
  set ρ : ℝ → ℝ := fun u => f (A + Int.fract (u - A)) + (⌊u - A⌋ : ℝ)
  have hev : ∀ u ∈ Ioo A (A + 1), ∀ n : ℤ, ρ =ᶠ[𝓝 (u + n)] fun v => f (v - n) + n :=
    fun u hu n => by
      filter_upwards [Ioo_mem_nhds (show A + n < u + n by linarith [hu.1])
        (show u + n < A + n + 1 by linarith [hu.2])] with v hv
      have hfl : ⌊v - A⌋ = n :=
        Int.floor_eq_iff.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
      simp only [ρ, Int.fract, hfl]
      rw [show A + (v - A - n) = v - n by ring]
  refine ⟨ρ, contDiff_iff_contDiffAt.2 fun u => ?_, fun u => ?_, fun u v huv => ?_, fun u => rfl,
    fun u hu => ?_⟩
  · set n := ⌊u - A⌋
    have h1 := Int.floor_le (u - A)
    have h2 := Int.lt_floor_add_one (u - A)
    rcases h1.eq_or_lt with h0 | h0
    · refine (contDiffAt_const (c := (n : ℝ))).congr_of_eventuallyEq ?_
      have hn : (n : ℝ) = u - A := h0
      filter_upwards [Ioo_mem_nhds (show u - min (1 / 2) (A + 1 - q) < u by
          linarith [lt_min one_half_pos (show 0 < A + 1 - q by linarith)])
        (show u < u + min (1 / 2) (p - A) by
          linarith [lt_min one_half_pos (show 0 < p - A by linarith)])] with v hv
      obtain ⟨hv1, hv2⟩ := hv
      have h3 := min_le_left (1 / 2) (A + 1 - q)
      have h4 := min_le_right (1 / 2) (A + 1 - q)
      have h5 := min_le_left (1 / 2) (p - A)
      have h6 := min_le_right (1 / 2) (p - A)
      rcases le_or_gt u v with hle | hgt
      · have hfl : ⌊v - A⌋ = n := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
        simp only [ρ, Int.fract, hfl]
        rw [hl _ (by linarith), zero_add]
      · have hfl : ⌊v - A⌋ = n - 1 :=
          Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
        simp only [ρ, Int.fract, hfl]
        push_cast
        rw [hr _ (by linarith)]
        ring
    · have hu : u - n ∈ Ioo A (A + 1) := ⟨by linarith, by linarith⟩
      have h := hev _ hu n
      rw [sub_add_cancel] at h
      exact ((hf.comp (contDiff_id.sub contDiff_const)).add contDiff_const).contDiffAt
        |>.congr_of_eventuallyEq h
  · simp only [ρ, show u + 1 - A = u - A + 1 by ring, Int.fract_add_one, Int.floor_add_one]
    push_cast
    ring
  · rcases (Int.floor_mono (show u - A ≤ v - A by linarith)).eq_or_lt with he | he
    · simp only [ρ, Int.fract, he]
      linarith [hm (show A + (u - A - (⌊v - A⌋ : ℝ)) ≤ A + (v - A - (⌊v - A⌋ : ℝ)) by linarith)]
    · have he' : (⌊u - A⌋ : ℝ) + 1 ≤ (⌊v - A⌋ : ℝ) := by exact_mod_cast he
      simp only [ρ]
      linarith [(hfI (A + Int.fract (u - A))).2, (hfI (A + Int.fract (v - A))).1]
  · have h := hev u hu 0
    simp only [Int.cast_zero, add_zero, sub_zero] at h
    exact h.deriv_eq

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {γ : ℝ → M} {h : M → ℝ} {Θ : ℝ → M → M} {t₀ t₁ T c d : ℝ}

/-- **A knot with two turns over a loop goes into the level.** The knot falls through the slab on
`[A₀, A₁]`, rises on `[B₁, A₂]` and falls again from `B₂ = A₀ + 1`. The curves `W` and `W'` deform
off their common outer end, with fixed germs there, to the first curve of the family `Tw`, which
ends at the simple loop `D` and stays embedded at that end. -/
theorem exists_isotopic_level_of_loop_homotopy
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (hper : Periodic γ 1)
    (hγi : ∀ s r, γ s = γ r → ∃ k : ℤ, r = s + k) (hγ' : ∀ s, curveVelocity γ s ≠ 0)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hΘ : IsKnotFlow h γ Θ c d)
    (hfin : (range γ ∩ h ⁻¹' {T}).Finite)
    {A₀ A₁ B₁ A₂ B₂ B₃ ζ : ℝ} {W W' : ℝ → M}
    (hP : IsTurnPair h γ Θ t₀ t₁ T A₁ B₁ A₂ B₂ W W')
    (hc : c ≤ t₀) (ht : t₀ < t₁) (hd : t₁ ≤ d) (hT : 2 * T = t₀ + t₁)
    (hA : A₀ < A₁) (hBA : B₁ < A₂) (hB₂ : B₂ = A₀ + 1) (hB₃ : B₃ = A₁ + 1)
    (hfall : ∀ u ∈ Icc A₀ A₁, deriv (h ∘ γ) u < 0) (hA₀ : h (γ A₀) = t₁)
    (hrise : ∀ u ∈ Icc B₁ A₂, 0 < deriv (h ∘ γ) u)
    (hfall' : ∀ u ∈ Icc B₂ B₃, deriv (h ∘ γ) u < 0)
    (hζ : 0 < ζ) (hζ1 : ζ < 1) {D : ℝ → M} (hD : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ D)
    (hDper : Periodic D 4) (hDt : ∀ r, h (D r) = T) (hD' : ∀ r, curveVelocity D r ≠ 0)
    (hDinj : ∀ u v, D u = D v → ∃ k : ℤ, v = u + 4 * k)
    {Tw : ℝ × ℝ → M} (hTw : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ Tw) (hTwt : ∀ z, h (Tw z) = T)
    (hTw1 : ∀ r, Tw (1, r) = D r)
    (hTwend : ∀ s, Tw (s, -1) = W (-1) ∧ Tw (s, 3) = W (-1))
    (hTwoff : ∀ s, ∀ r ∈ Ioo (-1 : ℝ) 3, Tw (s, r) ≠ W (-1))
    (hTwinj : ∀ s, InjOn (fun r => Tw (s, r)) (Icc (-1) (-1 + ζ)) ∧
      InjOn (fun r => Tw (s, r)) (Icc (3 - ζ) 3))
    (hTwv : ∀ s, ∀ r ∈ Icc (-1 : ℝ) (-1 + ζ) ∪ Icc (3 - ζ) 3,
      curveVelocity (fun t => Tw (s, t)) r ≠ 0)
    (hTwl : ∀ r ∈ Icc (-1 : ℝ) (-1 + ζ), Tw (0, r) = W r)
    (hTwr : ∀ r ∈ Icc (1 - ζ) 1, Tw (0, 2 + r) = W' r)
    {H : ℝ × ℝ → M} (hH : ContinuousOn H (Icc 0 1 ×ˢ Icc (-1) 3))
    (hHt : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 3, h (H z) = T)
    (hHl : ∀ r ∈ Icc (-1 : ℝ) 1, H (0, r) = W r)
    (hHr : ∀ r ∈ Icc (-1 : ℝ) 1, H (0, 2 + r) = W' r)
    (hH1 : ∀ r ∈ Icc (-1 : ℝ) 3, H (1, r) = Tw (0, r))
    (hHend : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (-1 : ℝ) 3, r ≤ -1 + ζ ∨ 3 - ζ ≤ r →
      H (s, r) = Tw (0, r))
    (hHoff : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Ioo (-1 : ℝ) 3, H (s, r) ≠ W (-1)) :
    ∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Homeomorph.IsotopicThrough ⊤ f.toHomeomorph 1 ∧
      range (f ∘ γ) ⊆ h ⁻¹' {T} := by
  classical
  obtain ⟨-, hAB₁, hAB₂, ⟨hA₁t, hB₁t⟩, ⟨hA₂t, hB₂t⟩, -, -, -, -, -, -, hWl, -, -, hWr', -, -⟩ :=
    id hP
  have hγc := hγ.continuous
  have hgh : Continuous (h ∘ γ) := hh.continuous.comp hγc
  have hTI : T ∈ Icc c d := ⟨by linarith, by linarith⟩
  have hcd : Icc t₀ t₁ ⊆ Icc c d := Icc_subset_Icc hc hd
  have hanti : StrictAntiOn (h ∘ γ) (Icc A₀ A₁) := strictAntiOn_of_deriv_neg (convex_Icc _ _)
    hgh.continuousOn fun u hu => hfall u (interior_subset hu)
  have hfootA : ∀ u ∈ Icc A₀ A₁, levelProj h Θ T (γ u) = W (-1) := fun u hu => by
    rw [hWl]
    exact hΘ.levelProj_eq_of_mem hh.continuous hγc hfin hTI (fun r hr => hcd
      ⟨hA₁t ▸ hanti.antitoneOn hr (right_mem_Icc.2 hA.le) hr.2,
        hA₀ ▸ hanti.antitoneOn (left_mem_Icc.2 hA.le) hr hr.1⟩) hu (right_mem_Icc.2 hA.le)
  -- a window that begins inside the fall
  set A := (A₀ + A₁) / 2
  obtain ⟨hA₀A, hAA₁⟩ : A₀ < A ∧ A < A₁ := ⟨by simp only [A]; linarith, by simp only [A]; linarith⟩
  have hAt : h (γ A) ∈ Ioo t₀ t₁ :=
    ⟨hA₁t ▸ hanti ⟨hA₀A.le, hAA₁.le⟩ (right_mem_Icc.2 hA.le) hAA₁,
      hA₀ ▸ hanti (left_mem_Icc.2 hA.le) ⟨hA₀A.le, hAA₁.le⟩ hA₀A⟩
  obtain ⟨f, ν, p, m, a₁, q, p', b₁, m', q', hf, ⟨hAp, hpA, hpm, hma, haq, hBq, hqp, hpA', hpb,
    hbm, hmq, hBq', hqB⟩, hfix, hheight, ⟨hneg, hpos, hneg', hpa, hqb⟩, ⟨hνs, hνmono, hνmem, hνl,
    hνr, hνm, hνm', hνa, hνb⟩, hX⟩ :=
    exists_turned_stretch hh.continuous hγc hper hΘ hfin hP hc ht hd hT hAA₁ hBA
      (show B₂ < A + 1 by linarith) le_rfl
      (fun u hu => hfall u ⟨hA₀A.le.trans hu.1, hu.2⟩) hAt.2.le hrise
      (fun u hu => hfall' u ⟨hu.1, by linarith [hu.2]⟩) (by rw [hper A]; exact hAt.1.le) hζ
  set O := Ioo A (A + 1)
  set φ : ℝ → ℝ := fun u => h (f (γ u)) - T
  have hK : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (f ∘ γ) := f.contMDiff.comp hγ
  have hφs : ContDiff ℝ ∞ φ := (hh.comp hK).contDiff.sub contDiff_const
  have hdφ : ∀ u, deriv φ u = deriv (fun r => h (f (γ r))) u := fun u => deriv_sub_const _
  have hφper : Periodic φ 1 := fun u => by simp only [φ, hper u]
  have hfixA : ∀ u ∈ Ioo (q' - 1) p, f (γ u) = γ u := fun u hu => by
    rcases lt_or_ge u A with h1 | h1
    · rw [← hper u]
      exact hfix (u + 1) ⟨by linarith [hu.1], by linarith⟩ (fun h => by linarith [h.2, hu.1])
        fun h => by linarith [h.2, hu.1]
    · exact hfix u ⟨h1, by linarith [hu.2]⟩ (fun h => by linarith [h.1, hu.2])
        fun h => by linarith [h.1, hu.2]
  have hAmem : A ∈ Ioo (q' - 1) p := ⟨by linarith, hAp⟩
  set δ := (t₁ - t₀) / 2
  have hB' : IsBandFlow h Θ T δ :=
    hΘ.isBandFlow (by simp only [δ]; linarith) (by simp only [δ]; linarith)
      (by simp only [δ]; linarith)
  have hwin : ∀ u : ℝ, A + Int.fract (u - A) ∈ Ico A (A + 1) := fun u =>
    ⟨by linarith [Int.fract_nonneg (u - A)], by linarith [Int.fract_lt_one (u - A)]⟩
  have hshift : ∀ u : ℝ, u = A + Int.fract (u - A) + (⌊u - A⌋ : ℤ) := fun u => by
    linarith [Int.fract_add_floor (u - A)]
  have hφwin : ∀ u, φ u = φ (A + Int.fract (u - A)) := fun u => by
    conv_lhs => rw [hshift u]
    simpa using hφper.int_mul ⌊u - A⌋ (A + Int.fract (u - A))
  have hslab : ∀ u ∈ Ico A (A + 1), h (f (γ u)) ∈ Ioo t₀ t₁ := fun u hu => by
    rcases hu.1.eq_or_lt with h1 | h1
    · rw [← h1, hfixA A hAmem]
      exact hAt
    · exact hheight u ⟨h1, hu.2⟩
  have hφδ : ∀ u, |φ u| < δ := fun u => by
    obtain ⟨h1, h2⟩ := hslab _ (hwin u)
    rw [hφwin, abs_lt]
    constructor <;> simp only [φ, δ] <;> linarith
  have hsm : StrictMonoOn φ (Icc m m') := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    hφs.continuous.continuousOn fun u hu => by
      rw [interior_Icc] at hu
      exact hdφ u ▸ hpos u hu
  have han : StrictAntiOn φ (Icc A m) := strictAntiOn_of_deriv_neg (convex_Icc _ _)
    hφs.continuous.continuousOn fun u hu => by
      rw [interior_Icc] at hu
      exact hdφ u ▸ hneg u hu
  have han' : StrictAntiOn φ (Icc m' (A + 1)) := strictAntiOn_of_deriv_neg (convex_Icc _ _)
    hφs.continuous.continuousOn fun u hu => by
      rw [interior_Icc] at hu
      exact hdφ u ▸ hneg' u hu
  -- where the parameter is at an end
  have hνflat : ∀ {x y z : ℝ}, x < y → y < z → ν x = ν z → deriv ν y = 0 :=
      fun {x y z} h1 h2 he => by
    refine (Filter.EventuallyEq.deriv_eq (f := fun _ => ν x) ?_).trans (deriv_const _ _)
    filter_upwards [Ioo_mem_nhds h1 h2] with v hv
    exact le_antisymm ((hνmono hv.2.le).trans_eq he.symm) (hνmono hv.1.le)
  have hνlow : -1 < ν m := (hνmem m).1.lt_of_ne fun he => hνm.ne' (IsLocalMin.deriv_eq_zero
    (Filter.Eventually.of_forall fun v => he ▸ (hνmem v).1))
  have hνhigh : ν m' < 3 := (hνmem m').2.lt_of_ne fun he => hνm'.ne' (IsLocalMax.deriv_eq_zero
    (Filter.Eventually.of_forall fun v => he.symm ▸ (hνmem v).2))
  have hνmid : ∀ v ∈ Icc m m', ν v ∈ Ioo (-1 : ℝ) 3 := fun v hv =>
    ⟨hνlow.trans_le (hνmono hv.1), (hνmono hv.2).trans_lt hνhigh⟩
  -- the feet
  set X : ℝ → M := fun u => levelProj h Θ T (f (γ u))
  have hXs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ X :=
    (hΘ.smooth.comp ((contMDiff_const.sub hh).prodMk contMDiff_id)).comp hK
  have hXt : ∀ u ∈ O, h (X u) = T := fun u hu =>
    hΘ.height_levelProj hTI (hcd (Ioo_subset_Icc_self (hheight u hu)))
  have hbase : ∀ u, (f ∘ γ) u = Θ (φ u) (X u) := fun u => by
    simp only [φ, X, comp_apply]
    rw [levelProj, ← hΘ.map_add, sub_add_sub_cancel, sub_self, hΘ.map_zero]
  have hXH : ∀ u ∈ O, X u = H (0, ν u) := fun u hu => by
    rcases le_total (ν u) 1 with h1 | h1
    · exact ((hX u hu).1 h1).trans (hHl _ ⟨(hνmem u).1, h1⟩).symm
    · rw [show ν u = 2 + (ν u - 2) by ring, hHr _ ⟨by linarith, by linarith [(hνmem u).2]⟩]
      exact (hX u hu).2 h1
  have hgerm : ∀ u ∈ O, ν u ≤ -1 + ζ ∨ 3 - ζ ≤ ν u → Tw (0, ν u) = X u := fun u hu h1 => by
    rcases h1 with h1 | h1
    · rw [hTwl _ ⟨(hνmem u).1, h1⟩]
      exact ((hX u hu).1 (by linarith)).symm
    · rw [show X u = _ from (hX u hu).2 (by linarith),
        ← hTwr (ν u - 2) ⟨by linarith, by linarith [(hνmem u).2]⟩, add_sub_cancel]
  have hXA : X A = W (-1) := by
    simp only [X, hfixA A hAmem]
    exact hfootA A ⟨hA₀A.le, hAA₁.le⟩
  -- the middle pass
  obtain ⟨a', haI, hνa'⟩ : ∃ a' ∈ Ioo a₁ q, ν a' < -1 + ζ := by
    obtain ⟨r, hr1, hr2⟩ := ((hνs.continuous.continuousAt.eventually
      (gt_mem_nhds hνa.2)).filter_mono (nhdsWithin_le_nhds (s := Ioi a₁))).and
      (Ioo_mem_nhdsGT haq) |>.exists
    exact ⟨r, hr2, hr1⟩
  obtain ⟨b', hbI, hνb'⟩ : ∃ b' ∈ Ioo p' b₁, 3 - ζ < ν b' := by
    obtain ⟨r, hr1, hr2⟩ := ((hνs.continuous.continuousAt.eventually
      (lt_mem_nhds hνb.1)).filter_mono (nhdsWithin_le_nhds (s := Iio b₁))).and
      (Ioo_mem_nhdsLT hpb) |>.exists
    exact ⟨r, hr2, hr1⟩
  obtain ⟨a₂, ha₂, ha₂'⟩ := exists_between haI.1
  obtain ⟨b₂, hb₂', hb₂⟩ := exists_between hbI.2
  have hma₂ : m < a₂ := hma.trans ha₂
  have hb₂m : b₂ < m' := hb₂.trans hbm
  have hab₂ : a₂ < b₂ := by linarith [haI.2, hbI.1]
  have hIO : Icc a₂ b₂ ⊆ O := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hfeet : ∀ r ∈ Ico A (A + 1), r ∉ Icc a₂ b₂ → h ((f ∘ γ) r) - T ∈ φ '' Ioo a₂ b₂ →
      Θ (T - h ((f ∘ γ) r)) ((f ∘ γ) r) ∈ ({W (-1)} : Set M) := by
    intro r hr hr' ⟨u, hu, huv⟩
    have hlo : φ a₂ < φ u := hsm ⟨hma₂.le, by linarith⟩
      ⟨by linarith [hu.1], by linarith [hu.2]⟩ hu.1
    have hhi : φ u < φ b₂ := hsm ⟨by linarith [hu.1], by linarith [hu.2]⟩
      ⟨by linarith [hu.1, hu.2], hb₂m.le⟩ hu.2
    have hφr : φ u = φ r := huv
    show levelProj h Θ T (f (γ r)) = W (-1)
    rcases hr.1.eq_or_lt with h0 | h0
    · rw [← h0]; exact hXA
    have hrO : r ∈ O := ⟨h0, hr.2⟩
    rcases le_or_gt r p with h1 | h1
    · rw [(hX r hrO).1 (by rw [hνl r h1]; norm_num), hνl r h1]
    rcases le_or_gt q' r with h2 | h2
    · rw [(hX r hrO).2 (by rw [hνr r h2]; norm_num), hνr r h2,
        show (3 : ℝ) - 2 = 1 by norm_num, hWr', hB₂, hper A₀,
        hfootA A₀ (left_mem_Icc.2 hA.le)]
    exfalso
    rcases le_or_gt r m with h3 | h3
    · have h4 : φ r ≤ φ p := han.antitoneOn ⟨hAp.le, hpm.le⟩ ⟨h0.le, h3⟩ h1.le
      have h5 : φ p = φ a₁ := by simp only [φ, hpa]
      linarith [hsm ⟨hma.le, by linarith⟩ ⟨hma₂.le, by linarith⟩ ha₂]
    rcases le_or_gt r m' with h4 | h4
    · rcases lt_or_ge r a₂ with h5 | h5
      · linarith [hsm ⟨h3.le, h4⟩ ⟨hma₂.le, by linarith⟩ h5]
      · linarith [hsm ⟨by linarith [hu.1, hu.2], hb₂m.le⟩ ⟨h3.le, h4⟩
          (not_le.1 fun h' => hr' ⟨h5, h'⟩)]
    · have h5 : φ q' ≤ φ r := han'.antitoneOn ⟨h4.le, hr.2.le⟩ ⟨hmq.le, hqB.le⟩ h2.le
      have h6 : φ q' = φ b₁ := by simp only [φ, hqb]
      linarith [hsm ⟨by linarith [hu.1, hu.2], hb₂m.le⟩ ⟨by linarith [hu.1, hu.2], hbm.le⟩ hb₂]
  have hvel : ∀ s, curveVelocity (f ∘ γ) s ≠ 0 := fun s h0 => by
    refine hγ' s ((f.mfderivToContinuousLinearEquiv (by simp) (γ s)).injective
      (Eq.trans ?_ (map_zero _).symm))
    have hc' := mfderiv_comp s (f.mdifferentiable (by simp) (γ s))
      (hγ.mdifferentiableAt (x := s) (by simp))
    exact ((congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1) hc').symm).trans h0
  obtain ⟨g, hg, hgI, hgout⟩ := exists_isotopic_bridge_homotopy hh hΘ.smooth hB' hK
    (hper.comp f) (fun s r he => hγi s r (f.injective he)) hvel isOpen_Ioo
    (subset_refl O) hIO (a' := a') (b' := b') ha₂' (by linarith [haI.2, hbI.1]) hb₂'
    hφs.contDiffOn hXs.contMDiffOn (fun u _ => (hφδ u).le) hXt (fun u _ => hbase u)
    ((hsm.mono (Icc_subset_Icc hma₂.le hb₂m.le)).injOn)
    (fun u hu => (hdφ u ▸ hpos u ⟨hma₂.trans_le hu.1, hu.2.trans_lt hb₂m⟩).ne')
    isClosed_singleton hfeet
    (H := fun z => H (z.1, ν z.2))
    (hH.comp (continuous_fst.prodMk (hνs.continuous.comp continuous_snd)).continuousOn
      fun z hz => ⟨hz.1, hνmem z.2⟩)
    (fun z hz => hHt _ ⟨hz.1, hνmem z.2⟩)
    (fun z hz hzP => hHoff z.1 hz.1 _
      (hνmid z.2 ⟨hma₂.le.trans hz.2.1, hz.2.2.trans hb₂m.le⟩) hzP)
    (fun u hu => (hXH u (hIO hu)).symm)
    (fun s hs u hu hu' => by
      have h1 : ν u ≤ -1 + ζ ∨ 3 - ζ ≤ ν u := by
        rcases le_or_gt u a' with h | h
        · exact Or.inl ((hνmono h).trans hνa'.le)
        · exact Or.inr (hνb'.le.trans (hνmono (not_lt.1 fun h' => hu' ⟨h, h'⟩)))
      show H (s, ν u) = X u
      rw [hHend s hs _ (hνmem u) h1, hgerm u (hIO hu) h1])
    ((hTw.comp (contMDiff_const.prodMk_space hνs.contMDiff)).contMDiffOn.congr
      fun u _ => hH1 _ (hνmem u))
  -- the moving knot
  set κ := min (p - A) (A + 1 - q')
  have hκ : 0 < κ := lt_min (by linarith) (by linarith)
  set Z : ℝ × ℝ → M := fun z => Tw (z.1, ν (A + Int.fract (z.2 - A)))
  have hZs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ Z :=
    (contMDiff_fract_glue (F := fun z => Tw (z.1, ν (A + z.2))) (G := fun _ => W (-1)) hκ
      (hTw.comp (contDiff_fst.prodMk
        (hνs.comp ((contDiff_const (c := A)).add contDiff_snd))).contMDiff).contMDiffOn
      contMDiffOn_const
      (fun s y hy => by
        show Tw (s, ν (A + y)) = W (-1)
        rw [hνl _ (by linarith [hy.2, min_le_left (p - A) (A + 1 - q')]), (hTwend s).1])
      (fun s y hy => by
        show Tw (s, ν (A + (1 + y))) = W (-1)
        rw [hνr _ (by linarith [hy.1, min_le_right (p - A) (A + 1 - q')]), (hTwend s).2])).comp
      (contDiff_fst.prodMk (contDiff_snd.sub (contDiff_const (c := A)))).contMDiff
  set R : ℝ → ℝ → M := fun s u => Θ (φ u) (Z (s, u))
  have hRper : ∀ s, Periodic (R s) 1 := fun s u => by
    simp only [R, Z, hφper u, show u + 1 - A = u - A + 1 by ring, Int.fract_add_one]
  -- two points of one height and foot
  have hnoL : ∀ (s : ℝ) {u v : ℝ}, u ∈ Ico A m → v ∈ Icc m m' → φ u = φ v →
      Tw (s, ν u) ≠ Tw (s, ν v) := fun s u v hu hv he hx => by
    rcases le_or_gt u p with h1 | h1
    · rw [hνl u h1, (hTwend s).1] at hx
      exact hTwoff s _ (hνmid v hv) hx.symm
    rcases hv.1.eq_or_lt with h2 | h2
    · exact (han ⟨hu.1, hu.2.le⟩ (right_mem_Icc.2 (by linarith)) hu.2).ne' (h2 ▸ he)
    have h3 : φ u < φ a₁ := by
      rw [show φ a₁ = φ p by simp only [φ, hpa]]
      exact han ⟨hAp.le, hpm.le⟩ ⟨hu.1, hu.2.le⟩ h1
    have hva : v < a₁ := not_le.1 fun h' => by
      linarith [hsm.monotoneOn ⟨hma.le, by linarith⟩ hv h']
    have h4 : ν u = ν v := (hTwinj s).1
      ⟨(hνmem u).1, (hνmono (hu.2.le.trans hma.le)).trans hνa.2.le⟩
      ⟨(hνmem v).1, (hνmono hva.le).trans hνa.2.le⟩ hx
    exact hνm.ne' (hνflat hu.2 h2 h4)
  have hnoR : ∀ (s : ℝ) {u v : ℝ}, u ∈ Ioo m' (A + 1) → v ∈ Icc m m' → φ u = φ v →
      Tw (s, ν u) ≠ Tw (s, ν v) := fun s u v hu hv he hx => by
    rcases le_or_gt q' u with h1 | h1
    · rw [hνr u h1, (hTwend s).2] at hx
      exact hTwoff s _ (hνmid v hv) hx.symm
    rcases hv.2.eq_or_lt with h2 | h2
    · exact (han' (left_mem_Icc.2 (by linarith)) ⟨hu.1.le, hu.2.le⟩ hu.1).ne (h2 ▸ he)
    have h3 : φ b₁ < φ u := by
      rw [show φ b₁ = φ q' by simp only [φ, hqb]]
      exact han' ⟨hu.1.le, hu.2.le⟩ ⟨hmq.le, hqB.le⟩ h1
    have hvb : b₁ < v := not_le.1 fun h' => by
      linarith [hsm.monotoneOn hv ⟨by linarith, hbm.le⟩ h']
    have h4 : ν v = ν u := (hTwinj s).2
      ⟨hνb.1.le.trans (hνmono hvb.le), (hνmem v).2⟩
      ⟨hνb.1.le.trans (hνmono (hbm.le.trans hu.1.le)), (hνmem u).2⟩ hx.symm
    exact hνm'.ne' (hνflat h2 hu.1 h4)
  have hnoE : ∀ {u v : ℝ}, u ∈ Ico A m → v ∈ Ioo m' (A + 1) → φ u ≠ φ v := fun {u v} hu hv he => by
    have h1 : φ u ≤ φ A :=
      han.antitoneOn (left_mem_Icc.2 (by linarith)) ⟨hu.1, hu.2.le⟩ hu.1
    linarith [han' ⟨hv.1.le, hv.2.le⟩ (right_mem_Icc.2 (by linarith)) hv.2, hφper A]
  have hsep : ∀ (s : ℝ), ∀ u ∈ Ico A (A + 1), ∀ v ∈ Ico A (A + 1), φ u = φ v →
      Tw (s, ν u) = Tw (s, ν v) → u = v := fun s u hu v hv he hx => by
    rcases lt_or_ge u m with h1 | h1 <;> rcases lt_or_ge v m with h2 | h2
    · exact han.injOn ⟨hu.1, h1.le⟩ ⟨hv.1, h2.le⟩ he
    · rcases le_or_gt v m' with h3 | h3
      · exact (hnoL s ⟨hu.1, h1⟩ ⟨h2, h3⟩ he hx).elim
      · exact (hnoE ⟨hu.1, h1⟩ ⟨h3, hv.2⟩ he).elim
    · rcases le_or_gt u m' with h3 | h3
      · exact (hnoL s ⟨hv.1, h2⟩ ⟨h1, h3⟩ he.symm hx.symm).elim
      · exact (hnoE ⟨hv.1, h2⟩ ⟨h3, hu.2⟩ he.symm).elim
    · rcases le_or_gt u m' with h3 | h3 <;> rcases le_or_gt v m' with h4 | h4
      · exact hsm.injOn ⟨h1, h3⟩ ⟨h2, h4⟩ he
      · exact (hnoR s ⟨h4, hv.2⟩ ⟨h1, h3⟩ he.symm hx.symm).elim
      · exact (hnoR s ⟨h3, hu.2⟩ ⟨h2, h4⟩ he hx).elim
      · exact han'.injOn ⟨h3.le, hu.2.le⟩ ⟨h4.le, hv.2.le⟩ he
  have hRinj : ∀ s r r', R s r = R s r' → ∃ k : ℤ, r' = r + k := fun s r r' he => by
    obtain ⟨h1, h2⟩ := hB'.carry_injective (hφδ r).le (hφδ r').le (hTwt _) (hTwt _) he
    rw [hφwin r, hφwin r'] at h1
    have h3 := hsep s _ (hwin r) _ (hwin r') h1 h2
    refine ⟨⌊r' - A⌋ - ⌊r - A⌋, ?_⟩
    push_cast
    linarith [hshift r, hshift r']
  -- the turning points
  have hcrit : ∀ u, deriv φ u = 0 → ∃ k : ℤ, u + k = m ∨ u + k = m' := fun u h0 => by
    refine ⟨-⌊u - A⌋, ?_⟩
    push_cast
    rw [show u + -(⌊u - A⌋ : ℝ) = A + Int.fract (u - A) by linarith [hshift u]]
    set r := A + Int.fract (u - A)
    have hd0 : deriv φ r = 0 := by
      have h1 : (fun v => φ (v + (⌊u - A⌋ : ℤ))) = φ :=
        funext fun v => by simpa using hφper.int_mul ⌊u - A⌋ v
      have h2 := deriv_comp_add_const φ ((⌊u - A⌋ : ℤ) : ℝ) r
      rw [h1, ← hshift u, h0] at h2
      exact h2
    obtain ⟨hr1, hr2⟩ : r ∈ Ico A (A + 1) := hwin u
    rcases hr1.eq_or_lt with h1 | h1
    · have hev : φ =ᶠ[𝓝 r] fun v => h (γ v) - T :=
        eventually_of_mem (Ioo_mem_nhds (h1 ▸ hAmem.1) (h1 ▸ hAmem.2))
          fun v hv => by simp only [φ, hfixA v hv]
      rw [hev.deriv_eq, deriv_sub_const, ← h1] at hd0
      exact absurd hd0 (hfall A ⟨hA₀A.le, hAA₁.le⟩).ne
    rcases lt_trichotomy r m with h2 | h2 | h2
    · exact absurd hd0 (hdφ r ▸ hneg r ⟨h1, h2⟩).ne
    · exact Or.inl h2
    rcases lt_trichotomy r m' with h3 | h3 | h3
    · exact absurd hd0 (hdφ r ▸ hpos r ⟨h2, h3⟩).ne'
    · exact Or.inr h3
    · exact absurd hd0 (hdφ r ▸ hneg' r ⟨h3, hr2⟩).ne
  have hturn : ∀ v, v = m ∨ v = m' → v ∈ O ∧ deriv ν v ≠ 0 ∧
      ν v ∈ Icc (-1 : ℝ) (-1 + ζ) ∪ Icc (3 - ζ) 3 := by
    rintro v (rfl | rfl)
    · exact ⟨⟨by linarith, by linarith⟩, hνm.ne',
        Or.inl ⟨hνlow.le, (hνmono hma.le).trans hνa.2.le⟩⟩
    · exact ⟨⟨by linarith, by linarith⟩, hνm'.ne',
        Or.inr ⟨hνb.1.le.trans (hνmono hbm.le), hνhigh.le⟩⟩
  have hZu : ∀ s, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun v => Z (s, v) := fun s =>
    hZs.comp (contDiff_const.prodMk contDiff_id).contMDiff
  have hRimm : ∀ s r, curveVelocity (R s) r ≠ 0 := fun s r => by
    refine hB'.curveVelocity_ne_zero hh hΘ.smooth hφs.contDiffAt (hZu s).contMDiffAt
      (Eventually.of_forall fun v => ⟨(hφδ v).le, hTwt _⟩) ?_
    by_cases h0 : deriv φ r = 0
    · obtain ⟨k, hk⟩ := hcrit r h0
      obtain ⟨hrO, hνr0, hνI⟩ := hturn _ hk
      refine Or.inr ?_
      have hev : (fun v => Z (s, v)) =ᶠ[𝓝 r] fun v => Tw (s, ν (v + k)) := by
        filter_upwards [Ioo_mem_nhds (show A - k < r by linarith [hrO.1])
          (show r < A - k + 1 by linarith [hrO.2])] with v hv
        have hfl : ⌊v - A⌋ = -k :=
          Int.floor_eq_iff.2 ⟨by push_cast; linarith [hv.1], by push_cast; linarith [hv.2]⟩
        simp only [Z, Int.fract, hfl]
        push_cast
        rw [show A + (v - A - -(k : ℝ)) = v + k by ring]
      have hd : HasDerivAt (fun v : ℝ => ν (v + k)) (deriv ν (r + k)) r :=
        ((hνs.differentiable (by simp)) (r + k)).hasDerivAt.comp_add_const r (k : ℝ)
      rw [curveVelocity_congr hev, curveVelocity_comp (Φ := fun t => Tw (s, t))
        (k := fun v => ν (v + k))
        ((hTw.comp (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiableAt (by simp)) hd,
        show deriv ν (r + k) = deriv ν (r + k) • (1 : ℝ) by simp]
      exact ne_of_eq_of_ne (map_smul _ _ _) (smul_ne_zero hνr0 (hTwv s _ hνI))
    · exact Or.inl h0
  have hR0 : ∀ u, g (f (γ u)) = R 0 u := fun u => by
    have hmain : ∀ r ∈ Ico A (A + 1), g (f (γ r)) = R 0 r := fun r hr => by
      have hfr : Int.fract (r - A) = r - A :=
        Int.fract_eq_self.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
      simp only [R, Z, hfr, add_sub_cancel]
      by_cases hI : r ∈ Icc a₂ b₂
      · rw [show g (f (γ r)) = _ from hgI r hI, hH1 _ (hνmem r)]
      rw [show g (f (γ r)) = _ from hgout r hr hI]
      rcases hr.1.eq_or_lt with h0 | h0
      · rw [← h0, hbase A, hXA, hνl A hAp.le, (hTwend 0).1]
      · refine (hbase r).trans ?_
        rw [hgerm r ⟨h0, hr.2⟩ ?_]
        rcases le_or_gt r a' with h | h
        · exact Or.inl ((hνmono h).trans hνa'.le)
        · refine Or.inr (hνb'.le.trans (hνmono (hb₂'.le.trans (not_lt.1 fun h' => hI ?_))))
          exact ⟨(ha₂'.trans h).le, h'.le⟩
    have h1 := hmain _ (hwin u)
    have h2 : γ u = γ (A + Int.fract (u - A)) := by
      conv_lhs => rw [hshift u]
      simpa using hper.int_mul ⌊u - A⌋ (A + Int.fract (u - A))
    have h3 : R 0 u = R 0 (A + Int.fract (u - A)) := by
      conv_lhs => rw [hshift u]
      simpa using (hRper 0).int_mul ⌊u - A⌋ (A + Int.fract (u - A))
    rw [h2, h3]
    exact h1
  obtain ⟨f₂, hf₂, hf₂R⟩ := exists_isotopic_of_movingKnot (R := R)
    (hΘ.smooth.comp (((hφs.comp contDiff_snd).contMDiff).prodMk hZs)) hRper
    (fun s _ => hRinj s) fun s _ => hRimm s
  -- the knot over the loop
  obtain ⟨ρ, hρs, hρ1, hρm, hρv, hρd⟩ := exists_monotone_degree_one (f := fun u => (ν u + 1) / 4)
    ((hνs.add contDiff_const).div_const 4) (fun x y hxy => by linarith [hνmono hxy]) hAp hqB
    (fun u hu => by rw [hνl u hu]; norm_num) (fun u hu => by rw [hνr u hu]; norm_num)
  set D₁ : ℝ → M := fun y => D (4 * y - 1)
  have hD₁ρ : ∀ u, D₁ (ρ u) = Z (1, u) := fun u => by
    simp only [D₁, Z, hTw1, hρv u]
    rw [show 4 * ((ν (A + Int.fract (u - A)) + 1) / 4 + (⌊u - A⌋ : ℝ)) - 1 =
      ν (A + Int.fract (u - A)) + (⌊u - A⌋ : ℤ) * 4 by ring]
    exact hDper.int_mul _ _
  have hD₁s : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ D₁ :=
    hD.comp ((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff
  obtain ⟨f₃, hf₃, hf₃T⟩ := exists_isotopic_into_level (γ := R 1) (φ := φ) (ρ := ρ) (D := D₁) hh
    hΘ.smooth hB' hD₁s
    (fun y => by simp only [D₁]; rw [show 4 * (y + 1) - 1 = 4 * y - 1 + 4 by ring, hDper])
    (fun s r he => by
      obtain ⟨k, hk⟩ := hDinj _ _ he
      exact ⟨k, by linarith⟩)
    (fun s => by
      rw [show D₁ = fun y => D (4 * y - 1) from rfl, curveVelocity_comp (hD.mdifferentiableAt
        (by simp)) (((hasDerivAt_id' s).const_mul 4).sub_const 1),
        show (4 : ℝ) * 1 = (4 : ℝ) • (1 : ℝ) by simp]
      exact ne_of_eq_of_ne (map_smul _ _ _) (smul_ne_zero (by norm_num) (hD' _)))
    (fun u => hDt _) hφs hφper (fun u => (hφδ u).le) hρs hρ1 (fun u => hρm.deriv_nonneg)
    (fun u v he hρe => by
      obtain ⟨k, hk⟩ := hRinj 1 u v (show Θ (φ u) (Z (1, u)) = Θ (φ v) (Z (1, v)) by
        rw [← hD₁ρ, ← hD₁ρ, he, hρe])
      have h1 : ρ (u + k) = ρ u + k := by
        have hp : Periodic (fun x => ρ x - x) 1 := fun x => by
          show ρ (x + 1) - (x + 1) = ρ x - x
          rw [hρ1]
          ring
        have h2 := hp.int_mul k u
        simp only [mul_one] at h2
        linarith
      rw [← hk, ← hρe] at h1
      linarith)
    (fun u h0 h0' => by
      obtain ⟨k, hk⟩ := hcrit u h0'
      obtain ⟨hvO, hνv, -⟩ := hturn _ hk
      have h1 : deriv ρ (u + k) = deriv ρ u := by
        have h2 : (fun v => ρ (v + k)) = fun v => ρ v + k := funext fun v => by
          have hp : Periodic (fun x => ρ x - x) 1 := fun x => by
            show ρ (x + 1) - (x + 1) = ρ x - x
            rw [hρ1]
            ring
          have h3 := hp.int_mul k v
          simp only [mul_one] at h3
          linarith
        rw [← deriv_comp_add_const, h2, deriv_add_const]
      rw [hρd _ hvO, h0, deriv_div_const, deriv_add_const] at h1
      exact hνv (by linarith))
    (fun u => by rw [hD₁ρ u])
  refine ⟨(f.trans g).trans (f₂.trans f₃), ?_, range_subset_iff.2 fun u => ?_⟩
  · have h1 := (hf₃.mul hf₂).mul (hg.mul hf)
    simp only [mul_one] at h1
    exact h1
  · show h (f₃ (f₂ (g (f (γ u))))) = T
    rw [hR0, hf₂R]
    exact range_subset_iff.1 hf₃T u

end Manifold3.SeifertIsotopy.Thin
