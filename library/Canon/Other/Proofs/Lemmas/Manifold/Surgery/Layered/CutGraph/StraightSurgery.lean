import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.StraightBand
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels

/-!
# Surgery of a curve along a straightened crossing curve

In a band about a curve `c` in which a curve `g` runs along fibres, the parallels of `c` cross
`g` at known parameters, shifted by the height in the sense of the crossing. So surgery of a
parallel of `c` along an arc of `g` between consecutive crossings has known points on any closed
set which misses the two corners.

## Main definitions

* `IsStraightIn e w c g σ`: `g` runs along fibres of the band, in the sense `σ`.

## Main results

* `IsStraightIn.exists_mem_iff`: the crossings of `g` with a parallel;
* `IsStraightIn.exists_surgery_parallel`: the surgery;
* `IsStraightIn.sign_eq`: nearby straightened parallels of `g` cross in the same sense.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- In the band `e` about `c` of half width `w` the curve `g` meets the strip in fibres only, and
runs along each at unit speed in the sense `σ`. -/
structure IsStraightIn (e : ℝ × ℝ → F) (w : ℝ) (c g : SimpleClosedCurve (𝓡 2) F) (σ : ℝ → ℝ) :
    Prop where
  band : IsBandOn (EuclideanSpace ℝ (Fin 2)) e w
  core : ∀ t, e (t, 0) = c t
  mem_iff : ∀ t l, |l| < w → (e (t, l) ∈ g.range ↔ c t ∈ g.range)
  sign : ∀ φ t, g φ = c t → σ φ = 1 ∨ σ φ = -1
  fibre : ∀ φ t l, g φ = c t → |l| < w → g (φ + σ φ * l) = e (t, l)

variable {e : ℝ × ℝ → F} {w : ℝ} {c g : SimpleClosedCurve (𝓡 2) F} {σ : ℝ → ℝ}

/-- A band in which curves are fibres straightens each of them. -/
theorem exists_isStraightIn (he : IsBandOn (EuclideanSpace ℝ (Fin 2)) e w)
    (hcore : ∀ t, e (t, 0) = c t)
    (hmem : ∀ t l, |l| < w → (e (t, l) ∈ g.range ↔ c t ∈ g.range))
    (hfib : ∀ t φ, g φ = c t → ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ l, |l| < w →
      g (φ + s * l) = e (t, l)) :
    ∃ σ, IsStraightIn e w c g σ := by
  classical
  choose! s hs hsl using hfib
  have hfr : ∀ {φ t}, g φ = c t → g φ = c (Int.fract t) := fun {φ t} h => by
    rw [h]
    conv_lhs => rw [← Int.fract_add_floor t]
    simpa using (c.periodic.int_mul ⌊t⌋ (Int.fract t))
  refine ⟨fun φ => if h : ∃ t, g φ = c t then s (Int.fract h.choose) φ else 1,
    ⟨he, hcore, hmem, fun φ t h => ?_, fun φ t l h hl => ?_⟩⟩
  · simp only [dif_pos (⟨t, h⟩ : ∃ t, g φ = c t)]
    exact hs _ _ (hfr (Exists.choose_spec (⟨t, h⟩ : ∃ t, g φ = c t)))
  · have hex : ∃ t, g φ = c t := ⟨t, h⟩
    simp only [dif_pos hex]
    rw [hsl _ _ (hfr hex.choose_spec) l hl]
    obtain ⟨m, hm⟩ := c.injective_mod (Int.fract hex.choose) t
      ((hfr hex.choose_spec).symm.trans h)
    rw [hm, he.apply_add_int]

/-- The points of a periodic set, finite on a period, stay apart. -/
theorem exists_periodic_gap {S : Set ℝ} (hper : ∀ x ∈ S, ∀ n : ℤ, x + n ∈ S)
    (hfin : (Icc 0 2 ∩ S).Finite) :
    ∃ m > 0, m < 1 ∧ ∀ x y : ℝ, x ∈ S → y ∈ S → x ≠ y → m ≤ |x - y| := by
  have hev : ∀ᶠ m in 𝓝 (0 : ℝ), m < 1 ∧ ∀ p ∈ (Icc 0 2 ∩ S) ×ˢ (Icc 0 2 ∩ S), p.1 ≠ p.2 →
      m < |p.1 - p.2| :=
    (gt_mem_nhds one_pos).and ((eventually_all_finite (hfin.prod hfin)).2 fun p _ =>
      (eventually_imp_distrib_left.2 fun hp => gt_mem_nhds (abs_pos.2 (sub_ne_zero.2 hp))))
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨hm1, hmS⟩ := @hb (δ / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  refine ⟨δ / 2, by positivity, hm1, fun x y hx hy hne => not_lt.1 fun hlt => ?_⟩
  wlog hle : x ≤ y generalizing x y
  · exact this y x hy hx hne.symm (by rwa [abs_sub_comm]) (le_of_not_ge hle)
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hlt
  have hshift : ∀ z ∈ S, z - ⌊x⌋ ∈ S := fun z hz => by
    simpa [sub_eq_add_neg] using hper z hz (-⌊x⌋)
  have := hmS (x - ⌊x⌋, y - ⌊x⌋) ⟨⟨⟨by linarith [Int.floor_le x],
      by linarith [Int.lt_floor_add_one x]⟩, hshift x hx⟩, ⟨⟨by linarith [Int.floor_le x],
      by linarith [Int.lt_floor_add_one x]⟩, hshift y hy⟩⟩ (fun e => hne (sub_left_injective e))
  rw [show x - (⌊x⌋ : ℝ) - (y - ⌊x⌋) = x - y by ring] at this
  linarith

/-- Distinct crossings stay apart. -/
theorem exists_forall_crossing_gap [T2Space F] [IsManifold (𝓡 2) ∞ F] (o : ManifoldOrientation (𝓡 2) F)
    (hcg : c.IsTransverse g) :
    ∃ m > 0, ∀ φ φ' : ℝ, g φ ∈ c.range → g φ' ∈ c.range → φ ≠ φ' → m ≤ |φ - φ'| := by
  obtain ⟨m, hm, -, h⟩ := exists_periodic_gap (S := g.toFun ⁻¹' c.range)
    (fun x hx n => by
      have e : g (x + n) = g x := by simpa using g.periodic.int_mul n x
      rw [mem_preimage, e]
      exact hx)
    (finite_crossings o hcg 0 2)
  exact ⟨m, hm, h⟩

/-- A parallel of the core of a band on a strip, as a curve. -/
theorem IsBandOn.exists_parallel [T2Space F] (he : IsBandOn (EuclideanSpace ℝ (Fin 2)) e w)
    {r : ℝ} (hr : |r| < w) :
    ∃ C : SimpleClosedCurve (𝓡 2) F, C.toFun = fun t => e (t, r) := by
  refine ⟨he.isBand_squeezeLine.1.parallel (Real.tan (r * Real.pi / (2 * w))), funext fun t => ?_⟩
  change e (t, squeezeLine w _) = _
  rw [squeezeLine_tan he.pos hr]

namespace IsStraightIn

variable (h : IsStraightIn e w c g σ)
include h

/-- Of the two senses only one fits a crossing. -/
theorem sign_unique {φ t s : ℝ} (hφ : g φ = c t) (hs : s = 1 ∨ s = -1)
    (hsl : ∀ l, |l| < w → g (φ + s * l) = e (t, l)) : σ φ = s := by
  by_contra hne
  set l := min (w / 2) (1 / 4)
  have hl : 0 < l := lt_min (half_pos h.band.pos) (by norm_num)
  have hlw : |l| < w := by
    rw [abs_of_pos hl]
    exact (min_le_left _ _).trans_lt (half_lt_self h.band.pos)
  obtain ⟨m, hm⟩ := g.injective_mod _ _ ((h.fibre φ t l hφ hlw).trans (hsl l hlw).symm)
  have hle : l ≤ 1 / 4 := min_le_right _ _
  rcases h.sign φ t hφ with e₁ | e₁ <;> rcases hs with rfl | rfl <;>
    first
      | exact hne e₁
      | (rw [e₁] at hm
         have hm0 := int_eq_zero_of_abs_lt (m := m) (abs_lt.2 ⟨by linarith, by linarith⟩)
         rw [hm0, Int.cast_zero, add_zero] at hm
         linarith)

/-- The sense is periodic. -/
theorem sign_add_int {φ t : ℝ} (hφ : g φ = c t) (m : ℤ) : σ (φ + m) = σ φ :=
  h.sign_unique (t := t) (by simpa [← hφ] using g.periodic.int_mul m φ) (h.sign φ t hφ) fun l hl => by
    rw [← h.fibre φ t l hφ hl, add_right_comm]
    simpa using g.periodic.int_mul m (φ + σ φ * l)

/-- The parameters at which `g` meets a parallel of the core are the crossings, shifted by the
height in the sense of the crossing. -/
theorem exists_mem_iff {r : ℝ} (hr : |r| < w) {u t : ℝ} :
    g u = e (t, r) ↔ ∃ φ, g φ = c t ∧ u = φ + σ φ * r := by
  refine ⟨fun hu => ?_, fun ⟨φ, hφ, hu⟩ => hu ▸ h.fibre φ t r hφ hr⟩
  obtain ⟨φ, hφ⟩ := (h.mem_iff t r hr).1 ⟨u, hu⟩
  obtain ⟨m, hm⟩ := g.injective_mod _ _ ((h.fibre φ t r hφ hr).trans hu.symm)
  refine ⟨φ + m, by simpa [← hφ] using g.periodic.int_mul m φ, ?_⟩
  rw [h.sign_add_int hφ, hm]
  ring

/-- The parallels cross `g` transversally. -/
theorem isTransverse {r : ℝ} (hr : |r| < w) {C : SimpleClosedCurve (𝓡 2) F}
    (hC : C.toFun = fun t => e (t, r)) : C.IsTransverse g := by
  intro t u htu
  rw [hC] at htu
  obtain ⟨φ, hφ, rfl⟩ := (h.exists_mem_iff hr).1 htu.symm
  have hmem : ((t, r) : ℝ × ℝ) ∈ strip w := hr
  set D := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (t, r) with hD
  have hDd := ((h.band.contMDiffAt _ hmem).mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 : C.velocity t = D (1, 0) := by
    have hd : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 2) (fun x : ℝ => e (x, r)) t
        (D.comp ((ContinuousLinearMap.id ℝ ℝ).prod 0)) :=
      hDd.comp t (((hasFDerivAt_id t).prodMk (hasFDerivAt_const r t)).hasMFDerivAt)
    rw [SimpleClosedCurve.velocity, hC, hd.mfderiv]
    rfl
  have h2 : g.velocity (φ + σ φ * r) = D (0, σ φ) := by
    have hσ : σ φ * σ φ = 1 := by rcases h.sign φ t hφ with e | e <;> rw [e] <;> norm_num
    have hev : g.toFun =ᶠ[𝓝 (φ + σ φ * r)] fun v => e (t, σ φ * (v - φ)) := by
      have hlim : ∀ᶠ v in 𝓝 (φ + σ φ * r), |σ φ * (v - φ)| < w :=
        ((continuous_const.mul (continuous_id.sub continuous_const)).abs.tendsto'
          (φ + σ φ * r) |r| (by simp [← mul_assoc, hσ])).eventually_lt_const hr
      filter_upwards [hlim] with v hv
      rw [← h.fibre φ t _ hφ hv, ← mul_assoc, hσ, one_mul, add_sub_cancel]
    have hpt : σ φ * (φ + σ φ * r - φ) = r := by rw [add_sub_cancel_left, ← mul_assoc, hσ, one_mul]
    have hd : HasFDerivAt (fun v : ℝ => ((t, σ φ * (v - φ)) : ℝ × ℝ))
        ((0 : ℝ →L[ℝ] ℝ).prod (σ φ • ContinuousLinearMap.id ℝ ℝ)) (φ + σ φ * r) :=
      (hasFDerivAt_const t _).prodMk (((hasFDerivAt_id _).sub_const φ).const_mul (σ φ))
    have hD' : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (t, σ φ * (φ + σ φ * r - φ)) D := by
      rw [hpt]
      exact hDd
    rw [SimpleClosedCurve.velocity, hev.mfderiv_eq]
    erw [(hD'.comp (φ + σ φ * r) hd.hasMFDerivAt).mfderiv]
    change D (0, σ φ * 1) = _
    rw [mul_one]
  rw [h1, h2]
  let L : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := D.toLinearMap
  have hsurj : Surjective L := (h.band.bijective_mfderiv _ hmem).2
  have hne : σ φ ≠ 0 := by rcases h.sign φ t hφ with e | e <;> rw [e] <;> norm_num
  show Submodule.span ℝ {L (1, 0), L (0, σ φ)} = ⊤
  rw [← image_pair, Submodule.span_image, Submodule.eq_top_iff'.2 fun v : ℝ × ℝ =>
    Submodule.mem_span_pair.2 ⟨v.1, v.2 / σ φ, by ext <;> simp [hne]⟩, Submodule.map_top,
    LinearMap.range_eq_top.2 hsurj]

variable [T2Space F] [IsManifold (𝓡 2) ∞ F]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Between two consecutive crossings, shifted, `g` does not meet the parallel. -/
theorem notMem_range_parallel {m r : ℝ} (hr : |r| < w) (hrm : 2 * |r| < m)
    (hm : ∀ φ φ' : ℝ, g φ ∈ c.range → g φ' ∈ c.range → φ ≠ φ' → m ≤ |φ - φ'|)
    {φ₀ φ₁ : ℝ} (h₀ : g φ₀ ∈ c.range) (h₁ : g φ₁ ∈ c.range)
    (hfree : ∀ u ∈ Ioo φ₀ φ₁, g u ∉ c.range) {u : ℝ}
    (hu : u ∈ Ioo (φ₀ + σ φ₀ * r) (φ₁ + σ φ₁ * r)) :
    g u ∉ Set.range fun t => e (t, r) := by
  rintro ⟨t, ht⟩
  obtain ⟨φ, hφ, rfl⟩ := (h.exists_mem_iff hr).1 ht.symm
  have hσ : ∀ {x}, g x ∈ c.range → |σ x * r| = |r| := fun {x} ⟨s, hs⟩ => by
    rcases h.sign x s hs.symm with e | e <;> simp [e]
  have hφc : g φ ∈ c.range := ⟨t, hφ.symm⟩
  have b₀ := abs_le.1 (hσ h₀).le
  have b₁ := abs_le.1 (hσ h₁).le
  have b := abs_le.1 (hσ hφc).le
  have hne₀ : φ ≠ φ₀ := fun e => by subst e; exact lt_irrefl _ hu.1
  have hne₁ : φ ≠ φ₁ := fun e => by subst e; exact lt_irrefl _ hu.2
  refine hfree φ ⟨?_, ?_⟩ hφc
  · rcases le_abs.1 (hm φ φ₀ hφc h₀ hne₀) with k | k <;> linarith [hu.1]
  · rcases le_abs.1 (hm φ φ₁ hφc h₁ hne₁) with k | k <;> linarith [hu.2]

/-- Surgery of a parallel of the core along an arc of `g` between consecutive crossings, seen on a
closed set which misses the corners. -/
theorem exists_surgery_parallel (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    (hg : g.range ⊆ U) {m r : ℝ} (hr : |r| < w) (hrm : 2 * |r| < m)
    (hm : ∀ φ φ' : ℝ, g φ ∈ c.range → g φ' ∈ c.range → φ ≠ φ' → m ≤ |φ - φ'|)
    {C : SimpleClosedCurve (𝓡 2) F} (hC : C.toFun = fun t => e (t, r)) (hCU : C.range ⊆ U)
    {φ₀ φ₁ x₀ x₁ : ℝ} (hφ : φ₀ < φ₁) (hm1 : 2 * |r| < φ₀ + 1 - φ₁)
    (hfree : ∀ u ∈ Ioo φ₀ φ₁, g u ∉ c.range) (hx : x₀ < x₁) (hx' : x₁ < x₀ + 1)
    (hends : g φ₀ = c x₀ ∧ g φ₁ = c x₁ ∨ g φ₀ = c x₁ ∧ g φ₁ = c x₀) {K : Set F} (hK : IsClosed K)
    (hK₀ : e (x₀, r) ∉ K) (hK₁ : e (x₁, r) ∉ K) :
    ∃ γ : SimpleClosedCurve (𝓡 2) F, γ.range ⊆ U ∧
      γ.range ∩ K = (C.toFun '' Ioo x₀ x₁ ∪
        g.toFun '' Ioo (φ₀ + σ φ₀ * r) (φ₁ + σ φ₁ * r)) ∩ K ∧
      ∀ k : SimpleClosedCurve (𝓡 2) F, k.range ⊆ K → C.IsTransverse k → g.IsTransverse k →
        γ.IsTransverse k := by
  have hc : g φ₀ ∈ c.range ∧ g φ₁ ∈ c.range := by
    rcases hends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;> exact ⟨⟨_, e₀.symm⟩, ⟨_, e₁.symm⟩⟩
  have hσ : ∀ {x}, g x ∈ c.range → |σ x * r| = |r| := fun {x} ⟨s, hs⟩ => by
    rcases h.sign x s hs.symm with e | e <;> simp [e]
  have b₀ := abs_le.1 (hσ hc.1).le
  have b₁ := abs_le.1 (hσ hc.2).le
  have hgap := hm φ₀ φ₁ hc.1 hc.2 hφ.ne
  rw [abs_of_neg (sub_neg.2 hφ)] at hgap
  obtain ⟨γ, hγU, hγK, hγt⟩ := exists_surgery_inter o hU hCU hg (h.isTransverse hr hC) hx hx'
    (show φ₀ + σ φ₀ * r < φ₁ + σ φ₁ * r by linarith)
    (show φ₁ + σ φ₁ * r < φ₀ + σ φ₀ * r + 1 by linarith)
    (by
      simp only [hC]
      rcases hends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
      · exact .inl ⟨(h.fibre _ _ r e₀ hr).symm, (h.fibre _ _ r e₁ hr).symm⟩
      · exact .inr ⟨(h.fibre _ _ r e₁ hr).symm, (h.fibre _ _ r e₀ hr).symm⟩)
    (fun u hu => by
      rw [SimpleClosedCurve.range, hC]
      exact h.notMem_range_parallel hr hrm hm hc.1 hc.2 hfree hu)
    hK (by simpa [hC] using hK₀) (by simpa [hC] using hK₁)
  exact ⟨γ, hγU, hγK, hγt⟩

omit [IsManifold (𝓡 2) ∞ F] in
/-- A straightened parallel of `g` near it crosses `c` at the same parameters in the same sense. -/
theorem sign_eq {f : ℝ × ℝ → F} {w' : ℝ} {τ σ' : ℝ → ℝ} (hf : IsStraightIn f w' g c τ) {ε : ℝ}
    (hε : |ε| < w') {D : SimpleClosedCurve (𝓡 2) F}
    (hD : D.toFun = fun t => f (t, ε)) (hDc : IsStraightIn e w c D σ') {φ t : ℝ} (hφ : g φ = c t) :
    σ' φ = σ φ := by
  obtain ⟨hE, -⟩ := h.band.isBand_squeezeLine
  set E := fun q : ℝ × ℝ => e (q.1, squeezeLine w q.2) with hEdef
  have hE0 : ∀ x, E (x, 0) = c x := fun x => by simp [hEdef, squeezeLine, h.core]
  have hEr : hE.parallel 0 = c := SimpleClosedCurve.ext_toFun (funext hE0)
  set K := Real.pi / (2 * w) with hK
  have hK0 : 0 < K := by
    have := h.band.pos
    have := Real.pi_pos
    positivity
  -- the derivative of the height along a straightened curve at a crossing
  have hderiv : ∀ {k : SimpleClosedCurve (𝓡 2) F} {ρ : ℝ → ℝ}, IsStraightIn e w c k ρ →
      ∀ {x}, k φ = c x → deriv (fun u => bandHeight E (k u)) φ = ρ φ * K := by
    intro k ρ hk x hx
    have hρ : ρ φ * ρ φ = 1 := by rcases hk.sign φ x hx with e | e <;> rw [e] <;> norm_num
    have hev : (fun u => bandHeight E (k u)) =ᶠ[𝓝 φ]
        fun u => Real.tan (ρ φ * (u - φ) * K) := by
      filter_upwards [((continuous_const.mul (continuous_id.sub continuous_const)).abs.tendsto'
        φ 0 (by simp) : Tendsto (fun u => |ρ φ * (u - φ)|) (𝓝 φ) (𝓝 0)).eventually_lt_const
          h.band.pos] with u hu
      have hku : k u = E (x, Real.tan (ρ φ * (u - φ) * Real.pi / (2 * w))) := by
        rw [hEdef]
        dsimp only
        have hu' : |ρ φ * (u - φ)| < w := hu
        rw [squeezeLine_tan h.band.pos hu', ← hk.fibre φ x _ hx hu', ← mul_assoc, hρ, one_mul,
          add_sub_cancel]
      rw [hku, hE.bandHeight_apply, hK, mul_div_assoc]
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun u => ρ φ * (u - φ) * K) (ρ φ * K) φ := by
      simpa using (((hasDerivAt_id φ).sub_const φ).const_mul (ρ φ)).mul_const K
    have ht : HasDerivAt Real.tan (1 : ℝ) (ρ φ * (φ - φ) * K) := by
      simpa using Real.hasDerivAt_tan (x := (0 : ℝ)) (by simp)
    simpa [Function.comp_def] using (ht.comp φ hd).deriv
  set A : ℝ → ℝ := fun η => deriv (fun u => bandHeight E (f (u, η))) φ with hA
  have hA0 : A 0 = σ φ * K := by
    rw [hA, ← hderiv h hφ]
    simp only [hf.core]
  have hpt : ∀ η, |η| < w' → ∃ x, f (φ, η) = c x := fun η hη => by
    obtain ⟨x, hx⟩ := (hf.mem_iff φ η hη).2 ⟨t, hφ.symm⟩
    exact ⟨x, hx.symm⟩
  have hAε : A ε = σ' φ * K := by
    obtain ⟨x, hx⟩ := hpt ε hε
    rw [hA, ← hderiv hDc (x := x) (by rw [hD]; exact hx), hD]
  have hI : ∀ η ∈ uIcc 0 ε, |η| < w' := fun η hη => by
    have := abs_sub_left_of_mem_uIcc hη
    simp only [sub_zero] at this
    exact this.trans_lt hε
  have hne : ∀ η ∈ uIcc 0 ε, A η ≠ 0 := fun η hη => by
    obtain ⟨x, hx⟩ := hpt η (hI η hη)
    obtain ⟨k, hk⟩ := hf.band.exists_parallel (hI η hη)
    have htr : (hE.parallel 0).IsTransverse k :=
      hEr.symm ▸ (hf.isTransverse (hI η hη) hk).symm
    have hkx : k φ = E (x, 0) := by rw [hk]; exact hx.trans (hE0 x).symm
    have := (hE.isTransverse_parallel_iff k 0).1 htr φ ⟨_, hkx.symm⟩
      (by rw [hkx, hE.bandHeight_apply])
    simpa only [hk] using this
  have hcont : ContinuousOn A (uIcc 0 ε) := fun η hη => by
    refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨x, hx⟩ := hpt η (hI η hη)
    set H : ℝ × ℝ → ℝ := fun q => bandHeight E (f q)
    have hH : ContDiffAt ℝ ∞ H (φ, η) := by
      refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := bandHeight E) (φ, η) ?_
        (hf.band.contMDiffAt _ (hI η hη)))
      rw [hx.trans (hE0 x).symm]
      exact hE.contMDiffAt_bandHeight _
    have hc' : ContinuousAt (fun η' => fderiv ℝ H (φ, η') (1, 0)) η :=
      ((hH.continuousAt_fderiv (by simp)).comp (f := fun η' => (φ, η'))
        (continuous_const.prodMk continuous_id).continuousAt).clm_apply continuousAt_const
    refine hc'.congr ?_
    filter_upwards [(continuous_const.prodMk continuous_id : Continuous fun η' : ℝ => (φ, η')).tendsto η
      |>.eventually ((hH.of_le (m := 1) (by simp)).eventually (by simp))] with η' hη'
    exact (((hη'.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt φ
      ((hasDerivAt_id φ).prodMk (hasDerivAt_const φ η'))).deriv).symm
  by_contra hne'
  have h1 := h.sign φ t hφ
  have h2 := hDc.sign φ _ (show D φ = c _ by rw [hD]; exact (hpt ε hε).choose_spec)
  obtain ⟨η, hη, h0⟩ := intermediate_value_uIcc hcont (show (0 : ℝ) ∈ uIcc (A 0) (A ε) by
    rw [hA0, hAε]
    rcases h1 with a | a <;> rcases h2 with b | b <;> rw [a, b] at hne' ⊢ <;>
      first | exact absurd rfl hne' | (rw [mem_uIcc]; norm_num; first | (left; linarith) | (right; linarith)))
  exact hne η hη h0

end IsStraightIn

end Canon
