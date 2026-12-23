/-
Existence of a generic sweep of the core of a ruled tail.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.SweepSystem
import Canon.Lemmas.RibbonGraph.TailIndep.Sweep
import Canon.Lemmas.RibbonGraph.TailIndep.StaticCurves

/-!
# Generic sweeps exist

Let the tail of a coupon of a system of tails be ruled with the core `K`, and let `K₁` be another
core over the open square that agrees with `K` outside the heights between `b` and `z₀`. Given
finitely many smooth curves of space that are injective and pairwise disjoint away from their
ends and miss the graphs of `K` and `K₁` at these heights, there is a sweep of the tail from `K`
to `K₁` that is generic with respect to the curves
(`RibbonGraphB.Diagram.TailSystem.exists_sweep_isGeneric`): its cores are the family of
`RibbonGraphB.TailIndep.exists_sweep`, which stays so close to the segments from `K` to `K₁`
that sufficiently shortened rows along it lie over the open square.

For a clear system of tails the curves are the static curves of the system: the ribbons of the
diagram, the continuations of the other coupons, and the upper parts of the continuations of the
coupon itself (`RibbonGraphB.Diagram.TailSystem.exists_sweep_isGeneric_staticCurve`).
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

/-- **A generic sweep exists.** Let the tail of the coupon `c` of a system of tails be ruled
below the height `t₁` of its chart with the core `K` and the rows `w`, let `0 < a < b < z₀ < z₁`
be heights of the ruled part, and let `K₁` be a smooth curve of the plane that agrees with `K`
outside the heights between `b` and `z₀` and lies in the open square at these heights. Let
`ρ i` be finitely many smooth curves of space, run over the parameters from `0` to `e i`,
injective and pairwise disjoint on the open parameter intervals, that miss the graphs of `K`
and of `K₁` over the heights from `b` to `z₀`. Then there is a sweep of the tail with these
data that is generic with respect to the curves. -/
theorem exists_sweep_isGeneric {τ : D.TailSystem} {c : Fin D.graph.coupons} {t₁ : ℝ}
    {K w K₁ : ℝ → ℝ × ℝ} (h : (τ c).IsRuled t₁ K w) (hK₁ : ContDiff ℝ ∞ K₁) {a b z₀ z₁ : ℝ}
    (ha : 0 < a) (hab : a < b) (hbz : b < z₀) (hzz : z₀ < z₁) (hz₁ : z₁ < t₁ + (τ c).depth)
    (hout : ∀ z, z ∉ Ioo b z₀ → K₁ z = K z) (hsq : ∀ z ∈ Icc b z₀, K₁ z ∈ openSquare)
    {ι : Type*} [Finite ι] {ρ : ι → ℝ → ℝ × ℝ × ℝ} (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) {e : ι → ℝ}
    (hinj : ∀ i j, ∀ t ∈ Ioo 0 (e i), ∀ t' ∈ Ioo 0 (e j), ρ i t = ρ j t' → i = j ∧ t = t')
    (hmiss : ∀ z ∈ Icc b z₀, ∀ i, atHeight (K z) z ∉ ρ i '' Icc 0 (e i))
    (hmiss₁ : ∀ z ∈ Icc b z₀, ∀ i, atHeight (K₁ z) z ∉ ρ i '' Icc 0 (e i)) :
    ∃ S : τ.Sweep c, S.t₁ = t₁ ∧ S.K = K ∧ S.w = w ∧ S.K₁ = K₁ ∧ S.a = a ∧ S.b = b ∧
      S.z₀ = z₀ ∧ S.z₁ = z₁ ∧ S.IsGeneric ρ e := by
  -- The segments from `K` to `K₁` lie in the open square, with room `δ`.
  have hKsq : ∀ z ∈ Icc b z₀, K z ∈ openSquare := by
    intro z hz
    have h1 := h.add_smul_mem_openSquare (z := z) (by linarith [hz.1]) (by linarith [hz.2])
      (ξ := 0) ⟨by linarith [(τ c).halfWidth_pos], (τ c).halfWidth_pos.le⟩
    simpa using h1
  set seg : ℝ × ℝ → ℝ × ℝ := fun x => K x.1 + x.2 • (K₁ x.1 - K x.1) with hseg
  have hsegc : Continuous seg := by
    have h1 := h.contDiff_core.continuous
    have h2 := hK₁.continuous
    simp only [hseg]
    fun_prop
  have hcomp : IsCompact (seg '' (Icc b z₀ ×ˢ Icc (0 : ℝ) 1)) :=
    (isCompact_Icc.prod isCompact_Icc).image hsegc
  have hopen : IsOpen (openSquare) := isOpen_Ioo.prod isOpen_Ioo
  have hconv : Convex ℝ openSquare := (convex_Ioo 0 1).prod (convex_Ioo 0 1)
  have hsub : seg '' (Icc b z₀ ×ˢ Icc (0 : ℝ) 1) ⊆ openSquare := by
    rintro _ ⟨x, hx, rfl⟩
    exact hconv.add_smul_sub_mem (hKsq _ hx.1) (hsq _ hx.1) hx.2
  obtain ⟨δ, hδ, hthick⟩ := hcomp.exists_thickening_subset_open hopen hsub
  -- A bound of the rows.
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (h.contDiff_row.continuous.continuousOn (s := Icc b z₀))
  have hMp : 0 < |M| + 1 := by positivity
  have hw := (τ c).halfWidth_pos
  -- The cores of the sweep.
  have hm : ∀ i, ∀ t ∈ Icc 0 (e i), (ρ i t).2.2 ∈ Icc b z₀ →
      ((ρ i t).1, (ρ i t).2.1) ≠ K (ρ i t).2.2 := by
    intro i t ht hh hxy
    refine hmiss _ hh i ⟨t, ht, ?_⟩
    rw [← hxy]
    rfl
  have hm₁ : ∀ i, ∀ t ∈ Icc 0 (e i), (ρ i t).2.2 ∈ Icc b z₀ →
      ((ρ i t).1, (ρ i t).2.1) ≠ K₁ (ρ i t).2.2 := by
    intro i t ht hh hxy
    refine hmiss₁ _ hh i ⟨t, ht, ?_⟩
    rw [← hxy]
    rfl
  obtain ⟨F, hFs, hF0, hF1, hFout, hFε, hfin, hev, hsame⟩ := TailIndep.exists_sweep
    h.contDiff_core hK₁ hbz hout hρ (a := fun _ => 0) (b := e) hinj hm hm₁ (half_pos hδ)
  set bd : ℝ := min 1 (δ / (2 * ((τ c).halfWidth * (|M| + 1)))) with hbd
  have hbd0 : 0 < bd := lt_min one_pos (div_pos hδ (by positivity))
  have hmem : ∀ p : ℝ × ℝ, p.2 ∈ Icc b z₀ → ∀ ξ : ℝ, |ξ| ≤ (τ c).halfWidth * bd →
      F p + ξ • w p.2 ∈ openSquare := by
    intro p hp ξ hξ
    obtain ⟨α, hα, hlt⟩ := hFε p
    apply hthick
    rw [Metric.mem_thickening_iff]
    refine ⟨seg (p.2, α), ⟨(p.2, α), ⟨hp, hα⟩, rfl⟩, ?_⟩
    have h1 : ‖ξ • w p.2‖ ≤ δ / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |ξ| * ‖w p.2‖ ≤ ((τ c).halfWidth * bd) * (|M| + 1) :=
            mul_le_mul hξ ((hM _ hp).trans (by linarith [le_abs_self M])) (norm_nonneg _)
              (by positivity)
        _ ≤ ((τ c).halfWidth * (δ / (2 * ((τ c).halfWidth * (|M| + 1))))) * (|M| + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) hw.le)
              hMp.le
        _ = δ / 2 := by
            field_simp
    rw [dist_eq_norm]
    have e1 : F p + ξ • w p.2 - seg (p.2, α) =
        (F p - (K p.2 + α • (K₁ p.2 - K p.2))) + ξ • w p.2 := by
      simp only [hseg]
      abel
    calc ‖F p + ξ • w p.2 - seg (p.2, α)‖
        = ‖(F p - (K p.2 + α • (K₁ p.2 - K p.2))) + ξ • w p.2‖ := by rw [e1]
      _ ≤ ‖F p - (K p.2 + α • (K₁ p.2 - K p.2))‖ + ‖ξ • w p.2‖ := norm_add_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add_of_lt_of_le hlt h1
      _ = δ := add_halves δ
  refine ⟨
    { t₁ := t₁
      K := K
      w := w
      K₁ := K₁
      A := F
      a := a
      b := b
      z₀ := z₀
      z₁ := z₁
      bound := bd
      isRuled := h
      contDiff := hFs
      a_pos := ha
      a_lt := hab
      b_lt := hbz
      z₀_lt := hzz
      z₁_lt := hz₁
      bound_pos := hbd0
      bound_le := min_le_left _ _
      eq_of_nonpos := hF0
      eq_of_one_le := hF1
      eq_of_notMem := hFout
      mem_openSquare := hmem }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hfin.subset ?_
    rintro ⟨i, p⟩ ⟨h1, h2, h3⟩
    exact ⟨h1, h2, sub_eq_zero.1 h3⟩
  · intro i p hp
    exact (hev i p.1 p.2 hp.1 hp.2.1 (sub_eq_zero.1 hp.2.2)).2.2.2
  · intro i p j q hp hq hpq
    obtain ⟨rfl, h2⟩ := hsame i j p.1 p.2 q.2 hp.1 hp.2.1 (sub_eq_zero.1 hp.2.2) hq.1 hq.2.1
      (by rw [hpq]; exact sub_eq_zero.1 hq.2.2)
    exact ⟨rfl, Prod.ext hpq h2⟩
  · intro i p hp
    exact (hev i p.1 p.2 hp.1 hp.2.1 (sub_eq_zero.1 hp.2.2)).2.1
  · intro i p hp
    exact (hev i p.1 p.2 hp.1 hp.2.1 (sub_eq_zero.1 hp.2.2)).1
  · intro i p hp
    exact (hev i p.1 p.2 hp.1 hp.2.1 (sub_eq_zero.1 hp.2.2)).2.2.1

/-- **A generic sweep of a clear system of tails.** Let the tail of the coupon `c` of a clear
system of tails be ruled below the height `t₁` of its chart with the core `K` and the rows `w`,
let `0 < a < b < z₀ < z₁` be heights of the ruled part, and let `K₁` be a smooth curve of the
plane that agrees with `K` outside the heights between `b` and `z₀`, lies in the open square at
these heights, and whose graph over them misses the static set of the coupon. Then there is a
sweep of the tail with these data that is generic with respect to the static curves of the
system. -/
theorem exists_sweep_isGeneric_staticCurve {τ : D.TailSystem} (hτ : τ.IsClear)
    {c : Fin D.graph.coupons} {t₁ : ℝ} {K w K₁ : ℝ → ℝ × ℝ} (h : (τ c).IsRuled t₁ K w)
    (hK₁ : ContDiff ℝ ∞ K₁) {a b z₀ z₁ : ℝ} (ha : 0 < a) (hab : a < b) (hbz : b < z₀)
    (hzz : z₀ < z₁) (hz₁ : z₁ < t₁ + (τ c).depth) (hout : ∀ z, z ∉ Ioo b z₀ → K₁ z = K z)
    (hsq : ∀ z ∈ Icc b z₀, K₁ z ∈ openSquare)
    (hmiss₁ : ∀ z ∈ Icc b z₀, atHeight (K₁ z) z ∉ τ.staticSet c z₁) :
    ∃ S : τ.Sweep c, S.t₁ = t₁ ∧ S.K = K ∧ S.w = w ∧ S.K₁ = K₁ ∧ S.a = a ∧ S.b = b ∧
      S.z₀ = z₀ ∧ S.z₁ = z₁ ∧ S.IsGeneric τ.staticCurve (τ.staticEnd c z₁) := by
  have h0 : 0 ≤ z₁ := by linarith
  have hz₁d : z₁ ≤ (τ c).depth := by linarith [h.lt_zero]
  -- the middle column of the band misses the static set
  have hmiss : ∀ z ∈ Icc b z₀, atHeight (K z) z ∉ τ.staticSet c z₁ := by
    intro z hz hmem
    have hw := (τ c).halfWidth_pos
    have hq : ((τ c).column, z - (τ c).depth) ∈ (τ c).band :=
      ⟨⟨by simp only; linarith, by simp only; linarith⟩,
        ⟨by simp only; linarith [hz.1], by simp only; linarith [hz.2, h.lt_zero]⟩⟩
    have he : (τ c).chart ((τ c).column, z - (τ c).depth) = atHeight (K z) z := by
      rw [h.chart_eq _ (by simp only; linarith [hz.2])]
      simp [ruledChart]
    rcases hmem with (hr | hc) | hu
    · simp only [mem_iUnion] at hr
      obtain ⟨r, s, hs, e⟩ := hr
      exact hτ.strand_notMem c r s hs ⟨_, hq, he.trans e.symm⟩
    · simp only [mem_iUnion] at hc
      obtain ⟨c', hne, q', hq', e⟩ := hc
      exact disjoint_left.1 (hτ.disjoint c c' hne.symm) ⟨_, hq, he⟩ ⟨q', hq', e⟩
    · obtain ⟨q', ⟨hq', h1'⟩, e⟩ := hu
      have e' := hτ.injOn c (Or.inl hq') (Or.inr hq) (e.trans he.symm)
      rw [e'] at h1'
      simp only [sub_add_cancel] at h1'
      linarith [hz.2]
  refine exists_sweep_isGeneric h hK₁ ha hab hbz hzz hz₁ hout hsq τ.contDiff_staticCurve
    (fun i j t ht t' ht' e => hτ.isSeparated.staticCurve_inj c h0 ht ht' e) ?_ ?_
  · intro z hz i hi
    exact hmiss z hz ((τ.staticSet_eq_iUnion h0 hz₁d).symm ▸ mem_iUnion.2 ⟨i, hi⟩)
  · intro z hz i hi
    exact hmiss₁ z hz ((τ.staticSet_eq_iUnion h0 hz₁d).symm ▸ mem_iUnion.2 ⟨i, hi⟩)

end TailSystem

end Diagram

end RibbonGraphB
