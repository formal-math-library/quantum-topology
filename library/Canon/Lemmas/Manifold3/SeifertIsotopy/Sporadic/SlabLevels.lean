/-
The levels, the flow and the pushes around the two saddles of an exceptional slab.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.EventSlab
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.KnotFlowExists
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.PushedRun
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.BandPush

/-!
# The set-up of an exceptional slab

For each small margin `ρ` an exceptional slab has a flow keeping the knot between the heights
`v - 2 ρ` and `w + 2 ρ`, and for small radii the band at heights in `[v - ρ, w + ρ]` is pushed
into the solid tori beside it. Below `v` the level `v - ρ` has a low arc, each level in
`(v, v + ρ]` is regular with spanning arcs alone, and between them there is a saddle box. The
same holds at `w` for the opposite height.

## Main results

* `Manifold3.SeifertIsotopy.Thin.IsEventSlab.finite_crossings`
* `Manifold3.SeifertIsotopy.Thin.IsEventSlab.exists_eventually_saddle_margin`
* `Manifold3.SeifertIsotopy.Thin.IsEventSlab.eventually_exists_flow_push`
-/

open Set Function Filter Topology Port
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {h : M → ℝ} {γ : ℝ → M} {Θ : ℝ → M → M} {α : ℕ} {a : ℝ × ℝ → M}
  {V V' : Set M} {Φ Φ' : C(SolidTorus, M)} {ψ ψ' : C(ℝ × ℝ, Cover)} {δ δ' : ℝ} {q q' κ κ' : ℤ}
  {c c' d d' : ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- Small pushes of a band go to every level of the slab, and hold all lifts of middle heights. -/
theorem eventually_isBandPushed_levels (hh : Continuous h) (hΘ : IsKnotFlow h γ Θ c d)
    (hS : IsStripSide a V Φ ψ δ q κ) (hγ : Disjoint V (range γ)) (hc : c < c') (hd : d' < d) :
    ∀ᶠ η in 𝓝[>] (0 : I), (∀ T ∈ Icc c d, IsBandPushed h γ Θ a c d T Φ ψ c' d' η) ∧
      ∀ x, h (Φ (coverMap x)) ∈ Icc c' d' → x ∈ pushDomain h Φ c d η := by
  filter_upwards [nhdsWithin_le_nhds ((exists_isBandPushed hh hΘ (left_mem_Icc.2 hΘ.lt.le) hS hγ
    hc hd).and (eventually_mem_pushDomain hh Φ hc hd)), self_mem_nhdsWithin] with η hη hpos
  have hp := hη.1 hpos
  exact ⟨fun T hT => ⟨hp.continuous, hp.flow, hT, hp.pos, hp.off, hp.lift, hp.height⟩, hη.2⟩

namespace Thin.IsEventSlab

variable [T2Space M] [CompactSpace M] {U : Set ℝ} {t₀ v w t₁ : ℝ}
  (hs : IsEventSlab h γ α a U t₀ v w t₁) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
  (B : IsBandMap γ α a)
include hs hh B

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- The knot crosses each level of the slab finitely often. -/
theorem finite_crossings {T : ℝ} (hT : T ∈ Icc t₀ t₁) : (Set.range γ ∩ h ⁻¹' {T}).Finite := by
  have hd : Differentiable ℝ (h ∘ γ) := (hh.comp B.knot_smooth).contDiff.differentiable (by simp)
  have hfin : (Icc (0 : ℝ) 1 ∩ {s | h (γ s) = T}).Finite := by
    refine finite_setOf_of_isolated isCompact_Icc (isClosed_eq hd.continuous continuous_const)
      fun s hst => ?_
    filter_upwards [eventually_nhdsWithin_iff.1 ((hd s).hasDerivAt.eventually_ne
      (hs.knot s ((show h (γ s) = T from hst).symm ▸ hT)) (c := T))] with r hr hrT
    exact by_contra fun hne => hr hne hrT
  refine (hfin.image γ).subset ?_
  rintro x ⟨⟨s, rfl⟩, hst⟩
  refine ⟨Int.fract s, ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩,
    apply_fract_of_periodic B.knot_period s⟩
  show h (γ (Int.fract s)) = T
  rw [apply_fract_of_periodic B.knot_period s]
  exact hst

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- **The levels at the lower saddle.** For small margins the level below has a low arc and
those above span, with a simple band and a saddle box between. For the upper saddle take the slab
of the opposite height. -/
theorem exists_eventually_saddle_margin (G : IsGeneralPosition h γ a) :
    ∃ z, IsSaddleOrbit (h ∘ a) v z ∧ ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      HasLowArc (h ∘ a) (α : ℝ)⁻¹ (v - ρ) ∧
      (∀ t ∈ Ioc v (v + ρ), IsRegularLevel (h ∘ a) t ∧ IsSpanningLevel (h ∘ a) t ∧
        IsSimpleBand (h ∘ a) (v - ρ) t (α : ℝ)⁻¹ z) ∧
      ∃ e b, IsMorseBox (h ∘ a) (v - ρ) (v + ρ) z e 1 (-1) b := by
  obtain ⟨z, hz, ε, hε, hεw, hband⟩ := hs.exists_isSimpleBand hh B G
  refine ⟨z, hz, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε (sub_pos.2 hs.lower))] with ρ hρ
  obtain ⟨hρε, hρ₀⟩ := lt_min_iff.1 hρ.2
  have hlow : v - ρ ∈ Ico t₀ v := ⟨by linarith, by linarith [hρ.1]⟩
  have hI : ∀ t ∈ Ioc v (v + ρ), t ∈ Ioc v (v + ε) := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  refine ⟨hs.low_arc _ hlow, fun t ht => ⟨(hband _ hlow t (hI t ht)).high,
    hs.spanning t ⟨ht.1, by linarith [ht.2]⟩ (hband _ hlow t (hI t ht)).high,
    hband _ hlow t (hI t ht)⟩, hz.exists_isMorseBox
      (hband _ hlow _ (hI _ (right_mem_Ioc.2 (by linarith [hρ.1]))))
      ⟨hlow.2, by linarith [hρ.1]⟩⟩

/-- **The set-up of the slab.** For a small margin there is a flow keeping the knot, and for a
small radius both sides of the band push it to every level between. -/
theorem eventually_exists_flow_push (hS : IsStripSide a V Φ ψ δ q κ)
    (hS' : IsStripSide a V' Φ' ψ' δ' q' κ') (hcompl : V ∪ V' = (a '' strip)ᶜ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), t₀ < v - 3 * ρ ∧ v + ρ < w - ρ ∧ w + 3 * ρ < t₁ ∧
      (∀ t, t ∈ Ioc v (v + ρ) ∨ t ∈ Ico (w - ρ) w → IsRegularLevel (h ∘ a) t) ∧
      ∃ Θ, IsKnotFlow h γ Θ (v - 2 * ρ) (w + 2 * ρ) ∧ ∀ᶠ η in 𝓝[>] (0 : I),
        (∀ T ∈ Icc (v - 2 * ρ) (w + 2 * ρ),
          IsBandPushed h γ Θ a (v - 2 * ρ) (w + 2 * ρ) T Φ ψ (v - ρ) (w + ρ) η ∧
          IsBandPushed h γ Θ a (v - 2 * ρ) (w + 2 * ρ) T Φ' ψ' (v - ρ) (w + ρ) η) ∧
        (∀ x, h (Φ (coverMap x)) ∈ Icc (v - ρ) (w + ρ) →
          x ∈ pushDomain h Φ (v - 2 * ρ) (w + 2 * ρ) η) ∧
        ∀ x, h (Φ' (coverMap x)) ∈ Icc (v - ρ) (w + ρ) →
          x ∈ pushDomain h Φ' (v - 2 * ρ) (w + 2 * ρ) η := by
  obtain ⟨ε, hε, hεvw, hreg⟩ := hs.exists_regular_near
  have hoff : ∀ {W : Set M}, W ⊆ (a '' strip)ᶜ → Disjoint W (Set.range γ) := fun {W} hW =>
    disjoint_right.2 fun x hx hxW => by
      obtain ⟨s, rfl⟩ := hx
      refine hW hxW ⟨(-1, s / α), by simp [strip], ?_⟩
      rw [B.left_edge, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (by have := B.two_le; omega))]
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε (lt_min
    (show (0 : ℝ) < (v - t₀) / 3 by linarith [hs.lower])
    (show (0 : ℝ) < (t₁ - w) / 3 by linarith [hs.upper])))] with ρ hρ
  obtain ⟨h0, hlt⟩ := hρ
  obtain ⟨h1, h2, h3⟩ := by simpa only [lt_min_iff] using hlt
  refine ⟨by linarith, by linarith, by linarith, fun t ht => hreg t (ht.imp
    (fun h => ⟨h.1, by linarith [h.2]⟩) fun h => ⟨by linarith [h.1], h.2⟩), ?_⟩
  have hI : Icc (v - 3 * ρ) (w + 3 * ρ) ⊆ Icc t₀ t₁ := Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨Θ, hΘ⟩ := exists_isKnotFlow hh B.knot_smooth B.knot_period B.knot_injective
    B.knot_immersed (c₁ := v - 3 * ρ) (c := v - 2 * ρ) (d := w + 2 * ρ) (d₁ := w + 3 * ρ)
    (by linarith) (by linarith [hs.lt]) (by linarith) (fun x hx => hs.regular x (hI hx))
    fun s hx => hs.knot s (hI hx)
  refine ⟨Θ, hΘ, ?_⟩
  filter_upwards [eventually_isBandPushed_levels hh.continuous hΘ hS
      (hoff (subset_union_left.trans hcompl.subset)) (show v - 2 * ρ < v - ρ by linarith)
      (show w + ρ < w + 2 * ρ by linarith),
    eventually_isBandPushed_levels hh.continuous hΘ hS'
      (hoff (subset_union_right.trans hcompl.subset)) (show v - 2 * ρ < v - ρ by linarith)
      (show w + ρ < w + 2 * ρ by linarith)] with η hη hη'
  exact ⟨fun T hT => ⟨hη.1 T hT, hη'.1 T hT⟩, hη.2, hη'.2⟩

end Thin.IsEventSlab

end Manifold3.SeifertIsotopy

end
