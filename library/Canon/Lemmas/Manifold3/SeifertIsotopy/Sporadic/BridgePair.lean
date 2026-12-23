/-
A low and a high stretch moved together to flat bridges.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.BridgeCurve
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.FlatBridge

/-!
# A pair of bridges

A stretch of the knot below a low level and one above a high level, on disjoint intervals, are
moved by one isotopy to a bridge just above the low level and one just below the high level. On a
level between, the feet run once along the projections of the two arcs; the first bridge is steep
at its start and the second at its finish.

The result is stated for a pair of foot curves of any kind, as bridges also arise from stretches
moved across several columns of the band.

## Main definitions

* `Manifold3.SeifertIsotopy.Thin.IsLowStretch`, `Manifold3.SeifertIsotopy.Thin.IsLowBridge`,
  `Manifold3.SeifertIsotopy.Thin.IsHighBridge`
* `Manifold3.SeifertIsotopy.Thin.HasBridgePairs`

## Main results

* `Manifold3.SeifertIsotopy.Thin.hasBridgePairs_of_sideArc`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- An open set round a closed interval holds a slightly larger open one. -/
theorem exists_Ioo_subset_of_isOpen {p q η : ℝ} (hpq : p ≤ q) (hη : 0 < η) {W : Set ℝ}
    (hW : IsOpen W) (hsub : Icc p q ⊆ W) :
    ∃ η', 0 < η' ∧ η' ≤ η ∧ Ioo (p - η') (q + η') ⊆ W := by
  obtain ⟨ε, hε, hεs⟩ := isCompact_Icc.exists_thickening_subset_open hW hsub
  refine ⟨min ε η, lt_min hε hη, min_le_right _ _, fun u hu => hεs (Metric.mem_thickening_iff.2
    ⟨max p (min q u), ⟨le_max_left _ _, max_le hpq (min_le_left _ _)⟩, ?_⟩)⟩
  rw [Real.dist_eq, abs_lt]
  rcases le_or_gt u p with h1 | h1
  · rw [min_eq_right (by linarith), max_eq_left h1]
    constructor <;> linarith [hu.1, min_le_left ε η]
  rcases le_or_gt u q with h2 | h2
  · rw [min_eq_right h2, max_eq_right h1.le]
    constructor <;> linarith
  · rw [min_eq_left h2.le, max_eq_right hpq]
    constructor <;> linarith [hu.2, min_le_left ε η]

/-- A bridge curve on a smaller interval round the crossing. -/
theorem IsBridgeCurve.shrink {g : ℝ × ℝ → ℝ} {t e lam μ δ p q η η' : ℝ} {w : ℝ → ℝ × ℝ}
    {C : ℝ × ℝ → ℝ × ℝ} {y τ : ℝ → ℝ} (h : IsBridgeCurve g t e lam μ w C δ y τ p q η)
    (hpos : 0 < η') (hle : η' ≤ η) : IsBridgeCurve g t e lam μ w C δ y τ p q η' :=
  { h with
    pos := hpos
    bound := fun u hu => h.bound u ⟨by linarith [hu.1], by linarith [hu.2]⟩
    edge := fun u hu => h.edge u ⟨by linarith [hu.1], by linarith [hu.2]⟩ }

/-- On `[p, q]` the knot moved by `f` runs low in the slab in place of its stretch `[A, B]`: its
height is `t₀ + τ`, falling to `m` and then rising, and its foot on the level `T` runs along `W` by
`y`. -/
structure IsLowStretch {M : Type*} [TopologicalSpace M] (h : M → ℝ) (γ : ℝ → M)
    (Θ : ℝ → M → M) (f : M → M) (t₀ t₁ T : ℝ) (W : ℝ → M) (A B ρ : ℝ) (y τ : ℝ → ℝ)
    (p q η m : ℝ) : Prop where
  y_smooth : ContDiff ℝ ∞ y
  τ_smooth : ContDiff ℝ ∞ τ
  start_mem : p ∈ Ioo (A - ρ) A
  finish_mem : q ∈ Ioo B (B + ρ)
  pos : 0 < η
  η_le : η ≤ ρ
  min_mem : m ∈ Ioo p q
  y_mono : StrictMonoOn y (Icc p q)
  y_left : ∀ u ≤ p, y u = -1
  y_right : ∀ u, q ≤ u → y u = 1
  y_deriv : ∀ u ∈ Ioo p q, 0 < deriv y u
  layer : ∀ u ∈ Ioo (p - η) (q + η), t₀ + τ u ∈ Ioo t₀ t₁ ∧ h (f (γ u)) = t₀ + τ u ∧
    f (γ u) = Θ (t₀ + τ u - T) (W (y u))
  bound : ∀ u ∈ Icc p q, τ u ≤ ρ
  falls : ∀ u ∈ Ico p m, deriv τ u < 0
  rises : ∀ u ∈ Ioc m q, 0 < deriv τ u

/-- A low stretch is a low bridge when it is steep at its start: at `a₁` it is as high as at the
start and its foot is still `ζ`-near the start. -/
structure IsLowBridge {M : Type*} [TopologicalSpace M] (h : M → ℝ) (γ : ℝ → M)
    (Θ : ℝ → M → M) (f : M → M) (t₀ t₁ T : ℝ) (W : ℝ → M) (A B ρ ζ : ℝ) (y τ : ℝ → ℝ)
    (p q η m a₁ : ℝ) : Prop extends IsLowStretch h γ Θ f t₀ t₁ T W A B ρ y τ p q η m where
  steep_mem : a₁ ∈ Ioo m q
  steep_height : τ a₁ = τ p
  steep_foot : ∀ u ∈ Icc p a₁, y u ≤ -1 + ζ

/-- On `[p, q]` the knot moved by `f` runs high in the slab in place of its stretch `[A, B]`, with
height `t₁ - τ`. -/
structure IsHighStretch {M : Type*} [TopologicalSpace M] (h : M → ℝ) (γ : ℝ → M)
    (Θ : ℝ → M → M) (f : M → M) (t₀ t₁ T : ℝ) (W : ℝ → M) (A B ρ : ℝ) (y τ : ℝ → ℝ)
    (p q η m : ℝ) : Prop where
  y_smooth : ContDiff ℝ ∞ y
  τ_smooth : ContDiff ℝ ∞ τ
  start_mem : p ∈ Ioo (A - ρ) A
  finish_mem : q ∈ Ioo B (B + ρ)
  pos : 0 < η
  η_le : η ≤ ρ
  min_mem : m ∈ Ioo p q
  y_mono : StrictMonoOn y (Icc p q)
  y_left : ∀ u ≤ p, y u = -1
  y_right : ∀ u, q ≤ u → y u = 1
  y_deriv : ∀ u ∈ Ioo p q, 0 < deriv y u
  layer : ∀ u ∈ Ioo (p - η) (q + η), t₁ - τ u ∈ Ioo t₀ t₁ ∧ h (f (γ u)) = t₁ - τ u ∧
    f (γ u) = Θ (t₁ - τ u - T) (W (y u))
  bound : ∀ u ∈ Icc p q, τ u ≤ ρ
  falls : ∀ u ∈ Ico p m, deriv τ u < 0
  rises : ∀ u ∈ Ioc m q, 0 < deriv τ u

/-- A high stretch is a high bridge when it is steep at its finish. -/
structure IsHighBridge {M : Type*} [TopologicalSpace M] (h : M → ℝ) (γ : ℝ → M)
    (Θ : ℝ → M → M) (f : M → M) (t₀ t₁ T : ℝ) (W : ℝ → M) (A B ρ ζ : ℝ) (y τ : ℝ → ℝ)
    (p q η m b₁ : ℝ) : Prop extends IsHighStretch h γ Θ f t₀ t₁ T W A B ρ y τ p q η m where
  steep_mem : b₁ ∈ Ioo p m
  steep_height : τ b₁ = τ q
  steep_foot : ∀ u ∈ Icc b₁ q, 1 - ζ ≤ y u

/-- The stretches `[A₁, B₁]` and `[A₂, B₂]` become by an isotopy, fixed off them, a low bridge
along `W` and a high bridge along `W'`, as short and as steep as wanted. -/
def HasBridgePairs {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (h : M → ℝ) (γ : ℝ → M) (Θ : ℝ → M → M) (t₀ t₁ T A₁ B₁ A₂ B₂ : ℝ) (W W' : ℝ → M) : Prop :=
  ∀ ρ ζ : ℝ, 0 < ρ → 0 < ζ → B₁ + 5 * ρ ≤ A₂ → B₂ + 5 * ρ ≤ A₁ + 1 → t₀ + 2 * ρ < t₁ →
    ∃ (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (y τ y' τ' : ℝ → ℝ) (p q η m a₁ p' q' η' m' b₁ : ℝ),
      Homeomorph.IsotopicThrough ⊤ f.toHomeomorph 1 ∧
      IsLowBridge h γ Θ f t₀ t₁ T W A₁ B₁ ρ ζ y τ p q η m a₁ ∧
      IsHighBridge h γ Θ f t₀ t₁ T W' A₂ B₂ ρ ζ y' τ' p' q' η' m' b₁ ∧
      ∀ u ∈ Ico (A₁ - 2 * ρ) (A₁ - 2 * ρ + 1), u ∉ Ioo p q → u ∉ Ioo p' q' → f (γ u) = γ u

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M]
  {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M} {h : M → ℝ} {Θ : ℝ → M → M} {t₀ t₁ T c d : ℝ}

/-- **A low and a high stretch become flat bridges.** -/
theorem hasBridgePairs_of_sideArc (o : Manifold.Orientation (𝓡 3) M) (B : IsBandMap γ α a)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg₀ : IsRegularLevel (h ∘ a) t₀)
    (hreg₁ : IsRegularLevel (h ∘ a) t₁) (hΘ : IsKnotFlow h γ Θ c d)
    (hfin : ∀ v ∈ Icc c d, (range γ ∩ h ⁻¹' {v}).Finite)
    {e e' μ μ' A₁ B₁ A₂ B₂ : ℝ} {w w' : ℝ → ℝ × ℝ}
    (hμ : ∀ u : ℝ, a (e, (α : ℝ)⁻¹ * u + μ) = γ u)
    (hμ' : ∀ u : ℝ, a (e', (α : ℝ)⁻¹ * u + μ') = γ u)
    (hlow : IsSideArc (h ∘ a) t₀ e ((α : ℝ)⁻¹ * A₁ + μ) ((α : ℝ)⁻¹ * B₁ + μ) w)
    (hhigh : IsSideArc (fun z => -(h ∘ a) z) (-t₁) e'
      ((α : ℝ)⁻¹ * A₂ + μ') ((α : ℝ)⁻¹ * B₂ + μ') w')
    (hc : c ≤ t₀) (hd : t₁ ≤ d) :
    HasBridgePairs h γ Θ t₀ t₁ T A₁ B₁ A₂ B₂ (fun r => levelProj h Θ T (a (w r)))
      fun r => levelProj h Θ T (a (w' r)) := by
  intro ρ ζ hρ hζ hw₁ hw₂ hmid
  classical
  have hlam : 0 < (α : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (by have := B.two_le; omega))
  obtain ⟨C, δ, y, τ, p, q, η₀, m, a₁, hK₀, hp, hpA, hBq, hq, hη₀, hm, ha₁, hτb, hdown, hup, hτa,
    hyζ⟩ := hlow.exists_bridgeCurve hreg₀ hlam hρ hζ
  obtain ⟨C', δ', y', τ', p', q', η₁, m', b₁, hK₁, hp', hpA', hBq', hq', hη₁, hm', hb₁, hτb',
    hdown', hup', hτb₁, hyζ'⟩ := hhigh.exists_bridgeCurve_finish hreg₁.neg hlam hρ hζ
  -- shrink the intervals into the slab
  obtain ⟨η, hη, hηη₀, hslab⟩ := exists_Ioo_subset_of_isOpen hK₀.lt.le hK₀.pos
    (W := {u | t₀ < t₀ + τ u ∧ t₀ + τ u < t₁})
    ((isOpen_lt continuous_const (continuous_const.add hK₀.τ_smooth.continuous)).inter
      (isOpen_lt (continuous_const.add hK₀.τ_smooth.continuous) continuous_const))
    fun u hu => ⟨by linarith [(hτb u hu).1], by linarith [(hτb u hu).2]⟩
  obtain ⟨η', hη', hηη₁, hslab'⟩ := exists_Ioo_subset_of_isOpen hK₁.lt.le hK₁.pos
    (W := {u | t₀ < t₁ - τ' u ∧ t₁ - τ' u < t₁})
    ((isOpen_lt continuous_const (continuous_const.sub hK₁.τ_smooth.continuous)).inter
      (isOpen_lt (continuous_const.sub hK₁.τ_smooth.continuous) continuous_const))
    fun u hu => ⟨by linarith [(hτb' u hu).2], by linarith [(hτb' u hu).1]⟩
  have K₀ := hK₀.shrink hη hηη₀
  have K₁ := (hK₁.shrink hη' hηη₁).neg
  simp only [neg_neg] at K₁
  set C₁ : ℝ × ℝ → ℝ × ℝ := fun z => C' (z.1, -z.2)
  set τ₁ : ℝ → ℝ := fun u => -τ' u
  set u₀ := A₁ - 2 * ρ
  set cut := (q + p') / 2
  set O₀ := Ioo (p - η) (q + η)
  set O₁ := Ioo (p' - η') (q' + η')
  set N := Ioo p q ∪ Ioo p' q'
  set L : ℝ → ℝ × ℝ := fun u =>
    if u < cut then (e, (α : ℝ)⁻¹ * u + μ) else (e', (α : ℝ)⁻¹ * u + μ')
  set cc : ℝ → ℝ × ℝ := fun u => if u < cut then C (y u, τ u) else C₁ (y' u, τ₁ u)
  have hcut₀ : ∀ u ∈ O₀, u < cut := fun u hu => by simp only [cut]; linarith [hu.2]
  have hcut₁ : ∀ u ∈ O₁, ¬u < cut := fun u hu => by simp only [cut]; linarith [hu.1]
  have hOw : O₀ ∪ O₁ ⊆ Ioo u₀ (u₀ + 1) := by
    rintro u (hu | hu) <;> constructor <;> simp only [u₀] <;>
      linarith [hu.1, hu.2, hK₁.lt, hK₀.lt]
  have hI₀ : Icc p q ⊆ O₀ := Icc_subset_Ioo (by linarith) (by linarith)
  have hI₁ : Icc p' q' ⊆ O₁ := Icc_subset_Ioo (by linarith) (by linarith)
  have hNK : closure N ⊆ Icc p q ∪ Icc p' q' := closure_minimal
    (union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self)
    (isClosed_Icc.union isClosed_Icc)
  have heq₀ : ∀ u ∈ O₀, cc =ᶠ[𝓝 u] (fun u => C (y u, τ u)) ∧
      L =ᶠ[𝓝 u] fun u => (e, (α : ℝ)⁻¹ * u + μ) := fun u hu =>
    ⟨eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun r hr => if_pos (hcut₀ r hr),
      eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun r hr => if_pos (hcut₀ r hr)⟩
  have heq₁ : ∀ u ∈ O₁, cc =ᶠ[𝓝 u] (fun u => C₁ (y' u, τ₁ u)) ∧
      L =ᶠ[𝓝 u] fun u => (e', (α : ℝ)⁻¹ * u + μ') := fun u hu =>
    ⟨eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun r hr => if_neg (hcut₁ r hr),
      eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun r hr => if_neg (hcut₁ r hr)⟩
  have hline : ∀ e μ : ℝ, ContDiff ℝ ∞ fun u : ℝ => ((e, (α : ℝ)⁻¹ * u + μ) : ℝ × ℝ) :=
    fun _ _ => contDiff_const.prodMk ((contDiff_const.mul contDiff_id).add contDiff_const)
  obtain ⟨f, hf, hfO, hfout⟩ := B.exists_isotopic_replace o (L := L) (c := cc)
    (isOpen_Ioo.union isOpen_Ioo)
    ((isCompact_Icc.union isCompact_Icc).of_isClosed_subset isClosed_closure hNK)
    (hNK.trans (union_subset_union hI₀ hI₁)) hOw
    (by
      rintro u (hu | hu)
      · exact ((hline e μ).contDiffAt.congr_of_eventuallyEq (heq₀ u hu).2).contDiffWithinAt
      · exact ((hline e' μ').contDiffAt.congr_of_eventuallyEq (heq₁ u hu).2).contDiffWithinAt)
    (by
      rintro u (hu | hu)
      · exact (K₀.smooth.contDiffAt.congr_of_eventuallyEq (heq₀ u hu).1).contDiffWithinAt
      · exact (K₁.smooth.contDiffAt.congr_of_eventuallyEq (heq₁ u hu).1).contDiffWithinAt)
    (fun u hu => by
      rcases hu with hu | hu
      · rw [(heq₀ u hu).2.self_of_nhds]; exact hlow.edge_eq
      · rw [(heq₁ u hu).2.self_of_nhds]; exact hhigh.edge_eq)
    (fun u hu => by
      rcases hu with hu | hu
      · rw [(heq₀ u hu).2.self_of_nhds]; exact hμ u
      · rw [(heq₁ u hu).2.self_of_nhds]; exact hμ' u)
    (fun u hu hN => by
      rcases hu with hu | hu
      · rw [(heq₀ u hu).1.self_of_nhds, (heq₀ u hu).2.self_of_nhds]
        exact K₀.edge u hu fun hm => hN (Or.inl hm)
      · rw [(heq₁ u hu).1.self_of_nhds, (heq₁ u hu).2.self_of_nhds]
        exact K₁.edge u hu fun hm => hN (Or.inr hm))
    (fun u hu => by
      rcases hu with hu | hu
      · rw [(heq₀ u (hI₀ (Ioo_subset_Icc_self hu))).1.self_of_nhds]; exact K₀.inside hu
      · rw [(heq₁ u (hI₁ (Ioo_subset_Icc_self hu))).1.self_of_nhds]; exact K₁.inside hu)
    (fun u hu r hr k he => by
      have hper : ∀ z, h (a (z + (0, (k : ℝ)))) = h (a z) := fun z =>
        congrArg h (by simpa using B.period.zsmul k z)
      rcases hu with hu | hu <;> rcases hr with hr | hr
      · rw [(heq₀ u (hI₀ (Ioo_subset_Icc_self hu))).1.self_of_nhds,
          (heq₀ r (hI₀ (Ioo_subset_Icc_self hr))).1.self_of_nhds] at he
        exact K₀.injective hu hr he
      · rw [(heq₀ u (hI₀ (Ioo_subset_Icc_self hu))).1.self_of_nhds,
          (heq₁ r (hI₁ (Ioo_subset_Icc_self hr))).1.self_of_nhds] at he
        have h1 := congrArg (h ∘ a) he
        rw [K₀.height (hI₀ (Ioo_subset_Icc_self hu)), comp_apply, hper] at h1
        have h2 := K₁.height (hI₁ (Ioo_subset_Icc_self hr))
        simp only [comp_apply] at h2
        rw [h2] at h1
        simp only [τ₁] at h1
        linarith [(hτb u (Ioo_subset_Icc_self hu)).2, (hτb' r (Ioo_subset_Icc_self hr)).2]
      · rw [(heq₁ u (hI₁ (Ioo_subset_Icc_self hu))).1.self_of_nhds,
          (heq₀ r (hI₀ (Ioo_subset_Icc_self hr))).1.self_of_nhds] at he
        have h1 := congrArg (h ∘ a) he
        rw [K₁.height (hI₁ (Ioo_subset_Icc_self hu)), comp_apply, hper] at h1
        have h2 := K₀.height (hI₀ (Ioo_subset_Icc_self hr))
        simp only [comp_apply] at h2
        rw [h2] at h1
        simp only [τ₁] at h1
        linarith [(hτb r (Ioo_subset_Icc_self hr)).2, (hτb' u (Ioo_subset_Icc_self hu)).2]
      · rw [(heq₁ u (hI₁ (Ioo_subset_Icc_self hu))).1.self_of_nhds,
          (heq₁ r (hI₁ (Ioo_subset_Icc_self hr))).1.self_of_nhds] at he
        exact K₁.injective hu hr he)
    (fun u hu => by
      rcases hu with hu | hu
      · rw [(heq₀ u hu).1.deriv_eq]; exact K₀.velocity hlam.ne' hu
      · rw [(heq₁ u hu).1.deriv_eq]; exact K₁.velocity hlam.ne' hu)
  have hf₀ : ∀ u ∈ O₀, f (γ u) = a (C (y u, τ u)) := fun u hu => by
    rw [hfO u (Or.inl hu), (heq₀ u hu).1.self_of_nhds]
  have hf₁ : ∀ u ∈ O₁, f (γ u) = a (C₁ (y' u, τ₁ u)) := fun u hu => by
    rw [hfO u (Or.inr hu), (heq₁ u hu).1.self_of_nhds]
  have hstay : ∀ u ∈ Ico u₀ (u₀ + 1), u ∉ Ioo p q → u ∉ Ioo p' q' → f (γ u) = γ u := by
    intro u hu h1 h2
    by_cases hu₀ : u ∈ O₀
    · rw [hf₀ u hu₀, K₀.edge u hu₀ h1]
      exact hμ u
    by_cases hu₁ : u ∈ O₁
    · rw [hf₁ u hu₁, K₁.edge u hu₁ h2]
      exact hμ' u
    · exact hfout u hu fun h => h.elim hu₀ hu₁
  have hw0 : ∀ u ∈ Ioo p q, u ∉ Ioo p' q' := fun u hu hu' => by linarith [hu.2, hu'.1]
  obtain ⟨g, hg, hgO, hgfix, hgout⟩ := exists_isotopic_flatten (T := T) B hh K₀.chart hΘ hfin
    ⟨hc, by linarith⟩ f K₀.y_smooth K₀.τ_smooth K₀.lt hη (fun u hu => hOw (Or.inl hu))
    (fun u hu => ⟨hf₀ u hu, K₀.bound u hu⟩)
    (fun u hu => ⟨by linarith [(hslab hu).1], by linarith [(hslab hu).2]⟩)
    (fun u hu hu' => hstay u (Ioo_subset_Ico_self (hOw (Or.inl hu))) hu'
      fun h' => hcut₁ u (hI₁ (Ioo_subset_Icc_self h')) (hcut₀ u hu))
    (fun r hr hr' => by
      by_cases hr₁ : r ∈ Ioo p' q'
      · refine Or.inr fun u hu he => ?_
        rw [hf₁ r (hI₁ (Ioo_subset_Icc_self hr₁))] at he
        have h2 := K₁.height (hI₁ (Ioo_subset_Icc_self hr₁))
        simp only [comp_apply] at h2
        rw [h2] at he
        simp only [τ₁] at he
        linarith [(hτb u hu).2, (hτb' r (Ioo_subset_Icc_self hr₁)).2]
      · exact Or.inl (hstay r hr (fun h' => hr' (hI₀ (Ioo_subset_Icc_self h'))) hr₁))
    K₀.y_mono K₀.y_left K₀.y_right K₀.y_deriv fun u hu => by
      rcases hu.1.eq_or_lt with h' | h'
      · exact Or.inr (h' ▸ K₀.ends.1)
      rcases hu.2.eq_or_lt with h'' | h''
      · exact Or.inr (h''.symm ▸ K₀.ends.2)
      · exact Or.inl ⟨h', h''⟩
  have hdisj : ∀ u ∈ O₁, u ∉ O₀ := fun u hu hu' => hcut₁ u hu (hcut₀ u hu')
  obtain ⟨g', hg', hg'O, hg'fix, hg'out⟩ := exists_isotopic_flatten (T := T) B hh K₁.chart hΘ hfin
    ⟨by linarith, hd⟩ (f.trans g) K₁.y_smooth K₁.τ_smooth K₁.lt hη'
    (fun u hu => hOw (Or.inr hu))
    (fun u hu => ⟨(hgout u (Ioo_subset_Ico_self (hOw (Or.inr hu))) (hdisj u hu)).trans (hf₁ u hu),
      K₁.bound u hu⟩)
    (fun u hu => by
      obtain ⟨h1, h2⟩ := hslab' hu
      show t₁ + -τ' u ∈ Icc c d
      constructor <;> linarith)
    (fun u hu hu' => (hgout u (Ioo_subset_Ico_self (hOw (Or.inr hu))) (hdisj u hu)).trans
      (hstay u (Ioo_subset_Ico_self (hOw (Or.inr hu)))
        (fun h' => hdisj u hu (hI₀ (Ioo_subset_Icc_self h'))) hu'))
    (fun r hr hr' => by
      by_cases hr₀ : r ∈ Ioo p q
      · refine Or.inr fun u hu he => ?_
        have := (hgO r (hI₀ (Ioo_subset_Icc_self hr₀))).1
        rw [show h (g (f (γ r))) = h ((f.trans g) (γ r)) from rfl, he] at this
        simp only [τ₁] at this
        linarith [(hτb r (Ioo_subset_Icc_self hr₀)).2, (hτb' u hu).2]
      · refine Or.inl ?_
        by_cases hrO : r ∈ O₀
        · exact hgfix r hrO hr₀
        · exact (hgout r hr hrO).trans
            (hstay r hr hr₀ fun h' => hr' (hI₁ (Ioo_subset_Icc_self h'))))
    K₁.y_mono K₁.y_left K₁.y_right K₁.y_deriv fun u hu => by
      rcases hu.1.eq_or_lt with h' | h'
      · exact Or.inr (h' ▸ K₁.ends.1)
      rcases hu.2.eq_or_lt with h'' | h''
      · exact Or.inr (h''.symm ▸ K₁.ends.2)
      · exact Or.inl ⟨h', h''⟩
  have hiso : Homeomorph.IsotopicThrough ⊤ ((f.trans g).trans g').toHomeomorph 1 := by
    have h1 := hg'.mul (hg.mul hf)
    rw [mul_one, mul_one] at h1
    exact h1
  refine ⟨(f.trans g).trans g', y, τ, y', τ', p, q, η, m, a₁, p', q', η', m', b₁, hiso,
    ⟨⟨K₀.y_smooth, K₀.τ_smooth, ⟨hp, hpA⟩, ⟨hBq, hq⟩, hη, hηη₀.trans hη₀, hm, K₀.y_mono,
      K₀.y_left, K₀.y_right, K₀.y_deriv, fun u hu => ?_, fun u hu => (hτb u hu).2, hdown, hup⟩,
      ha₁, hτa, hyζ⟩,
    ⟨⟨hK₁.y_smooth, hK₁.τ_smooth, ⟨hp', hpA'⟩, ⟨hBq', hq'⟩, hη', hηη₁.trans hη₁, hm',
      hK₁.y_mono, hK₁.y_left, hK₁.y_right, hK₁.y_deriv, fun u hu => ?_,
      fun u hu => (hτb' u hu).2, hdown', hup'⟩, hb₁, hτb₁, hyζ'⟩, fun u hu hu₁ hu₂ => ?_⟩
  · have hmove : ((f.trans g).trans g') (γ u) = g (f (γ u)) :=
      hg'out u (Ioo_subset_Ico_self (hOw (Or.inl hu))) fun h' => hdisj u h' hu
    rw [hmove]
    exact ⟨⟨(hslab hu).1, (hslab hu).2⟩, (hgO u hu).1, by rw [(hgO u hu).2, K₀.arc]⟩
  · obtain ⟨h1, h2⟩ := hg'O u hu
    simp only [τ₁, ← sub_eq_add_neg] at h1 h2
    exact ⟨⟨(hslab' hu).1, (hslab' hu).2⟩, h1, h2.trans (by rw [K₁.arc])⟩
  · show g' ((f.trans g) (γ u)) = γ u
    by_cases h₁ : u ∈ O₁
    · exact hg'fix u h₁ hu₂
    rw [hg'out u hu h₁]
    by_cases h₀ : u ∈ O₀
    · exact hgfix u h₀ hu₁
    · exact (hgout u hu h₀).trans (hstay u hu hu₁ hu₂)

end Manifold3.SeifertIsotopy.Thin
