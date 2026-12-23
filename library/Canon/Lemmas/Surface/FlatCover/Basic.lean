/-
Flat structures with cone points on simply connected surfaces with a group of deck transformations.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Connected.Basic

/-!
# The universal cover of a pair of measured foliations

A transverse pair of measured foliations lifts to the universal cover `X` of the punctured
surface as an atlas into `ℂ` whose changes are `z ↦ ± z + c`, with cone points at the lifts of
the singular points and cusps over the punctures.  Near either kind of special point the
structure is a chain of closed quarter discs without centre, the quarter of index `k` read in the
direction `i ^ k`; the chain closes up after `2 p` quarters at a singular point with `p` prongs
and does not close up at a cusp.

The leaves are the maps of real intervals which are natural for the coordinate `t` or `t i`.  A
deck transformation separates a complete leaf when the two ends of its orbits lie in different
components of the complement of the leaf; it is horizontally long when it separates the vertical
leaves through both ends of a long horizontal segment.  These notions replace the lengths of
geodesics in the proof that pseudo-Anosov mapping classes are loxodromic on the curve graph.

* `Surface.IsNatural`, `Surface.FlatCover`: the structure.
* `Surface.FlatCover.IsHSeg`, `IsVSeg`: leaf segments, parametrised by transverse measure.
* `Surface.FlatCover.Separates`, `HLong`, `VAnchor`.
* `Surface.FlatCover.IsStretch`: lifts of maps which stretch the two measures.
* `Surface.FlatCover.rotate`: the structure with the two foliations exchanged.
* `Surface.FlatCover.IsIrreducible`: what a pseudo-Anosov map forces on the pair.
-/

open Complex Filter Topology Set

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- The map `f` reads as `z ↦ ± z + c` in the given charts near each point of `U`. -/
def IsNatural (charts : Set (OpenPartialHomeomorph X ℂ)) (f : ℂ → X) (U : Set ℂ) : Prop :=
  ∀ z ∈ U, ∃ e ∈ charts, ∃ (σ : ℤˣ) (c : ℂ), f z ∈ e.source ∧
    ∀ᶠ w in 𝓝[U] z, f w ∈ e.source ∧ e (f w) = ((σ : ℤ) : ℂ) * w + c

/-- The closed quarter disc of radius `r` without its centre. -/
def quarterDisc (r : ℝ) : Set ℂ :=
  {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z ≠ 0 ∧ ‖z‖ < r}

/-- An atlas with changes `z ↦ ± z + c` on the universal cover `X` of a surface of finite type,
invariant under the deck group `G`, with the stars of its special points. -/
structure FlatCover (G X : Type*) [Group G] [MulAction G X] [TopologicalSpace X] where
  /-- The natural charts. -/
  charts : Set (OpenPartialHomeomorph X ℂ)
  compatible : ∀ e ∈ charts, ∀ e' ∈ charts, ∀ x ∈ e.source ∩ e'.source, ∃ (σ : ℤˣ) (c : ℂ),
    ∀ᶠ w in 𝓝 x, e' w = ((σ : ℤ) : ℂ) * e w + c
  smul_natural : ∀ (γ : G) f U, IsNatural charts f U → IsNatural charts (fun z => γ • f z) U
  /-- The special points: singular points and cusps. -/
  Special : Type
  countable_special : Countable Special
  /-- A singular point has a point of `X`, a cusp has none. -/
  point : Special → Option X
  /-- The number of quarters around a special point, zero at a cusp. -/
  period : Special → ℕ
  period_eq_zero_iff : ∀ q, period q = 0 ↔ point q = none
  six_le_period : ∀ q, period q ≠ 0 → 6 ≤ period q
  even_period : ∀ q, Even (period q)
  /-- The radius of the stars. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- The quarters of the stars. -/
  quarter : Special → ℤ → ℂ → X
  quarter_natural : ∀ q (k : ℤ),
    IsNatural charts (fun w => quarter q k (w / I ^ k)) ((fun z => I ^ k * z) '' quarterDisc radius)
  quarter_glue : ∀ q (k : ℤ) (t : ℝ), 0 < t → t < radius →
    quarter q k (t * I) = quarter q (k + 1) t
  quarter_periodic : ∀ q (k : ℤ), quarter q (k + period q) = quarter q k
  quarter_injective : ∀ q q' (k k' : ℤ) (z z' : ℂ), z ∈ quarterDisc radius →
    z' ∈ quarterDisc radius → 0 < z.re → 0 < z'.re → quarter q k z = quarter q' k' z' →
      q = q' ∧ z = z' ∧ (period q : ℤ) ∣ k' - k
  mem_nhds_point : ∀ q x, point q = some x → ∀ s ∈ Ioo 0 radius,
    insert x (⋃ k, quarter q k '' quarterDisc s) ∈ 𝓝 x
  tendsto_point : ∀ q x, point q = some x → ∀ k,
    Tendsto (quarter q k) (𝓝[quarterDisc radius] 0) (𝓝 x)
  eventually_notMem_compact : ∀ q, point q = none → ∀ K : Set X, IsCompact K →
    ∃ s > 0, ∀ k, ∀ z ∈ quarterDisc s, quarter q k z ∉ K
  smul_quarter : ∀ (γ : G) q, ∃ (q' : Special) (s : ℤ), Even s ∧
    point q' = (point q).map (γ • ·) ∧
      ∀ k, ∀ z ∈ quarterDisc radius, γ • quarter q k z = quarter q' (k + s) z
  /-- Each point is singular or has a natural chart. -/
  exists_chart : ∀ x, (∀ q, point q ≠ some x) → ∃ e ∈ charts, x ∈ e.source
  notMem_source : ∀ q x, point q = some x → ∀ e ∈ charts, x ∉ e.source
  /-- Away from the stars of radius `2 ρ` there are embedded squares of size `ρ`. -/
  exists_square : ∃ ρ₀ > 0, ∀ ρ ∈ Ioc 0 ρ₀, ∀ x, (∀ q, point q ≠ some x) →
    (∀ q k z, z ∈ quarterDisc (2 * ρ) → quarter q k z ≠ x) →
      ∃ f : ℂ → X, f 0 = x ∧ IsNatural charts f {z | |z.re| < ρ ∧ |z.im| < ρ} ∧
        InjOn f {z | |z.re| < ρ ∧ |z.im| < ρ} ∧
        ∀ (γ : G) (z w : ℂ), |z.re| < ρ → |z.im| < ρ → |w.re| < ρ → |w.im| < ρ →
          γ • f z = f w → γ = 1
  /-- The surface is compact away from its punctures. -/
  exists_compact : ∀ s > 0, ∃ K : Set X, IsCompact K ∧ ∀ x, (∃ γ : G, γ • x ∈ K) ∨
    ∃ q k z, point q = none ∧ z ∈ quarterDisc s ∧ quarter q k z = x
  exists_nhds_disjoint : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ γ : G, ((γ • ·) '' U ∩ U).Nonempty → γ = 1
  finite_smul_inter : ∀ K : Set X, IsCompact K → {γ : G | ((γ • ·) '' K ∩ K).Nonempty}.Finite

namespace FlatCover

variable {G : Type*} [Group G] [MulAction G X] (D : FlatCover G X)

/-- A horizontal segment, parametrised by the vertical measure. -/
def IsHSeg (g : ℝ → X) (s : Set ℝ) : Prop :=
  IsNatural D.charts (fun z => g z.re) (Complex.ofReal '' s)

/-- A vertical segment, parametrised by the horizontal measure. -/
def IsVSeg (g : ℝ → X) (s : Set ℝ) : Prop :=
  IsNatural D.charts (fun z => g z.im) ((fun t : ℝ => (t : ℂ) * I) '' s)

/-- The deck transformation has the two ends of its orbit on different sides of the set. -/
def Separates (γ : G) (L : Set X) : Prop :=
  ∃ y, ∀ᶠ k : ℕ in atTop, γ ^ k • y ∉ L ∧
    γ⁻¹ ^ k • y ∈ Lᶜ \ connectedComponentIn Lᶜ (γ ^ k • y)

/-- The deck transformation separates the complete vertical leaves through both ends of a
horizontal segment of length at least `H`. -/
def HLong (γ : G) (H : ℝ) : Prop :=
  ∃ g a m₀ m₁, H ≤ a ∧ D.IsHSeg g (Icc 0 a) ∧ D.IsVSeg m₀ univ ∧ D.IsVSeg m₁ univ ∧
    m₀ 0 = g 0 ∧ m₁ 0 = g a ∧ Separates γ (range m₀) ∧ Separates γ (range m₁)

/-- The orbits of the deck transformation end, in both directions, on the side of `x` of the
set. -/
def EndsBeside (γ : G) (L : Set X) (x : X) : Prop :=
  ∃ y, ∀ᶠ k : ℕ in atTop,
    γ ^ k • y ∈ connectedComponentIn Lᶜ x ∧ γ⁻¹ ^ k • y ∈ connectedComponentIn Lᶜ x

/-- A vertical segment of length `ε` whose horizontal leaves are all separated, while the
vertical leaves at horizontal distance at least `40 ε` along them leave both ends beside it. -/
def VAnchor (γ : G) (ε : ℝ) : Prop :=
  ∃ g, D.IsVSeg g (Icc 0 ε) ∧ ∀ t ∈ Icc 0 ε, ∀ l, D.IsHSeg l univ → l 0 = g t →
    Separates γ (range l) ∧ ∀ a, 40 * ε ≤ |a| → ∀ m, D.IsVSeg m univ → m 0 = l a →
      EndsBeside γ (range m) (g t)

/-- No horizontal segment joins two special points. -/
def NoSaddle : Prop :=
  ∀ (g : ℝ → X) (a : ℝ) (q q' : D.Special) (k k' : ℤ), 0 < a → D.IsHSeg g (Ioo 0 a) →
    (∀ᶠ t in 𝓝[>] (0 : ℝ), g t = D.quarter q k t) →
      ¬ ∀ᶠ t in 𝓝[>] (0 : ℝ), g (a - t) = D.quarter q' k' t

/-- No complete horizontal leaf closes up, in `X` or under a deck transformation. -/
def NoInvariantLeaf : Prop :=
  ∀ g, D.IsHSeg g univ → Function.Injective g ∧
    ∀ γ : G, γ ≠ 1 → (γ • ·) '' range g ≠ range g

/-- Every long horizontal segment meets a translate of every vertical segment of a given
length. -/
def IsMinimal : Prop :=
  ∀ ε > 0, ∃ H > 0, ∀ g m, D.IsHSeg g (Icc 0 H) → D.IsVSeg m (Icc 0 ε) →
    ∃ γ : G, ∃ s ∈ Icc 0 H, ∃ t ∈ Icc 0 ε, g s = γ • m t

/-- The map `Φ` normalises the deck group and is `(x, y) ↦ (c x, y / c)` in natural
coordinates. -/
def IsStretch (Φ : X ≃ₜ X) (θ : G ≃* G) (c : ℝ) : Prop :=
  (∀ (γ : G) x, Φ (γ • x) = θ γ • Φ x) ∧ ∀ f U, IsNatural D.charts f U →
    IsNatural D.charts (fun z => Φ (f ⟨z.re / c, z.im * c⟩))
      ((fun z : ℂ => (⟨c * z.re, z.im / c⟩ : ℂ)) '' U)

/-- The chart turned by a quarter turn. -/
noncomputable def turnChart (e : OpenPartialHomeomorph X ℂ) : OpenPartialHomeomorph X ℂ :=
  e.transHomeomorph (Homeomorph.mulLeft₀ I I_ne_zero)

/-- A turned chart has the same source. -/
theorem turnChart_source (e : OpenPartialHomeomorph X ℂ) : (turnChart e).source = e.source := by
  simp [turnChart]

/-- A turned chart multiplies the coordinate by `i`. -/
theorem turnChart_apply (e : OpenPartialHomeomorph X ℂ) (x : X) : turnChart e x = I * e x := by
  rfl

/-- A map is natural for the turned charts when it is natural in the turned parameter. -/
theorem isNatural_turnChart {C : Set (OpenPartialHomeomorph X ℂ)} {f : ℂ → X} {U : Set ℂ} :
    IsNatural (turnChart '' C) f U ↔ IsNatural C (fun z => f (I * z)) ((-I * ·) '' U) := by
  have hz : ∀ z : ℂ, I * (-I * z) = z := fun z => by
    rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
  have hI : -I * I = 1 := by rw [neg_mul, I_mul_I, neg_neg]
  let h := Homeomorph.mulLeft₀ (-I) (neg_ne_zero.2 I_ne_zero)
  have hmap : ∀ z, map (-I * ·) (𝓝[U] z) = 𝓝[(-I * ·) '' U] (-I * z) := fun z =>
    h.isEmbedding.map_nhdsWithin_eq U z
  refine ⟨?_, fun H z hzU => ?_⟩
  · rintro H _ ⟨z, hzU, rfl⟩
    obtain ⟨_, ⟨e, he, rfl⟩, σ, c, hs, hev⟩ := H z hzU
    simp only [turnChart_source, turnChart_apply] at hs hev
    refine ⟨e, he, σ, -I * c, by simp only [hz]; exact hs, ?_⟩
    rw [← hmap, eventually_map]
    filter_upwards [hev] with w ⟨hw, hw'⟩
    refine ⟨by simp only [hz]; exact hw, ?_⟩
    simp only [hz]
    linear_combination (-I) * hw' - e (f w) * hI
  · obtain ⟨e, he, σ, c, hs, hev⟩ := H _ (mem_image_of_mem _ hzU)
    simp only [hz] at hs
    refine ⟨turnChart e, mem_image_of_mem _ he, σ, I * c, by rwa [turnChart_source], ?_⟩
    rw [← hmap, eventually_map] at hev
    filter_upwards [hev] with w ⟨hw, hw'⟩
    simp only [hz] at hw hw'
    refine ⟨by rwa [turnChart_source], ?_⟩
    rw [turnChart_apply]
    linear_combination I * hw' - ((σ : ℤ) : ℂ) * w * I_mul_I

/-- The structure with the two foliations exchanged: all charts turned by a quarter turn, so
that the quarter of index `k` becomes the one of index `k + 1`. -/
noncomputable def rotate : FlatCover G X where
  charts := turnChart '' D.charts
  compatible := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ x hx
    rw [turnChart_source, turnChart_source] at hx
    obtain ⟨σ, c, h⟩ := D.compatible e he e' he' x hx
    refine ⟨σ, I * c, h.mono fun w hw => ?_⟩
    rw [turnChart_apply, turnChart_apply]
    rw [hw]
    ring
  smul_natural γ f U h := isNatural_turnChart.2 (D.smul_natural γ _ _ (isNatural_turnChart.1 h))
  Special := D.Special
  countable_special := D.countable_special
  point := D.point
  period := D.period
  period_eq_zero_iff := D.period_eq_zero_iff
  six_le_period := D.six_le_period
  even_period := D.even_period
  radius := D.radius
  radius_pos := D.radius_pos
  quarter q k := D.quarter q (k - 1)
  quarter_natural q k := by
    rw [isNatural_turnChart]
    have hk : (I : ℂ) ^ k = I * I ^ (k - 1) := by
      conv_lhs => rw [show k = 1 + (k - 1) by ring, zpow_add₀ I_ne_zero, zpow_one]
    have h1 : (fun z => D.quarter q (k - 1) (I * z / I ^ k)) =
        fun w => D.quarter q (k - 1) (w / I ^ (k - 1)) := funext fun w => by
      rw [hk, mul_div_mul_left _ _ I_ne_zero]
    have h2 : (-I * ·) '' ((fun z => I ^ k * z) '' quarterDisc D.radius) =
        (fun z => I ^ (k - 1) * z) '' quarterDisc D.radius := by
      rw [image_image]
      refine image_congr fun z _ => ?_
      rw [hk]
      linear_combination (-(I ^ (k - 1) * z)) * I_mul_I
    rw [h1, h2]
    exact D.quarter_natural q (k - 1)
  quarter_glue q k t h1 h2 := by
    rw [D.quarter_glue q (k - 1) t h1 h2, show k - 1 + 1 = k + 1 - 1 by ring]
  quarter_periodic q k := by
    rw [show k + (D.period q : ℤ) - 1 = k - 1 + D.period q by ring, D.quarter_periodic]
  quarter_injective q q' k k' z z' hz hz' h h' e := by
    obtain ⟨h1, h2, h3⟩ := D.quarter_injective q q' (k - 1) (k' - 1) z z' hz hz' h h' e
    exact ⟨h1, h2, by simpa using h3⟩
  mem_nhds_point q x hx s hs := by
    refine mem_of_superset (D.mem_nhds_point q x hx s hs) (insert_subset_insert ?_)
    refine iUnion_subset fun k => subset_iUnion_of_subset (k + 1) ?_
    rw [add_sub_cancel_right]
  tendsto_point q x hx k := D.tendsto_point q x hx (k - 1)
  eventually_notMem_compact q hq K hK := by
    obtain ⟨s, hs, h⟩ := D.eventually_notMem_compact q hq K hK
    exact ⟨s, hs, fun k => h (k - 1)⟩
  smul_quarter γ q := by
    obtain ⟨q', s, hs, hp, h⟩ := D.smul_quarter γ q
    refine ⟨q', s, hs, hp, fun k z hz => ?_⟩
    rw [h (k - 1) z hz, show k - 1 + s = k + s - 1 by ring]
  exists_chart x hx := by
    obtain ⟨e, he, hxe⟩ := D.exists_chart x hx
    exact ⟨turnChart e, mem_image_of_mem _ he, by rwa [turnChart_source]⟩
  notMem_source := by
    rintro q x hx _ ⟨e, he, rfl⟩
    rw [turnChart_source]
    exact D.notMem_source q x hx e he
  exists_square := by
    obtain ⟨ρ₀, hρ₀, h⟩ := D.exists_square
    refine ⟨ρ₀, hρ₀, fun ρ hρ x hx hstar => ?_⟩
    obtain ⟨f, hf0, hf, hinj, hfree⟩ := h ρ hρ x hx fun q k z hz => by
      simpa using hstar q (k + 1) z hz
    have hz : ∀ z : ℂ, I * (-I * z) = z := fun z => by
      rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
    have him : (-I * ·) '' {z : ℂ | |z.re| < ρ ∧ |z.im| < ρ} =
        {z : ℂ | |z.re| < ρ ∧ |z.im| < ρ} := by
      refine Subset.antisymm (image_subset_iff.2 fun z hz' => ?_) fun z hz' =>
        ⟨I * z, ?_, by linear_combination (-z) * I_mul_I⟩
      · simpa [and_comm] using hz'
      · simpa [and_comm] using hz'
    refine ⟨fun z => f (-I * z), by simpa using hf0, ?_, fun z hz1 w hw1 e => ?_,
      fun γ z w h1 h2 h3 h4 e => hfree γ (-I * z) (-I * w) (by simpa using h2) (by simpa using h1)
        (by simpa using h4) (by simpa using h3) e⟩
    · rw [isNatural_turnChart, him]
      have : (fun z => f (-I * (I * z))) = f := funext fun z => by
        congr 1; linear_combination (-z) * I_mul_I
      rw [this]
      exact hf
    · have := hinj (him ▸ mem_image_of_mem _ hz1) (him ▸ mem_image_of_mem _ hw1) e
      exact mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) this
  exists_compact s hs := by
    obtain ⟨K, hK, h⟩ := D.exists_compact s hs
    refine ⟨K, hK, fun x => (h x).imp_right ?_⟩
    rintro ⟨q, k, z, hq, hz, e⟩
    exact ⟨q, k + 1, z, hq, hz, by simpa using e⟩
  exists_nhds_disjoint := D.exists_nhds_disjoint
  finite_smul_inter := D.finite_smul_inter

/-- The deck transformation carries the star of the special point onto itself. -/
def Fixes (γ : G) (q : D.Special) : Prop :=
  ∃ s : ℤ, ∀ k, ∀ z ∈ quarterDisc D.radius, γ • D.quarter q k z = D.quarter q (k + s) z

/-- What a pseudo-Anosov map forces on a pair of foliations, in both directions. -/
structure IsIrreducible : Prop where
  noSaddle : D.NoSaddle
  noInvariantLeaf : D.NoInvariantLeaf
  isMinimal : D.IsMinimal
  noSaddle_rotate : D.rotate.NoSaddle
  noInvariantLeaf_rotate : D.rotate.NoInvariantLeaf
  isMinimal_rotate : D.rotate.IsMinimal

end FlatCover

end Surface
