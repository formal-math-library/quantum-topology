/-
Product blocks of a cut system: a band around circles, cut along the arcs of the circle.
-/
import Canon.Lemmas.Skein.FiniteGeneration.ArcSystem
import Canon.Lemmas.Skein.FiniteGeneration.LineChart
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Product blocks of a cut system

Near an end circle of a bordism, and near the seam of a gluing, a surface is a product: a *band*
`c : ℝ × N → F` over an open set `J` of levels (`Skein.IsBand`), `N` a closed one-manifold cut
into arcs at finitely many feet (`Skein.ArcSystem`).  This file cuts such bands into cells and
edges:

* a *level piece* covers one level circle `c ({m} × N)` by the closed arcs, as edges, with the
  points over the feet as vertices;
* a *half block* covers the open band `c ((lo, hi) × N)` between two levels by the products of
  the interval with the open arcs, as cells, and of the closed interval with the feet, as
  edges;
* an *end block* does the same for the band `c ((0, hi) × N)` which runs out to the level `0`
  (not a level of the band: an end circle of the surface), the edges being rays.

## Main results

* `Skein.IsBand.isPlaneChart`, `Skein.IsBand.isPlaneChart_swap`: a band read through charts of
  the line in both factors is a plane chart.
* `Skein.IsBand.exists_levelPiece`, `Skein.IsBand.exists_halfBlock`,
  `Skein.IsBand.exists_endBlock`: the three pieces, with what they cover and their vertices.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

namespace ArcSystem

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
  {Q : Set N} (A : ArcSystem N Q)

/-- An inner point of an arc is not a foot. -/
theorem arc_notMem {a : A.Arc} {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : A.arc a x ∉ Q :=
  fun h => disjoint_left.1 (A.disjoint_feet a) (mem_image_of_mem _ hx) h

/-- A point of a closed arc is a foot exactly when it is one of its two end points. -/
theorem arc_mem_iff {a : A.Arc} {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    A.arc a x ∈ Q ↔ x = -1 ∨ x = 1 := by
  constructor
  · intro h
    by_contra hcon
    rw [not_or] at hcon
    exact A.arc_notMem ⟨lt_of_le_of_ne hx.1 (Ne.symm hcon.1), lt_of_le_of_ne hx.2 hcon.2⟩ h
  · rintro (rfl | rfl)
    · exact A.arc_neg_one_mem a
    · exact A.arc_one_mem a

/-- Two different closed arcs meet at most in end points of both. -/
theorem eq_or_eq_of_arc_eq {a b : A.Arc} (hab : a ≠ b) {x x' : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (hx' : x' ∈ Icc (-1 : ℝ) 1) (h : A.arc a x = A.arc b x') :
    (x = -1 ∨ x = 1) ∧ (x' = -1 ∨ x' = 1) := by
  by_cases hQ : A.arc a x ∈ Q
  · exact ⟨(A.arc_mem_iff hx).1 hQ, (A.arc_mem_iff hx').1 (h ▸ hQ)⟩
  · exfalso
    have h1 : x ∈ Ioo (-1 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne hx.1 fun hh => hQ ?_, lt_of_le_of_ne hx.2 fun hh => hQ ?_⟩
      · rw [← hh]
        exact A.arc_neg_one_mem a
      · rw [hh]
        exact A.arc_one_mem a
    have h2 : x' ∈ Ioo (-1 : ℝ) 1 := by
      rw [h] at hQ
      refine ⟨lt_of_le_of_ne hx'.1 fun hh => hQ ?_, lt_of_le_of_ne hx'.2 fun hh => hQ ?_⟩
      · rw [← hh]
        exact A.arc_neg_one_mem b
      · rw [hh]
        exact A.arc_one_mem b
    exact disjoint_left.1 (A.disjoint_arc a b hab) (mem_image_of_mem _ h1)
      (h ▸ mem_image_of_mem _ h2)

/-- Different arcs end at different feet. -/
theorem arc_one_injective : Injective fun a => A.arc a 1 := by
  intro a b hab
  obtain ⟨a', -, huniq⟩ := A.existsUnique_arc_one _ (A.arc_one_mem a)
  rw [huniq a rfl, huniq b hab.symm]

/-- The closed arcs cover the manifold. -/
theorem exists_arc_eq_of_mem_Icc (y : N) : ∃ a, ∃ x ∈ Icc (-1 : ℝ) 1, A.arc a x = y := by
  by_cases hy : y ∈ Q
  · obtain ⟨a, ha, -⟩ := A.existsUnique_arc_one y hy
    exact ⟨a, 1, ⟨by norm_num, le_rfl⟩, ha⟩
  · obtain ⟨a, x, hx, rfl⟩ := A.exists_arc_eq hy
    exact ⟨a, x, Ioo_subset_Icc_self hx, rfl⟩

end ArcSystem

/-- The map `φ : ℝ → ℝ` is a **chart of the line into `J`**: an injective local diffeomorphism
with values in `J`. -/
structure IsLineChart (φ : ℝ → ℝ) (J : Set ℝ) : Prop where
  /-- The chart is injective. -/
  injective : Injective φ
  /-- The chart is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ φ
  /-- The chart takes its values in `J`. -/
  mem : ∀ t, φ t ∈ J

/-- A smooth function with positive derivative and values in `J` is a chart of the line into
`J`. -/
theorem isLineChart_of_deriv_pos {φ : ℝ → ℝ} {J : Set ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hd : ∀ t, 0 < deriv φ t) (hJ : ∀ t, φ t ∈ J) : IsLineChart φ J :=
  ⟨(strictMono_of_deriv_pos hd).injective,
    Manifold.isLocalDiffeomorph_of_deriv_ne_zero hφ fun t => (hd t).ne', hJ⟩

/-- A chart of the line into `J` is a chart into every larger set. -/
theorem IsLineChart.mono {φ : ℝ → ℝ} {J J' : Set ℝ} (h : IsLineChart φ J) (hJ : J ⊆ J') :
    IsLineChart φ J' :=
  ⟨h.injective, h.isLocalDiffeomorph, fun t => hJ (h.mem t)⟩

/-- A chart of the line read backwards is a chart of the line. -/
theorem IsLineChart.comp_neg {φ : ℝ → ℝ} {J : Set ℝ} (h : IsLineChart φ J) :
    IsLineChart (fun x => φ (-x)) J := by
  refine ⟨fun x y hxy => neg_injective (h.injective hxy), fun x => ?_, fun t => h.mem _⟩
  have hneg : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun x : ℝ => -x :=
    Manifold.isLocalDiffeomorph_of_deriv_ne_zero contDiff_neg fun t => by simp
  exact (hneg x).comp 𝓘(ℝ, ℝ) ℝ (h.isLocalDiffeomorph (-x))

/-- Every open interval is the range of a chart of the line. -/
theorem exists_isLineChart_range_eq_Ioo {lo hi : ℝ} (h : lo < hi) :
    ∃ σ : ℝ → ℝ, IsLineChart σ (Ioo lo hi) ∧ range σ = Ioo lo hi := by
  obtain ⟨σ, hσ, hd, -, -, hr⟩ := Manifold.exists_contDiff_deriv_pos_range_eq_Ioo
    (lo := lo) (a := lo + (hi - lo) / 3) (b := lo + 2 * (hi - lo) / 3) (hi := hi)
    (by linarith) (by linarith) (by linarith)
  exact ⟨σ, isLineChart_of_deriv_pos hσ hd fun t => hr ▸ mem_range_self t, hr⟩

/-- A point of an open set of the line is the value at `0` of a chart of the line into the
set. -/
theorem exists_isLineChart_apply_zero {J : Set ℝ} (hJ : IsOpen J) {m : ℝ} (hm : m ∈ J) :
    ∃ k : ℝ → ℝ, IsLineChart k J ∧ k 0 = m := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hJ m hm
  rw [Real.ball_eq_Ioo] at hsub
  obtain ⟨g, hg, hd, h1, -, hr⟩ := Manifold.exists_contDiff_deriv_pos_range_eq_Ioo
    (lo := m - δ) (a := m) (b := m + δ / 2) (hi := m + δ) (by linarith) (by linarith)
    (by linarith)
  refine ⟨fun x => g (x - 1), isLineChart_of_deriv_pos
    (hg.comp (contDiff_id.sub contDiff_const)) (fun t => ?_)
    fun t => hsub (hr ▸ mem_range_self _), ?_⟩
  · rw [deriv_comp_sub_const]
    exact hd _
  · change g (0 - 1) = m
    rw [zero_sub, h1]

/-- A closed interval in an open set `J` of the line is the image of `[-1, 1]` under an
increasing chart of the line into `J`. -/
theorem exists_isLineChart_image_Icc {J : Set ℝ} (hJ : IsOpen J) {lo hi : ℝ} (h : lo < hi)
    (hsub : Icc lo hi ⊆ J) :
    ∃ g : ℝ → ℝ, IsLineChart g J ∧ StrictMono g ∧ g (-1) = lo ∧ g 1 = hi ∧
      g '' Icc (-1) 1 = Icc lo hi := by
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.isOpen_iff.1 hJ lo (hsub ⟨le_rfl, h.le⟩)
  obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.isOpen_iff.1 hJ hi (hsub ⟨h.le, le_rfl⟩)
  rw [Real.ball_eq_Ioo] at hsub₁ hsub₂
  obtain ⟨g, hg, hd, h1, h2, hr⟩ := Manifold.exists_contDiff_deriv_pos_range_eq_Ioo
    (lo := lo - δ₁) (a := lo) (b := hi) (hi := hi + δ₂) (by linarith) h (by linarith)
  have hmono : StrictMono g := strictMono_of_deriv_pos hd
  have hmem : ∀ t, g t ∈ J := fun t => by
    have ht : g t ∈ Ioo (lo - δ₁) (hi + δ₂) := hr ▸ mem_range_self t
    rcases lt_or_ge (g t) lo with h' | h'
    · exact hsub₁ ⟨ht.1, by linarith⟩
    · rcases le_or_gt (g t) hi with h'' | h''
      · exact hsub ⟨h', h''⟩
      · exact hsub₂ ⟨by linarith, ht.2⟩
  refine ⟨g, isLineChart_of_deriv_pos hg hd hmem, hmono, h1, h2, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨h1 ▸ hmono.monotone hx.1, h2 ▸ hmono.monotone hx.2⟩
  · intro hy
    obtain ⟨x, rfl⟩ : y ∈ range g := by
      rw [hr]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    refine ⟨x, ⟨?_, ?_⟩, rfl⟩
    · exact hmono.le_iff_le.1 (h1 ▸ hy.1)
    · exact hmono.le_iff_le.1 (h2 ▸ hy.2)

/-- A half-open interval `(0, hi]` in an open set `J` of the line is the image of `[-1, ∞)`
under a decreasing chart of the line into `J`, which takes the value `hi` at `-1` only. -/
theorem exists_isLineChart_image_Ici {J : Set ℝ} (hJ : IsOpen J) {hi : ℝ} (h : 0 < hi)
    (hsub : Ioc 0 hi ⊆ J) :
    ∃ r : ℝ → ℝ, IsLineChart r J ∧ r (-1) = hi ∧ (∀ x, r x = hi → x = -1) ∧
      r '' Ici (-1) = Ioc 0 hi := by
  obtain ⟨δ, hδ, hsub'⟩ := Metric.isOpen_iff.1 hJ hi (hsub ⟨h, le_rfl⟩)
  rw [Real.ball_eq_Ioo] at hsub'
  obtain ⟨g, hg, hd, -, h2, hr⟩ := Manifold.exists_contDiff_deriv_pos_range_eq_Ioo
    (lo := 0) (a := hi / 2) (b := hi) (hi := hi + δ) (by linarith) (by linarith) (by linarith)
  have hmono : StrictMono g := strictMono_of_deriv_pos hd
  have hmem : ∀ t, g t ∈ J := fun t => by
    have ht : g t ∈ Ioo 0 (hi + δ) := hr ▸ mem_range_self t
    rcases le_or_gt (g t) hi with h' | h'
    · exact hsub ⟨ht.1, h'⟩
    · exact hsub' ⟨by linarith, ht.2⟩
  refine ⟨fun x => g (-x), (isLineChart_of_deriv_pos hg hd hmem).comp_neg, ?_, fun x hx => ?_, ?_⟩
  · change g (- -1) = hi
    rw [neg_neg, h2]
  · have : -x = 1 := hmono.injective (hx.trans h2.symm)
    linarith
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have ht : g (-x) ∈ Ioo 0 (hi + δ) := hr ▸ mem_range_self _
      exact ⟨ht.1, h2 ▸ hmono.monotone (by linarith [show (-1 : ℝ) ≤ x from hx])⟩
    · intro hy
      obtain ⟨x, rfl⟩ : y ∈ range g := by
        rw [hr]
        exact ⟨hy.1, by linarith [hy.2]⟩
      have hx : x ≤ 1 := hmono.le_iff_le.1 (h2 ▸ hy.2)
      exact ⟨-x, by change -1 ≤ -x; linarith, by change g (- -x) = g x; rw [neg_neg]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
  {c : ℝ × N → F} {J : Set ℝ}

namespace IsBand

/-- Two points of a band over levels of the band agree only if their levels and their points of
the circle agree. -/
theorem eq_of_eq (hc : IsBand I c J) {s s' : ℝ} {y y' : N} (hs : s ∈ J) (hs' : s' ∈ J)
    (h : c (s, y) = c (s', y')) : s = s' ∧ y = y' := by
  have := hc.injOn (show (s, y) ∈ J ×ˢ (univ : Set N) from ⟨hs, mem_univ _⟩)
    (show (s', y') ∈ J ×ˢ (univ : Set N) from ⟨hs', mem_univ _⟩) h
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- A band read through a chart of the line into its levels and a chart of the line in the
circle is a plane chart. -/
theorem isPlaneChart (hc : IsBand I c J) {φ : ℝ → ℝ} (hφ : IsLineChart φ J) {θ : ℝ → N}
    (hθi : Injective θ) (hθ : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ θ) :
    IsPlaneChart I fun p : ℝ × ℝ => c (φ p.1, θ p.2) := by
  constructor
  · rintro ⟨x, y⟩ ⟨x', y'⟩ h
    obtain ⟨h1, h2⟩ := hc.eq_of_eq (hφ.mem x) (hφ.mem x') h
    exact Prod.ext (hφ.injective h1) (hθi h2)
  · intro p
    have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
        (Prod.map φ θ) p := (hφ.isLocalDiffeomorph p.1).prodMap (hθ p.2)
    have h2 := h1.comp I F (hc.isLocalDiffeomorphAt (Prod.map φ θ p) (hφ.mem p.1))
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact h2

/-- A band read through a chart of the line in the circle and a chart of the line into its
levels, in this order, is a plane chart. -/
theorem isPlaneChart_swap (hc : IsBand I c J) {φ : ℝ → ℝ} (hφ : IsLineChart φ J) {θ : ℝ → N}
    (hθi : Injective θ) (hθ : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ θ) :
    IsPlaneChart I fun p : ℝ × ℝ => c (φ p.2, θ p.1) := by
  obtain ⟨hinj, hloc⟩ := hc.isPlaneChart hφ hθi hθ
  refine ⟨fun p q hpq => Prod.swap_injective (hinj hpq), fun p => ?_⟩
  have hswap : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (Prod.swap : ℝ × ℝ → ℝ × ℝ) := by
    have h : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
      (Diffeomorph.prodComm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞).isLocalDiffeomorph
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact (hswap p).comp I F (hloc p.swap)

variable {Q : Set N}

/-- **A block of a band.**  The cells are the products of the levels in the range of the chart
`σ` with the open arcs of the circle; the edges are the products of the levels `g x`, for the
parameters `x` of an edge, with the feet, one edge for each arc, over its second end point. -/
def block (hc : IsBand I c J) (A : ArcSystem N Q) (ray : Bool) {σ τ g : ℝ → ℝ}
    (hσ : IsLineChart σ J) (hτ : IsLineChart τ (Ioo (-1) 1)) (hg : IsLineChart g J) :
    CutPiece I F where
  Cell := A.Arc
  Edge := A.Arc
  cell a := fun p => c (σ p.1, A.arc a (τ p.2))
  edge a := fun p => c (g p.1, A.arc a (1 + p.2))
  ray _ := ray
  isPlaneChart_cell a := hc.isPlaneChart hσ ((A.injective_arc a).comp hτ.injective)
    fun y => (hτ.isLocalDiffeomorph y).comp (𝓡 1) N (A.isLocalDiffeomorph_arc a (τ y))
  isPlaneChart_edge a := hc.isPlaneChart hg ((A.injective_arc a).comp (add_right_injective 1))
    fun y => ((Manifold.isLocalDiffeomorph_of_deriv_ne_zero
      (contDiff_const.add contDiff_id) fun t => by simp) y).comp (𝓡 1) N
        (A.isLocalDiffeomorph_arc a (1 + y))
  disjoint_cell a b hab := by
    rw [disjoint_left]
    rintro z ⟨p, rfl⟩ ⟨p', hp'⟩
    obtain ⟨-, h2⟩ := hc.eq_of_eq (hσ.mem _) (hσ.mem _) hp'
    exact disjoint_left.1 (A.disjoint_arc b a (Ne.symm hab)) (mem_image_of_mem _ (hτ.mem p'.2))
      (h2 ▸ mem_image_of_mem _ (hτ.mem p.2))
  disjoint_cell_edge a b := by
    rw [disjoint_left]
    rintro z ⟨p, rfl⟩ ⟨p', hp', h⟩
    obtain ⟨-, h2⟩ := hc.eq_of_eq (hg.mem _) (hσ.mem _) h
    have h0 : p'.2 = 0 := hp'.2
    rw [h0, add_zero] at h2
    exact A.arc_notMem (hτ.mem p.2) (h2 ▸ A.arc_one_mem b)
  mem_edgeEnds_of_edge_eq a b hab x hx x' hx' h := by
    obtain ⟨-, h2⟩ := hc.eq_of_eq (hg.mem _) (hg.mem _) h
    simp only [add_zero] at h2
    exact absurd (A.arc_one_injective h2) hab

section Block

variable (hc : IsBand I c J) (A : ArcSystem N Q) (ray : Bool) {σ τ g : ℝ → ℝ}
  (hσ : IsLineChart σ J) (hτ : IsLineChart τ (Ioo (-1) 1)) (hg : IsLineChart g J)

/-- The cells of a block lie over the levels in the range of the chart `σ`. -/
theorem range_cell_block (a : A.Arc) :
    range ((hc.block A ray hσ hτ hg).cell a) ⊆ c '' (range σ ×ˢ univ) := by
  rintro z ⟨p, rfl⟩
  exact ⟨(σ p.1, A.arc a (τ p.2)), ⟨mem_range_self _, mem_univ _⟩, rfl⟩

/-- The edge of a block over a foot. -/
theorem edgeSet_block (a : A.Arc) :
    (hc.block A ray hσ hτ hg).edgeSet a = c '' ((g '' edgeDom ray) ×ˢ {A.arc a 1}) := by
  ext z
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    rw [mem_singleton_iff] at hy
    subst hy
    exact ⟨(g x, A.arc a 1), ⟨mem_image_of_mem _ hx, rfl⟩, by
      change c (g x, A.arc a 1) = c (g x, A.arc a (1 + 0))
      rw [add_zero]⟩
  · rintro ⟨⟨s, y⟩, ⟨⟨x, hx, rfl⟩, hy⟩, rfl⟩
    rw [mem_singleton_iff] at hy
    subst hy
    exact ⟨(x, 0), ⟨hx, rfl⟩, by
      change c (g x, A.arc a (1 + 0)) = c (g x, A.arc a 1)
      rw [add_zero]⟩

/-- What a block covers: the levels in the range of `σ` away from the feet, and the levels
`g x`, for the parameters `x` of an edge, over the feet. -/
theorem carrier_block (hτr : range τ = Ioo (-1) 1) :
    (hc.block A ray hσ hτ hg).carrier =
      c '' (range σ ×ˢ Qᶜ) ∪ c '' ((g '' edgeDom ray) ×ˢ Q) := by
  ext z
  constructor
  · rintro (hz | hz)
    · obtain ⟨a, p, rfl⟩ := mem_iUnion.1 hz
      exact Or.inl ⟨(σ p.1, A.arc a (τ p.2)), ⟨mem_range_self _, A.arc_notMem (hτ.mem p.2)⟩, rfl⟩
    · obtain ⟨a, hz⟩ := mem_iUnion.1 hz
      rw [edgeSet_block hc A ray hσ hτ hg a] at hz
      obtain ⟨q, ⟨hq1, hq2⟩, rfl⟩ := hz
      rw [mem_singleton_iff] at hq2
      exact Or.inr ⟨q, ⟨hq1, hq2 ▸ A.arc_one_mem a⟩, rfl⟩
  · rintro (⟨⟨s, y⟩, ⟨⟨x, rfl⟩, hy⟩, rfl⟩ | ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩)
    · obtain ⟨a, t, ht, rfl⟩ := A.exists_arc_eq hy
      rw [← hτr] at ht
      obtain ⟨u, rfl⟩ := ht
      exact CutPiece.mem_carrier_of_mem_cell (j := a) ⟨(x, u), rfl⟩
    · obtain ⟨a, rfl, -⟩ := A.existsUnique_arc_one y hy
      refine CutPiece.mem_carrier_of_mem_edgeSet (a := a) ?_
      rw [edgeSet_block hc A ray hσ hτ hg a]
      exact ⟨(s, A.arc a 1), ⟨hs, rfl⟩, rfl⟩

/-- The points of a level `s` of the band are vertices of a block, if the chart `g` of the edges
takes the value `s` at end points only. -/
theorem isVertex_block {s : ℝ} (hs : s ∈ J)
    (h : ∀ x ∈ edgeDom ray, g x = s → x ∈ edgeEnds ray) (y : N) :
    (hc.block A ray hσ hτ hg).IsVertex (c (s, y)) := by
  intro a x hx hxy
  obtain ⟨h1, -⟩ := hc.eq_of_eq (hg.mem x) hs hxy
  exact h x hx h1

end Block

/-- **The level piece of a band**, for a chart `k` of the line into the levels: the edges are
the closed arcs of the level circle `k 0`; there are no cells. -/
def levelPiece (hc : IsBand I c J) (A : ArcSystem N Q) {k : ℝ → ℝ} (hk : IsLineChart k J) :
    CutPiece I F where
  Cell := Empty
  Edge := A.Arc
  cell j := j.elim
  edge a := fun p => c (k p.2, A.arc a p.1)
  ray _ := false
  isPlaneChart_cell j := j.elim
  isPlaneChart_edge a :=
    hc.isPlaneChart_swap hk (A.injective_arc a) (A.isLocalDiffeomorph_arc a)
  disjoint_cell i := i.elim
  disjoint_cell_edge j := j.elim
  mem_edgeEnds_of_edge_eq a b hab x hx x' hx' h := by
    obtain ⟨-, h2⟩ := hc.eq_of_eq (hk.mem _) (hk.mem _) h
    exact A.eq_or_eq_of_arc_eq hab hx hx' h2

section LevelPiece

variable (hc : IsBand I c J) (A : ArcSystem N Q) {k : ℝ → ℝ} (hk : IsLineChart k J)

/-- A level piece covers its level circle. -/
theorem carrier_levelPiece : (hc.levelPiece A hk).carrier = c '' ({k 0} ×ˢ univ) := by
  ext z
  constructor
  · rintro (hz | hz)
    · obtain ⟨j, -⟩ := mem_iUnion.1 hz
      exact j.elim
    · obtain ⟨a, hz⟩ := mem_iUnion.1 hz
      obtain ⟨x, -, rfl⟩ := (CutPiece.mem_edgeSet_iff _).1 hz
      exact ⟨(k 0, A.arc a x), ⟨rfl, mem_univ _⟩, rfl⟩
  · rintro ⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩
    rw [mem_singleton_iff] at hs
    subst hs
    obtain ⟨a, x, hx, rfl⟩ := A.exists_arc_eq_of_mem_Icc y
    exact CutPiece.mem_carrier_of_mem_edgeSet (a := a)
      ((CutPiece.mem_edgeSet_iff _).2 ⟨x, hx, rfl⟩)

/-- The points of the level circle over the feet are vertices of the level piece. -/
theorem isVertex_levelPiece {q : N} (hq : q ∈ Q) :
    (hc.levelPiece A hk).IsVertex (c (k 0, q)) := by
  intro a x hx hxq
  obtain ⟨-, h2⟩ := hc.eq_of_eq (hk.mem _) (hk.mem _) hxq
  exact (A.arc_mem_iff hx).1 (h2 ▸ hq)

end LevelPiece

/-- **The level piece.**  A level circle of a band is covered by a piece without cells and
without rays, of which the points over the feet are vertices. -/
theorem exists_levelPiece (hc : IsBand I c J) {m : ℝ} (hm : m ∈ J) (A : ArcSystem N Q) :
    ∃ P : CutPiece I F, IsEmpty P.Cell ∧ (∀ a, P.ray a = false) ∧
      P.carrier = c '' ({m} ×ˢ univ) ∧ ∀ q ∈ Q, P.IsVertex (c (m, q)) := by
  obtain ⟨k, hk, rfl⟩ := exists_isLineChart_apply_zero hc.isOpen hm
  exact ⟨hc.levelPiece A hk, inferInstanceAs (IsEmpty Empty), fun _ => rfl,
    carrier_levelPiece hc A hk, fun q hq => isVertex_levelPiece hc A hk hq⟩

/-- **The half block.**  The part of a band between two levels `lo < hi` is covered, together
with the points of the two levels over the feet, by a piece without rays whose cells lie
strictly between the two levels, and of which all points of the two levels are vertices. -/
theorem exists_halfBlock (hc : IsBand I c J) {lo hi : ℝ} (hlh : lo < hi) (hJ : Icc lo hi ⊆ J)
    (A : ArcSystem N Q) :
    ∃ P : CutPiece I F, (∀ a, P.ray a = false) ∧
      (∀ j, range (P.cell j) ⊆ c '' (Ioo lo hi ×ˢ univ)) ∧
      P.carrier = c '' (Ioo lo hi ×ˢ univ) ∪ c '' ({lo, hi} ×ˢ Q) ∧
      (∀ y, P.IsVertex (c (lo, y))) ∧ ∀ y, P.IsVertex (c (hi, y)) := by
  obtain ⟨σ, hσ, hσr⟩ := exists_isLineChart_range_eq_Ioo hlh
  obtain ⟨τ, hτ, hτr⟩ := exists_isLineChart_range_eq_Ioo (show (-1 : ℝ) < 1 by norm_num)
  obtain ⟨g, hg, hmono, h1, h2, hgI⟩ := exists_isLineChart_image_Icc hc.isOpen hlh hJ
  have hσ' : IsLineChart σ J := hσ.mono (Ioo_subset_Icc_self.trans hJ)
  refine ⟨hc.block A false hσ' hτ hg, fun _ => rfl, fun j => ?_, ?_, fun y => ?_, fun y => ?_⟩
  · rw [← hσr]
    exact range_cell_block hc A false hσ' hτ hg j
  · rw [carrier_block hc A false hσ' hτ hg hτr, hσr, edgeDom_false, hgI]
    ext z
    constructor
    · rintro (⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩ | ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩)
      · exact Or.inl ⟨(s, y), ⟨hs, mem_univ _⟩, rfl⟩
      · rcases eq_or_lt_of_le hs.1 with h | h
        · exact Or.inr ⟨(s, y), ⟨Or.inl h.symm, hy⟩, rfl⟩
        · rcases eq_or_lt_of_le hs.2 with h' | h'
          · exact Or.inr ⟨(s, y), ⟨Or.inr h', hy⟩, rfl⟩
          · exact Or.inl ⟨(s, y), ⟨⟨h, h'⟩, mem_univ _⟩, rfl⟩
    · rintro (⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩ | ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩)
      · by_cases hy : y ∈ Q
        · exact Or.inr ⟨(s, y), ⟨Ioo_subset_Icc_self hs, hy⟩, rfl⟩
        · exact Or.inl ⟨(s, y), ⟨hs, hy⟩, rfl⟩
      · refine Or.inr ⟨(s, y), ⟨?_, hy⟩, rfl⟩
        rcases hs with rfl | rfl
        · exact ⟨le_rfl, hlh.le⟩
        · exact ⟨hlh.le, le_rfl⟩
  · refine isVertex_block hc A false hσ' hτ hg (hJ ⟨le_rfl, hlh.le⟩) (fun x _ hx => ?_) y
    exact Or.inl (hmono.injective (hx.trans h1.symm))
  · refine isVertex_block hc A false hσ' hτ hg (hJ ⟨hlh.le, le_rfl⟩) (fun x _ hx => ?_) y
    exact Or.inr (hmono.injective (hx.trans h2.symm))

/-- **The end block.**  The part of a band between the level `0`, which need not be a level of
the band, and a level `hi > 0` is covered, together with the points of the level `hi` over the
feet, by a piece all of whose edges are rays: the cells lie strictly between the two levels,
the points of the level `hi` are vertices, and every ray consists of the points of the levels in
`(0, hi]` over one foot. -/
theorem exists_endBlock (hc : IsBand I c J) {hi : ℝ} (hhi : 0 < hi) (hJ : Ioc 0 hi ⊆ J)
    (A : ArcSystem N Q) :
    ∃ P : CutPiece I F, (∀ a, P.ray a = true) ∧
      (∀ j, range (P.cell j) ⊆ c '' (Ioo 0 hi ×ˢ univ)) ∧
      P.carrier = c '' (Ioo 0 hi ×ˢ univ) ∪ c '' ({hi} ×ˢ Q) ∧
      (∀ y, P.IsVertex (c (hi, y))) ∧ ∀ a, ∃ q, P.edgeSet a = c '' (Ioc 0 hi ×ˢ {q}) := by
  obtain ⟨σ, hσ, hσr⟩ := exists_isLineChart_range_eq_Ioo hhi
  obtain ⟨τ, hτ, hτr⟩ := exists_isLineChart_range_eq_Ioo (show (-1 : ℝ) < 1 by norm_num)
  obtain ⟨r, hr, h1, hr1, hrI⟩ := exists_isLineChart_image_Ici hc.isOpen hhi hJ
  have hσ' : IsLineChart σ J := hσ.mono (Ioo_subset_Ioc_self.trans hJ)
  refine ⟨hc.block A true hσ' hτ hr, fun _ => rfl, fun j => ?_, ?_, fun y => ?_, fun a => ?_⟩
  · rw [← hσr]
    exact range_cell_block hc A true hσ' hτ hr j
  · rw [carrier_block hc A true hσ' hτ hr hτr, hσr, edgeDom_true, hrI]
    ext z
    constructor
    · rintro (⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩ | ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩)
      · exact Or.inl ⟨(s, y), ⟨hs, mem_univ _⟩, rfl⟩
      · rcases eq_or_lt_of_le hs.2 with h' | h'
        · exact Or.inr ⟨(s, y), ⟨h', hy⟩, rfl⟩
        · exact Or.inl ⟨(s, y), ⟨⟨hs.1, h'⟩, mem_univ _⟩, rfl⟩
    · rintro (⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩ | ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩)
      · by_cases hy : y ∈ Q
        · exact Or.inr ⟨(s, y), ⟨Ioo_subset_Ioc_self hs, hy⟩, rfl⟩
        · exact Or.inl ⟨(s, y), ⟨hs, hy⟩, rfl⟩
      · refine Or.inr ⟨(s, y), ⟨?_, hy⟩, rfl⟩
        rw [mem_singleton_iff] at hs
        subst hs
        exact ⟨hhi, le_rfl⟩
  · exact isVertex_block hc A true hσ' hτ hr (hJ ⟨hhi, le_rfl⟩) (fun x _ hx => hr1 x hx) y
  · refine ⟨A.arc a 1, ?_⟩
    rw [edgeSet_block hc A true hσ' hτ hr a, edgeDom_true, hrI]

end IsBand

end Skein
