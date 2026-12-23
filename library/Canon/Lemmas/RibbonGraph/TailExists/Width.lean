/-
The admissible widths of the tails of a ribbon diagram around their cores.
-/
import Canon.Lemmas.RibbonGraph.TailExists.Cores
import Canon.Lemmas.RibbonGraph.Tail.Narrow
import Canon.Lemmas.Knot.SumConcordance.Tube

/-!
# Thin bands around the cores of the tails

The tail of a coupon is a thin band around a core in general position
(`RibbonGraphB.Diagram.exists_cores`). This file determines how thin the band has to be.

* `RibbonGraphB.Diagram.skeleton`: the continuations of the legs of a coupon inside its square,
  for a given column, as a subset of the plane.
* `RibbonGraphB.Diagram.TailSystem.fan_subset`: the fan of a coupon of a system of tails, which
  contains the continuations of its legs for all narrower bands, lies in the band, or in the
  square as close to the skeleton of the middle column as the band is wide.
* `RibbonGraphB.Diagram.tailMap`: the chart of the tail around the core.
* `RibbonGraphB.Diagram.IsTailWidth`: the properties of a half width that make the band a tail
  which stays near its core and, below the bottom base, off the squares of the coupons.
* `RibbonGraphB.Diagram.exists_isTailWidth`: all small half widths have them.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

namespace Diagram

open TailExists

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
variable {A B : Boundary C} (D : Diagram A B)

/-! ### The continuations of the legs in the square -/

/-- The skeleton of the coupon `c` for the column `p`: the points of the plane on the
continuations of the legs of `c` towards the column `p`, until they reach the bottom base of the
square. -/
def skeleton (c : Fin D.graph.coupons) (p : ℝ) : Set (ℝ × ℝ) :=
  ⋃ ℓ : D.graph.Leg, ⋃ (_ : ℓ.coupon = c), D.legCurveAt ℓ p '' Icc 0 (D.legTimeAt ℓ)

theorem isCompact_skeleton (c : Fin D.graph.coupons) (p : ℝ) : IsCompact (D.skeleton c p) :=
  isCompact_iUnion fun ℓ => isCompact_iUnion fun _ =>
    isCompact_Icc.image (D.contDiff_legCurveAt ℓ p).continuous

theorem skeleton_subset_unitSquare (c : Fin D.graph.coupons) :
    D.skeleton c (D.tailColumn c) ⊆ unitSquare := by
  intro q hq
  obtain ⟨ℓ, hq⟩ := mem_iUnion.1 hq
  obtain ⟨rfl, s, hs, rfl⟩ := mem_iUnion.1 hq
  exact D.legCurveAt_mem_unitSquare ℓ (D.tailColumn_mem ℓ.coupon)
    (fun h => by linarith [D.legX_add_tailGap_le ℓ h, (D.tailColumn_spec ℓ.coupon).1]) hs

variable {D}

namespace TailSystem

variable (τ : D.TailSystem)

theorem legTime_eq_legTimeAt (ℓ : D.graph.Leg) :
    τ.legTime ℓ = D.legTimeAt ℓ + (τ ℓ.coupon).depth := by
  unfold legTime legTimeAt
  split_ifs <;> rfl

/-- The fan of a coupon of a system of tails lies in the band of the coupon, or in the unit
square within the half width of the band of the skeleton of the coupon for its middle column. -/
theorem fan_subset (c : Fin D.graph.coupons) :
    τ.fan c ⊆ unitSquare ∩ Metric.thickening (τ c).halfWidth (D.skeleton c (τ c).column) ∪
      (τ c).band := by
  intro q hq
  obtain ⟨ℓ, hq⟩ := mem_iUnion.1 hq
  obtain ⟨rfl, ⟨θ, s⟩, ⟨hθ, hs⟩, rfl⟩ := mem_iUnion.1 hq
  simp only at hθ hs ⊢
  have hcol := τ.legColumn_mem ℓ
  have hp : |τ.fanColumn ℓ θ - (τ ℓ.coupon).column| < (τ ℓ.coupon).halfWidth := by
    rw [fanColumn, add_sub_cancel_left, abs_mul, abs_of_nonneg hθ.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hθ.2)
      (abs_lt.2 ⟨by linarith, by linarith⟩)
  have hp' := abs_lt.1 hp
  rcases le_or_gt s (D.legTimeAt ℓ) with h | h
  · left
    refine ⟨D.legCurveAt_mem_unitSquare ℓ ⟨?_, ?_⟩ (fun htop => ?_) ⟨hs.1, h⟩, ?_⟩
    · linarith [(τ ℓ.coupon).column_pos]
    · linarith [(τ ℓ.coupon).column_lt]
    · have hx := D.legX_mem_legPos ℓ
      rw [htop] at hx
      linarith [(τ ℓ.coupon).lt_column _ hx]
    · rw [Metric.mem_thickening_iff]
      exact ⟨D.legCurveAt ℓ (τ ℓ.coupon).column s,
        mem_iUnion.2 ⟨ℓ, mem_iUnion.2 ⟨rfl, s, ⟨hs.1, h⟩, rfl⟩⟩,
        lt_of_le_of_lt (D.dist_legCurveAt_le ℓ _ _ s) hp⟩
  · right
    rw [D.legCurveAt_of_ge ℓ _ h.le]
    rw [τ.legTime_eq_legTimeAt] at hs
    exact ⟨⟨by linarith, by linarith⟩, by simp only; linarith [hs.2], by simp only; linarith⟩

/-- The fan of a coupon lies in the unit square and the rectangle of the band. -/
theorem fan_subset_region (c : Fin D.graph.coupons) : τ.fan c ⊆ (τ c).region :=
  (τ.fan_subset c).trans (union_subset_union_left _ inter_subset_left)

end TailSystem

variable (D)

/-! ### The chart around a core -/

/-- The chart of the tail of the coupon `c` at the scale `m`, around the core along the path of
positions `Q c` pushed by the vector `v c`. -/
def tailMap (m : ℝ) (Q : Fin D.graph.coupons → ℝ → ℝ × ℝ) (v : Fin D.graph.coupons → ℝ × ℝ)
    (c : Fin D.graph.coupons) : ℝ × ℝ → ℝ × ℝ × ℝ :=
  tailChart (D.plaque c) (D.tailColumn c) m (Q c) (v c)

variable {D}

theorem contDiff_tailMap (m : ℝ) {Q : Fin D.graph.coupons → ℝ → ℝ × ℝ}
    (v : Fin D.graph.coupons → ℝ × ℝ) {c : Fin D.graph.coupons} (hQ : ContDiff ℝ ∞ (Q c)) :
    ContDiff ℝ ∞ (D.tailMap m Q v c) :=
  contDiff_tailChart (D.plaque_contDiff c) hQ _

theorem tailMap_core {m : ℝ} (hm : 0 < m) {Q : Fin D.graph.coupons → ℝ → ℝ × ℝ}
    (v : Fin D.graph.coupons → ℝ × ℝ) {c : Fin D.graph.coupons}
    (hQ : ∀ t, -(5 / 2 * m) ≤ t → Q c t = colPos (D.plaque c) (D.tailColumn c) t) (t : ℝ) :
    D.tailMap m Q v c (D.tailColumn c, t) = D.tailCore m Q v c t :=
  tailChart_core hm hQ _ t

theorem tailMap_of_ge {m : ℝ} (hm : 0 < m) (Q : Fin D.graph.coupons → ℝ → ℝ × ℝ)
    (v : Fin D.graph.coupons → ℝ × ℝ) (c : Fin D.graph.coupons) {q : ℝ × ℝ} (hq : -m ≤ q.2) :
    D.tailMap m Q v c q = D.plaque c q :=
  tailChart_of_ge hm _ _ hq

/-- Above the height `-m` of the plane the chart has the derivative of the square. -/
theorem fderiv_tailMap_of_gt {m : ℝ} (hm : 0 < m) (Q : Fin D.graph.coupons → ℝ → ℝ × ℝ)
    (v : Fin D.graph.coupons → ℝ × ℝ) (c : Fin D.graph.coupons) {q : ℝ × ℝ} (hq : -m < q.2) :
    fderiv ℝ (D.tailMap m Q v c) q = fderiv ℝ (D.plaque c) q := by
  have hopen : IsOpen {q : ℝ × ℝ | -m < q.2} := isOpen_lt continuous_const continuous_snd
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [hopen.mem_nhds hq] with q' hq'
  exact tailMap_of_ge hm Q v c (le_of_lt hq')

variable (D)

/-! ### Admissible widths -/

/-- The half width `w` is admissible for the tail of the coupon `c` around its core, with the
margin `δ` for the distance to the core: the band of half width `w` around the column fits on the
right of the legs of the bottom base and its foot is narrower than half the distance of
neighbouring feet; on the band the chart is an immersion into the open cube along which the
height grows; the chart is injective on the band and the points within `w` of the skeleton; the
band misses the ribbons and stays within `δ` of the core; the square of the coupon maps the
points within `w` of the skeleton to points within `δ` of the image of the skeleton; and below
the bottom base the band meets no square of a coupon. -/
structure IsTailWidth (a b m : ℝ) (Q : Fin D.graph.coupons → ℝ → ℝ × ℝ)
    (v : Fin D.graph.coupons → ℝ × ℝ) (δ : ℝ) (c : Fin D.graph.coupons) (w : ℝ) : Prop where
  pos : 0 < w
  lt_tailGap : w < D.tailGap c
  lt_footGap : 2 * w < D.footGap a b
  injective_fderiv : ∀ q ∈ band (D.tailColumn c) w (D.tailDepth m c),
    Function.Injective (fderiv ℝ (D.tailMap m Q v c) q)
  mem_openCube : ∀ q ∈ band (D.tailColumn c) w (D.tailDepth m c - m),
    D.tailMap m Q v c q ∈ openCube
  height_pos : ∀ q ∈ band (D.tailColumn c) w (D.tailDepth m c),
    0 < (fderiv ℝ (D.tailMap m Q v c) q (0, 1)).2.2
  injOn : InjOn (D.tailMap m Q v c)
    (Metric.thickening w (D.skeleton c (D.tailColumn c)) ∪
      band (D.tailColumn c) w (D.tailDepth m c))
  strand_notMem : ∀ q ∈ band (D.tailColumn c) w (D.tailDepth m c), ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
    D.tailMap m Q v c q ≠ D.strand r s
  band_subset : ∀ q ∈ band (D.tailColumn c) w (D.tailDepth m c),
    D.tailMap m Q v c q ∈
      Metric.thickening δ (D.tailCore m Q v c '' Icc (-(D.tailDepth m c)) 0)
  skeleton_subset : ∀ q ∈ Metric.thickening w (D.skeleton c (D.tailColumn c)),
    D.plaque c q ∈ Metric.thickening δ (D.plaque c '' D.skeleton c (D.tailColumn c))
  off_squares : ∀ q ∈ band (D.tailColumn c) w (D.tailDepth m c), q.2 < 0 →
    ∀ c', D.tailMap m Q v c q ∉ D.plaque c' '' unitSquare

variable {D}

/-- **All small half widths are admissible** for the tail around a core that follows the column
of the square near its base, misses the ribbons and, below its base, the squares of all coupons,
and lies in the open cube above its foot, if the prolongation of the square of the coupon below
its bottom base, down to `-m`, misses all squares. -/
theorem exists_isTailWidth {a b m : ℝ} {Q : Fin D.graph.coupons → ℝ → ℝ × ℝ}
    {v : Fin D.graph.coupons → ℝ × ℝ} (hab : a < b) {δ : ℝ} (hδ : 0 < δ)
    (c : Fin D.graph.coupons) (hZ : IsZone (D.plaque c) (D.tailColumn c) m)
    (hQc : ContDiff ℝ ∞ (Q c))
    (hQ : ∀ t, -(5 / 2 * m) ≤ t → Q c t = colPos (D.plaque c) (D.tailColumn c) t)
    (hstr : ∀ t ∈ Icc (-(D.tailDepth m c)) 0, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      D.tailCore m Q v c t ≠ D.strand r s)
    (hsq : ∀ c', ∀ t ∈ Ico (-(D.tailDepth m c)) 0,
      D.tailCore m Q v c t ∉ D.plaque c' '' unitSquare)
    (hcube : ∀ t ∈ Ioc (-(D.tailDepth m c)) 0, D.tailCore m Q v c t ∈ openCube)
    (hcollar : ∀ q : ℝ × ℝ, q.1 ∈ Icc (0 : ℝ) 1 → q.2 ∈ Ioo (-m) 0 →
      ∀ c', D.plaque c q ∉ D.plaque c' '' unitSquare) :
    ∃ w₀ > 0, ∀ w, 0 < w → w ≤ w₀ → D.IsTailWidth a b m Q v δ c w := by
  have hm := hZ.pos
  have hκ : ContDiff ℝ ∞ (D.plaque c) := D.plaque_contDiff c
  have hK : ContDiff ℝ ∞ (D.tailMap m Q v c) := contDiff_tailMap m v hQc
  have hg' := D.tailColumn_spec c
  have hΛ : 7 * m ≤ D.tailDepth m c := hZ.depth
  have hg := (D.tailColumn_spec c).1
  have hfg := footGap_pos (D := D) hab
  have hcore : ∀ q ∈ coreSeg (D.tailColumn c) (D.tailDepth m c),
      D.tailMap m Q v c q = D.tailCore m Q v c q.2 := by
    rintro ⟨q₁, q₂⟩ ⟨h1, -⟩
    rw [mem_singleton_iff] at h1
    subst h1
    exact tailMap_core hm v hQ q₂
  -- the chart is an injective immersion on the skeleton and the core segment
  have hSsq := D.skeleton_subset_unitSquare c
  have hskel : ∀ t ∈ Ico (-(D.tailDepth m c)) 0, ∀ q ∈ D.skeleton c (D.tailColumn c),
      D.tailCore m Q v c t ≠ D.plaque c q := fun t ht q hq he =>
    hsq c t ht ⟨q, hSsq hq, he.symm⟩
  have hZc : IsCompact (D.skeleton c (D.tailColumn c) ∪
      coreSeg (D.tailColumn c) (D.tailDepth m c)) :=
    (D.isCompact_skeleton c _).union (isCompact_coreSeg _ _)
  have hKS : ∀ q ∈ D.skeleton c (D.tailColumn c), D.tailMap m Q v c q = D.plaque c q :=
    fun q hq => tailMap_of_ge hm Q v c (by linarith [(hSsq hq).2.1])
  have hmixed : ∀ q ∈ D.skeleton c (D.tailColumn c),
      ∀ q' ∈ coreSeg (D.tailColumn c) (D.tailDepth m c),
      D.tailMap m Q v c q = D.tailMap m Q v c q' → q = q' := by
    intro q hq q' hq' heq
    rw [hKS q hq, hcore q' hq'] at heq
    rcases lt_or_eq_of_le hq'.2.2 with hlt | h0
    · exact absurd heq.symm (hskel q'.2 ⟨hq'.2.1, hlt⟩ q hq)
    · have hq'eq : q' = (D.tailColumn c, 0) := Prod.ext hq'.1 h0
      rw [h0, ← tailMap_core hm v hQ 0, tailMap_of_ge hm Q v c (by simp; linarith)] at heq
      rw [hq'eq]
      exact (D.plaque_injective c c q _ (hSsq hq) (D.base_mem_unitSquare c) heq).2
  have hinjZ : InjOn (D.tailMap m Q v c) (D.skeleton c (D.tailColumn c) ∪
      coreSeg (D.tailColumn c) (D.tailDepth m c)) := by
    rintro q (hq | hq) q' (hq' | hq') heq
    · rw [hKS q hq, hKS q' hq'] at heq
      exact (D.plaque_injective c c q q' (hSsq hq) (hSsq hq') heq).2
    · exact hmixed q hq q' hq' heq
    · exact (hmixed q' hq' q hq heq.symm).symm
    · rw [hcore q hq, hcore q' hq'] at heq
      have hh : coreHeight (D.plaque c) (D.tailColumn c) m q.2 =
          coreHeight (D.plaque c) (D.tailColumn c) m q'.2 :=
        congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) heq
      have h2 := (strictMonoOn_coreHeight hm hκ hZ.up).injOn (mem_Iic.2 hq.2.2)
        (mem_Iic.2 hq'.2.2) hh
      exact Prod.ext (hq.1.trans hq'.1.symm) h2
  have himmZ : ∀ q ∈ D.skeleton c (D.tailColumn c) ∪
      coreSeg (D.tailColumn c) (D.tailDepth m c),
      Function.Injective (fderiv ℝ (D.tailMap m Q v c) q) := by
    rintro q (hq | hq)
    · rw [fderiv_tailMap_of_gt hm Q v c (by linarith [(hSsq hq).2.1])]
      exact D.plaque_immersion c q (hSsq hq)
    · obtain ⟨q₁, q₂⟩ := q
      have h1 : q₁ = D.tailColumn c := hq.1
      subst h1
      exact injective_fderiv_tailChart_core hm hκ hZ.up hZ.inj hZ.acute hQc hQ _ hq.2.2
  obtain ⟨r, hr, hrinj, hrimm⟩ := NormalBand.exists_pos_injOn_thickening
    (hK.of_le (by simp)) hZc hinjZ himmZ
  -- the conditions on a thin band
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_pos_forall_image_band_subset (K := D.tailMap m Q v c)
    hK.continuous (x₀ := D.tailColumn c) (Λ := D.tailDepth m c - m) isOpen_openCube'
    (fun q hq => by
      obtain ⟨q₁, q₂⟩ := q
      have h1 : q₁ = D.tailColumn c := hq.1
      subst h1
      rw [tailMap_core hm v hQ]
      exact hcube q₂ ⟨by linarith [hq.2.1], hq.2.2⟩)
  have hcont2 : Continuous fun q : ℝ × ℝ => (fderiv ℝ (D.tailMap m Q v c) q (0, 1)).2.2 :=
    continuous_snd.comp (continuous_snd.comp
      ((hK.continuous_fderiv (by simp)).clm_apply continuous_const))
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_pos_forall_image_band_subset hcont2
    (x₀ := D.tailColumn c) (Λ := D.tailDepth m c) isOpen_Ioi
    (fun q hq => by
      obtain ⟨q₁, q₂⟩ := q
      have h1 : q₁ = D.tailColumn c := hq.1
      subst h1
      exact fderiv_tailChart_core_height_pos hm hκ hZ.up hQc hQ _ hq.2.2)
  have hstrC : IsClosed (⋃ r, D.strand r '' Icc (0 : ℝ) 1) :=
    (isCompact_iUnion fun r => isCompact_Icc.image (D.strand_contDiff r).continuous).isClosed
  obtain ⟨ε₃, hε₃, h₃⟩ := exists_pos_forall_image_band_subset (K := D.tailMap m Q v c)
    hK.continuous (x₀ := D.tailColumn c) (Λ := D.tailDepth m c) hstrC.isOpen_compl
    (fun q hq hmem => by
      obtain ⟨r, s, hs, hrs⟩ := mem_iUnion.1 hmem
      rw [hcore q hq] at hrs
      exact hstr q.2 hq.2 r s hs hrs.symm)
  obtain ⟨ε₄, hε₄, h₄⟩ := exists_pos_forall_image_band_subset (K := D.tailMap m Q v c)
    hK.continuous (x₀ := D.tailColumn c) (Λ := D.tailDepth m c)
    (Metric.isOpen_thickening (δ := δ)
      (E := D.tailCore m Q v c '' Icc (-(D.tailDepth m c)) 0))
    (fun q hq => by
      rw [hcore q hq]
      exact Metric.self_subset_thickening hδ _ (mem_image_of_mem _ hq.2))
  obtain ⟨ε₅, hε₅, h₅⟩ := (D.isCompact_skeleton c (D.tailColumn c)).exists_thickening_subset_open
    ((Metric.isOpen_thickening (δ := δ)
      (E := D.plaque c '' D.skeleton c (D.tailColumn c))).preimage hκ.continuous)
    (fun q hq => Metric.self_subset_thickening hδ _ (mem_image_of_mem _ hq))
  -- below the bottom base the band meets no square
  have hsqC : IsClosed (⋃ c', D.plaque c' '' unitSquare) :=
    isClosed_iUnion_of_finite fun c' =>
      (isCompact_unitSquare.image (D.plaque_contDiff c').continuous).isClosed
  obtain ⟨ε₆, hε₆, h₆⟩ := exists_pos_forall_image_band_subset
    (K := fun q : ℝ × ℝ => (q, D.tailMap m Q v c q)) (continuous_id.prodMk hK.continuous)
    (x₀ := D.tailColumn c) (Λ := D.tailDepth m c)
    (U := {p : (ℝ × ℝ) × ℝ × ℝ × ℝ | -m < p.1.2} ∪
      Prod.snd ⁻¹' (⋃ c', D.plaque c' '' unitSquare)ᶜ)
    ((isOpen_lt continuous_const (continuous_snd.comp continuous_fst)).union
      (hsqC.isOpen_compl.preimage continuous_snd))
    (fun q hq => by
      rcases lt_or_ge (-m) q.2 with hlt | hge
      · exact Or.inl hlt
      · refine Or.inr fun hmem => ?_
        obtain ⟨c', hc'⟩ := mem_iUnion.1 hmem
        rw [hcore q hq] at hc'
        exact hsq c' q.2 ⟨hq.2.1, by linarith⟩ hc')
  refine ⟨min (min (min (D.tailGap c / 2) (D.footGap a b / 4)) (min (r / 2) (ε₁ / 2)))
    (min (min (ε₂ / 2) (ε₃ / 2)) (min (ε₄ / 2) (min ε₅ (ε₆ / 2)))),
    lt_min (lt_min (lt_min (half_pos hg) (by positivity)) (lt_min (half_pos hr) (half_pos hε₁)))
      (lt_min (lt_min (half_pos hε₂) (half_pos hε₃))
        (lt_min (half_pos hε₄) (lt_min hε₅ (half_pos hε₆)))),
    fun w hw hle => ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨⟨hw1, hw2⟩, hw3, hw4⟩, ⟨hw5, hw6⟩, hw7, hw8, hw9⟩ := hle
  have hbandr : band (D.tailColumn c) w (D.tailDepth m c) ⊆
      Metric.thickening r (D.skeleton c (D.tailColumn c) ∪
        coreSeg (D.tailColumn c) (D.tailDepth m c)) :=
    (band_subset_thickening (show w < r by linarith)).trans
      (Metric.thickening_subset_of_subset r subset_union_right)
  have hskelr : Metric.thickening w (D.skeleton c (D.tailColumn c)) ⊆
      Metric.thickening r (D.skeleton c (D.tailColumn c) ∪
        coreSeg (D.tailColumn c) (D.tailDepth m c)) :=
    (Metric.thickening_mono (show w ≤ r by linarith) _).trans
      (Metric.thickening_subset_of_subset r subset_union_left)
  exact
    { pos := hw
      lt_tailGap := by linarith
      lt_footGap := by linarith
      injective_fderiv := fun q hq => hrimm q (hbandr hq)
      mem_openCube := h₁ w (by linarith)
      height_pos := h₂ w (by linarith)
      injOn := hrinj.mono (union_subset hskelr hbandr)
      strand_notMem := fun q hq r s hs heq =>
        h₃ w (by linarith) q hq (mem_iUnion.2 ⟨r, s, hs, heq.symm⟩)
      band_subset := h₄ w (by linarith)
      skeleton_subset := fun q hq => h₅ (Metric.thickening_mono hw8 _ hq)
      off_squares := fun q hq hq0 c' hmem => by
        rcases h₆ w (by linarith) q hq with hlt | hoff
        · rw [tailMap_of_ge hm Q v c (le_of_lt hlt)] at hmem
          exact hcollar q ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩ ⟨hlt, hq0⟩ c' hmem
        · exact hoff (mem_iUnion.2 ⟨c', hmem⟩) }

end Diagram

end RibbonGraphB

end
