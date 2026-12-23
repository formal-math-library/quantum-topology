import Canon.Other.Proofs.FiniteType.HomologySphere.FramedSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Defs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube

/-!
# The middle handles of a filling

Between two levels of a filling with only critical points of index two in between, each such point
has a saddle chart `(x, y) ↦ c - ‖x‖² + ‖y‖²` reaching past both levels, and every orbit off the
two axes of the charts runs from the lower level to the upper one. In a saddle chart an orbit
keeps the two directions and the product of the norms, so that the passage from the lower level to
the upper one exchanges the two circles: it is surgery on the framed circles in which the cores
meet the lower level.

## Main definitions

* `Canon.saddleDomain δ lo hi c`: the domain of a saddle chart;
* `Canon.saddlePoint δ s z w`: the point where the orbit of `(z, w)` has `‖x‖² - ‖y‖² = s`;
* `Canon.Bordism.MiddleHandles W f a b ι ι'`: the saddle charts and the orbits between the levels.
-/

noncomputable section

open Module Set Function
open scoped Manifold ContDiff

namespace Canon

/-- The domain of a saddle chart of critical value `c`: the height is between `lo` and `hi` and
the product of the norms is less than `δ`. -/
def saddleDomain (δ lo hi c : ℝ) : Set (ℂ × ℂ) :=
  {p | ‖p.1‖ * ‖p.2‖ < δ ∧ c - ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ∈ Ioo lo hi}

/-- The two axes of a saddle chart: the core and the cocore. -/
def saddleAxes (δ lo hi c : ℝ) : Set (ℂ × ℂ) :=
  {p | p ∈ saddleDomain δ lo hi c ∧ (p.1 = 0 ∨ p.2 = 0)}

/-- The norm of the first coordinate where the norms have product `m` and the squares differ
by `s`. -/
def saddleRadius (m s : ℝ) : ℝ := √((s + √(s ^ 2 + 4 * m ^ 2)) / 2)

/-- The point of the saddle with first direction `z`, product of the coordinates in norms and
second direction given by the squeezed `w`, and difference of the squared norms `s`. For `w = 0`
it is meant for `s > 0`, where it lies on the core. -/
def saddlePoint (δ s : ℝ) (z : Circle) (w : ℂ) : ℂ × ℂ :=
  (saddleRadius ‖squeeze δ w‖ s • (z : ℂ), (saddleRadius ‖squeeze δ w‖ s)⁻¹ • squeeze δ w)

theorem saddleRadius_sq (m s : ℝ) :
    saddleRadius m s ^ 2 = (s + √(s ^ 2 + 4 * m ^ 2)) / 2 := by
  refine Real.sq_sqrt ?_
  have : |s| ≤ √(s ^ 2 + 4 * m ^ 2) := Real.abs_le_sqrt (by nlinarith [sq_nonneg m])
  linarith [neg_abs_le s]

theorem saddleRadius_pos {m s : ℝ} (h : m ≠ 0 ∨ 0 < s) : 0 < saddleRadius m s := by
  refine Real.sqrt_pos.2 ?_
  rcases h with h | h
  · have : |s| < √(s ^ 2 + 4 * m ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg s) (by nlinarith [sq_pos_of_ne_zero h])
    linarith [neg_abs_le s]
  · have := Real.sqrt_nonneg (s ^ 2 + 4 * m ^ 2)
    linarith

theorem squeeze_eq_zero_iff {δ : ℝ} {w : ℂ} : squeeze δ w = 0 ↔ w = 0 :=
  ⟨fun h => squeeze_injective (h.trans (squeeze_zero δ).symm), fun h => h ▸ squeeze_zero δ⟩

section

variable {δ s : ℝ} {z : Circle} {w : ℂ}

private theorem norm_saddlePoint_fst :
    ‖(saddlePoint δ s z w).1‖ = saddleRadius ‖squeeze δ w‖ s := by
  rw [saddlePoint, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
    abs_of_nonneg]
  exact Real.sqrt_nonneg _

/-- The product of the norms is the squeezed radius. -/
theorem norm_mul_saddlePoint (h : w ≠ 0 ∨ 0 < s) :
    ‖(saddlePoint δ s z w).1‖ * ‖(saddlePoint δ s z w).2‖ = ‖squeeze δ w‖ := by
  have hr : 0 < saddleRadius ‖squeeze δ w‖ s :=
    saddleRadius_pos (h.imp_left fun h => norm_ne_zero_iff.2 (mt squeeze_eq_zero_iff.1 h))
  rw [norm_saddlePoint_fst, saddlePoint, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
  field_simp

/-- The squares of the norms differ by `s`. -/
theorem norm_sq_sub_saddlePoint (h : w ≠ 0 ∨ 0 < s) :
    ‖(saddlePoint δ s z w).1‖ ^ 2 - ‖(saddlePoint δ s z w).2‖ ^ 2 = s := by
  have hr : 0 < saddleRadius ‖squeeze δ w‖ s :=
    saddleRadius_pos (h.imp_left fun h => norm_ne_zero_iff.2 (mt squeeze_eq_zero_iff.1 h))
  have h2 : ‖(saddlePoint δ s z w).2‖ = ‖squeeze δ w‖ / ‖(saddlePoint δ s z w).1‖ := by
    rw [eq_div_iff (by rw [norm_saddlePoint_fst]; exact hr.ne'), mul_comm]
    exact norm_mul_saddlePoint h
  rw [h2, norm_saddlePoint_fst, div_pow]
  have hne := pow_ne_zero 2 hr.ne'
  rw [sub_eq_iff_eq_add', ← sub_eq_iff_eq_add, eq_div_iff hne, saddleRadius_sq]
  linarith [Real.sq_sqrt (show (0 : ℝ) ≤ s ^ 2 + 4 * ‖squeeze δ w‖ ^ 2 by positivity)]

/-- The point lies in the domain of a chart of value `c` when its height does. -/
theorem saddlePoint_mem_saddleDomain (hδ : 0 < δ) {lo hi c t : ℝ} (ht : t ∈ Ioo lo hi)
    (h : w ≠ 0 ∨ t < c) : saddlePoint δ (c - t) z w ∈ saddleDomain δ lo hi c := by
  have h' : w ≠ 0 ∨ 0 < c - t := h.imp_right sub_pos.2
  refine ⟨(norm_mul_saddlePoint h').trans_lt (norm_squeeze_lt hδ w), ?_⟩
  have := norm_sq_sub_saddlePoint (δ := δ) (z := z) h'
  rwa [show c - ‖(saddlePoint δ (c - t) z w).1‖ ^ 2 + ‖(saddlePoint δ (c - t) z w).2‖ ^ 2 = t by
    linarith]

end

namespace Bordism

variable {M : ClosedOrientedManifold 3} (W : Bordism M (ClosedOrientedManifold.empty 3))

/-- The middle handles of a filling between the levels `a` and `b` of `f`, embedded by `ι` and
`ι'`: saddle charts of the critical points, all of index two, and the orbits between the levels
off the axes of the charts, with the surgery on the level which they give. -/
structure MiddleHandles {N N' : ClosedOrientedManifold 3} (f : W.carrier → ℝ) (a b : ℝ)
    (ι : N.carrier → W.carrier) (ι' : N'.carrier → W.carrier) where
  /-- The number of handles. -/
  count : ℕ
  /-- The lower end of the heights reached by the charts. -/
  lo : ℝ
  /-- The upper end of the heights reached by the charts. -/
  hi : ℝ
  /-- The width of the charts. -/
  width : ℝ
  /-- The critical values. -/
  value : Fin count → ℝ
  /-- The saddle charts, meaningful on their domains. -/
  chart : Fin count → ℂ × ℂ → W.carrier
  /-- The attaching tubes in the lower level. -/
  tube : Fin count → Circle × ℂ → N.carrier
  /-- The new tubes in the upper level. -/
  newTube : Fin count → Circle × ℂ → N'.carrier
  /-- The orbit through a point of the lower level, parametrised by the height; meaningful off the
  attaching circles and at heights between `lo` and `hi`. -/
  orbit : N.carrier × ℝ → W.carrier
  /-- The orbits followed up to the upper level, meaningful off the attaching circles. -/
  climb : N.carrier → N'.carrier
  lo_lt : lo < a
  lt_hi : b < hi
  lo_pos : 0 < lo
  hi_lt_one : hi < 1
  width_pos : 0 < width
  value_mem : ∀ j, value j ∈ Ioo a b
  /-- The charts are smooth open embeddings of their domains. -/
  chart_isLocalDiffeomorphAt : ∀ j, ∀ p ∈ saddleDomain width lo hi (value j),
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (collarModel 3) ∞ (chart j) p
  chart_injOn : ∀ j, InjOn (chart j) (saddleDomain width lo hi (value j))
  chart_disjoint : Pairwise fun i j => Disjoint (chart i '' saddleDomain width lo hi (value i))
    (chart j '' saddleDomain width lo hi (value j))
  /-- In the chart the function is a saddle. -/
  chart_height : ∀ j, ∀ p ∈ saddleDomain width lo hi (value j),
    f (chart j p) = value j - ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2
  /-- The axes of the first plane turned backwards and those of the second form positive frames. -/
  chart_oriented : ∀ j, ∀ p ∈ saddleDomain width lo hi (value j),
    IsPositiveTangentFrame W.orientation
      fun k => tangentMap 𝓘(ℝ, ℂ × ℂ) (collarModel 3) (chart j)
        ⟨p, (![(Complex.I, 0), (1, 0), (0, 1), (0, Complex.I)] k : ℂ × ℂ)⟩
  /-- The orbits are parametrised by the height. -/
  orbit_height : ∀ x, x ∉ (⋃ j, coreCircle (tube j)) → ∀ t ∈ Ioo lo hi, f (orbit (x, t)) = t
  /-- The orbits start at their point. -/
  orbit_start : ∀ x, x ∉ (⋃ j, coreCircle (tube j)) → orbit (x, a) = ι x
  orbit_isLocalDiffeomorphAt : ∀ x, x ∉ (⋃ j, coreCircle (tube j)) → ∀ t ∈ Ioo lo hi,
    IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (collarModel 3) ∞ orbit (x, t)
  orbit_injOn : InjOn orbit ((⋃ j, coreCircle (tube j))ᶜ ×ˢ Ioo lo hi)
  /-- The orbits fill the band off the axes. -/
  orbit_image : orbit '' ((⋃ j, coreCircle (tube j))ᶜ ×ˢ Ioo lo hi) =
    f ⁻¹' Ioo lo hi \ ⋃ j, chart j '' saddleAxes width lo hi (value j)
  /-- In a chart an orbit keeps both directions and the product of the norms. -/
  orbit_tube : ∀ j z w, w ≠ 0 → ∀ t ∈ Ioo lo hi,
    orbit (tube j (z, w), t) = chart j (saddlePoint width (value j - t) z w)
  /-- The attaching tubes are where the charts meet the lower level. -/
  tube_eq : ∀ j z w, ι (tube j (z, w)) = chart j (saddlePoint width (value j - a) z w)
  /-- The new tubes are where the charts meet the upper level. -/
  newTube_eq : ∀ j u v,
    ι' (newTube j (u, v)) = chart j (saddlePoint width (b - value j) u v).swap
  /-- The climb ends the orbits. -/
  climb_eq : ∀ x, x ∉ (⋃ j, coreCircle (tube j)) → ι' (climb x) = orbit (x, b)
  /-- The upper level is the surgery of the lower one along the attaching tubes. -/
  gluing : IsFramedSurgeryGluing N.orientation N'.orientation tube newTube climb

end Bordism

end Canon

end
