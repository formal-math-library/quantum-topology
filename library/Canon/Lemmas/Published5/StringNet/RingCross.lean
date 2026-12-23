import Canon.Lemmas.BordismPresentation.StringNet.Marked.LoopSquare
import Canon.Lemmas.BordismPresentation.StringNet.Marked.SameOutside
import Canon.Lemmas.Published5.StringNet.Expansion
import Canon.Lemmas.Published5.StringNet.RingLoop

/-!
# A crossing in a ring round a marked point

In a ring round a marked point a graph with a small loop round this point is a piece of the edge
from the point and the loop, which cross once.

## Main definitions

* `Published5.StringNet.openRing`: the ring.
* `Published5.StringNet.IsRingCross`: a graph is a crossing in the ring.
-/

open CategoryTheory MonoidalCategory Set Function
open BordismPresentation.StringNet BordismPresentation.StringNets
open scoped Manifold

universe s v u

namespace Published5.StringNet

/-! ### Ratios -/

theorem mem_unitSquare_iff {z : ℂ} : z ∈ unitSquare ↔ 2 * boxDist squareCentre z ≤ 1 := by
  have h : unitSquare = centredBox squareCentre (1 / 2) := by
    simp [unitSquare, centredBox]
    norm_num
  rw [h, mem_centredBox_iff]
  constructor <;> intro h <;> linarith

theorem boxDist_straight {x : ℝ} (hx : 0 ≤ x) :
    2 * boxDist squareCentre ⟨1 / 2, (1 + x) / 2⟩ = x := by
  simp only [boxDist]
  rw [sub_self, abs_zero, show (1 + x) / 2 - 1 / 2 = x / 2 by ring, abs_of_nonneg (by positivity),
    max_eq_right (by positivity)]
  ring

theorem boxDist_homothety {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    boxDist squareCentre (AffineMap.homothety squareCentre r z) = r * boxDist squareCentre z := by
  rw [homothety_squareCentre]
  simp only [boxDist, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.sub_re, Complex.sub_im, add_sub_cancel_left, abs_mul,
    abs_of_nonneg hr, mul_max_of_nonneg _ _ hr]

theorem boxDist_rim {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 2 * boxDist squareCentre (rim x) = 1 := by
  obtain ⟨h1, h2⟩ := rim_mem hx
  refine (mem_unitSquare_iff.1 h1).antisymm (not_lt.1 fun h => h2 ?_)
  have := mem_interior_centredBox_iff (c := squareCentre) (z := rim x) (r := 1 / 2)
  rw [interior_centredBox] at this
  obtain ⟨⟨h3, h4⟩, h5, h6⟩ := this.2 (by linarith)
  simp only at h3 h4 h5 h6
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

variable {S : Type s} {g : ℂ → S} {m r M : ℝ}

/-- The points of the disc `g` between the squares with the ratios `m` and `M` to the unit
square. -/
def openRing (g : ℂ → S) (m M : ℝ) : Set S :=
  g '' {z | m < 2 * boxDist squareCentre z ∧ 2 * boxDist squareCentre z < M}

theorem straight_mem_unitSquare {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (⟨1 / 2, (1 + x) / 2⟩ : ℂ) ∈ unitSquare :=
  mem_unitSquare_iff.2 (by rw [boxDist_straight hx.1]; exact hx.2)

theorem shrunkDisc_lineMap (g : ℂ → S) (r x : ℝ) :
    shrunkDisc g r (AffineMap.lineMap squareCentre (rim (5 / 8)) x) = straightLeg g (r * x) := by
  rw [lineMap_squareCentre_rim, straightLeg, shrunkDisc, comp_apply, homothety_squareCentre]
  refine congrArg g (Complex.ext ?_ ?_)
  · simp [squareCentre]
  · simp [squareCentre]
    ring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- In the ring between the squares with the ratios `m` and `M` the graph `Q` is a piece of the ray
from the centre straight up and the rim of the square with the ratio `r`, run through
counterclockwise, which cross at a vertex coloured by the half-braiding. -/
structure IsRingCross (g : ℂ → S) (m r M : ℝ) (y : Center C) (B : C) (Q : GraphData C S) :
    Prop where
  /-- The crossing `q`, the upper edge `e₀`, the lower edge `e₁` and the loop `e₂`, with the changes
  of their parameters. -/
  exists_cross : ∃ (q : Fin Q.numVertices) (e₀ e₁ e₂ : Fin Q.numEdges) (β₀ β₁ τ : ℝ → ℝ),
    Q.vertex q = straightLeg g r ∧ (∀ w, Q.vertex w ∈ openRing g m M → w = q) ∧
    (∀ i, i = e₀ ∨ i = e₁ ∨ i = e₂) ∧
    Q.halfEdges q = [(e₁, false), (e₂, false), (e₀, true), (e₂, true)] ∧
    (β₀ 0 = r ∧ β₀ 1 = M ∧ StrictMonoOn β₀ (Icc 0 1) ∧ ContinuousOn β₀ (Icc 0 1)) ∧
    (0 ≤ β₁ 0 ∧ β₁ 0 ≤ m ∧ β₁ 1 = r ∧ StrictMonoOn β₁ (Icc 0 1) ∧ ContinuousOn β₁ (Icc 0 1)) ∧
    (τ 0 = 0 ∧ τ 1 = 1 ∧ StrictMonoOn τ (Icc 0 1) ∧ ContinuousOn τ (Icc 0 1)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, Q.edge e₀ t = straightLeg g (β₀ t) ∧
      Q.edge e₁ t = straightLeg g (β₁ t) ∧
      Q.edge e₂ t = shrunkDisc g r (rim (Int.fract (5 / 8 + τ t)))) ∧
    ∃ he : Q.ends q = [(y.1, false), (B, false), (y.1, true), (B, true)],
      Q.vertexColour q ≫ castLine he = letterCrossing y (B, false)

variable [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}

/-- The points of the ring. -/
theorem mem_openRing_iff (hd : IsEmbeddedDisc σ U g) (hM : M ≤ 1) {z : ℂ} (hz : z ∈ unitSquare) :
    g z ∈ openRing g m M ↔ m < 2 * boxDist squareCentre z ∧ 2 * boxDist squareCentre z < M := by
  refine ⟨fun ⟨w, hw, e⟩ => ?_, fun h => ⟨z, h, rfl⟩⟩
  rwa [← hd.injOn (mem_unitSquare_iff.2 (hw.2.le.trans hM)) hz e]

theorem straightLeg_mem_openRing_iff (hd : IsEmbeddedDisc σ U g) (hM : M ≤ 1) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : straightLeg g x ∈ openRing g m M ↔ m < x ∧ x < M := by
  rw [straightLeg, mem_openRing_iff hd hM (straight_mem_unitSquare hx), boxDist_straight hx.1]

/-- The points of the small disc. -/
theorem mem_shrunkDisc_iff (hd : IsEmbeddedDisc σ U g) (hr : r ∈ Ioc (0 : ℝ) 1) {z : ℂ}
    (hz : z ∈ unitSquare) :
    g z ∈ shrunkDisc g r '' unitSquare ↔ 2 * boxDist squareCentre z ≤ r := by
  constructor
  · rintro ⟨w, hw, e⟩
    have hw' := homothety_mem_unitSquare (Ioc_subset_Icc_self hr) hw
    rw [← hd.injOn hw' hz e, boxDist_homothety hr.1.le]
    have := mem_unitSquare_iff.1 hw
    nlinarith [hr.1]
  · intro h
    have e : AffineMap.homothety squareCentre r (AffineMap.homothety squareCentre r⁻¹ z) = z := by
      rw [homothety_squareCentre, homothety_squareCentre, add_sub_cancel_left, smul_smul,
        mul_inv_cancel₀ hr.1.ne', one_smul, add_sub_cancel]
    refine ⟨AffineMap.homothety squareCentre r⁻¹ z, mem_unitSquare_iff.2 ?_, congrArg g e⟩
    rw [boxDist_homothety (inv_nonneg.2 hr.1.le)]
    rw [← mul_assoc, mul_comm 2, mul_assoc, inv_mul_le_iff₀ hr.1, mul_one]
    exact h

theorem straightLeg_mem_shrunkDisc_iff (hd : IsEmbeddedDisc σ U g) (hr : r ∈ Ioc (0 : ℝ) 1) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : straightLeg g x ∈ shrunkDisc g r '' unitSquare ↔ x ≤ r := by
  rw [straightLeg, mem_shrunkDisc_iff hd hr (straight_mem_unitSquare hx), boxDist_straight hx.1]

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
theorem rim_mem_openRing (hr : 0 < r) (hm : m < r) (hM : r < M) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    shrunkDisc g r (rim x) ∈ openRing g m M := by
  refine ⟨AffineMap.homothety squareCentre r (rim x), ?_, rfl⟩
  have : 2 * boxDist squareCentre (AffineMap.homothety squareCentre r (rim x)) = r := by
    rw [boxDist_homothety hr.le, mul_left_comm, boxDist_rim hx, mul_one]
  exact ⟨hm.trans_eq this.symm, this.trans_lt hM⟩

end Published5.StringNet
