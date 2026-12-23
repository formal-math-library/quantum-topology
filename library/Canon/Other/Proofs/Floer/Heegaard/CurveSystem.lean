import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Systems of alpha and beta curves on an oriented surface

The raw data of a pointed Heegaard diagram: two families of curves and base points on an oriented
smooth surface. We define the regions, 2-chains, and, at a transverse crossing, the coefficients of
a 2-chain in the four quadrants, together with the two numbers extracted from them: the corner sum
(four times the point measure) and the coefficient at the crossing of the boundary of the alpha part
of the boundary. The independence of both numbers of the chart is proved.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard

section PositiveChart

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- A chart of an oriented smooth surface is positive: it belongs to the maximal atlas and its
differential carries the orientation to the standard one of the plane. -/
def IsPositiveChart (o : ManifoldOrientation (𝓡 2) S)
    (c : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))) : Prop :=
  c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ S ∧ ∀ z ∈ c.source,
    PreservesOrientation (differential (𝓡 2) (𝓡 2) c z).toLinearMap (o.orient z)
      (euclideanOrientation 2)

/-- The change between two positive charts has positive Jacobian determinant. -/
theorem IsPositiveChart.det_pos {o : ManifoldOrientation (𝓡 2) S}
    {c c' : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} (hc : IsPositiveChart o c)
    (hc' : IsPositiveChart o c') {p : S} (hp : p ∈ c.source ∩ c'.source) :
    DifferentiableAt ℝ (c' ∘ c.symm) (c p) ∧ 0 < (fderiv ℝ (c' ∘ c.symm) (c p)).det := by
  have hT : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (c' ∘ c.symm) (c p) :=
    ContMDiffAt.comp _ (by rw [c.left_inv hp.1]; exact contMDiffAt_of_mem_maximalAtlas hc'.1 hp.2)
      (contMDiffAt_symm_of_mem_maximalAtlas hc.1 (c.map_source hp.1))
  have hdiff : DifferentiableAt ℝ (c' ∘ c.symm) (c p) :=
    (contMDiffAt_iff_contDiffAt.1 hT).differentiableAt (by simp)
  refine ⟨hdiff, ?_⟩
  have hcd : MDifferentiableAt (𝓡 2) (𝓡 2) c p :=
    (contMDiffAt_of_mem_maximalAtlas hc.1 hp.1).mdifferentiableAt (by simp)
  have hev : (c' ∘ c.symm) ∘ c =ᶠ[𝓝 p] c' := by
    filter_upwards [c.open_source.mem_nhds hp.1] with y hy
    simp [c.left_inv hy]
  have hchain : differential (𝓡 2) (𝓡 2) c' p =
      (fderiv ℝ (c' ∘ c.symm) (c p)).comp (differential (𝓡 2) (𝓡 2) c p) := by
    have h := mfderiv_comp p (hdiff.mdifferentiableAt) hcd
    rw [hev.mfderiv_eq, mfderiv_eq_fderiv] at h
    exact h
  have h1 := hc.2 p hp.1
  have h2 := hc'.2 p hp.2
  rw [hchain] at h2
  exact (preservesOrientation_self_iff_det_pos _ (euclideanOrientation 2)).1 (h1.of_comp_right h2)

end PositiveChart

/-- The alpha curves, the beta curves and the base points underlying a pointed Heegaard diagram,
as a triple of families without conditions. The conditions are `CurveSystem.IsTransverse` and the
fields of `PointedHeegaardDiagram`. -/
def CurveSystem (S : Type*) (m k : ℕ) := (Fin m → Set S) × (Fin m → Set S) × (Fin k → S)

namespace CurveSystem

/-- The alpha curves. -/
def alpha {S : Type*} {m k : ℕ} (H : CurveSystem S m k) : Fin m → Set S := H.1

/-- The beta curves. -/
def beta {S : Type*} {m k : ℕ} (H : CurveSystem S m k) : Fin m → Set S := H.2.1

/-- The base points. -/
def base {S : Type*} {m k : ℕ} (H : CurveSystem S m k) : Fin k → S := H.2.2

section Triple

variable {S : Type*} {m k : ℕ} (a b : Fin m → Set S) (w : Fin k → S)

@[simp] theorem alpha_triple : alpha (⟨a, b, w⟩ : CurveSystem S m k) = a := rfl

@[simp] theorem beta_triple : beta (⟨a, b, w⟩ : CurveSystem S m k) = b := rfl

@[simp] theorem base_triple : base (⟨a, b, w⟩ : CurveSystem S m k) = w := rfl

end Triple

variable {S : Type*} [TopologicalSpace S] {m k : ℕ} (H : CurveSystem S m k)

/-- The union of the alpha curves. -/
def alphaUnion : Set S := ⋃ i, H.alpha i

/-- The union of the beta curves. -/
def betaUnion : Set S := ⋃ i, H.beta i

/-- The points that lie on an alpha curve and on a beta curve. -/
def crossings : Set S := H.alphaUnion ∩ H.betaUnion

/-- The surface with all curves removed. -/
def complement : Set S := (H.alphaUnion ∪ H.betaUnion)ᶜ

/-- A region: a connected component of the complement of all curves. -/
abbrev Region := ConnectedComponents H.complement

/-- The subset of the surface occupied by a region. -/
def regionSet (R : H.Region) : Set S := Subtype.val '' (ConnectedComponents.mk ⁻¹' {R})

/-- A 2-chain: an integer coefficient for every region.
-/
abbrev Chain := H.Region → ℤ

open scoped Classical in
/-- The coefficient of a 2-chain at a point.

-/
noncomputable def mult (φ : H.Chain) (z : S) : ℤ :=
  if h : z ∈ H.complement then φ (ConnectedComponents.mk ⟨z, h⟩) else 0

open scoped Classical in
/-- The 2-chain with coefficient one on a given region and zero elsewhere. -/
noncomputable def regionChain (R : H.Region) : H.Chain := fun R' => if R' = R then 1 else 0

/-- The closure of the set where a 2-chain has non-zero coefficient. -/
def support (φ : H.Chain) : Set S := closure {z | H.mult φ z ≠ 0}

/-- A point in each open quadrant of the plane, anticlockwise from the positive one. -/
def quadrant : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[1, 1], !₂[-1, 1], !₂[-1, -1], !₂[1, -1]]

/-- An open quadrant of the plane. -/
def openQuadrant (q : Fin 4) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | 0 < v 0 * quadrant q 0 ∧ 0 < v 1 * quadrant q 1}

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  (o : ManifoldOrientation (𝓡 2) S)

/-- The positively oriented charts around a crossing `p`, onto the whole plane, which send `p` to
the origin, the alpha curves to the horizontal axis and the beta curves to the vertical axis. -/
def CrossingChart (p : S) :=
  {c : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)) //
    IsPositiveChart o c ∧ p ∈ c.source ∧ c p = 0 ∧ c.target = univ ∧
      (∀ z ∈ c.source, z ∈ H.alphaUnion ↔ c z 1 = 0) ∧
      ∀ z ∈ c.source, z ∈ H.betaUnion ↔ c z 0 = 0}

namespace CrossingChart

variable {H} {o} {p : S} (c : H.CrossingChart o p)

/-- The chart underlying a crossing chart. -/
abbrev chart : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)) := c.1

theorem isPositive : IsPositiveChart o c.chart := c.2.1

theorem mem_source : p ∈ c.chart.source := c.2.2.1

theorem apply_eq_zero : c.chart p = 0 := c.2.2.2.1

theorem target_eq : c.chart.target = univ := c.2.2.2.2.1

theorem alpha_iff : ∀ z ∈ c.chart.source, z ∈ H.alphaUnion ↔ c.chart z 1 = 0 := c.2.2.2.2.2.1

theorem beta_iff : ∀ z ∈ c.chart.source, z ∈ H.betaUnion ↔ c.chart z 0 = 0 := c.2.2.2.2.2.2

end CrossingChart

/-- Every alpha curve is transverse to every beta curve: at each of their common points there is a
smooth chart in which they are the two axes. -/
def IsTransverse : Prop := ∀ p ∈ H.crossings, Nonempty (H.CrossingChart o p)

/-- The coefficient of a 2-chain in the quadrant `q` of a crossing chart. -/
noncomputable def quadrantMult {p : S} (c : H.CrossingChart o p) (φ : H.Chain) (q : Fin 4) : ℤ :=
  H.mult φ (c.chart.symm (quadrant q))

open scoped Classical in
/-- The sum of the coefficients of `φ` in the four quadrants at `p`, which is four times the point
measure of `φ` at `p`. It does not depend on the chart (`cornerSum_eq`).
-/
noncomputable def cornerSum (φ : H.Chain) (p : S) : ℤ :=
  if h : Nonempty (H.CrossingChart o p) then ∑ q, H.quadrantMult o h.some φ q else 0

open scoped Classical in
/-- The coefficient at `p` of the 0-chain `∂(∂φ|α)`, where `∂φ` has the boundary orientation
(the surface lies to the left) and `∂φ|α` is its part on the alpha curves: with quadrant
coefficients `n₀, …, n₃`, it is `-n₀ + n₁ - n₂ + n₃`. It does not depend on the chart
(`alphaVertexBoundary_eq`).
-/
noncomputable def alphaVertexBoundary (φ : H.Chain) (p : S) : ℤ :=
  if h : Nonempty (H.CrossingChart o p) then
    -H.quadrantMult o h.some φ 0 + H.quadrantMult o h.some φ 1 - H.quadrantMult o h.some φ 2 +
      H.quadrantMult o h.some φ 3
  else 0

variable {H o}

theorem convex_openQuadrant (q : Fin 4) : Convex ℝ (openQuadrant q) := by
  intro v hv w hw a b ha hb hab
  have aux : ∀ x y : ℝ, 0 < x → 0 < y → 0 < a * x + b * y := by
    intro x y hx hy
    rcases eq_or_lt_of_le ha with rfl | ha'
    · obtain rfl : b = 1 := by linarith
      linarith
    · nlinarith
  constructor
  · have := aux _ _ hv.1 hw.1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  · have := aux _ _ hv.2 hw.2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith

theorem quadrant_mem_openQuadrant (q : Fin 4) : quadrant q ∈ openQuadrant q :=
  ⟨by fin_cases q <;> simp [quadrant], by fin_cases q <;> simp [quadrant]⟩

namespace CrossingChart

variable {p : S} (c : H.CrossingChart o p)

theorem mem_target (v : EuclideanSpace ℝ (Fin 2)) : v ∈ c.chart.target :=
  c.target_eq ▸ mem_univ v

theorem symm_mem_source (v : EuclideanSpace ℝ (Fin 2)) : c.chart.symm v ∈ c.chart.source :=
  c.chart.map_target (c.mem_target v)

theorem continuous_symm : Continuous c.chart.symm := by
  rw [← continuousOn_univ, ← c.target_eq]
  exact c.chart.continuousOn_symm

theorem symm_zero : c.chart.symm 0 = p := by
  rw [← c.apply_eq_zero, c.chart.left_inv c.mem_source]

theorem symm_mem_complement {v : EuclideanSpace ℝ (Fin 2)} (h₀ : v 0 ≠ 0) (h₁ : v 1 ≠ 0) :
    c.chart.symm v ∈ H.complement := by
  intro h
  rcases h with h | h
  · exact h₁ (by simpa [c.chart.right_inv (c.mem_target v)] using
      (c.alpha_iff _ (c.symm_mem_source v)).1 h)
  · exact h₀ (by simpa [c.chart.right_inv (c.mem_target v)] using
      (c.beta_iff _ (c.symm_mem_source v)).1 h)

theorem mult_symm_eq_quadrantMult (φ : H.Chain) {q : Fin 4} {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ openQuadrant q) : H.mult φ (c.chart.symm v) = H.quadrantMult o c φ q := by
  have hne : ∀ u ∈ openQuadrant q, u 0 ≠ 0 ∧ u 1 ≠ 0 := fun u hu =>
    ⟨fun h => by simp [openQuadrant, h] at hu, fun h => by simp [openQuadrant, h] at hu⟩
  have := Subtype.preconnectedSpace (convex_openQuadrant q).isPreconnected
  let g : openQuadrant q → H.complement :=
    fun u => ⟨c.chart.symm u, c.symm_mem_complement (hne u u.2).1 (hne u u.2).2⟩
  have hg : Continuous g := (c.continuous_symm.comp continuous_subtype_val).subtype_mk _
  have hmk : ConnectedComponents.mk (g ⟨v, hv⟩) =
      ConnectedComponents.mk (g ⟨_, quadrant_mem_openQuadrant q⟩) := by
    rw [ConnectedComponents.coe_eq_coe']
    exact (isPreconnected_range hg).subset_connectedComponent (mem_range_self _) (mem_range_self _)
  have h1 := c.symm_mem_complement (hne v hv).1 (hne v hv).2
  have h2 := c.symm_mem_complement (hne _ (quadrant_mem_openQuadrant q)).1
    (hne _ (quadrant_mem_openQuadrant q)).2
  simp only [quadrantMult, mult, dif_pos h1, dif_pos h2]
  exact congrArg φ hmk

/-- Two crossing charts at one point number the quadrants the same way, up to a half turn. -/
theorem exists_quadrantMult_eq (c c' : H.CrossingChart o p) :
    ∃ j : Fin 4, (j = 0 ∨ j = 2) ∧
      ∀ φ q, H.quadrantMult o c φ q = H.quadrantMult o c' φ (q + j) := by
  set T := c'.chart ∘ c.chart.symm with hT
  have hp : p ∈ c.chart.source ∩ c'.chart.source := ⟨c.mem_source, c'.mem_source⟩
  obtain ⟨hdiff, hdet⟩ := c.isPositive.det_pos c'.isPositive hp
  rw [c.apply_eq_zero] at hdiff hdet
  set D := fderiv ℝ T 0 with hD
  have hlim : ∀ u : EuclideanSpace ℝ (Fin 2),
      Tendsto (fun t : ℝ => t⁻¹ • T (t • u)) (𝓝[>] 0) (𝓝 (D u)) := by
    intro u
    have h := (hdiff.hasFDerivAt.hasLineDerivAt u).tendsto_slope_zero_right
    simpa [hT, hD, c.symm_zero, c'.apply_eq_zero, Function.comp_apply] using h
  have hev : ∀ u : EuclideanSpace ℝ (Fin 2),
      ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ c.chart.symm (t • u) ∈ c'.chart.source := by
    intro u
    have h : Tendsto (fun t : ℝ => c.chart.symm (t • u)) (𝓝[>] 0) (𝓝 p) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have h' :=
        (c.continuous_symm.comp (continuous_id.smul (continuous_const (y := u)))).tendsto (0 : ℝ)
      simpa [c.symm_zero, Function.comp_def] using h'
    exact (eventually_nhdsWithin_of_forall fun t ht => ht).and
      (h.eventually (c'.chart.open_source.mem_nhds c'.mem_source))
  have hzero : ∀ (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2), u i = 0 → D u i = 0 := by
    intro u i hu
    have hev' : ∀ᶠ t : ℝ in 𝓝[>] 0, (t⁻¹ • T (t • u)) i = 0 := by
      filter_upwards [hev u] with t ⟨_, ht⟩
      have hv : c.chart (c.chart.symm (t • u)) = t • u := c.chart.right_inv (c.mem_target _)
      have : T (t • u) i = 0 := by
        fin_cases i
        · exact (c'.beta_iff _ ht).1
            ((c.beta_iff _ (c.symm_mem_source _)).2 (by rw [hv]; simpa using Or.inr hu))
        · exact (c'.alpha_iff _ ht).1
            ((c.alpha_iff _ (c.symm_mem_source _)).2 (by rw [hv]; simpa using Or.inr hu))
      simp [this]
    have hcont : Continuous fun v : EuclideanSpace ℝ (Fin 2) => v i := PiLp.continuous_apply 2 _ i
    exact tendsto_nhds_unique ((hcont.tendsto _).comp (hlim u))
      (tendsto_const_nhds.congr' (hev'.mono fun t ht => ht.symm))
  set a := D !₂[1, 0] 0 with ha
  set b := D !₂[0, 1] 1 with hb
  have hDu : ∀ u : EuclideanSpace ℝ (Fin 2), D u 0 = u 0 * a ∧ D u 1 = u 1 * b := by
    intro u
    have hu : u = u 0 • !₂[(1 : ℝ), 0] + u 1 • !₂[(0 : ℝ), 1] := by
      ext i; fin_cases i <;> simp
    have h01 : D !₂[1, 0] 1 = 0 := hzero _ 1 (by simp)
    have h10 : D !₂[0, 1] 0 = 0 := hzero _ 0 (by simp)
    constructor <;> (conv_lhs => rw [hu]) <;> simp [ha, hb, h01, h10]
  have hab : 0 < a * b := by
    have : D.det = a * b := by
      rw [ContinuousLinearMap.det,
        ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, hDu]
    rwa [← this]
  refine ⟨if 0 < a then 0 else 2, by split <;> simp, fun φ q => ?_⟩
  have hDq : D (quadrant q) ∈ openQuadrant (q + if 0 < a then 0 else 2) := by
    rcases hDu (quadrant q) with ⟨h0, h1⟩
    split
    · have hb' : 0 < b := (pos_iff_pos_of_mul_pos hab).1 ‹_›
      constructor
      · rw [h0]; fin_cases q <;> simpa [quadrant] using ‹0 < a›
      · rw [h1]; fin_cases q <;> simpa [quadrant] using hb'
    · have ha' : a < 0 := lt_of_le_of_ne (not_lt.1 ‹_›) (left_ne_zero_of_mul hab.ne')
      have hb' : b < 0 := neg_of_mul_pos_right hab ha'.le
      constructor
      · rw [h0]; fin_cases q <;> simpa [quadrant] using ha'
      · rw [h1]; fin_cases q <;> simpa [quadrant] using hb'
  have hopen : IsOpen (openQuadrant (q + if 0 < a then 0 else 2)) :=
    (isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).mul continuous_const)).inter
      (isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 1).mul continuous_const))
  obtain ⟨t, ⟨ht0, ht⟩, htq⟩ :=
    ((hev (quadrant q)).and ((hlim (quadrant q)).eventually (hopen.mem_nhds hDq))).exists
  have hin : T (t • quadrant q) ∈ openQuadrant (q + if 0 < a then 0 else 2) := by
    obtain ⟨h0, h1⟩ := htq
    have hi : 0 < t⁻¹ := inv_pos.2 ht0
    simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc] at h0 h1
    exact ⟨(mul_pos_iff_of_pos_left hi).1 h0, (mul_pos_iff_of_pos_left hi).1 h1⟩
  have hqq : t • quadrant q ∈ openQuadrant q := by
    constructor <;> fin_cases q <;> simp [quadrant, ht0]
  rw [← c.mult_symm_eq_quadrantMult φ hqq, ← c'.mult_symm_eq_quadrantMult φ hin, hT,
    Function.comp_apply, c'.chart.left_inv ht]

end CrossingChart

theorem cornerSum_eq {p : S} (c : H.CrossingChart o p) (φ : H.Chain) :
    H.cornerSum o φ p = ∑ q, H.quadrantMult o c φ q := by
  rw [cornerSum, dif_pos ⟨c⟩]
  generalize (Nonempty.some (Nonempty.intro c)) = c'
  obtain ⟨j, -, h⟩ := c'.exists_quadrantMult_eq c
  exact Fintype.sum_equiv (Equiv.addRight j) _ _ fun q => h φ q

theorem alphaVertexBoundary_eq {p : S} (c : H.CrossingChart o p) (φ : H.Chain) :
    H.alphaVertexBoundary o φ p =
      -H.quadrantMult o c φ 0 + H.quadrantMult o c φ 1 - H.quadrantMult o c φ 2 +
        H.quadrantMult o c φ 3 := by
  rw [alphaVertexBoundary, dif_pos ⟨c⟩]
  generalize (Nonempty.some (Nonempty.intro c)) = c'
  obtain ⟨j, hj, h⟩ := c'.exists_quadrantMult_eq c
  rcases hj with rfl | rfl
  · simp [h]
  · simp only [h, show (0 : Fin 4) + 2 = 2 from rfl, show (1 : Fin 4) + 2 = 3 from rfl,
      show (2 : Fin 4) + 2 = 0 from rfl, show (3 : Fin 4) + 2 = 1 from rfl]
    ring

end CurveSystem

end Canon.Floer.Heegaard
