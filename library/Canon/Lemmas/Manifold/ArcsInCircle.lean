/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.ArcInCircle
import Canon.Lemmas.Manifold.ConnectedSum.Arc

/-!
# The unit circle of the plane minus two opposite open discs

The two intervals over two points are sent onto the unit circle of the plane outside the open discs
of radius `32/65` about `(-1, 0)` and `(1, 0)` by the rational parametrisation `γ` of the circle:
the first onto the upper arc and the second onto the lower one, both with increasing parameter.

## Main results

* `ArcsInCircle.isSmoothEmbedding_arcs`: this map is a smooth embedding.
* `ArcsInCircle.range_arcs`: its image is the circle outside the two discs.
* `ArcsInCircle.mem_left_ends_iff`, `ArcsInCircle.mem_right_ends_iff`: its four ends are the
  points of the circle on the rims of the two discs, two on each.
* `ArcsInCircle.exists_pair_on_rim`: in `ℝⁿ⁺²` the rim cut out of a unit sphere by a small sphere
  about one of its points has at least two points.
-/

open Set Manifold Fact.Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ArcsInCircle

open ArcInCircle (Plane gamma radius pole straighten planeEquiv)

/-- The two intervals over two points. -/
abbrev Segments : Type :=
  (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) × Icc (0 : ℝ) 1

/-- The parameter at which an arc starts: the upper arc starts near `(-1, 0)`, the lower one near
`(1, 0)`. -/
def start : EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0) → ℝ :=
  Sum.elim (fun _ => 16 / 63) fun _ => -(63 / 16)

/-- The length of the parameter interval of each arc. -/
def speed : ℝ := 63 / 16 - 16 / 63

theorem speed_pos : 0 < speed := by norm_num [speed]

/-- The parameter of a point of the two intervals. -/
def param (x : Segments) : ℝ := start x.1 + speed * (x.2 : ℝ)

/-- The two intervals as the circle outside the two discs. -/
def arcs (x : Segments) : Plane := gamma (param x)

theorem continuous_arcs : Continuous arcs := by
  have hg : Continuous gamma := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> exact Continuous.div (by fun_prop) (by fun_prop) fun s => by positivity
  have hs : Continuous start := continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩
  exact hg.comp ((hs.comp continuous_fst).add (by fun_prop))

theorem injective_param : Function.Injective param := by
  have := IntervalOverPoint.subsingleton_euclidean_zero
  rintro ⟨y, t⟩ ⟨y', t'⟩ h
  have ht := t.2
  have ht' := t'.2
  have hv := speed_pos
  rcases y with y | y <;> rcases y' with y' | y' <;>
    simp [param, start, hv.ne'] at h <;> (try simp [speed] at h)
  · exact Prod.ext (congrArg Sum.inl (Subsingleton.elim _ _)) (Subtype.ext (by linarith))
  · linarith [ht.1, ht.2, ht'.1, ht'.2]
  · linarith [ht.1, ht.2, ht'.1, ht'.2]
  · exact Prod.ext (congrArg Sum.inr (Subsingleton.elim _ _)) (Subtype.ext (by linarith))

theorem injective_arcs : Function.Injective arcs := by
  intro x y h
  refine injective_param ?_
  have := congrArg (fun z => straighten 0 z 0) h
  simp only [arcs, ArcInCircle.straighten_gamma] at this
  simpa using this

/-- In the charts of the intervals the arcs are straight segments after straightening, so they
are a smooth embedding. -/
theorem isSmoothEmbedding_arcs :
    IsSmoothEmbedding ((𝓡 0).prod (𝓡∂ 1)) 𝓘(ℝ, Plane) ∞ arcs := by
  have := IntervalOverPoint.subsingleton_euclidean_zero
  have : CompactSpace (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) :=
    Finite.compactSpace
  refine ⟨IsImmersionOfComplement.isImmersion (F := ℝ) fun x => ?_,
    (continuous_arcs.isClosedEmbedding injective_arcs).isEmbedding⟩
  have hfst : ∀ p ∈ (chartAt (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) x).source,
      start p.1 = start x.1 := by
    intro p hp
    have h1 : p.1 ∈ (chartAt (EuclideanSpace ℝ (Fin 0)) x.1).source := by
      rw [prodChartedSpace_chartAt] at hp
      exact hp.1
    rw [(chartAt (EuclideanSpace ℝ (Fin 0)) x.1).injOn h1 (mem_chart_source _ _)
      (Subsingleton.elim _ _)]
  by_cases hx : (x.2 : ℝ) < 1
  · refine IsImmersionAtOfComplement.mk_of_continuousAt continuous_arcs.continuousAt
      (planeEquiv speed speed_pos.ne') (chartAt _ x) (straighten (start x.1))
      (mem_chart_source _ _) (ArcInCircle.gamma_mem_source _ _)
      (IsManifold.chart_mem_maximalAtlas _) (ArcInCircle.straighten_mem_maximalAtlas _)
      fun u hu => ?_
    have hm := ((chartAt (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) x).extend
      ((𝓡 0).prod (𝓡∂ 1))).map_target hu
    rw [OpenPartialHomeomorph.extend_source] at hm
    have h := ((chartAt (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) x).extend
      ((𝓡 0).prod (𝓡∂ 1))).right_inv hu
    simp only [Function.comp_apply]
    generalize ((chartAt (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) x).extend
      ((𝓡 0).prod (𝓡∂ 1))).symm u = p at h hm
    have h' := congrArg (fun v : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1) =>
      WithLp.ofLp v.2 0) h
    simp [prodChartedSpace_chartAt, Icc_chartedSpaceChartAt_of_le_top hx,
      IccLeftChart_apply, modelWithCornersEuclideanHalfSpace] at h'
    simp only [arcs, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
      Function.comp_apply, id_eq, ArcInCircle.straighten_gamma]
    ext i
    fin_cases i <;> simp [planeEquiv, param, hfst p hm, ← h']
  · refine IsImmersionAtOfComplement.mk_of_continuousAt continuous_arcs.continuousAt
      (planeEquiv (-speed) (neg_ne_zero.2 speed_pos.ne')) (chartAt _ x)
      (straighten (start x.1 + speed))
      (mem_chart_source _ _) (ArcInCircle.gamma_mem_source _ _)
      (IsManifold.chart_mem_maximalAtlas _) (ArcInCircle.straighten_mem_maximalAtlas _)
      fun u hu => ?_
    have hm := ((chartAt (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) x).extend
      ((𝓡 0).prod (𝓡∂ 1))).map_target hu
    rw [OpenPartialHomeomorph.extend_source] at hm
    have h := ((chartAt (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) x).extend
      ((𝓡 0).prod (𝓡∂ 1))).right_inv hu
    simp only [Function.comp_apply]
    generalize ((chartAt (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)) x).extend
      ((𝓡 0).prod (𝓡∂ 1))).symm u = p at h hm
    have h' := congrArg (fun v : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1) =>
      WithLp.ofLp v.2 0) h
    simp [prodChartedSpace_chartAt, Icc_chartedSpaceChartAt_of_top_le (not_lt.1 hx),
      IccRightChart_apply, modelWithCornersEuclideanHalfSpace] at h'
    simp only [arcs, OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
      Function.comp_apply, id_eq, ArcInCircle.straighten_gamma]
    ext i
    fin_cases i <;> simp [planeEquiv, param, hfst p hm, ← h']
    ring

theorem norm_sq_gamma_add_pole (s : ℝ) : ‖gamma s + pole‖ ^ 2 = 4 * s ^ 2 / (s ^ 2 + 1) := by
  rw [ArcInCircle.norm_sq]
  have : s ^ 2 + 1 ≠ 0 := by positivity
  simp [gamma, pole]
  field_simp
  ring

theorem radius_le_add_iff (s : ℝ) : radius ≤ ‖gamma s + pole‖ ↔ 16 / 63 ≤ |s| := by
  rw [← sq_le_sq₀ (by norm_num [radius]) (norm_nonneg _), norm_sq_gamma_add_pole,
    le_div_iff₀ (by positivity), ← sq_le_sq₀ (by norm_num) (abs_nonneg s), sq_abs]
  constructor <;> intro h <;> norm_num [radius] at h ⊢ <;> linarith

theorem norm_add_eq_radius_iff (s : ℝ) : ‖gamma s + pole‖ = radius ↔ |s| = 16 / 63 := by
  rw [← pow_left_inj₀ (norm_nonneg _) (by norm_num [radius]) two_ne_zero, norm_sq_gamma_add_pole,
    div_eq_iff (by positivity), ← pow_left_inj₀ (abs_nonneg s) (by norm_num) two_ne_zero, sq_abs]
  constructor <;> intro h <;> norm_num [radius] at h ⊢ <;> linarith

/-- The image of the two arcs is the circle outside the two discs. -/
theorem range_arcs :
    range arcs = {x | ‖x‖ = 1 ∧ radius ≤ ‖x - pole‖ ∧ radius ≤ ‖x + pole‖} := by
  ext x
  constructor
  · rintro ⟨⟨y, t⟩, rfl⟩
    refine ⟨ArcInCircle.norm_gamma _, (ArcInCircle.radius_le_iff _).2 (abs_le.2 ?_),
      (radius_le_add_iff _).2 (le_abs.2 ?_)⟩
    · rcases y with y | y <;> simp [param, start, speed] <;> constructor <;>
        linarith [t.2.1, t.2.2]
    · rcases y with y | y
      · exact Or.inl (by simp [param, start, speed]; linarith [t.2.1])
      · exact Or.inr (by simp [param, start, speed]; linarith [t.2.2])
  · rintro ⟨hx, hr, hl⟩
    have hp : x ≠ pole := by
      rintro rfl
      norm_num [radius] at hr
    obtain ⟨s, rfl⟩ := ArcInCircle.exists_gamma_eq hx hp
    have hs := abs_le.1 ((ArcInCircle.radius_le_iff s).1 hr)
    have hv := speed_pos
    rcases le_abs.1 ((radius_le_add_iff s).1 hl) with h | h
    · refine ⟨(Sum.inl 0, ⟨(s - 16 / 63) / speed, div_nonneg (by linarith) hv.le,
        (div_le_one hv).2 (by simp [speed]; linarith [hs.2])⟩), congrArg gamma ?_⟩
      simp [param, start]
      field_simp
      ring
    · refine ⟨(Sum.inr 0, ⟨(s + 63 / 16) / speed, div_nonneg (by linarith [hs.1]) hv.le,
        (div_le_one hv).2 (by simp [speed]; linarith)⟩), congrArg gamma ?_⟩
      simp [param, start]
      field_simp
      ring

/-- The ends `(upper, 0)` and `(lower, 1)` are the points of the circle on the rim about
`(-1, 0)`. -/
theorem mem_left_ends_iff (x : Plane) :
    (x = arcs (Sum.inl 0, ⊥) ∨ x = arcs (Sum.inr 0, ⊤)) ↔ ‖x + pole‖ = radius ∧ ‖x‖ = 1 := by
  have hb : arcs (Sum.inl 0, ⊥) = gamma (16 / 63) := congrArg gamma (by simp [param, start])
  have ht : arcs (Sum.inr 0, ⊤) = gamma (-(16 / 63)) :=
    congrArg gamma (by simp [param, start, speed]; ring)
  rw [hb, ht]
  constructor
  · rintro (rfl | rfl) <;>
      exact ⟨(norm_add_eq_radius_iff _).2 (by norm_num), ArcInCircle.norm_gamma _⟩
  · rintro ⟨hr, hx⟩
    have hp : x ≠ pole := by
      rintro rfl
      have : ‖pole + pole‖ = 2 := by
        rw [← two_smul ℝ pole, norm_smul, hx]
        norm_num
      rw [this] at hr
      norm_num [radius] at hr
    obtain ⟨s, rfl⟩ := ArcInCircle.exists_gamma_eq hx hp
    rcases (abs_eq (by norm_num)).1 ((norm_add_eq_radius_iff s).1 hr) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- The ends `(upper, 1)` and `(lower, 0)` are the points of the circle on the rim about
`(1, 0)`. -/
theorem mem_right_ends_iff (x : Plane) :
    (x = arcs (Sum.inl 0, ⊤) ∨ x = arcs (Sum.inr 0, ⊥)) ↔ ‖x - pole‖ = radius ∧ ‖x‖ = 1 := by
  have hb : arcs (Sum.inl 0, ⊤) = gamma (63 / 16) :=
    congrArg gamma (by simp [param, start, speed])
  have ht : arcs (Sum.inr 0, ⊥) = gamma (-(63 / 16)) := congrArg gamma (by simp [param, start])
  rw [hb, ht]
  constructor
  · rintro (rfl | rfl) <;>
      exact ⟨(ArcInCircle.norm_eq_radius_iff _).2 (by norm_num), ArcInCircle.norm_gamma _⟩
  · rintro ⟨hr, hx⟩
    have hp : x ≠ pole := by
      rintro rfl
      norm_num [radius] at hr
    obtain ⟨s, rfl⟩ := ArcInCircle.exists_gamma_eq hx hp
    rcases (abs_eq (by norm_num)).1 ((ArcInCircle.norm_eq_radius_iff s).1 hr) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- In `ℝⁿ⁺²` a sphere of radius `r < 2` about a point `c` of the unit sphere about `e` meets that
unit sphere in at least two points. -/
theorem exists_pair_on_rim {n : ℕ} (e c : EuclideanSpace ℝ (Fin (n + 2))) {r : ℝ} (hr0 : 0 < r)
    (hr : r < 2) (hc : ‖c - e‖ = 1) :
    ∃ x y, x ≠ y ∧ (‖x - c‖ = r ∧ ‖x - e‖ = 1) ∧ ‖y - c‖ = r ∧ ‖y - e‖ = 1 := by
  set z := c - e with hz
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ (ℝ ∙ z)ᗮ, v ≠ 0 := by
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun h0 => ?_
    have h1 : Module.finrank ℝ (ℝ ∙ z)ᗮ = n + 1 := by
      have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = n + 1 + 1) :=
        ⟨finrank_euclideanSpace_fin⟩
      exact Submodule.finrank_orthogonal_span_singleton fun h => by simp [h] at hc
    rw [h0, finrank_bot] at h1
    omega
  have hzv : inner ℝ z v = (0 : ℝ) := Submodule.mem_orthogonal_singleton_iff_inner_right.1 hv
  have hA : 0 < 1 - (1 - r ^ 2 / 2) ^ 2 := by
    have : r ^ 2 < 4 := by nlinarith
    nlinarith [mul_pos (pow_pos hr0 2) (sub_pos.2 this)]
  set B := Real.sqrt (1 - (1 - r ^ 2 / 2) ^ 2) / ‖v‖ with hB
  have hB0 : 0 < B := div_pos (Real.sqrt_pos.2 hA) (norm_pos_iff.2 hv0)
  have hBv : B ^ 2 * ‖v‖ ^ 2 = 1 - (1 - r ^ 2 / 2) ^ 2 := by
    rw [hB, div_pow, Real.sq_sqrt hA.le]
    field_simp
  have hn : ∀ s t : ℝ, ‖s • z + t • v‖ ^ 2 = s ^ 2 + t ^ 2 * ‖v‖ ^ 2 := fun s t => by
    rw [norm_add_sq_real, inner_smul_left, inner_smul_right, hzv, norm_smul, norm_smul, hc]
    simp [mul_pow, sq_abs]
  have key : ∀ ε : ℝ, ε ^ 2 = 1 → ‖e + (1 - r ^ 2 / 2) • z + (ε * B) • v - c‖ = r ∧
      ‖e + (1 - r ^ 2 / 2) • z + (ε * B) • v - e‖ = 1 := by
    intro ε hε
    constructor
    · have e1 : e + (1 - r ^ 2 / 2) • z + (ε * B) • v - c =
          (-(r ^ 2 / 2)) • z + (ε * B) • v := by
        rw [show c = e + z by rw [hz]; abel, sub_smul, one_smul, neg_smul]
        abel
      rw [e1, ← pow_left_inj₀ (norm_nonneg _) hr0.le two_ne_zero, hn, mul_pow, hε, one_mul, hBv]
      ring
    · rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, add_assoc, add_sub_cancel_left,
        hn, mul_pow, hε, one_mul, hBv]
      ring
  refine ⟨_, _, fun h => ?_, key 1 (by norm_num), key (-1) (by norm_num)⟩
  have h2 := sub_eq_zero.2 (add_left_cancel h)
  rw [← sub_smul, smul_eq_zero] at h2
  rcases h2 with h2 | h2
  · linarith
  · exact hv0 h2

end ArcsInCircle
