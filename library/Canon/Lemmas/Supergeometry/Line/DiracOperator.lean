import Canon.Lemmas.Supergeometry.Line.Dimension
import Canon.Lemmas.Supergeometry.Line.OverPoint
import Canon.Lemmas.Supergeometry.Line.Rigidity
import Canon.Lemmas.Supergeometry.OddCoefficient

/-!
# The kernel of the Dirac operator in dimension `1|1`

## Main results

* `Supermanifold.exists_isMultipleAt`: the harmonic spinors are, near each point of a chart,
  multiples of the odd coordinate by numbers.
* `Supermanifold.LineFamily.IsDirac.eq_iff_sub_mem`: spinors have the same value under the Dirac
  operator exactly if they differ by a harmonic spinor.
-/

open TopologicalSpace Set Topology

noncomputable section

namespace Supermanifold

/-- In the exterior algebra of a line the product of an element without constant term and an odd
element is zero. -/
theorem mul_eq_zero_of_algebraMapInv {n : ℕ} (hn : n = 1) {w v : ExteriorAlgebra ℝ (Fin n → ℝ)}
    (hw : ExteriorAlgebra.algebraMapInv w = 0) (hv : CliffordAlgebra.involute v = -v) :
    w * v = 0 := by
  subst hn
  obtain ⟨r, s, rfl⟩ := exists_eq_add_smul_ι w
  obtain ⟨r', s', rfl⟩ := exists_eq_add_smul_ι v
  have hι : CliffordAlgebra.involute (ExteriorAlgebra.ι ℝ (Pi.single 0 1 : Fin 1 → ℝ)) =
      -ExteriorAlgebra.ι ℝ (Pi.single 0 1) := CliffordAlgebra.involute_ι _
  have hr : r = 0 := by
    rw [map_add, AlgHom.commutes, map_smul] at hw
    simpa [ExteriorAlgebra.algebraMapInv] using hw
  have hr' : r' = 0 := by
    rw [map_add, AlgHom.commutes, map_smul, hι, smul_neg, neg_add, add_left_inj] at hv
    have := congrArg ExteriorAlgebra.algebraMapInv hv
    rw [map_neg, AlgHom.commutes] at this
    exact self_eq_neg.1 this
  rw [hr, hr', map_zero, zero_add, zero_add, smul_mul_smul_comm, ExteriorAlgebra.ι_sq_zero,
    smul_zero]

variable {S : Supermanifold.{0}} {Y : LineFamily S}

/-- Over a base without odd coordinates the product of a function whose values are zero and an odd
function is zero. -/
theorem LineFamily.mul_eq_zero_of_evalAt (hS : S.oddDim = 0) {V : Opens Y.total.space}
    {n θ : Y.total.functions V} (hn : ∀ y, Y.total.evalAt y n = 0)
    (hθ : (Y.total.functions V).parity θ = -θ) : n * θ = 0 := by
  refine eq_of_locally_eq fun y hy => ?_
  obtain ⟨P, g, -, hP, hg, hyg⟩ := Y.exists_isOpenEmbeddingOn y
  let V₁ : Opens Y.total.space := V ⊓ ⟨range g, hg.isOpenEmbedding.isOpen_range⟩
  have hV₁ : V₁ ≤ V := inf_le_left
  have hV₁' : (V₁ : Set Y.total.space) ⊆ range g := fun _ h => h.2
  refine ⟨V₁, hV₁, ⟨hy, hyg⟩, (hg.bijective_pullback hV₁').1 ?_⟩
  rw [map_zero, map_zero, map_mul, map_mul]
  refine P.ext_chartEval fun x₀ x hx hxV => ?_
  rw [map_mul, map_zero]
  refine mul_eq_zero_of_algebraMapInv (hP.trans (congrArg (· + 1) hS)) ?_ ?_
  · exact (P.algebraMapInv_chartEval _ x₀ hx hxV).trans ((evalAt_pullback g _ ⟨x, hxV⟩).trans
      ((Y.total.evalAt_restrict hV₁ _ _).trans (hn _)))
  · rw [← P.chartEval_parity, ← (g.pullback V₁).map_parity, ← (Y.total.restrict hV₁).map_parity, hθ,
      map_neg, map_neg, map_neg]

/-- If `0 = g θ` on an open part of a chart, the values of `g` are zero. -/
theorem LineChart.IsOpenEmbedding.evalAt_eq_zero {M : Supermanifold.{0}} {p : Hom M S}
    {c : LineChart M} (hc : c.IsOpenEmbedding p) {W : Opens M.space} (hW : W ≤ c.domain)
    {g : M.functions W} (h : g * M.restrict hW c.coords.odd = 0) (y : W) : M.evalAt y g = 0 := by
  by_contra hy
  obtain ⟨V, hV, hyV, hu⟩ := exists_isUnit_restrict g y hy
  have e := congrArg (M.restrict hV) h
  rw [map_mul, map_zero, M.restrict_restrict] at e
  exact hc.restrict_odd_ne_zero (hV.trans hW) hyV (hu.mul_right_eq_zero.1 e)

variable {U : Opens Y.total.space} {c : LineChart Y.total} {x : Y.total.space} {f : ℝ → ℝ}

/-- The coefficient of zero is zero. -/
theorem LineChart.HasCoefficientAt.eventually_eq_zero (hc : c ∈ Y.atlas) (hx : x ∈ c.domain)
    (h : c.HasCoefficientAt (0 : Y.total.functions U) f x) :
    ∀ᶠ t in 𝓝 (Y.total.evalAt ⟨x, hx⟩ c.coords.time), f t = 0 := by
  obtain ⟨W, hW, hW', g, hxW, e, he⟩ := h
  have hc' := Y.isOpenEmbedding c hc
  have hO := (hc'.1.isOpenMap _ (W.2.preimage continuous_subtype_val)).preimage
    (f := fun t : ℝ => (Y.proj x, t)) (by fun_prop)
  filter_upwards [hO.mem_nhds ⟨⟨x, hx⟩, hxW, rfl⟩]
  rintro t ⟨y, hy, h⟩
  obtain rfl : _ = t := congrArg Prod.snd h
  exact (he ⟨y, hy⟩).symm.trans (hc'.evalAt_eq_zero hW' (e.symm.trans (map_zero _)) ⟨y, hy⟩)

/-- If the coefficient is constant near a point, the function is a multiple of the odd
coordinate. -/
theorem LineChart.HasCoefficientAt.isMultipleAt (hS : S.oddDim = 0) {a : Y.total.functions U}
    (h : c.HasCoefficientAt a f x) (hx : x ∈ c.domain) {r : ℝ}
    (hf : ∀ᶠ t in 𝓝 (Y.total.evalAt ⟨x, hx⟩ c.coords.time), f t = r) :
    IsMultipleAt a c.coords.odd x r := by
  obtain ⟨W, hW, hW', g, hxW, e, he⟩ := h
  obtain ⟨O, hO, hO', hxO⟩ := eventually_nhds_iff.1 hf
  let V : Opens Y.total.space := W ⊓
    ⟨Subtype.val '' {y : c.domain | Y.total.evalAt y c.coords.time ∈ O},
      c.domain.2.isOpenMap_subtype_val _ (hO'.preimage (continuous_evalAt _))⟩
  have hV : V ≤ W := inf_le_left
  refine ⟨V, hV.trans hW, hV.trans hW', ⟨hxW, ⟨x, hx⟩, hxO, rfl⟩, ?_⟩
  have e₁ := congrArg (Y.total.restrict hV) e
  rw [map_mul, Y.total.restrict_restrict, Y.total.restrict_restrict] at e₁
  rw [e₁, Algebra.smul_def, ← sub_eq_zero, ← sub_mul]
  refine LineFamily.mul_eq_zero_of_evalAt hS (fun y => ?_) ?_
  · obtain ⟨y, hyW, z, hz, rfl⟩ := y
    rw [map_sub, AlgHom.commutes, Y.total.evalAt_restrict, he, sub_eq_zero]
    exact hO _ hz
  · rw [← (Y.total.restrict _).map_parity, c.coords.parity_odd, map_neg]

/-- Over a base without odd coordinates the harmonic spinors are, near each point of a chart,
multiples of the odd coordinate by numbers. -/
theorem exists_isMultipleAt (hS : S.oddDim = 0) {a : Y.total.functions U}
    (ha : a ∈ harmonicSpinors Y U) (hc : c ∈ Y.atlas) (hx : x ∈ c.domain) (hU : x ∈ U) :
    ∃ r, IsMultipleAt a c.coords.odd x r := by
  obtain ⟨f, f', h, h', hf⟩ := ha.2 c hc x hx hU
  obtain ⟨δ, hδ, hB⟩ := Metric.eventually_nhds_iff_ball.1 (hf.and (h'.eventually_eq_zero hc hx))
  exact ⟨f (Y.total.evalAt ⟨x, hx⟩ c.coords.time), h.isMultipleAt hS hx
    (Filter.eventually_of_mem (Metric.ball_mem_nhds _ hδ) fun t ht =>
      Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
        (fun s hs => (hB s hs).1.differentiableAt.differentiableWithinAt)
        (fun s hs => (hB s hs).1.deriv.trans (hB s hs).2) ht (Metric.mem_ball_self hδ))⟩

/-- Over a base without odd coordinates the Dirac operator takes zero to zero alone. -/
theorem LineFamily.IsDirac.eq_zero (hS : S.oddDim = 0) {b : Y.total.functions U}
    (h : Y.IsDirac 0 b) : b = 0 := by
  refine eq_of_locally_eq fun x hU => ?_
  obtain ⟨c, hc, hx⟩ := Y.exists_chart x
  obtain ⟨f, f', k, k', hf⟩ := h c hc x hx hU
  obtain ⟨W, hW, hW', hxW, e⟩ := k'.isMultipleAt hS hx <|
    ((k.eventually_eq_zero hc hx).eventually_nhds.and hf).mono fun t ⟨h, hf⟩ =>
      hf.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h)
  exact ⟨W, hW, hxW, by rw [e, zero_smul, map_zero]⟩

/-- Over a base without odd coordinates two spinors have the same value under the Dirac operator
exactly if they differ by a harmonic spinor. -/
theorem LineFamily.IsDirac.eq_iff_sub_mem (hS : S.oddDim = 0) {a a' b b' : Y.total.functions U}
    (ha : a ∈ Y.total.oddFunctions U) (ha' : a' ∈ Y.total.oddFunctions U) (h : Y.IsDirac a b)
    (h' : Y.IsDirac a' b') : b = b' ↔ a - a' ∈ harmonicSpinors Y U := by
  have key := h.add (h'.smul (-1))
  rw [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at key
  refine ⟨?_, fun h₀ => ?_⟩
  · rintro rfl
    exact ⟨sub_mem ha ha', sub_self b ▸ key⟩
  · have h₁ := key.add (h₀.2.smul (-1))
    rw [neg_one_smul, add_neg_cancel, smul_zero, add_zero] at h₁
    exact sub_eq_zero.1 (h₁.eq_zero hS)

end Supermanifold

end
