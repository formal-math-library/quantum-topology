import Canon.Lemmas.Supergeometry.LineLocalIsometry
import Canon.Supergeometry.EuclideanLine.Twist.Spinor

/-!
# Super Euclidean lines over a point

Over a parameter space with one point and no odd coordinate the isometries of the super Euclidean
line are compositions of a translation and, possibly, the reflection of the odd coordinate.

## Main results

* `Supermanifold.LineChart.IsometricAt.exists_isMultipleAt`: the odd coordinates of two charts are,
  near each point, equal up to sign.
* `Supermanifold.mem_harmonicSpinors_of_exists`: one chart around each point suffices to check that
  a function is a harmonic spinor.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (LinePoint LineIsometry)

variable {M S : Supermanifold.{u}}

/-- The supermanifold `S` is a point. -/
def IsPoint (S : Supermanifold.{u}) : Prop :=
  S.evenDim = 0 ∧ S.oddDim = 0 ∧ Nonempty (Unique S.space)

theorem eq_algebraMap_of_eq_zero {n : ℕ} (hn : n = 0) (w : ExteriorAlgebra ℝ (Fin n → ℝ)) :
    w = algebraMap ℝ _ (ExteriorAlgebra.algebraMapInv w) := by
  subst hn
  induction w using ExteriorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; rfl
  | ι v => rw [Subsingleton.elim v 0, map_zero, map_zero, map_zero]
  | mul a b ha hb => rw [map_mul, map_mul, ← ha, ← hb]
  | add a b ha hb => rw [map_add, map_add, ← ha, ← hb]

theorem IsMultipleAt.trans {U V V' : Opens M.space} {a : M.functions U} {b : M.functions V}
    {c : M.functions V'} {x : M.space} {r s : ℝ} (h : IsMultipleAt a b x r)
    (h' : IsMultipleAt b c x s) : IsMultipleAt a c x (r * s) := by
  obtain ⟨W, hW, hW', hx, e⟩ := h
  obtain ⟨W', k, k', hx', e'⟩ := h'
  refine ⟨W ⊓ W', inf_le_left.trans hW, inf_le_right.trans k', ⟨hx, hx'⟩, ?_⟩
  have e₁ := congrArg (M.restrict (inf_le_left : W ⊓ W' ≤ W)) e
  have e₂ := congrArg (M.restrict (inf_le_right : W ⊓ W' ≤ W')) e'
  rw [map_smul, M.restrict_restrict, M.restrict_restrict] at e₁ e₂
  rw [e₁, e₂, smul_smul]

/-- The functions on a point are constant. -/
theorem exists_eq_algebraMap [Subsingleton S.space] (hS : S.oddDim = 0) {V : Opens S.space}
    (a : S.functions V) : ∃ r : ℝ, a = algebraMap ℝ _ r := by
  by_cases h : ∃ s, s ∈ V
  · obtain ⟨s, hs⟩ := h
    refine ⟨S.evalAt ⟨s, hs⟩ a, S.ext_chartEval fun x₀ t ht htV => ?_⟩
    obtain rfl := Subsingleton.elim x₀ s
    obtain rfl := Subsingleton.elim t x₀
    rw [AlgHom.commutes]
    exact eq_algebraMap_of_eq_zero hS _
  · exact ⟨0, S.ext_chartEval fun _ t _ htV => (h ⟨t, htV⟩).elim⟩

theorem LineChart.IsometricAt.exists_isMultipleAt [Subsingleton S.space] (hS : S.oddDim = 0)
    {p : Hom M S} {c c' : LineChart M} {y : M.space} (h : c.IsometricAt p c' y) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ IsMultipleAt c'.coords.odd c.coords.odd y ε := by
  obtain ⟨V, g, W, hc, hc', hV, hy, e⟩ := h
  have hη : g.translation = 0 := by
    obtain ⟨r, hr⟩ := exists_eq_algebraMap hS g.translation
    have h := g.oddIsometry.parity_translation
    rw [show g.oddIsometry.translation = _ from hr, AlgEquiv.commutes, eq_neg_iff_add_eq_zero,
      ← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at h
    exact hr.trans h
  obtain ⟨ε, hε⟩ := exists_eq_algebraMap hS g.sign
  have hε' : ε * ε = 1 := by
    have h := congrArg (S.evalAt ⟨p y, hV hy⟩) g.oddIsometry.sign_mul_sign
    rwa [show g.oddIsometry.sign = _ from hε, map_mul, AlgHom.commutes, map_one] at h
  refine ⟨ε, mul_self_eq_one_iff.1 hε', W, hc', hc, hy, ?_⟩
  refine (congrArg LinePoint.odd e).trans ?_
  change (M.restrict hV).comp (p.pullback V) g.translation +
    (M.restrict hV).comp (p.pullback V) g.sign * M.restrict hc c.coords.odd = _
  rw [hη, hε, map_zero, zero_add, AlgHom.commutes, ← Algebra.smul_def]

/-- Functions that are, near each point of each chart, multiples of the odd coordinate by numbers
are harmonic spinors. -/
theorem mem_harmonicSpinors_of_forall {Y : LineFamily S} {U : Opens Y.total.space}
    {a : Y.total.functions U} (h : ∀ c ∈ Y.atlas, ∀ x ∈ c.domain, x ∈ U →
      ∃ r, IsMultipleAt a c.coords.odd x r) : a ∈ harmonicSpinors Y U := by
  refine ⟨Y.total.ext_chartEval fun x₀ x hx hxU => ?_, fun c hc x hx hxU => ?_⟩
  · obtain ⟨c, hc, hxc⟩ := Y.exists_chart x
    obtain ⟨r, W, h, h', hxW, e⟩ := h c hc x hxc hxU
    rw [← Y.total.chartEval_restrict x₀ h hx hxW, ← Y.total.chartEval_restrict x₀ h hx hxW]
    refine congrArg _ (((Y.total.restrict h).map_parity a).trans ?_)
    rw [map_neg, e, map_smul, ← (Y.total.restrict h').map_parity, c.coords.parity_odd, map_neg,
      smul_neg]
  · obtain ⟨r, W, h, h', hxW, e⟩ := h c hc x hx hxU
    refine ⟨fun _ => r, 0, ⟨W, h, h', algebraMap ℝ _ r, hxW, e.trans (Algebra.smul_def _ _),
      fun y => (Y.total.evalAt y).commutes r⟩, ⟨W, h, h', 0, hxW, ?_, fun _ => map_zero _⟩,
        .of_forall fun t => hasDerivAt_const t r⟩
    rw [map_zero, zero_mul]

/-- One chart around each point suffices to check that a function is a harmonic spinor. -/
theorem mem_harmonicSpinors_of_exists [Subsingleton S.space] (hS : S.oddDim = 0)
    {Y : LineFamily S} {U : Opens Y.total.space} {a : Y.total.functions U}
    (h : ∀ x ∈ U, ∃ c ∈ Y.atlas, x ∈ c.domain ∧ ∃ r, IsMultipleAt a c.coords.odd x r) :
    a ∈ harmonicSpinors Y U := mem_harmonicSpinors_of_forall fun c' hc' x hx hU => by
  obtain ⟨c, hc, hxc, r, hr⟩ := h x hU
  obtain ⟨ε, -, hε⟩ := (Y.isometricAt c' hc' c hc x hx hxc).exists_isMultipleAt hS
  exact ⟨r * ε, hr.trans hε⟩

end Supermanifold

end
