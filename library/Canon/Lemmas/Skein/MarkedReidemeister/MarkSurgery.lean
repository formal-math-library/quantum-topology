/-
Marked shadows of curves which are changed on some arcs: the marks off the arcs are kept.
-/
import Canon.Lemmas.Diagram.MarkedShadow.Existence

/-!
# Keeping the marks off the arcs of a change

Let `γ` and `γ'` be two core systems of period `2π` in the total space of a fibred map to a
surface which differ only on some arcs of the circles, described by a predicate `O` on the
parameter points.  Let `X` be a marked shadow of `γ`.  If no vertex of either system has one
parameter on the arcs and the other off them, and the curves agree near the vertices off the
arcs, then `γ'` has a marked shadow with the marks of `X` at the parameter points off the arcs.

* `Diagram.MarkedDiagram.exists_isAhead_of_off`: the marks of two marked diagrams can be
  combined, those of the first off the arcs and those of the second on the arcs.
* `Diagram.MarkedDiagram.IsMarkedShadow.exists_of_off`: the statement.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Diagram.MarkedDiagram

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n : ℕ}
  {o : Manifold.Orientation I M} {p : M → F} {sec : F → M}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] in
/-- **Combining the marks of two diagrams.**  Let the marked diagrams `X` and `Y₀` have the same
curves at the parameter points which do not satisfy the periodic predicate `O`, and let no
vertex of `X` have one parameter point which satisfies `O` and one which does not.  Then there
is a marked diagram with the curves of `Y₀`, the marks of `Y₀` at the parameter points which
satisfy `O`, and the marks of `X` at the others. -/
theorem exists_isAhead_of_off (X Y₀ : MarkedDiagram J F n) {O : Fin n → ℝ → Prop}
    (hOper : ∀ l u, O l (u + 2 * Real.pi) ↔ O l u) (hoff : ∀ l u, ¬ O l u → Y₀ l u = X l u)
    (hO : ∀ l m u v, X l u = X m v → ¬ SameParam l m u v → (O l u ↔ O m v)) :
    ∃ Y : MarkedDiagram J F n, (∀ l u, Y l u = Y₀ l u) ∧
      (∀ l u, ¬ O l u → (Y.IsAhead l u ↔ X.IsAhead l u)) ∧
      ∀ l u, O l u → (Y.IsAhead l u ↔ Y₀.IsAhead l u) := by
  refine ⟨{ Y₀ with
      IsAhead := fun l u => (O l u ∧ Y₀.IsAhead l u) ∨ (¬ O l u ∧ X.IsAhead l u)
      isAhead_periodic' := fun l u => ?_
      isAhead_crossing' := fun l u h => ?_ }, fun l u => rfl, fun l u hu => ?_, fun l u hu => ?_⟩
  · simp only [hOper, Y₀.isAhead_periodic', X.isAhead_periodic']
  · rcases h with ⟨-, h⟩ | ⟨hu, h⟩
    · exact Y₀.isAhead_crossing' l u h
    · obtain ⟨m, v, hXe, hne⟩ := X.isAhead_crossing' l u h
      have hv : ¬ O m v := fun h' => hu ((hO l m u v hXe hne).2 h')
      refine ⟨m, v, ?_, hne⟩
      have h1 := hoff l u hu
      have h2 := hoff m v hv
      show Y₀ l u = Y₀ m v
      rw [h1, h2]
      exact hXe
  · show ((O l u ∧ Y₀.IsAhead l u) ∨ (¬ O l u ∧ X.IsAhead l u)) ↔ X.IsAhead l u
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h hu
      · exact h
    · exact fun h => Or.inr ⟨hu, h⟩
  · show ((O l u ∧ Y₀.IsAhead l u) ∨ (¬ O l u ∧ X.IsAhead l u)) ↔ Y₀.IsAhead l u
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact h
      · exact absurd hu h
    · exact fun h => Or.inl ⟨hu, h⟩

/-- **The marks off the arcs of a change are kept.**  Let `γ` and `γ'` be core systems of period
`2π` which agree at the parameter points that do not satisfy the periodic predicate `O`, and
near those of them which are parameter points of vertices of the shadows of `γ`; let no vertex
of the shadows of `γ`, and none of the shadows of `γ'`, have one parameter point which satisfies
`O` and one which does not; and let the shadows of `γ'` be regular.  Then for every marked
shadow `X` of `γ` there is a marked shadow of `γ'` with the marks of `X` at the parameter points
which do not satisfy `O`. -/
theorem IsMarkedShadow.exists_of_off (hE' : Module.finrank ℝ E' = 2) (hp : IsFibred o p)
    (hps : IsSectioned I J p sec) {γ γ' : Fin n → ℝ → M}
    (hγ : IsCoreSystem I fun i s => γ i (2 * Real.pi * s))
    (hγ' : IsCoreSystem I fun i s => γ' i (2 * Real.pi * s))
    (hreg' : IsRegularOver o p (fun i s => γ' i (2 * Real.pi * s)) univ)
    {X : MarkedDiagram J F n} (hX : X.IsMarkedShadow o p γ) {O : Fin n → ℝ → Prop}
    (hOper : ∀ l u, O l (u + 2 * Real.pi) ↔ O l u) (hoff : ∀ l u, ¬ O l u → γ' l u = γ l u)
    (hnear : ∀ l m u v, p (γ l u) = p (γ m v) → ¬ SameParam l m u v → ¬ O l u →
      γ' l =ᶠ[𝓝 u] γ l)
    (hO : ∀ l m u v, p (γ l u) = p (γ m v) → ¬ SameParam l m u v → (O l u ↔ O m v))
    (hO' : ∀ l m u v, p (γ' l u) = p (γ' m v) → ¬ SameParam l m u v → (O l u ↔ O m v)) :
    ∃ Y : MarkedDiagram J F n, Y.IsMarkedShadow o p γ' ∧
      ∀ l u, ¬ O l u → (Y.IsAhead l u ↔ X.IsAhead l u) := by
  have := X.isManifold
  have := X.t2Space
  obtain ⟨Y₀, hY₀⟩ := hreg'.exists_isMarkedShadow hE' hp hps hγ'
  obtain ⟨Y, hYc, hYoff, hYon⟩ := exists_isAhead_of_off X Y₀ hOper
    (fun l u h => by rw [← hY₀.1, ← hX.1, hoff l u h])
    (fun l m u v h hne => hO l m u v (by rw [hX.1, hX.1]; exact h) hne)
  refine ⟨Y, isMarkedShadow_of_isAhead_iff hps (fun i s => by rw [hYc, hY₀.1])
    fun e ψ hψ i j s t hst hne hsrc => ?_, hYoff⟩
  have hst₀ : Y₀ i s = Y₀ j t := by
    rw [← hYc, ← hYc]
    exact hst
  have hpp' : p (γ' i s) = p (γ' j t) := by
    rw [hY₀.1, hY₀.1]
    exact hst₀
  have e1 : ∀ k, (fun u => e (Y k u)) = fun u => e (Y₀ k u) := fun k =>
    funext fun u => by rw [hYc]
  by_cases hOi : O i s
  · have hOj : O j t := (hO' i j s t hpp' hne).1 hOi
    rw [hYon i s hOi, hYon j t hOj, e1, e1]
    exact hY₀.isAhead_iff_isAhead_iff hγ' hψ hst₀ hne (by rw [← hYc]; exact hsrc)
  · have hOj : ¬ O j t := fun h => hOi ((hO' i j s t hpp' hne).2 h)
    rw [hYoff i s hOi, hYoff j t hOj]
    have hpp : p (γ i s) = p (γ j t) := by
      rw [← hoff i s hOi, ← hoff j t hOj]
      exact hpp'
    have hXst : X i s = X j t := by
      rw [← hX.1, ← hX.1]
      exact hpp
    have hXsrc : X i s ∈ e.source := by
      rw [← hX.1, ← hoff i s hOi, hY₀.1, ← hYc]
      exact hsrc
    rw [hX.isAhead_iff_isAhead_iff hγ hψ hXst hne hXsrc, hoff i s hOi, hoff j t hOj]
    have d1 : deriv (fun u => e (Y i u)) s = deriv (fun u => e (X i u)) s := by
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [hnear i j s t hpp hne hOi] with u hu
      rw [hYc, ← hY₀.1, hu, hX.1]
    have d2 : deriv (fun u => e (Y j u)) t = deriv (fun u => e (X j u)) t := by
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [hnear j i t s hpp.symm (fun h => hne h.symm) hOj] with u hu
      rw [hYc, ← hY₀.1, hu, hX.1]
    rw [d1, d2]

end Diagram.MarkedDiagram
