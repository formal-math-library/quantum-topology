/-
Loops pushed off the boundary of a manifold.
-/
import Canon.Lemmas.Knot.SurfaceKnotRank
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Loops off a closed set pushed off the boundary

A loop of a compact manifold that avoids a closed set is homotopic to a conjugate, by a short
track of its base point, of a loop that avoids the closed set and the boundary.

## Main results

* `TopManifold.exists_homotopic_conj_compl_boundary`
-/

open Set Filter Topology
open scoped unitInterval

namespace TopManifold

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]

/-- A loop off a closed set is a conjugate of one off that set and off the boundary. -/
theorem exists_homotopic_conj_compl_boundary [CompactSpace X] (hX : IsTopologicalManifold n X)
    {Z : Set X} (hZ : IsClosed Z) {y : X} (γ : Path y y) (hγ : ∀ t, γ t ∉ Z) :
    ∃ (y' : X) (τ : Path y y') (γ' : Path y' y'), γ.Homotopic (τ.trans (γ'.trans τ.symm)) ∧
      (∀ t, γ' t ∉ boundary n X ∧ γ' t ∉ Z) ∧ (∀ t, τ t ∉ Z) ∧
      (y ∉ boundary n X → ∀ t, τ t ∉ boundary n X) := by
  obtain ⟨G, hG0, hG⟩ := exists_push_off_boundary_at_once hX
  -- short tracks stay off the closed set
  have hopen : IsOpen {p : I × I | G (γ p.1, p.2) ∉ Z} :=
    hZ.isOpen_compl.preimage (G.continuous.comp
      ((γ.continuous.comp continuous_fst).prodMk continuous_snd))
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma
    (isCompact_univ : IsCompact (univ : Set I)) (isCompact_singleton (x := (0 : I))) hopen
    fun p hp => by
      show G (γ p.1, p.2) ∉ Z
      rw [show p.2 = 0 from hp.2, hG0]
      exact hγ p.1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  set a : ℝ := min 1 (ε / 2)
  have ha : 0 < a := lt_min one_pos (half_pos hε)
  let s₀ : I := ⟨a, ha.le, min_le_left _ _⟩
  have hoff : ∀ (t : I) (s : I), (s : ℝ) ≤ a → G (γ t, s) ∉ Z := fun t s hs =>
    huv (show (t, s) ∈ u ×ˢ v from ⟨hu (mem_univ t), hball (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
        show ((0 : I) : ℝ) = 0 from rfl, sub_zero, abs_of_nonneg s.2.1]
      linarith [min_le_right 1 (ε / 2)])⟩)
  let g : C(X, X) := ⟨fun x => G (x, s₀), by fun_prop⟩
  let H : (ContinuousMap.id X).Homotopy g :=
    { toFun := fun p => G (p.2, ⟨p.1 * a, mul_nonneg p.1.2.1 ha.le,
        mul_le_one₀ p.1.2.2 ha.le (min_le_left _ _)⟩)
      continuous_toFun := by fun_prop
      map_zero_left := fun x =>
        (congrArg (fun s => G (x, s)) (Subtype.ext (zero_mul a))).trans (hG0 x)
      map_one_left := fun x => congrArg (fun s => G (x, s)) (Subtype.ext (one_mul a)) }
  refine ⟨g y, H.evalAt y, γ.map g.continuous, ?_, fun t => ⟨fun hb => ?_, hoff _ s₀ le_rfl⟩,
    fun t => ?_, fun hy t hb => ?_⟩
  · refine Path.Homotopic.Quotient.eq.1 ?_
    have key : Path.Homotopic.Quotient.mk ((γ.map (ContinuousMap.id X).continuous).trans
        (H.evalAt y)) = Path.Homotopic.Quotient.mk ((H.evalAt y).trans (γ.map g.continuous)) :=
      Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt H γ)
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at key
    have key' := congrArg (fun q => q.trans (Path.Homotopic.Quotient.mk (H.evalAt y)).symm) key
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl] at key'
    exact key'.trans ((Path.Homotopic.Quotient.mk_trans _ _).trans (congrArg _
      ((Path.Homotopic.Quotient.mk_trans _ _).trans (congrArg _
        (Path.Homotopic.Quotient.mk_symm _))))).symm
  · exact absurd (Subtype.ext_iff.1 (hG _ _ hb).2) ha.ne'
  · show G (y, _) ∉ Z
    exact γ.source ▸ hoff 0 _ (show (t : ℝ) * a ≤ a from mul_le_of_le_one_left ha.le t.2.2)
  · exact hy (hG _ _ hb).1

end TopManifold
