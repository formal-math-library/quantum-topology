/-
Maps of bifolds that keep the orientation.
-/
import Canon.Lemmas.WebFoams.Iso
import Canon.Lemmas.WebFoams.Stack.Lifts

/-!
# Oriented maps of bifolds

A map of bifolds keeps the orientation if it lifts to such maps of the charts.  For oriented bifolds
one pair of charts at each point is enough.

## Main definitions

* `WebFoams.HasOrientedLift`: lifts to two charts.
* `WebFoams.IsOrientedMapOn`: maps of bifolds that keep the orientation.

## Main results

* `WebFoams.isOrientedMapOn_of_exists`: one pair of charts at each point is enough.
* `WebFoams.IsOrientedMapOn.comp`: composites.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis

noncomputable section

namespace WebFoams

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S S' S'' : Set M} {A : BifoldAtlas n I M S} {A' : BifoldAtlas n I M S'}
  {A'' : BifoldAtlas n I M S''} {U V : Set M} {h k : M → M}

/-- Near `x` the map `h` lifts to a smooth map of the charts `i` and `j` which carries `x` to `y`
and keeps the orientation there. -/
def HasOrientedLift (A : BifoldAtlas n I M S) (A' : BifoldAtlas n I M S') (h : M → M)
    (i : A.Index) (j : A'.Index) (x y : Coord n) : Prop :=
  ∃ (V : Set (Coord n)) (ψ : Coord n → Coord n), IsOpen V ∧ x ∈ V ∧ V ⊆ A.domain i ∧ ψ x = y ∧
    MapsTo ψ V (A'.domain j) ∧ ContDiffOn ℝ ∞ ψ V ∧
      (∀ r ∈ V, A'.chart j (ψ r) = h (A.chart i r)) ∧ 0 < (jacobian ψ x).det

/-- Lifts may be composed. -/
theorem HasOrientedLift.comp {i : A.Index} {j : A'.Index} {l : A''.Index} {x y z : Coord n}
    (hk : HasOrientedLift A' A'' k j l y z) (hh : HasOrientedLift A A' h i j x y) :
    HasOrientedLift A A'' (k ∘ h) i l x z := by
  obtain ⟨W, ψ, hW, hxW, hWi, rfl, hψW, hψ, hψc, hψd⟩ := hh
  obtain ⟨W', χ, hW', hyW', -, rfl, hχW', hχ, hχc, hχd⟩ := hk
  have hm : MapsTo ψ (W ∩ ψ ⁻¹' W') W' := fun r hr => hr.2
  refine ⟨W ∩ ψ ⁻¹' W', χ ∘ ψ, hψ.continuousOn.isOpen_inter_preimage hW hW', ⟨hxW, hyW'⟩,
    fun r hr => hWi hr.1, rfl, hχW'.comp hm, hχ.comp (hψ.mono inter_subset_left) hm,
    fun r hr => (hχc _ hr.2).trans (congrArg k (hψc r hr.1)), ?_⟩
  rw [jacobian_comp ((hχ.contDiffAt (hW'.mem_nhds hyW')).differentiableAt (by simp))
    ((hψ.contDiffAt (hW.mem_nhds hxW)).differentiableAt (by simp)), Matrix.det_mul]
  exact mul_pos hχd hψd

/-- Over the set `U` the map `h` is a map of the two bifolds that keeps the orientation of the
charts. -/
def IsOrientedMapOn (A : BifoldAtlas n I M S) (A' : BifoldAtlas n I M S') (U : Set M) (h : M → M) :
    Prop :=
  ∀ i j, ∀ x ∈ A.domain i, ∀ y ∈ A'.domain j, A.chart i x ∈ U → h (A.chart i x) = A'.chart j y →
    HasOrientedLift A A' h i j x y

/-- An oriented map is a map of bifolds. -/
theorem IsOrientedMapOn.isBifoldMapOn (hh : IsOrientedMapOn A A' U h) : IsBifoldMapOn A A' U h := by
  intro i j x hx y hy hp e
  obtain ⟨V, ψ, hV, hxV, hVi, hψx, hm, hψ, hc, -⟩ := hh i j x hx y hy hp e
  exact ⟨V, ψ, hV, hxV, hVi, hψx, hm, hψ, hc⟩

/-- An oriented map over a set is one over each smaller set. -/
theorem IsOrientedMapOn.mono (hh : IsOrientedMapOn A A' V h) (hU : U ⊆ V) :
    IsOrientedMapOn A A' U h :=
  fun i j x hx y hy hp => hh i j x hx y hy (hU hp)

/-- The identity of an oriented bifold. -/
theorem isOrientedMapOn_id (hA : A.IsOriented) (U : Set M) : IsOrientedMapOn A A U id := by
  intro i j x hx y hy _ e
  obtain ⟨V, ψ, hV, hxV, hVi, hψx, hm, hψ, hc⟩ := A.exists_lift i j x hx y hy e
  exact ⟨V, ψ, hV, hxV, hVi, hψx, hm, hψ, hc, hA i j V ψ ⟨hV, hVi, hm, hψ, hc⟩ x hxV⟩

/-- Oriented maps may be composed. -/
theorem IsOrientedMapOn.comp (hk : IsOrientedMapOn A' A'' V k) (hh : IsOrientedMapOn A A' U h)
    (hU : MapsTo h U V) : IsOrientedMapOn A A'' U (k ∘ h) := by
  intro i l x hx z hz hp hxz
  obtain ⟨j, y, hy, hxy⟩ := A'.exists_chart (h (A.chart i x))
  exact (hk j l y hy z hz (hxy ▸ hU hp) ((congrArg k hxy).trans hxz)).comp
    (hh i j x hx y hy hp hxy.symm)

/-- **A map of oriented bifolds** keeps the orientation if at each point one lift does. -/
theorem isOrientedMapOn_of_exists (hA : A.IsOriented) (hA' : A'.IsOriented)
    (H : ∀ p ∈ U, ∃ i j, ∃ x ∈ A.domain i, ∃ y ∈ A'.domain j, A.chart i x = p ∧
      A'.chart j y = h p ∧ HasOrientedLift A A' h i j x y) : IsOrientedMapOn A A' U h := by
  intro i j x hx y hy hp e
  obtain ⟨i', j', x', hx', y', hy', ex, ey, hh⟩ := H _ hp
  exact (isOrientedMapOn_id hA' univ j' j y' hy' y hy trivial (ey.trans e)).comp
    (hh.comp (isOrientedMapOn_id hA univ i i' x hx x' hx' trivial ex.symm))

end WebFoams

end
