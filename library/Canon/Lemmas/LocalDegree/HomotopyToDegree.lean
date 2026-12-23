/-
A map which can be deformed to a translation acts on local homology as the translation.
-/
import Canon.Lemmas.SingularHomology.DetectionGenerator
import Canon.Lemmas.SpineCalculus.RelativeHomotopy
import Canon.Lemmas.Topology.LocalDegreeBall

/-!
# From the deformation to the local degree

Let `g` have local degree one at `x` in the sense of `IsOrientationPreservingAt`: near `x` it can be
deformed to the translation `t` which carries `x` to `g x`, through maps which take the value `g x`
only at `x`.  Homotopy invariance and excision show that `g` and `t` induce the same map from the
homology of a pair `(W, W ∖ x)` to that of `(E, E ∖ g x)`, for every open neighbourhood `W` of `x`
on which `g` is continuous and takes the value `g x` only at `x`.  Such neighbourhoods exist.

## Main results

* `ComparisonTheorems.LocalDegree.exists_isOpen_of_isOrientationPreservingAt`: the neighbourhood.
* `ComparisonTheorems.LocalDegree.map_eq_of_isOrientationPreservingAt`: the action on local homology, in
  every degree and for all coefficients.
-/

open AlgebraicTopology CategoryTheory Metric Set

universe u v

namespace ComparisonTheorems.LocalDegree

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {g : E → E}

/-- A map of local degree one at `x` is continuous on some open neighbourhood of `x` and takes its
value at `x` there only at `x`. -/
theorem exists_isOpen_of_isOrientationPreservingAt {x : E} (hg : IsOrientationPreservingAt g x) :
    ∃ W : Set E, IsOpen W ∧ x ∈ W ∧ ContinuousOn g W ∧ ∀ y ∈ W, g y = g x → y = x := by
  obtain ⟨ε, hε, K, hK, hK01, hK0⟩ := hg.exists_ball_homotopy
  have h : ∀ y ∈ ball x ε, K (0, y) + g x = g y := fun y hy => by
    rw [(hK01 y hy).1, sub_add_cancel]
  refine ⟨ball x ε, isOpen_ball, mem_ball_self hε, ContinuousOn.congr (f := fun y => K (0, y) + g x)
    ((hK.comp (by fun_prop) fun y hy => ⟨left_mem_Icc.2 zero_le_one, hy⟩).add continuousOn_const)
    fun y hy => (h y hy).symm, fun y hy hyx => ?_⟩
  exact (hK0 0 (left_mem_Icc.2 zero_le_one) y hy).1 (by rw [(hK01 y hy).1, hyx, sub_self])

/-- **The easy direction.**  Let `g` have local degree one at the point `x` of an open set `W` on
which `g` is continuous and takes the value `g x` only at `x`.  Then `g` and the translation by
`g x - x` induce the same map from the homology of the pair `(W, W ∖ x)` to that of the pair
`(E, E ∖ g x)`. -/
theorem map_eq_of_isOrientationPreservingAt (R : Type v) [CommRing R] {W : Set E} (hW : IsOpen W)
    {x : W} (hg : IsOrientationPreservingAt g x) {f t : C(W, E)} (hfg : ∀ y, f y = g y)
    (ht : ∀ y : W, t y = y + (g x - x)) (hf : MapsTo f {x}ᶜ {g x}ᶜ) (htx : MapsTo t {x}ᶜ {g x}ᶜ)
    (n : ℕ) :
    relativeHomology.map R f (subset_univ {x}ᶜ) (subset_univ {g x}ᶜ) (mapsTo_univ _ _) hf n =
      relativeHomology.map R t (subset_univ {x}ᶜ) (subset_univ {g x}ᶜ) (mapsTo_univ _ _) htx n := by
  obtain ⟨ε, hε, K, hK, hK01, hK0⟩ := hg.exists_ball_homotopy
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hW x x.2
  -- a ball inside `W` on which the deformation is defined
  let B : Set W := Subtype.val ⁻¹' ball (x : E) (min ε r)
  have hB : ∀ y : B, ((y : W) : E) ∈ ball (x : E) ε := fun y =>
    ball_subset_ball (min_le_left _ _) y.2
  let i : C(B, W) := ⟨Subtype.val, continuous_subtype_val⟩
  let p : B := ⟨x, mem_ball_self (lt_min hε hr)⟩
  have hi : MapsTo i {p}ᶜ {x}ᶜ := fun y hy h => hy (Subtype.ext h)
  have := relativeHomology.isIso_map_of_isOpenEmbedding R i
    (isOpen_ball.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal
    (isClosed_singleton (x := x)) (singleton_subset_iff.2 ⟨p, rfl⟩)
    (show ({p}ᶜ : Set B) = (i ⁻¹' {x})ᶜ from
      compl_inj_iff.2 (ext fun y => ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩)) hi n
  rw [← cancel_epi (relativeHomology.map R i (subset_univ {p}ᶜ) (subset_univ {x}ᶜ)
    (mapsTo_univ _ _) hi n), ← relativeHomology.map_comp, ← relativeHomology.map_comp]
  let H : C(B × unitInterval, E) := ⟨fun z => K (z.2, z.1) + g x,
    (hK.comp_continuous (by fun_prop) fun z => ⟨z.2.2, hB z.1⟩).add continuous_const⟩
  refine SpineCalculus.relativeHomology_map_eq_of_homotopy R (f := f.comp i) (g := t.comp i)
    (B := {p}ᶜ) (B' := {g x}ᶜ) _ _ H (fun y => ?_) (fun y => ?_) (fun y hy s h => ?_) n
  · show K (0, y) + g x = f y
    rw [(hK01 y (hB y)).1, hfg, sub_add_cancel]
  · show K (1, y) + g x = t y
    rw [(hK01 y (hB y)).2, ht]
    abel
  · exact hy (Subtype.ext (Subtype.ext ((hK0 s s.2 y (hB y)).1 (add_eq_right.1 h))))

end ComparisonTheorems.LocalDegree
