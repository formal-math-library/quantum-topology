/-
How near the points of a complex of flags are to a subcomplex.
-/
import Canon.Lemmas.Links5.Proofs.FlagSpace

/-!
# Nearness to a subcomplex

A subcomplex of a cell complex contains the first cells of a flag up to some dimension. Their part
in a point, `Links5.nearness`, is a continuous function: it is one on the subcomplex and zero at the
points whose cells do not meet it, and its level `1 / 2` is the boundary of a neighbourhood of the
subcomplex.

## Main definitions

* `Links5.IsLevel`: numbers of cells in a subcomplex.
* `Links5.nearness`: the nearness to a subcomplex.

## Main results

* `Links5.nearness_max`: the nearness to a union.
-/

open Set Topology

namespace Links5

variable {X : Type*} {n : ℕ} {s : Fin (n + 1) → Equiv.Perm X} {l l' : X → ℕ}

/-- The cells of a flag `x` of dimensions less than `l x` belong to one subcomplex. -/
def IsLevel (s : Fin (n + 1) → Equiv.Perm X) (l : X → ℕ) : Prop :=
  ∀ i j x, j ≠ i → (j.1 < l (s i x) ↔ j.1 < l x)

/-- The part of a point that lies on the first `m` cells of a flag. -/
noncomputable def initialSum (m : ℕ) (z : stdSimplex ℝ (Fin (n + 1))) : ℝ :=
  ∑ j with j.1 < m, z j

/-- The part on more cells is greater. -/
theorem initialSum_mono (z : stdSimplex ℝ (Fin (n + 1))) : Monotone fun m => initialSum m z :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.monotone_filter_right _ fun _ _ hj => hj.trans_le h) fun _ _ _ => z.2.1 _

/-- How near a point is to a subcomplex: one on it, zero outside the flags that meet it. -/
noncomputable def nearness (h : IsLevel s l) : FlagSpace s → ℝ :=
  FlagSpace.lift (F := fun x => initialSum (l x)) fun i x z hz => by
    refine Finset.sum_congr_of_eq_on_inter ?_ ?_ fun _ _ _ => rfl <;> intro j hj hj'
    all_goals
      by_contra hne
      have hji : j ≠ i := fun e => hne (e ▸ hz)
      simp_all [h i j x hji]

/-- The nearness of a point, computed in a flag. -/
theorem nearness_point (h : IsLevel s l) (x : X) (z : stdSimplex ℝ (Fin (n + 1))) :
    nearness h (.point s x z) = initialSum (l x) z := rfl

/-- The part on the first cells is continuous. -/
theorem continuous_initialSum (m : ℕ) : Continuous (initialSum (n := n) m) :=
  continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_subtype_val

/-- The nearness is continuous. -/
theorem continuous_nearness (h : IsLevel s l) : Continuous (nearness h) :=
  FlagSpace.continuous_iff.2 fun x => continuous_initialSum (l x)

/-- The union of two subcomplexes. -/
theorem IsLevel.max (h : IsLevel s l) (h' : IsLevel s l') : IsLevel s fun x => max (l x) (l' x) :=
  fun i j x hj => by simp only [lt_max_iff, h i j x hj, h' i j x hj]

/-- The nearness to a union is the greater one. -/
theorem nearness_max (h : IsLevel s l) (h' : IsLevel s l') (p : FlagSpace s) :
    nearness (h.max h') p = max (nearness h p) (nearness h' p) := by
  obtain ⟨x, z, rfl⟩ := FlagSpace.exists_point p
  exact (initialSum_mono z).map_max

end Links5
