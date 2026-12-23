import Canon.PL.Orientable
import Canon.Lemmas.PL.AffineGerm
import Mathlib.Analysis.Convex.Side
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Orientations of the simplices of an orientable piecewise-linear manifold

In a combinatorial manifold an orientation is a choice of orientation of each simplex of top
dimension such that two simplices with a common facet induce opposite orientations on it.  This
file derives such a choice from the atlas form of orientability, `PL.IsOrientableB`.

A simplex of a piecewise-linear manifold modelled on `I : H → E` is given in a chart by
`dim E + 1` affinely independent points of `E` whose convex hull lies in the image of the chart.
An orientation of the simplex is an ordering of its vertices up to even permutations.

## Main definitions

* `PL.simplexFrame v`: the edges of an ordered simplex at its first vertex.
* `PL.IsSimplexOrientation I M o`: the signs `o e v` of the ordered simplices `v` of the charts
  `e` are an orientation of the simplices of `M`: they change by the sign of the permutation
  when the vertices are permuted, they do not depend on the chart, and two simplices of a chart
  with a common facet and on opposite sides of it get opposite signs on orderings that begin with
  the common facet.
* `PL.simplexSign I σ e v`: the sign of an ordered simplex from signs `σ` of the charts.

## Main statements

* `PL.det_simplexFrame_comp_perm`: the determinant of the frame is alternating in the vertices.
* `PL.sOppSide_last_iff_det_simplexFrame_mul_neg`: two simplices with a common facet lie on
  opposite sides of it exactly when their frames have determinants of opposite signs.
* `PL.IsOrientableB.exists_isSimplexOrientation`: an orientable piecewise-linear manifold has an
  orientation of its simplices.
-/

open Set Filter Topology Module
open scoped Manifold

namespace PL

section Frame

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}

/-- The frame of an ordered simplex: the edges from its first vertex to the other vertices. -/
def simplexFrame (v : Fin (n + 1) → E) : Fin n → E := fun i => v i.succ - v 0

omit [Module ℝ E] in
/-- Exchanging two vertices other than the first exchanges two vectors of the frame. -/
theorem simplexFrame_comp_swap_succ (v : Fin (n + 1) → E) (i j : Fin n) :
    simplexFrame (v ∘ Equiv.swap i.succ j.succ) = simplexFrame v ∘ Equiv.swap i j := by
  funext k
  simp only [simplexFrame, Function.comp_apply]
  rw [← (Fin.succ_injective n).map_swap,
    Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm]

/-- Exchanging the first vertex of an ordered simplex with another one changes the sign of the
determinant of its frame. -/
theorem det_simplexFrame_comp_swap_zero (b : Basis (Fin n) ℝ E) (v : Fin (n + 1) → E)
    (k : Fin n) :
    b.det (simplexFrame (v ∘ Equiv.swap 0 k.succ)) = -b.det (simplexFrame v) := by
  have hG : ∀ i, simplexFrame (v ∘ Equiv.swap 0 k.succ) i =
      Function.update (simplexFrame v) k (-simplexFrame v k) i +
        (if i = k then (0 : ℝ) else 1) •
          Function.update (simplexFrame v) k (-simplexFrame v k) k := by
    intro i
    by_cases hik : i = k
    · subst hik
      simp [simplexFrame]
    · have h1 : (Equiv.swap (0 : Fin (n + 1)) k.succ) i.succ = i.succ :=
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i) fun h => hik (Fin.succ_injective n h)
      simp [simplexFrame, hik, h1]
  have h2 : b.det (simplexFrame (v ∘ Equiv.swap 0 k.succ)) =
      b.det (Function.update (simplexFrame v) k (-simplexFrame v k)) := by
    rw [Basis.det_apply, Basis.det_apply, ← Matrix.det_transpose,
      ← Matrix.det_transpose (b.toMatrix (Function.update (simplexFrame v) k _))]
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const (fun i => if i = k then (0 : ℝ) else 1) k
      (if_pos rfl) fun i j => ?_
    simp only [Matrix.transpose_apply, Basis.toMatrix_apply]
    rw [hG i]
    by_cases hik : i = k <;> simp [hik]
  rw [h2, AlternatingMap.map_update_neg, Function.update_eq_self]

/-- Exchanging two vertices of an ordered simplex changes the sign of the determinant of its
frame. -/
theorem det_simplexFrame_comp_swap (b : Basis (Fin n) ℝ E) (v : Fin (n + 1) → E)
    {x y : Fin (n + 1)} (hxy : x ≠ y) :
    b.det (simplexFrame (v ∘ Equiv.swap x y)) = -b.det (simplexFrame v) := by
  rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨i, rfl⟩
  · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hxy.symm
    exact det_simplexFrame_comp_swap_zero b v j
  · rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨j, rfl⟩
    · rw [Equiv.swap_comm]
      exact det_simplexFrame_comp_swap_zero b v i
    · rw [simplexFrame_comp_swap_succ]
      exact AlternatingMap.map_swap _ _ fun h => hxy (congrArg Fin.succ h)

/-- The determinant of the frame of an ordered simplex is alternating in its vertices. -/
theorem det_simplexFrame_comp_perm (b : Basis (Fin n) ℝ E) (v : Fin (n + 1) → E)
    (π : Equiv.Perm (Fin (n + 1))) :
    b.det (simplexFrame (v ∘ π)) = Equiv.Perm.sign π • b.det (simplexFrame v) := by
  induction π using Equiv.Perm.swap_induction_on generalizing v with
  | one => simp
  | swap_mul f x y hxy ih =>
    have h : v ∘ ⇑(Equiv.swap x y * f) = (v ∘ Equiv.swap x y) ∘ f := rfl
    rw [h, ih, det_simplexFrame_comp_swap b v hxy, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy]
    simp

/-- The frame of the image of an ordered simplex under an affine map is the image of the frame
under the linear part. -/
theorem simplexFrame_map (T : E →ᵃ[ℝ] E) (v : Fin (n + 1) → E) :
    simplexFrame (T ∘ v) = T.linear ∘ simplexFrame v := by
  funext i
  simp only [simplexFrame, Function.comp_apply]
  rw [← vsub_eq_sub, ← vsub_eq_sub, AffineMap.linearMap_vsub]

/-- An affine map multiplies the determinant of the frame of an ordered simplex by the
determinant of its linear part. -/
theorem det_simplexFrame_map (b : Basis (Fin n) ℝ E) (T : E →ᵃ[ℝ] E) (v : Fin (n + 1) → E) :
    b.det (simplexFrame (T ∘ v)) = LinearMap.det T.linear * b.det (simplexFrame v) := by
  rw [simplexFrame_map, Basis.det_comp]

/-- The frame of an ordered simplex is linearly independent exactly when the vertices are
affinely independent. -/
theorem linearIndependent_simplexFrame_iff (v : Fin (n + 1) → E) :
    LinearIndependent ℝ (simplexFrame v) ↔ AffineIndependent ℝ v := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ v 0,
    ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin (n + 1)))]
  rfl

/-- The determinant of the frame of an ordered simplex with as many edges at a vertex as the
dimension is not zero exactly when the vertices are affinely independent. -/
theorem det_simplexFrame_ne_zero_iff (b : Basis (Fin n) ℝ E) (v : Fin (n + 1) → E) :
    b.det (simplexFrame v) ≠ 0 ↔ AffineIndependent ℝ v := by
  have : Module.Finite ℝ E := Module.Finite.of_basis b
  rw [← linearIndependent_simplexFrame_iff, ← isUnit_iff_ne_zero, ← b.is_basis_iff_det]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  exact h.span_eq_top_of_card_eq_finrank' (by rw [finrank_eq_card_basis b])

omit [Module ℝ E] in
/-- The frame of an ordered simplex after its last vertex is replaced. -/
theorem simplexFrame_update_last (v : Fin (n + 2) → E) (q : E) :
    simplexFrame (Function.update v (Fin.last (n + 1)) q) =
      Function.update (simplexFrame v) (Fin.last n) (q - v 0) := by
  funext i
  have h0 : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := (Fin.last_pos).ne
  by_cases hi : i = Fin.last n
  · rw [hi, Function.update_self, simplexFrame, Fin.succ_last, Function.update_self,
      Function.update_of_ne h0]
  · have hi' : i.succ ≠ Fin.last (n + 1) := fun h => hi (Fin.succ_eq_last_succ.1 h)
    rw [Function.update_of_ne hi, simplexFrame, Function.update_of_ne hi',
      Function.update_of_ne h0, simplexFrame]

/-- The determinant of the frame of an ordered simplex is an affine function of the last
vertex. -/
theorem det_simplexFrame_update_last_lineMap (b : Basis (Fin (n + 1)) ℝ E) (v : Fin (n + 2) → E)
    (a c : E) (t : ℝ) :
    b.det (simplexFrame (Function.update v (Fin.last (n + 1)) (AffineMap.lineMap a c t))) =
      (1 - t) * b.det (simplexFrame (Function.update v (Fin.last (n + 1)) a)) +
        t * b.det (simplexFrame (Function.update v (Fin.last (n + 1)) c)) := by
  have hline : AffineMap.lineMap a c t - v 0 = (1 - t) • (a - v 0) + t • (c - v 0) := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    module
  rw [simplexFrame_update_last, simplexFrame_update_last, simplexFrame_update_last, hline,
    AlternatingMap.map_update_add, AlternatingMap.map_update_smul,
    AlternatingMap.map_update_smul, smul_eq_mul, smul_eq_mul]

/-- Replacing a vertex of an affinely independent family by a point outside the affine span of
the other vertices gives an affinely independent family. -/
theorem affineIndependent_update_of_notMem {ι : Type*} [DecidableEq ι] {v : ι → E}
    (hv : AffineIndependent ℝ v) (i : ι) {z : E}
    (hz : z ∉ affineSpan ℝ (v '' {x | x ≠ i})) :
    AffineIndependent ℝ (Function.update v i z) := by
  have himg : Function.update v i z '' {x | x ≠ i} = v '' {x | x ≠ i} :=
    image_congr fun x hx => Function.update_of_ne hx _ _
  refine AffineIndependent.affineIndependent_of_notMem_span (i := i) ?_ ?_
  · have h : (fun x : {y // y ≠ i} => Function.update v i z x) = fun x : {y // y ≠ i} => v x :=
      funext fun x => Function.update_of_ne x.2 _ _
    rw [h]
    exact hv.comp_embedding (Function.Embedding.subtype _)
  · rw [Function.update_self, himg]
    exact hz

omit [AddCommGroup E] [Module ℝ E] in
/-- The vertices of an ordered simplex other than the last one are the vertices of its first
facet. -/
theorem image_ne_last (v : Fin (n + 1) → E) :
    v '' {x | x ≠ Fin.last n} = range fun i : Fin n => v i.castSucc := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hx
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j.castSucc, Fin.castSucc_ne_last j, rfl⟩

/-- The determinant of the frame vanishes when the last vertex is replaced by a point of the
affine span of the first facet, and only then if the simplex is not degenerate. -/
theorem det_simplexFrame_update_last_eq_zero_iff (b : Basis (Fin (n + 1)) ℝ E)
    {v : Fin (n + 2) → E} (hv : AffineIndependent ℝ v) (q : E) :
    b.det (simplexFrame (Function.update v (Fin.last (n + 1)) q)) = 0 ↔
      q ∈ affineSpan ℝ (range fun i : Fin (n + 1) => v i.castSucc) := by
  constructor
  · intro h
    by_contra hq
    rw [← image_ne_last] at hq
    exact (det_simplexFrame_ne_zero_iff b _).2 (affineIndependent_update_of_notMem hv _ hq) h
  · intro hq
    rw [simplexFrame_update_last]
    refine AlternatingMap.map_linearDependent _ _ fun hLI => ?_
    have hnot := hLI.notMem_span_image (s := {i | i ≠ Fin.last n}) (x := Fin.last n) (by simp)
    rw [Function.update_self] at hnot
    refine hnot ?_
    have hmem : q -ᵥ v (Fin.castSucc 0) ∈
        (affineSpan ℝ (range fun i : Fin (n + 1) => v i.castSucc)).direction :=
      AffineSubspace.vsub_mem_direction hq (subset_affineSpan ℝ _ ⟨0, rfl⟩)
    rw [direction_affineSpan,
      vectorSpan_range_eq_span_range_vsub_right ℝ (fun i : Fin (n + 1) => v i.castSucc) 0]
      at hmem
    refine Submodule.span_le.2 ?_ hmem
    rintro _ ⟨i, rfl⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp
    · refine Submodule.subset_span ⟨j.castSucc, Fin.castSucc_ne_last j, ?_⟩
      rw [Function.update_of_ne (Fin.castSucc_ne_last j), simplexFrame, Fin.succ_castSucc]
      rfl

/-- Two ordered simplices with the same first `n` vertices, both not degenerate, have their last
vertices strictly on opposite sides of the common facet if and only if the determinants of their
frames have opposite signs. -/
theorem sOppSide_last_iff_det_simplexFrame_mul_neg (b : Basis (Fin n) ℝ E)
    {v w : Fin (n + 1) → E} (hv : AffineIndependent ℝ v) (hw : AffineIndependent ℝ w)
    (hvw : ∀ i : Fin n, v i.castSucc = w i.castSucc) :
    (affineSpan ℝ (range fun i : Fin n => v i.castSucc)).SOppSide (v (Fin.last n))
        (w (Fin.last n)) ↔
      b.det (simplexFrame v) * b.det (simplexFrame w) < 0 := by
  cases n with
  | zero =>
    have hD : simplexFrame v = simplexFrame w := Subsingleton.elim _ _
    constructor
    · intro h
      obtain ⟨p, hp, -⟩ := AffineSubspace.wOppSide_iff_exists_wbtw.1 h.wOppSide
      rw [range_eq_empty, AffineSubspace.span_empty] at hp
      exact absurd hp (AffineSubspace.notMem_bot ℝ E p)
    · intro h
      rw [hD] at h
      exact absurd h (not_lt.2 (mul_self_nonneg _))
  | succ m =>
    have hv' : Function.update v (Fin.last (m + 1)) (v (Fin.last (m + 1))) = v :=
      Function.update_eq_self _ _
    have hw' : Function.update v (Fin.last (m + 1)) (w (Fin.last (m + 1))) = w := by
      funext i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · rw [Function.update_of_ne (Fin.castSucc_ne_last j), hvw]
      · rw [Function.update_self]
    have hDv := (det_simplexFrame_ne_zero_iff b v).2 hv
    have hDw := (det_simplexFrame_ne_zero_iff b w).2 hw
    have hline := det_simplexFrame_update_last_lineMap b v (v (Fin.last (m + 1)))
      (w (Fin.last (m + 1)))
    rw [hv', hw'] at hline
    constructor
    · intro h
      obtain ⟨p, hp, t, ⟨ht0, ht1⟩, rfl⟩ := AffineSubspace.wOppSide_iff_exists_wbtw.1 h.wOppSide
      have hzero := (det_simplexFrame_update_last_eq_zero_iff b hv _).2 hp
      rw [hline] at hzero
      have ht0' : t ≠ 0 := by
        rintro rfl
        simp at hzero
        exact hDv hzero
      have ht1' : t ≠ 1 := by
        rintro rfl
        simp at hzero
        exact hDw hzero
      have ht0'' : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
      have ht1'' : 0 < 1 - t := sub_pos.2 (lt_of_le_of_ne ht1 ht1')
      have hprod : (1 - t) * (b.det (simplexFrame v) * b.det (simplexFrame w)) =
          -(t * b.det (simplexFrame w) ^ 2) := by
        linear_combination b.det (simplexFrame w) * hzero
      refine neg_of_mul_neg_right ?_ ht1''.le
      rw [hprod, neg_lt_zero]
      exact mul_pos ht0'' (by positivity)
    · intro h
      have hne : b.det (simplexFrame v) - b.det (simplexFrame w) ≠ 0 := by
        intro h0
        rw [sub_eq_zero.1 h0] at h
        exact absurd h (not_lt.2 (mul_self_nonneg _))
      have hzero :=
        hline (b.det (simplexFrame v) / (b.det (simplexFrame v) - b.det (simplexFrame w)))
      have h0 : (1 - b.det (simplexFrame v) / (b.det (simplexFrame v) - b.det (simplexFrame w))) *
          b.det (simplexFrame v) +
          b.det (simplexFrame v) / (b.det (simplexFrame v) - b.det (simplexFrame w)) *
            b.det (simplexFrame w) = 0 := by
        field_simp
        ring
      rw [h0, det_simplexFrame_update_last_eq_zero_iff b hv] at hzero
      have ht : b.det (simplexFrame v) / (b.det (simplexFrame v) - b.det (simplexFrame w)) ∈
          Icc (0 : ℝ) 1 := by
        rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨div_nonneg h1.le (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
        · exact ⟨div_nonneg_of_nonpos h1.le (by linarith),
            (div_le_one_of_neg (by linarith)).2 (by linarith)⟩
      refine ⟨AffineSubspace.wOppSide_iff_exists_wbtw.2 ⟨_, hzero, _, ht, rfl⟩, fun ha => ?_,
        fun hc => ?_⟩
      · have := (det_simplexFrame_update_last_eq_zero_iff b hv _).2 ha
        rw [hv'] at this
        exact hDv this
      · have := (det_simplexFrame_update_last_eq_zero_iff b hv _).2 hc
        rw [hw'] at this
        exact hDw this

/-- Moving the last vertex of an ordered simplex through the first vertex to the other side
multiplies the determinant of the frame by a negative number. -/
theorem det_simplexFrame_update_last_reflect (b : Basis (Fin n) ℝ E) (hn : 0 < n)
    (v : Fin (n + 1) → E) (δ : ℝ) :
    b.det (simplexFrame
      (Function.update v (Fin.last n) (v 0 + δ • (v 0 - v (Fin.last n))))) =
      -δ * b.det (simplexFrame v) := by
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m =>
    have h : v 0 + δ • (v 0 - v (Fin.last (m + 1))) - v 0 =
        (-δ) • simplexFrame v (Fin.last m) := by
      rw [simplexFrame, Fin.succ_last]
      module
    rw [simplexFrame_update_last, h, AlternatingMap.map_update_smul, Function.update_eq_self,
      smul_eq_mul]

end Frame

section Sign

/-- The sign of a real number as a unit of the integers: `1` if it is positive and `-1`
otherwise. -/
noncomputable def unitSign (r : ℝ) : ℤˣ := if 0 < r then 1 else -1

/-- A real number other than zero times its sign is positive. -/
theorem unitSign_mul_self_pos {r : ℝ} (hr : r ≠ 0) : 0 < ((unitSign r : ℤ) : ℝ) * r := by
  unfold unitSign
  split_ifs with h
  · simpa using h
  · simpa using lt_of_le_of_ne (not_lt.1 h) hr

/-- A unit of the integers that makes a real number positive is its sign. -/
theorem unitSign_eq_of_mul_pos {ε : ℤˣ} {r : ℝ} (h : 0 < ((ε : ℤ) : ℝ) * r) : unitSign r = ε :=
  units_eq_of_mul_pos (unitSign_mul_self_pos fun h0 => by simp [h0] at h) h

/-- The sign of a product of two real numbers other than zero. -/
theorem unitSign_mul {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) :
    unitSign (r * s) = unitSign r * unitSign s := by
  refine unitSign_eq_of_mul_pos ?_
  have h := mul_pos (unitSign_mul_self_pos hr) (unitSign_mul_self_pos hs)
  push_cast
  linarith

/-- Two real numbers with negative product have opposite signs. -/
theorem unitSign_eq_neg_of_mul_neg {r s : ℝ} (h : r * s < 0) : unitSign s = -unitSign r := by
  have hr : r ≠ 0 := fun h0 => by simp [h0] at h
  refine unitSign_eq_of_mul_pos ?_
  have h1 := unitSign_mul_self_pos hr
  rcases Int.units_eq_one_or (unitSign r) with h2 | h2 <;> rw [h2] at h1 ⊢ <;> push_cast at h1 ⊢
  · nlinarith
  · nlinarith

/-- The sign of a real number other than zero, multiplied by a unit of the integers. -/
theorem unitSign_units_smul (ε : ℤˣ) {r : ℝ} (hr : r ≠ 0) : unitSign (ε • r) = ε * unitSign r := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [one_smul, one_mul]
  · rw [Units.neg_smul, one_smul, neg_one_mul]
    exact unitSign_eq_neg_of_mul_neg (by nlinarith [sq_pos_of_ne_zero hr])

/-- Two real numbers with positive product have the same sign. -/
theorem unitSign_eq_of_mul_pos' {r s : ℝ} (h : 0 < r * s) : unitSign r = unitSign s := by
  have hs : s ≠ 0 := fun h0 => by simp [h0] at h
  refine unitSign_eq_of_mul_pos ?_
  have h1 := unitSign_mul_self_pos hs
  rcases Int.units_eq_one_or (unitSign s) with h2 | h2 <;> rw [h2] at h1 ⊢ <;> push_cast at h1 ⊢
  · nlinarith
  · nlinarith

end Sign

section Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M]

/-- A point in the interior of the convex hull of a set, if there is one. -/
noncomputable def hullPoint (s : Set E) : E :=
  Classical.epsilon fun p => p ∈ interior (convexHull ℝ s)

/-- The chosen point lies in the interior of the convex hull. -/
theorem hullPoint_mem_interior {s : Set E} (h : (interior (convexHull ℝ s)).Nonempty) :
    hullPoint s ∈ interior (convexHull ℝ s) :=
  Classical.epsilon_spec h

/-- A simplex whose number of vertices is one more than the dimension has interior points. -/
theorem interior_convexHull_range_nonempty [FiniteDimensional ℝ E]
    {v : Fin (finrank ℝ E + 1) → E} (hv : AffineIndependent ℝ v) :
    (interior (convexHull ℝ (range v))).Nonempty := by
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top,
    hv.affineSpan_eq_top_iff_card_eq_finrank_add_one, Fintype.card_fin]

/-- A sign on a chart that is locally constant on the domain of the chart is constant on the
part of the domain that corresponds to a connected set of coordinates. -/
theorem sign_eq_of_mem_of_isPreconnected (I : ModelWithCorners ℝ E H)
    {σ : OpenPartialHomeomorph M H → M → ℤˣ} {e : OpenPartialHomeomorph M H}
    (h1 : ∀ x ∈ e.source, ∀ᶠ y in 𝓝 x, σ e y = σ e x) {K : Set E} (hK : IsPreconnected K)
    (hKe : K ⊆ I '' e.target) {p q : E} (hp : p ∈ K) (hq : q ∈ K) :
    σ e (e.symm (I.symm p)) = σ e (e.symm (I.symm q)) := by
  have hmaps : MapsTo I.symm K e.target := by
    intro p hp
    obtain ⟨y, hy, rfl⟩ := hKe hp
    rwa [I.left_inv]
  have hcont : ContinuousOn (fun p => e.symm (I.symm p)) K :=
    e.symm.continuousOn.comp I.continuous_symm.continuousOn hmaps
  have hS : IsPreconnected ((fun p => e.symm (I.symm p)) '' K) := hK.image _ hcont
  have hSe : (fun p => e.symm (I.symm p)) '' K ⊆ e.source := by
    rintro _ ⟨p, hp, rfl⟩
    exact e.map_target (hmaps hp)
  have : PreconnectedSpace ((fun p => e.symm (I.symm p)) '' K) := Subtype.preconnectedSpace hS
  have hlc : IsLocallyConstant fun u : (fun p => e.symm (I.symm p)) '' K => σ e u := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro u
    exact (continuous_subtype_val.tendsto u).eventually (h1 u (hSe u.2))
  exact hlc.apply_eq_of_preconnectedSpace ⟨_, mem_image_of_mem _ hp⟩ ⟨_, mem_image_of_mem _ hq⟩

variable [FiniteDimensional ℝ E]

/-- The sign of an ordered simplex in the coordinates of a chart, from signs of the charts: the
sign of the chart at a point of the simplex times the sign of the determinant of the frame of
the simplex. -/
noncomputable def simplexSign (I : ModelWithCorners ℝ E H)
    (σ : OpenPartialHomeomorph M H → M → ℤˣ) (e : OpenPartialHomeomorph M H)
    (v : Fin (finrank ℝ E + 1) → E) : ℤˣ :=
  σ e (e.symm (I.symm (hullPoint (range v)))) * unitSign ((finBasis ℝ E).det (simplexFrame v))

/-- An orientation of the simplices of a piecewise-linear manifold `M` modelled on `I : H → E`.
A simplex of `M` is given in a chart `e` of the piecewise-linear structure by its vertices, an
affinely independent family `v` of `dim E + 1` points of `E` whose convex hull lies in the image
of the chart.  An orientation of such a simplex is an ordering of its vertices up to even
permutations, and `o e v = 1` says that the ordering `v` is positive.  The conditions are:

* `o` changes by the sign of the permutation when the vertices are permuted;
* a simplex that is also a simplex of a second chart `e'`, the coordinate change being an affine
  map `T` on it, has the same sign in both charts;
* two simplices of one chart with the same first `dim E` vertices, whose last vertices lie
  strictly on opposite sides of the common facet, have opposite signs: the orientations that
  they induce on the common facet are opposite. -/
def IsSimplexOrientation (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] (o : OpenPartialHomeomorph M H → (Fin (finrank ℝ E + 1) → E) → ℤˣ) :
    Prop :=
  (∀ e ∈ (plGroupoid I).maximalAtlas M, ∀ v : Fin (finrank ℝ E + 1) → E,
    AffineIndependent ℝ v → convexHull ℝ (range v) ⊆ I '' e.target →
    ∀ π : Equiv.Perm (Fin (finrank ℝ E + 1)), o e (v ∘ π) = Equiv.Perm.sign π * o e v) ∧
  (∀ e ∈ (plGroupoid I).maximalAtlas M, ∀ e' ∈ (plGroupoid I).maximalAtlas M,
    ∀ v : Fin (finrank ℝ E + 1) → E,
    AffineIndependent ℝ v → convexHull ℝ (range v) ⊆ I '' e.target →
    ∀ T : E →ᵃ[ℝ] E,
    (∀ p ∈ convexHull ℝ (range v),
      e.symm (I.symm p) ∈ e'.source ∧ I (e' (e.symm (I.symm p))) = T p) →
    o e' (T ∘ v) = o e v) ∧
  ∀ e ∈ (plGroupoid I).maximalAtlas M, ∀ v w : Fin (finrank ℝ E + 1) → E,
    AffineIndependent ℝ v → AffineIndependent ℝ w →
    convexHull ℝ (range v) ⊆ I '' e.target → convexHull ℝ (range w) ⊆ I '' e.target →
    (∀ i : Fin (finrank ℝ E), v i.castSucc = w i.castSucc) →
    (affineSpan ℝ (range fun i : Fin (finrank ℝ E) => v i.castSucc)).SOppSide
      (v (Fin.last (finrank ℝ E))) (w (Fin.last (finrank ℝ E))) →
    o e w = -o e v

variable [ChartedSpace H M]

/-- Signs of the charts that are locally constant and compatible with the coordinate changes
give an orientation of the simplices. -/
theorem isSimplexOrientation_simplexSign {I : ModelWithCorners ℝ E H}
    {σ : OpenPartialHomeomorph M H → M → ℤˣ}
    (h1 : ∀ e ∈ (plGroupoid I).maximalAtlas M, ∀ x ∈ e.source, ∀ᶠ y in 𝓝 x, σ e y = σ e x)
    (h2 : ∀ e ∈ (plGroupoid I).maximalAtlas M, ∀ e' ∈ (plGroupoid I).maximalAtlas M,
      ∀ x ∈ e.source ∩ e'.source,
        IsSignedAffineSelectionAt (σ e x * σ e' x) I (I ∘ (e.symm ≫ₕ e')) (e x)) :
    IsSimplexOrientation I M (simplexSign I σ) := by
  refine ⟨fun e _ v hv _ π => ?_, fun e he e' he' v hv hve T hT => ?_,
    fun e he v w hv hw hve hwe hvw hopp => ?_⟩
  · have hD := (det_simplexFrame_ne_zero_iff (finBasis ℝ E) v).2 hv
    rw [simplexSign, simplexSign, EquivLike.range_comp v π, det_simplexFrame_comp_perm,
      unitSign_units_smul _ hD, mul_left_comm]
  · have hc := hullPoint_mem_interior (interior_convexHull_range_nonempty hv)
    have hc' : hullPoint (range v) ∈ convexHull ℝ (range v) := interior_subset hc
    obtain ⟨q, hq, hqc⟩ := hve hc'
    have hxq : e.symm (I.symm (hullPoint (range v))) = e.symm q := by rw [← hqc, I.left_inv]
    have hx : e.symm (I.symm (hullPoint (range v))) ∈ e.source := by
      rw [hxq]
      exact e.map_target hq
    have hx' := (hT _ hc').1
    have hex : e (e.symm (I.symm (hullPoint (range v)))) = q := by rw [hxq, e.right_inv hq]
    -- near the chosen point the coordinate change is the affine map `T`
    have hev : ∀ᶠ y in 𝓝 q, (I ∘ (e.symm ≫ₕ e')) y = T (I y) := by
      have hopen : IsOpen (I ⁻¹' interior (convexHull ℝ (range v))) :=
        isOpen_interior.preimage I.continuous
      filter_upwards [hopen.mem_nhds (by rw [mem_preimage, hqc]; exact hc)] with y hy
      have h := (hT (I y) (interior_subset hy)).2
      rw [I.left_inv] at h
      exact h
    obtain ⟨u, hu, A, hA, hsel⟩ := h2 e he e' he' _ ⟨hx, hx'⟩
    rw [hex] at hu
    have hdet := hA T (affineMap_mem_of_selection_of_eventually_eq I hu A hsel T hev)
    have hdetne : LinearMap.det T.linear ≠ 0 := fun h0 => by simp [h0] at hdet
    have hD := (det_simplexFrame_ne_zero_iff (finBasis ℝ E) v).2 hv
    have hTv : AffineIndependent ℝ (T ∘ v) := by
      rw [← det_simplexFrame_ne_zero_iff (finBasis ℝ E), det_simplexFrame_map]
      exact mul_ne_zero hdetne hD
    -- the simplex in the second chart
    have himg : convexHull ℝ (range (T ∘ v)) = T '' convexHull ℝ (range v) := by
      rw [range_comp, AffineMap.image_convexHull]
    have hKe : convexHull ℝ (range (T ∘ v)) ⊆ I '' e'.target := by
      rw [himg]
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, e'.map_source (hT p hp).1, (hT p hp).2⟩
    have hback : ∀ p ∈ convexHull ℝ (range v),
        e'.symm (I.symm (T p)) = e.symm (I.symm p) := by
      intro p hp
      rw [← (hT p hp).2, I.left_inv, e'.left_inv (hT p hp).1]
    have hσ : σ e' (e'.symm (I.symm (hullPoint (range (T ∘ v))))) =
        σ e' (e.symm (I.symm (hullPoint (range v)))) := by
      rw [← hback _ hc']
      refine sign_eq_of_mem_of_isPreconnected I (h1 e' he')
        (convex_convexHull ℝ (range (T ∘ v))).isPreconnected hKe
        (interior_subset (hullPoint_mem_interior (interior_convexHull_range_nonempty hTv))) ?_
      rw [himg]
      exact mem_image_of_mem _ hc'
    have hs := Int.units_mul_self (σ e' (e.symm (I.symm (hullPoint (range v)))))
    rw [simplexSign, simplexSign, hσ, det_simplexFrame_map, unitSign_mul hdetne hD,
      unitSign_eq_of_mul_pos hdet, mul_comm (σ e _) (σ e' _), mul_assoc, ← mul_assoc, hs, one_mul]
  · have hD := (sOppSide_last_iff_det_simplexFrame_mul_neg (finBasis ℝ E) hv hw hvw).1 hopp
    obtain ⟨p, hp, -⟩ := AffineSubspace.wOppSide_iff_exists_wbtw.1 hopp.wOppSide
    have hne : Nonempty (Fin (finrank ℝ E)) := by
      by_contra hemp
      rw [not_nonempty_iff] at hemp
      rw [range_eq_empty, AffineSubspace.span_empty] at hp
      exact AffineSubspace.notMem_bot ℝ E p hp
    obtain ⟨i⟩ := hne
    have hK : IsPreconnected (convexHull ℝ (range v) ∪ convexHull ℝ (range w)) :=
      IsPreconnected.union (v i.castSucc) (subset_convexHull ℝ _ ⟨_, rfl⟩)
        (subset_convexHull ℝ _ ⟨i.castSucc, (hvw i).symm⟩)
        (convex_convexHull ℝ _).isPreconnected (convex_convexHull ℝ _).isPreconnected
    have hσ := sign_eq_of_mem_of_isPreconnected I (h1 e he) hK (union_subset hve hwe)
      (Or.inr (interior_subset (hullPoint_mem_interior (interior_convexHull_range_nonempty hw))))
      (Or.inl (interior_subset (hullPoint_mem_interior (interior_convexHull_range_nonempty hv))))
    rw [simplexSign, simplexSign, hσ, unitSign_eq_neg_of_mul_neg hD, mul_neg]

/-- An orientable piecewise-linear manifold has an orientation of its simplices. -/
theorem IsOrientableB.exists_isSimplexOrientation {I : ModelWithCorners ℝ E H}
    [HasGroupoid M (plGroupoid I)] (hM : IsOrientableB I M) :
    ∃ o, IsSimplexOrientation I M o := by
  obtain ⟨σ, h1, h2⟩ := hM
  exact ⟨simplexSign I σ, isSimplexOrientation_simplexSign h1 h2⟩

end Orientation

end PL
