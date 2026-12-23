/-
Local constancy of the local class of an orientation.
-/
import Canon.Lemmas.AlgebraicTopology.LocalDetectionChart
import Canon.Lemmas.Manifold.InteriorPush
import Canon.Lemmas.Manifold.LocalCycleAffine

/-!
# Local constancy of the class of the orientation

Every interior point of an oriented manifold has small neighbourhoods `N` on which the classes
of the orientation come from one chain, and on which a chain whose boundary misses `N`
represents the orientation everywhere as soon as it does at one point.  Hence a chain
represents the orientation at all points of a connected open set of interior points which its
boundary misses, as soon as it does at one of them.

The neighbourhood `N` is the image, under the inverse of the preferred chart at the point, of a
small closed ball `K` around the image of the point.  The chain is a sign times one affine
simplex of the chart which has `K` in its open interior: the simplex around the image of the
point spanned by a basis of small vectors (`AlgebraicTopology.frameSimplex`).  It represents the
orientation at each point of `N`, because the coordinate changes near the point carry the
orientation to the orientation at the point; and the homology relative to the complement of `N`
is detected at any one point of `N`, since `K` is compact and convex.

## Main definitions

* `AlgebraicTopology.frameSimplex w p`: the vertices of the affine simplex with the edge vectors
  `w` and the barycentre `p`.

## Main results

* `Manifold.exists_nhds_isLocalCycleAt`: local constancy.
* `Manifold.IsLocalCycleAt.of_isPreconnected`: propagation along a connected open set.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology
open scoped Manifold Topology

noncomputable section

namespace AlgebraicTopology

/-! ### The simplex around a point spanned by a frame -/

section FrameSimplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- The vertices of the affine simplex around the point `p` spanned by the frame `w`: the vertex
`0` is `p - (n + 1)⁻¹ • ∑ i, w i`, and the vertex `i + 1` is the vertex `0` plus `w i`, so that
the edge vectors from the vertex `0` are the `w i` and `p` is the barycentre. -/
def frameSimplex (w : Fin n → E) (p : E) : Fin (n + 1) → E :=
  Fin.cons (p - ((n : ℝ) + 1)⁻¹ • ∑ i, w i) fun i => p - ((n : ℝ) + 1)⁻¹ • ∑ i, w i + w i

/-- The edge vectors of the simplex around `p` spanned by `w` are the vectors of `w`. -/
theorem frameSimplex_succ_sub_zero (w : Fin n → E) (p : E) (i : Fin n) :
    frameSimplex w p i.succ - frameSimplex w p 0 = w i := by
  simp [frameSimplex]

/-- The point with the barycentric coordinates `s` in the simplex around `p` spanned by `w`. -/
theorem affine_frameSimplex (w : Fin n → E) (p : E) (s : stdSimplex ℝ (Fin (n + 1))) :
    SingularSimplex.affine (frameSimplex w p) s =
      p + ∑ i : Fin n, (s i.succ - ((n : ℝ) + 1)⁻¹) • w i := by
  have hs : s 0 + ∑ i : Fin n, s i.succ = 1 := by
    rw [← Fin.sum_univ_succ]
    exact s.2.2
  have h0 : s 0 = 1 - ∑ i : Fin n, s i.succ := by linarith
  rw [SingularSimplex.affine_apply, Fin.sum_univ_succ]
  simp only [frameSimplex, Fin.cons_zero, Fin.cons_succ, smul_add, Finset.sum_add_distrib,
    sub_smul, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.smul_sum, h0]
  module

/-- The simplex around `p` spanned by `w` lies within the distance `∑ i, ‖w i‖` of `p`. -/
theorem norm_affine_frameSimplex_sub_le (w : Fin n → E) (p : E)
    (s : stdSimplex ℝ (Fin (n + 1))) :
    ‖SingularSimplex.affine (frameSimplex w p) s - p‖ ≤ ∑ i, ‖w i‖ := by
  rw [affine_frameSimplex, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  have h0 : 0 ≤ s i.succ := s.2.1 i.succ
  have h1 : s i.succ ≤ 1 := by
    rw [← s.2.2]
    exact Finset.single_le_sum (fun k _ => s.2.1 k) (Finset.mem_univ _)
  have hc0 : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  have hc1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have h : ‖s i.succ - ((n : ℝ) + 1)⁻¹‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  exact mul_le_of_le_one_left (norm_nonneg _) h

/-- The barycentric coordinates of a point of the simplex around `p` spanned by a basis `w` are
given by the coordinates of the point in the basis. -/
theorem affine_frameSimplex_eq_iff (w : Basis (Fin n) ℝ E) (p q : E)
    (s : stdSimplex ℝ (Fin (n + 1))) :
    SingularSimplex.affine (frameSimplex w p) s = q ↔
      ∀ i : Fin n, s i.succ = ((n : ℝ) + 1)⁻¹ + w.repr (q - p) i := by
  rw [affine_frameSimplex, ← eq_sub_iff_add_eq']
  constructor
  · intro h i
    have := congrArg (fun v => w.repr v i) h
    simp only [map_sum, map_smul, Basis.repr_self, Finsupp.coe_finsetSum, Finsupp.coe_smul,
      Finset.sum_apply, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    linarith
  · intro h
    rw [← w.sum_repr (q - p)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h i, add_sub_cancel_left]

/-- Small perturbations of the barycentric coordinates of the barycentre are positive. -/
theorem frameSimplex_coord_pos {r : Fin n → ℝ} (hr : ∀ i, |r i| < (((n : ℝ) + 1)⁻¹) ^ 2) :
    (∀ i, 0 < ((n : ℝ) + 1)⁻¹ + r i) ∧ 0 < ((n : ℝ) + 1)⁻¹ - ∑ i, r i := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hc0 : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  have hc1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hc : ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hsq : (((n : ℝ) + 1)⁻¹) ^ 2 ≤ ((n : ℝ) + 1)⁻¹ := by nlinarith
  refine ⟨fun i => by linarith [(abs_lt.1 (hr i)).1], ?_⟩
  have hsum : ∑ i, r i ≤ (n : ℝ) * (((n : ℝ) + 1)⁻¹) ^ 2 := by
    calc ∑ i, r i ≤ ∑ _i : Fin n, (((n : ℝ) + 1)⁻¹) ^ 2 :=
          Finset.sum_le_sum fun i _ => (abs_lt.1 (hr i)).2.le
      _ = (n : ℝ) * (((n : ℝ) + 1)⁻¹) ^ 2 := by simp
  have : (n : ℝ) * (((n : ℝ) + 1)⁻¹) ^ 2 < ((n : ℝ) + 1)⁻¹ := by nlinarith
  linarith

/-- A point near `p` has positive barycentric coordinates in the simplex around `p` spanned by
a basis `w`. -/
theorem pos_of_affine_frameSimplex_eq (w : Basis (Fin n) ℝ E) {p q : E}
    (hq : ∀ i, |w.repr (q - p) i| < (((n : ℝ) + 1)⁻¹) ^ 2) {s : stdSimplex ℝ (Fin (n + 1))}
    (hs : SingularSimplex.affine (frameSimplex w p) s = q) (k : Fin (n + 1)) : 0 < s k := by
  obtain ⟨h1, h2⟩ := frameSimplex_coord_pos hq
  have h := (affine_frameSimplex_eq_iff w p q s).1 hs
  have hsum : s 0 + ∑ i : Fin n, s i.succ = 1 := by
    rw [← Fin.sum_univ_succ]
    exact s.2.2
  have hc : ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  refine Fin.cases ?_ (fun i => ?_) k
  · have : ∑ i : Fin n, s i.succ = (n : ℝ) * ((n : ℝ) + 1)⁻¹ + ∑ i, w.repr (q - p) i := by
      rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib]
      simp
    linarith
  · rw [h i]
    exact h1 i

/-- Every point near `p` is a point of the simplex around `p` spanned by a basis `w`, with
positive barycentric coordinates. -/
theorem exists_pos_affine_frameSimplex_eq (w : Basis (Fin n) ℝ E) {p q : E}
    (hq : ∀ i, |w.repr (q - p) i| < (((n : ℝ) + 1)⁻¹) ^ 2) :
    ∃ t₀ : stdSimplex ℝ (Fin (n + 1)), (∀ k, 0 < t₀ k) ∧
      SingularSimplex.affine (frameSimplex w p) t₀ = q := by
  obtain ⟨h1, h2⟩ := frameSimplex_coord_pos hq
  have hc : ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  let t : Fin (n + 1) → ℝ := Fin.cons (((n : ℝ) + 1)⁻¹ - ∑ i, w.repr (q - p) i)
    fun i => ((n : ℝ) + 1)⁻¹ + w.repr (q - p) i
  have ht : t ∈ stdSimplex ℝ (Fin (n + 1)) := by
    refine ⟨fun k => Fin.cases h2.le (fun i => (h1 i).le) k, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [t, Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hq' : SingularSimplex.affine (frameSimplex w p) ⟨t, ht⟩ = q :=
    (affine_frameSimplex_eq_iff w p q ⟨t, ht⟩).2 fun i => by
      change t i.succ = _
      simp [t]
  exact ⟨⟨t, ht⟩, pos_of_affine_frameSimplex_eq w hq hq', hq'⟩

/-- A real normed space of finite dimension has bases of arbitrarily small vectors. -/
theorem exists_basis_sum_norm_lt (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {r : ℝ} (hr : 0 < r) :
    ∃ w : Basis (Fin (finrank ℝ E)) ℝ E, ∑ i, ‖w i‖ < r := by
  let v := finBasis ℝ E
  have hS : 0 ≤ ∑ i, ‖v i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hε : 0 < r / (∑ i, ‖v i‖ + 1) := by positivity
  refine ⟨v.isUnitSMul fun _ => hε.ne'.isUnit, ?_⟩
  simp only [Basis.isUnitSMul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hε,
    ← Finset.mul_sum]
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

/-- The coordinates of `q - p` in a basis are small for `q` near `p`. -/
theorem eventually_abs_repr_sub_lt [FiniteDimensional ℝ E] (w : Basis (Fin n) ℝ E) (p : E)
    {c : ℝ} (hc : 0 < c) : ∀ᶠ q in 𝓝 p, ∀ i, |w.repr (q - p) i| < c := by
  rw [Filter.eventually_all]
  intro i
  have hcont : Continuous fun q : E => |w.coord i (q - p)| :=
    continuous_abs.comp
      ((w.coord i).continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))
  have h0 : |w.coord i (p - p)| < c := by simpa using hc
  exact hcont.continuousAt.eventually_lt continuousAt_const h0

end FrameSimplex

section Boundary

variable {X : Type*} [TopologicalSpace X] {E : Type*} [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- The boundary of a multiple of an affine simplex read through a map `g` is carried by every
set which contains the images of the points with a vanishing barycentric coordinate. -/
theorem singularChainBoundary_single_affineSimplexOn_mem {D : Set E} {g : E → X}
    (hg : ContinuousOn g D) {n : ℕ} (a : Fin (n + 1) → E)
    (ha : ∀ t : stdSimplex ℝ (Fin (n + 1)), SingularSimplex.affine a t ∈ D) (c : ℤ) {S : Set X}
    (hS : ∀ t : stdSimplex ℝ (Fin (n + 1)), (∃ k, t k = 0) →
      g (SingularSimplex.affine a t) ∈ S) :
    singularChainBoundary X n (Finsupp.single (affineSimplexOn hg a ha) c) ∈
      singularChainsIn X S (n - 1) := by
  cases n with
  | zero => exact Submodule.zero_mem _
  | succ m =>
    rw [singularChainBoundary_single_succ]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    refine single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) c
    rw [affineSimplexOn, SingularSimplex.δ_ofMap, SingularSimplex.toMap_ofMap]
    exact hS _ ⟨i, stdSimplex_map_apply_eq_zero _ t i fun j => Fin.succAbove_ne i j⟩

end Boundary

end AlgebraicTopology

/-- Let a linear isomorphism carry the basis `b` to the basis `w` and the orientation `o'` to
the orientation `o`.  Then `b` is positive for `o'` exactly when `w` is positive for `o`, and
negative exactly when `w` is. -/
theorem Module.Basis.orientation_eq_iff_of_map {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
    (A : V' ≃ₗ[ℝ] V) (b : Basis ι ℝ V') (w : Basis ι ℝ V) (hA : ∀ i, A (b i) = w i)
    (o' : Orientation ℝ V' ι) (o : Orientation ℝ V ι) (ho : Orientation.map ι A o' = o) :
    (b.orientation = o' ↔ w.orientation = o) ∧ (b.orientation = -o' ↔ w.orientation = -o) := by
  have hw : Orientation.map ι A b.orientation = w.orientation := by
    rw [← Basis.orientation_map]
    exact congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => by rw [Basis.map_apply, hA])
  constructor
  · rw [← hw, ← ho, Equiv.apply_eq_iff_eq]
  · rw [← hw, ← ho, ← Orientation.map_neg, Equiv.apply_eq_iff_eq]

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The change of coordinates from the preferred chart at `x` to the preferred chart at a point
`y` of its domain which it sends to the interior of its target is differentiable there, with
the derivative `tangentCoordChange I x y y`. -/
theorem hasFDerivAt_extChartAt_comp_symm {x : M} {q : E}
    (hq : q ∈ interior (extChartAt I x).target) :
    HasFDerivAt (fun q' => extChartAt I ((extChartAt I x).symm q) ((extChartAt I x).symm q'))
      (tangentCoordChange I x ((extChartAt I x).symm q) ((extChartAt I x).symm q)) q := by
  have hqt : q ∈ (extChartAt I x).target := interior_subset hq
  have h := hasFDerivWithinAt_tangentCoordChange (I := I) (x := x)
    (y := (extChartAt I x).symm q) (z := (extChartAt I x).symm q)
    ⟨(extChartAt I x).map_target hqt, mem_extChartAt_source _⟩
  rw [(extChartAt I x).right_inv hqt] at h
  exact h.hasFDerivAt (Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 hq)
    (extChartAt_target_subset_range x))

/-- **An affine simplex in the preferred chart at `x` represents the orientation at its interior
points.**  Let `D` be an open set of the interior of the target of the preferred chart at `x`,
and let an affine simplex in `D` have the edge vectors `w`.  At a point `y` of the open interior
of the simplex, read through the inverse of the chart, at which the coordinate change to the
chart at `x` carries the orientation at `y` to the orientation at `x`, the simplex represents
the orientation with the sign `1` if `w` is a positive frame at `x`, and `-1` if negative. -/
theorem isLocalCycleAt_single_affineSimplexOn_extChartAt_symm [FiniteDimensional ℝ E]
    (o : Orientation I M) {x : M} {D : Set E} (hD : IsOpen D)
    (hDt : D ⊆ interior (extChartAt I x).target)
    (hg : ContinuousOn (extChartAt I x).symm D)
    (w : Basis (Fin (finrank ℝ E)) ℝ E) (a : Fin (finrank ℝ E + 1) → E)
    (hw : ∀ i : Fin (finrank ℝ E), a i.succ - a 0 = w i)
    (ha : ∀ t : stdSimplex ℝ (Fin (finrank ℝ E + 1)), SingularSimplex.affine a t ∈ D)
    (c : ℤ) (hc : w.orientation = o.toFun x ∧ c = 1 ∨ w.orientation = -o.toFun x ∧ c = -1)
    {q : E} (t₀ : stdSimplex ℝ (Fin (finrank ℝ E + 1))) (ht₀ : ∀ k, 0 < t₀ k)
    (h₀ : SingularSimplex.affine a t₀ = q)
    (hloc : ∃ A : TangentSpace I ((extChartAt I x).symm q) ≃ₗ[ℝ] TangentSpace I x,
      (∀ v, A v = tangentCoordChange I ((extChartAt I x).symm q) x ((extChartAt I x).symm q) v) ∧
        _root_.Orientation.map (Fin (finrank ℝ E)) A (o.toFun ((extChartAt I x).symm q)) =
          o.toFun x) :
    IsLocalCycleAt o (Finsupp.single (affineSimplexOn hg a ha) c) ((extChartAt I x).symm q) := by
  have hqD : q ∈ D := h₀ ▸ ha t₀
  have hq : q ∈ interior (extChartAt I x).target := hDt hqD
  have hqt : q ∈ (extChartAt I x).target := interior_subset hq
  set y : M := (extChartAt I x).symm q
  have hyx : y ∈ (extChartAt I x).source := (extChartAt I x).map_target hqt
  have hyy : y ∈ (extChartAt I y).source := mem_extChartAt_source y
  -- the derivative of the change of coordinates, as an isomorphism
  let L : E ≃L[ℝ] E := ContinuousLinearEquiv.equivOfInverse (tangentCoordChange I x y y)
    (tangentCoordChange I y x y)
    (fun v => by rw [tangentCoordChange_comp ⟨⟨hyx, hyy⟩, hyx⟩, tangentCoordChange_self hyx])
    (fun v => by rw [tangentCoordChange_comp ⟨⟨hyy, hyx⟩, hyy⟩, tangentCoordChange_self hyy])
  obtain ⟨A, hA, hAo⟩ := hloc
  -- the frame at `y`, which the coordinate change carries back to `w`
  let b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I y) := w.map L.toLinearEquiv
  have hb : ∀ i, b i = L (w i) := fun i => Basis.map_apply _ _ _
  have hAb : ∀ i, A (b i) = w i := fun i => by
    rw [hA, hb]
    change tangentCoordChange I y x y (tangentCoordChange I x y y (w i)) = w i
    rw [tangentCoordChange_comp ⟨⟨hyx, hyy⟩, hyx⟩, tangentCoordChange_self hyx]
  obtain ⟨h1, h2⟩ := Basis.orientation_eq_iff_of_map A b w hAb (o.toFun y) (o.toFun x) hAo
  refine isLocalCycleAt_single_affineSimplexOn rfl hg (hD.mem_nhds hqD)
    (isInteriorPoint_extChartAt_symm hq)
    (fun q' hq' h => (extChartAt I x).symm.injOn (interior_subset (hDt hq')) hqt h)
    L (hasFDerivAt_extChartAt_comp_symm hq) a ha t₀ ht₀ h₀ b (fun i k hk => ?_) c
    (hc.imp (fun h => ⟨h1.2 h.1, h.2⟩) fun h => ⟨h2.2 h.1, h.2⟩)
  obtain rfl : k = i.succ := Fin.ext (by simpa using hk)
  rw [hb, hw]

/-- **Local constancy.**  Every interior point `x` has arbitrarily small neighbourhoods `N`,
made of interior points, such that: some chain whose boundary misses `N` represents the
orientation at every point of `N`; and a chain whose boundary misses `N` and which represents
the orientation at one point of `N` represents it at every point of `N`. -/
theorem exists_nhds_isLocalCycleAt [T2Space M] [FiniteDimensional ℝ E] (o : Orientation I M)
    {n : ℕ} (hn : finrank ℝ E = n) {x : M} (hx : I.IsInteriorPoint x) {U : Set M}
    (hU : U ∈ 𝓝 x) :
    ∃ N ∈ 𝓝 x, N ⊆ U ∧ (∀ y ∈ N, I.IsInteriorPoint y) ∧
      (∃ z₀ : singularChain M n, singularChainBoundary M n z₀ ∈ singularChainsIn M Nᶜ (n - 1) ∧
        ∀ y ∈ N, IsLocalCycleAt o z₀ y) ∧
      ∀ z : singularChain M n, singularChainBoundary M n z ∈ singularChainsIn M Nᶜ (n - 1) →
        ∀ x₁ ∈ N, ∀ x₂ ∈ N, IsLocalCycleAt o z x₁ → IsLocalCycleAt o z x₂ := by
  classical
  subst hn
  -- the inverse of the preferred chart at `x`, on the interior of the target of the chart
  have hDo : IsOpen (interior (extChartAt I x).target) := isOpen_interior
  have hpD : extChartAt I x x ∈ interior (extChartAt I x).target := I.isInteriorPoint_iff.1 hx
  have hDt : interior (extChartAt I x).target ⊆ (extChartAt I x).target := interior_subset
  have hg : ContinuousOn (extChartAt I x).symm (interior (extChartAt I x).target) :=
    (continuousOn_extChartAt_symm x).mono hDt
  have hinj : Set.InjOn (extChartAt I x).symm (interior (extChartAt I x).target) :=
    (extChartAt I x).symm.injOn.mono hDt
  have hopen : ∀ V ⊆ interior (extChartAt I x).target, IsOpen V →
      IsOpen ((extChartAt I x).symm '' V) := fun V hV hVo => by
    rw [(extChartAt I x).symm_image_eq_source_inter_preimage (hV.trans hDt)]
    exact isOpen_extChartAt_preimage' x hVo
  have hgx : (extChartAt I x).symm (extChartAt I x x) = x := extChartAt_to_inv x
  -- a simplex around the image of `x`, and its sign
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 hDo _ hpD
  obtain ⟨w, hw⟩ := exists_basis_sum_norm_lt E hr₀
  have ha : ∀ t, SingularSimplex.affine (frameSimplex w (extChartAt I x x)) t ∈
      interior (extChartAt I x).target := fun t =>
    hball (mem_ball_iff_norm.2 ((norm_affine_frameSimplex_sub_le w _ t).trans_lt hw))
  obtain ⟨c, hc⟩ : ∃ c : ℤ, w.orientation = o.toFun x ∧ c = 1 ∨
      w.orientation = -o.toFun x ∧ c = -1 := by
    rcases w.orientation_eq_or_eq_neg (o.toFun x) with h | h
    · exact ⟨1, Or.inl ⟨h.symm, rfl⟩⟩
    · exact ⟨-1, Or.inr ⟨h ▸ (neg_neg w.orientation).symm, rfl⟩⟩
  -- a small closed ball around the image of `x`, inside the open interior of the simplex
  have hcont : ContinuousAt (extChartAt I x).symm (extChartAt I x x) :=
    hg.continuousAt (hDo.mem_nhds hpD)
  have h1 : ∀ᶠ q in 𝓝 (extChartAt I x x), q ∈ interior (extChartAt I x).target :=
    hDo.mem_nhds hpD
  have h2 := eventually_abs_repr_sub_lt w (extChartAt I x x)
    (c := (((finrank ℝ E : ℝ) + 1)⁻¹) ^ 2) (by positivity)
  have h3 : ∀ᶠ q in 𝓝 (extChartAt I x x), (extChartAt I x).symm q ∈ U :=
    hcont.eventually (by rw [hgx]; exact hU)
  have h4 := hcont.eventually (by rw [hgx]; exact o.locally_const x)
  obtain ⟨r, hr, hK⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (h1.and (h2.and (h3.and h4)))
  have hKD : Metric.closedBall (extChartAt I x x) r ⊆ interior (extChartAt I x).target :=
    fun q hq => (hK hq).1
  -- the simplex, with its sign, on the image of the ball
  have hi : ∀ y ∈ (extChartAt I x).symm '' Metric.closedBall (extChartAt I x x) r,
      I.IsInteriorPoint y := by
    rintro _ ⟨q, hq, rfl⟩
    exact isInteriorPoint_extChartAt_symm (hKD hq)
  have hz₀ : singularChainBoundary M _ (Finsupp.single (affineSimplexOn hg _ ha) c) ∈
      singularChainsIn M ((extChartAt I x).symm '' Metric.closedBall (extChartAt I x x) r)ᶜ
        (finrank ℝ E - 1) := by
    refine singularChainBoundary_single_affineSimplexOn_mem hg _ ha c fun t ht => ?_
    obtain ⟨k, hk⟩ := ht
    rintro ⟨q, hq, hqt⟩
    exact (pos_of_affine_frameSimplex_eq w (hK hq).2.1 (hinj (hKD hq) (ha t) hqt).symm k).ne' hk
  have hloc : ∀ y ∈ (extChartAt I x).symm '' Metric.closedBall (extChartAt I x x) r,
      IsLocalCycleAt o (Finsupp.single (affineSimplexOn hg _ ha) c) y := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨t₀, ht₀, h₀⟩ := exists_pos_affine_frameSimplex_eq w (hK hq).2.1
    exact isLocalCycleAt_single_affineSimplexOn_extChartAt_symm o hDo subset_rfl hg w _
      (frameSimplex_succ_sub_zero w _) ha c hc t₀ ht₀ h₀ (hK hq).2.2.2
  refine ⟨(extChartAt I x).symm '' Metric.closedBall (extChartAt I x x) r, ?_, ?_, hi,
    ⟨_, hz₀, hloc⟩, fun z hz x₁ hx₁ x₂ hx₂ h => ?_⟩
  · exact Filter.mem_of_superset
      ((hopen _ (Metric.ball_subset_closedBall.trans hKD) Metric.isOpen_ball).mem_nhds
        ⟨_, Metric.mem_ball_self hr, hgx⟩) (Set.image_mono Metric.ball_subset_closedBall)
  · rintro _ ⟨q, hq, rfl⟩
    exact (hK hq).2.2.1
  · -- `z` agrees with the simplex at `x₁`, hence on the image of the ball, hence at `x₂`
    obtain ⟨v, u, hu, hv⟩ := (hloc x₁ hx₁).homologousRel rfl (hi x₁ hx₁) h
    obtain ⟨v', u', hu', hv'⟩ := homologousRel_compl_zero_of_convex_chart hDo hg hinj hopen
      (isCompact_closedBall _ _) (convex_closedBall _ _) hKD
      (z - Finsupp.single (affineSimplexOn hg _ ha) c)
      (by rw [map_sub]; exact Submodule.sub_mem _ hz hz₀) hx₁
      ⟨-v, -u, Submodule.neg_mem _ hu, by rw [map_neg, hv]; abel⟩
    exact (hloc x₂ hx₂).of_homologousRel ⟨-v', -u', Submodule.neg_mem _
      (singularChainsIn_mono (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 hx₂)) _ hu'),
      by rw [map_neg, hv']; abel⟩

/-- **Propagation along a connected open set.**  Let `Ω` be a preconnected open set of interior
points which the boundary of the chain `z` misses.  If `z` represents the orientation at one
point of `Ω`, it represents it at every point of `Ω`. -/
theorem IsLocalCycleAt.of_isPreconnected [T2Space M] [FiniteDimensional ℝ E]
    {o : Orientation I M} {n : ℕ} (hn : finrank ℝ E = n) {Ω : Set M} (hΩ : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hΩi : ∀ x ∈ Ω, I.IsInteriorPoint x) {z : singularChain M n}
    (hz : singularChainBoundary M n z ∈ singularChainsIn M Ωᶜ (n - 1)) {x₁ x₂ : M}
    (h₁ : x₁ ∈ Ω) (h₂ : x₂ ∈ Ω) (h : IsLocalCycleAt o z x₁) : IsLocalCycleAt o z x₂ := by
  have key : ∀ x ∈ Ω, ∃ N ∈ 𝓝 x, N ⊆ Ω ∧
      ∀ y₁ ∈ N, ∀ y₂ ∈ N, IsLocalCycleAt o z y₁ → IsLocalCycleAt o z y₂ := by
    intro x hx
    obtain ⟨N, hN, hNΩ, -, -, hprop⟩ :=
      exists_nhds_isLocalCycleAt o hn (hΩi x hx) (hΩ.mem_nhds hx)
    exact ⟨N, hN, hNΩ, hprop z
      (singularChainsIn_mono (Set.compl_subset_compl.2 hNΩ) _ hz)⟩
  have hA : IsOpen {x | x ∈ Ω ∧ IsLocalCycleAt o z x} := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx, hzx⟩
    obtain ⟨N, hN, hNΩ, hprop⟩ := key x hx
    exact Filter.mem_of_superset hN fun y hy =>
      ⟨hNΩ hy, hprop x (mem_of_mem_nhds hN) y hy hzx⟩
  have hB : IsOpen {x | x ∈ Ω ∧ ¬ IsLocalCycleAt o z x} := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx, hzx⟩
    obtain ⟨N, hN, hNΩ, hprop⟩ := key x hx
    exact Filter.mem_of_superset hN fun y hy =>
      ⟨hNΩ hy, fun hy' => hzx (hprop y hy x (mem_of_mem_nhds hN) hy')⟩
  have hsub := hΩc.subset_left_of_subset_union hA hB
    (Set.disjoint_left.2 fun x hx hx' => hx'.2 hx.2)
    (fun x hx => by
      by_cases hzx : IsLocalCycleAt o z x
      · exact Or.inl ⟨hx, hzx⟩
      · exact Or.inr ⟨hx, hzx⟩)
    ⟨x₁, h₁, h₁, h⟩
  exact (hsub h₂).2

end Manifold
