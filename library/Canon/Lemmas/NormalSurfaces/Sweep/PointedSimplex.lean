/-
The boundary of the 4-simplex with a chosen point pushed out to be a vertex.
-/
import Canon.Lemmas.NormalSurfaces.Sweep.ConvexBoundary
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.AffineSpace.Combination

/-!
# Pointing the boundary of the 4-simplex

The 4-simplex lies in four dimensional space with the barycentric coordinates `1 - ∑ x` and the
four coordinates of `x`.  A point `p` of its boundary is pushed out a little to `p'`; a piecewise
affine bijection takes the boundary onto the boundary of the larger polyhedron, on which some
linear function is largest at `p'` alone.  So the boundary of a 4-simplex has a linear sweep with
any given point last.

## Main results

* `NormalSurfaces.exists_simplexBoundaryComplex`: the boundary as a finite complex.
* `NormalSurfaces.nonempty_homeomorph_simplexBoundary`: it is a 3-sphere.
* `NormalSurfaces.exists_pointing`: the piecewise affine bijection and the linear function.
-/

open Set Filter Topology

noncomputable section

namespace NormalSurfaces

/-- The barycentric coordinates of four dimensional space for the standard simplex. -/
def simplexCoord : Fin 5 → (Fin 4 → ℝ) →ᴬ[ℝ] ℝ :=
  Fin.cases
    (ContinuousAffineMap.const ℝ (Fin 4 → ℝ) (1 : ℝ) -
      (∑ k, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k).toContinuousAffineMap)
    fun k => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k).toContinuousAffineMap

/-- The coordinate of the corner at the origin. -/
@[simp] theorem simplexCoord_zero (x : Fin 4 → ℝ) : simplexCoord 0 x = 1 - ∑ k, x k := by
  simp [simplexCoord]

/-- The coordinates of the other corners. -/
@[simp] theorem simplexCoord_succ (k : Fin 4) (x : Fin 4 → ℝ) : simplexCoord k.succ x = x k := by
  simp [simplexCoord]

/-- The coordinates sum to one. -/
theorem sum_simplexCoord (x : Fin 4 → ℝ) : ∑ i, simplexCoord i x = 1 := by
  simp [Fin.sum_univ_succ]

/-- A point is known by its coordinates. -/
theorem eq_of_simplexCoord_eq {x y : Fin 4 → ℝ} (h : ∀ i, simplexCoord i x = simplexCoord i y) :
    x = y :=
  funext fun k => by simpa using h k.succ

/-- The boundary of the 4-simplex. -/
def simplexBoundarySet : Set (Fin 4 → ℝ) :=
  {x | (∀ i, 0 ≤ simplexCoord i x) ∧ ∃ i, simplexCoord i x = 0}

/-- The corners of the 4-simplex. -/
def simplexCorner : Fin 5 → Fin 4 → ℝ :=
  Fin.cases 0 fun k => Pi.single k 1

/-- A corner has coordinate one at its own label and zero at the others. -/
theorem simplexCoord_corner (i j : Fin 5) :
    simplexCoord i (simplexCorner j) = if i = j then 1 else 0 := by
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [simplexCorner, Pi.single_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

/-- An affine combination of the corners has the weights as coordinates. -/
theorem simplexCoord_sum (w : Fin 5 → ℝ) (hw : ∑ j, w j = 1) (i : Fin 5) :
    simplexCoord i (∑ j, w j • simplexCorner j) = w i := by
  rw [← Finset.affineCombination_eq_linear_combination _ _ _ hw]
  show (simplexCoord i).toAffineMap _ = _
  rw [Finset.map_affineCombination _ _ _ hw,
    Finset.affineCombination_eq_linear_combination _ _ _ hw]
  simp [simplexCoord_corner]

/-- A point is the combination of the corners with its coordinates as weights. -/
theorem sum_smul_simplexCorner (x : Fin 4 → ℝ) :
    ∑ j, simplexCoord j x • simplexCorner j = x :=
  eq_of_simplexCoord_eq fun i => simplexCoord_sum _ (sum_simplexCoord x) i

/-- The corners are affinely independent. -/
theorem affineIndependent_simplexCorner : AffineIndependent ℝ simplexCorner := by
  refine affineIndependent_iff_of_fintype _ _ |>.2 fun w hw h i => ?_
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at h
  set w' : Fin 5 → ℝ := fun j => w j + (5 : ℝ)⁻¹
  set u : Fin 5 → ℝ := fun _ => (5 : ℝ)⁻¹
  have hu : ∑ j, u j = 1 := by simp [u]
  have hw' : ∑ j, w' j = 1 := by simp [w', Finset.sum_add_distrib, hw]
  have he : ∑ j, w' j • simplexCorner j = ∑ j, u j • simplexCorner j := by
    simp [w', u, add_smul, Finset.sum_add_distrib, h]
  simpa [he, simplexCoord_sum u hu, w', u, eq_comm] using simplexCoord_sum w' hw' i

open Classical in
/-- The boundary of the 4-simplex is the space of a finite complex. -/
theorem exists_simplexBoundaryComplex :
    ∃ L : Geometry.SimplicialComplex ℝ (Fin 4 → ℝ),
      L.faces.Finite ∧ L.space = simplexBoundarySet := by
  set A : PreAbstractSimplicialComplex (Fin 5) :=
    { faces := {s | s.Nonempty ∧ s ≠ Finset.univ}
      isRelLowerSet_faces := fun s hs => ⟨hs.1, fun t hts ht =>
        ⟨ht, fun h => hs.2 (Finset.univ_subset_iff.1 (h ▸ hts))⟩⟩ }
  set L := Geometry.SimplicialComplex.ofAffineIndependent (𝕜 := ℝ) (A.map simplexCorner)
    (affineIndependent_simplexCorner.range.mono fun x hx => by
      simp only [mem_iUnion, Finset.mem_coe] at hx
      obtain ⟨_, ⟨s, _, rfl⟩, hx⟩ := hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      exact mem_range_self j)
  refine ⟨L, (Set.toFinite _).image _, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨_, ⟨s, ⟨-, hs⟩, rfl⟩, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨i, hi⟩ := not_forall.1 (mt Finset.eq_univ_iff_forall.2 hs)
    have hc : ∀ j, Convex ℝ {y : Fin 4 → ℝ | 0 ≤ simplexCoord j y} := fun j =>
      (convex_Ici (0 : ℝ)).affine_preimage (simplexCoord j).toAffineMap
    refine ⟨fun j => ?_, i, ?_⟩
    · refine convexHull_min ?_ (hc j) hxs
      intro y hy
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
      show 0 ≤ simplexCoord j (simplexCorner k)
      rw [simplexCoord_corner]
      split_ifs <;> norm_num
    · refine convexHull_min ?_
        ((convex_singleton (0 : ℝ)).affine_preimage (simplexCoord i).toAffineMap) hxs
      intro y hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
      show simplexCoord i (simplexCorner k) = 0
      rw [simplexCoord_corner, if_neg]
      rintro rfl
      exact hi hk
  · rintro x ⟨hx, i, hi⟩
    set s : Finset (Fin 5) := Finset.univ.filter fun j => simplexCoord j x ≠ 0
    have hsum : ∑ j ∈ s, simplexCoord j x = 1 :=
      (Finset.sum_filter_ne_zero _).trans (sum_simplexCoord x)
    refine Geometry.SimplicialComplex.mem_space_iff.2 ⟨s.image simplexCorner,
      ⟨s, ⟨?_, fun h => ?_⟩, rfl⟩, ?_⟩
    · exact Finset.nonempty_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
    · have := Finset.eq_univ_iff_forall.1 h i
      simp [s, hi] at this
    · have key : ∑ j ∈ s, simplexCoord j x • simplexCorner j = x := by
        conv_rhs => rw [← sum_smul_simplexCorner x]
        exact Finset.sum_filter_of_ne fun j _ h h0 => h (by simp [h0])
      have := (convex_convexHull ℝ _).sum_mem (t := s) (w := fun j => simplexCoord j x)
        (z := simplexCorner) (fun j _ => hx j) hsum fun j hj =>
          subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem simplexCorner hj))
      rwa [key] at this

/-- The middle of the simplex. -/
def simplexCentre : Fin 4 → ℝ := fun _ => (5 : ℝ)⁻¹

/-- The coordinates of the middle. -/
theorem simplexCoord_centre (i : Fin 5) : simplexCoord i simplexCentre = (5 : ℝ)⁻¹ := by
  cases i using Fin.cases <;> simp [simplexCentre]
  norm_num

/-- The boundary of the 4-simplex is homeomorphic to the unit sphere of the sup norm. -/
theorem nonempty_homeomorph_simplexBoundary :
    Nonempty (simplexBoundarySet ≃ₜ Metric.sphere (0 : Fin 4 → ℝ) 1) := by
  set S : Set (Fin 4 → ℝ) := {x | ∀ i, 0 ≤ simplexCoord i x} with hS
  have hSc : IsClosed S := by
    simp only [hS, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (simplexCoord i).continuous
  have hO : IsOpen {x : Fin 4 → ℝ | ∀ i, 0 < simplexCoord i x} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (simplexCoord i).continuous
  have hconv : Convex ℝ S := by
    simp only [hS, ofPred_forall]
    exact convex_iInter fun i => (convex_Ici (0 : ℝ)).affine_preimage (simplexCoord i).toAffineMap
  have hsub : {x : Fin 4 → ℝ | ∀ i, 0 < simplexCoord i x} ⊆ S := fun x hx i => (hx i).le
  have hcin : simplexCentre ∈ interior S :=
    interior_maximal hsub hO fun i => by
      rw [simplexCoord_centre]
      norm_num
  have hb : Bornology.IsBounded S := by
    refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro k
    have h1 : simplexCoord k.succ x ≤ 1 := by
      rw [← sum_simplexCoord x]
      exact Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ _)
    rw [simplexCoord_succ] at h1
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [simplexCoord_succ k x ▸ hx k.succ], h1⟩
  have hfr : frontier S = simplexBoundarySet := by
    rw [hSc.frontier_eq]
    ext x
    refine ⟨fun ⟨hx, hxi⟩ => ⟨hx, ?_⟩, ?_⟩
    · by_contra! h
      exact hxi (interior_maximal hsub hO fun i => (hx i).lt_of_ne' (h i))
    · rintro ⟨hx, i, hi⟩
      refine ⟨hx, fun hxi => ?_⟩
      have hlim : Tendsto (fun ε : ℝ => x + ε • (x - simplexCentre)) (𝓝[>] 0) (𝓝 x) := by
        refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
        have : Continuous fun ε : ℝ => x + ε • (x - simplexCentre) := by fun_prop
        simpa using this.tendsto 0
      obtain ⟨ε, hε, hεS⟩ := (eventually_mem_nhdsWithin.and
        (hlim.eventually (mem_interior_iff_mem_nhds.1 hxi))).exists
      have := hεS i
      have h0 := affine_add_apply (simplexCoord i) simplexCentre (x - simplexCentre)
      rw [add_sub_cancel, hi, simplexCoord_centre] at h0
      rw [affine_add_apply, map_smul, smul_eq_mul, hi, zero_add] at this
      nlinarith [mem_Ioi.1 hε]
  obtain ⟨h, -, -, hh⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv ⟨_, hcin⟩ hb
  rw [hfr] at hh
  exact ⟨(h.image simplexBoundarySet).trans (Homeomorph.setCongr hh)⟩

/-- The least ratio of the coordinates of a point to those of `p`, over a set of coordinates. -/
private def leastRatio (T : Finset (Fin 5)) (hT : T.Nonempty) (w : Fin 5 → ℝ)
    (x : Fin 4 → ℝ) : ℝ :=
  T.inf' hT fun j => simplexCoord j x / w j

/-- The least ratio is below every ratio and is one of them. -/
private theorem leastRatio_spec {T : Finset (Fin 5)} (hT : T.Nonempty) {w : Fin 5 → ℝ}
    (hw : ∀ j ∈ T, 0 < w j) (x : Fin 4 → ℝ) :
    (∀ j ∈ T, leastRatio T hT w x * w j ≤ simplexCoord j x) ∧
      ∃ j ∈ T, simplexCoord j x = leastRatio T hT w x * w j := by
  refine ⟨fun j hj => (le_div_iff₀ (hw j hj)).1 (Finset.inf'_le _ hj), ?_⟩
  obtain ⟨j, hj, h⟩ := T.exists_mem_eq_inf' hT fun j => simplexCoord j x / w j
  exact ⟨j, hj, by rw [leastRatio, h, div_mul_cancel₀ _ (hw j hj).ne']⟩

/-- The walls of the larger polyhedron: the coordinates off `S` and, for one coordinate in `S` and
one off it, their combination that vanishes at the pushed out point. -/
private def pushWalls (S : Finset (Fin 5)) (a : Fin 5 → ℝ) :
    Finset ((Fin 4 → ℝ) →ᴬ[ℝ] ℝ) :=
  open Classical in
  Sᶜ.image simplexCoord ∪
    (S ×ˢ Sᶜ).image fun ij => a ij.2 • simplexCoord ij.1 + (-a ij.1) • simplexCoord ij.2

/-- Membership among the walls. -/
private theorem mem_pushWalls {S : Finset (Fin 5)} {a : Fin 5 → ℝ}
    {φ : (Fin 4 → ℝ) →ᴬ[ℝ] ℝ} :
    φ ∈ pushWalls S a ↔ (∃ j ∈ Sᶜ, simplexCoord j = φ) ∨
      ∃ i ∈ S, ∃ j ∈ Sᶜ, a j • simplexCoord i + (-a i) • simplexCoord j = φ := by
  simp [pushWalls, and_assoc]

/-- The sign conditions of the walls. -/
private theorem forall_pushWalls_iff {S : Finset (Fin 5)} {a : Fin 5 → ℝ} {y : Fin 4 → ℝ} :
    (∀ φ ∈ pushWalls S a, 0 ≤ φ y) ↔ (∀ j ∈ Sᶜ, 0 ≤ simplexCoord j y) ∧
      ∀ i ∈ S, ∀ j ∈ Sᶜ, 0 ≤ a j * simplexCoord i y - a i * simplexCoord j y := by
  refine ⟨fun h => ⟨fun j hj => h _ (mem_pushWalls.2 (Or.inl ⟨j, hj, rfl⟩)), fun i hi j hj => ?_⟩,
    fun h φ hφ => ?_⟩
  · simpa [sub_eq_add_neg] using h _ (mem_pushWalls.2 (Or.inr ⟨i, hi, j, hj, rfl⟩))
  · rcases mem_pushWalls.1 hφ with ⟨j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩
    · exact h.1 j hj
    · simpa [sub_eq_add_neg] using h.2 i hi j hj

/-- A small push away from the centre keeps the positive coordinates positive and makes the
vanishing ones negative. -/
private theorem exists_small_push {p : Fin 4 → ℝ} {T : Finset (Fin 5)}
    (hpT : ∀ j ∈ T, 0 < simplexCoord j p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j ∈ T, 0 < simplexCoord j p + ε * (simplexCoord j p - 5⁻¹) := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ j ∈ T, 0 < simplexCoord j p + ε * (simplexCoord j p - 5⁻¹) := by
    refine (Finset.eventually_all _).2 fun j hj => Filter.Eventually.filter_mono nhdsWithin_le_nhds
        ?_
    have : Continuous fun ε : ℝ => simplexCoord j p + ε * (simplexCoord j p - 5⁻¹) := by fun_prop
    exact (this.tendsto 0).eventually (lt_mem_nhds (by simpa using hpT j hj))
  obtain ⟨ε, hε, hεT⟩ := (eventually_mem_nhdsWithin.and hev).exists
  exact ⟨ε, hε, hεT⟩

/-- Pushing along `u` by the least ratio takes the boundary of the simplex onto the boundary of
the polyhedron of the walls. -/
private theorem image_push_eq {p u : Fin 4 → ℝ} {S : Finset (Fin 5)} {a : Fin 5 → ℝ}
    (hT : Sᶜ.Nonempty) (hpS : ∀ i ∈ S, simplexCoord i p = 0)
    (hpT : ∀ j ∈ Sᶜ, 0 < simplexCoord j p) (haS : ∀ i ∈ S, a i < 0) (haT : ∀ j ∈ Sᶜ, 0 < a j)
    (hbu : ∀ i x t, simplexCoord i (x + t • u) =
      simplexCoord i x + t * (a i - simplexCoord i p)) :
    (fun x => x + leastRatio Sᶜ hT (fun j => simplexCoord j p) x • u) '' simplexBoundarySet =
      polyhedronBoundary (pushWalls S a) := by
  classical
  set b := simplexCoord
  set t := leastRatio Sᶜ hT fun j => b j p with ht
  set t' := leastRatio Sᶜ hT a with ht'
  set Φ : (Fin 4 → ℝ) → Fin 4 → ℝ := fun x => x + t x • u with hΦ
  have htle : ∀ x, ∀ j ∈ Sᶜ, t x * b j p ≤ b j x := fun x => (leastRatio_spec hT hpT x).1
  have htmin : ∀ x, ∃ j ∈ Sᶜ, b j x = t x * b j p := fun x => (leastRatio_spec hT hpT x).2
  have hΦT : ∀ x, ∀ j ∈ Sᶜ, b j (Φ x) = t x * a j + (b j x - t x * b j p) := fun x j _ => by
    rw [hΦ]; simp only [hbu]; ring
  refine Set.Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, ⟨hx0, k, hk⟩, rfl⟩
    have ht0 : 0 ≤ t x := Finset.le_inf' _ _ fun j hj => div_nonneg (hx0 j) (hpT j hj).le
    have hψΦ : ∀ i ∈ S, ∀ j ∈ Sᶜ, a j * b i (Φ x) - a i * b j (Φ x) =
        b i x * a j + -a i * (b j x - t x * b j p) := fun i hi j hj => by
      rw [hΦT x j hj]; simp only [hΦ, hbu, hpS i hi]; ring
    refine ⟨forall_pushWalls_iff.2 ⟨fun j hj => ?_, fun i hi j hj => ?_⟩, ?_⟩
    · rw [hΦT x j hj]
      linarith [htle x j hj, mul_nonneg ht0 (haT j hj).le]
    · rw [hψΦ i hi j hj]
      exact add_nonneg (mul_nonneg (hx0 i) (haT j hj).le)
        (mul_nonneg (by linarith [haS i hi]) (by linarith [htle x j hj]))
    · by_cases hkS : k ∈ S
      · obtain ⟨j, hj, h⟩ := htmin x
        refine ⟨_, mem_pushWalls.2 (Or.inr ⟨k, hkS, j, hj, rfl⟩), ?_⟩
        show (a j • b k + (-a k) • b j) (Φ x) = 0
        have := hψΦ k hkS j hj
        rw [h] at this
        simpa [sub_eq_add_neg, b, hk] using this
      · have hkT := Finset.mem_compl.2 hkS
        refine ⟨_, mem_pushWalls.2 (Or.inl ⟨k, hkT, rfl⟩), ?_⟩
        show b k (Φ x) = 0
        have : t x * b k p ≤ 0 := (htle x k hkT).trans_eq hk
        have : t x = 0 := le_antisymm (nonpos_of_mul_nonpos_left this (hpT k hkT)) ht0
        rw [hΦT x k hkT]
        simp [this, b, hk]
  · obtain ⟨hyT, hyS⟩ := forall_pushWalls_iff.1 hy.1
    have ht0 : 0 ≤ t' y := Finset.le_inf' _ _ fun j hj => div_nonneg (hyT j hj) (haT j hj).le
    obtain ⟨hle, j₁, hj₁, hmin'⟩ := leastRatio_spec hT haT y
    rw [← ht'] at hle hmin'
    set x := y + (-t' y) • u
    have hbx : ∀ i, b i x = b i y - t' y * (a i - b i p) := fun i => by
      simp only [x, hbu]; ring
    have htx : t x = t' y := by
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun j hj => ?_)
      · refine (Finset.inf'_le _ hj₁).trans_eq ?_
        rw [hbx, hmin', mul_sub, sub_sub_cancel, mul_div_cancel_right₀ _ (hpT j₁ hj₁).ne']
      · rw [le_div_iff₀ (hpT j hj), hbx]
        linarith [hle j hj]
    have hbS : ∀ i ∈ S, 0 ≤ b i x := fun i hi => by
      have h := hyS i hi j₁ hj₁
      rw [hmin'] at h
      rw [hbx, hpS i hi]
      have := (haT j₁ hj₁)
      nlinarith
    refine ⟨x, ⟨fun i => ?_, ?_⟩,
      show x + t x • u = y by rw [htx]; simp [x]⟩
    · by_cases hi : i ∈ S
      · exact hbS i hi
      · rw [hbx]
        nlinarith [hle i (Finset.mem_compl.2 hi),
          mul_nonneg ht0 (hpT i (Finset.mem_compl.2 hi)).le]
    · obtain ⟨φ, hφ, h0⟩ := hy.2
      rcases mem_pushWalls.1 hφ with ⟨j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩
      ·
        have hb0 : b j y = 0 := h0
        have : t' y = 0 := le_antisymm
          (nonpos_of_mul_nonpos_left (hb0 ▸ hle j hj) (haT j hj)) ht0
        exact ⟨j, show b j x = 0 by simp [hbx, this, hb0]⟩
      · refine ⟨i, show b i x = 0 from le_antisymm ?_ (hbS i hi)⟩
        replace h0 : a j * b i y - a i * b j y = 0 := by simpa [sub_eq_add_neg] using h0
        rw [hbx, hpS i hi]
        nlinarith [mul_le_mul_of_nonneg_left (hle j hj) (neg_nonneg.2 (haS i hi).le), haT j hj]

/-- Only the pushed out point makes all the walls through it vanish. -/
private theorem exists_pushWall_pos {p' z : Fin 4 → ℝ} {S : Finset (Fin 5)} (hS : S.Nonempty)
    (hT : Sᶜ.Nonempty) (haS : ∀ i ∈ S, simplexCoord i p' < 0)
    (haT : ∀ j ∈ Sᶜ, 0 < simplexCoord j p') (hne : z ≠ p')
    (hzS : ∀ i ∈ S, ∀ j ∈ Sᶜ,
      0 ≤ simplexCoord j p' * simplexCoord i z - simplexCoord i p' * simplexCoord j z) :
    ∃ ij ∈ S ×ˢ Sᶜ, 0 < simplexCoord ij.2 p' * simplexCoord ij.1 z -
      simplexCoord ij.1 p' * simplexCoord ij.2 z := by
  set b := simplexCoord
  set a : Fin 5 → ℝ := fun i => b i p' with ha
  by_contra! hall
  obtain ⟨i₁, hi₁⟩ := hS
  obtain ⟨j₁, hj₁⟩ := hT
  have hzero : ∀ i ∈ S, ∀ j ∈ Sᶜ, a j * b i z = a i * b j z := fun i hi j hj => by
    have := le_antisymm (hall (i, j) (Finset.mem_product.2 ⟨hi, hj⟩)) (hzS i hi j hj)
    simp only [ha] at this ⊢
    linarith
  set c := b i₁ z / a i₁
  have hcT : ∀ j ∈ Sᶜ, b j z = c * a j := fun j hj => by
    have : a i₁ ≠ 0 := (haS i₁ hi₁).ne
    have h := hzero i₁ hi₁ j hj
    simp only [c]
    field_simp
    linarith
  have hc : ∀ i, b i z = c * a i := fun i => by
    by_cases hi : i ∈ S
    · refine mul_left_cancel₀ (haT j₁ hj₁).ne' ?_
      rw [hzero i hi j₁ hj₁, hcT j₁ hj₁]
      ring
    · exact hcT i (Finset.mem_compl.2 hi)
  have hc1 : c = 1 := by
    have := sum_simplexCoord z
    rw [Finset.sum_congr rfl fun i _ => hc i, ← Finset.mul_sum] at this
    simpa [ha, b, sum_simplexCoord] using this
  exact hne (eq_of_simplexCoord_eq fun i => by simpa [b, hc1, ha] using hc i)

/-- A point of the boundary of the 4-simplex can be pushed out to a vertex at which a linear
function has its only largest value, by a map which agrees at each point with one of finitely
many affine maps. -/
theorem exists_pointing {p : Fin 4 → ℝ} (hp : p ∈ simplexBoundarySet) :
    ∃ (Φ : (Fin 4 → ℝ) → Fin 4 → ℝ) (A : Set ((Fin 4 → ℝ) →ᴬ[ℝ] (Fin 4 → ℝ)))
      (Λ : Finset ((Fin 4 → ℝ) →ᴬ[ℝ] ℝ)) (q : Fin 4 → ℝ) (l : (Fin 4 → ℝ) →L[ℝ] ℝ),
      Continuous Φ ∧ A.Finite ∧ (∀ x, ∃ f ∈ A, Φ x = f x) ∧ Function.Injective Φ ∧
        Φ '' simplexBoundarySet = polyhedronBoundary Λ ∧ (∀ φ ∈ Λ, 0 < φ q) ∧
        ∀ z, (∀ φ ∈ Λ, 0 ≤ φ z) → z ≠ Φ p → l z < l (Φ p) := by
  classical
  obtain ⟨hp0, i₀, hi₀⟩ := hp
  set b := simplexCoord
  set S : Finset (Fin 5) := Finset.univ.filter fun i => b i p = 0
  have hS : S.Nonempty := ⟨i₀, by simp [S, b, hi₀]⟩
  have hT : Sᶜ.Nonempty := by
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      ((sum_simplexCoord p).trans_ne one_ne_zero)
    exact ⟨j, by simp [S, b, hj]⟩
  have hpS : ∀ i ∈ S, b i p = 0 := fun i hi => (Finset.mem_filter.1 hi).2
  have hpT : ∀ j ∈ Sᶜ, 0 < b j p := fun j hj =>
    (hp0 j).lt_of_ne' fun h => Finset.mem_compl.1 hj (by simp [S, b, h])
  -- the pushed out point
  have hb : ∀ i, ∀ ε : ℝ, b i (p + ε • (p - simplexCentre)) = b i p + ε * (b i p - 5⁻¹) := by
    intro i ε
    have h0 := affine_add_apply (b i) simplexCentre (p - simplexCentre)
    rw [add_sub_cancel, simplexCoord_centre] at h0
    rw [affine_add_apply, map_smul, smul_eq_mul, h0]
    ring
  obtain ⟨ε, hε, hεT⟩ := exists_small_push hpT
  set p' := p + ε • (p - simplexCentre) with hp'
  set a : Fin 5 → ℝ := fun i => b i p' with ha
  have haS : ∀ i ∈ S, a i < 0 := fun i hi => by
    rw [ha]; simp only [hp', hb, hpS i hi]; linarith
  have haT : ∀ j ∈ Sᶜ, 0 < a j := fun j hj => by
    rw [ha]; simp only [hp', hb]; exact hεT j hj
  set u := p' - p
  have hbu : ∀ i x t, b i (x + t • u) = b i x + t * (a i - b i p) := fun i x t => by
    have h0 := affine_add_apply (b i) p u
    rw [add_sub_cancel] at h0
    rw [affine_add_apply, map_smul, smul_eq_mul]
    simp only [ha, h0]
    ring
  set t := leastRatio Sᶜ hT fun j => b j p with ht
  set Φ : (Fin 4 → ℝ) → Fin 4 → ℝ := fun x => x + t x • u with hΦ
  have htmin : ∀ x, ∃ j ∈ Sᶜ, b j x = t x * b j p := fun x => (leastRatio_spec hT hpT x).2
  have hinj : Function.Injective Φ := fun x y h => by
    have htt' : ∀ x, leastRatio Sᶜ hT a (Φ x) = t x := fun x => by
      have hΦT : ∀ j, b j (Φ x) = t x * a j + (b j x - t x * b j p) := fun j => by
        rw [hΦ]; simp only [hbu]; ring
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun j hj => ?_)
      · obtain ⟨j, hj, h⟩ := htmin x
        refine (Finset.inf'_le _ hj).trans_eq ?_
        rw [hΦT j, h, sub_self, add_zero, mul_div_cancel_right₀ _ (haT j hj).ne']
      · rw [le_div_iff₀ (haT j hj), hΦT j]
        linarith [(leastRatio_spec hT hpT x).1 j hj]
    have : t x = t y := by rw [← htt', ← htt', h]
    simpa [hΦ, this] using h
  have himage : Φ '' simplexBoundarySet = polyhedronBoundary (pushWalls S a) :=
    image_push_eq hT hpS hpT haS haT hbu
  have htp : t p = 1 := by
    obtain ⟨j, hj, h⟩ := htmin p
    exact (mul_right_cancel₀ (hpT j hj).ne' (h.symm.trans (one_mul _).symm))
  have hΦp : Φ p = p' := by simp [hΦ, htp, u]
  refine ⟨Φ, (fun j => ContinuousAffineMap.id ℝ (Fin 4 → ℝ) +
      ((ContinuousLinearMap.id ℝ ℝ).smulRight u).toContinuousAffineMap.comp
        ((b j p)⁻¹ • b j)) '' (Sᶜ : Finset (Fin 5)), pushWalls S a, simplexCentre,
    -∑ ij ∈ S ×ˢ Sᶜ, (a ij.2 • b ij.1 + (-a ij.1) • b ij.2).contLinear, ?_,
    (Finset.finite_toSet _).image _,
    fun x => ?_, hinj, himage, fun φ hφ => ?_, fun z hz hne => ?_⟩
  · have htc : Continuous t := Continuous.finset_inf'_apply hT fun j _ =>
      (b j).continuous.div_const _
    exact continuous_id.add (htc.smul continuous_const)
  · obtain ⟨j, hj, h⟩ := htmin x
    refine ⟨_, mem_image_of_mem _ hj, ?_⟩
    simp [hΦ, h, mul_comm, (hpT j hj).ne']
  · rcases mem_pushWalls.1 hφ with ⟨j, -, rfl⟩ | ⟨i, hi, j, hj, rfl⟩
    · simp [simplexCoord_centre]
    · simp only [ContinuousAffineMap.coe_add, ContinuousAffineMap.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, simplexCoord_centre]
      linarith [haS i hi, haT j hj]
  · rw [hΦp] at hne ⊢
    obtain ⟨-, hzS⟩ := forall_pushWalls_iff.1 hz
    have hval : ∀ ij : Fin 5 × Fin 5, (a ij.2 • b ij.1 + (-a ij.1) • b ij.2).contLinear (z - p') =
        a ij.2 * b ij.1 z - a ij.1 * b ij.2 z := fun ij => by
      have := affine_add_apply (a ij.2 • b ij.1 + (-a ij.1) • b ij.2) p' (z - p')
      rw [add_sub_cancel] at this
      simp [ha] at this ⊢
      linarith
    rw [← sub_neg, ← map_sub]
    simp only [_root_.neg_apply, sum_apply, hval, neg_neg_iff_pos]
    exact Finset.sum_pos' (fun ij hij => hzS _ (Finset.mem_product.1 hij).1 _
      (Finset.mem_product.1 hij).2) (exists_pushWall_pos hS hT haS haT hne hzS)

end NormalSurfaces
