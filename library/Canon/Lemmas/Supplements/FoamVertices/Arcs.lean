/-
Four points of the sphere joined by the smaller arcs between them.
-/
import Canon.Lemmas.InstantonFloer.Webs.FoamSphere
import Canon.Lemmas.InstantonFloer.Webs.Tetrahedron
import Canon.InstantonFloer.Webs.Foam

/-!
# Four points of the sphere joined by the smaller arcs

The cone on six arcs that join four points of the sphere is the third local model of a foam if the
arcs do not cross.  For points in general position this can be read off the signs of the one linear
relation between them: the smaller arcs cross only if two signs are positive and two are negative.
So there are two kinds of such cones, one with the origin inside the tetrahedron of the four points,
and one in which a point lies inside the triangle of the others.

## Main results

* `Supplements.FoamVertices.isTetrahedralData_shortMiddle`,
  `Supplements.FoamVertices.isTetrahedralData_of_relation`: the criteria.
* `Supplements.FoamVertices.isTetrahedralData_corner`: the regular tetrahedron.
* `Supplements.FoamVertices.isTetrahedralData_northVertex`: an example of the other kind.
-/

open Set InstantonWeb InstantonWeb.Tetrahedron

noncomputable section

namespace Supplements.FoamVertices

variable {v : Fin 4 → Space}

/-- The middles of the smaller arcs between four points of the sphere. -/
def shortMiddle (v : Fin 4 → Space) (j k : Fin 4) : Space := ‖v j + v k‖⁻¹ • (v j + v k)

/-- The sector over the smaller arc consists of the non-negative combinations of its ends. -/
theorem mem_arcSector_shortMiddle {j k : Fin 4} {x : Space} :
    x ∈ arcSector (v j) (v k) (shortMiddle v j k) ↔
      ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ x = s • v j + t • v k := by
  constructor
  · rintro ⟨s, t, u, hs, ht, hu, rfl⟩
    exact ⟨s + u * ‖v j + v k‖⁻¹, t + u * ‖v j + v k‖⁻¹, by positivity, by positivity, by
      rw [shortMiddle]
      module⟩
  · rintro ⟨s, t, hs, ht, rfl⟩
    exact ⟨s, t, 0, hs, ht, le_rfl, by simp⟩

/-- The middle of the smaller arc between two points of the sphere that are not opposite. -/
theorem shortMiddle_spec (hv : ∀ i, ‖v i‖ = 1) {j k : Fin 4} (hne : v j + v k ≠ 0) :
    ‖shortMiddle v j k‖ = 1 ∧ inner ℝ (v j - v k) (shortMiddle v j k) = 0 ∧
      v j + v k = ‖v j + v k‖ • shortMiddle v j k := by
  refine ⟨norm_smul_inv_norm hne, ?_, (smul_inv_smul₀ (norm_ne_zero_iff.2 hne) _).symm⟩
  rw [shortMiddle, real_inner_smul_right, real_inner_comm, real_inner_add_sub_eq_zero_iff _ _ |>.2
    ((hv j).trans (hv k).symm), mul_zero]

/-- **Four points of the sphere joined by the smaller arcs:** the arcs do not cross if a combination
of two of the points with non-negative coefficients determines these. -/
theorem isTetrahedralData_shortMiddle (hv : ∀ i, ‖v i‖ = 1)
    (h : ∀ (j k l m : Fin 4) (s t s' t' : ℝ), 0 ≤ s → 0 ≤ t → 0 ≤ s' → 0 ≤ t' →
      s • v j + t • v k = s' • v l + t' • v m →
        (Pi.single j s + Pi.single k t : Fin 4 → ℝ) = Pi.single l s' + Pi.single m t') :
    IsTetrahedralData v (shortMiddle v) := by
  have hne {j k : Fin 4} (hjk : j ≠ k) : v j + v k ≠ 0 := fun e => by
    have := congrFun (h j k j k 1 1 0 0 zero_le_one zero_le_one le_rfl le_rfl (by simpa)) j
    simp [hjk] at this
  refine ⟨hv, fun i j e => ?_, fun j k hjk => shortMiddle_spec hv (hne hjk.ne), ?_⟩
  · by_contra hij
    have := congrFun (h i i j j 1 0 1 0 zero_le_one le_rfl zero_le_one le_rfl (by simp [e])) i
    simp [hij] at this
  · rintro j k l m hjk hlm hne x ⟨hx, hx'⟩ h1
    obtain ⟨s, t, hs0, ht0, e⟩ := mem_arcSector_shortMiddle.1 hx
    obtain ⟨s', t', hs0', ht0', e'⟩ := mem_arcSector_shortMiddle.1 hx'
    have h4 := h j k l m s t s' t' hs0 ht0 hs0' ht0' (e.symm.trans e')
    set c : Fin 4 → ℝ := Pi.single j s + Pi.single k t with hc
    have hx1 : ∑ i, c i • v i = x := by
      simp [hc, e, add_smul, Finset.sum_add_distrib, Pi.single_apply]
    obtain ⟨p, hp⟩ : ∃ p, c p ≠ 0 := by
      by_contra! h5
      simp [← hx1, h5] at h1
    have h5 {p : Fin 4} (hp : c p ≠ 0) : (p = j ∨ p = k) ∧ (p = l ∨ p = m) := by
      refine ⟨?_, ?_⟩
      · by_contra! h6
        simp [hc, h6.1, h6.2] at hp
      · rw [h4] at hp
        by_contra! h6
        simp [h6.1, h6.2] at hp
    have h6 {q : Fin 4} (hq : q ≠ p) : c q = 0 := by
      by_contra hq'
      have h7 := h5 hp
      have h8 := h5 hq'
      clear * - h7 h8 hjk hlm hne hq
      revert h7 h8 hjk hlm hne hq
      decide +revert
    have h7 : x = c p • v p := by
      rw [← hx1]
      exact Finset.sum_eq_single p (fun q _ hq => by rw [h6 hq, zero_smul]) (by simp)
    have h8 : 0 ≤ c p := by
      have (i q : Fin 4) {b : ℝ} (hb : 0 ≤ b) : 0 ≤ (Pi.single i b : Fin 4 → ℝ) q := by
        rw [Pi.single_apply]
        split_ifs <;> simp [hb]
      exact add_nonneg (this _ _ hs0) (this _ _ ht0)
    have h9 : c p = 1 := by rwa [h7, norm_smul, hv, mul_one, Real.norm_of_nonneg h8] at h1
    rw [h9, one_smul] at h7
    obtain ⟨h10, h11⟩ := h5 hp
    exact ⟨h10.imp (fun e => h7.trans (congrArg v e)) fun e => h7.trans (congrArg v e),
      h11.imp (fun e => h7.trans (congrArg v e)) fun e => h7.trans (congrArg v e)⟩

/-- **Four points with one linear relation.**  Let all linear relations between the points be
multiples of one whose coefficients `a` are not zero.  Unless two of these are positive and two are
negative the smaller arcs between the points do not cross. -/
theorem isTetrahedralData_of_relation (hv : ∀ i, ‖v i‖ = 1) {a : Fin 4 → ℝ} (ha : ∀ i, a i ≠ 0)
    (hr : ∀ c : Fin 4 → ℝ, ∑ i, c i • v i = 0 → ∃ r : ℝ, ∀ i, c i = r * a i)
    (hs : ∀ i j k l, [i, j, k, l].Nodup → 0 < a i → 0 < a j → a k < 0 → 0 < a l) :
    IsTetrahedralData v (shortMiddle v) := by
  have sum_pair (j k : Fin 4) (s t : ℝ) :
      ∑ i, (Pi.single j s + Pi.single k t : Fin 4 → ℝ) i • v i = s • v j + t • v k := by
    simp [add_smul, Finset.sum_add_distrib, Pi.single_apply]
  refine isTetrahedralData_shortMiddle hv fun j k l m s t s' t' hs0 ht0 hs0' ht0' e => ?_
  rw [← sub_eq_zero]
  set c : Fin 4 → ℝ := Pi.single j s + Pi.single k t - (Pi.single l s' + Pi.single m t') with hc
  obtain ⟨r, h8⟩ := hr c (by
    rw [← sub_eq_zero.2 e, ← sum_pair j k, ← sum_pair l m, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => sub_smul _ _ _)
  by_cases h6 : ∃ n, n ≠ j ∧ n ≠ k ∧ n ≠ l ∧ n ≠ m
  · -- a relation without one of the points is trivial
    obtain ⟨n, h6, h7, h9, h10⟩ := h6
    have h0 : c n = 0 := by simp [hc, h6, h7, h9, h10]
    have : r = 0 := (mul_eq_zero.1 ((h8 n).symm.trans h0)).resolve_right (ha n)
    exact funext fun i => by rw [h8 i, this, zero_mul, Pi.zero_apply]
  · have h7 : [j, k, l, m].Nodup := by
      clear * - h6
      decide +revert
    have h9 := h7
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h9
    obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6, -⟩ := h9
    have ej : s = r * a j := by simpa [hc, n1, n2, n3] using h8 j
    have ek : t = r * a k := by simpa [hc, n1, n4, n5, eq_comm] using h8 k
    have el : -s' = r * a l := by simpa [hc, n2, n4, n6, eq_comm] using h8 l
    have em : -t' = r * a m := by simpa [hc, n3, n5, n6, eq_comm] using h8 m
    have pos {b r : ℝ} (hr : 0 < r) (h : 0 ≤ b) {i : Fin 4} (e : b = r * a i) : 0 < a i :=
      (ha i).symm.lt_of_le (nonneg_of_mul_nonneg_right (e ▸ h) hr)
    have neg {b r : ℝ} (hr : 0 < r) (h : 0 ≤ b) {i : Fin 4} (e : -b = r * a i) : a i < 0 :=
      (ha i).lt_of_le (nonpos_of_mul_nonpos_right (e ▸ neg_nonpos.2 h) hr)
    rcases lt_trichotomy r 0 with hr0 | rfl | hr0
    · refine absurd (hs l m j k ?_ (pos (neg_pos.2 hr0) hs0' (by linarith))
        (pos (neg_pos.2 hr0) ht0' (by linarith)) (neg (neg_pos.2 hr0) hs0 (by linarith)))
        (neg (neg_pos.2 hr0) ht0 (by linarith)).not_gt
      exact List.nodup_append_comm (l₁ := [j, k]).1 h7
    · exact funext fun i => by rw [h8 i, zero_mul, Pi.zero_apply]
    · exact absurd (hs j k l m h7 (pos hr0 hs0 ej) (pos hr0 ht0 ek) (neg hr0 hs0' el))
        (neg hr0 ht0' em).not_gt

/-- The only linear relation between the corners of a regular tetrahedron is that their sum is
zero. -/
theorem exists_eq_of_sum_smul_corner {c : Fin 4 → ℝ} (h : ∑ i, c i • corner i = 0) :
    ∃ r, ∀ i, c i = r := by
  refine ⟨(∑ i, c i) / 4, fun j => ?_⟩
  have h1 : ∑ i, c i * (if i = j then (1 : ℝ) else -1 / 3) = 0 := by
    simpa [sum_inner, real_inner_smul_left, inner_corner] using congrArg (inner ℝ · (corner j)) h
  have h2 (i) : c i * (if i = j then (1 : ℝ) else -1 / 3) =
      (if i = j then 4 / 3 * c i else 0) - c i / 3 := by
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_univ j), ← Finset.sum_div] at h1
  linarith

/-- The corners of a regular tetrahedron are joined by the smaller arcs. -/
theorem isTetrahedralData_corner : IsTetrahedralData corner (shortMiddle corner) :=
  isTetrahedralData_of_relation norm_corner (a := fun _ => 1) (fun _ => one_ne_zero)
    (fun _ h => (exists_eq_of_sum_smul_corner h).imp fun _ h i => by rw [h i, mul_one])
    fun _ _ _ _ _ _ _ _ => one_pos

open FoamSphere in
/-- The north pole of the sphere and three points of the northern hemisphere about it. -/
def northVertex : Fin 4 → Space :=
  ![vec 0 0 1, vec (2 / 3) (2 / 3) (1 / 3), vec (2 / 3) (-2 / 3) (1 / 3), vec (-4 / 5) 0 (3 / 5)]

/-- **A point inside the triangle of three others** is joined to them, and they to each other, by
arcs that do not cross. -/
theorem isTetrahedralData_northVertex :
    IsTetrahedralData northVertex (shortMiddle northVertex) := by
  refine isTetrahedralData_of_relation (a := ![-5, 3, 3, 5]) (fun i => ?_) (fun i => ?_)
    (fun c h => ⟨c 3 / 5, fun i => ?_⟩) fun i j k l h _ _ hk => ?_
  · fin_cases i <;> norm_num [northVertex, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  · fin_cases i <;> norm_num
  · have h0 := congrArg (fun x : Space => x 0) h
    have h1 := congrArg (fun x : Space => x 1) h
    have h2 := congrArg (fun x : Space => x 2) h
    simp [Fin.sum_univ_four, northVertex] at h0 h1 h2
    fin_cases i <;> simp <;> linarith
  · have h1 (n : Fin 4) : n ≠ 0 → (0 : ℝ) < (![-5, 3, 3, 5] : Fin 4 → ℝ) n := by
      fin_cases n <;> norm_num
    obtain rfl : k = 0 := by
      by_contra hk0
      exact hk.not_gt (h1 k hk0)
    exact h1 l fun e => by simp [e] at h

/-- The origin is no point of their convex hull, which lies in the northern half of space. -/
theorem zero_notMem_convexHull_northVertex : (0 : Space) ∉ convexHull ℝ (range northVertex) := by
  have h : convexHull ℝ (range northVertex) ⊆ {x | 0 < x 2} := by
    refine convexHull_min ?_ (convex_halfSpace_gt (f := fun x : Space => x 2)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> norm_num [northVertex]
  exact fun h0 => lt_irrefl (0 : ℝ) (h h0)


end Supplements.FoamVertices
