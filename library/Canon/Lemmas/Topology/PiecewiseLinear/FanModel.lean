/-
An infinite fan of triangles in the plane, whose boundary is a line.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.EuclideanOrientation
import Canon.Manifold.Orientation
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The fan over the integers

The triangles with the apex `(0, 1)` over the segments from `(k, 0)` to `(k + 1, 0)`, `k` an
integer.  The side edges lie in two triangles, so the boundary is the line `y = 0`.

* `Geometry.SimplicialComplex.FanModel.complex`, `Geometry.SimplicialComplex.FanModel.lineHomeo`,
  `Geometry.SimplicialComplex.FanModel.fderiv_edge`.
-/

noncomputable section

namespace Geometry.SimplicialComplex.FanModel

open Set Function Topology
open scoped Classical

/-- The apex. -/
def apex : Fin 2 → ℝ :=
  ![0, 1]

/-- The integer points of the line. -/
def point (k : ℤ) : Fin 2 → ℝ :=
  ![(k : ℝ), 0]

/-- A triangle. -/
def tri (k : ℤ) : Finset (Fin 2 → ℝ) :=
  {apex, point k, point (k + 1)}

theorem point_injective : Injective point := fun k l h => by
  have : (k : ℝ) = l := by simpa [point] using congrFun h 0
  exact_mod_cast this

theorem apex_ne_point (k : ℤ) : apex ≠ point k := fun h => by
  simpa [apex, point] using congrFun h 1

theorem card_tri (k : ℤ) : (tri k).card = 3 :=
  Finset.card_eq_three.2
    ⟨_, _, _, apex_ne_point k, apex_ne_point _, point_injective.ne (by omega), rfl⟩

/-- The weight of a vertex in a point of the fan. -/
def weight (x v : Fin 2 → ℝ) : ℝ :=
  if v = apex then x 1 else max 0 ((1 - x 1) - |x 0 - v 0 * (1 - x 1)|)

theorem weight_eq {k : ℤ} {x : Fin 2 → ℝ} {w : (Fin 2 → ℝ) → ℝ}
    (h0 : ∀ v ∈ tri k, 0 ≤ w v) (h1 : ∑ v ∈ tri k, w v = 1)
    (hx : ∑ v ∈ tri k, w v • v = x) (v : Fin 2 → ℝ) :
    (if v ∈ tri k then w v else 0) = weight x v ∨ v ≠ apex ∧ ∀ j, v ≠ point j := by
  have hk := point_injective.ne (show k ≠ k + 1 by omega)
  rw [tri, Finset.sum_insert (by simp [apex_ne_point]), Finset.sum_pair hk] at h1 hx
  have e0 := congrFun hx 0
  have e1 := congrFun hx 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, show apex 0 = (0 : ℝ) from rfl,
    show apex 1 = (1 : ℝ) from rfl, show ∀ i, point i 0 = (i : ℝ) from fun _ => rfl,
    show ∀ i, point i 1 = (0 : ℝ) from fun _ => rfl, mul_zero, zero_add, mul_one, add_zero]
    at e0 e1
  push_cast at e0
  have hb := h0 _ (show point k ∈ tri k by simp [tri])
  have hc := h0 _ (show point (k + 1) ∈ tri k by simp [tri])
  rcases eq_or_ne v apex with rfl | hv
  · left
    rw [if_pos (by simp [tri]), weight, if_pos rfl, ← e1]
  by_cases hj : ∃ j, v = point j
  · obtain ⟨j, rfl⟩ := hj
    left
    rw [weight, if_neg hv, show point j 0 = (j : ℝ) from rfl]
    set b := w (point k)
    set c := w (point (k + 1))
    have hbc : 1 - x 1 = b + c := by
      linarith
    have hx0 : x 0 = b * k + c * (k + 1) := by linarith
    rw [hbc, hx0]
    rcases lt_trichotomy j k with h | rfl | h
    · rw [if_neg]
      · symm
        refine max_eq_left ?_
        have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
        rw [abs_of_nonneg (by nlinarith)]
        nlinarith
      · simp [tri, point_injective.eq_iff, (apex_ne_point j).symm, h.ne,
          (show j ≠ k + 1 by omega)]
    · rw [if_pos (by simp [tri]), show b * (j : ℝ) + c * (j + 1) - j * (b + c) = c by ring,
        abs_of_nonneg hc, add_sub_cancel_right, max_eq_right hb]
    · rcases eq_or_ne j (k + 1) with rfl | h'
      · rw [if_pos (by simp [tri])]
        push_cast
        rw [show b * (k : ℝ) + c * (k + 1) - (k + 1) * (b + c) = -b by ring, abs_neg,
          abs_of_nonneg hb, add_sub_cancel_left, max_eq_right hc]
      · rw [if_neg]
        · symm
          refine max_eq_left ?_
          have : (k : ℝ) + 2 ≤ j := by exact_mod_cast (show k + 2 ≤ j by omega)
          rw [abs_of_nonpos (by nlinarith)]
          nlinarith
        · simp [tri, point_injective.eq_iff, (apex_ne_point j).symm, h.ne', h']
  · exact .inr ⟨hv, fun j h => hj ⟨j, h⟩⟩

/-- A point of a triangle is a combination with the weights `weight x`. -/
theorem mem_hull_iff {k : ℤ} {s : Finset (Fin 2 → ℝ)} (hs : s ⊆ tri k) {x : Fin 2 → ℝ}
    (hx : x ∈ convexHull ℝ (s : Set (Fin 2 → ℝ))) :
    (∑ v ∈ tri k, weight x v = 1 ∧ ∑ v ∈ tri k, weight x v • v = x) ∧
      (∀ v ∈ tri k, 0 ≤ weight x v) ∧
        (∀ j, point j ∉ s → weight x (point j) = 0) ∧ (apex ∉ s → weight x apex = 0) := by
  obtain ⟨w, h0, h1, hw⟩ := Finset.mem_convexHull'.1 hx
  let w' : (Fin 2 → ℝ) → ℝ := fun v => if v ∈ s then w v else 0
  have hsum : ∑ v ∈ tri k, w' v = 1 := by
    rw [← h1, ← Finset.sum_subset hs (fun v _ hv => if_neg hv)]
    exact Finset.sum_congr rfl fun v hv => if_pos hv
  have hcomb : ∑ v ∈ tri k, w' v • v = x := by
    rw [← hw, ← Finset.sum_subset hs (fun v _ hv => by simp [w', hv])]
    exact Finset.sum_congr rfl fun v hv => by simp [w', hv]
  have hw0 : ∀ v ∈ tri k, 0 ≤ w' v := fun v _ => by
    by_cases h : v ∈ s
    · simpa [w', h] using h0 v h
    · simp [w', h]
  have key : ∀ v, (v = apex ∨ ∃ j, v = point j) →
      (if v ∈ tri k then w' v else 0) = weight x v := fun v hv =>
    (weight_eq hw0 hsum hcomb v).resolve_right fun ⟨h, h'⟩ =>
      hv.elim h fun ⟨j, hj⟩ => h' j hj
  have hmem : ∀ v ∈ tri k, w' v = weight x v := fun v hv => by
    have h := key v (by
      simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      exacts [.inl rfl, .inr ⟨_, rfl⟩, .inr ⟨_, rfl⟩])
    rwa [if_pos hv] at h
  refine ⟨⟨?_, ?_⟩, fun v hv => hmem v hv ▸ hw0 v hv, fun j hj => ?_, fun ha => ?_⟩
  · rw [← hsum]; exact Finset.sum_congr rfl fun v hv => (hmem v hv).symm
  · conv_rhs => rw [← hcomb]
    exact Finset.sum_congr rfl fun v hv => by rw [hmem v hv]
  · rw [← key _ (.inr ⟨j, rfl⟩)]; simp [w', hj]
  · rw [← key _ (.inl rfl)]; simp [w', ha]

/-- The fan. -/
def complex : SimplicialComplex ℝ (Fin 2 → ℝ) where
  faces := {s | s.Nonempty ∧ ∃ k, s ⊆ tri k}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, hs.2.imp fun _ h => Finset.Subset.trans hts h⟩⟩
  indep := by
    rintro s ⟨-, k, hs⟩
    refine AffineIndependent.mono (t := ↑(tri k)) ?_ (Finset.coe_subset.2 hs)
    rw [show ((tri k : Finset _) : Set (Fin 2 → ℝ)) = range ![apex, point k, point (k + 1)] by
      ext v; simp [tri]; tauto]
    refine AffineIndependent.range ((affineIndependent_iff_of_fintype _ _).2 fun w hw hp => ?_)
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at hp
    have e0 := congrFun hp 0
    have e1 := congrFun hp 1
    simp [Fin.sum_univ_three, apex, point] at e0 e1
    rw [Fin.sum_univ_three] at hw
    have h12 : w 1 + w 2 = 0 := by linarith
    have h2 : w 2 = 0 := by linear_combination e0 - (k : ℝ) * h12
    intro i
    fin_cases i <;> simp <;> linarith
  inter_subset_convexHull := by
    rintro s t ⟨-, k, hs⟩ ⟨-, l, ht⟩ x ⟨hxs, hxt⟩
    obtain ⟨⟨h1, hcomb⟩, h0, -, -⟩ := mem_hull_iff hs hxs
    obtain ⟨-, -, hsp, hsa⟩ := mem_hull_iff hs hxs
    obtain ⟨-, -, htp, hta⟩ := mem_hull_iff ht hxt
    have hz : ∀ v ∈ tri k, v ∉ s ∩ t → weight x v = 0 := fun v hv hn => by
      simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hv
      rw [Finset.mem_inter, not_and_or] at hn
      rcases hv with rfl | rfl | rfl
      · exact hn.elim hsa hta
      · exact hn.elim (hsp _) (htp _)
      · exact hn.elim (hsp _) (htp _)
    rw [← Finset.coe_inter, Finset.mem_convexHull']
    have hsub : s ∩ t ⊆ tri k := Finset.inter_subset_left.trans hs
    refine ⟨weight x, fun v hv => h0 v (hsub hv), ?_, ?_⟩
    · rw [Finset.sum_subset hsub hz]; exact h1
    · rw [Finset.sum_subset hsub fun v hv hn => by rw [hz v hv hn, zero_smul]]; exact hcomb

theorem eq_tri_of_card {w : Finset (Fin 2 → ℝ)} (hw : w ∈ complex.faces) (h : w.card = 3) :
    ∃ k, w = tri k :=
  hw.2.imp fun k hk => Finset.eq_of_subset_of_card_le hk (by rw [card_tri, h])

theorem point_mem_tri {i k : ℤ} (h : point i ∈ tri k) : i = k ∨ i = k + 1 := by
  simp only [tri, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h
  exacts [absurd h (apex_ne_point i).symm, .inl (point_injective h), .inr (point_injective h)]

theorem base_mem_boundary (k : ℤ) : {point k, point (k + 1)} ∈ (complex.boundary 2).faces := by
  have hu : ({point k, point (k + 1)} : Finset (Fin 2 → ℝ)) ⊆ tri k := by
    intro v; simp [tri]; tauto
  have hf : {point k, point (k + 1)} ∈ complex.faces := ⟨by simp, k, hu⟩
  refine ⟨hf, _, hf, subset_rfl, Finset.card_pair (point_injective.ne (by omega)), tri k,
    ⟨⟨by simp [tri], k, subset_rfl⟩, hu, card_tri k⟩, fun w ⟨hw, huw, hc⟩ => ?_⟩
  obtain ⟨l, rfl⟩ := eq_tri_of_card hw hc
  have h1 := point_mem_tri (huw (show point k ∈ _ by simp))
  have h2 := point_mem_tri (huw (show point (k + 1) ∈ _ by simp))
  obtain rfl : l = k := by omega
  rfl

/-- The boundary consists of segments of the line. -/
theorem boundary_subset {t : Finset (Fin 2 → ℝ)} (ht : t ∈ (complex.boundary 2).faces) :
    ∃ k, t ⊆ {point k, point (k + 1)} := by
  obtain ⟨-, u, ⟨-, k, huk⟩, htu, hcard, w, -, huniq⟩ := ht
  by_cases ha : apex ∈ u
  · exfalso
    obtain ⟨v, hv⟩ : ∃ v, u.erase apex = {v} :=
      Finset.card_eq_one.1 (by rw [Finset.card_erase_of_mem ha, hcard])
    have hvu : v ∈ u ∧ v ≠ apex := by
      have := Finset.mem_singleton_self v
      rw [← hv, Finset.mem_erase] at this
      exact ⟨this.2, this.1⟩
    obtain ⟨i, rfl⟩ : ∃ i, v = point i := by
      have := huk hvu.1
      simp only [tri, Finset.mem_insert, Finset.mem_singleton, hvu.2, false_or] at this
      rcases this with h | h <;> exact ⟨_, h⟩
    have hu : u = {apex, point i} := by rw [← Finset.insert_erase ha, hv]
    have hsub : ∀ l, i = l ∨ i = l + 1 → u ⊆ tri l := fun l hl => by
      rw [hu]; intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> rcases hl with rfl | rfl <;> simp [tri]
    have h1 := huniq (tri i) ⟨⟨by simp [tri], i, subset_rfl⟩, hsub i (.inl rfl), card_tri i⟩
    have h2 := huniq (tri (i - 1))
      ⟨⟨by simp [tri], i - 1, subset_rfl⟩, hsub (i - 1) (.inr (by omega)), card_tri _⟩
    have := point_mem_tri (show point (i + 1) ∈ tri (i - 1) by rw [h2, ← h1]; simp [tri])
    omega
  · refine ⟨k, htu.trans fun z hz => ?_⟩
    have := huk hz
    simp only [tri, Finset.mem_insert, Finset.mem_singleton] at this ⊢
    exact this.resolve_left fun h => ha (h ▸ hz)

theorem boundary_space : (complex.boundary 2).space = {x | x 1 = 0} := by
  ext x
  constructor
  · intro hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 hx
    obtain ⟨k, hk⟩ := boundary_subset ht
    refine convexHull_min (t := {z : Fin 2 → ℝ | z 1 = 0}) (fun z hz => ?_)
      ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).ker.convex) hxt
    have := hk hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> rfl
  · intro hx
    refine mem_space_iff.2 ⟨_, base_mem_boundary ⌊x 0⌋, ?_⟩
    rw [Finset.coe_pair, convexHull_pair]
    refine ⟨1 - Int.fract (x 0), Int.fract (x 0), by linarith [Int.fract_lt_one (x 0)],
      Int.fract_nonneg _, by ring, ?_⟩
    funext l
    fin_cases l
    · show (1 - Int.fract (x 0)) * ((⌊x 0⌋ : ℤ) : ℝ) + Int.fract (x 0) * ((⌊x 0⌋ + 1 : ℤ) : ℝ) = x 0
      rw [Int.fract]; push_cast; ring
    · show (1 - Int.fract (x 0)) * 0 + Int.fract (x 0) * 0 = x 1
      rw [show x 1 = 0 from hx]; ring

/-- The boundary is the line. -/
def lineHomeo : (complex.boundary 2).space ≃ₜ ℝ where
  toFun x := (x : Fin 2 → ℝ) 0
  invFun t := ⟨![t, 0], by rw [boundary_space]; rfl⟩
  left_inv x := by
    have hx : (x : Fin 2 → ℝ) 1 = 0 := boundary_space.subset x.2
    ext l
    fin_cases l
    · rfl
    · exact hx.symm
  right_inv _ := rfl
  continuous_toFun := (continuous_apply 0).comp continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun l => by
    fin_cases l <;> simp <;> fun_prop) fun _ => boundary_space.superset rfl

@[simp] theorem lineHomeo_apply (x : (complex.boundary 2).space) :
    lineHomeo x = (x : Fin 2 → ℝ) 0 := rfl

/-- An ordered boundary edge lists neighbours on the line. -/
theorem exists_eq_points {u : Fin 2 → Fin 2 → ℝ} (hu : (complex.boundary 2).IsOrderedFace u) :
    ∃ k : ℤ, (u 0 = point k ∧ u 1 = point (k + 1)) ∨ (u 0 = point (k + 1) ∧ u 1 = point k) := by
  obtain ⟨k, hk⟩ := boundary_subset hu.2
  have h0 := hk (Finset.mem_image_of_mem u (Finset.mem_univ 0))
  have h1 := hk (Finset.mem_image_of_mem u (Finset.mem_univ 1))
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1
  have hne : u 0 ≠ u 1 := hu.1.ne (by decide)
  refine ⟨k, ?_⟩
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · exact .inl ⟨h0, h1⟩
  · exact .inr ⟨h0, h1⟩
  · exact absurd (h0.trans h1.symm) hne

/-- The sign of a listing with a boundary edge last is the sign of the edge along the line. -/
theorem toFun_cons {a : Fin 2 → ℝ} {u : Fin 2 → Fin 2 → ℝ}
    (hu : (complex.boundary 2).IsOrderedFace u)
    (ha : complex.IsOrderedFace (Fin.cons a u : Fin 3 → Fin 2 → ℝ)) :
    (euclideanOrientation complex).toFun (Fin.cons a u) = 1 ↔ u 0 0 < u 1 0 := by
  obtain ⟨k, hk⟩ := exists_eq_points hu
  obtain ⟨l, hl⟩ := eq_tri_of_card ha.2 (by
    rw [Finset.card_image_of_injective _ ha.1]; rfl)
  have hmem : ∀ i, (Fin.cons a u : Fin 3 → Fin 2 → ℝ) i ∈ tri l := fun i =>
    hl ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have haeq : a = apex := by
    have h0 : a ∈ tri l := hmem 0
    have h1 : u 0 ∈ tri l := hmem 1
    have h2 : u 1 ∈ tri l := hmem 2
    have hlk : l = k := by
      rcases hk with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;>
        (have := point_mem_tri (e0 ▸ h1); have := point_mem_tri (e1 ▸ h2); omega)
    subst hlk
    have n0 : a ≠ u 0 := fun h => absurd (@ha.1 0 1 h) (by decide)
    have n1 : a ≠ u 1 := fun h => absurd (@ha.1 0 2 h) (by decide)
    simp only [tri, Finset.mem_insert, Finset.mem_singleton] at h0
    rcases h0 with h | h | h
    · exact h
    all_goals rcases hk with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;>
      first | exact absurd (h.trans e0.symm) n0 | exact absurd (h.trans e1.symm) n1
  have hdet : rowsDet (Fin.cons a u : Fin 3 → Fin 2 → ℝ) = u 1 0 - u 0 0 := by
    have e : u 0 1 = 0 ∧ u 1 1 = 0 := by
      rcases hk with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [h, h', point]
    subst haeq
    have d0 : (Fin.cons apex u : Fin 3 → Fin 2 → ℝ) 2 = u 1 := rfl
    rw [rowsDet, Matrix.det_fin_three]
    simp only [Matrix.of_apply, d0, Fin.cons_zero, Fin.cons_one,
      show ∀ v : Fin 2 → ℝ, (Fin.cons 1 v : Fin 3 → ℝ) 2 = v 1 from fun _ => rfl,
      e.1, e.2, show apex 0 = (0 : ℝ) from rfl, show apex 1 = (1 : ℝ) from rfl]
    ring
  constructor
  · intro h
    have := euclideanOrientation_apply ha
    rw [h, hdet, Int.cast_one, one_mul] at this
    linarith
  · intro h
    show (if complex.IsOrderedFace _ then if 0 < rowsDet _ then (1 : ℤ) else -1 else 0) = 1
    rw [if_pos ha, if_pos (by rw [hdet]; linarith)]

/-! ### The line -/

open Module
open scoped Manifold ContDiff

/-- The standard basis of the line. -/
def lineBasis : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ :=
  (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)

/-- The standard orientation of the line. -/
def lineOrientation : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) lineBasis.orientation

theorem lineBasis_apply (i : Fin (finrank ℝ ℝ)) : lineBasis i = 1 := by
  simp [lineBasis]

/-- A basis of the line is positive exactly when its vector is. -/
theorem orientation_eq_iff (b : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ) {c : ℝ} (hb : ∀ i, b i = c) :
    b.orientation = lineBasis.orientation ↔ 0 < c := by
  have : Subsingleton (Fin (finrank ℝ ℝ)) := by rw [finrank_self]; infer_instance
  let i : Fin (finrank ℝ ℝ) := ⟨0, by simp⟩
  rw [eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_apply,
    Matrix.det_eq_elem_of_subsingleton _ i, Basis.toMatrix_apply, hb]
  have : lineBasis.repr c i = c := by
    have h : lineBasis.repr (c • lineBasis i) i = c := by
      rw [map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul,
        mul_one]
    rwa [lineBasis_apply, smul_eq_mul, mul_one] at h
  rw [this]

theorem orientation_eq_neg_iff (b : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ) {c : ℝ} (hb : ∀ i, b i = c) :
    b.orientation = -lineBasis.orientation ↔ c < 0 := by
  have hc : c ≠ 0 := hb ⟨0, by simp⟩ ▸ b.ne_zero _
  rcases Basis.orientation_eq_or_eq_neg lineBasis b.orientation with h | h
  · have := (orientation_eq_iff b hb).1 h
    exact iff_of_false (fun h' => Module.Ray.ne_neg_self lineBasis.orientation (h.symm.trans h'))
      (not_lt.2 this.le)
  · refine iff_of_true h (lt_of_le_of_ne (not_lt.1 fun h' => ?_) hc)
    exact Module.Ray.ne_neg_self lineBasis.orientation
      (((orientation_eq_iff b hb).2 h').symm.trans h)

/-- The middle of the segment from `0` to `1`. -/
def middle : (complex.boundary 2).space :=
  ⟨![1 / 2, 0], boundary_space.superset rfl⟩

/-- A base edge, listed in one of the two orders. -/
theorem edge_listing :
    ∀ u ∈ ({![point 0, point 1], ![point 1, point 0]} : Set (Fin 2 → Fin 2 → ℝ)),
      (complex.boundary 2).IsOrderedFace u ∧
        complex.IsOrderedFace (Fin.cons apex u : Fin 3 → Fin 2 → ℝ) ∧
          (middle : Fin 2 → ℝ) ∈ convexHull ℝ (range u) := by
  have hmid : (middle : Fin 2 → ℝ) ∈ convexHull ℝ {point 0, point 1} := by
    rw [convexHull_pair]
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext l
    fin_cases l <;> simp [middle, point]
  intro u hu
  have hset : range u = {point 0, point 1} ∧ Injective u := by
    have h01 := point_injective.ne (show (0 : ℤ) ≠ 1 by decide)
    rcases hu with rfl | rfl <;> refine ⟨by simp [Set.pair_comm], fun i j h => ?_⟩ <;>
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have himg : Finset.univ.image u = {point 0, point 1} :=
    Finset.coe_injective (by simpa using hset.1)
  refine ⟨⟨hset.2, himg ▸ base_mem_boundary 0⟩,
    ⟨Fin.cons_injective_iff.2 ⟨fun h => ?_, hset.2⟩,
      ⟨Finset.univ_nonempty.image _, 0, fun v hv => ?_⟩⟩,
    hset.1 ▸ hmid⟩
  · rw [hset.1] at h
    rcases h with h | h <;> exact apex_ne_point _ h
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [tri]
    · have : u j ∈ range u := mem_range_self j
      rw [hset.1] at this
      rcases this with h | h
      · simp [Fin.cons_succ, h, tri]
      · rw [Set.mem_singleton_iff] at h
        simp [Fin.cons_succ, h, tri]

/-- A smooth extension of the projection from the segment has derivative `1` along it. -/
theorem fderiv_edge {g : (Fin 2 → ℝ) → ℝ} {U : Set (Fin 2 → ℝ)}
    (hU : U ∈ 𝓝 (middle : Fin 2 → ℝ)) (hg : ContDiffOn ℝ ∞ g U)
    (heq : ∀ y : (complex.boundary 2).space,
      (y : Fin 2 → ℝ) ∈ U ∩ convexHull ℝ {point 0, point 1} → g y = (y : Fin 2 → ℝ) 0) :
    fderiv ℝ g middle (point 1 - point 0) = 1 := by
  let e : Fin 2 → ℝ := point 1 - point 0
  let γ : ℝ → Fin 2 → ℝ := fun s => (middle : Fin 2 → ℝ) + s • e
  have hγ : HasDerivAt γ e 0 := by
    have h := (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) e).const_add (middle : Fin 2 → ℝ)
    rwa [one_smul] at h
  have hd : DifferentiableAt ℝ g middle := (hg.contDiffAt hU).differentiableAt (by simp)
  have h0 : γ 0 = middle := by simp [γ]
  have hf : HasFDerivAt g (fderiv ℝ g middle) (γ 0) := by
    rw [h0]; exact hd.hasFDerivAt
  have hcomp : HasDerivAt (g ∘ γ) (fderiv ℝ g middle e) 0 := hf.comp_hasDerivAt (0 : ℝ) hγ
  have hev : g ∘ γ =ᶠ[𝓝 0] fun s : ℝ => 1 / 2 + s := by
    have hnear : γ ⁻¹' U ∈ 𝓝 (0 : ℝ) := hγ.continuousAt.preimage_mem_nhds (h0.symm ▸ hU)
    filter_upwards [hnear, Icc_mem_nhds (show (-(1 / 2) : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num)] with s hs hI
    have hmem : γ s ∈ convexHull ℝ ({point 0, point 1} : Set (Fin 2 → ℝ)) := by
      rw [convexHull_pair]
      refine ⟨1 / 2 - s, 1 / 2 + s, by linarith [hI.2], by linarith [hI.1], by ring, ?_⟩
      funext l
      fin_cases l <;> simp [γ, e, middle, point]
    have hb : γ s ∈ (complex.boundary 2).space :=
      boundary_space.superset (by simp [γ, e, middle, point])
    refine (heq ⟨γ s, hb⟩ ⟨hs, hmem⟩).trans ?_
    simp [γ, e, middle, point]
  have h1 : HasDerivAt (fun s : ℝ => 1 / 2 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
  exact hcomp.unique (h1.congr_of_eventuallyEq hev)

end Geometry.SimplicialComplex.FanModel
