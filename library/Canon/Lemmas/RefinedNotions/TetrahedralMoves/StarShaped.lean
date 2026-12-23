/-
Two truncated bodies with one boundary, both star-shaped.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.Lattice

/-!
# Two coordinate systems of a truncated bipyramid

Let `A` and `B` be complementary faces of a simplex.  The joins of `A` with the faces of the
boundary of `B` and the joins of `B` with those of `A` are balls with one boundary sphere, the join
of the two boundaries.  Both are cones on this sphere, the one from the centre of `A` and the other
from that of `B`.  Where the corners at some vertices are cut off they stay star-shaped, and scaling
along the rays carries the one truncated ball onto the other.  For a simplex with five vertices this
is how two tetrahedra with a common triangle and three tetrahedra around an edge fill one bipyramid.

## Main results

* `RefinedNotions.TetrahedralMoves.exchange_exchange`, `exchange_eq_self`, `continuousOn_exchange`: the
  two bodies are homeomorphic by a map that is the identity on their common boundary.
-/

open Finset Set Filter Topology

noncomputable section

namespace RefinedNotions.TetrahedralMoves

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The cone from the centre of the face `A`, truncated at the vertices `v` with `I v`: the points
of the simplex with a vanishing coordinate outside `A` and with `x v ≤ 2 / 3` at these vertices. -/
def body (I : V → Prop) (A : Finset V) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ (∃ v ∉ A, x v = 0) ∧ ∀ v, I v → x v ≤ 2 / 3}

/-- The vectors from the centre of the face `A` to the points of the cone. -/
def rays (A : Finset V) : Set (V → ℝ) :=
  {p | (∀ v, 0 ≤ p v) ∧ (∃ v ∈ A, p v = 0) ∧ ∃ v ∉ A, p v = 0}

/-- The centre of the face with the vertices `A`. -/
def centre (A : Finset V) (v : V) : ℝ :=
  if v ∈ A then (A.card : ℝ)⁻¹ else 0

open Classical in
/-- How far the vector `p` from the centre of `A` reaches beyond the cut at the vertex `v`. -/
def excess (I : V → Prop) (A : Finset V) (p : V → ℝ) (v : V) : ℝ :=
  if I v then max 0 (p v - 2 / 3 * ∑ w, p w) / (2 / 3 - centre A v) else 0

/-- The least factor by which the truncated body contains the vector `p` from the centre of `A`. -/
def size (I : V → Prop) (A : Finset V) (p : V → ℝ) : ℝ :=
  ∑ v, p v + ∑ v, excess I A p v

/-- The vector of a point from the centre of the face `A`. -/
def toRay (A : Finset V) (hA : A.Nonempty) (x : V → ℝ) (v : V) : ℝ :=
  x v - if v ∈ A then A.inf' hA x else 0

/-- The point at a vector from the centre of the face `A`. -/
def ofRay (A : Finset V) (p : V → ℝ) (v : V) : ℝ :=
  p v + (1 - ∑ w, p w) * centre A v

variable {I : V → Prop} {A B : Finset V}

omit [Fintype V] in
theorem centre_nonneg (v : V) : 0 ≤ centre A v := by
  unfold centre
  split_ifs <;> positivity

omit [Fintype V] in
theorem centre_lt (hA : 2 ≤ A.card) (v : V) : centre A v < 2 / 3 := by
  unfold centre
  split_ifs
  · have : ((A.card : ℝ))⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos (by exact_mod_cast hA)
    linarith
  · norm_num

theorem excess_nonneg (hA : 2 ≤ A.card) (p : V → ℝ) (v : V) : 0 ≤ excess I A p v := by
  unfold excess
  split_ifs
  · exact div_nonneg (le_max_left _ _) (sub_pos.2 (centre_lt hA v)).le
  · exact le_rfl

theorem excess_eq_zero {p : V → ℝ} {v : V} (h : p v ≤ 2 / 3 * ∑ w, p w) : excess I A p v = 0 := by
  unfold excess
  rw [max_eq_left (by linarith), zero_div, ite_self]

theorem continuous_size : Continuous (size I A) := by
  refine (by fun_prop : Continuous fun p : V → ℝ => ∑ v, p v).add
    (continuous_finsetSum _ fun v _ => ?_)
  unfold excess
  split_ifs <;> fun_prop

theorem size_smul {r : ℝ} (hr : 0 ≤ r) (p : V → ℝ) : size I A (r • p) = r * size I A p := by
  have h : ∑ v, (r • p) v = r * ∑ v, p v := by simp [Finset.mul_sum]
  have h' (v : V) : excess I A (r • p) v = r * excess I A p v := by
    rw [excess, excess, h]
    split_ifs
    · rw [← mul_div_assoc, mul_max_of_nonneg _ _ hr, mul_zero, Pi.smul_apply, smul_eq_mul]
      ring_nf
    · simp
  simp only [size, h, h', mul_add, Finset.mul_sum]

theorem le_size (hA : 2 ≤ A.card) (p : V → ℝ) : ∑ v, p v ≤ size I A p :=
  le_add_of_nonneg_right (sum_nonneg fun v _ => excess_nonneg hA p v)

/-- On vectors without negative coordinates both sizes are comparable to the sum. -/
theorem exists_size_le (hA : 2 ≤ A.card) :
    ∃ C, ∀ p : V → ℝ, (∀ v, 0 ≤ p v) → size I A p ≤ C * ∑ v, p v := by
  refine ⟨1 + ∑ v, (2 / 3 - centre A v)⁻¹, fun p hp => ?_⟩
  rw [size, add_mul, one_mul, Finset.sum_mul]
  refine add_le_add_right (sum_le_sum fun v _ => ?_) _
  have h0 : 0 ≤ ∑ v, p v := sum_nonneg fun v _ => hp v
  have hc := inv_nonneg.2 (sub_pos.2 (centre_lt hA v)).le
  unfold excess
  split_ifs
  · rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left (max_le h0 ?_) hc
    linarith [single_le_sum (fun w _ => hp w) (mem_univ v)]
  · positivity

omit [Fintype V] in
theorem continuous_toRay (hA : A.Nonempty) : Continuous (toRay A hA) := by
  refine continuous_pi fun v => ?_
  unfold toRay
  split_ifs
  · exact (continuous_apply v).sub (Continuous.finset_inf'_apply hA fun i _ => continuous_apply i)
  · fun_prop

theorem continuous_ofRay : Continuous (ofRay A) := by
  unfold ofRay
  fun_prop

theorem sum_toRay (hA : A.Nonempty) {x : V → ℝ} (hx : ∑ v, x v = 1) :
    ∑ v, toRay A hA x v = 1 - A.card * A.inf' hA x := by
  simp [toRay, sum_sub_distrib, hx, Finset.sum_ite_mem]

theorem ofRay_toRay (hA : A.Nonempty) {x : V → ℝ} (hx : ∑ v, x v = 1) :
    ofRay A (toRay A hA x) = x := by
  have : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  ext v
  rw [ofRay, sum_toRay hA hx, toRay, centre]
  split_ifs
  · field_simp
    ring
  · ring

theorem toRay_ofRay (hA : A.Nonempty) {p : V → ℝ} (hp : p ∈ rays A) :
    toRay A hA (ofRay A p) = p := by
  obtain ⟨h0, ⟨a, ha, hpa⟩, -⟩ := hp
  have : A.inf' hA (ofRay A p) = (1 - ∑ w, p w) * (A.card : ℝ)⁻¹ := by
    refine le_antisymm ((inf'_le _ ha).trans ?_) (le_inf' _ _ fun v hv => ?_)
    · simp [ofRay, centre, ha, hpa]
    · simp [ofRay, centre, hv, h0 v]
  ext v
  rw [toRay, this, ofRay, centre]
  split_ifs <;> ring

theorem toRay_mem (hA : A.Nonempty) {x : V → ℝ} (hx : x ∈ body I A) : toRay A hA x ∈ rays A := by
  obtain ⟨h0, h1, ⟨v, hv, hxv⟩, -⟩ := hx
  refine ⟨fun w => ?_, ?_, v, hv, by simp [toRay, hv, hxv]⟩
  · rw [toRay]
    split_ifs with hw
    · exact sub_nonneg.2 (inf'_le _ hw)
    · simpa using h0 w
  · obtain ⟨a, ha, h⟩ := exists_mem_eq_inf' hA x
    exact ⟨a, ha, by simp [toRay, ha, h]⟩

theorem size_toRay_le (hA : A.Nonempty) (hA' : 2 ≤ A.card) {x : V → ℝ} (hx : x ∈ body I A) :
    size I A (toRay A hA x) ≤ 1 := by
  obtain ⟨h0, -, -⟩ := toRay_mem hA hx
  have hs := sum_toRay hA hx.2.1
  have he := ofRay_toRay hA hx.2.1
  have hm : 0 ≤ A.card * A.inf' hA x :=
    mul_nonneg (Nat.cast_nonneg _) (le_inf' _ _ fun v _ => hx.1 v)
  set p := toRay A hA x
  suffices h : ∑ v, excess I A p v ≤ 1 - ∑ v, p v by
    rw [size]
    linarith
  by_cases h : ∃ v, 2 / 3 * ∑ w, p w < p v
  · obtain ⟨v, hlt⟩ := h
    have hc := centre_lt hA' v
    rw [sum_eq_single v, excess]
    · split_ifs with hv
      · have := hx.2.2.2 v hv
        rw [← he, ofRay] at this
        rw [div_le_iff₀ (by linarith)]
        exact max_le (mul_nonneg (by linarith) (by linarith)) (by linarith)
      · linarith
    · intro w _ hwv
      have : p w + p v ≤ ∑ u, p u := by
        rw [← sum_pair hwv]
        exact sum_le_univ_sum_of_nonneg h0
      exact excess_eq_zero (by linarith [h0 w])
    · simp
  · push Not at h
    rw [sum_eq_zero fun v _ => excess_eq_zero (h v)]
    linarith

theorem ofRay_mem (hA : 2 ≤ A.card) {p : V → ℝ} (hp : p ∈ rays A) (h1 : size I A p ≤ 1) :
    ofRay A p ∈ body I A := by
  have hs := (le_size (I := I) hA p).trans h1
  obtain ⟨h0, -, v, hv, hpv⟩ := hp
  refine ⟨fun w => add_nonneg (h0 w) (mul_nonneg (by linarith) (centre_nonneg w)), ?_,
    ⟨v, hv, by simp [ofRay, centre, hv, hpv]⟩, fun w hw => ?_⟩
  · have : (A.card : ℝ) ≠ 0 := by positivity
    simp only [ofRay, centre, sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_mem,
      Finset.univ_inter, sum_const, nsmul_eq_mul]
    field_simp
    ring
  · have hc := centre_lt hA w
    have := single_le_sum (fun u _ => excess_nonneg (I := I) hA p u) (mem_univ w)
    have : excess I A p w ≤ 1 - ∑ u, p u := by
      rw [size] at h1
      linarith
    rw [excess, if_pos hw, div_le_iff₀ (by linarith)] at this
    have := (le_max_right _ _).trans this
    rw [ofRay]
    linarith

/-- The point of the second body that corresponds to the point `x` of the first: the vector from the
centre is scaled in the ratio of the two bodies. -/
def exchange (I : V → Prop) (A B : Finset V) (hA : A.Nonempty) (x : V → ℝ) : V → ℝ :=
  ofRay B ((size I A (toRay A hA x) / size I B (toRay A hA x)) • toRay A hA x)

omit [Fintype V] [DecidableEq V] in
theorem rays_eq (h : ∀ v, v ∈ B ↔ v ∉ A) : rays B = rays A := by
  ext p
  simp only [rays, h, not_not, Set.mem_ofPred_eq]
  tauto

omit [Fintype V] [DecidableEq V] in
theorem smul_mem_rays {r : ℝ} (hr : 0 ≤ r) {p : V → ℝ} (hp : p ∈ rays A) : r • p ∈ rays A := by
  obtain ⟨h0, ⟨v, hv, h1⟩, w, hw, h2⟩ := hp
  exact ⟨fun u => mul_nonneg hr (h0 u), ⟨v, hv, by simp [h1]⟩, w, hw, by simp [h2]⟩

theorem size_pos (hB : 2 ≤ B.card) {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) (h : p ≠ 0) :
    0 < size I B p := by
  refine lt_of_lt_of_le ?_ (le_size hB p)
  obtain ⟨v, hv⟩ := Function.ne_iff.1 h
  exact sum_pos' (fun w _ => hp w) ⟨v, mem_univ v, (hp v).lt_of_ne' hv⟩

/-- The vector of the corresponding point. -/
theorem toRay_exchange (h : ∀ v, v ∈ B ↔ v ∉ A) (hA : A.Nonempty) (hB : B.Nonempty)
    (hA' : 2 ≤ A.card) (hB' : 2 ≤ B.card) {x : V → ℝ} (hx : x ∈ body I A) :
    exchange I A B hA x ∈ body I B ∧ toRay B hB (exchange I A B hA x) =
      (size I A (toRay A hA x) / size I B (toRay A hA x)) • toRay A hA x := by
  have hp := toRay_mem hA hx
  have h0 : 0 ≤ ∑ v, toRay A hA x v := sum_nonneg fun v _ => hp.1 v
  have hr : 0 ≤ size I A (toRay A hA x) / size I B (toRay A hA x) :=
    div_nonneg (h0.trans (le_size hA' _)) (h0.trans (le_size hB' _))
  have hq := rays_eq h ▸ smul_mem_rays hr hp
  refine ⟨ofRay_mem hB' hq ?_, toRay_ofRay hB hq⟩
  rw [size_smul hr]
  rcases eq_or_ne (toRay A hA x) 0 with h' | h'
  · simp [h', size, excess]
  · rw [div_mul_cancel₀ _ (size_pos hB' hp.1 h').ne']
    exact size_toRay_le hA hA' hx

theorem exchange_exchange (h : ∀ v, v ∈ B ↔ v ∉ A) (hA : A.Nonempty) (hB : B.Nonempty)
    (hA' : 2 ≤ A.card) (hB' : 2 ≤ B.card) {x : V → ℝ} (hx : x ∈ body I A) :
    exchange I B A hB (exchange I A B hA x) = x := by
  have hp := toRay_mem hA hx
  have key : (size I B (toRay B hB (exchange I A B hA x)) /
      size I A (toRay B hB (exchange I A B hA x))) • toRay B hB (exchange I A B hA x) =
      toRay A hA x := by
    rw [(toRay_exchange h hA hB hA' hB' hx).2]
    rcases eq_or_ne (toRay A hA x) 0 with h' | h'
    · simp [h']
    · have h1 := size_pos (I := I) hA' hp.1 h'
      have h2 := size_pos (I := I) hB' hp.1 h'
      rw [size_smul (by positivity), size_smul (by positivity), smul_smul]
      convert one_smul ℝ _
      field_simp
  rw [exchange, key, ofRay_toRay hA hx.2.1]

/-- On the surface of the bipyramid the bodies correspond by the identity. -/
theorem exchange_eq_self (hA : A.Nonempty) {x : V → ℝ}
    (hx : x ∈ body I A) {a : V} (ha : a ∈ A) (hxa : x a = 0) : exchange I A B hA x = x := by
  have hm : A.inf' hA x = 0 :=
    le_antisymm ((inf'_le _ ha).trans hxa.le) (le_inf' _ _ fun v _ => hx.1 v)
  have ht : toRay A hA x = x := by
    ext v
    simp [toRay, hm]
  have hs (C : Finset V) : size I C x = 1 := by
    rw [size, hx.2.1, sum_eq_zero, add_zero]
    intro v _
    by_cases hv : I v
    · exact excess_eq_zero (by rw [hx.2.1]; linarith [hx.2.2.2 v hv])
    · rw [excess, if_neg hv]
  ext v
  simp [exchange, ht, hs, ofRay, hx.2.1]

theorem continuousOn_exchange (hA : A.Nonempty) (hA' : 2 ≤ A.card) (hB' : 2 ≤ B.card) :
    ContinuousOn (exchange I A B hA) (body I A) := by
  refine continuous_ofRay.comp_continuousOn ?_
  suffices h : ContinuousOn (fun p : V → ℝ => (size I A p / size I B p) • p) {p | ∀ v, 0 ≤ p v} from
    h.comp (continuous_toRay hA).continuousOn fun x hx => (toRay_mem hA hx).1
  intro p hp
  rcases eq_or_ne p 0 with rfl | h'
  · obtain ⟨C, hC⟩ := exists_size_le (I := I) hA'
    rw [ContinuousWithinAt, smul_zero, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (g := fun p => |C| * ‖p‖) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with p hp
      have h0 : 0 ≤ ∑ v, p v := sum_nonneg fun v _ => hp v
      rw [norm_smul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (h0.trans (le_size hA' _))
        (h0.trans (le_size hB' _)))]
      refine div_le_of_le_mul₀ (h0.trans (le_size hB' _)) (abs_nonneg _) ((hC p hp).trans ?_)
      exact mul_le_mul (le_abs_self C) (le_size hB' p) h0 (abs_nonneg _)
    · have : Tendsto (fun p : V → ℝ => |C| * ‖p‖) (𝓝 0) (𝓝 (|C| * ‖(0 : V → ℝ)‖)) :=
        (continuous_const.mul continuous_norm).tendsto 0
      rw [norm_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
  · exact ((continuous_size.continuousAt.div continuous_size.continuousAt
      (size_pos hB' hp h').ne').smul continuousAt_id).continuousWithinAt

end RefinedNotions.TetrahedralMoves
