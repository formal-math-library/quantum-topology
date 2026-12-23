/-
Diagonal flips in a triangulated cone and the flat tetrahedra that they lay down.
-/
import Canon.Lemmas.SpineCalculus.Filling.ConeTriangulation
import Canon.Lemmas.SpineCalculus.Filling.Straight
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Flips and thickness

A flip replaces the triangles `a b c`, `a c d` of a quadrilateral by `a b d`, `b c d`, where
`d = α a - β b + γ c` with positive coefficients. The weights on the quadrilateral of one point
form a segment; the thickness of the flat tetrahedron over the point is the length of this segment
in the weight of `d`, and the height of a system of weights is its distance from the end on the
old triangles.

## Main definitions

* `SpineCalculus.Filling.IsFlip`: flips of triangulations.
* `SpineCalculus.Filling.thickness`, `flipHeight`, `flipDepth`: the thickness and its two parts.

## Main results

* `SpineCalculus.Filling.IsFlip.thickness_eq`: thickness is height plus depth.
* `SpineCalculus.Filling.IsFlip.exists_weights`: every height up to the thickness is taken.
* `SpineCalculus.Filling.IsFlip.exists_inCone_sub`: thick points are inside the quadrilateral.
-/

noncomputable section

open Finsupp Set

namespace SpineCalculus.Filling

variable {ι V : Type*} [DecidableEq ι]

section Combinatorics

variable (q : Fin 4 → ι)

/-- The two triangles before the flip. -/
def oldPair : Finset (Finset ι) := {{q 0, q 1, q 2}, {q 0, q 2, q 3}}

/-- The two triangles after the flip. -/
def newPair : Finset (Finset ι) := {{q 0, q 1, q 3}, {q 1, q 2, q 3}}

/-- The vertices of the quadrilateral. -/
def quadSet : Finset ι := Finset.univ.image q

/-- The members of the quadrilateral are its four vertices. -/
theorem quadSet_eq : quadSet q = {q 0, q 1, q 2, q 3} := by
  ext a
  simp [quadSet, Fin.exists_fin_succ, eq_comm]

end Combinatorics

variable [AddCommGroup V] [Module ℝ V] (w : ι → V)

/-- The flip `q` turns the triangulation `T` into `T'`. -/
structure IsFlip (T T' : Finset (Finset ι)) (q : Fin 4 → ι) : Prop where
  injective : Function.Injective q
  old_subset : oldPair q ⊆ T
  eq_union : T' = T \ oldPair q ∪ newPair q
  ratio : ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧
    w (q 3) = α • w (q 0) - β • w (q 1) + γ • w (q 2)

variable (det : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (q : Fin 4 → ι) (e : V)

omit [DecidableEq ι]

/-- The coordinates for the first three vertices of the quadrilateral and the vector `e`. -/
def quadCoord (i : Fin 4) : V →ₗ[ℝ] ℝ :=
  (det ![w (q 0), w (q 1), w (q 2), e])⁻¹ •
    det.toMultilinearMap.toLinearMap ![w (q 0), w (q 1), w (q 2), e] i

/-- The coefficient of a vertex in the fourth, up to sign. -/
def flipRatio (i : Fin 4) : ℝ := |quadCoord w det q e i (w (q 3))|

/-- The least weight of the fourth vertex. -/
def lowEnd (z : V) : ℝ :=
  max 0 (-(quadCoord w det q e 1 z / flipRatio w det q e 1))

/-- The largest weight of the fourth vertex. -/
def highEnd (z : V) : ℝ :=
  min (quadCoord w det q e 0 z / flipRatio w det q e 0)
    (quadCoord w det q e 2 z / flipRatio w det q e 2)

/-- The thickness of the flat tetrahedron over a point. -/
def thickness (z : V) : ℝ := max 0 (highEnd w det q e z - lowEnd w det q e z)

/-- The height of weights over the old triangles. -/
def flipHeight (c : ι →₀ ℝ) : ℝ := min (c (q 3)) (c (q 1) / flipRatio w det q e 1)

/-- The depth of weights under the new triangles. -/
def flipDepth (c : ι →₀ ℝ) : ℝ :=
  min (c (q 0) / flipRatio w det q e 0) (c (q 2) / flipRatio w det q e 2)

variable {w det q e}

/-- The coordinates of the four basic vectors. -/
theorem quadCoord_apply (he : det ![w (q 0), w (q 1), w (q 2), e] ≠ 0) (i j : Fin 4) :
    quadCoord w det q e i (![w (q 0), w (q 1), w (q 2), e] j) = if j = i then 1 else 0 := by
  classical
  simp only [quadCoord, LinearMap.smul_apply, MultilinearMap.toLinearMap_apply, smul_eq_mul]
  split_ifs with h
  · subst h
    rw [Function.update_eq_self]
    exact inv_mul_cancel₀ he
  · rw [AlternatingMap.coe_multilinearMap]
    refine mul_eq_zero_of_right _ (det.map_eq_zero_of_eq _ (i := j) (j := i) ?_ h)
    rw [Function.update_self, Function.update_of_ne h]

/-- The coordinates of a combination of the first three vertices. -/
theorem quadCoord_combination (he : det ![w (q 0), w (q 1), w (q 2), e] ≠ 0) (u v x : ℝ)
    (i : Fin 4) :
    quadCoord w det q e i (u • w (q 0) + v • w (q 1) + x • w (q 2)) =
      ![u, v, x, 0] i := by
  have h := quadCoord_apply he i
  simp only [map_add, map_smul, smul_eq_mul]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  rw [h0, h1, h2]
  fin_cases i <;> simp

variable [DecidableEq ι]

namespace IsFlip

variable {T T' : Finset (Finset ι)} (h : IsFlip w T T' q)
  (he : det ![w (q 0), w (q 1), w (q 2), e] ≠ 0)

include h he

/-- The coefficients are positive and those of the fourth vertex. -/
theorem ratio_spec : 0 < flipRatio w det q e 0 ∧ 0 < flipRatio w det q e 1 ∧
    0 < flipRatio w det q e 2 ∧ w (q 3) = flipRatio w det q e 0 • w (q 0)
      - flipRatio w det q e 1 • w (q 1) + flipRatio w det q e 2 • w (q 2) := by
  obtain ⟨α, β, γ, hα, hβ, hγ, h3⟩ := h.ratio
  have h3' : w (q 3) = α • w (q 0) + (-β) • w (q 1) + γ • w (q 2) := by
    rw [h3, sub_eq_add_neg, neg_smul]
  have e0 : flipRatio w det q e 0 = α := by
    rw [flipRatio, h3', quadCoord_combination he]
    simp [hα.le]
  have e1 : flipRatio w det q e 1 = β := by
    rw [flipRatio, h3', quadCoord_combination he]
    simp [hβ.le]
  have e2 : flipRatio w det q e 2 = γ := by
    rw [flipRatio, h3', quadCoord_combination he]
    simp [hγ.le]
  rw [e0, e1, e2]
  exact ⟨hα, hβ, hγ, h3⟩

omit he in
/-- A combination of the four vertices in the first three. -/
theorem linearCombination_eq {c : ι →₀ ℝ} (hc : c.support ⊆ quadSet q) :
    linearCombination ℝ w c =
      c (q 0) • w (q 0) + c (q 1) • w (q 1) + c (q 2) • w (q 2) + c (q 3) • w (q 3) := by
  rw [linearCombination_apply,
    Finsupp.sum_of_support_subset c hc (fun i r => r • w i) fun a _ => zero_smul ℝ (w a),
    quadSet, Finset.sum_image h.injective.injOn, Fin.sum_univ_four]

/-- The coordinates of the point of weights on the quadrilateral. -/
theorem quadCoord_weights {c : ι →₀ ℝ} (hc : c.support ⊆ quadSet q) (i : Fin 4) :
    quadCoord w det q e i (linearCombination ℝ w c) =
      ![c (q 0) + flipRatio w det q e 0 * c (q 3), c (q 1) - flipRatio w det q e 1 * c (q 3),
        c (q 2) + flipRatio w det q e 2 * c (q 3), 0] i := by
  have e3 : linearCombination ℝ w c = (c (q 0) + flipRatio w det q e 0 * c (q 3)) • w (q 0) +
      (c (q 1) - flipRatio w det q e 1 * c (q 3)) • w (q 1) +
      (c (q 2) + flipRatio w det q e 2 * c (q 3)) • w (q 2) := by
    rw [h.linearCombination_eq hc, (h.ratio_spec he).2.2.2]
    module
  rw [e3, quadCoord_combination he]

/-- The ends at weights: the weight of the fourth vertex less the height, plus the depth. -/
theorem ends_eq {c : ι →₀ ℝ} (hc : c.support ⊆ quadSet q) :
    lowEnd w det q e (linearCombination ℝ w c) = c (q 3) - flipHeight w det q e c ∧
      highEnd w det q e (linearCombination ℝ w c) = c (q 3) + flipDepth w det q e c := by
  obtain ⟨hα, hβ, hγ, -⟩ := h.ratio_spec he
  rw [lowEnd, highEnd, flipHeight, flipDepth, h.quadCoord_weights he hc,
    h.quadCoord_weights he hc, h.quadCoord_weights he hc]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_⟩
  · rw [sub_div, mul_div_cancel_left₀ _ hβ.ne', neg_sub, ← max_sub_sub_left, sub_self]
  · rw [add_div, mul_div_cancel_left₀ _ hα.ne', add_div, mul_div_cancel_left₀ _ hγ.ne',
      min_add_add_right, add_comm]

/-- The height and the depth are not negative. -/
theorem height_nonneg {c : ι →₀ ℝ} (hc : IsWeights (quadSet q) c) :
    0 ≤ flipHeight w det q e c ∧ 0 ≤ flipDepth w det q e c := by
  obtain ⟨hα, hβ, hγ, -⟩ := h.ratio_spec he
  exact ⟨le_min (hc.nonneg _) (div_nonneg (hc.nonneg _) hβ.le),
    le_min (div_nonneg (hc.nonneg _) hα.le) (div_nonneg (hc.nonneg _) hγ.le)⟩

/-- **The thickness is the height plus the depth.** -/
theorem thickness_eq {c : ι →₀ ℝ} (hc : IsWeights (quadSet q) c) :
    thickness w det q e (linearCombination ℝ w c) =
      flipHeight w det q e c + flipDepth w det q e c := by
  obtain ⟨h1, h2⟩ := h.height_nonneg he hc
  obtain ⟨e1, e2⟩ := h.ends_eq he hc.support_subset
  rw [thickness, e1, e2, max_eq_right (by linarith)]
  ring

/-- The height is zero exactly on the old triangles. -/
theorem height_eq_zero_iff {c : ι →₀ ℝ} (hc : IsWeights (quadSet q) c) :
    flipHeight w det q e c = 0 ↔ ∃ t ∈ oldPair q, c.support ⊆ t := by
  obtain ⟨-, hβ, -, -⟩ := h.ratio_spec he
  have hsub := quadSet_eq q ▸ hc.support_subset
  constructor
  · intro h0
    have : c (q 3) = 0 ∨ c (q 1) = 0 := by
      rcases min_choice (c (q 3)) (c (q 1) / flipRatio w det q e 1) with h' | h'
      · exact Or.inl (h'.symm.trans h0)
      · exact Or.inr ((div_eq_zero_iff.1 (h'.symm.trans h0)).resolve_right hβ.ne')
    rcases this with h' | h'
    · refine ⟨{q 0, q 1, q 2}, by simp [oldPair], fun a ha => ?_⟩
      have := hsub ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl | rfl | rfl <;> simp_all
    · refine ⟨{q 0, q 2, q 3}, by simp [oldPair], fun a ha => ?_⟩
      have := hsub ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl | rfl | rfl <;> simp_all
  · rintro ⟨t, ht, hct⟩
    refine le_antisymm ?_ (h.height_nonneg he hc).1
    simp only [oldPair, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · refine (min_le_left _ _).trans (IsWeights.eq_zero ⟨hc.nonneg, hct⟩ ?_).le
      simp [h.injective.eq_iff]
    · refine (min_le_right _ _).trans ?_
      rw [IsWeights.eq_zero ⟨hc.nonneg, hct⟩ (a := q 1) (by simp [h.injective.eq_iff]), zero_div]

/-- The depth is zero exactly on the new triangles. -/
theorem depth_eq_zero_iff {c : ι →₀ ℝ} (hc : IsWeights (quadSet q) c) :
    flipDepth w det q e c = 0 ↔ ∃ t ∈ newPair q, c.support ⊆ t := by
  obtain ⟨hα, -, hγ, -⟩ := h.ratio_spec he
  have hsub := quadSet_eq q ▸ hc.support_subset
  constructor
  · intro h0
    have : c (q 2) = 0 ∨ c (q 0) = 0 := by
      rcases min_choice (c (q 0) / flipRatio w det q e 0) (c (q 2) / flipRatio w det q e 2) with
        h' | h'
      · exact Or.inr ((div_eq_zero_iff.1 (h'.symm.trans h0)).resolve_right hα.ne')
      · exact Or.inl ((div_eq_zero_iff.1 (h'.symm.trans h0)).resolve_right hγ.ne')
    rcases this with h' | h'
    · refine ⟨{q 0, q 1, q 3}, by simp [newPair], fun a ha => ?_⟩
      have := hsub ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl | rfl | rfl <;> simp_all
    · refine ⟨{q 1, q 2, q 3}, by simp [newPair], fun a ha => ?_⟩
      have := hsub ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl | rfl | rfl <;> simp_all
  · rintro ⟨t, ht, hct⟩
    refine le_antisymm ?_ (h.height_nonneg he hc).2
    simp only [newPair, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · refine (min_le_right _ _).trans ?_
      rw [IsWeights.eq_zero ⟨hc.nonneg, hct⟩ (a := q 2) (by simp [h.injective.eq_iff]), zero_div]
    · refine (min_le_left _ _).trans ?_
      rw [IsWeights.eq_zero ⟨hc.nonneg, hct⟩ (a := q 0) (by simp [h.injective.eq_iff]), zero_div]

/-- Weights of one point with the same height are equal. -/
theorem eq_of_height_eq {c c' : ι →₀ ℝ} (hc : c.support ⊆ quadSet q) (hc' : c'.support ⊆ quadSet q)
    (hz : linearCombination ℝ w c = linearCombination ℝ w c')
    (hs : flipHeight w det q e c = flipHeight w det q e c') : c = c' := by
  have hlo := (h.ends_eq he hc).1
  rw [hz, (h.ends_eq he hc').1, hs, sub_left_inj] at hlo
  have hcoord : ∀ i, _ := fun i => (h.quadCoord_weights he hc i).symm.trans
    ((congrArg (quadCoord w det q e i) hz).trans (h.quadCoord_weights he hc' i))
  have e0 := hcoord 0
  have e1 := hcoord 1
  have e2 := hcoord 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hlo] at e0 e1 e2
  ext a
  by_cases ha : a ∈ quadSet q
  · rw [quadSet_eq] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> linarith
  · rw [Finsupp.notMem_support_iff.1 fun h' => ha (hc h'),
      Finsupp.notMem_support_iff.1 fun h' => ha (hc' h')]

/-- **Between the ends every height is taken.** -/
theorem exists_weights {z : V} (hz : z ∈ Submodule.span ℝ {w (q 0), w (q 1), w (q 2)})
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ highEnd w det q e z - lowEnd w det q e z) :
    ∃ c, IsWeights (quadSet q) c ∧ linearCombination ℝ w c = z ∧
      flipHeight w det q e c = t := by
  obtain ⟨hα, hβ, hγ, h3⟩ := h.ratio_spec he
  obtain ⟨u, v, x, rfl⟩ := Submodule.mem_span_triple.1 hz
  set α := flipRatio w det q e 0
  set β := flipRatio w det q e 1
  set γ := flipRatio w det q e 2
  rw [lowEnd, highEnd, quadCoord_combination he, quadCoord_combination he,
    quadCoord_combination he] at ht
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at ht
  set r := max 0 (-(v / β)) + t with hr
  have hru : α * r ≤ u := by
    rw [← le_div_iff₀' hα]
    exact (by linarith : r ≤ min (u / α) (x / γ)).trans (min_le_left _ _)
  have hrx : γ * r ≤ x := by
    rw [← le_div_iff₀' hγ]
    exact (by linarith : r ≤ min (u / α) (x / γ)).trans (min_le_right _ _)
  have hrv : 0 ≤ v + β * r := by
    have : -(v / β) ≤ r := le_add_of_le_of_nonneg (le_max_right _ _) ht0
    rw [← neg_div, div_le_iff₀ hβ] at this
    linarith
  have hr0 : 0 ≤ r := add_nonneg (le_max_left _ _) ht0
  set c : ι →₀ ℝ := Finsupp.single (q 0) (u - α * r) + Finsupp.single (q 1) (v + β * r) +
    Finsupp.single (q 2) (x - γ * r) + Finsupp.single (q 3) r with hcdef
  have hmem : ∀ i, q i ∈ quadSet q := fun i => Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hc : IsWeights (quadSet q) c :=
    (((isWeights_single (hmem 0) (sub_nonneg.2 hru)).add (isWeights_single (hmem 1) hrv)).add
      (isWeights_single (hmem 2) (sub_nonneg.2 hrx))).add (isWeights_single (hmem 3) hr0)
  have hlc : linearCombination ℝ w c = u • w (q 0) + v • w (q 1) + x • w (q 2) := by
    simp only [hcdef, map_add, linearCombination_single, h3]
    module
  refine ⟨c, hc, hlc, ?_⟩
  have h1 := (h.ends_eq he hc.support_subset).1
  rw [hlc, lowEnd, quadCoord_combination he] at h1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  have h3' : c (q 3) = r := by
    simp [hcdef, h.injective.eq_iff]
  rw [h3'] at h1
  linarith

/-- The bottom weights of a point with weights on the quadrilateral. -/
theorem exists_bottom {c : ι →₀ ℝ} (hc : IsWeights (quadSet q) c)
    (hz : linearCombination ℝ w c ∈ Submodule.span ℝ {w (q 0), w (q 1), w (q 2)}) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ thickness w det q e (linearCombination ℝ w c)) :
    ∃ c', IsWeights (quadSet q) c' ∧ linearCombination ℝ w c' = linearCombination ℝ w c ∧
      flipHeight w det q e c' = t := by
  refine h.exists_weights he hz ht0 ?_
  obtain ⟨e1, e2⟩ := h.ends_eq he hc.support_subset
  rw [h.thickness_eq he hc] at ht
  rw [e1, e2]
  linarith

omit he in
/-- The combinations on the quadrilateral lie in the span of the first three vertices. -/
theorem mem_span {c : ι →₀ ℝ} (hc : c.support ⊆ quadSet q) :
    linearCombination ℝ w c ∈ Submodule.span ℝ {w (q 0), w (q 1), w (q 2)} := by
  obtain ⟨α, β, γ, -, -, -, h3⟩ := h.ratio
  refine Submodule.mem_span_triple.2 ⟨c (q 0) + α * c (q 3), c (q 1) - β * c (q 3),
    c (q 2) + γ * c (q 3), ?_⟩
  rw [h.linearCombination_eq hc, h3]
  module

/-- A point with positive thickness has weights on the quadrilateral of each height. -/
theorem exists_weights_of_pos {z : V} (hz : z ∈ Submodule.span ℝ {w (q 0), w (q 1), w (q 2)})
    (hpos : 0 < thickness w det q e z) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ thickness w det q e z) :
    ∃ c, IsWeights (quadSet q) c ∧ linearCombination ℝ w c = z ∧
      flipHeight w det q e c = t := by
  refine h.exists_weights he hz ht0 ?_
  rw [thickness] at hpos ht
  rcases le_total (highEnd w det q e z - lowEnd w det q e z) 0 with h' | h'
  · rw [max_eq_left h'] at hpos
    exact absurd hpos (lt_irrefl _)
  · rwa [max_eq_right h'] at ht

/-- **A point of positive thickness is deep inside** the cone over the quadrilateral: any vector
of its plane can be taken off it in proportion to the thickness without leaving the cone. -/
theorem exists_inCone_sub {f : V} (hf : f ∈ Submodule.span ℝ {w (q 0), w (q 1), w (q 2)}) :
    ∃ ε > 0, ∀ r, 0 ≤ r → r ≤ ε → ∀ z ∈ Submodule.span ℝ {w (q 0), w (q 1), w (q 2)},
      0 < thickness w det q e z →
        InCone w (quadSet q) (z - (r * thickness w det q e z) • f) := by
  obtain ⟨hα, hβ, hγ, h3⟩ := h.ratio_spec he
  obtain ⟨u, v, x, rfl⟩ := Submodule.mem_span_triple.1 hf
  set α := flipRatio w det q e 0
  set β := flipRatio w det q e 1
  set γ := flipRatio w det q e 2
  have hpos : 0 < min α (min β γ) := lt_min hα (lt_min hβ hγ)
  refine ⟨min α (min β γ) / (2 * (1 + |u| + |v| + |x|)), by positivity, fun r hr0 hr z hz hℓ => ?_⟩
  have hbound : r * (2 * (1 + |u| + |v| + |x|)) ≤ min α (min β γ) :=
    (le_div_iff₀ (by positivity)).1 hr
  have hsmall : ∀ {p m : ℝ}, |p| ≤ 1 + |u| + |v| + |x| → min α (min β γ) ≤ m → 0 ≤ m / 2 - r * p :=
    fun {p m} hp hm => by nlinarith [mul_le_mul_of_nonneg_left hp hr0,
      mul_le_mul_of_nonneg_left (le_abs_self p) hr0]
  obtain ⟨c, hc, rfl, hh⟩ := h.exists_weights_of_pos he hz hℓ hℓ.le le_rfl
  set l := thickness w det q e (linearCombination ℝ w c)
  have h3le : l ≤ c (q 3) := hh ▸ min_le_left _ _
  have h1le : β * l ≤ c (q 1) := (le_div_iff₀' hβ).1 (hh ▸ min_le_right _ _)
  have ha := hsmall (p := u) (by linarith [abs_nonneg v, abs_nonneg x])
    (min_le_left α (min β γ))
  have hb := hsmall (p := v) (by linarith [abs_nonneg u, abs_nonneg x])
    ((min_le_right α (min β γ)).trans (min_le_left β γ))
  have hx := hsmall (p := x) (by linarith [abs_nonneg u, abs_nonneg v])
    ((min_le_right α (min β γ)).trans (min_le_right β γ))
  refine ⟨Finsupp.single (q 0) (c (q 0) + l * (α / 2 - r * u)) +
    Finsupp.single (q 1) (c (q 1) - β * l + l * (β / 2 - r * v)) +
    Finsupp.single (q 2) (c (q 2) + l * (γ / 2 - r * x)) +
    Finsupp.single (q 3) (c (q 3) - l + l / 2), ?_, ?_⟩
  · have hmem : ∀ i, q i ∈ quadSet q := fun i => Finset.mem_image_of_mem q (Finset.mem_univ i)
    exact (((isWeights_single (hmem 0) (add_nonneg (hc.nonneg _) (mul_nonneg hℓ.le ha))).add
      (isWeights_single (hmem 1) (add_nonneg (sub_nonneg.2 h1le) (mul_nonneg hℓ.le hb)))).add
      (isWeights_single (hmem 2) (add_nonneg (hc.nonneg _) (mul_nonneg hℓ.le hx)))).add
      (isWeights_single (hmem 3) (by linarith))
  · simp only [map_add, linearCombination_single]
    rw [h.linearCombination_eq hc.support_subset, h3]
    module

/-- The new triangles are new. -/
theorem notMem_of_mem_newPair {A : Finset ι} (hT : IsConeTriangulation w A T) {t : Finset ι}
    (ht : t ∈ newPair q) : t ∉ T := by
  intro htT
  obtain ⟨-, hβ, -, -⟩ := h.ratio_spec he
  have h13 : q 1 ∈ t ∧ q 3 ∈ t ∧ t ⊆ quadSet q := by
    simp only [newPair, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> simp [quadSet_eq, Finset.insert_subset_iff]
  set c := ∑ a ∈ t, Finsupp.single a (1 : ℝ)
  have hc : IsWeights t c := IsConeTriangulation.isWeights_sum_single t
  have hpos : 0 < flipHeight w det q e c := by
    rw [flipHeight, IsConeTriangulation.sum_single_apply h13.1,
      IsConeTriangulation.sum_single_apply h13.2.1]
    exact lt_min one_pos (div_pos one_pos hβ)
  obtain ⟨c', hc', e', h0⟩ := h.exists_bottom he (hc.mono h13.2.2)
    (h.mem_span (hc.mono h13.2.2).support_subset) le_rfl (le_max_left _ _)
  obtain ⟨t', ht', hsub⟩ := (h.height_eq_zero_iff he hc').1 h0
  have := hT.unique _ (h.old_subset ht') _ htT c' c ⟨hc'.nonneg, hsub⟩ hc e'
  rw [this] at h0
  exact hpos.ne' h0

end IsFlip

section Functions

omit [DecidableEq ι]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (w : ι → V) (det : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (q : Fin 4 → ι) (e : V)

/-- The thickness is continuous. -/
theorem continuous_thickness : Continuous (thickness w det q e) := by
  have h : ∀ i, Continuous fun z => quadCoord w det q e i z / flipRatio w det q e i := fun i =>
    (LinearMap.continuous_of_finiteDimensional _).div_const _
  exact continuous_const.max (((h 0).min (h 2)).sub (continuous_const.max (h 1).neg))

/-- The thickness is straight everywhere. -/
theorem isStraightAt_thickness (p : V) : IsStraightAt (thickness w det q e) p := by
  have hs : ∀ i, IsStraightAt (fun z => (flipRatio w det q e i)⁻¹ • quadCoord w det q e i z) p :=
    fun i => (isStraightAt_linearMap _ p).const_smul _
  have hc : ∀ i, ContinuousAt (fun z => (flipRatio w det q e i)⁻¹ • quadCoord w det q e i z) p :=
    fun i => ((flipRatio w det q e i)⁻¹ • quadCoord w det q e i
      ).continuous_of_finiteDimensional.continuousAt
  have hc' : ContinuousAt
      (fun z => (-1 : ℝ) • (flipRatio w det q e 1)⁻¹ • quadCoord w det q e 1 z) p :=
    ((-1 : ℝ) • (flipRatio w det q e 1)⁻¹ • quadCoord w det q e 1
      ).continuous_of_finiteDimensional.continuousAt
  have hlow :=
    (isStraightAt_const (0 : ℝ) p).max ((hs 1).const_smul (-1 : ℝ)) continuousAt_const hc'
  have hhigh := (hs 0).min (hs 2) (hc 0) (hc 2)
  have hc'' : ContinuousAt (fun z => (-1 : ℝ) •
      max 0 ((-1 : ℝ) • (flipRatio w det q e 1)⁻¹ • quadCoord w det q e 1 z)) p := by
    have h := ((continuousAt_const (y := (0 : ℝ))).max hc').neg
    simp only [neg_one_smul] at h ⊢
    exact h
  have := (isStraightAt_const (0 : ℝ) p).max (hhigh.add (hlow.const_smul (-1 : ℝ)))
    continuousAt_const (((hc 0).min (hc 2)).add hc'')
  convert this using 2 with z
  simp [thickness, highEnd, lowEnd, div_eq_inv_mul, sub_eq_add_neg]

end Functions

section Transport

omit [DecidableEq ι]
variable {q' : Fin 4 → ι} {e' : V} {f : V →ₗ[ℝ] V} {k : ℝ}

/-- The coordinates are carried along by linear maps. -/
theorem quadCoord_map (hk : k ≠ 0) (hdet : ∀ v : Fin 4 → V, det (f ∘ v) = k * det v)
    (hq : ∀ i, w (q' i) = f (w (q i))) (he' : e' = f e) (i : Fin 4) (z : V) :
    quadCoord w det q' e' i (f z) = quadCoord w det q e i z := by
  classical
  have hv : ![w (q' 0), w (q' 1), w (q' 2), e'] = f ∘ ![w (q 0), w (q 1), w (q 2), e] := by
    funext j
    fin_cases j <;> simp [hq, he']
  simp only [quadCoord, LinearMap.smul_apply, MultilinearMap.toLinearMap_apply, smul_eq_mul, hv,
    AlternatingMap.coe_multilinearMap]
  rw [show Function.update (f ∘ ![w (q 0), w (q 1), w (q 2), e]) i (f z) =
      f ∘ Function.update ![w (q 0), w (q 1), w (q 2), e] i z from
      (Function.comp_update f _ i z).symm,
    hdet, hdet, mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hk, one_mul]

/-- The coefficients are carried along. -/
theorem flipRatio_map (hk : k ≠ 0) (hdet : ∀ v : Fin 4 → V, det (f ∘ v) = k * det v)
    (hq : ∀ i, w (q' i) = f (w (q i))) (he' : e' = f e) (i : Fin 4) :
    flipRatio w det q' e' i = flipRatio w det q e i := by
  rw [flipRatio, flipRatio, hq 3, quadCoord_map hk hdet hq he']

/-- The thickness is carried along. -/
theorem thickness_map (hk : k ≠ 0) (hdet : ∀ v : Fin 4 → V, det (f ∘ v) = k * det v)
    (hq : ∀ i, w (q' i) = f (w (q i))) (he' : e' = f e) (z : V) :
    thickness w det q' e' (f z) = thickness w det q e z := by
  simp only [thickness, lowEnd, highEnd, quadCoord_map hk hdet hq he',
    flipRatio_map hk hdet hq he']

end Transport

end SpineCalculus.Filling
