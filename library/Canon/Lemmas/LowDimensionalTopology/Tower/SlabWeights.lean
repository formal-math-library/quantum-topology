/-
Weights on the chains of faces of a slab of a tetrahedron.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.RingDisc
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.TruncatedTetrahedron
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The weights in a slab of a tetrahedron

A height on a tetrahedron is given by its values at the corners, none of them within one quarter
of zero.  The slab of heights up to one quarter is a polytope.  Forgetting the bottom and the top in
each face of a chain gives a chain with centres at height zero, and level and height determine the
weights, as the bottom or top takes them from the large faces down.

## Main definitions

* `LowDimensionalTopology.Tower.LevelSlab.slab`, `middle`, `weightMap`, `slabMap`.

## Main results

* `LowDimensionalTopology.Tower.LevelSlab.injOn_weightMap`: level and height determine the weights.
-/

open Set Function NormalSurfaces NormalSurfaces.Retriangulate LowDimensionalTopology.Tower.Bundle

noncomputable section

namespace LowDimensionalTopology.Tower.LevelSlab

/-- The functions that are not negative on the slab. -/
def cuts (h : Fin 4 → ℝ) (i : Bool) (b : Fin 4) : ℝ := 1 / 4 + if i then -h b else h b

/-- The height of a point. -/
def height (h : Fin 4 → ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := Fintype.linearCombination ℝ h

/-- The points of the tetrahedron of height at most one quarter. -/
def slab (h : Fin 4 → ℝ) : Set (Fin 4 → ℝ) :=
  {y | y ∈ stdSimplex ℝ (Fin 4) ∧ |height h y| ≤ 1 / 4}

/-- The points of the tetrahedron of height zero. -/
def middle (h : Fin 4 → ℝ) : Set (Fin 4 → ℝ) := {y | y ∈ stdSimplex ℝ (Fin 4) ∧ height h y = 0}

/-- The height of the faces at the bottom, the top and of the others. -/
def sideHeight (S : Finset (Fin 4 ⊕ Bool)) : ℝ :=
  (if .inr true ∈ S then 1 / 4 else 0) - if .inr false ∈ S then 1 / 4 else 0

/-- A face without the bottom and the top. -/
def plainPart (S : Finset (Fin 4 ⊕ Bool)) : Finset (Fin 4 ⊕ Bool) := S.filter fun i => i.isLeft

/-- The corners of a slab. -/
instance (h : Fin 4 → ℝ) : Fintype (CutCorner (cuts h)) := Fintype.ofFinite _

/-- The level and the height, read on the weights of a chain of faces. -/
def weightMap (h : Fin 4 → ℝ) : (Finset (Fin 4 ⊕ Bool) → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) × ℝ :=
  Fintype.linearCombination ℝ fun S =>
    (faceCentre (cutSides (cuts h)) (cutPoint (cuts h)) (plainPart S), sideHeight S)

/-- The level and the height of a point. -/
def slabMap (h : Fin 4 → ℝ) (y : Fin 4 → ℝ) : (Fin 4 → ℝ) × ℝ :=
  weightMap h (invFunOn (flagPoint (cutSides (cuts h)) (cutPoint (cuts h)))
    (flags (cutSides (cuts h))) y)

/-- The height as a sum. -/
theorem height_apply (h y : Fin 4 → ℝ) : height h y = ∑ b, y b * h b :=
  Fintype.linearCombination_apply ℝ h y

/-- A form of the slab on a point with sum one. -/
theorem cutForm_inr {h y : Fin 4 → ℝ} (hy : ∑ b, y b = 1) (i : Bool) :
    cutForm (cuts h) (.inr i) y = 1 / 4 + if i then -height h y else height h y := by
  cases i <;>
    simp [cutForm, cuts, height_apply, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hy]

/-- The body of the forms is the slab. -/
theorem setOf_forms (h : Fin 4 → ℝ) :
    {y | y ∈ sumOne ∧ ∀ i, 0 ≤ cutForm (cuts h) i y} = slab h := by
  ext y
  constructor
  · rintro ⟨hy, hi⟩
    refine ⟨⟨fun a => hi (.inl a), hy⟩, abs_le.2 ?_⟩
    have h1 := hi (.inr false)
    have h2 := hi (.inr true)
    rw [cutForm_inr hy] at h1 h2
    simp at h1 h2
    constructor <;> linarith
  · rintro ⟨hy, hh⟩
    refine ⟨hy.2, ?_⟩
    rintro (a | i)
    · exact hy.1 a
    · rw [cutForm_inr hy.2]
      have := abs_le.1 hh
      cases i <;> simp <;> linarith

/-- The height of the middle is in the slab. -/
theorem middle_subset_slab (h : Fin 4 → ℝ) : middle h ⊆ slab h :=
  fun y hy => ⟨hy.1, by rw [hy.2]; norm_num⟩

variable {h : Fin 4 → ℝ} (hh : ∀ a, 1 / 4 < |h a|)

include hh in
/-- The forms are separated. -/
theorem isSeparatedCuts : IsSeparatedCuts (cuts h) where
  ne_zero i a := by
    have := hh a
    rcases abs_cases (h a) with ⟨e, -⟩ | ⟨e, -⟩ <;> cases i <;> simp [cuts] <;> linarith
  eq_of_zero y hy i i' hi hi' := by
    rw [cutForm_inr hy.1] at hi hi'
    cases i <;> cases i' <;> simp at hi hi' ⊢ <;> linarith

include hh in
/-- The slab with its corners. -/
theorem isCornerModel :
    IsCornerModel (cutSides (cuts h)) (cutForm (cuts h)) sumOne (cutPoint (cuts h)) :=
  (isSeparatedCuts hh).isCornerModel

include hh in
/-- Every corner is on an edge. -/
theorem corner_cases (j : CutCorner (cuts h)) :
    ∃ q, j = Sum.inr q ∧ q.1.2.1 ≠ q.1.2.2 := by
  rcases j with ⟨a, ha⟩ | q
  · have h1 := ha false
    have h2 := ha true
    have := hh a
    simp [cuts] at h1 h2
    rcases abs_cases (h a) with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith
  · exact ⟨q, rfl, fun e => by have := q.2.1; have := q.2.2.1; rw [e] at *; linarith⟩

/-- The condition of the third clause of a corner is automatic. -/
theorem edge_corner {i : Bool} {a b : Fin 4} (ha : cuts h i a < 0) (hb : 0 < cuts h i b)
    (k : Bool) (hk : k ≠ i) :
    0 < cutForm (cuts h) (.inr k) (edgeZero (cuts h i) a b) := by
  have hd : cuts h i b - cuts h i a ≠ 0 := by linarith
  have h0 : cutForm (cuts h) (.inr i) (edgeZero (cuts h i) a b) = 0 := by
    show ∑ c, edgeZero (cuts h i) a b c * cuts h i c = 0
    rw [form_edgeZero]
    ring
  have h1 : ∑ c, edgeZero (cuts h i) a b c = 1 := by
    simpa [div_self hd] using form_edgeZero (cuts h i) (fun _ => 1) a b
  rw [cutForm_inr h1] at h0 ⊢
  cases i <;> cases k <;> simp at h0 hk ⊢ <;> linarith

/-- A top corner and the bottom corner of its edge. -/
def flipCorner (hh : ∀ a, 1 / 4 < |h a|) : CutCorner (cuts h) → CutCorner (cuts h)
  | .inl a => .inl a
  | .inr q => .inr ⟨(!q.1.1, q.1.2.2, q.1.2.1), by
      have ha := q.2.1
      have hb := q.2.2.1
      have h1 : cuts h (!q.1.1) q.1.2.2 < 0 ∧ 0 < cuts h (!q.1.1) q.1.2.1 := by
        have := hh q.1.2.1
        have := hh q.1.2.2
        rcases abs_cases (h q.1.2.1) with ⟨e, -⟩ | ⟨e, -⟩ <;>
          rcases abs_cases (h q.1.2.2) with ⟨e', -⟩ | ⟨e', -⟩ <;>
          cases hq : q.1.1 <;> simp [cuts, hq] at ha hb ⊢ <;> constructor <;> linarith
      exact ⟨h1.1, h1.2, edge_corner h1.1 h1.2⟩⟩

include hh in
/-- Flipping is an involution. -/
theorem flipCorner_involutive : Involutive (flipCorner hh) := fun j => by
  obtain ⟨q, rfl, -⟩ := corner_cases hh j
  simp [flipCorner]

include hh in
/-- Flipping keeps the plain sides. -/
theorem inl_mem_sides_flip (j : CutCorner (cuts h)) (a : Fin 4) :
    .inl a ∈ cutSides (cuts h) (flipCorner hh j) ↔ .inl a ∈ cutSides (cuts h) j := by
  obtain ⟨q, rfl, -⟩ := corner_cases hh j
  simp [flipCorner, cutSides, and_comm]

include hh in
/-- The height at a corner. -/
theorem height_corner (j : CutCorner (cuts h)) :
    height h (cutPoint (cuts h) j) = sideHeight (cutSides (cuts h) j) := by
  have hM := isCornerModel hh
  obtain ⟨q, rfl, -⟩ := corner_cases hh j
  have h0 := hM.corner_zero (.inr q) (.inr q.1.1) (by simp [cutSides])
  rw [cutForm_inr (cutPoint_mem (L := cuts h) (.inr q))] at h0
  cases hq : q.1.1 <;> simp [sideHeight, cutSides, hq] at h0 ⊢ <;> linarith

variable {S : Finset (Fin 4 ⊕ Bool)}

/-- Membership in the plain part. -/
theorem mem_plainPart {i : Fin 4 ⊕ Bool} : i ∈ plainPart S ↔ i ∈ S ∧ ∀ b, i ≠ .inr b := by
  rcases i with a | b <;> simp [plainPart]

/-- The plain part is a part. -/
theorem plainPart_subset : plainPart S ⊆ S := Finset.filter_subset _ _

/-- A face that is its plain part has height zero. -/
theorem sideHeight_plainPart : sideHeight (plainPart S) = 0 := by simp [sideHeight, mem_plainPart]

/-- A face is recovered from its plain part and its side. -/
theorem eq_of_plainPart {S S' : Finset (Fin 4 ⊕ Bool)} (he : plainPart S = plainPart S')
    (hs : ∀ b, .inr b ∈ S ↔ .inr b ∈ S') : S = S' := by
  ext (a | b)
  · have := Finset.ext_iff.1 he (.inl a)
    simpa [mem_plainPart] using this
  · exact hs b

/-- A face at one side of a plain face. -/
theorem plainPart_insert (b : Bool) : plainPart (insert (.inr b) S) = plainPart S := by
  simp [plainPart, Finset.filter_insert]

include hh in
/-- No face is at the bottom and at the top. -/
theorem not_both (hS : ∃ j, S ⊆ cutSides (cuts h) j) : ¬ (.inr true ∈ S ∧ .inr false ∈ S) := by
  obtain ⟨j, hj⟩ := hS
  obtain ⟨q, rfl, -⟩ := corner_cases hh j
  rintro ⟨h1, h2⟩
  have h1 := hj h1
  have h2 := hj h2
  simp [cutSides] at h1 h2
  simp [h1] at h2

include hh in
/-- A plain face goes on to both sides. -/
theorem exists_face_insert (hS : ∃ j, S ⊆ cutSides (cuts h) j) (hp : plainPart S = S) (b : Bool) :
    ∃ j, insert (.inr b) S ⊆ cutSides (cuts h) j := by
  obtain ⟨j, hj⟩ := hS
  obtain ⟨q, rfl, -⟩ := corner_cases hh j
  rcases eq_or_ne q.1.1 b with rfl | hb
  · exact ⟨_, Finset.insert_subset (by simp [cutSides]) hj⟩
  refine ⟨flipCorner hh (.inr q), Finset.insert_subset ?_ fun i hi => ?_⟩
  · have : (!q.1.1) = b := by cases b <;> cases hq : q.1.1 <;> simp_all
    simp [flipCorner, cutSides, this]
  · rcases i with a | c
    · exact (inl_mem_sides_flip hh _ a).2 (hj hi)
    · rw [← hp] at hi
      exact absurd rfl ((mem_plainPart.1 hi).2 c)

include hh in
/-- The centre of a face is at the height of the face. -/
theorem height_faceCentre (hS : ∃ j, S ⊆ cutSides (cuts h) j) :
    height h (faceCentre (cutSides (cuts h)) (cutPoint (cuts h)) S) = sideHeight S := by
  have hM := isCornerModel hh
  set c := faceCentre (cutSides (cuts h)) (cutPoint (cuts h)) S with hc
  have hsum : ∑ b, c b = 1 := hM.faceCentre_mem hS
  have hform : ∀ b, .inr b ∈ S → cutForm (cuts h) (.inr b) c = 0 := fun b hb =>
    (hM.form_faceCentre_eq_zero hS).2 hb
  by_cases ht : .inr true ∈ S
  · have hf : .inr false ∉ S := fun hf => not_both hh hS ⟨ht, hf⟩
    have h0 := hform _ ht
    rw [cutForm_inr hsum] at h0
    simp [sideHeight, ht, hf] at h0 ⊢
    linarith
  by_cases hf : .inr false ∈ S
  · have h0 := hform _ hf
    rw [cutForm_inr hsum] at h0
    simp [sideHeight, ht, hf] at h0 ⊢
    linarith
  -- the corners come in pairs of opposite heights
  have hflip : ∀ j, S ⊆ cutSides (cuts h) j → S ⊆ cutSides (cuts h) (flipCorner hh j) := by
    intro j hj
    rintro (a | b) hi
    · exact (inl_mem_sides_flip hh j a).2 (hj hi)
    · cases b <;> contradiction
  rw [hc, faceCentre, map_sum]
  simp only [map_smul, smul_eq_mul, sideHeight, ht, hf, if_false, sub_zero, ← Finset.mul_sum]
  refine mul_eq_zero_of_right _ ?_
  have hself : ∑ j ∈ faceCorners (cutSides (cuts h)) S, height h (cutPoint (cuts h) j) =
      ∑ j ∈ faceCorners (cutSides (cuts h)) S, -height h (cutPoint (cuts h) j) := by
    refine Finset.sum_nbij' (flipCorner hh) (flipCorner hh) ?_ ?_
      (fun j _ => flipCorner_involutive hh j) (fun j _ => flipCorner_involutive hh j) fun j _ => ?_
    · exact fun j hj => by simpa [faceCorners] using hflip j (by simpa [faceCorners] using hj)
    · exact fun j hj => by simpa [faceCorners] using hflip j (by simpa [faceCorners] using hj)
    · obtain ⟨q, rfl, -⟩ := corner_cases hh j
      rw [height_corner hh, height_corner hh]
      cases hq : q.1.1 <;> simp [sideHeight, flipCorner, cutSides, hq]
  rw [Finset.sum_neg_distrib] at hself
  linarith

include hh in
/-- The height at the point of a chain is the sum of the heights of its faces. -/
theorem height_flagPoint {l : Finset (Fin 4 ⊕ Bool) → ℝ} (hl : l ∈ flags (cutSides (cuts h))) :
    height h (flagPoint (cutSides (cuts h)) (cutPoint (cuts h)) l) = (weightMap h l).2 := by
  rw [flagPoint, map_sum, weightMap, Fintype.linearCombination_apply, Prod.snd_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rcases eq_or_ne (l S) 0 with h0 | h0
  · simp [h0]
  · simp [height_faceCentre hh (hl.2.2.1 S h0)]

/-- The level of a chain is the point of its plain chain. -/
theorem weightMap_fst (l : Finset (Fin 4 ⊕ Bool) → ℝ) :
    (weightMap h l).1 = flagPoint (cutSides (cuts h)) (cutPoint (cuts h))
      fun T => ∑ S with plainPart S = T, l S := by
  rw [weightMap, Fintype.linearCombination_apply, Prod.fst_sum, flagPoint,
    ← Finset.sum_fiberwise Finset.univ plainPart]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun S hS => by simp [(Finset.mem_filter.1 hS).2]

/-- The weights of the plain chain. -/
theorem plainWeights_ne_zero {l : Finset (Fin 4 ⊕ Bool) → ℝ} {T : Finset (Fin 4 ⊕ Bool)}
    (hT : ∑ S with plainPart S = T, l S ≠ 0) : ∃ S, plainPart S = T ∧ l S ≠ 0 := by
  obtain ⟨S, hS, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
  exact ⟨S, (Finset.mem_filter.1 hS).2, h0⟩

/-- The plain chain of a chain. -/
theorem plain_mem_flags {l : Finset (Fin 4 ⊕ Bool) → ℝ} (hl : l ∈ flags (cutSides (cuts h))) :
    (fun T => ∑ S with plainPart S = T, l S) ∈ flags (cutSides (cuts h)) := by
  refine ⟨fun T => Finset.sum_nonneg fun S _ => hl.1 S, ?_, fun T hT => ?_, fun T T' hT hT' => ?_⟩
  · rw [Finset.sum_fiberwise]
    exact hl.2.1
  · obtain ⟨S, rfl, h0⟩ := plainWeights_ne_zero hT
    obtain ⟨j, hj⟩ := hl.2.2.1 S h0
    exact ⟨j, plainPart_subset.trans hj⟩
  · obtain ⟨S, rfl, h0⟩ := plainWeights_ne_zero hT
    obtain ⟨S', rfl, h0'⟩ := plainWeights_ne_zero hT'
    exact (hl.2.2.2 S S' h0 h0').imp (Finset.filter_subset_filter _) (Finset.filter_subset_filter _)

include hh in
/-- A chain has one side. -/
theorem exists_side {l : Finset (Fin 4 ⊕ Bool) → ℝ} (hl : l ∈ flags (cutSides (cuts h))) :
    ∃ i, ∀ S, l S ≠ 0 → .inr (!i) ∉ S := by
  by_cases hT : ∀ S, l S ≠ 0 → .inr true ∉ S
  · exact ⟨false, by simpa using hT⟩
  push Not at hT
  obtain ⟨S₀, h₀, ht⟩ := hT
  refine ⟨true, fun S hS hf => ?_⟩
  rw [Bool.not_true] at hf
  rcases hl.2.2.2 S₀ S h₀ hS with hsub | hsub
  · exact not_both hh (hl.2.2.1 S hS) ⟨hsub ht, hf⟩
  · exact not_both hh (hl.2.2.1 S₀ h₀) ⟨ht, hsub hf⟩

/-- The height of a chain with one side. -/
theorem weightMap_snd {l : Finset (Fin 4 ⊕ Bool) → ℝ} {i : Bool}
    (hi : ∀ S, l S ≠ 0 → .inr (!i) ∉ S) :
    (weightMap h l).2 = (if i then 1 / 4 else -(1 / 4)) * ∑ S with .inr i ∈ S, l S := by
  rw [weightMap, Fintype.linearCombination_apply, Prod.snd_sum, Finset.mul_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  rcases eq_or_ne (l S) 0 with h0 | h0
  · simp [h0]
  have := hi S h0
  cases i <;> simp_all [sideHeight] <;> split_ifs <;> ring

include hh in
/-- A chain is recovered from its level and height. -/
theorem injOn_weightMap : InjOn (weightMap h) (flags (cutSides (cuts h))) := by
  classical
  intro l hl l' hl' he
  have hM := isCornerModel hh
  have hY : (fun T => ∑ S with plainPart S = T, l S) =
      fun T => ∑ S with plainPart S = T, l' S :=
    hM.injOn_flagPoint (plain_mem_flags hl) (plain_mem_flags hl')
      (by rw [← weightMap_fst, ← weightMap_fst, he])
  -- one side serves both
  obtain ⟨i, hi, hi'⟩ : ∃ i, (∀ S, l S ≠ 0 → .inr (!i) ∉ S) ∧
      ∀ S, l' S ≠ 0 → .inr (!i) ∉ S := by
    obtain ⟨i, hi⟩ := exists_side hh hl
    obtain ⟨k, hk⟩ := exists_side hh hl'
    have h2 := congrArg Prod.snd he
    rw [weightMap_snd hi, weightMap_snd hk] at h2
    rcases eq_or_ne i k with rfl | hik
    · exact ⟨i, hi, hk⟩
    have hki : (!i) = k := by cases i <;> cases k <;> simp_all
    have hn : 0 ≤ ∑ S with .inr i ∈ S, l S ∧ 0 ≤ ∑ S with .inr k ∈ S, l' S :=
      ⟨Finset.sum_nonneg fun S _ => hl.1 S, Finset.sum_nonneg fun S _ => hl'.1 S⟩
    have h0 : ∑ S with .inr i ∈ S, l S = 0 := by
      cases i <;> cases k <;> simp at h2 hik ⊢ <;> linarith [hn.1, hn.2]
    refine ⟨k, fun S hS hmem => ?_, hk⟩
    rw [← hki, Bool.not_not] at hmem
    exact hS ((Finset.sum_eq_zero_iff_of_nonneg fun S _ => hl.1 S).1 h0 S (by simpa using hmem))
  have hc : (if i then 1 / 4 else -(1 / 4) : ℝ) ≠ 0 := by split_ifs <;> norm_num
  have hW : ∑ S with .inr i ∈ S, l S = ∑ S with .inr i ∈ S, l' S :=
    mul_left_cancel₀ hc (by rw [← weightMap_snd hi, ← weightMap_snd hi', he])
  -- the weights at the side, over each plain face
  let a : (Finset (Fin 4 ⊕ Bool) → ℝ) → Finset (Fin 4 ⊕ Bool) → ℝ := fun m T =>
    ∑ S with plainPart S = T, if .inr i ∈ S then m S else 0
  have hle : ∀ {m}, m ∈ flags (cutSides (cuts h)) → ∀ T,
      0 ≤ a m T ∧ a m T ≤ ∑ S with plainPart S = T, m S := fun hm T =>
    ⟨Finset.sum_nonneg fun S _ => by split_ifs <;> simp [hm.1 S],
      Finset.sum_le_sum fun S _ => by split_ifs <;> simp [hm.1 S]⟩
  have hstair : ∀ {m}, m ∈ flags (cutSides (cuts h)) → ∀ {T U}, 0 < a m T → T ⊂ U →
      a m U = ∑ S with plainPart S = U, m S := by
    intro m hm T U hT hTU
    obtain ⟨S, hS, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT.ne'
    rw [ite_ne_right_iff] at h0
    obtain rfl := (Finset.mem_filter.1 hS).2
    refine Finset.sum_congr rfl fun S' hS' => ?_
    rcases eq_or_ne (m S') 0 with h' | h'
    · simp [h']
    obtain rfl := (Finset.mem_filter.1 hS').2
    rcases hm.2.2.2 S S' h0.2 h' with hsub | hsub
    · simp [hsub h0.1]
    · exact absurd (Finset.filter_subset_filter _ hsub) (not_subset_of_ssubset hTU)
  have key : ∀ {m m'}, m ∈ flags (cutSides (cuts h)) → m' ∈ flags (cutSides (cuts h)) →
      (∀ T, ∑ S with plainPart S = T, m S = ∑ S with plainPart S = T, m' S) →
      ∑ T, a m T = ∑ T, a m' T → ∀ T, a m T ≤ a m' T := by
    intro m m' hm hm' hYY htot T
    by_contra! hlt
    have hpos : 0 < a m T := (hle hm' T).1.trans_lt hlt
    refine (Finset.sum_lt_sum (fun U _ => ?_) ⟨T, Finset.mem_univ T, hlt⟩).ne' htot
    rcases eq_or_ne U T with rfl | hne
    · exact hlt.le
    rcases eq_or_ne (∑ S with plainPart S = U, m S) 0 with h0 | h0
    · have := (hle hm U).1
      have := (hle hm' U).2
      rw [← hYY U, h0] at this
      linarith
    have hT0 : ∑ S with plainPart S = T, m S ≠ 0 := (hpos.trans_le (hle hm T).2).ne'
    rcases (plain_mem_flags hm).2.2.2 T U hT0 h0 with hsub | hsub
    · rw [hstair hm hpos (hsub.ssubset_of_ne hne.symm), hYY U]
      exact (hle hm' U).2
    · rcases (hle hm' U).1.eq_or_lt with h1 | h1
      · linarith [(hle hm U).1]
      · have := hstair hm' h1 (hsub.ssubset_of_ne hne)
        linarith [(hle hm T).2, hYY T]
  have htot : ∑ T, a l T = ∑ T, a l' T := by
    simp only [a]
    rw [Finset.sum_fiberwise, Finset.sum_fiberwise, ← Finset.sum_filter, ← Finset.sum_filter]
    exact hW
  have haa : ∀ T, a l T = a l' T := fun T => le_antisymm
    (key hl hl' (congrFun hY) htot T) (key hl' hl (fun U => (congrFun hY U).symm) htot.symm T)
  -- read the weights back
  funext S
  by_cases hn : .inr (!i) ∈ S
  · rw [not_not.1 fun e => hi S e hn, not_not.1 fun e => hi' S e hn]
  have hsame : ∀ {m : Finset (Fin 4 ⊕ Bool) → ℝ}, (∀ S, m S ≠ 0 → .inr (!i) ∉ S) →
      ∀ S', plainPart S' = plainPart S →
      (.inr i ∈ S' ↔ .inr i ∈ S) → S' ≠ S → m S' = 0 := by
    intro m hm S' hp hmem hne
    by_contra h0
    refine hne (eq_of_plainPart hp fun b => ?_)
    rcases eq_or_ne b i with rfl | hb
    · exact hmem
    · rw [show b = !i by cases b <;> cases i <;> simp_all]
      exact iff_of_false (hm S' h0) hn
  have hread : ∀ {m : Finset (Fin 4 ⊕ Bool) → ℝ}, (∀ S, m S ≠ 0 → .inr (!i) ∉ S) →
      m S = if .inr i ∈ S then a m (plainPart S)
        else (∑ S' with plainPart S' = plainPart S, m S') - a m (plainPart S) := by
    intro m hm
    split_ifs with hiS
    · show m S = ∑ S' with plainPart S' = plainPart S, if .inr i ∈ S' then m S' else 0
      rw [Finset.sum_eq_single S (fun S' hS' hne => ?_) (by simp), if_pos hiS]
      split_ifs with h'
      · exact hsame hm S' (Finset.mem_filter.1 hS').2 (iff_of_true h' hiS) hne
      · rfl
    · show m S = (∑ S' with plainPart S' = plainPart S, m S') -
        ∑ S' with plainPart S' = plainPart S, if .inr i ∈ S' then m S' else 0
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single S (fun S' hS' hne => ?_) (by simp),
        if_neg hiS, sub_zero]
      split_ifs with h'
      · exact sub_self _
      · simpa using hsame hm S' (Finset.mem_filter.1 hS').2 (iff_of_false h' hiS) hne
  rw [hread hi, hread hi', haa, congrFun hY]

end LowDimensionalTopology.Tower.LevelSlab
