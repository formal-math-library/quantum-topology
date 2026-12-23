/-
A list of tetrahedra with a layer of prisms between the two sides of marked triangles.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.MemberLabels
import Mathlib.Data.Finset.Sort

/-!
# A layer of prisms in a list of tetrahedra

Tetrahedra on two sides and triangles of marked vertices are given on the vertices `Fin n`.  A
marked vertex gets a label on either side, and over each triangle three tetrahedra fill the prism
between the two copies, following the order of the vertices.  A point of the new space has weights
on the old vertices and a height; over the triangles it is determined by them.

## Main definitions and results

* `NormalSurfaces.Haken.layerList`, `mergeWeights`, `layerHeight`.
* `NormalSurfaces.Haken.layerCases`: the three kinds of points.
* `NormalSurfaces.Haken.apply_layerPlace_eq_of_marked`: weights and height determine the point.
* `NormalSurfaces.Haken.exists_layerPoint_of_triangle`: every height over a triangle occurs.
-/

open Set Function Manifold3

namespace NormalSurfaces.Haken

variable {n : ℕ} (inS : Fin n → Bool)

/-- The label of a vertex on a side. -/
def layerLabel (v : Fin n) (b : Bool) : ℕ := v + 1 + if inS v && b then n else 0

/-- The labels are at most twice the number of vertices. -/
theorem layerLabel_le (v : Fin n) (b : Bool) : layerLabel inS v b ≤ 2 * n := by
  have := v.isLt
  unfold layerLabel
  split_ifs <;> omega

/-- The label of a vertex on a side, among all labels. -/
def layerPlace (v : Fin n) (b : Bool) : Fin (2 * n + 1) :=
  ⟨layerLabel inS v b, Nat.lt_succ_of_le (layerLabel_le inS v b)⟩

/-- A tetrahedron of a side. -/
def sideMember (t : Finset (Fin n)) (b : Bool) : List ℕ :=
  (t.sort (· ≤ ·)).map fun v => layerLabel inS v b

/-- The tetrahedron of the prism over a triangle at one of its vertices. -/
def stairMember (u : Finset (Fin n)) (a : Fin n) : List ℕ :=
  ((u.filter (· ≤ a)).sort (· ≤ ·)).map (fun v => layerLabel inS v false) ++
    ((u.filter (a ≤ ·)).sort (· ≤ ·)).map fun v => layerLabel inS v true

/-- The list of the two sides and the prisms. -/
noncomputable def layerList (Tp Tm Tr : Finset (Finset (Fin n))) : ℕ × List (List ℕ) :=
  (2 * n, Tp.toList.map (fun t => sideMember inS t true) ++
    Tm.toList.map (fun t => sideMember inS t false) ++
    Tr.toList.flatMap fun u => (u.sort (· ≤ ·)).map (stairMember inS u))

/-- The weights on the old vertices. -/
def mergeWeights (x : Fin (2 * n + 1) → ℝ) (v : Fin n) : ℝ :=
  x (layerPlace inS v false) + if inS v = true then x (layerPlace inS v true) else 0

/-- The height in the layer: the weight of the upper copies. -/
def layerHeight (x : Fin (2 * n + 1) → ℝ) : ℝ :=
  ∑ v, if inS v = true then x (layerPlace inS v true) else 0

/-- The weights with given parts on the two sides. -/
noncomputable def layerPoint (f : Fin n → Bool → ℝ) : Fin (2 * n + 1) → ℝ :=
  ∑ v, ∑ b, Pi.single (layerPlace inS v b) (f v b)

/-- Different marked copies have different labels. -/
theorem layerPlace_eq_iff {v w : Fin n} {b c : Bool} :
    layerPlace inS v b = layerPlace inS w c ↔ v = w ∧ (inS v = true → b = c) := by
  refine ⟨fun e => ?_, ?_⟩
  · have e' : layerLabel inS v b = layerLabel inS w c := congrArg Fin.val e
    have hv := v.isLt
    have hw := w.isLt
    unfold layerLabel at e'
    have hvw : v = w := Fin.ext (by split_ifs at e' <;> omega)
    subst hvw
    refine ⟨rfl, fun hS => ?_⟩
    cases b <;> cases c <;> simp [hS] at e' <;> first | rfl | omega
  · rintro ⟨rfl, h⟩
    refine Fin.ext ?_
    show layerLabel inS v b = layerLabel inS v c
    by_cases hS : inS v = true
    · rw [h hS]
    · simp [layerLabel, hS]

/-- The upper labels are those of upper copies of marked vertices. -/
theorem lt_layerLabel_iff {v : Fin n} {b : Bool} :
    n < layerLabel inS v b ↔ inS v = true ∧ b = true := by
  have := v.isLt
  unfold layerLabel
  cases inS v <;> cases b <;> simp

/-- A label of a side member. -/
theorem mem_sideMember {t : Finset (Fin n)} {b : Bool} {p : Fin (2 * n + 1)} :
    (p : ℕ) ∈ sideMember inS t b ↔ ∃ v ∈ t, layerPlace inS v b = p := by
  simp [sideMember, layerPlace, Fin.ext_iff]

/-- A label of a prism member. -/
theorem mem_stairMember {u : Finset (Fin n)} {a : Fin n} {p : Fin (2 * n + 1)} :
    (p : ℕ) ∈ stairMember inS u a ↔ ∃ v ∈ u,
      (v ≤ a ∧ layerPlace inS v false = p) ∨ (a ≤ v ∧ layerPlace inS v true = p) := by
  simp only [stairMember, List.mem_append, List.mem_map, Finset.mem_sort, Finset.mem_filter,
    layerPlace, Fin.ext_iff]
  constructor
  · rintro (⟨v, ⟨hv, h⟩, e⟩ | ⟨v, ⟨hv, h⟩, e⟩)
    · exact ⟨v, hv, .inl ⟨h, e⟩⟩
    · exact ⟨v, hv, .inr ⟨h, e⟩⟩
  · rintro ⟨v, hv, ⟨h, e⟩ | ⟨h, e⟩⟩
    · exact .inl ⟨v, ⟨hv, h⟩, e⟩
    · exact .inr ⟨v, ⟨hv, h⟩, e⟩

variable {Tp Tm Tr : Finset (Finset (Fin n))}

/-- The members. -/
theorem mem_layerList {l : List ℕ} : l ∈ (layerList inS Tp Tm Tr).2 ↔
    (∃ t ∈ Tp, l = sideMember inS t true) ∨ (∃ t ∈ Tm, l = sideMember inS t false) ∨
      ∃ u ∈ Tr, ∃ a ∈ u, l = stairMember inS u a := by
  simp [layerList, eq_comm]

/-- **The layered list is a list of tetrahedra.** -/
theorem isTetrahedronList_layerList (hp : ∀ t ∈ Tp, t.card = 4) (hm : ∀ t ∈ Tm, t.card = 4)
    (hr : ∀ u ∈ Tr, u.card = 3 ∧ ∀ v ∈ u, inS v = true) :
    IsTetrahedronList (layerList inS Tp Tm Tr) := by
  have hinj : ∀ b : Bool, Injective fun v => layerLabel inS v b := fun b v w e =>
    ((layerPlace_eq_iff inS).1 (Fin.ext e : layerPlace inS v b = layerPlace inS w b)).1
  have hside : ∀ (t : Finset (Fin n)) (b : Bool), t.card = 4 →
      (sideMember inS t b).length = 4 ∧ (sideMember inS t b).Nodup := fun t b ht =>
    ⟨by simp [sideMember, ht], (Finset.sort_nodup _ _).map (hinj b)⟩
  have hbound : ∀ v b, 1 ≤ layerLabel inS v b ∧ layerLabel inS v b ≤ 2 * n := fun v b =>
    ⟨by unfold layerLabel; omega, layerLabel_le inS v b⟩
  intro l hl
  rcases (mem_layerList inS).1 hl with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨u, hu, a, ha, rfl⟩
  · refine ⟨(hside t true (hp t ht)).1, (hside t true (hp t ht)).2, fun p hp' => ?_⟩
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hp'
    exact hbound _ _
  · refine ⟨(hside t false (hm t ht)).1, (hside t false (hm t ht)).2, fun p hp' => ?_⟩
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hp'
    exact hbound _ _
  obtain ⟨h3, hS⟩ := hr u hu
  refine ⟨?_, ?_, fun p hp' => ?_⟩
  · have e : (u.filter (· ≤ a)).card + (u.filter (a ≤ ·)).card = 4 := by
      rw [← Finset.card_union_add_card_inter,
        show u.filter (· ≤ a) ∪ u.filter (a ≤ ·) = u by
          ext v; simp [← and_or_left, le_total],
        show u.filter (· ≤ a) ∩ u.filter (a ≤ ·) = {a} by
          ext v
          simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton]
          refine ⟨fun h => le_antisymm h.1.2 h.2.2, ?_⟩
          rintro rfl
          exact ⟨⟨ha, le_rfl⟩, ha, le_rfl⟩,
        Finset.card_singleton, h3]
    simpa [stairMember] using e
  · refine List.nodup_append.2 ⟨(Finset.sort_nodup _ _).map (hinj _),
      (Finset.sort_nodup _ _).map (hinj _), fun p hp' q hq e => ?_⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp'
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hq
    obtain ⟨rfl, h⟩ := (layerPlace_eq_iff inS).1
      (Fin.ext e : layerPlace inS v false = layerPlace inS w true)
    simpa using h (hS v (Finset.mem_filter.1 ((Finset.mem_sort _).1 hv)).1)
  · rcases List.mem_append.1 hp' with h | h <;> obtain ⟨v, -, rfl⟩ := List.mem_map.1 h <;>
      exact hbound _ _

/-- The weights of given parts at a label. -/
theorem layerPoint_apply (f : Fin n → Bool → ℝ) (v : Fin n) (b : Bool) :
    layerPoint inS f (layerPlace inS v b) =
      if inS v = true then f v b else f v false + f v true := by
  simp only [layerPoint, Finset.sum_apply, Fintype.sum_bool, Pi.add_apply]
  have hne : ∀ {w : Fin n} {c : Bool}, ¬(v = w ∧ (inS v = true → b = c)) →
      (Pi.single (layerPlace inS w c) (f w c) : Fin (2 * n + 1) → ℝ) (layerPlace inS v b) = 0 :=
    fun h =>
    Pi.single_eq_of_ne (fun e => h ((layerPlace_eq_iff inS).1 e)) _
  have heq : ∀ {c : Bool}, (inS v = true → b = c) →
      (Pi.single (layerPlace inS v c) (f v c) : Fin (2 * n + 1) → ℝ) (layerPlace inS v b) =
        f v c := fun h => by
    rw [(layerPlace_eq_iff inS).2 ⟨rfl, h⟩, Pi.single_eq_same]
  rw [Finset.sum_eq_single v (fun w _ hw => by
    rw [hne fun h => hw h.1.symm, hne fun h => hw h.1.symm, add_zero]) (by simp)]
  by_cases hS : inS v = true
  · cases b
    · rw [hne fun h => by simpa using h.2 hS, heq fun _ => rfl, if_pos hS, zero_add]
    · rw [heq fun _ => rfl, hne fun h => by simpa using h.2 hS, if_pos hS, add_zero]
  · rw [heq fun h => absurd h hS, heq fun h => absurd h hS, if_neg hS, add_comm]

/-- The merged weights of given parts. -/
theorem mergeWeights_layerPoint (f : Fin n → Bool → ℝ) (v : Fin n) :
    mergeWeights inS (layerPoint inS f) v = f v false + f v true := by
  rw [mergeWeights, layerPoint_apply, layerPoint_apply]
  split_ifs <;> simp

/-- Weights with given parts that are not negative and add up to one lie in the simplex. -/
theorem layerPoint_mem_stdSimplex {f : Fin n → Bool → ℝ} (hf : ∀ v b, 0 ≤ f v b)
    (h1 : ∑ v, (f v false + f v true) = 1) :
    layerPoint inS f ∈ stdSimplex ℝ (Fin (2 * n + 1)) := by
  refine ⟨fun p => ?_, ?_⟩
  · simp only [layerPoint, Finset.sum_apply, Pi.single_apply]
    exact Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun b _ => by
      split_ifs
      exacts [hf v b, le_rfl]
  · simp only [layerPoint, Finset.sum_apply]
    rw [Finset.sum_comm, ← h1]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
    simp [add_comm]

/-- The weight at a label where the parts vanish. -/
theorem layerPoint_support {f : Fin n → Bool → ℝ} {p : Fin (2 * n + 1)}
    (hp : layerPoint inS f p ≠ 0) : ∃ v b, f v b ≠ 0 ∧ layerPlace inS v b = p := by
  by_contra hno
  push Not at hno
  refine hp ?_
  simp only [layerPoint, Finset.sum_apply, Pi.single_apply]
  refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun b _ => ?_
  split_ifs with h
  · exact by_contra fun hne => hno v b hne h.symm
  · rfl

section Cases

variable {x : Fin (2 * n + 1) → ℝ} (hx : x ∈ tetrahedraSpace (layerList inS Tp Tm Tr))
include hx

/-- The merged weights lie in the simplex. -/
theorem mergeWeights_mem_stdSimplex : mergeWeights inS x ∈ stdSimplex ℝ (Fin n) := by
  obtain ⟨⟨hpos, hsum⟩, l, hl, hsupp⟩ := mem_space_iff_support.1 hx
  refine ⟨fun v => ?_, ?_⟩
  · unfold mergeWeights
    have h1 := hpos (layerPlace inS v false)
    have h2 := hpos (layerPlace inS v true)
    split_ifs <;> linarith
  have hout : ∀ p : Fin (2 * n + 1), (∀ v b, layerPlace inS v b ≠ p) → x p = 0 := fun p hp => by
    by_contra hne
    rcases (mem_layerList inS).1 hl with ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ | ⟨u, -, a, -, rfl⟩
    · obtain ⟨v, -, e⟩ := (mem_sideMember inS).1 (hsupp p hne)
      exact hp v _ e
    · obtain ⟨v, -, e⟩ := (mem_sideMember inS).1 (hsupp p hne)
      exact hp v _ e
    · obtain ⟨v, -, ⟨-, e⟩ | ⟨-, e⟩⟩ := (mem_stairMember inS).1 (hsupp p hne) <;> exact hp v _ e
  let f : Fin n → Bool → ℝ := fun v b =>
    if b = true ∧ inS v ≠ true then 0 else x (layerPlace inS v b)
  have hfx : layerPoint inS f = x := by
    funext p
    by_cases hp : ∃ v b, layerPlace inS v b = p
    · obtain ⟨v, b, rfl⟩ := hp
      rw [layerPoint_apply]
      by_cases hS : inS v = true
      · simp [f, hS]
      · have e : layerPlace inS v b = layerPlace inS v false :=
          (layerPlace_eq_iff inS).2 ⟨rfl, fun h => absurd h hS⟩
        simp [f, hS, e]
    · push Not at hp
      rw [hout p hp]
      by_contra hne
      obtain ⟨v, b, -, e⟩ := layerPoint_support inS hne
      exact hp v b e
  calc ∑ v, mergeWeights inS x v = ∑ v : Fin n, ∑ b : Bool, f v b :=
        Finset.sum_congr rfl fun v _ => by
        rw [Fintype.sum_bool, mergeWeights]
        by_cases hS : inS v = true <;> simp [f, hS, add_comm]
    _ = ∑ p : Fin (2 * n + 1), layerPoint inS f p := by
        simp only [layerPoint, Finset.sum_apply]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        simp
    _ = 1 := by rw [hfx]; exact hsum

/-- **The three kinds of points**: on the upper side, on the lower side, or in a prism. -/
theorem layerCases :
    (∃ t ∈ Tp, (∀ v, mergeWeights inS x v ≠ 0 → v ∈ t) ∧
      ∀ v, inS v = true → x (layerPlace inS v false) = 0) ∨
    (∃ t ∈ Tm, (∀ v, mergeWeights inS x v ≠ 0 → v ∈ t) ∧
      ∀ v, inS v = true → x (layerPlace inS v true) = 0) ∨
    ∃ u ∈ Tr, ∃ a ∈ u, (∀ v, mergeWeights inS x v ≠ 0 → v ∈ u) ∧
      ∀ v, inS v = true → (a < v → x (layerPlace inS v false) = 0) ∧
        (v < a → x (layerPlace inS v true) = 0) := by
  obtain ⟨-, l, hl, hsupp⟩ := mem_space_iff_support.1 hx
  have hzero : ∀ p : Fin (2 * n + 1), (p : ℕ) ∉ l → x p = 0 := fun p hp =>
    not_not.1 fun hne => hp (hsupp p hne)
  have hw : ∀ v, mergeWeights inS x v ≠ 0 →
      x (layerPlace inS v false) ≠ 0 ∨ inS v = true ∧ x (layerPlace inS v true) ≠ 0 := by
    intro v hv
    by_contra hcon
    push Not at hcon
    refine hv ?_
    unfold mergeWeights
    split_ifs with hS
    · rw [hcon.1, hcon.2 hS, add_zero]
    · rw [hcon.1, add_zero]
  rcases (mem_layerList inS).1 hl with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨u, hu, a, ha, rfl⟩
  · refine .inl ⟨t, ht, fun v hv => ?_, fun v hS => hzero _ fun hm => ?_⟩
    · rcases hw v hv with h | ⟨-, h⟩ <;>
        obtain ⟨w, hw', e⟩ := (mem_sideMember inS).1 (hsupp _ h) <;>
        exact ((layerPlace_eq_iff inS).1 e).1 ▸ hw'
    · obtain ⟨w, -, e⟩ := (mem_sideMember inS).1 hm
      obtain ⟨rfl, h⟩ := (layerPlace_eq_iff inS).1 e
      simpa using h hS
  · refine .inr (.inl ⟨t, ht, fun v hv => ?_, fun v hS => hzero _ fun hm => ?_⟩)
    · rcases hw v hv with h | ⟨-, h⟩ <;>
        obtain ⟨w, hw', e⟩ := (mem_sideMember inS).1 (hsupp _ h) <;>
        exact ((layerPlace_eq_iff inS).1 e).1 ▸ hw'
    · obtain ⟨w, -, e⟩ := (mem_sideMember inS).1 hm
      obtain ⟨rfl, h⟩ := (layerPlace_eq_iff inS).1 e
      simpa using h hS
  · refine .inr (.inr ⟨u, hu, a, ha, fun v hv => ?_, fun v hS => ⟨fun hav => hzero _ fun hm => ?_,
      fun hva => hzero _ fun hm => ?_⟩⟩)
    · rcases hw v hv with h | ⟨-, h⟩ <;>
        obtain ⟨w, hw', ⟨-, e⟩ | ⟨-, e⟩⟩ := (mem_stairMember inS).1 (hsupp _ h) <;>
        exact ((layerPlace_eq_iff inS).1 e).1 ▸ hw'
    · obtain ⟨w, -, ⟨hwa, e⟩ | ⟨-, e⟩⟩ := (mem_stairMember inS).1 hm <;>
        obtain ⟨rfl, h⟩ := (layerPlace_eq_iff inS).1 e
      · exact hav.not_ge hwa
      · simpa using h hS
    · obtain ⟨w, hwu, ⟨-, e⟩ | ⟨haw, e⟩⟩ := (mem_stairMember inS).1 hm <;>
        obtain ⟨rfl, h⟩ := (layerPlace_eq_iff inS).1 e
      · simpa using h hS
      · exact hva.not_ge haw

/-- **Where only marked vertices have weight, weights and height determine the point.** -/
theorem apply_layerPlace_eq_of_marked (hS : ∀ v, mergeWeights inS x v ≠ 0 → inS v = true)
    {v : Fin n} (hv : inS v = true) :
    x (layerPlace inS v true) = min (mergeWeights inS x v)
      (max 0 (layerHeight inS x - ∑ w with v < w, mergeWeights inS x w)) := by
  obtain ⟨hpos, -⟩ := (mem_space_iff_support.1 hx).1
  obtain ⟨hwpos, hwsum⟩ := mergeWeights_mem_stdSimplex inS hx
  have hm : ∀ w, inS w = true →
      mergeWeights inS x w = x (layerPlace inS w false) + x (layerPlace inS w true) :=
    fun w hw => by simp [mergeWeights, hw]
  set up : Fin n → ℝ := fun w => if inS w = true then x (layerPlace inS w true) else 0
  have hupnn : ∀ w, 0 ≤ up w := fun w => by
    simp only [up]
    split_ifs
    exacts [hpos _, le_rfl]
  have hH : layerHeight inS x = ∑ w, up w := rfl
  have hle : ∀ w, up w ≤ mergeWeights inS x w := fun w => by
    simp only [up, mergeWeights]
    have := hpos (layerPlace inS w false)
    split_ifs <;> linarith
  have hupv : up v = x (layerPlace inS v true) := if_pos hv
  have hsplit : ∀ g : Fin n → ℝ,
      ∑ w, g w = (∑ w with w < v, g w) + g v + ∑ w with v < w, g w := fun g => by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < v), add_assoc]
    congr 1
    rw [show (Finset.univ.filter fun w => ¬ w < v) =
        insert v (Finset.univ.filter (v < ·)) by
      ext w; simp [le_iff_eq_or_lt, eq_comm],
      Finset.sum_insert (by simp)]
  rw [← hupv]
  rcases layerCases inS hx with ⟨t, -, -, hz⟩ | ⟨t, -, -, hz⟩ | ⟨u, -, a, -, -, hz⟩
  · have heq : ∀ w, up w = mergeWeights inS x w := fun w => by
      by_cases hw : inS w = true
      · simp [up, hw, hm w hw, hz w hw]
      · simp [up, hw, not_not.1 (mt (hS w) hw)]
    rw [hH, Finset.sum_congr rfl fun w _ => heq w, hsplit, heq]
    have h0 : 0 ≤ ∑ w with w < v, mergeWeights inS x w := Finset.sum_nonneg fun w _ => hwpos w
    exact (min_eq_left (le_max_of_le_right (by linarith))).symm
  · have heq : ∀ w, up w = 0 := fun w => by
      simp only [up]
      split_ifs with hw
      exacts [hz w hw, rfl]
    rw [hH, Finset.sum_congr rfl fun w _ => heq w, Finset.sum_const_zero, heq]
    have h0 : 0 ≤ ∑ w with v < w, mergeWeights inS x w := Finset.sum_nonneg fun w _ => hwpos w
    rw [max_eq_left (by linarith), min_eq_right (hwpos v)]
  · have hlow : ∀ w, w < a → up w = 0 := fun w hw => by
      simp only [up]
      split_ifs with hw'
      exacts [(hz w hw').2 hw, rfl]
    have hhigh : ∀ w, a < w → up w = mergeWeights inS x w := fun w hw => by
      by_cases hw' : inS w = true
      · simp [up, hw', hm w hw', (hz w hw').1 hw]
      · simp [up, hw', not_not.1 (mt (hS w) hw')]
    have hge : ∀ g : Fin n → ℝ, (∀ w, 0 ≤ g w) → 0 ≤ ∑ w with w < v, g w := fun g hg =>
      Finset.sum_nonneg fun w _ => hg w
    rcases lt_trichotomy v a with h | rfl | h
    · rw [hH, hsplit, hlow v h, Finset.sum_eq_zero fun w hw =>
        hlow w ((Finset.mem_filter.1 hw).2.trans h)]
      have h1 : (∑ w with v < w, up w) ≤ ∑ w with v < w, mergeWeights inS x w :=
        Finset.sum_le_sum fun w _ => hle w
      rw [max_eq_left (by linarith), min_eq_right (hwpos v)]
    · rw [hH, hsplit, Finset.sum_eq_zero (s := Finset.univ.filter (· < v)) fun w hw =>
        hlow w (Finset.mem_filter.1 hw).2,
        Finset.sum_congr rfl fun w hw => hhigh w (Finset.mem_filter.1 hw).2, zero_add,
        add_sub_cancel_right, max_eq_right (hupnn v), min_eq_right (hle v)]
    · rw [hH, hsplit, hhigh v h, Finset.sum_congr rfl (s₁ := Finset.univ.filter (v < ·))
        fun w hw => hhigh w (h.trans (Finset.mem_filter.1 hw).2)]
      have h1 := hge up hupnn
      exact (min_eq_left (le_max_of_le_right (by linarith))).symm

end Cases

/-- A side member holds every weight on its tetrahedron. -/
theorem exists_layerPoint_of_side {t : Finset (Fin n)} {b : Bool}
    (ht : bif b then t ∈ Tp else t ∈ Tm) {w : Fin n → ℝ} (hw : w ∈ stdSimplex ℝ (Fin n))
    (hsupp : ∀ v, w v ≠ 0 → v ∈ t) :
    ∃ x ∈ tetrahedraSpace (layerList inS Tp Tm Tr), mergeWeights inS x = w := by
  let f : Fin n → Bool → ℝ := fun v c => if c = b then w v else 0
  have hf : ∀ v, f v false + f v true = w v := fun v => by cases b <;> simp [f]
  refine ⟨layerPoint inS f, mem_space_iff_support.2 ⟨layerPoint_mem_stdSimplex inS (fun v c => ?_)
    ((Finset.sum_congr rfl fun v _ => hf v).trans hw.2), sideMember inS t b,
    (mem_layerList inS).2 ?_, fun p hp => ?_⟩,
    funext fun v => (mergeWeights_layerPoint inS f v).trans (hf v)⟩
  · simp only [f]
    split_ifs
    exacts [hw.1 v, le_rfl]
  · cases b
    · exact .inr (.inl ⟨t, ht, rfl⟩)
    · exact .inl ⟨t, ht, rfl⟩
  · obtain ⟨v, c, hne, rfl⟩ := layerPoint_support inS hp
    have hc : c = b := by_contra fun h => hne (if_neg h)
    subst hc
    exact (mem_sideMember inS).2 ⟨v, hsupp v (by simpa [f] using hne), rfl⟩

/-- **Every height over a triangle occurs.** -/
theorem exists_layerPoint_of_triangle (hr : ∀ u ∈ Tr, ∀ v ∈ u, inS v = true)
    {u : Finset (Fin n)} (hu : u ∈ Tr) {w : Fin n → ℝ} (hw : w ∈ stdSimplex ℝ (Fin n))
    (hsupp : ∀ v, w v ≠ 0 → v ∈ u) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ∃ x ∈ tetrahedraSpace (layerList inS Tp Tm Tr),
      mergeWeights inS x = w ∧ layerHeight inS x = τ := by
  let above : Fin n → ℝ := fun v => ∑ z ∈ u with v < z, w z
  have hu0 : ∑ z ∈ u, w z = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ u) fun z _ hz => not_not.1 (mt (hsupp z) hz), hw.2]
  have hne : u.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.1 h] at hu0
    simp at hu0
  have hins : ∀ v ∈ u, above v + w v = ∑ z ∈ u with v ≤ z, w z := fun v hv => by
    rw [show u.filter (v ≤ ·) = insert v (u.filter (v < ·)) by
      ext z; simp only [Finset.mem_filter, Finset.mem_insert, le_iff_eq_or_lt]
      constructor
      · rintro ⟨h1, rfl | h2⟩
        exacts [.inl rfl, .inr ⟨h1, h2⟩]
      · rintro (rfl | ⟨h1, h2⟩)
        exacts [⟨hv, .inl rfl⟩, ⟨h1, .inr h2⟩], Finset.sum_insert (by simp), add_comm]
  set A := u.filter fun v => τ ≤ above v + w v
  have hA : A.Nonempty := by
    refine ⟨u.min' hne, Finset.mem_filter.2 ⟨u.min'_mem hne, ?_⟩⟩
    rw [hins _ (u.min'_mem hne),
      Finset.filter_true_of_mem fun z hz => u.min'_le z hz, hu0]
    exact hτ.2
  set a := A.max' hA
  obtain ⟨hau, haτ⟩ := Finset.mem_filter.1 (A.max'_mem hA)
  have habove : above a ≤ τ := by
    by_contra hlt
    push Not at hlt
    rcases (u.filter (a < ·)).eq_empty_or_nonempty with h0 | h1
    · simp only [above, h0, Finset.sum_empty] at hlt
      exact hlt.not_ge hτ.1
    obtain ⟨ha'u, haa'⟩ := Finset.mem_filter.1 ((u.filter (a < ·)).min'_mem h1)
    set a' := (u.filter (a < ·)).min' h1
    refine haa'.not_ge (A.le_max' a' (Finset.mem_filter.2 ⟨ha'u, ?_⟩))
    rw [hins a' ha'u, show u.filter (a' ≤ ·) = u.filter (a < ·) from Finset.filter_congr
      fun z hz => ⟨haa'.trans_le, fun h => (u.filter (a < ·)).min'_le z
        (Finset.mem_filter.2 ⟨hz, h⟩)⟩]
    exact hlt.le
  let up : Fin n → ℝ := fun v =>
    if a < v then w v else if v = a then τ - above a else 0
  have hupa : up a = τ - above a := by simp [up]
  have hup : ∀ v, 0 ≤ up v ∧ up v ≤ w v := fun v => by
    simp only [up]
    split_ifs with h1 h2
    · exact ⟨hw.1 v, le_rfl⟩
    · subst h2
      constructor <;> linarith
    · exact ⟨le_rfl, hw.1 v⟩
  let f : Fin n → Bool → ℝ := fun v c => bif c then up v else w v - up v
  have hf : ∀ v, f v false + f v true = w v := fun v => by simp [f]
  refine ⟨layerPoint inS f, mem_space_iff_support.2 ⟨layerPoint_mem_stdSimplex inS
    (fun v c => ?_) ((Finset.sum_congr rfl fun v _ => hf v).trans hw.2), stairMember inS u a,
    (mem_layerList inS).2 (.inr (.inr ⟨u, hu, a, hau, rfl⟩)), fun p hp => ?_⟩,
    funext fun v => (mergeWeights_layerPoint inS f v).trans (hf v), ?_⟩
  · cases c
    · exact sub_nonneg.2 (hup v).2
    · exact (hup v).1
  · obtain ⟨v, c, hne', rfl⟩ := layerPoint_support inS hp
    refine (mem_stairMember inS).2 ⟨v, ?_, ?_⟩
    · refine hsupp v fun h0 => hne' ?_
      have := hup v
      cases c <;> simp only [f, cond_true, cond_false] <;> linarith
    · cases c
      · refine .inl ⟨le_of_not_gt fun h => hne' ?_, rfl⟩
        simp [f, up, h]
      · refine .inr ⟨le_of_not_gt fun h => hne' ?_, rfl⟩
        simp [f, up, h.not_gt, h.ne]
  · have hupu : ∀ v, v ∉ u → up v = 0 := fun v hv => by
      have h0 : w v = 0 := not_not.1 (mt (hsupp v) hv)
      linarith [hup v]
    calc layerHeight inS (layerPoint inS f) = ∑ v, up v :=
          Finset.sum_congr rfl fun v _ => by
            by_cases hS : inS v = true
            · simp [hS, layerPoint_apply, f]
            · rw [if_neg hS, hupu v fun h => hS (hr u hu v h)]
      _ = ∑ v ∈ u, up v := (Finset.sum_subset (Finset.subset_univ u) fun v _ hv => hupu v hv).symm
      _ = (∑ v ∈ u with a < v, up v) + ∑ v ∈ u with ¬ a < v, up v :=
          (Finset.sum_filter_add_sum_filter_not u (a < ·) up).symm
      _ = above a + (τ - above a) := by
          congr 1
          · exact Finset.sum_congr rfl fun v hv => if_pos (Finset.mem_filter.1 hv).2
          · rw [Finset.sum_eq_single a
              (fun v hv hva => by simp [up, (Finset.mem_filter.1 hv).2, hva])
              (fun h => absurd (Finset.mem_filter.2 ⟨hau, lt_irrefl a⟩) h), hupa]
      _ = τ := add_sub_cancel _ _

end NormalSurfaces.Haken
