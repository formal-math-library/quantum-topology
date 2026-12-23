/-
The model of a triple line in coordinates.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.Fan
import Canon.Topology.ThreeManifold.Shadow.Basic

/-!
# The model of a triple line

A point of the triple line model has a place along the line and a distance to it on one of the three
wings.

## Main results

* `SimplePolyhedron.edgePoint`, `edgeCoord`: the points and their distances on the wings.
* `SimplePolyhedron.isFan_edge`: the three wings meet at `0`.
-/

noncomputable section

open Set Topology Filter

namespace SimplePolyhedron

/-- The point at the place `t` with the distances `c` on the three wings. -/
def edgePoint (t : ℝ) (c : Fin 3 → ℝ) : Fin 3 → ℝ := ![t, c 0 - c 2, c 1 - c 2]

/-- The distance from the line on the wing `k`. -/
def edgeCoord (y : Fin 3 → ℝ) (k : Fin 3) : ℝ := ![y 1, y 2, 0] k - min (min (y 1) (y 2)) 0

theorem continuous_edgeCoord (k : Fin 3) : Continuous fun y => edgeCoord y k := by
  unfold edgeCoord
  fin_cases k <;> simp <;> fun_prop

theorem continuous_edgePoint : Continuous fun p : ℝ × (Fin 3 → ℝ) => edgePoint p.1 p.2 := by
  unfold edgePoint
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

theorem edgeCoord_nonneg (y : Fin 3 → ℝ) (k : Fin 3) : 0 ≤ edgeCoord y k := by
  unfold edgeCoord
  fin_cases k <;> simp

theorem edgePoint_edgeCoord (y : Fin 3 → ℝ) : edgePoint (y 0) (edgeCoord y) = y := by
  funext i
  fin_cases i <;> simp [edgePoint, edgeCoord]

/-- At most one of the distances is not zero. -/
def IsWingVector (c : Fin 3 → ℝ) : Prop := (∀ k, 0 ≤ c k) ∧ ∀ k l, k ≠ l → c k = 0 ∨ c l = 0

theorem edgeCoord_edgePoint {c : Fin 3 → ℝ} (hc : IsWingVector c) (t : ℝ) :
    edgeCoord (edgePoint t c) = c := by
  have hm : min (min (c 0 - c 2) (c 1 - c 2)) 0 = -c 2 := by
    have h0 := hc.1 0; have h1 := hc.1 1; have h2 := hc.1 2
    rcases hc.2 0 1 (by decide) with h | h <;> rcases hc.2 0 2 (by decide) with h' | h' <;>
      rcases hc.2 1 2 (by decide) with h'' | h'' <;>
      simp only [h, h', h''] at * <;> simp [*]
  funext k
  fin_cases k <;> simp [edgeCoord, edgePoint, hm]

theorem mem_edge_iff {y : Fin 3 → ℝ} :
    y ∈ LocalModel.edge.carrier ↔ IsWingVector (edgeCoord y) := by
  constructor
  · rintro hy
    obtain ⟨k, t, -, s, hs, rfl⟩ := mem_iUnion.1 hy
    have h : t • ![1, 0, 0] + s • wing k = edgePoint t (Pi.single k s) := by
      funext i
      fin_cases k <;> fin_cases i <;> simp [edgePoint, wing]
    have hw : IsWingVector (Pi.single k s) := by
      refine ⟨fun l => ?_, fun l m hlm => ?_⟩
      · rcases eq_or_ne l k with rfl | hl <;> simp [*]
      · by_cases h : l = k
        · exact Or.inr (Pi.single_eq_of_ne (h ▸ hlm.symm) _)
        · exact Or.inl (Pi.single_eq_of_ne h _)
    rw [h, edgeCoord_edgePoint hw]
    exact hw
  · intro h
    obtain ⟨k, hk⟩ : ∃ k, ∀ l, l ≠ k → edgeCoord y l = 0 := by
      by_cases h' : ∃ k, edgeCoord y k ≠ 0
      · obtain ⟨k, hk⟩ := h'
        exact ⟨k, fun l hl => (h.2 l k hl).resolve_right hk⟩
      · push Not at h'
        exact ⟨0, fun l _ => h' l⟩
    refine mem_iUnion.2 ⟨k, y 0, mem_univ _, edgeCoord y k, h.1 k, ?_⟩
    conv_lhs => rw [← edgePoint_edgeCoord y]
    funext i
    have h0 := hk 0; have h1 := hk 1; have h2 := hk 2
    fin_cases k <;> fin_cases i <;> simp [edgePoint, wing] at * <;> simp [*]

theorem edgePoint_mem {c : Fin 3 → ℝ} (hc : IsWingVector c) (t : ℝ) :
    edgePoint t c ∈ LocalModel.edge.carrier := by
  rw [mem_edge_iff, edgeCoord_edgePoint hc]
  exact hc

theorem edgePoint_zero : edgePoint 0 0 = 0 := by
  funext i
  fin_cases i <;> simp [edgePoint]

/-- The centre of the model. -/
def edgeZero : LocalModel.edge.carrier :=
  ⟨0, edgePoint_zero ▸ edgePoint_mem ⟨fun _ => le_rfl, fun _ _ _ => Or.inl rfl⟩ 0⟩

/-- The wing `k` without the line. -/
def edgeSheet (k : Fin 3) : Set LocalModel.edge.carrier := {y | 0 < edgeCoord y k}

theorem isWingVector_single (k : Fin 3) {s : ℝ} (hs : 0 ≤ s) : IsWingVector (Pi.single k s) := by
  refine ⟨fun l => ?_, fun l m hlm => ?_⟩
  · rcases eq_or_ne l k with rfl | hl <;> simp [*]
  · by_cases h : l = k
    · exact Or.inr (Pi.single_eq_of_ne (h ▸ hlm.symm) _)
    · exact Or.inl (Pi.single_eq_of_ne h _)

theorem isOpen_edgeSheet (k : Fin 3) : IsOpen (edgeSheet k) :=
  isOpen_lt continuous_const ((continuous_edgeCoord k).comp continuous_subtype_val)

theorem eq_of_mem_edgeSheet {k l : Fin 3} {y : LocalModel.edge.carrier} (hk : y ∈ edgeSheet k)
    (hl : y ∈ edgeSheet l) : k = l := by
  by_contra h
  rcases (mem_edge_iff.1 y.2).2 k l h with h' | h'
  · exact hk.ne' h'
  · exact hl.ne' h'

theorem image_edgeSheet (k : Fin 3) : Subtype.val '' edgeSheet k =
    {y | ∃ t s : ℝ, 0 < s ∧ y = edgePoint t (Pi.single k s)} := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(z : Fin 3 → ℝ) 0, edgeCoord z k, hz, ?_⟩
    conv_lhs => rw [← edgePoint_edgeCoord z]
    congr 1
    funext l
    rcases eq_or_ne l k with rfl | hl
    · simp
    · rw [Pi.single_eq_of_ne hl]
      exact ((mem_edge_iff.1 z.2).2 l k hl).resolve_right hz.ne'
  · rintro ⟨t, s, hs, rfl⟩
    refine ⟨⟨_, edgePoint_mem (isWingVector_single k hs.le) t⟩, ?_, rfl⟩
    show 0 < edgeCoord (edgePoint t (Pi.single k s)) k
    rw [edgeCoord_edgePoint (isWingVector_single k hs.le)]
    simpa using hs

/-- **The three wings meet at the centre.** -/
theorem isFan_edge : IsFan edgeZero edgeSheet := by
  refine isFan_of_convex (fun k => ?_) (fun k => ?_) (fun k l y => eq_of_mem_edgeSheet)
    fun k => ⟨edgeSheet k, isOpen_edgeSheet k, subset_rfl, fun l ⟨y, hy, hy'⟩ =>
      eq_of_mem_edgeSheet hy hy'⟩
  · rw [image_edgeSheet]
    rintro _ ⟨t, s, hs, rfl⟩ _ ⟨t', s', hs', rfl⟩ a b ha hb hab
    refine ⟨a * t + b * t', a * s + b * s', ?_, ?_⟩
    · rcases ha.eq_or_lt with rfl | ha
      · have : b = 1 := by linarith
        subst this
        linarith
      · nlinarith [mul_pos ha hs, mul_nonneg hb hs'.le]
    · funext i
      fin_cases k <;> fin_cases i <;> simp [edgePoint] <;> ring
  · refine mem_closure_iff_seq_limit.2 ?_
    have hc : Continuous fun s : ℝ => edgePoint 0 (Pi.single k s) :=
      continuous_edgePoint.comp (continuous_const.prodMk (continuous_single k))
    have hmem : ∀ n : ℕ,
        edgePoint 0 (Pi.single k (1 / ((n : ℝ) + 1))) ∈ Subtype.val '' edgeSheet k := fun n =>
      image_edgeSheet k ▸ ⟨0, _, by positivity, rfl⟩
    choose y hy hyv using hmem
    refine ⟨y, hy, tendsto_subtype_rng.2 ?_⟩
    simp only [hyv]
    refine (hc.tendsto' 0 _ ?_).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [Pi.single_zero, edgePoint_zero]
    rfl

end SimplePolyhedron
