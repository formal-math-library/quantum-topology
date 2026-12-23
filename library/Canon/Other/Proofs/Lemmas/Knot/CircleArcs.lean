import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Lemmas.Knot.FlatDisc
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue

/-!
# Arcs of the standard unlink

The image of the standard unlink, the connectedness of the part of one of its circles cut off by
a vertical plane, and the separation of connected components by a function.
-/

noncomputable section

open Set

namespace Canon.CircleArcs

/-- The standard unlink consists of the horizontal unit circles about `(3i, 0, 0)`. -/
theorem mem_image_unlink {n : ℕ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ (Link.unlink n).image ↔
      x 2 = 0 ∧ ∃ i : Fin n, (x 0 - 3 * (i : ℝ)) ^ 2 + x 1 ^ 2 = 1 := by
  simp only [Link.image, Link.unlink, mem_iUnion, mem_range]
  constructor
  · rintro ⟨i, s, rfl⟩
    exact ⟨by simp [Link.unitCircleAt], i, by simp [Link.unitCircleAt]⟩
  · rintro ⟨h2, i, hi⟩
    have h : (!₂[x 0 - 3 * (i : ℝ), x 1, 0] : EuclideanSpace ℝ (Fin 3)) ∈
        (Link.unlink 1).image := by
      rw [FlatDisc.image_unlink_one]
      simpa using hi
    simp only [Link.image, Link.unlink, mem_iUnion, mem_range] at h
    obtain ⟨j, s, hs⟩ := h
    refine ⟨i, s, ?_⟩
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hs
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) hs
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    simp [Link.unitCircleAt] at h0 h1
    ext k
    fin_cases k <;> simp [Link.unitCircleAt, h0, h1, h2]

/-- The shadow of the standard unlink. -/
theorem shadow_unlink (n : ℕ) (i : Fin n) (s : ℝ) :
    (Link.unlink n).shadow i s =
      (3 * (i : ℝ) + Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s)) := by
  simp [Link.shadow, Link.unlink, Link.unitCircleAt]

/-- The part of a horizontal unit circle beyond a vertical line on one side of its centre. -/
def arc (c σ a : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 2 = 0 ∧ (x 0 - c) ^ 2 + x 1 ^ 2 = 1 ∧ a ≤ σ * (x 0 - c)}

/-- Such a part of a circle is connected. -/
theorem isPreconnected_arc {c σ a : ℝ} (hσ : σ = 1 ∨ σ = -1) (ha : 0 ≤ a) :
    IsPreconnected (arc c σ a) := by
  have key : arc c σ a = (fun y : ℝ => (!₂[c + σ * Real.sqrt (1 - y ^ 2), y, 0] :
      EuclideanSpace ℝ (Fin 3))) '' {y | y ^ 2 ≤ 1 - a ^ 2} := by
    ext x
    constructor
    · rintro ⟨h2, hc, hax⟩
      have hsq : Real.sqrt (1 - x 1 ^ 2) = σ * (x 0 - c) := by
        rw [show 1 - x 1 ^ 2 = (σ * (x 0 - c)) ^ 2 by rcases hσ with rfl | rfl <;> linarith]
        exact Real.sqrt_sq (ha.trans hax)
      refine ⟨x 1, ?_, ?_⟩
      · show x 1 ^ 2 ≤ 1 - a ^ 2
        rcases hσ with rfl | rfl <;> nlinarith
      · ext k
        fin_cases k <;> simp [hsq, h2]
        rcases hσ with rfl | rfl <;> ring
    · rintro ⟨y, hy, rfl⟩
      have hy' : y ^ 2 ≤ 1 - a ^ 2 := hy
      have hle : a ≤ Real.sqrt (1 - y ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
      refine ⟨by simp, ?_, ?_⟩
      · simp [mul_pow, Real.sq_sqrt (show 0 ≤ 1 - y ^ 2 by nlinarith)]
        rcases hσ with rfl | rfl <;> ring
      · simpa [← mul_assoc, show σ * σ = 1 by rcases hσ with rfl | rfl <;> norm_num] using hle
  rw [key]
  refine IsPreconnected.image ?_ _ (Continuous.continuousOn (by fun_prop))
  by_cases h : 0 ≤ 1 - a ^ 2
  · have : {y : ℝ | y ^ 2 ≤ 1 - a ^ 2} = Icc (-Real.sqrt (1 - a ^ 2)) (Real.sqrt (1 - a ^ 2)) := by
      ext y
      exact Real.sq_le h
    rw [this]
    exact isPreconnected_Icc
  · convert isPreconnected_empty (α := ℝ)
    exact eq_empty_iff_forall_notMem.2 fun y (hy : y ^ 2 ≤ 1 - a ^ 2) =>
      h ((sq_nonneg y).trans hy)

/-- A function that omits a value on a set separates the points on the two sides of it. -/
theorem notMem_connectedComponentIn {α : Type*} [TopologicalSpace α] {X : Set α} {f : α → ℝ}
    (hf : Continuous f) {c : ℝ} (hX : ∀ x ∈ X, f x ≠ c) {p q : α} (hp : p ∈ X)
    (h : (f p < c ∧ c < f q) ∨ (f q < c ∧ c < f p)) : q ∉ connectedComponentIn X p := by
  intro hq
  have hsub : (f '' connectedComponentIn X p).OrdConnected :=
    (isPreconnected_connectedComponentIn.image f hf.continuousOn).ordConnected
  have hp' := mem_image_of_mem f (mem_connectedComponentIn hp)
  have hq' := mem_image_of_mem f hq
  obtain ⟨x, hx, hxc⟩ : c ∈ f '' connectedComponentIn X p := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hsub.out hp' hq' ⟨h1.le, h2.le⟩
    · exact hsub.out hq' hp' ⟨h1.le, h2.le⟩
  exact hX x (connectedComponentIn_subset _ _ hx) hxc

/-- Points on different sides of an omitted value lie in different components. -/
theorem connectedComponentIn_ne {α : Type*} [TopologicalSpace α] {X : Set α} {f : α → ℝ}
    (hf : Continuous f) {c : ℝ} (hX : ∀ x ∈ X, f x ≠ c) {p q : α} (hp : p ∈ X) (hq : q ∈ X)
    (h : (f p < c ∧ c < f q) ∨ (f q < c ∧ c < f p)) :
    connectedComponentIn X p ≠ connectedComponentIn X q :=
  fun e => notMem_connectedComponentIn hf hX hp h (e ▸ mem_connectedComponentIn hq)

end Canon.CircleArcs
