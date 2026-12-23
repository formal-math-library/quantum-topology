/-
Continuous square roots of a complex function on subsets of a space.
-/
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# Continuous square roots on subsets

For a complex function `u` on a topological space and a subset `Y`, a continuous square root of
`u` on `Y` is a function `σ`, continuous on `Y`, with `σ² = u` there.  Whether one exists is the
simplest obstruction read off the double covering `z ↦ z²` of the punctured plane: a closed curve
along which `u` has no continuous square root is a curve along which `u` winds an odd number of
times around the origin.

This file contains what is needed to compute with this obstruction on sets glued from simple
pieces, without homology.

## Main definitions

* `SqrtSection.IsSqrtOn u σ Y`, `SqrtSection.HasSqrtOn u Y`: continuous square roots on a set.
* `SqrtSection.IsHandle u B τ e e'`: the set `τ` is a handle on `B` with ends `e` and `e'`.

## Main results

* `SqrtSection.IsSqrtOn.exists_sign`: uniqueness up to sign on preconnected sets.
* `SqrtSection.IsSqrtOn.exists_union`: pasting along closed sets.
* `SqrtSection.hasSqrtOn_union_iff_of_handle`: a handle attached to a piece by its two ends
  carries a square root exactly when the two transition signs agree.
* `SqrtSection.IsHandle.hasSqrtOn_union_iff`,
  `SqrtSection.IsHandle.hasSqrtOn_union_union_iff`: one handle closed up inside the base, and two
  handles joined to each other through the base.
* `SqrtSection.exists_continuousMap_sq_eq`, `SqrtSection.hasSqrtOn_image`: existence on simply
  connected spaces and on their embedded compact pieces.
* `SqrtSection.hasSqrtOn_image_iff`: transport along a map injective on a compact set.
* `SqrtSection.hasSqrtOn_prod_Icc_iff`: products with a segment of heights.
* `SqrtSection.not_hasSqrtOn_image_sphere`: the coordinate of the plane has no continuous square
  root on the boundary of an embedded disc around the origin.
-/

open Set Topology Metric

namespace SqrtSection

variable {X : Type*} [TopologicalSpace X]

/-- The function `σ` is a continuous square root of the function `u` on the set `Y`. -/
def IsSqrtOn (u σ : X → ℂ) (Y : Set X) : Prop :=
  ContinuousOn σ Y ∧ ∀ y ∈ Y, σ y ^ 2 = u y

/-- The function `u` has a continuous square root on the set `Y`. -/
def HasSqrtOn (u : X → ℂ) (Y : Set X) : Prop :=
  ∃ σ : X → ℂ, IsSqrtOn u σ Y

variable {u σ σ' : X → ℂ} {Y Z P Q : Set X}

/-- A continuous square root on a set is one on every subset. -/
theorem IsSqrtOn.mono (h : IsSqrtOn u σ Y) (hZ : Z ⊆ Y) : IsSqrtOn u σ Z :=
  ⟨h.1.mono hZ, fun y hy => h.2 y (hZ hy)⟩

/-- A function with a continuous square root on a set has one on every subset. -/
theorem HasSqrtOn.mono (h : HasSqrtOn u Y) (hZ : Z ⊆ Y) : HasSqrtOn u Z :=
  let ⟨σ, hσ⟩ := h
  ⟨σ, hσ.mono hZ⟩

/-- A function that agrees on the set with a continuous square root is one. -/
theorem IsSqrtOn.congr (h : IsSqrtOn u σ Y) (hσ : EqOn σ' σ Y) : IsSqrtOn u σ' Y :=
  ⟨h.1.congr hσ, fun y hy => by rw [hσ hy]; exact h.2 y hy⟩

/-- A continuous square root times a sign is a continuous square root. -/
theorem IsSqrtOn.const_mul (h : IsSqrtOn u σ Y) {η : ℂ} (hη : η = 1 ∨ η = -1) :
    IsSqrtOn u (fun y => η * σ y) Y := by
  refine ⟨continuousOn_const.mul h.1, fun y hy => ?_⟩
  rw [mul_pow, h.2 y hy]
  rcases hη with rfl | rfl <;> simp

/-- A square root of a nonzero number is not zero. -/
theorem IsSqrtOn.ne_zero (h : IsSqrtOn u σ Y) {y : X} (hy : y ∈ Y) (hu : u y ≠ 0) : σ y ≠ 0 := by
  intro h0
  have := h.2 y hy
  rw [h0] at this
  exact hu (by rw [← this]; simp)

/-- Two continuous square roots of a nowhere vanishing function on a preconnected set differ by
a sign. -/
theorem IsSqrtOn.exists_sign (h : IsSqrtOn u σ Y) (h' : IsSqrtOn u σ' Y) (hY : IsPreconnected Y)
    (hu : ∀ y ∈ Y, u y ≠ 0) : ∃ η : ℂ, (η = 1 ∨ η = -1) ∧ EqOn σ (fun y => η * σ' y) Y := by
  rcases Y.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, Or.inl rfl, fun y hy => absurd hy (notMem_empty y)⟩
  have hq : ∀ y ∈ Y, σ y / σ' y = 1 ∨ σ y / σ' y = -1 := by
    intro y hy
    have : (σ y / σ' y) * (σ y / σ' y) = 1 := by
      rw [← sq, div_pow, h.2 y hy, h'.2 y hy, div_self (hu y hy)]
    exact mul_self_eq_one_iff.mp this
  have hc : ContinuousOn (fun y => σ y / σ' y) Y :=
    h.1.div h'.1 fun y hy => h'.ne_zero hy (hu y hy)
  have hm : MapsTo (fun y => σ y / σ' y) Y ({1, -1} : Set ℂ) := fun y hy => hq y hy
  refine ⟨σ x₀ / σ' x₀, hq x₀ hx₀, fun y hy => ?_⟩
  have hconst : σ y / σ' y = σ x₀ / σ' x₀ :=
    hY.constant_of_mapsTo DiscreteTopology.isDiscrete hc hm hy hx₀
  change σ y = σ x₀ / σ' x₀ * σ' y
  rw [← hconst, div_mul_cancel₀ _ (h'.ne_zero hy (hu y hy))]

/-- Continuous square roots on two closed sets which agree on the intersection can be pasted to
a continuous square root on the union. -/
theorem IsSqrtOn.exists_union (hP : IsSqrtOn u σ P) (hQ : IsSqrtOn u σ' Q) (hPc : IsClosed P)
    (hQc : IsClosed Q) (h : EqOn σ σ' (P ∩ Q)) :
    ∃ ρ : X → ℂ, IsSqrtOn u ρ (P ∪ Q) ∧ EqOn ρ σ P ∧ EqOn ρ σ' Q := by
  classical
  have h1 : EqOn (P.piecewise σ σ') σ P := piecewise_eqOn P σ σ'
  have h2 : EqOn (P.piecewise σ σ') σ' Q := fun y hy => by
    by_cases hyP : y ∈ P
    · rw [piecewise_eq_of_mem _ _ _ hyP]
      exact h ⟨hyP, hy⟩
    · rw [piecewise_eq_of_notMem _ _ _ hyP]
  refine ⟨P.piecewise σ σ', ⟨(hP.1.congr h1).union_of_isClosed (hQ.1.congr h2) hPc hQc, ?_⟩,
    h1, h2⟩
  rintro y (hy | hy)
  · rw [h1 hy]
    exact hP.2 y hy
  · rw [h2 hy]
    exact hQ.2 y hy

/-- **A handle.**  Let `τ` and `P` be closed preconnected sets with continuous square roots
`στ` and `σP` of `u`, which does not vanish on them.  Suppose `τ` meets `P` in two non-empty
sets `e` and `e'`, that the two square roots agree on `e`, and that they agree on `e'` up to the
sign `η`.  Then `u` has a continuous square root on `τ ∪ P` exactly when `η = 1`. -/
theorem hasSqrtOn_union_iff_of_handle {σP στ : X → ℂ} {τ e e' : Set X} {η : ℂ}
    (hP : IsSqrtOn u σP P) (hPc : IsClosed P) (hPp : IsPreconnected P)
    (hτ : IsSqrtOn u στ τ) (hτc : IsClosed τ) (hτp : IsPreconnected τ)
    (hu : ∀ y ∈ τ ∪ P, u y ≠ 0) (he : e.Nonempty) (he' : e'.Nonempty) (hesub : e ⊆ τ ∩ P)
    (he'sub : e' ⊆ τ ∩ P) (hτP : τ ∩ P ⊆ e ∪ e') (h1 : EqOn στ σP e)
    (h2 : EqOn στ (fun y => η * σP y) e') : HasSqrtOn u (τ ∪ P) ↔ η = 1 := by
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨κ, -, hκ⟩ := (hσ.mono subset_union_right).exists_sign hP hPp
      fun y hy => hu y (Or.inr hy)
    obtain ⟨l, hl, hll⟩ := (hσ.mono subset_union_left).exists_sign hτ hτp
      fun y hy => hu y (Or.inl hy)
    obtain ⟨x, hx⟩ := he
    obtain ⟨y, hy⟩ := he'
    have hx0 : σP x ≠ 0 := hP.ne_zero (hesub hx).2 (hu x (Or.inr (hesub hx).2))
    have hy0 : σP y ≠ 0 := hP.ne_zero (he'sub hy).2 (hu y (Or.inr (he'sub hy).2))
    have a1 : σ x = κ * σP x := hκ (hesub hx).2
    have a2 : σ x = l * στ x := hll (hesub hx).1
    have a3 : σ y = κ * σP y := hκ (he'sub hy).2
    have a4 : σ y = l * στ y := hll (he'sub hy).1
    have a5 : στ y = η * σP y := h2 hy
    have e1 : κ * σP x = l * σP x := by
      rw [← a1, a2, h1 hx]
    have e2 : κ * σP y = l * (η * σP y) := by
      rw [← a3, a4, a5]
    have hκl : κ = l := mul_right_cancel₀ hx0 e1
    have hl0 : l ≠ 0 := by rcases hl with rfl | rfl <;> norm_num
    rw [hκl, ← mul_assoc] at e2
    have := mul_right_cancel₀ hy0 e2
    exact (mul_right_eq_self₀.mp this.symm).resolve_right hl0
  · rintro rfl
    have hag : EqOn στ σP (τ ∩ P) := by
      intro y hy
      rcases hτP hy with hy' | hy'
      · exact h1 hy'
      · exact (h2 hy').trans (one_mul _)
    obtain ⟨ρ, hρ, -, -⟩ := hτ.exists_union hP hτc hPc hag
    exact ⟨ρ, hρ⟩


/-! ### Handles -/

/-- The set `τ` is a *handle* on the set `B` with ends `e` and `e'`, for the function `u`: it is
closed and preconnected, `u` has a continuous square root on it and does not vanish on it, and
it meets `B` exactly in the two non-empty preconnected sets `e` and `e'`. -/
structure IsHandle (u : X → ℂ) (B τ e e' : Set X) : Prop where
  /-- A handle is closed. -/
  isClosed : IsClosed τ
  /-- A handle is preconnected. -/
  isPreconnected : IsPreconnected τ
  /-- The function has a continuous square root on a handle. -/
  hasSqrtOn : HasSqrtOn u τ
  /-- The function does not vanish on a handle. -/
  ne_zero : ∀ y ∈ τ, u y ≠ 0
  /-- The first end is preconnected. -/
  left_isPreconnected : IsPreconnected e
  /-- The first end is not empty. -/
  left_nonempty : e.Nonempty
  /-- The first end lies in the handle and in the base. -/
  left_subset : e ⊆ τ ∩ B
  /-- The second end is preconnected. -/
  right_isPreconnected : IsPreconnected e'
  /-- The second end is not empty. -/
  right_nonempty : e'.Nonempty
  /-- The second end lies in the handle and in the base. -/
  right_subset : e' ⊆ τ ∩ B
  /-- The handle meets the base only in its two ends. -/
  inter_subset : τ ∩ B ⊆ e ∪ e'

variable {B τ e e' : Set X}

/-- The two ends of a handle may be exchanged. -/
theorem IsHandle.symm (h : IsHandle u B τ e e') : IsHandle u B τ e' e :=
  { h with
    left_isPreconnected := h.right_isPreconnected
    left_nonempty := h.right_nonempty
    left_subset := h.right_subset
    right_isPreconnected := h.left_isPreconnected
    right_nonempty := h.left_nonempty
    right_subset := h.left_subset
    inter_subset := h.inter_subset.trans (union_comm e e').subset }

/-- On a handle there is a continuous square root which agrees with a given square root on the
base along the first end, and agrees with it up to a sign along the second end. -/
theorem IsHandle.exists_normal (h : IsHandle u B τ e e') {σB : X → ℂ} (hB : IsSqrtOn u σB B) :
    ∃ (στ : X → ℂ) (η : ℂ), (η = 1 ∨ η = -1) ∧ IsSqrtOn u στ τ ∧ EqOn στ σB e ∧
      EqOn στ (fun y => η * σB y) e' := by
  obtain ⟨σ₀, h₀⟩ := h.hasSqrtOn
  obtain ⟨κ, hκ, hκe⟩ := (h₀.mono (h.left_subset.trans inter_subset_left)).exists_sign
    (hB.mono (h.left_subset.trans inter_subset_right)) h.left_isPreconnected
    fun y hy => h.ne_zero y (h.left_subset hy).1
  have hκκ : κ * κ = 1 := by rcases hκ with rfl | rfl <;> norm_num
  have h₁ : IsSqrtOn u (fun y => κ * σ₀ y) τ := h₀.const_mul hκ
  obtain ⟨η, hη, hηe⟩ := (h₁.mono (h.right_subset.trans inter_subset_left)).exists_sign
    (hB.mono (h.right_subset.trans inter_subset_right)) h.right_isPreconnected
    fun y hy => h.ne_zero y (h.right_subset hy).1
  refine ⟨fun y => κ * σ₀ y, η, hη, h₁, fun y hy => ?_, hηe⟩
  have : σ₀ y = κ * σB y := hκe hy
  change κ * σ₀ y = σB y
  rw [this, ← mul_assoc, hκκ, one_mul]

/-- **A handle whose two ends lie in one piece of the base.**  If `R` is a closed preconnected
part of the base `B` which contains the two ends of a handle `τ`, then `u` has a continuous
square root on `τ ∪ R` exactly when it has one on `τ ∪ B`. -/
theorem IsHandle.hasSqrtOn_union_iff (h : IsHandle u B τ e e') (hB : HasSqrtOn u B)
    (hBc : IsClosed B) (hBp : IsPreconnected B) (huB : ∀ y ∈ B, u y ≠ 0) {R : Set X}
    (hRc : IsClosed R) (hRp : IsPreconnected R) (hRB : R ⊆ B) (he : e ⊆ R) (he' : e' ⊆ R) :
    HasSqrtOn u (τ ∪ R) ↔ HasSqrtOn u (τ ∪ B) := by
  obtain ⟨σB, hσB⟩ := hB
  obtain ⟨στ, η, -, hστ, h1, h2⟩ := h.exists_normal hσB
  have hu : ∀ y ∈ τ ∪ B, u y ≠ 0 := by
    rintro y (hy | hy)
    · exact h.ne_zero y hy
    · exact huB y hy
  have hR := hasSqrtOn_union_iff_of_handle (hσB.mono hRB) hRc hRp hστ h.isClosed
    h.isPreconnected (fun y hy => hu y (union_subset_union_right τ hRB hy)) h.left_nonempty
    h.right_nonempty (fun y hy => ⟨(h.left_subset hy).1, he hy⟩)
    (fun y hy => ⟨(h.right_subset hy).1, he' hy⟩)
    (fun y hy => h.inter_subset ⟨hy.1, hRB hy.2⟩) h1 h2
  have hB' := hasSqrtOn_union_iff_of_handle hσB hBc hBp hστ h.isClosed h.isPreconnected hu
    h.left_nonempty h.right_nonempty h.left_subset h.right_subset h.inter_subset h1 h2
  rw [hR, hB']

/-- **Two handles joined by two pieces of the base.**  Let `τ₁` and `τ₂` be disjoint handles on
`B`, and let `R₁`, `R₂` be disjoint closed preconnected parts of `B` such that `R₁` contains the
first end of each handle and `R₂` the second end of each.  Then `u` has a continuous square root
on `τ₁ ∪ τ₂ ∪ R₁ ∪ R₂` exactly when it has one on both or on neither of `τ₁ ∪ B` and `τ₂ ∪ B`. -/
theorem IsHandle.hasSqrtOn_union_union_iff {τ₁ τ₂ e₁ e₁' e₂ e₂' : Set X}
    (h₁ : IsHandle u B τ₁ e₁ e₁') (h₂ : IsHandle u B τ₂ e₂ e₂') (hB : HasSqrtOn u B)
    (hBc : IsClosed B) (hBp : IsPreconnected B) (huB : ∀ y ∈ B, u y ≠ 0)
    (hττ : Disjoint τ₁ τ₂) {R₁ R₂ : Set X} (hR₁c : IsClosed R₁) (hR₁p : IsPreconnected R₁)
    (hR₁B : R₁ ⊆ B) (hR₂c : IsClosed R₂) (hR₂p : IsPreconnected R₂) (hR₂B : R₂ ⊆ B)
    (hRR : Disjoint R₁ R₂) (he₁ : e₁ ⊆ R₁) (he₂ : e₂ ⊆ R₁) (he₁' : e₁' ⊆ R₂) (he₂' : e₂' ⊆ R₂) :
    HasSqrtOn u (τ₁ ∪ τ₂ ∪ R₁ ∪ R₂) ↔ (HasSqrtOn u (τ₁ ∪ B) ↔ HasSqrtOn u (τ₂ ∪ B)) := by
  obtain ⟨σB, hσB⟩ := hB
  obtain ⟨σ₁, η₁, hη₁, hσ₁, h11, h12⟩ := h₁.exists_normal hσB
  obtain ⟨σ₂, η₂, hη₂, hσ₂, h21, h22⟩ := h₂.exists_normal hσB
  have hu₁ : ∀ y ∈ τ₁ ∪ B, u y ≠ 0 := by
    rintro y (hy | hy)
    · exact h₁.ne_zero y hy
    · exact huB y hy
  have hu₂ : ∀ y ∈ τ₂ ∪ B, u y ≠ 0 := by
    rintro y (hy | hy)
    · exact h₂.ne_zero y hy
    · exact huB y hy
  have hB₁ := hasSqrtOn_union_iff_of_handle hσB hBc hBp hσ₁ h₁.isClosed h₁.isPreconnected hu₁
    h₁.left_nonempty h₁.right_nonempty h₁.left_subset h₁.right_subset h₁.inter_subset h11 h12
  have hB₂ := hasSqrtOn_union_iff_of_handle hσB hBc hBp hσ₂ h₂.isClosed h₂.isPreconnected hu₂
    h₂.left_nonempty h₂.right_nonempty h₂.left_subset h₂.right_subset h₂.inter_subset h21 h22
  -- a square root on `R₁ ∪ τ₂ ∪ R₂`
  have hag₁ : EqOn σB σ₂ (R₁ ∩ τ₂) := by
    rintro y ⟨hy1, hy2⟩
    rcases h₂.inter_subset ⟨hy2, hR₁B hy1⟩ with hy | hy
    · exact (h21 hy).symm
    · exact absurd (he₂' hy) (Set.disjoint_left.mp hRR hy1)
  obtain ⟨ρ', hρ', hρ'R, hρ'τ⟩ := (hσB.mono hR₁B).exists_union hσ₂ hR₁c h₂.isClosed hag₁
  have hag₂ : EqOn ρ' (fun y => η₂ * σB y) ((R₁ ∪ τ₂) ∩ R₂) := by
    rintro y ⟨hy1 | hy1, hy2⟩
    · exact absurd hy2 (Set.disjoint_left.mp hRR hy1)
    · rcases h₂.inter_subset ⟨hy1, hR₂B hy2⟩ with hy | hy
      · exact absurd hy2 (Set.disjoint_left.mp hRR (he₂ hy))
      · rw [hρ'τ hy1]
        exact h22 hy
  obtain ⟨ρ, hρ, hρ1, hρ2⟩ := hρ'.exists_union ((hσB.mono hR₂B).const_mul hη₂)
    (hR₁c.union h₂.isClosed) hR₂c hag₂
  have hPc : IsClosed ((R₁ ∪ τ₂) ∪ R₂) := (hR₁c.union h₂.isClosed).union hR₂c
  have hPp : IsPreconnected ((R₁ ∪ τ₂) ∪ R₂) := by
    obtain ⟨x, hx⟩ := h₂.left_nonempty
    obtain ⟨y, hy⟩ := h₂.right_nonempty
    have h1 : IsPreconnected (R₁ ∪ τ₂) :=
      hR₁p.union x (he₂ hx) (h₂.left_subset hx).1 h₂.isPreconnected
    exact h1.union y (Or.inr (h₂.right_subset hy).1) (he₂' hy) hR₂p
  have hη₂₂ : η₂ * η₂ = 1 := by rcases hη₂ with rfl | rfl <;> norm_num
  have hP := hasSqrtOn_union_iff_of_handle (η := η₁ * η₂) hρ hPc hPp hσ₁ h₁.isClosed
    h₁.isPreconnected
    (by
      rintro y (hy | (hy | hy) | hy)
      · exact h₁.ne_zero y hy
      · exact huB y (hR₁B hy)
      · exact h₂.ne_zero y hy
      · exact huB y (hR₂B hy))
    h₁.left_nonempty h₁.right_nonempty
    (fun y hy => ⟨(h₁.left_subset hy).1, Or.inl (Or.inl (he₁ hy))⟩)
    (fun y hy => ⟨(h₁.right_subset hy).1, Or.inr (he₁' hy)⟩)
    (by
      rintro y ⟨hy1, (hy2 | hy2) | hy2⟩
      · exact h₁.inter_subset ⟨hy1, hR₁B hy2⟩
      · exact absurd hy2 (Set.disjoint_left.mp hττ hy1)
      · exact h₁.inter_subset ⟨hy1, hR₂B hy2⟩)
    (by
      intro y hy
      rw [h11 hy, hρ1 (Or.inl (he₁ hy)), hρ'R (he₁ hy)])
    (by
      intro y hy
      have a1 : σ₁ y = η₁ * σB y := h12 hy
      have a2 : ρ y = η₂ * σB y := hρ2 (he₁' hy)
      change σ₁ y = η₁ * η₂ * ρ y
      rw [a1, a2]
      linear_combination (-(η₁ * σB y)) * hη₂₂)
  have hset : τ₁ ∪ τ₂ ∪ R₁ ∪ R₂ = τ₁ ∪ ((R₁ ∪ τ₂) ∪ R₂) := by
    rw [union_assoc τ₁ τ₂ R₁, union_comm τ₂ R₁, union_assoc τ₁ (R₁ ∪ τ₂) R₂]
  rw [hset, hP, hB₁, hB₂]
  rcases hη₁ with rfl | rfl <;> rcases hη₂ with rfl | rfl <;> norm_num


/-! ### Existence of square roots -/

/-- A nowhere vanishing continuous complex function on a simply connected, locally
path-connected space has a continuous square root. -/
theorem exists_continuousMap_sq_eq {V : Type*} [TopologicalSpace V] [SimplyConnectedSpace V]
    [LocallyPathConnectedSpace V] (f : C(V, ℂ)) (hf : ∀ v, f v ≠ 0) :
    ∃ F : C(V, ℂ), ∀ v, F v ^ 2 = f v := by
  obtain ⟨a₀⟩ : Nonempty V := inferInstance
  obtain ⟨e₀, he₀⟩ := IsAlgClosed.exists_pow_nat_eq (f a₀) (n := 2) (by norm_num)
  have cov : IsCoveringMapOn (fun x : ℂ => x ^ 2) {0}ᶜ := isCoveringMapOn_npow 2 (by norm_num)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts f (a₀ := a₀) (e₀ := e₀) he₀
    fun a => hf a
  exact ⟨F, fun v => congrFun hF v⟩

/-- A function on the image of a compact set under a continuous map into a Hausdorff space is
continuous on the image as soon as its composition with the map is continuous on the compact
set. -/
theorem continuousOn_image_of_comp {V Z : Type*} [TopologicalSpace V] [TopologicalSpace Z]
    [T2Space X] {K : Set V} (hK : IsCompact K) {g : V → X} (hg : ContinuousOn g K) {σ : X → Z}
    (h : ContinuousOn (σ ∘ g) K) : ContinuousOn σ (g '' K) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let g' : K → g '' K := fun v => ⟨g v, mem_image_of_mem g v.2⟩
  have hg' : Continuous g' := (continuousOn_iff_continuous_domRestrict.mp hg).subtype_mk _
  have hsurj : Function.Surjective g' := by
    rintro ⟨x, v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, rfl⟩
  have hq : IsQuotientMap g' := hg'.isClosedMap.isQuotientMap hg' hsurj
  rw [continuousOn_iff_continuous_domRestrict, hq.continuous_iff]
  exact continuousOn_iff_continuous_domRestrict.mp h

/-- **Square roots on embedded compact pieces.**  Let `g` be a continuous map from a simply
connected, locally path-connected space to a Hausdorff space and let `u` be a continuous complex
function which does not vanish on the range of `g`.  On the image of a compact set on which `g`
is injective, `u` has a continuous square root. -/
theorem hasSqrtOn_image {V : Type*} [TopologicalSpace V] [SimplyConnectedSpace V]
    [LocallyPathConnectedSpace V] [T2Space X] (hu : Continuous u) {g : V → X} (hg : Continuous g)
    (hne : ∀ v, u (g v) ≠ 0) {K : Set V} (hK : IsCompact K) (hinj : InjOn g K) :
    HasSqrtOn u (g '' K) := by
  obtain ⟨F, hF⟩ := exists_continuousMap_sq_eq ⟨fun v => u (g v), hu.comp hg⟩ hne
  have hinv : ∀ v ∈ K, Function.invFunOn g K (g v) = v := hinj.leftInvOn_invFunOn
  refine ⟨fun x => F (Function.invFunOn g K x), continuousOn_image_of_comp hK hg.continuousOn ?_,
    ?_⟩
  · refine F.continuous.continuousOn.congr fun v hv => ?_
    change F (Function.invFunOn g K (g v)) = F v
    rw [hinv v hv]
  · rintro _ ⟨v, hv, rfl⟩
    change F (Function.invFunOn g K (g v)) ^ 2 = u (g v)
    rw [hinv v hv]
    exact hF v

/-- **Transport along an embedding.**  Let `Φ` be continuous and injective on a compact set `Y`,
with values in a Hausdorff space, and suppose `u' ∘ Φ = u` on `Y`.  Then `u'` has a continuous
square root on `Φ '' Y` exactly when `u` has one on `Y`. -/
theorem hasSqrtOn_image_iff {X' : Type*} [TopologicalSpace X'] [T2Space X'] {u' : X' → ℂ}
    {Φ : X → X'} (hΦ : ContinuousOn Φ Y) (hinj : InjOn Φ Y) (hY : IsCompact Y)
    (huΦ : ∀ y ∈ Y, u' (Φ y) = u y) : HasSqrtOn u' (Φ '' Y) ↔ HasSqrtOn u Y := by
  constructor
  · rintro ⟨σ, hσc, hσ2⟩
    exact ⟨fun y => σ (Φ y), hσc.comp hΦ fun y hy => mem_image_of_mem Φ hy,
      fun y hy => by rw [hσ2 _ (mem_image_of_mem Φ hy), huΦ y hy]⟩
  · rintro ⟨σ, hσc, hσ2⟩
    rcases Y.eq_empty_or_nonempty with rfl | ⟨y₀, -⟩
    · rw [image_empty]
      exact ⟨fun _ => 0, continuousOn_empty _, fun y hy => absurd hy (notMem_empty y)⟩
    have : Nonempty X := ⟨y₀⟩
    have hinv : ∀ y ∈ Y, Function.invFunOn Φ Y (Φ y) = y := hinj.leftInvOn_invFunOn
    refine ⟨fun x => σ (Function.invFunOn Φ Y x), continuousOn_image_of_comp hY hΦ ?_, ?_⟩
    · refine hσc.congr fun y hy => ?_
      change σ (Function.invFunOn Φ Y (Φ y)) = σ y
      rw [hinv y hy]
    · rintro _ ⟨y, hy, rfl⟩
      change σ (Function.invFunOn Φ Y (Φ y)) ^ 2 = u' (Φ y)
      rw [hinv y hy, hσ2 y hy, huΦ y hy]

/-! ### Products with a segment -/

/-- A function which does not depend on the height has a continuous square root on the product
of a set with a nonempty segment of heights exactly when it has one on the set. -/
theorem hasSqrtOn_prod_Icc_iff {u : X → ℂ} {C : Set X} {a b : ℝ} (hab : a ≤ b) :
    HasSqrtOn (fun p : X × ℝ => u p.1) (C ×ˢ Icc a b) ↔ HasSqrtOn u C := by
  constructor
  · rintro ⟨σ, hσc, hσ2⟩
    exact ⟨fun x => σ (x, a),
      hσc.comp (by fun_prop : Continuous fun x : X => (x, a)).continuousOn
        (fun x hx => ⟨hx, left_mem_Icc.2 hab⟩),
      fun x hx => hσ2 (x, a) ⟨hx, left_mem_Icc.2 hab⟩⟩
  · rintro ⟨σ, hσc, hσ2⟩
    exact ⟨fun p => σ p.1, hσc.comp continuous_fst.continuousOn fun p hp => hp.1,
      fun p hp => hσ2 p.1 hp.1⟩

/-! ### A curve around a zero -/

/-- **A curve around a zero has no square root.**  Let `F` be continuous and injective on the
closed unit disc, with a zero in the open disc.  Then the coordinate `w` has no continuous square
root on the image of the unit circle: this image winds once around the origin. -/
theorem not_hasSqrtOn_image_sphere {F : ℂ → ℂ} (hF : ContinuousOn F (closedBall 0 1))
    (hinj : InjOn F (closedBall 0 1)) {a : ℂ} (ha : ‖a‖ < 1) (h0 : F a = 0) :
    ¬ HasSqrtOn (fun w : ℂ => w) (F '' sphere 0 1) := by
  rintro ⟨σ, hσc, hσ2⟩
  set r : ℝ := 1 - ‖a‖ with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hna : 0 ≤ ‖a‖ := norm_nonneg a
  let e : ℝ → ℂ := fun θ => Complex.exp (θ * Complex.I)
  have he : Continuous e := by fun_prop
  have hen : ∀ θ, ‖e θ‖ = 1 := fun θ => Complex.norm_exp_ofReal_mul_I θ
  have heπ : ∀ θ, e (θ + Real.pi) = -e θ := by
    intro θ
    show Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) = -Complex.exp (θ * Complex.I)
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have he2π : ∀ θ, e (θ + 2 * Real.pi) = e θ := by
    intro θ
    have : θ + 2 * Real.pi = θ + Real.pi + Real.pi := by ring
    rw [this, heπ, heπ, neg_neg]
  let c : ℝ → ℝ := fun s => max 0 (min s 1)
  have hc : Continuous c := by fun_prop
  have hc0 : ∀ s, 0 ≤ c s := fun s => le_max_left _ _
  have hc1 : ∀ s, c s ≤ 1 := fun s => max_le zero_le_one (min_le_right _ _)
  have hcz : c 0 = 0 := by simp [c]
  have hco : c 1 = 1 := by simp [c]
  let P : ℝ × ℝ → ℂ := fun p => ((1 - c p.1 + c p.1 * r : ℝ) : ℂ) * e p.2 + (c p.1 : ℂ) * a
  let Q : ℝ × ℝ → ℂ := fun p => a - ((c p.1 * r : ℝ) : ℂ) * e p.2
  have hP : Continuous P := by fun_prop
  have hQ : Continuous Q := by fun_prop
  have hPm : ∀ p, P p ∈ closedBall (0 : ℂ) 1 := by
    intro p
    rw [mem_closedBall, dist_zero_right]
    have h1 : 0 ≤ 1 - c p.1 + c p.1 * r := by nlinarith [hc0 p.1, hc1 p.1]
    calc ‖P p‖ ≤ ‖((1 - c p.1 + c p.1 * r : ℝ) : ℂ) * e p.2‖ + ‖(c p.1 : ℂ) * a‖ := norm_add_le _ _
      _ = (1 - c p.1 + c p.1 * r) + c p.1 * ‖a‖ := by
        rw [norm_mul, norm_mul, hen, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h1,
          Real.norm_of_nonneg (hc0 p.1), mul_one]
      _ = 1 := by rw [hr]; ring
  have hQm : ∀ p, Q p ∈ closedBall (0 : ℂ) 1 := by
    intro p
    rw [mem_closedBall, dist_zero_right]
    have h1 : 0 ≤ c p.1 * r := mul_nonneg (hc0 p.1) hr0.le
    calc ‖Q p‖ ≤ ‖a‖ + ‖((c p.1 * r : ℝ) : ℂ) * e p.2‖ := norm_sub_le _ _
      _ = ‖a‖ + c p.1 * r := by
        rw [norm_mul, hen, Complex.norm_real, Real.norm_of_nonneg h1, mul_one]
      _ ≤ ‖a‖ + 1 * r := by nlinarith [hc1 p.1]
      _ = 1 := by rw [hr]; ring
  have hPQ : ∀ p, P p ≠ Q p := by
    intro p hpq
    have h1 : 0 ≤ 1 - c p.1 + 2 * c p.1 * r := by nlinarith [hc0 p.1, hc1 p.1]
    have h2 : 0 ≤ 1 - c p.1 := by linarith [hc1 p.1]
    have e1 : P p - Q p =
        ((1 - c p.1 + 2 * c p.1 * r : ℝ) : ℂ) * e p.2 - ((1 - c p.1 : ℝ) : ℂ) * a := by
      simp only [P, Q]
      push_cast
      ring
    have h3 : ‖((1 - c p.1 + 2 * c p.1 * r : ℝ) : ℂ) * e p.2‖ - ‖((1 - c p.1 : ℝ) : ℂ) * a‖ ≤
        ‖P p - Q p‖ := by
      rw [e1]
      exact norm_sub_norm_le _ _
    rw [norm_mul, norm_mul, hen, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h1,
      Real.norm_of_nonneg h2, mul_one, hpq, sub_self, norm_zero] at h3
    have h4 : (1 - c p.1 + 2 * c p.1 * r) - (1 - c p.1) * ‖a‖ = (1 + c p.1) * r := by
      rw [hr]; ring
    rw [h4] at h3
    nlinarith [hc0 p.1]
  let h : ℝ × ℝ → ℂ := fun p => F (P p) - F (Q p)
  have hh : Continuous h := (hF.comp_continuous hP hPm).sub (hF.comp_continuous hQ hQm)
  have hne : ∀ p, h p ≠ 0 := fun p =>
    sub_ne_zero.2 fun heq => hPQ p (hinj (hPm p) (hQm p) heq)
  obtain ⟨G, hG⟩ := exists_continuousMap_sq_eq ⟨h, hh⟩ hne
  have hG' : ∀ p, G p ^ 2 = h p := hG
  -- the bottom edge
  have h0θ : ∀ θ : ℝ, h (0, θ) = F (e θ) := by
    intro θ
    simp only [h, P, Q, hcz]
    simp [h0]
  have hk : IsSqrtOn (fun θ : ℝ => h (0, θ)) (fun θ => σ (F (e θ))) univ := by
    refine ⟨(hσc.comp_continuous (hF.comp_continuous he fun θ => ?_) fun θ => ?_).continuousOn,
      fun θ _ => ?_⟩
    · rw [mem_closedBall, dist_zero_right, hen]
    · exact mem_image_of_mem F (by rw [mem_sphere, dist_zero_right, hen])
    · show σ (F (e θ)) ^ 2 = h (0, θ)
      rw [h0θ]
      exact hσ2 _ (mem_image_of_mem F (by rw [mem_sphere, dist_zero_right, hen]))
  have hG0 : IsSqrtOn (fun θ : ℝ => h (0, θ)) (fun θ => G (0, θ)) univ :=
    ⟨(G.continuous.comp (by fun_prop)).continuousOn, fun θ _ => hG' _⟩
  obtain ⟨η, -, hη⟩ := hG0.exists_sign hk isPreconnected_univ fun θ _ => hne _
  have hper0 : G (0, 0 + 2 * Real.pi) = G (0, 0) := by
    have h1 := hη (mem_univ (0 + 2 * Real.pi))
    have h2 := hη (mem_univ (0 : ℝ))
    simp only at h1 h2
    rw [h1, h2, he2π]
  -- periodicity everywhere
  have hper : ∀ p : ℝ × ℝ, h (p.1, p.2 + 2 * Real.pi) = h p := by
    intro p
    simp only [h, P, Q, he2π]
  have hGs : IsSqrtOn h (fun p => G (p.1, p.2 + 2 * Real.pi)) univ :=
    ⟨(G.continuous.comp (by fun_prop)).continuousOn, fun p _ => by
      show G (p.1, p.2 + 2 * Real.pi) ^ 2 = h p
      rw [hG', hper]⟩
  have hGu : IsSqrtOn h G univ := ⟨G.continuous.continuousOn, fun p _ => hG' p⟩
  obtain ⟨η', -, hη'⟩ := hGs.exists_sign hGu isPreconnected_univ fun p _ => hne p
  have hGne : ∀ p, G p ≠ 0 := fun p hp => hne p (by rw [← hG', hp]; simp)
  have hη'1 : η' = 1 := by
    have h1 := hη' (mem_univ ((0 : ℝ), (0 : ℝ)))
    simp only at h1
    rw [hper0] at h1
    exact (mul_right_cancel₀ (hGne _) (by rw [one_mul]; exact h1)).symm
  have hperG : ∀ θ : ℝ, G (1, θ + 2 * Real.pi) = G (1, θ) := by
    intro θ
    have h1 := hη' (mem_univ ((1 : ℝ), θ))
    simp only at h1
    rw [h1, hη'1, one_mul]
  -- the top edge
  have hanti : ∀ θ : ℝ, h (1, θ + Real.pi) = -h (1, θ) := by
    intro θ
    have hP1 : P (1, θ + Real.pi) = Q (1, θ) := by
      simp only [P, Q, hco, heπ]
      push_cast
      ring
    have hQ1 : Q (1, θ + Real.pi) = P (1, θ) := by
      simp only [P, Q, hco, heπ]
      push_cast
      ring
    show F (P (1, θ + Real.pi)) - F (Q (1, θ + Real.pi)) = -(F (P (1, θ)) - F (Q (1, θ)))
    rw [hP1, hQ1, neg_sub]
  have hm1 : IsSqrtOn (fun θ : ℝ => h (1, θ + Real.pi)) (fun θ => G (1, θ + Real.pi)) univ :=
    ⟨(G.continuous.comp (by fun_prop)).continuousOn, fun θ _ => hG' _⟩
  have hm2 : IsSqrtOn (fun θ : ℝ => h (1, θ + Real.pi)) (fun θ => Complex.I * G (1, θ)) univ :=
    ⟨(continuous_const.mul (G.continuous.comp (by fun_prop))).continuousOn, fun θ _ => by
      show (Complex.I * G (1, θ)) ^ 2 = h (1, θ + Real.pi)
      rw [mul_pow, Complex.I_sq, hG', hanti, neg_one_mul]⟩
  obtain ⟨κ, hκ, hκe⟩ := hm1.exists_sign hm2 isPreconnected_univ fun θ _ => hne _
  have hκ2 : (κ * Complex.I) * (κ * Complex.I) = -1 := by
    rcases hκ with rfl | rfl <;> simp
  have hfin : G (1, 0 + 2 * Real.pi) = -G (1, 0) := by
    have h1 := hκe (mem_univ (0 + Real.pi))
    have h2 := hκe (mem_univ (0 : ℝ))
    simp only at h1 h2
    have e2 : (0 : ℝ) + 2 * Real.pi = 0 + Real.pi + Real.pi := by ring
    rw [e2, h1, h2]
    linear_combination (G (1, 0)) * hκ2
  rw [hperG] at hfin
  have : G (1, 0) = 0 := by
    have h2 : (2 : ℂ) * G (1, 0) = 0 := by linear_combination hfin
    simpa using h2
  exact hGne _ this

end SqrtSection
