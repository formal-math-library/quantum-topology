/-
Tests for Morse functions on a bordism.
-/
import Canon.Manifold.BordismMorse
import Canon.Manifold.Morse.Sanity
import Canon.Bordism.Morse
import Canon.Lemmas.Manifold.IntervalMorse
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.CylinderHeight
import Canon.Lemmas.Bordism.MorseChart
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Tests for `Manifold.IsBordismMorseFunction`

General properties.  A compatible function is constant on each end, strictly smaller on the
incoming end than on the outgoing end, smallest on the incoming end and largest on the outgoing
end; the two ends are its extreme level sets; no point of the boundary is critical.  For a Morse
function on a bordism the critical points are interior points and each of them has a
neighbourhood without other critical points.  Finiteness of the critical set follows from the
other clauses.  The two ends of a bordism are closed embeddings, a bordism read backwards is a
bordism, and `c - f` is a Morse function on the bordism read backwards.

The interval `[0, 1]` is a bordism from a point to a point.  For a function `g` of one real
variable, the restriction of `g` to the interval is compatible, or a Morse function, exactly
when `g` satisfies explicit conditions on its values and its first two derivatives.  Examples:
the inclusion of the interval (no critical point) and `6 t³ - 9 t² + 4 t` (two critical points,
`1/3` and `2/3`).  Non-examples: constants, the inclusion with the two ends exchanged,
`2 t - t²` (the end `1` is a critical point), `(2 t - 1)³` (compatible, with a degenerate critical
point), `t + (t - 1/2) |t - 1/2|` (compatible, without critical points, but not smooth), two
maps that do not make the interval a bordism, the inclusion of the interval over the empty
manifold and the end point `1`, which leave the end point `0` out, and the inclusion over two
points sent to the end point `0`.  However the interval is made a bordism, its two ends have
two points in all.
-/

namespace Manifold

namespace BordismMorseSanity

open scoped Manifold ContDiff
open Set Topology Filter

section Compatible

variable {n : ℕ} [NeZero n]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace n) X]
  {Y₀ Y₁ : Type*} {θ₀ : Y₀ → X} {θ₁ : Y₁ → X} {f : X → ℝ}

/-- Property. A compatible function takes a strictly smaller value at every point of the
incoming end than at every point of the outgoing end. -/
theorem apply_lt_apply (h : IsBordismCompatible n θ₀ θ₁ f) (y₀ : Y₀) (y₁ : Y₁) :
    f (θ₀ y₀) < f (θ₁ y₁) := by
  obtain ⟨t₀, t₁, hlt, -, -, -, h0, h1⟩ := h
  have e0 : θ₀ y₀ ∈ f ⁻¹' {t₀} := h0 ▸ mem_range_self y₀
  have e1 : θ₁ y₁ ∈ f ⁻¹' {t₁} := h1 ▸ mem_range_self y₁
  rw [show f (θ₀ y₀) = t₀ from e0, show f (θ₁ y₁) = t₁ from e1]
  exact hlt

/-- Property. A compatible function takes its least value on the incoming end. -/
theorem apply_le (h : IsBordismCompatible n θ₀ θ₁ f) (y₀ : Y₀) (x : X) : f (θ₀ y₀) ≤ f x := by
  obtain ⟨t₀, t₁, -, -, -, hmem, h0, -⟩ := h
  have e0 : θ₀ y₀ ∈ f ⁻¹' {t₀} := h0 ▸ mem_range_self y₀
  rw [show f (θ₀ y₀) = t₀ from e0]
  exact (hmem x).1

/-- Property. A compatible function takes its greatest value on the outgoing end. -/
theorem le_apply (h : IsBordismCompatible n θ₀ θ₁ f) (y₁ : Y₁) (x : X) : f x ≤ f (θ₁ y₁) := by
  obtain ⟨t₀, t₁, -, -, -, hmem, -, h1⟩ := h
  have e1 : θ₁ y₁ ∈ f ⁻¹' {t₁} := h1 ▸ mem_range_self y₁
  rw [show f (θ₁ y₁) = t₁ from e1]
  exact (hmem x).2

/-- Property. The incoming end is a level set of a compatible function: the points where the
function takes the value that it has at a point of the incoming end. -/
theorem preimage_apply_left (h : IsBordismCompatible n θ₀ θ₁ f) (y₀ : Y₀) :
    f ⁻¹' {f (θ₀ y₀)} = range θ₀ := by
  obtain ⟨t₀, t₁, -, -, -, -, h0, -⟩ := h
  have e0 : θ₀ y₀ ∈ f ⁻¹' {t₀} := h0 ▸ mem_range_self y₀
  rw [show f (θ₀ y₀) = t₀ from e0, h0]

/-- Property. The outgoing end is a level set of a compatible function. -/
theorem preimage_apply_right (h : IsBordismCompatible n θ₀ θ₁ f) (y₁ : Y₁) :
    f ⁻¹' {f (θ₁ y₁)} = range θ₁ := by
  obtain ⟨t₀, t₁, -, -, -, -, -, h1⟩ := h
  have e1 : θ₁ y₁ ∈ f ⁻¹' {t₁} := h1 ▸ mem_range_self y₁
  rw [show f (θ₁ y₁) = t₁ from e1, h1]

/-- Property. The two ends of a function compatible with them are disjoint. -/
theorem disjoint_range (h : IsBordismCompatible n θ₀ θ₁ f) :
    Disjoint (range θ₀) (range θ₁) := by
  rw [Set.disjoint_left]
  rintro _ ⟨y₀, rfl⟩ ⟨y₁, hy⟩
  exact (apply_lt_apply h y₀ y₁).ne (congrArg f hy).symm

/-- Property. No point of the two ends is a critical point of a compatible function. -/
theorem not_isCriticalPoint_of_mem_range (h : IsBordismCompatible n θ₀ θ₁ f) {x : X}
    (hx : x ∈ range θ₀ ∪ range θ₁) : ¬ IsCriticalPoint (𝓡∂ n) f x := by
  obtain ⟨t₀, t₁, -, hr0, hr1, -, h0, h1⟩ := h
  rcases hx with hx | hx
  · rw [← h0] at hx
    exact ((isRegularValue_real_iff.1 hr0) x hx).2
  · rw [← h1] at hx
    exact ((isRegularValue_real_iff.1 hr1) x hx).2

end Compatible

section General

variable {m n : ℕ} [NeZero n]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace n) X]
  {Y₀ : Type*} [TopologicalSpace Y₀] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y₀]
  {Y₁ : Type*} [TopologicalSpace Y₁] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y₁]
  {θ₀ : Y₀ → X} {θ₁ : Y₁ → X} {f : X → ℝ}

/-- Property. On a bordism, the critical points of a compatible function are interior points. -/
theorem isInteriorPoint_of_isCriticalPoint (hB : IsBordism m n θ₀ θ₁)
    (h : IsBordismCompatible n θ₀ θ₁ f) {x : X} (hx : IsCriticalPoint (𝓡∂ n) f x) :
    (𝓡∂ n).IsInteriorPoint x := by
  obtain ⟨-, -, -, -, -, -, -, hbd⟩ := hB
  refine ((𝓡∂ n).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun hb => ?_
  have hmem : x ∈ (𝓡∂ n).boundary X := hb
  rw [hbd] at hmem
  exact not_isCriticalPoint_of_mem_range h hmem hx

/-- Property. The critical points of a Morse function on a bordism are isolated: every point,
so every critical point, has an open neighbourhood that contains no other critical point. -/
theorem exists_isOpen_forall_isCriticalPoint_eq [IsManifold (𝓡∂ n) ∞ X] (h : IsBordismMorseFunction m n θ₀ θ₁ f) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, IsCriticalPoint (𝓡∂ n) f y → y = x := by
  obtain ⟨⟨-, ⟨-, hT, -⟩, -⟩, -, -, hfin, -⟩ := h
  have := hT
  refine ⟨({y | IsCriticalPoint (𝓡∂ n) f y} \ {x})ᶜ,
    (hfin.subset sdiff_subset).isClosed.isOpen_compl, fun hmem => hmem.2 rfl, fun y hy hc => ?_⟩
  by_contra hne
  exact hy ⟨hc, hne⟩

/-- Property. In the definition of a Morse function on a bordism the finiteness of the set of
critical points follows from the other clauses: a compatible smooth function on a bordism all of
whose critical points are non-degenerate is a Morse function. -/
theorem isBordismMorseFunction_iff [IsManifold (𝓡∂ n) ∞ X] :
    IsBordismMorseFunction m n θ₀ θ₁ f ↔ IsBordism m n θ₀ θ₁ ∧ ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ f ∧
      IsBordismCompatible n θ₀ θ₁ f ∧
      ∀ x, IsCriticalPoint (𝓡∂ n) f x → IsNondegenerateCriticalPointB (𝓡∂ n) f x := by
  refine ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩, ?_⟩
  rintro ⟨hB, hf, hc, hnd⟩
  refine ⟨hB, hf, hc, ?_, hnd⟩
  have hB' := hB
  obtain ⟨-, ⟨hXc, hXt, hXm⟩, -⟩ := hB'
  have := hXc
  have := hXt
  have := hXm
  have : IsManifold (𝓡∂ n) 1 X := IsManifold.of_le (n := ∞) (by simp)
  have hclosed : IsClosed {x | IsCriticalPoint (𝓡∂ n) f x} :=
    isClosed_setOf_isCriticalPoint (hf.of_le (by simp))
  refine hclosed.isCompact.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun p hp => ?_)
  have hev := MorseSanity.IsNondegenerateCriticalPointB.eventually_not_isCriticalPoint_of_isInteriorPoint
    (𝓡∂ n) (hnd p hp) hf (isInteriorPoint_of_isCriticalPoint hB hc hp)
  obtain ⟨U, hU, hpU, hUc⟩ := mem_nhdsWithin.1 hev
  refine ⟨U, hU, ?_⟩
  ext y
  constructor
  · rintro ⟨hyU, hyc⟩
    by_contra hne
    exact hUc ⟨hyU, hne⟩ hyc
  · rintro rfl
    exact ⟨hpU, hp⟩

/-- Property. The two ends of a bordism are closed embeddings. -/
theorem isClosedEmbedding_of_isBordism (h : IsBordism m n θ₀ θ₁) :
    IsClosedEmbedding θ₀ ∧ IsClosedEmbedding θ₁ := by
  obtain ⟨-, ⟨-, hXt, -⟩, ⟨hc₀, -, -⟩, ⟨hc₁, -, -⟩, h₀, h₁, -, -⟩ := h
  have := hXt
  have := hc₀
  have := hc₁
  exact ⟨h₀.1.continuous.isClosedEmbedding h₀.2.1, h₁.1.continuous.isClosedEmbedding h₁.2.1⟩

/-- Property. A bordism read backwards is a bordism. -/
theorem isBordism_symm (h : IsBordism m n θ₀ θ₁) : IsBordism m n θ₁ θ₀ := by
  obtain ⟨hn, hX, hY₀, hY₁, h₀, h₁, hd, hb⟩ := h
  exact ⟨hn, hX, hY₁, hY₀, h₁, h₀, hd.symm, by rw [hb, union_comm]⟩

/-- Property. If `f` is a Morse function on a bordism then `c - f` is a Morse function on the
bordism read backwards. -/
theorem isBordismMorseFunction_const_sub [IsManifold (𝓡∂ n) ∞ X] (h : IsBordismMorseFunction m n θ₀ θ₁ f) (c : ℝ) :
    IsBordismMorseFunction m n θ₁ θ₀ fun x => c - f x := by
  obtain ⟨hB, hf, ⟨t₀, t₁, hlt, hr0, hr1, hmem, h0, h1⟩, hfin, hnd⟩ := h
  have hsm : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ fun x => c - f x := contMDiff_const.sub hf
  have hreg : ∀ t : ℝ, IsRegularValue (𝓡∂ n) 𝓘(ℝ, ℝ) f t →
      IsRegularValue (𝓡∂ n) 𝓘(ℝ, ℝ) (fun x => c - f x) (c - t) := fun t ht =>
    isRegularValue_real_iff.2 fun p hp => ⟨hsm.mdifferentiableAt (by simp), fun hcr =>
      ((isRegularValue_real_iff.1 ht) p (by linarith)).2 ((isCriticalPoint_const_sub_iff c).1 hcr)⟩
  have hpre : ∀ t : ℝ, (fun x => c - f x) ⁻¹' {c - t} = f ⁻¹' {t} := fun t => by
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    constructor <;> intro hx <;> linarith
  refine ⟨isBordism_symm hB, hsm, ⟨c - t₁, c - t₀, by linarith, hreg t₁ hr1, hreg t₀ hr0,
    fun x => ⟨by linarith [(hmem x).2], by linarith [(hmem x).1]⟩, ?_, ?_⟩, ?_, fun x hx => ?_⟩
  · rw [hpre, h1]
  · rw [hpre, h0]
  · refine hfin.subset fun x hx => ?_
    exact (isCriticalPoint_const_sub_iff c).1 hx
  · exact (isNondegenerateCriticalPoint_const_sub_iff c).2
      (hnd x ((isCriticalPoint_const_sub_iff c).1 hx))

end General

section Interval

/-- Example. The interval `[0, 1]` with its two end points is a bordism from a point to a
point. -/
theorem isBordism_Icc :
    IsBordism 0 1 (fun _ : EuclideanSpace ℝ (Fin 0) => (⊥ : Icc (0 : ℝ) 1))
      (fun _ : EuclideanSpace ℝ (Fin 0) => (⊤ : Icc (0 : ℝ) 1)) := by
  refine ⟨rfl, ⟨inferInstance, inferInstance, inferInstance⟩,
    ⟨inferInstance, inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance, inferInstance⟩,
    ⟨contMDiff_const, fun a b _ => Subsingleton.elim a b,
      fun y => injective_mfderiv_of_fin_zero _ _ y⟩,
    ⟨contMDiff_const, fun a b _ => Subsingleton.elim a b,
      fun y => injective_mfderiv_of_fin_zero _ _ y⟩, ?_, ?_⟩
  · rw [range_const, range_const, disjoint_singleton]
    intro h
    have h' := congrArg Subtype.val h
    simp at h'
  · rw [range_const, range_const]
    exact boundary_Icc

/-- Non-example. Two maps onto the same end point do not make the interval a bordism: their
ranges are not disjoint. -/
theorem not_isBordism_bot_bot :
    ¬ IsBordism 0 1 (fun _ : EuclideanSpace ℝ (Fin 0) => (⊥ : Icc (0 : ℝ) 1))
      (fun _ : EuclideanSpace ℝ (Fin 0) => (⊥ : Icc (0 : ℝ) 1)) := by
  rintro ⟨-, -, -, -, -, -, hd, -⟩
  rw [range_const, disjoint_singleton] at hd
  exact hd rfl

/-- Non-example. A map onto an interior point and a map onto the end point `1` do not make the
interval a bordism: the end point `0` is a boundary point outside the two ranges. -/
theorem not_isBordism_half_top :
    ¬ IsBordism 0 1 (fun _ : EuclideanSpace ℝ (Fin 0) => (⟨1 / 2, by norm_num⟩ : Icc (0 : ℝ) 1))
      (fun _ : EuclideanSpace ℝ (Fin 0) => (⊤ : Icc (0 : ℝ) 1)) := by
  rintro ⟨-, -, -, -, -, -, -, hb⟩
  have h0 : (⊥ : Icc (0 : ℝ) 1) ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := by
    rw [boundary_Icc]
    exact mem_insert _ _
  rw [hb, range_const, range_const] at h0
  rcases h0 with h0 | h0
  · have h' := congrArg Subtype.val h0
    norm_num at h'
  · have h' := congrArg Subtype.val h0
    simp at h'

/-- Value. However the interval `[0, 1]` is made a bordism, its two ends have two points in
all: the two maps are injective, their ranges are disjoint, and the two ranges make up the two
end points of the interval. -/
theorem card_add_card_eq_two {Y₀ Y₁ : Type*} [TopologicalSpace Y₀] [TopologicalSpace Y₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) Y₀] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) Y₁]
    {θ₀ : Y₀ → Icc (0 : ℝ) 1} {θ₁ : Y₁ → Icc (0 : ℝ) 1} (h : IsBordism 0 1 θ₀ θ₁) :
    Nat.card Y₀ + Nat.card Y₁ = 2 := by
  obtain ⟨-, -, -, -, ⟨-, hi₀, -⟩, ⟨-, hi₁, -⟩, hd, hb⟩ := h
  rw [boundary_Icc] at hb
  have hfin : (range θ₀ ∪ range θ₁).Finite := hb ▸ toFinite _
  have hne : (⊥ : Icc (0 : ℝ) 1) ≠ ⊤ := fun h => by
    have h' := congrArg Subtype.val h
    simp at h'
  rw [← Nat.card_range_of_injective hi₀, ← Nat.card_range_of_injective hi₁,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq,
    ← ncard_union_eq hd (hfin.subset subset_union_left) (hfin.subset subset_union_right), ← hb]
  exact ncard_pair hne

/-- Non-example. Two points sent to the end point `0` and a point sent to the end point `1` do
not make the interval a bordism: the two ranges are disjoint and make up the boundary, but the
first map is not injective. -/
theorem not_isBordism_collapse :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (Fin 2) := ChartedSpace.ofDiscreteTopology
    ¬ IsBordism 0 1 (fun _ : Fin 2 => (⊥ : Icc (0 : ℝ) 1))
      (fun _ : EuclideanSpace ℝ (Fin 0) => (⊤ : Icc (0 : ℝ) 1)) := by
  rintro ⟨-, -, -, -, ⟨-, hi, -⟩, -⟩
  exact absurd (hi (a₁ := 0) (a₂ := 1) rfl) (by decide)

/-- Value. For a differentiable function `g` of one real variable, the restriction of `g` to the
interval `[0, 1]` is compatible with the interval, read as a bordism from its end point `0` to
its end point `1`, exactly when `g 0 < g 1`, all values of `g` on the interval lie between
`g 0` and `g 1`, these two values are taken only at the end points, and the derivative of `g`
does not vanish at the two end points. -/
theorem isBordismCompatible_comp_subtypeVal_iff {g : ℝ → ℝ} (hg : Differentiable ℝ g) :
    IsBordismCompatible 1 (fun _ : EuclideanSpace ℝ (Fin 0) => (⊥ : Icc (0 : ℝ) 1))
        (fun _ : EuclideanSpace ℝ (Fin 0) => (⊤ : Icc (0 : ℝ) 1))
        (g ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) ↔
      g 0 < g 1 ∧ (∀ t ∈ Icc (0 : ℝ) 1, g t ∈ Icc (g 0) (g 1)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, g t = g 0 → t = 0) ∧ (∀ t ∈ Icc (0 : ℝ) 1, g t = g 1 → t = 1) ∧
        deriv g 0 ≠ 0 ∧ deriv g 1 ≠ 0 := by
  have hbot : ((⊥ : Icc (0 : ℝ) 1) : ℝ) = 0 := rfl
  have htop : ((⊤ : Icc (0 : ℝ) 1) : ℝ) = 1 := rfl
  constructor
  · rintro ⟨t₀, t₁, hlt, hr0, hr1, hmem, h0, h1⟩
    have e0 : (⊥ : Icc (0 : ℝ) 1) ∈ (g ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) ⁻¹' {t₀} :=
      h0 ▸ mem_range_self (0 : EuclideanSpace ℝ (Fin 0))
    have e1 : (⊤ : Icc (0 : ℝ) 1) ∈ (g ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) ⁻¹' {t₁} :=
      h1 ▸ mem_range_self (0 : EuclideanSpace ℝ (Fin 0))
    have e0' : g 0 = t₀ := e0
    have e1' : g 1 = t₁ := e1
    subst e0' e1'
    refine ⟨hlt, fun t ht => hmem ⟨t, ht⟩, fun t ht hgt => ?_, fun t ht hgt => ?_, ?_, ?_⟩
    · have hmem' : (⟨t, ht⟩ : Icc (0 : ℝ) 1) ∈
          (g ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) ⁻¹' {g 0} := hgt
      rw [h0, range_const] at hmem'
      exact congrArg Subtype.val (mem_singleton_iff.1 hmem')
    · have hmem' : (⟨t, ht⟩ : Icc (0 : ℝ) 1) ∈
          (g ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) ⁻¹' {g 1} := hgt
      rw [h1, range_const] at hmem'
      exact congrArg Subtype.val (mem_singleton_iff.1 hmem')
    · exact (isRegularValue_comp_subtypeVal_Icc_iff hg _).1 hr0 ⊥ rfl
    · exact (isRegularValue_comp_subtypeVal_Icc_iff hg _).1 hr1 ⊤ rfl
  · rintro ⟨hlt, hmem, hl0, hl1, hd0, hd1⟩
    refine ⟨g 0, g 1, hlt, (isRegularValue_comp_subtypeVal_Icc_iff hg _).2 fun z hz => ?_,
      (isRegularValue_comp_subtypeVal_Icc_iff hg _).2 fun z hz => ?_, fun z => hmem z.1 z.2,
      ?_, ?_⟩
    · rw [hl0 z.1 z.2 hz]
      exact hd0
    · rw [hl1 z.1 z.2 hz]
      exact hd1
    · rw [range_const]
      ext z
      simp only [mem_preimage, Function.comp_apply, mem_singleton_iff]
      exact ⟨fun hz => Subtype.ext ((hl0 z.1 z.2 hz).trans hbot.symm), fun hz => by rw [hz, hbot]⟩
    · rw [range_const]
      ext z
      simp only [mem_preimage, Function.comp_apply, mem_singleton_iff]
      exact ⟨fun hz => Subtype.ext ((hl1 z.1 z.2 hz).trans htop.symm), fun hz => by rw [hz, htop]⟩

/-- Value. For a smooth function `g` of one real variable, the restriction of `g` to the
interval `[0, 1]` is a Morse function on the interval, read as a bordism from its end point `0`
to its end point `1`, exactly when it is compatible in the sense of calculus and the second
derivative of `g` does not vanish at the zeros of the first derivative in the interval. -/
theorem isBordismMorseFunction_comp_subtypeVal_iff {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    IsBordismMorseFunction 0 1 (fun _ : EuclideanSpace ℝ (Fin 0) => (⊥ : Icc (0 : ℝ) 1))
        (fun _ : EuclideanSpace ℝ (Fin 0) => (⊤ : Icc (0 : ℝ) 1))
        (g ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) ↔
      (g 0 < g 1 ∧ (∀ t ∈ Icc (0 : ℝ) 1, g t ∈ Icc (g 0) (g 1)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, g t = g 0 → t = 0) ∧ (∀ t ∈ Icc (0 : ℝ) 1, g t = g 1 → t = 1) ∧
        deriv g 0 ≠ 0 ∧ deriv g 1 ≠ 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, deriv g t = 0 → deriv (deriv g) t ≠ 0 := by
  have hd : Differentiable ℝ g := hg.differentiable (by simp)
  have h2 : ∀ t : ℝ, ContDiffAt ℝ 2 g t := fun t => (hg.of_le (by norm_cast)).contDiffAt
  rw [isBordismMorseFunction_iff, isBordismCompatible_comp_subtypeVal_iff hd]
  constructor
  · rintro ⟨-, -, hc, hnd⟩
    refine ⟨hc, fun t ht h0 => ?_⟩
    have hcr : IsCriticalPoint (𝓡∂ 1) (g ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) ⟨t, ht⟩ :=
      (isCriticalPoint_comp_subtypeVal_Icc_iff (hd _)).2 h0
    exact ((isNondegenerateCriticalPoint_comp_subtypeVal_Icc_iff
      ((hnd _ hcr).isInteriorPoint hcr) (h2 _)).1 (hnd _ hcr)).2
  · rintro ⟨hc, hnd⟩
    refine ⟨isBordism_Icc, contMDiff_comp_subtypeVal_Icc_of_contDiff hg, hc, fun z hz => ?_⟩
    have h0 : deriv g z = 0 := (isCriticalPoint_comp_subtypeVal_Icc_iff (hd _)).1 hz
    have hz0 : (0 : ℝ) < z.1 :=
      lt_of_le_of_ne z.2.1 fun h => hc.2.2.2.2.1 (by rw [← h] at h0; exact h0)
    have hz1 : z.1 < 1 :=
      lt_of_le_of_ne z.2.2 fun h => hc.2.2.2.2.2 (by rw [h] at h0; exact h0)
    exact (isNondegenerateCriticalPoint_comp_subtypeVal_Icc_iff
      (Icc_isInteriorPoint_interior ⟨hz0, hz1⟩) (h2 _)).2 ⟨h0, hnd z.1 z.2 h0⟩

/-- Example. The inclusion of the interval `[0, 1]` into the real line is a Morse function on
the interval, read as a bordism from the end point `0` to the end point `1`. -/
theorem isBordismMorseFunction_subtypeVal :
    IsBordismMorseFunction 0 1 (fun _ : EuclideanSpace ℝ (Fin 0) => (⊥ : Icc (0 : ℝ) 1))
      (fun _ : EuclideanSpace ℝ (Fin 0) => (⊤ : Icc (0 : ℝ) 1))
      (Subtype.val : Icc (0 : ℝ) 1 → ℝ) :=
  (isBordismMorseFunction_comp_subtypeVal_iff (g := fun t => t) contDiff_id).2
    ⟨⟨zero_lt_one, fun _ ht => ht, fun _ _ h => h, fun _ _ h => h,
        by rw [(hasDerivAt_id' (0 : ℝ)).deriv]; exact one_ne_zero,
        by rw [(hasDerivAt_id' (1 : ℝ)).deriv]; exact one_ne_zero⟩,
      fun t _ h => by rw [(hasDerivAt_id' t).deriv] at h; exact absurd h one_ne_zero⟩

/-- Value. The inclusion of the interval has no critical point. -/
theorem not_isCriticalPoint_subtypeVal (z : Icc (0 : ℝ) 1) :
    ¬ IsCriticalPoint (𝓡∂ 1) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) z := fun h => by
  have h0 := (isCriticalPoint_comp_subtypeVal_Icc_iff (g := fun t => t) (z := z)
    differentiableAt_id).1 h
  rw [(hasDerivAt_id' (z : ℝ)).deriv] at h0
  exact one_ne_zero h0

/-- Non-example. The inclusion of the interval is not compatible with the interval read
backwards, from the end point `1` to the end point `0`: it is larger on the incoming end. -/
theorem not_isBordismCompatible_subtypeVal_swap :
    ¬ IsBordismCompatible 1 (fun _ : EuclideanSpace ℝ (Fin 0) => (⊤ : Icc (0 : ℝ) 1))
      (fun _ : EuclideanSpace ℝ (Fin 0) => (⊥ : Icc (0 : ℝ) 1))
      (Subtype.val : Icc (0 : ℝ) 1 → ℝ) := fun h => by
  have hlt := apply_lt_apply h (0 : EuclideanSpace ℝ (Fin 0)) (0 : EuclideanSpace ℝ (Fin 0))
  have h1 : ((⊤ : Icc (0 : ℝ) 1) : ℝ) < ((⊥ : Icc (0 : ℝ) 1) : ℝ) := hlt
  have hbot : ((⊥ : Icc (0 : ℝ) 1) : ℝ) = 0 := rfl
  have htop : ((⊤ : Icc (0 : ℝ) 1) : ℝ) = 1 := rfl
  rw [hbot, htop] at h1
  exact absurd h1 (by norm_num)

/-- Example. On the interval read backwards, `z ↦ 1 - z` is a Morse function. -/
theorem isBordismMorseFunction_one_sub :
    IsBordismMorseFunction 0 1 (fun _ : EuclideanSpace ℝ (Fin 0) => (⊤ : Icc (0 : ℝ) 1))
      (fun _ : EuclideanSpace ℝ (Fin 0) => (⊥ : Icc (0 : ℝ) 1))
      (fun z : Icc (0 : ℝ) 1 => 1 - (z : ℝ)) :=
  isBordismMorseFunction_const_sub isBordismMorseFunction_subtypeVal 1

/-- Non-example. A constant function is not compatible with the interval. -/
theorem not_isBordismCompatible_const (c : ℝ) :
    ¬ IsBordismCompatible 1 (fun _ : EuclideanSpace ℝ (Fin 0) => (⊥ : Icc (0 : ℝ) 1))
      (fun _ : EuclideanSpace ℝ (Fin 0) => (⊤ : Icc (0 : ℝ) 1))
      (fun _ : Icc (0 : ℝ) 1 => c) := fun h =>
  lt_irrefl c (apply_lt_apply h (0 : EuclideanSpace ℝ (Fin 0)) (0 : EuclideanSpace ℝ (Fin 0)))

/-- The derivative of `6 t³ - 9 t² + 4 t`. -/
theorem hasDerivAt_wiggle (t : ℝ) :
    HasDerivAt (fun t : ℝ => 6 * t ^ 3 - 9 * t ^ 2 + 4 * t) (18 * t ^ 2 - 18 * t + 4) t := by
  have h := (((hasDerivAt_pow 3 t).const_mul 6).sub ((hasDerivAt_pow 2 t).const_mul 9)).add
    ((hasDerivAt_id' t).const_mul 4)
  have h' : HasDerivAt (fun t : ℝ => 6 * t ^ 3 - 9 * t ^ 2 + 4 * t) _ t := h
  exact h'.congr_deriv (by norm_num; ring)

/-- The second derivative of `6 t³ - 9 t² + 4 t`. -/
theorem hasDerivAt_deriv_wiggle (t : ℝ) :
    HasDerivAt (deriv fun t : ℝ => 6 * t ^ 3 - 9 * t ^ 2 + 4 * t) (36 * t - 18) t := by
  have hfun : (deriv fun t : ℝ => 6 * t ^ 3 - 9 * t ^ 2 + 4 * t) =
      fun t => 18 * t ^ 2 - 18 * t + 4 := funext fun t => (hasDerivAt_wiggle t).deriv
  rw [hfun]
  have h := (((hasDerivAt_pow 2 t).const_mul 18).sub ((hasDerivAt_id' t).const_mul 18)).add_const 4
  have h' : HasDerivAt (fun t : ℝ => 18 * t ^ 2 - 18 * t + 4) _ t := h
  exact h'.congr_deriv (by norm_num; ring)

/-- Example. The restriction of `6 t³ - 9 t² + 4 t` to the interval `[0, 1]` is a Morse function
on the interval: it grows from `0` to `1`, with a local maximum at `1/3` and a local minimum at
`2/3`. -/
theorem isBordismMorseFunction_wiggle :
    IsBordismMorseFunction 0 1 (fun _ : EuclideanSpace ℝ (Fin 0) => (⊥ : Icc (0 : ℝ) 1))
      (fun _ : EuclideanSpace ℝ (Fin 0) => (⊤ : Icc (0 : ℝ) 1))
      ((fun t : ℝ => 6 * t ^ 3 - 9 * t ^ 2 + 4 * t) ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) := by
  refine (isBordismMorseFunction_comp_subtypeVal_iff (by fun_prop)).2
    ⟨⟨by norm_num, fun t ht => ?_, fun t ht h => ?_, fun t ht h => ?_, ?_, ?_⟩, fun t _ h0 h2 => ?_⟩
  · constructor
    · norm_num
      nlinarith [mul_nonneg ht.1 (sq_nonneg (t - 3 / 4)), ht.1]
    · norm_num
      nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sq_nonneg (t - 1 / 4)), ht.2]
  · norm_num at h
    exact le_antisymm (by nlinarith [mul_nonneg ht.1 (sq_nonneg (t - 3 / 4)), ht.1]) ht.1
  · norm_num at h
    exact le_antisymm ht.2
      (by nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sq_nonneg (t - 1 / 4)), ht.2])
  · rw [(hasDerivAt_wiggle 0).deriv]
    norm_num
  · rw [(hasDerivAt_wiggle 1).deriv]
    norm_num
  · rw [(hasDerivAt_wiggle t).deriv] at h0
    rw [(hasDerivAt_deriv_wiggle t).deriv] at h2
    have ht : t = 1 / 2 := by linarith
    rw [ht] at h0
    norm_num at h0

/-- Value. The critical points of the restriction of `6 t³ - 9 t² + 4 t` to the interval are
the two points `1/3` and `2/3`. -/
theorem isCriticalPoint_wiggle_iff (z : Icc (0 : ℝ) 1) :
    IsCriticalPoint (𝓡∂ 1)
        ((fun t : ℝ => 6 * t ^ 3 - 9 * t ^ 2 + 4 * t) ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) z ↔
      (z : ℝ) = 1 / 3 ∨ (z : ℝ) = 2 / 3 := by
  rw [isCriticalPoint_comp_subtypeVal_Icc_iff (hasDerivAt_wiggle _).differentiableAt,
    (hasDerivAt_wiggle _).deriv]
  constructor
  · intro h
    have h' : (3 * (z : ℝ) - 1) * (3 * (z : ℝ) - 2) = 0 := by nlinarith
    rcases mul_eq_zero.1 h' with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (h | h) <;> rw [h] <;> norm_num

/-- The derivative of `(2 t - 1)³`. -/
theorem hasDerivAt_cube (t : ℝ) :
    HasDerivAt (fun t : ℝ => (2 * t - 1) ^ 3) (6 * (2 * t - 1) ^ 2) t := by
  have h := (((hasDerivAt_id' t).const_mul 2).sub_const 1).pow 3
  have h' : HasDerivAt (fun t : ℝ => (2 * t - 1) ^ 3) _ t := h
  exact h'.congr_deriv (by norm_num; ring)

/-- The second derivative of `(2 t - 1)³`. -/
theorem hasDerivAt_deriv_cube (t : ℝ) :
    HasDerivAt (deriv fun t : ℝ => (2 * t - 1) ^ 3) (24 * (2 * t - 1)) t := by
  have hfun : (deriv fun t : ℝ => (2 * t - 1) ^ 3) = fun t => 6 * (2 * t - 1) ^ 2 :=
    funext fun t => (hasDerivAt_cube t).deriv
  rw [hfun]
  have h := ((((hasDerivAt_id' t).const_mul 2).sub_const 1).pow 2).const_mul 6
  have h' : HasDerivAt (fun t : ℝ => 6 * (2 * t - 1) ^ 2) _ t := h
  exact h'.congr_deriv (by norm_num; ring)

/-- Example. The restriction of `(2 t - 1)³` to the interval is compatible with the interval. -/
theorem isBordismCompatible_cube :
    IsBordismCompatible 1 (fun _ : EuclideanSpace ℝ (Fin 0) => (⊥ : Icc (0 : ℝ) 1))
      (fun _ : EuclideanSpace ℝ (Fin 0) => (⊤ : Icc (0 : ℝ) 1))
      ((fun t : ℝ => (2 * t - 1) ^ 3) ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) := by
  have hlow : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ t * ((2 * t - 3 / 2) ^ 2 + 3 / 4) := fun t ht =>
    mul_nonneg ht.1 (by positivity)
  have hupp : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (1 - t) * ((2 * t - 1 / 2) ^ 2 + 3 / 4) := fun t ht =>
    mul_nonneg (sub_nonneg.2 ht.2) (by positivity)
  refine (isBordismCompatible_comp_subtypeVal_iff (by fun_prop)).2
    ⟨by norm_num, fun t ht => ?_, fun t ht h => ?_, fun t ht h => ?_, ?_, ?_⟩
  · constructor
    · norm_num
      nlinarith [hlow t ht]
    · norm_num
      nlinarith [hupp t ht]
  · norm_num at h
    exact le_antisymm (by nlinarith [hlow t ht, sq_nonneg (2 * t - 3 / 2)]) ht.1
  · norm_num at h
    exact le_antisymm ht.2 (by nlinarith [hupp t ht, sq_nonneg (2 * t - 1 / 2)])
  · rw [(hasDerivAt_cube 0).deriv]
    norm_num
  · rw [(hasDerivAt_cube 1).deriv]
    norm_num

/-- Non-example. The restriction of `(2 t - 1)³` to the interval is compatible but it is not a
Morse function on the interval: its critical point `1/2` is degenerate. -/
theorem not_isBordismMorseFunction_cube :
    ¬ IsBordismMorseFunction 0 1 (fun _ : EuclideanSpace ℝ (Fin 0) => (⊥ : Icc (0 : ℝ) 1))
      (fun _ : EuclideanSpace ℝ (Fin 0) => (⊤ : Icc (0 : ℝ) 1))
      ((fun t : ℝ => (2 * t - 1) ^ 3) ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) := fun h => by
  have h' := ((isBordismMorseFunction_comp_subtypeVal_iff (by fun_prop)).1 h).2 (1 / 2)
    ⟨by norm_num, by norm_num⟩
  rw [(hasDerivAt_cube _).deriv, (hasDerivAt_deriv_cube _).deriv] at h'
  exact h' (by norm_num) (by norm_num)

/-- Non-example. The restriction of `2 t - t²` to the interval is not compatible with the
interval, although it grows from `0` to `1` and takes these values only at the end points: its
largest value `1` is not a regular value, the end point `1` being a critical point. -/
theorem not_isBordismCompatible_two_mul_sub_sq :
    ¬ IsBordismCompatible 1 (fun _ : EuclideanSpace ℝ (Fin 0) => (⊥ : Icc (0 : ℝ) 1))
      (fun _ : EuclideanSpace ℝ (Fin 0) => (⊤ : Icc (0 : ℝ) 1))
      ((fun t : ℝ => 2 * t - t ^ 2) ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) := fun h => by
  have hd : HasDerivAt (fun t : ℝ => 2 * t - t ^ 2) 0 1 := by
    have h := ((hasDerivAt_id' (1 : ℝ)).const_mul 2).sub (hasDerivAt_pow 2 (1 : ℝ))
    have h' : HasDerivAt (fun t : ℝ => 2 * t - t ^ 2) _ 1 := h
    exact h'.congr_deriv (by norm_num)
  have h1 := ((isBordismCompatible_comp_subtypeVal_iff (by fun_prop)).1 h).2.2.2.2.2
  rw [hd.deriv] at h1
  exact h1 rfl

/-- Non-example. The restriction of `2 t - t²` to the interval is not a Morse function on the
interval, although it is smooth, grows from `0` to `1`, takes these values only at the end points
and has a single critical point, at which its second derivative does not vanish: that critical
point is the end point `1`, so the largest value is not a regular value. -/
theorem not_isBordismMorseFunction_two_mul_sub_sq :
    ¬ IsBordismMorseFunction 0 1 (fun _ : EuclideanSpace ℝ (Fin 0) => (⊥ : Icc (0 : ℝ) 1))
      (fun _ : EuclideanSpace ℝ (Fin 0) => (⊤ : Icc (0 : ℝ) 1))
      ((fun t : ℝ => 2 * t - t ^ 2) ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) :=
  fun h => not_isBordismCompatible_two_mul_sub_sq h.2.2.1

/-- Non-example. The inclusion of the interval is not a Morse function on the interval read as
a bordism from the empty manifold to its end point `1`, although it is smooth without critical
points and compatible with the two maps, with the levels `-1` and `1`: the end point `0` is a
boundary point outside the two ranges. -/
theorem not_isBordismMorseFunction_empty_top :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Empty := ChartedSpace.empty _ _
    ¬ IsBordismMorseFunction 0 1 (fun e : Empty => (e.elim : Icc (0 : ℝ) 1))
      (fun _ : EuclideanSpace ℝ (Fin 0) => (⊤ : Icc (0 : ℝ) 1))
      (Subtype.val : Icc (0 : ℝ) 1 → ℝ) := by
  rintro ⟨⟨-, -, -, -, -, -, -, hb⟩, -⟩
  have h0 : (⊥ : Icc (0 : ℝ) 1) ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := by
    rw [boundary_Icc]
    exact mem_insert _ _
  rw [hb, range_const] at h0
  rcases h0 with ⟨e, -⟩ | h0
  · exact e.elim
  · have h' := congrArg Subtype.val h0
    simp at h'

/-- Non-example. The inclusion of the interval is not a Morse function on the interval with
two points sent to its end point `0` and a point sent to its end point `1`, although it is
smooth without critical points and its levels `0` and `1` are the two ranges: the first map is
not injective, so it is no diffeomorphism onto its part of the boundary. -/
theorem not_isBordismMorseFunction_collapse :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (Fin 2) := ChartedSpace.ofDiscreteTopology
    ¬ IsBordismMorseFunction 0 1 (fun _ : Fin 2 => (⊥ : Icc (0 : ℝ) 1))
      (fun _ : EuclideanSpace ℝ (Fin 0) => (⊤ : Icc (0 : ℝ) 1))
      (Subtype.val : Icc (0 : ℝ) 1 → ℝ) :=
  fun h => not_isBordism_collapse h.1

/-- The derivative of `x |x|` is `2 |x|`. -/
theorem hasDerivAt_mul_abs_self (x : ℝ) : HasDerivAt (fun x : ℝ => x * |x|) (2 * |x|) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hlim : Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 0) := by
      have := (continuous_abs.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa using this
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [abs_zero, mul_zero]
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    simp only [zero_add, sub_zero, smul_eq_mul]
    field_simp
  · have h := (hasDerivAt_id' x).mul (hasDerivAt_abs hx)
    have h' : HasDerivAt (fun x : ℝ => x * |x|) _ x := h
    refine h'.congr_deriv ?_
    rw [self_mul_sign]
    ring

/-- The derivative of `t + (t - 1/2) |t - 1/2|`. -/
theorem hasDerivAt_kink (t : ℝ) :
    HasDerivAt (fun t : ℝ => t + (t - 1 / 2) * |t - 1 / 2|) (1 + 2 * |t - 1 / 2|) t := by
  have h := (hasDerivAt_id' t).add
    ((hasDerivAt_mul_abs_self (t - 1 / 2)).comp t ((hasDerivAt_id' t).sub_const (1 / 2)))
  have h' : HasDerivAt (fun t : ℝ => t + (t - 1 / 2) * |t - 1 / 2|) _ t := h
  exact h'.congr_deriv (by ring)

/-- The function `t + (t - 1/2) |t - 1/2|` is not smooth on the interval `[0, 1]`: its
derivative `1 + 2 |t - 1/2|` is not differentiable at `1/2`. -/
theorem not_contDiffOn_kink :
    ¬ ContDiffOn ℝ ∞ (fun t : ℝ => t + (t - 1 / 2) * |t - 1 / 2|) (Icc 0 1) := fun hC => by
  have h1 : ContDiffOn ℝ 1 (deriv fun t : ℝ => t + (t - 1 / 2) * |t - 1 / 2|) (Ioo 0 1) :=
    (hC.mono Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo (by norm_cast)
  have hfun : (deriv fun t : ℝ => t + (t - 1 / 2) * |t - 1 / 2|) =
      fun t => 1 + 2 * |t - 1 / 2| := funext fun t => (hasDerivAt_kink t).deriv
  rw [hfun] at h1
  have h2 : DifferentiableAt ℝ (fun t : ℝ => 1 + 2 * |t - 1 / 2|) (1 / 2) :=
    (h1.differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)
  have h3 : DifferentiableAt ℝ (fun t : ℝ => 1 + 2 * |t - 1 / 2|) (0 + 1 / 2) := by
    rw [zero_add]
    exact h2
  have h4 : DifferentiableAt ℝ (fun s : ℝ => ((1 + 2 * |s + 1 / 2 - 1 / 2|) - 1) / 2) 0 :=
    ((h3.comp (0 : ℝ) (differentiableAt_id.add_const (1 / 2))).sub_const 1).div_const 2
  have h5 : (fun s : ℝ => ((1 + 2 * |s + 1 / 2 - 1 / 2|) - 1) / 2) = (abs : ℝ → ℝ) := by
    funext s
    rw [add_sub_cancel_right]
    ring
  rw [h5] at h4
  exact not_differentiableAt_abs_zero h4

/-- Example. The restriction of `t + (t - 1/2) |t - 1/2|` to the interval is compatible with
the interval. -/
theorem isBordismCompatible_kink :
    IsBordismCompatible 1 (fun _ : EuclideanSpace ℝ (Fin 0) => (⊥ : Icc (0 : ℝ) 1))
      (fun _ : EuclideanSpace ℝ (Fin 0) => (⊤ : Icc (0 : ℝ) 1))
      ((fun t : ℝ => t + (t - 1 / 2) * |t - 1 / 2|) ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) := by
  refine (isBordismCompatible_comp_subtypeVal_iff fun t => (hasDerivAt_kink t).differentiableAt).2
    ⟨by norm_num [abs_of_neg, abs_of_pos], fun t ht => ?_, fun t ht h => ?_, fun t ht h => ?_,
      ?_, ?_⟩
  · constructor
    · norm_num [abs_of_neg, abs_of_pos]
      rcases abs_cases (t - 1 / 2) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith [ht.1, ht.2]
    · norm_num [abs_of_neg, abs_of_pos]
      rcases abs_cases (t - 1 / 2) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith [ht.1, ht.2]
  · norm_num [abs_of_neg, abs_of_pos] at h
    rcases abs_cases (t - 1 / 2) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h'] at h <;>
      nlinarith [ht.1, ht.2]
  · norm_num [abs_of_neg, abs_of_pos] at h
    rcases abs_cases (t - 1 / 2) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h'] at h <;>
      nlinarith [ht.1, ht.2]
  · rw [(hasDerivAt_kink 0).deriv]
    positivity
  · rw [(hasDerivAt_kink 1).deriv]
    positivity

/-- Value. The restriction of `t + (t - 1/2) |t - 1/2|` to the interval has no critical
point. -/
theorem not_isCriticalPoint_kink (z : Icc (0 : ℝ) 1) :
    ¬ IsCriticalPoint (𝓡∂ 1)
      ((fun t : ℝ => t + (t - 1 / 2) * |t - 1 / 2|) ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) z :=
  fun h => by
    have h0 := (isCriticalPoint_comp_subtypeVal_Icc_iff (hasDerivAt_kink _).differentiableAt).1 h
    rw [(hasDerivAt_kink _).deriv] at h0
    have := abs_nonneg ((z : ℝ) - 1 / 2)
    linarith

/-- Non-example. The restriction of `t + (t - 1/2) |t - 1/2|` to the interval is compatible
with the interval and has no critical point, but it is not a Morse function on the interval: it
is not smooth. -/
theorem not_isBordismMorseFunction_kink :
    ¬ IsBordismMorseFunction 0 1 (fun _ : EuclideanSpace ℝ (Fin 0) => (⊥ : Icc (0 : ℝ) 1))
      (fun _ : EuclideanSpace ℝ (Fin 0) => (⊤ : Icc (0 : ℝ) 1))
      ((fun t : ℝ => t + (t - 1 / 2) * |t - 1 / 2|) ∘ (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) :=
  fun h => not_contDiffOn_kink (contMDiff_comp_subtypeVal_Icc_iff.1 h.2.1)

end Interval

section Collared

variable {m : ℕ}

/-- A slice `x ↦ c (t, x)` of a local diffeomorphism `c` defined on a product has injective
differential at every point. -/
theorem injective_mfderiv_slice {P : Type*} [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) P] {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) Z] {c : EuclideanHalfSpace 1 × P → Z}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (t : EuclideanHalfSpace 1)
    (x : P) : Function.Injective (mfderiv (𝓡 m) (𝓡∂ (m + 1)) (fun x => c (t, x)) x) := by
  have hι : MDifferentiableAt (𝓡 m) ((𝓡∂ 1).prod (𝓡 m)) (fun x : P => (t, x)) x :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hcd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c (t, x) :=
    hc.contMDiff.mdifferentiableAt (by simp)
  have hcomp : mfderiv (𝓡 m) (𝓡∂ (m + 1)) (fun x => c (t, x)) x =
      (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c (t, x)).comp
        (mfderiv (𝓡 m) ((𝓡∂ 1).prod (𝓡 m)) (fun x : P => (t, x)) x) := mfderiv_comp x hcd hι
  have hprod : mfderiv (𝓡 m) ((𝓡∂ 1).prod (𝓡 m)) (fun x : P => (t, x)) x =
      (mfderiv (𝓡 m) (𝓡∂ 1) (fun _ : P => t) x).prod (mfderiv (𝓡 m) (𝓡 m) (id : P → P) x) :=
    mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id
  have hinj : Function.Injective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c (t, x)) :=
    (hc.mfderivToContinuousLinearEquiv (by simp) (t, x)).injective
  intro u v huv
  rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at huv
  have h2 := congrArg Prod.snd (hinj huv)
  rw [hprod, mfderiv_id] at h2
  exact h2

variable {M N : BordismB.ClosedOrientedManifold m}

/-- Linking test. An oriented bordism with collars, in the sense of `BordismB`, is a bordism in
the sense of this file: the two ends, the collars at half-line coordinate zero, identify the
two closed manifolds with the two parts of the boundary. -/
theorem isBordism_of_bordismB (W : BordismB M N) :
    IsBordism m (m + 1) (fun x : M.carrier => W.inCollar (Manifold.halfLineMk 0, x))
      (fun y : N.carrier => W.outCollar (Manifold.halfLineMk 0, y)) := by
  refine ⟨rfl, ⟨inferInstance, inferInstance, inferInstance⟩,
    ⟨inferInstance, inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance, inferInstance⟩,
    ⟨W.isLocalDiffeomorph_inCollar.contMDiff.comp (contMDiff_const.prodMk contMDiff_id),
      W.isClosedEmbedding_inCollar_zero.injective,
      fun x => injective_mfderiv_slice W.isLocalDiffeomorph_inCollar _ x⟩,
    ⟨W.isLocalDiffeomorph_outCollar.contMDiff.comp (contMDiff_const.prodMk contMDiff_id),
      W.isClosedEmbedding_outCollar_zero.injective,
      fun y => injective_mfderiv_slice W.isLocalDiffeomorph_outCollar _ y⟩, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact W.inCollar_ne_outCollar _ _ hy.symm
  · rw [W.boundary_eq, W.image_inCollar_zero, W.image_outCollar_zero]

/-- Linking test. A Morse function adapted to an oriented bordism with collars, in the sense of
`BordismB.AdaptedMorseFunction`, is a Morse function on the bordism in the sense of this file,
for the levels `0` and `1`. -/
theorem isBordismMorseFunction_of_adaptedMorseFunction {W : BordismB M N}
    (f : BordismB.AdaptedMorseFunction W) :
    IsBordismMorseFunction m (m + 1) (fun x : M.carrier => W.inCollar (Manifold.halfLineMk 0, x))
      (fun y : N.carrier => W.outCollar (Manifold.halfLineMk 0, y)) f.toFun := by
  have hbd : ∀ p, p ∈ (𝓡∂ (m + 1)).boundary W.carrier →
      ¬ IsCriticalPoint (𝓡∂ (m + 1)) f.toFun p := fun p hp hc =>
    ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint p).1 (f.isInteriorPoint p hc) hp
  have hreg : ∀ t : ℝ, f.toFun ⁻¹' {t} ⊆ (𝓡∂ (m + 1)).boundary W.carrier →
      IsRegularValue (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f.toFun t := fun t ht =>
    isRegularValue_real_iff.2 fun p hp =>
      ⟨f.contMDiff_toFun.mdifferentiableAt (by simp), hbd p (ht hp)⟩
  refine isBordismMorseFunction_iff.2 ⟨isBordism_of_bordismB W, f.contMDiff_toFun,
    ⟨0, 1, zero_lt_one, hreg 0 ?_, hreg 1 ?_, f.mem_Icc, ?_, ?_⟩, f.nondegenerate⟩
  · rw [f.preimage_zero, W.boundary_eq]
    exact subset_union_left
  · rw [f.preimage_one, W.boundary_eq]
    exact subset_union_right
  · rw [f.preimage_zero, W.image_inCollar_zero]
  · rw [f.preimage_one, W.image_outCollar_zero]

/-- Example. The height function of the cylinder over a closed oriented manifold of any
dimension is a Morse function on the cylinder, read as a bordism from the manifold to itself. -/
theorem isBordismMorseFunction_cylinderHeight (M : BordismB.ClosedOrientedManifold m) :
    IsBordismMorseFunction m (m + 1)
      (fun x : M.carrier => (BordismB.cylinder M).inCollar (Manifold.halfLineMk 0, x))
      (fun y : M.carrier => (BordismB.cylinder M).outCollar (Manifold.halfLineMk 0, y))
      (BordismB.cylinderHeight M) :=
  isBordismMorseFunction_of_adaptedMorseFunction
    { toFun := BordismB.cylinderHeight M
      contMDiff_toFun := BordismB.contMDiff_cylinderHeight M
      preimage_zero := BordismB.cylinderHeight_preimage_zero M
      preimage_one := BordismB.cylinderHeight_preimage_one M
      mem_Icc := BordismB.cylinderHeight_mem_Icc M
      nondegenerate := fun x hx => absurd hx (BordismB.not_isCriticalPoint_cylinderHeight M x)
      isInteriorPoint := fun x hx => absurd hx (BordismB.not_isCriticalPoint_cylinderHeight M x)
      injOn := fun x hx => absurd hx (BordismB.not_isCriticalPoint_cylinderHeight M x) }

end Collared

end BordismMorseSanity

end Manifold
