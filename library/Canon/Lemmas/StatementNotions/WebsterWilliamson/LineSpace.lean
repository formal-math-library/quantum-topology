import Canon.Lemmas.StatementNotions.WebsterWilliamson.CompactFamily
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Frames
import Mathlib.Analysis.Complex.Circle

/-!
# The projective space of Hilbert space

The lines in Hilbert space form an infinite-dimensional complex projective space, over which the
unit vectors are a circle bundle.
-/

open scoped InnerProductSpace Topology lp
open InnerProductSpace Set

noncomputable section

namespace WebsterWilliamson

theorem continuous_rankOne {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [TopologicalSpace X] {f g : X → E} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ rankOne ℂ (f x) (g x) := by
  simp_rw [rankOne_def]
  exact ((ContinuousLinearMap.smulRightL ℂ E E).continuous.comp
    ((innerSL ℂ).continuous.comp hg)).clm_apply hf

/-- The projections to the lines in Hilbert space: a model of the infinite-dimensional complex
projective space. -/
abbrev Line : Type := {p : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) // ∃ ξ, ‖ξ‖ = 1 ∧ rankOne ℂ ξ ξ = p}

/-- The unit vectors of Hilbert space. -/
def UnitVector : Type := {ξ : ℓ²(ℕ, ℂ) // ‖ξ‖ = 1}

namespace UnitVector

instance : TopologicalSpace UnitVector :=
  inferInstanceAs (TopologicalSpace {ξ : ℓ²(ℕ, ℂ) // ‖ξ‖ = 1})

instance : T2Space UnitVector := inferInstanceAs (T2Space {ξ : ℓ²(ℕ, ℂ) // ‖ξ‖ = 1})

theorem continuous_val : Continuous fun ξ : UnitVector ↦ ξ.1 := continuous_subtype_val

/-- Numbers of absolute value one act on the unit vectors. -/
instance : MulAction Circle UnitVector where
  smul z ξ := ⟨(z : ℂ) • ξ.1, by rw [norm_smul, Circle.norm_coe, ξ.2, one_mul]⟩
  one_smul ξ := Subtype.ext (one_smul ℂ ξ.1)
  mul_smul z z' ξ := Subtype.ext (mul_smul (z : ℂ) (z' : ℂ) ξ.1)

theorem coe_smul (z : Circle) (ξ : UnitVector) : (z • ξ).1 = (z : ℂ) • ξ.1 := rfl

instance : ContinuousSMul Circle UnitVector where
  continuous_smul := ((continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

/-- The line of a unit vector. -/
def line : C(UnitVector, Line) :=
  ⟨fun ξ ↦ ⟨_, ξ.1, ξ.2, rfl⟩, (continuous_rankOne continuous_subtype_val
    continuous_subtype_val).subtype_mk _⟩

theorem line_surjective : Function.Surjective line := fun ⟨_, ξ, hξ, h⟩ ↦ ⟨⟨ξ, hξ⟩, Subtype.ext h⟩

theorem eq_one_of_smul_eq {z : Circle} {ξ : UnitVector} (h : z • ξ = ξ) : z = 1 := by
  have h' := congrArg Subtype.val h
  have h0 : ξ.1 ≠ 0 := fun h ↦ by simpa [h] using ξ.2
  rw [coe_smul, ← sub_eq_zero] at h'
  nth_rw 2 [← one_smul ℂ ξ.1] at h'
  rw [← sub_smul, smul_eq_zero_iff_left h0, sub_eq_zero] at h'
  exact Circle.ext h'

theorem line_smul (z : Circle) (ξ : UnitVector) : line (z • ξ) = line ξ := by
  refine Subtype.ext (ContinuousLinearMap.ext fun x ↦ ?_)
  change inner ℂ ((z : ℂ) • ξ.1) x • (z : ℂ) • ξ.1 = inner ℂ ξ.1 x • ξ.1
  rw [inner_smul_left, smul_smul, mul_right_comm, Complex.conj_mul', Circle.norm_coe]
  simp

theorem line_eq_iff (ξ ξ' : UnitVector) : line ξ = line ξ' ↔ ∃ z : Circle, ξ' = z • ξ := by
  refine ⟨fun h ↦ ?_, fun ⟨z, hz⟩ ↦ hz ▸ (line_smul z ξ).symm⟩
  have h1 : inner ℂ ξ.1 ξ'.1 • ξ.1 = ξ'.1 := by
    have h2 := congrArg (fun p : Line ↦ p.1 ξ'.1) h
    change inner ℂ ξ.1 ξ'.1 • ξ.1 = inner ℂ ξ'.1 ξ'.1 • ξ'.1 at h2
    rwa [inner_self_eq_norm_sq_to_K, ξ'.2, RCLike.ofReal_one, one_pow, one_smul] at h2
  have h3 : ‖inner ℂ ξ.1 ξ'.1‖ = 1 := by
    have h4 := congrArg norm h1
    rwa [norm_smul, ξ.2, ξ'.2, mul_one] at h4
  exact ⟨⟨_, mem_sphere_zero_iff_norm.2 h3⟩, Subtype.ext h1.symm⟩

/-- Near every line the lines have unit vectors that depend continuously on them. -/
theorem exists_local_unitVector (p : Line) :
    ∃ N ∈ 𝓝 p, ∃ s : N → UnitVector, Continuous s ∧ ∀ q, line (s q) = q := by
  obtain ⟨ξ, rfl⟩ := line_surjective p
  have hc : Continuous fun q : Line ↦ q.1 ξ.1 := continuous_subtype_val.clm_apply continuous_const
  have h0 : (line ξ).1 ξ.1 ≠ 0 := by
    change inner ℂ ξ.1 ξ.1 • ξ.1 ≠ 0
    rw [inner_self_eq_norm_sq_to_K, ξ.2, RCLike.ofReal_one, one_pow, one_smul]
    exact norm_ne_zero_iff.1 (by rw [ξ.2]; exact one_ne_zero)
  have hn {q : Line} (hq : q.1 ξ.1 ≠ 0) : ‖((‖q.1 ξ.1‖⁻¹ : ℝ) : ℂ) • q.1 ξ.1‖ = 1 := by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hq)]
  refine ⟨{q | q.1 ξ.1 ≠ 0}, (isOpen_ne_fun hc continuous_const).mem_nhds h0,
    fun q ↦ ⟨_, hn q.2⟩, ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · have h := hc.comp (continuous_subtype_val (p := fun q : Line ↦ q.1 ξ.1 ≠ 0))
    exact ((Complex.continuous_ofReal.comp
      (h.norm.inv₀ fun q ↦ norm_ne_zero_iff.2 q.2)).smul h).subtype_mk _
  · obtain ⟨η, rfl⟩ := line_surjective q
    have h : ((‖(line η).1 ξ.1‖⁻¹ : ℝ) : ℂ) • (line η).1 ξ.1 =
        (((‖(line η).1 ξ.1‖⁻¹ : ℝ) : ℂ) * inner ℂ η.1 ξ.1) • η.1 := smul_smul _ _ _
    have h' := hn hq
    rw [h, norm_smul, η.2, mul_one] at h'
    exact ((line_eq_iff _ _).2 ⟨⟨_, mem_sphere_zero_iff_norm.2 h'⟩, Subtype.ext h⟩).symm

theorem isClosedMap_line : IsClosedMap line := by
  refine isClosedMap_of_compact_family (K := Circle) fun p ↦ ?_
  obtain ⟨N, hN, s, hs, hs'⟩ := exists_local_unitVector p
  refine ⟨N, hN, fun q z ↦ z • s q, continuous_snd.smul (hs.comp continuous_fst), fun q ↦ ?_⟩
  ext ξ
  rw [mem_preimage, mem_singleton_iff, ← hs' q, eq_comm, line_eq_iff, mem_range]
  exact exists_congr fun z ↦ eq_comm

end UnitVector

/-- The tuples of unit vectors in a tuple of lines that depend on a parameter. -/
abbrev UnitVectors {X ι : Type*} [TopologicalSpace X] (ℓ : ι → C(X, Line)) : Type _ :=
  {z : X × (ι → UnitVector) // ∀ k, (z.2 k).line = ℓ k z.1}

end WebsterWilliamson
