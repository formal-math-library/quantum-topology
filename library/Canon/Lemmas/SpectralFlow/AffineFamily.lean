/-
Spectral flows along the segments of an affine family of regular operators.
-/
import Canon.Lemmas.SpectralFlow.RegularCrossing
import Canon.Lemmas.SpectralFlow.RegularHomotopy
import Canon.Lemmas.SpectralFlow.Conjugation
import Canon.Lemmas.SpectralFlow.Quaternionic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# The spectral flow of an affine family

A family of operators parametrised affinely by a vector space of coefficients, whose differences
are bounded and whose eigenspaces are those of regular operators, has a spectral flow along every
segment. By homotopy invariance the flows form a cocycle: the flows along two sides of a triangle
add up to that along the third.

## Main results

* `SpectralFlow.AffineFamily.flow`: the flow along a segment.
* `SpectralFlow.AffineFamily.flow_add_flow`: the cocycle identity.
* `SpectralFlow.AffineFamily.flow_eq_zero_of_injective`: segments without kernels.
* `SpectralFlow.AffineFamily.flow_crossing`: segments crossing one kernel.
-/

open Module Filter Topology AffineMap
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A gap level of a family is one of the family run at a positive constant speed. -/
theorem IsGapLevel.comp_mul {D : ℝ → (V →ₗ.[ℝ] V)} {σ τ a c : ℝ} (hc : 0 < c)
    (h : IsGapLevel D (c * σ) (c * τ) a) : IsGapLevel (fun t => D (c * t)) σ τ a := by
  refine ⟨h.1, fun t ht => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := h.2 (c * t)
    ⟨mul_le_mul_of_nonneg_left ht.1 hc.le, mul_le_mul_of_nonneg_left ht.2 hc.le⟩
  refine ⟨e1, e2, e3, fun x hx y hy h1 h2 => ?_⟩
  refine Tendsto.eventually (f := fun s : ℝ => c * s) ?_ (e4 x hx y hy h1 h2)
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (continuous_const_mul c).continuousWithinAt
    (eventually_mem_nhdsWithin.mono fun s hs =>
      ⟨mul_le_mul_of_nonneg_left hs.1 hc.le, mul_le_mul_of_nonneg_left hs.2 hc.le⟩)

/-- The spectral flow does not see a positive constant speed. -/
theorem IsSpectralFlow.comp_mul {D : ℝ → (V →ₗ.[ℝ] V)} {α β c : ℝ} {n : ℤ} (hc : 0 < c)
    (h : IsSpectralFlow D (c * α) (c * β) n) : IsSpectralFlow (fun t => D (c * t)) α β n := by
  suffices key : ∀ β' n', IsPartitionCount D (c * α) β' n' →
      IsSpectralFlow (fun t => D (c * t)) α (β' / c) n' by
    simpa [mul_div_cancel_left₀ _ hc.ne'] using key _ n h.isPartitionCount
  intro β' n' h'
  induction h' using IsPartitionCount.induction with
  | refl => simpa [mul_div_cancel_left₀ _ hc.ne'] using IsSpectralFlow.refl _ α
  | step β γ m a hm ih hle ha =>
    have hg : IsGapLevel (fun t => D (c * t)) (β / c) (γ / c) a :=
      IsGapLevel.comp_mul hc (by rwa [mul_div_cancel₀ _ hc.ne', mul_div_cancel₀ _ hc.ne'])
    simpa only [mul_div_cancel₀ _ hc.ne'] using
      ih.snoc (div_le_div_of_nonneg_right hle hc.le) hg

/-- An affine family of partially defined operators whose eigenspaces are those of regular
operators on an inner product space, with bounded differences. -/
structure AffineFamily (X : Type*) [AddCommGroup X] [Module ℝ X] (S : Type*)
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The operators. -/
  operator : X → (V →ₗ.[ℝ] V)
  /-- Their models on the inner product space. -/
  model : X →ᵃ[ℝ] End ℝ S
  /-- The inner product space inside the ambient space. -/
  embed : S →ₗ[ℝ] V
  /-- The inclusion is injective. -/
  embed_injective : Function.Injective embed
  /-- The eigenspaces are those of the models. -/
  eigenspace_eq : ∀ x μ, eigenspace (operator x) μ =
    (eigenspace ((model x).toPMap ⊤) μ).map embed
  /-- The models are regular. -/
  regular : ∀ x, RegularOperator (model x)
  /-- Differences of the models are bounded. -/
  bounded : ∀ x y, ∃ C, ∀ v, ‖model y v - model x v‖ ≤ C * ‖v‖

namespace AffineFamily

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {S : Type*} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] (F : AffineFamily X S V)

/-- The operators along the segment from `x` to `y`. -/
def segment (x y : X) (t : ℝ) : V →ₗ.[ℝ] V :=
  F.operator (lineMap x y t)

/-- The models along a path in the plane of a triangle are continuous for relative bounds. -/
theorem eventually_norm_sub_le {Y : Type*} [TopologicalSpace Y] {l : Filter Y} (x y z : X)
    {a b : Y → ℝ} {q₀ : Y} (ha : Tendsto a l (𝓝 (a q₀))) (hb : Tendsto b l (𝓝 (b q₀)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in l, ∀ v, ‖F.model (a q • (y - x) + b q • (z - x) + x) v -
        F.model (a q₀ • (y - x) + b q₀ • (z - x) + x) v‖ ≤
      ε * (‖v‖ + ‖F.model (a q₀ • (y - x) + b q₀ • (z - x) + x) v‖) := by
  obtain ⟨C₁, hC₁⟩ := F.bounded x y
  obtain ⟨C₂, hC₂⟩ := F.bounded x z
  have hev : ∀ᶠ q in l, |a q - a q₀| * |C₁| + |b q - b q₀| * |C₂| < ε := by
    refine Tendsto.eventually_lt_const hε ?_
    simpa using (((ha.sub_const (a q₀)).abs).mul_const |C₁|).add
      (((hb.sub_const (b q₀)).abs).mul_const |C₂|)
  filter_upwards [hev] with q hq v
  set w := a q₀ • (y - x) + b q₀ • (z - x) + x with hw
  have hlin : ∀ p, F.model.linear (p - x) v = F.model p v - F.model x v := fun p => by
    have h := F.model.linearMap_vsub p x
    simp only [vsub_eq_sub] at h
    rw [h]
    rfl
  have key : F.model (a q • (y - x) + b q • (z - x) + x) v - F.model w v =
      (a q - a q₀) • (F.model y v - F.model x v) + (b q - b q₀) • (F.model z v - F.model x v) := by
    have h := F.model.linearMap_vsub (a q • (y - x) + b q • (z - x) + x) w
    simp only [vsub_eq_sub] at h
    have he : a q • (y - x) + b q • (z - x) + x - w =
        (a q - a q₀) • (y - x) + (b q - b q₀) • (z - x) := by
      rw [hw]
      module
    rw [← LinearMap.sub_apply, ← h, he, map_add, map_smul, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, hlin, hlin]
  rw [key]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 : ‖F.model y v - F.model x v‖ ≤ |C₁| * ‖v‖ :=
    (hC₁ v).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  have h2 : ‖F.model z v - F.model x v‖ ≤ |C₂| * ‖v‖ :=
    (hC₂ v).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  nlinarith [norm_nonneg v, norm_nonneg (F.model w v), abs_nonneg (a q - a q₀),
    abs_nonneg (b q - b q₀), abs_nonneg C₁, abs_nonneg C₂,
    mul_le_mul_of_nonneg_left h1 (abs_nonneg (a q - a q₀)),
    mul_le_mul_of_nonneg_left h2 (abs_nonneg (b q - b q₀))]

/-- The models along a segment are continuous for relative bounds. -/
theorem eventually_norm_lineMap_sub_le (x y : X) (I : Set ℝ) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[I] t, ∀ v, ‖F.model (lineMap x y s) v - F.model (lineMap x y t) v‖ ≤
      ε * (‖v‖ + ‖F.model (lineMap x y t) v‖) := by
  have h := F.eventually_norm_sub_le (l := 𝓝[I] t) (q₀ := t) x y x (a := fun s : ℝ => s)
    (b := fun _ => 0) nhdsWithin_le_nhds tendsto_const_nhds hε
  simpa only [lineMap_apply_module', zero_smul, add_zero] using h

/-- Every segment has a spectral flow. -/
theorem exists_isSpectralFlow (x y : X) : ∃ n, IsSpectralFlow (F.segment x y) 0 1 n :=
  exists_isSpectralFlow_of_regularOperator (T := fun t => F.model (lineMap x y t)) zero_le_one
    F.embed F.embed_injective (fun _ _ μ => F.eigenspace_eq _ μ) (fun _ _ => F.regular _)
    fun t _ _ hε => F.eventually_norm_lineMap_sub_le x y _ t hε

/-- The spectral flow along the segment from `x` to `y`. -/
def flow (x y : X) : ℤ :=
  (F.exists_isSpectralFlow x y).choose

/-- The flow is the spectral flow of the segment. -/
theorem isSpectralFlow_flow (x y : X) : IsSpectralFlow (F.segment x y) 0 1 (F.flow x y) :=
  (F.exists_isSpectralFlow x y).choose_spec

/-- A spectral flow of the segment is the flow. -/
theorem flow_eq {x y : X} {n : ℤ} (h : IsSpectralFlow (F.segment x y) 0 1 n) : F.flow x y = n :=
  (F.isSpectralFlow_flow x y).unique h

/-- The flow along a segment of length zero vanishes. -/
theorem flow_self (x : X) : F.flow x x = 0 := by
  have h := F.isSpectralFlow_flow x x
  refine IsSpectralFlow.eq_zero_of_constant (T := F.operator x) (h.congr_family fun t _ => ?_)
  rw [segment, lineMap_same_apply]

/-- **The flows form a cocycle.** -/
theorem flow_add_flow (x y z : X) : F.flow x y + F.flow y z = F.flow x z := by
  set A : ℝ → ℝ := fun t => min t (2 - t) with hA
  set B : ℝ → ℝ := fun t => max 0 (t - 1) with hB
  set P : ℝ → ℝ → X := fun u t =>
    ((1 - u) * A t) • (y - x) + ((1 - u) * B t + u * (t / 2)) • (z - x) + x with hP
  have h0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, P 0 t = lineMap x y t := fun t ht => by
    simp only [hP, hA, hB, lineMap_apply_module', min_eq_left (show t ≤ 2 - t by linarith [ht.2]),
      max_eq_left (show t - 1 ≤ 0 by linarith [ht.2])]
    module
  have h1 : ∀ t ∈ Set.Icc (1 : ℝ) 2, P 0 t = lineMap y z (t - 1) := fun t ht => by
    simp only [hP, hA, hB, lineMap_apply_module', min_eq_right (show 2 - t ≤ t by linarith [ht.1]),
      max_eq_right (show 0 ≤ t - 1 by linarith [ht.1])]
    module
  have hend : ∀ u, P u 0 = x ∧ P u 2 = z := fun u => by
    constructor <;> simp only [hP, hA, hB] <;> norm_num
  have hleft : IsSpectralFlow (fun t => F.operator (P 0 t)) 0 2 (F.flow x y + F.flow y z) := by
    refine ((F.isSpectralFlow_flow x y).congr_family fun t ht => ?_).append
      (IsSpectralFlow.congr_family (D := fun t => F.segment y z (t - 1)) (fun t ht => ?_) ?_)
    · rw [segment, h0 t ht]
    · rw [segment, h1 t ht]
    · have h := IsSpectralFlow.shift (D := fun t => F.segment y z (t - 1)) (α := 0) (β := 1) 1
        (by simpa using F.isSpectralFlow_flow y z)
      norm_num at h
      exact h
  have hright : IsSpectralFlow (fun t => F.operator (P 1 t)) 0 2 (F.flow x z) := by
    have h := IsSpectralFlow.comp_mul (D := F.segment x z) (α := 0) (β := 2) (c := 1 / 2)
      (by norm_num) (by norm_num; exact F.isSpectralFlow_flow x z)
    refine h.congr_family fun t _ => ?_
    simp only [segment, hP, lineMap_apply_module']
    congr 1
    module
  have hhom := isSpectralFlow_of_homotopy (T := fun u t => F.model (P u t))
    (D := fun u t => F.operator (P u t)) (γ := 0) (ν := 1) (by norm_num : (0 : ℝ) ≤ 2) F.embed
    F.embed_injective (fun _ _ _ _ μ => F.eigenspace_eq _ μ) (fun _ _ _ _ => F.regular _)
    (fun u _ t _ ε hε => ?_) (fun u _ => ?_) (u := 0) (u' := 1) (by simp) (by simp) hleft
  · exact hhom.unique hright
  · refine F.eventually_norm_sub_le (q₀ := (u, t)) x y z
      (a := fun q : ℝ × ℝ => (1 - q.1) * A q.2)
      (b := fun q : ℝ × ℝ => (1 - q.1) * B q.2 + q.1 * (q.2 / 2)) ?_ ?_ hε <;>
      refine Tendsto.mono_left (Continuous.tendsto ?_ _) nhdsWithin_le_nhds <;>
      simp only [hA, hB] <;> fun_prop
  · rw [(hend u).1, (hend u).2, (hend 0).1, (hend 0).2]
    exact ⟨rfl, rfl⟩

/-- Reversing a segment negates the flow. -/
theorem flow_symm (x y : X) : F.flow y x = -F.flow x y := by
  have := F.flow_add_flow x y x
  rw [F.flow_self] at this
  linarith

/-- A gap level of the models gives the flow. -/
theorem flow_eq_sub {x y : X} {a : ℝ}
    (h : IsGapLevel (fun t => (F.model (lineMap x y t)).toPMap ⊤) 0 1 a) :
    F.flow x y = (eigenCount ((F.model y).toPMap ⊤) (Set.Icc 0 a) : ℤ) -
      eigenCount ((F.model x).toPMap ⊤) (Set.Icc 0 a) := by
  have hg : IsGapLevel (F.segment x y) 0 1 a :=
    IsGapLevel.of_eigenspace_eq_map F.embed F.embed_injective
      (fun _ _ μ _ => F.eigenspace_eq _ μ) h
  have e : ∀ p, eigenCount (F.operator p) (Set.Icc 0 a) =
      eigenCount ((F.model p).toPMap ⊤) (Set.Icc 0 a) := fun p =>
    eigenCount_eq_of_forall_eigenspace F.embed F.embed_injective
      (fun μ _ => F.eigenspace_eq p μ)
  rw [(F.isSpectralFlow_flow x y).eq_of_isGapLevel hg]
  simp only [segment, lineMap_apply_zero, lineMap_apply_one, e]

/-- A segment along which no operator has a kernel has no flow. -/
theorem flow_eq_zero_of_injective {x y : X}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, eigenspace ((F.model (lineMap x y t)).toPMap ⊤) 0 = ⊥) :
    F.flow x y = 0 := by
  obtain ⟨a, hgap, hcount⟩ := exists_isGapLevel_of_injective
    (T := fun t => F.model (lineMap x y t)) (fun _ _ => F.regular _)
    (fun t _ _ hε => F.eventually_norm_lineMap_sub_le x y _ t hε) h
  have e0 := hcount 0 (by simp)
  have e1 := hcount 1 (by simp)
  simp only [lineMap_apply_zero, lineMap_apply_one] at e0 e1
  rw [F.flow_eq_sub hgap, e0, e1, sub_self]

/-- **A segment crossing one kernel.** Let the operators on the line `x + t • w`, `t ∈ [-1, 1]`,
have a kernel only at `t = 0`, spanned by `P` and `Q`, on which the derivative is `k > 0` on `P`
and `-k` on `Q`. Then the flow across is `dim P - dim Q`. -/
theorem flow_crossing {x w : X} {P Q : Submodule ℝ S} [FiniteDimensional ℝ P]
    [FiniteDimensional ℝ Q] {k : ℝ} (hk : 0 < k)
    (hP : ∀ v ∈ P, F.model x v = 0 ∧ F.model.linear w v = k • v)
    (hQ : ∀ v ∈ Q, F.model x v = 0 ∧ F.model.linear w v = -k • v)
    (hker : ∀ v, F.model x v = 0 → v ∈ P ⊔ Q)
    (hne : ∀ t ∈ Set.Icc (-1 : ℝ) 1, t ≠ 0 → ∀ v, F.model (x + t • w) v = 0 → v = 0) :
    F.flow (x - w) (x + w) = (finrank ℝ P : ℤ) - finrank ℝ Q := by
  have hmodel : ∀ t : ℝ, F.model (x + t • w) = F.model x + t • F.model.linear w := fun t => by
    have := F.model.map_vadd x (t • w)
    simpa [add_comm] using this
  obtain ⟨C, hC⟩ := F.bounded x (x + (1 : ℝ) • w)
  obtain ⟨δ₀, hδ₀, hcross⟩ := exists_isGapLevel_crossing (T := F.model x)
    (B := F.model.linear w) (fun t => by rw [← hmodel]; exact F.regular _) (C := C)
    (fun v => by have h := hC v; rw [hmodel, LinearMap.add_apply, add_sub_cancel_left] at h
                 simpa using h) hk hP hQ hker
  obtain ⟨δ, hδ, hδ1⟩ : ∃ δ, δ ∈ Set.Ioc 0 δ₀ ∧ δ ≤ 1 :=
    ⟨min δ₀ 1, ⟨lt_min hδ₀ one_pos, min_le_left _ _⟩, min_le_right _ _⟩
  have hzero : ∀ s : ℝ, |s| = 1 → F.flow (x + s • w) (x + (s * δ) • w) = 0 := fun s hs =>
    F.flow_eq_zero_of_injective fun t ht => (Submodule.eq_bot_iff _).mpr fun v hv => by
      have he : lineMap (x + s • w) (x + (s * δ) • w) t = x + (s * (1 - t + t * δ)) • w := by
        rw [lineMap_apply_module']
        module
      rw [he] at hv
      have hpos : 0 < 1 - t + t * δ := by
        rcases ht.2.eq_or_lt with rfl | h
        · linarith [hδ.1]
        · nlinarith [ht.1, hδ.1]
      have hmem : |s * (1 - t + t * δ)| ≤ 1 := by
        rw [abs_mul, hs, one_mul, abs_of_pos hpos]
        nlinarith [ht.1]
      refine hne _ (abs_le.mp hmem) (mul_ne_zero (fun h => by simp [h] at hs) hpos.ne') v ?_
      simpa using mem_eigenspace_toPMap_iff.mp hv
  have hmid : F.flow (x + (-δ) • w) (x + δ • w) = (finrank ℝ P : ℤ) - finrank ℝ Q := by
    obtain ⟨a, hgap, hm, hp⟩ := hcross δ hδ
    have hh : IsSpectralFlow (fun t => F.operator (x + t • w)) (-δ) δ
        ((finrank ℝ P : ℤ) - finrank ℝ Q) := by
      have hg : IsGapLevel (fun t => F.operator (x + t • w)) (-δ) δ a :=
        IsGapLevel.of_eigenspace_eq_map F.embed F.embed_injective
          (fun _ _ μ _ => F.eigenspace_eq _ μ) (by simpa only [hmodel] using hgap)
      have e : ∀ p, eigenCount (F.operator p) (Set.Icc 0 a) =
          eigenCount ((F.model p).toPMap ⊤) (Set.Icc 0 a) := fun p =>
        eigenCount_eq_of_forall_eigenspace F.embed F.embed_injective
          (fun μ _ => F.eigenspace_eq p μ)
      have := hg.isSpectralFlow (by linarith [hδ.1])
      rwa [e, e, hmodel, hmodel, hm, hp] at this
    have h2 : IsSpectralFlow (fun t => F.operator (x + (t + -δ) • w)) 0 (2 * δ)
        ((finrank ℝ P : ℤ) - finrank ℝ Q) := by
      have := IsSpectralFlow.shift (D := fun t => F.operator (x + (t + -δ) • w)) (α := -δ) (β := δ)
        δ (by simpa using hh)
      convert this using 1 <;> ring
    have h3 := IsSpectralFlow.comp_mul (D := fun t => F.operator (x + (t + -δ) • w))
      (α := 0) (β := 1) (c := 2 * δ) (by linarith [hδ.1]) (by simpa using h2)
    refine F.flow_eq (h3.congr_family fun t _ => ?_)
    rw [segment, lineMap_apply_module']
    congr 1
    module
  have e1 := hzero 1 abs_one
  have e2 := hzero (-1) (by simp)
  simp only [one_smul, neg_smul, one_mul, ← sub_eq_add_neg, neg_mul] at e1 e2
  rw [neg_smul, ← sub_eq_add_neg] at hmid
  rw [← F.flow_add_flow _ (x - δ • w), e2, zero_add, ← F.flow_add_flow _ (x + δ • w), hmid,
    F.flow_symm (x + w), e1, neg_zero, add_zero]

end AffineFamily

end SpectralFlow
