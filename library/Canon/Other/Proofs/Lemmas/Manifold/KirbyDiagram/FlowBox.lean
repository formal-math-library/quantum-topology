import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.HandleProfile
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Equivariant

/-!
# Linear boxes of a flow and their handles

A box of a flow is an embedding of `‖x‖ < 2`, `‖y‖ < 2` in which the flow is `(e⁻ᵗ x, eᵗ y)`.
Moved along the flow it extends to the points with `‖x‖ * ‖y‖ < 1`, all of which a suitable time
brings into the unit box, and its composite with the profile is the handle of the box.

## Main definitions

* `Canon.FlowHandle.boxFlow`, `IsFlowBox`, `boxExtend`, `handle`.

## Main results

* `Canon.FlowHandle.IsFlowBox.boxExtend_eq`, `flow_boxExtend`, `isLocalDiffeomorphAt_handle`.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.FlowHandle

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The linear flow of a box for the time `t`. -/
def boxFlow (t : ℝ) : (E × F) ≃L[ℝ] (E × F) :=
  (ContinuousLinearEquiv.smulLeft (Units.mk0 (Real.exp (-t)) (Real.exp_pos _).ne')).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (Real.exp t) (Real.exp_pos _).ne'))

@[simp]
theorem boxFlow_apply (t : ℝ) (p : E × F) :
    boxFlow t p = (Real.exp (-t) • p.1, Real.exp t • p.2) := rfl

theorem boxFlow_add (s t : ℝ) (p : E × F) : boxFlow (s + t) p = boxFlow s (boxFlow t p) := by
  simp [smul_smul, ← Real.exp_add, add_comm]

/-- The open box of radius two. -/
def boxDomain : Set (E × F) := {p | ‖p.1‖ < 2 ∧ ‖p.2‖ < 2}

/-- The points brought into the box by the linear flow. -/
def boxOrbits : Set (E × F) := {p | ‖p.1‖ * ‖p.2‖ < 1}

/-- A time bringing a point into the unit box, smooth in the point. -/
def boxShift (p : E × F) : ℝ := Real.log ((‖p.2‖ ^ 2 + 1) / (‖p.1‖ ^ 2 + 1)) / 2

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] in
theorem isOpen_boxDomain : IsOpen (boxDomain : Set (E × F)) :=
  (isOpen_lt (continuous_fst.norm) continuous_const).inter
    (isOpen_lt (continuous_snd.norm) continuous_const)

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] in
theorem isOpen_boxOrbits : IsOpen (boxOrbits : Set (E × F)) :=
  isOpen_lt (continuous_fst.norm.mul continuous_snd.norm) continuous_const

theorem boxFlow_mem_boxOrbits {p : E × F} (hp : p ∈ boxOrbits) (t : ℝ) :
    boxFlow t p ∈ boxOrbits := by
  show ‖Real.exp (-t) • p.1‖ * ‖Real.exp t • p.2‖ < 1
  rw [norm_smul, norm_smul, mul_mul_mul_comm, ← norm_mul, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, norm_one, one_mul]
  exact hp

theorem norm_boxShift {p : E × F} (hp : p ∈ boxOrbits) :
    ‖Real.exp (boxShift p) • p.1‖ ≤ 1 ∧ ‖Real.exp (-boxShift p) • p.2‖ ≤ 1 := by
  have hm : (‖p.1‖ * ‖p.2‖) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (le_of_lt hp)
  have key : ∀ x y : ℝ, 0 < y ^ 2 + 1 → (x * y) ^ 2 ≤ 1 →
      x ^ 2 * ((y ^ 2 + 1) / (x ^ 2 + 1)) ≤ 1 := fun x y _ h => by
    rw [← mul_div_assoc, div_le_one (by positivity)]; nlinarith
  constructor
  · refine (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_smul, mul_pow, Real.norm_eq_abs, Real.abs_exp, ← Real.exp_nat_mul, boxShift]
    rw [show ((2 : ℕ) : ℝ) * (Real.log ((‖p.2‖ ^ 2 + 1) / (‖p.1‖ ^ 2 + 1)) / 2) =
      Real.log ((‖p.2‖ ^ 2 + 1) / (‖p.1‖ ^ 2 + 1)) by push_cast; ring,
      Real.exp_log (by positivity), mul_comm]
    exact key _ _ (by positivity) hm
  · refine (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_smul, mul_pow, Real.norm_eq_abs, Real.abs_exp, ← Real.exp_nat_mul, boxShift]
    rw [show ((2 : ℕ) : ℝ) * -(Real.log ((‖p.2‖ ^ 2 + 1) / (‖p.1‖ ^ 2 + 1)) / 2) =
      Real.log ((‖p.1‖ ^ 2 + 1) / (‖p.2‖ ^ 2 + 1)) by
        rw [← inv_div (‖p.2‖ ^ 2 + 1), Real.log_inv]; push_cast; ring,
      Real.exp_log (by positivity), mul_comm]
    exact key _ _ (by positivity) (by rwa [mul_comm])

theorem boxFlow_boxShift_mem {p : E × F} (hp : p ∈ boxOrbits) :
    boxFlow (-boxShift p) p ∈ boxDomain := by
  obtain ⟨h1, h2⟩ := norm_boxShift hp
  show ‖Real.exp (- -boxShift p) • p.1‖ < 2 ∧ _
  rw [neg_neg]
  exact ⟨h1.trans_lt one_lt_two, h2.trans_lt one_lt_two⟩

theorem profile_mem_boxOrbits (p : E × F) : profile p ∈ boxOrbits :=
  norm_mul_norm_profile_lt_one p

theorem isLocalDiffeomorph_profile [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] :
    IsLocalDiffeomorph 𝓘(ℝ, E × F) 𝓘(ℝ, E × F) ∞ (profile : E × F → E × F) := fun p => by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
    contDiff_profile.contMDiff.contMDiffOn (mem_univ p) ?_
  rw [mfderiv_eq_fderiv]
  exact ⟨injective_fderiv_profile p,
    (LinearMap.injective_iff_surjective (f := (fderiv ℝ profile p).toLinearMap)).1
      (injective_fderiv_profile p)⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {V : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}
  {c : E × F → M}

/-- A box of the flow: an embedding of the box of radius two in which the flow is linear as long
as the ends of the orbit segment stay in the box. -/
structure IsFlowBox (φ : ℝ → M → M) (c : E × F → M) : Prop where
  isLocalDiffeomorphAt : ∀ p ∈ boxDomain, IsLocalDiffeomorphAt 𝓘(ℝ, E × F) (𝓡 4) ∞ c p
  injOn : InjOn c boxDomain
  flow_eq : ∀ p ∈ boxDomain, ∀ t, boxFlow t p ∈ boxDomain → φ t (c p) = c (boxFlow t p)

/-- The box moved along the flow, meaningful on `boxOrbits`. -/
def boxExtend (φ : ℝ → M → M) (c : E × F → M) (p : E × F) : M :=
  φ (boxShift p) (c (boxFlow (-boxShift p) p))

/-- The handle of a box. -/
def handle (φ : ℝ → M → M) (c : E × F → M) (p : E × F) : M := boxExtend φ c (profile p)

variable (hφ : IsFlowOf φ V) (hc : IsFlowBox φ c)
include hφ hc

/-- Any time bringing the point into the box gives the same value. -/
theorem IsFlowBox.boxExtend_eq {p : E × F} (hp : p ∈ boxOrbits) {t : ℝ}
    (ht : boxFlow (-t) p ∈ boxDomain) : boxExtend φ c p = φ t (c (boxFlow (-t) p)) := by
  have e : boxFlow (t + -boxShift p) (boxFlow (-t) p) = boxFlow (-boxShift p) p := by
    rw [← boxFlow_add]; congr 1; ring_nf
  have h := hc.flow_eq _ ht (t + -boxShift p) (e ▸ boxFlow_boxShift_mem hp)
  rw [e] at h
  rw [boxExtend, ← h, ← hφ.map_add]
  congr 1
  ring

theorem IsFlowBox.boxExtend_of_mem {p : E × F} (hp : p ∈ boxOrbits) (hd : p ∈ boxDomain) :
    boxExtend φ c p = c p := by
  have e : boxFlow (-(0 : ℝ)) p = p := by simp
  rw [hc.boxExtend_eq hφ hp (t := 0) (by rwa [e]), e, hφ.map_zero]

/-- The extended box commutes with the flows. -/
theorem IsFlowBox.flow_boxExtend {p : E × F} (hp : p ∈ boxOrbits) (t : ℝ) :
    φ t (boxExtend φ c p) = boxExtend φ c (boxFlow t p) := by
  have hd := boxFlow_boxShift_mem hp
  have e : boxFlow (-(t + boxShift p)) (boxFlow t p) = boxFlow (-boxShift p) p := by
    rw [← boxFlow_add]; congr 1; ring_nf
  rw [hc.boxExtend_eq hφ (boxFlow_mem_boxOrbits hp t) (t := t + boxShift p) (by rwa [e]), e,
    boxExtend, ← hφ.map_add]

theorem IsFlowBox.isLocalDiffeomorphAt_boxExtend {p : E × F} (hp : p ∈ boxOrbits) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E × F) (𝓡 4) ∞ (boxExtend φ c) p := by
  have hd := boxFlow_boxShift_mem hp
  refine IsLocalDiffeomorphAt.congr_of_eventuallyEq
    (f := φ (boxShift p) ∘ c ∘ boxFlow (-boxShift p)) ?_ ?_
  · have h₁ : IsLocalDiffeomorphAt 𝓘(ℝ, E × F) 𝓘(ℝ, E × F) ∞ (boxFlow (-boxShift p)) p :=
      (boxFlow (-boxShift p)).toDiffeomorph.isLocalDiffeomorph p
    have h₂ : IsLocalDiffeomorphAt 𝓘(ℝ, E × F) (𝓡 4) ∞ (c ∘ boxFlow (-boxShift p)) p :=
      h₁.comp (K := 𝓡 4) (P := M) (g := c) (hg := hc.isLocalDiffeomorphAt _ hd)
    exact h₂.comp (K := 𝓡 4) (P := M) (g := φ (boxShift p))
      (hg := hφ.isLocalDiffeomorph_time _ _)
  · filter_upwards [isOpen_boxOrbits.mem_nhds hp,
      (isOpen_boxDomain.preimage (boxFlow (-boxShift p)).continuous).mem_nhds hd] with q hq hq'
    exact hc.boxExtend_eq hφ hq hq'

theorem IsFlowBox.isLocalDiffeomorphAt_handle [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (p : E × F) : IsLocalDiffeomorphAt 𝓘(ℝ, E × F) (𝓡 4) ∞ (handle φ c) p :=
  (isLocalDiffeomorph_profile p).comp (K := 𝓡 4) (P := M) (g := boxExtend φ c)
    (hg := hc.isLocalDiffeomorphAt_boxExtend hφ (profile_mem_boxOrbits p))

end Canon.FlowHandle

end
