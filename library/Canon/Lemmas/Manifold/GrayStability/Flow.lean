/-
The isotopy along the field of Gray's trick.
-/
import Canon.Lemmas.Manifold.GrayStability.Field
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Manifold.CompactIsotopy
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The isotopy of Gray's trick

On a closed manifold, a field that depends on time and vanishes outside `[0, 1]` is integrated
through the flow of the field `(χ, V)` on `ℝ × M`, where `χ` is one near `[-2, 3]` and has compact
support.

## Main results

* `GrayTrick.exists_flow`: the isotopy of a time dependent field with its velocity on `[0, 1]`.
-/

open Function Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace GrayTrick

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]

/-- **The isotopy of a time dependent field.**  For a field `V`, smooth in time and point and zero
outside the times `[0, 1]`, there is a smooth family `φ` of diffeomorphisms, the identity at time
zero, whose velocity at the times in `[0, 1]` is `V`. -/
theorem exists_flow {V : ℝ → M → E}
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).tangent) ∞
      fun p : ℝ × M => (⟨p.2, V p.1 p.2⟩ : TangentBundle 𝓘(ℝ, E) M))
    (hsupp : ∀ t, t ∉ Icc (0 : ℝ) 1 → ∀ x, V t x = 0) :
    ∃ φ : ℝ → M → M,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × M => φ p.1 p.2) ∧
      (∀ x, φ 0 x = x) ∧
      (∀ s ∈ Ioo (-2 : ℝ) 3, ∀ x, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
        (fun s => φ s x) s ((1 : ℝ →L[ℝ] ℝ).smulRight (V s (φ s x)))) ∧
      ∃ ψ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M,
        Manifold.IsCompactlySupportedIsotopy 𝓘(ℝ, E) ψ ∧
        ∀ t x, ψ t x = φ (Real.smoothTransition t) x := by
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨3, 4, by norm_num, by norm_num⟩
  let W : (p : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) p := fun p => (b p.1, V p.1 p.2)
  have hW : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)).tangent ∞
      (fun p => (⟨p, W p⟩ : TangentBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (ℝ × M))) := by
    have h0 : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).tangent) ∞
        fun t : ℝ => (⟨t, b t⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
      contMDiff_vectorSpace_iff_contDiff.2 b.contDiff
    exact (contMDiff_equivTangentBundleProd_symm.comp ((h0.comp contMDiff_fst).prodMk hV) :)
  have hK : IsCompact (Icc (-5 : ℝ) 5 ×ˢ (univ : Set M)) := isCompact_Icc.prod isCompact_univ
  have hKs : ∀ p, p ∉ Icc (-5 : ℝ) 5 ×ˢ (univ : Set M) → W p = 0 := by
    intro p hp
    have hp1 : p.1 < -5 ∨ 5 < p.1 := by
      simp only [mem_prod, mem_univ, and_true, mem_Icc, not_and_or, not_le] at hp
      exact hp
    have h1 : b p.1 = 0 := b.zero_of_le_dist (by
      rw [Real.dist_eq, show b.rOut = 4 from rfl]
      rcases hp1 with h | h
      · exact le_trans (by linarith) (neg_le_abs _)
      · exact le_trans (by linarith) (le_abs_self _))
    have h2 : V p.1 p.2 = 0 := hsupp _ (fun h => by rcases hp1 with h' | h' <;> linarith [h.1, h.2]) _
    exact Prod.ext h1 h2
  obtain ⟨Θ, hΘ, hΘ0, hΘv, hΘg, -, -, -⟩ := Manifold.exists_contMDiff_flow hW hK
    (fun p _ => BoundarylessManifold.isInteriorPoint) hKs
  have hfst : ∀ (p : ℝ × M) s, HasDerivAt (fun s => (Θ s p).1) (b (Θ s p).1) s := by
    intro p s
    have h1 := (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (Θ s p)).comp s (hΘv p s)
    rw [hasMFDerivAt_iff_hasFDerivAt] at h1
    have h2 : HasFDerivAt (fun s => (Θ s p).1) ((1 : ℝ →L[ℝ] ℝ).smulRight (b (Θ s p).1)) s :=
      h1.congr_fderiv (ContinuousLinearMap.ext fun c => rfl)
    exact h2.hasDerivAt.congr_deriv (by simp)
  obtain ⟨C, hC⟩ := (b.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport
    b.hasCompactSupport one_ne_zero
  have htime : ∀ (a : ℝ) (x : M) (s : ℝ), a ∈ Icc (0 : ℝ) 1 → a + s ∈ Ioo (-2 : ℝ) 3 →
      (Θ s (a, x)).1 = a + s := by
    intro a x s ha hs
    refine ODE_solution_unique_of_mem_Ioo (v := fun _ y => b y) (s := fun _ => univ) (K := C)
      (a := -2 - a) (b := 3 - a) (t₀ := 0) (fun _ _ => hC.lipschitzOnWith)
      ⟨by linarith [ha.1], by linarith [ha.2]⟩
      (fun t _ => ⟨hfst (a, x) t, mem_univ _⟩) (g := fun t => a + t) (fun t ht => ⟨?_, mem_univ _⟩)
      (by simp [hΘ0]) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h1 : b (a + t) = 1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, show b.rIn = 3 from rfl, abs_le]
      constructor <;> linarith [ht.1, ht.2])
    rw [h1]
    exact (hasDerivAt_id t).const_add a
  let φ : ℝ → M → M := fun t x => (Θ t (0, x)).2
  have hφ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × M => φ p.1 p.2) :=
    contMDiff_snd.comp (hΘ.comp (contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd)))
  have hvel : ∀ x s, s ∈ Ioo (-2 : ℝ) 3 → HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
      (fun s => φ s x) s ((1 : ℝ →L[ℝ] ℝ).smulRight (V s (φ s x))) := by
    intro x s hs
    have h1 := (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (Θ s (0, x))).comp s (hΘv (0, x) s)
    have h2 : (Θ s (0, x)).1 = s := by
      simpa using htime 0 x s (left_mem_Icc.2 zero_le_one) (by simpa using hs)
    refine h1.congr_mfderiv ?_
    refine ContinuousLinearMap.ext fun (c : ℝ) => ?_
    show c • V (Θ s (0, x)).1 (Θ s (0, x)).2 = c • V s (φ s x)
    rw [h2]
  let inv : ℝ → M → M := fun t y => (Θ (-t) (t, y)).2
  have hinv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, inv t (φ t x) = x ∧ φ t (inv t x) = x := by
    intro t ht x
    have e0 : (0 : ℝ) + t ∈ Ioo (-2 : ℝ) 3 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have e1 : Θ t (0, x) = (t, φ t x) := Prod.ext
      ((htime 0 x t (left_mem_Icc.2 zero_le_one) e0).trans (zero_add t)) rfl
    have e2 : Θ (-t) (t, x) = (0, inv t x) := Prod.ext
      (by simpa using htime t x (-t) ht (by norm_num)) rfl
    constructor
    · show (Θ (-t) (t, φ t x)).2 = x
      rw [← e1, ← hΘg, neg_add_cancel, hΘ0]
    · show (Θ t (0, inv t x)).2 = x
      rw [← e2, ← hΘg, add_neg_cancel, hΘ0]
  have hσ : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  let ψ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M := fun t =>
    { toEquiv :=
        { toFun := φ (Real.smoothTransition t)
          invFun := inv (Real.smoothTransition t)
          left_inv := fun x => (hinv _ (hσ t) x).1
          right_inv := fun x => (hinv _ (hσ t) x).2 }
      contMDiff_toFun := hφ.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := contMDiff_snd.comp
        (hΘ.comp (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id))) }
  refine ⟨φ, hφ, fun x => by simp [φ, hΘ0], fun s hs x => hvel x s hs, ψ,
    ⟨?_, ?_, univ, isCompact_univ, fun t x hx => absurd (mem_univ x) hx⟩, fun t x => rfl⟩
  · exact hφ.comp (((Real.smoothTransition.contDiff (n := ⊤)).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd)
  · refine Diffeomorph.ext fun x => ?_
    show φ (Real.smoothTransition 0) x = x
    simp [φ, hΘ0]

end GrayTrick
