/-
The potential of a model knot solution with what the estimates use of it.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Unique

/-!
# The potential of a model

A model knot solution has the fields of a potential with values in the torus that is invariant
along the knot and under rotations about it, gains `log c (t₀ + H)` under scaling, satisfies
`ΔQ = -[Φ₁, Φ₂]` and is `log r (t₀ + H) + q(σ)` off the plane of the knot.

## Main definitions

* `KapustinWitten.KnotEstimate.IsModelPotential G t H e Λ m h Q q`: these facts.

## Main results

* `KapustinWitten.KnotEstimate.exists_modelPotential`: every model solution has one.
-/

open Matrix Set Filter
open scoped Matrix.Norms.Frobenius Topology ContDiff

universe u

noncomputable section

namespace KapustinWitten.KnotEstimate

variable {n : Type u} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ} {H : Matrix n n ℂ} {ι : Type u} [Fintype ι] {e : ι → Matrix n n ℂ}
  {Λ : ι → Matrix n n ℂ →ₗ[ℝ] ℝ} {m : ι → ℕ} {h : ι → Matrix n n ℂ}
  {Q : Coord → Matrix n n ℂ} {q : ℝ → Matrix n n ℂ}

/-- The potential of a model knot solution, with its root data and its profile. -/
structure IsModelPotential (G : Submonoid (Matrix n n ℂ)) (t : Fin 3 → Matrix n n ℂ)
    (H : Matrix n n ℂ) (e : ι → Matrix n n ℂ) (Λ : ι → Matrix n n ℂ →ₗ[ℝ] ℝ) (m : ι → ℕ)
    (h : ι → Matrix n n ℂ) (Q : Coord → Matrix n n ℂ) (q : ℝ → Matrix n n ℂ) : Prop where
  /-- The roots. -/
  roots : RootData G t H e Λ m h
  /-- The potential is smooth. -/
  contDiff : ContDiffOn ℝ ∞ Q {z | 0 < z 3}
  /-- Its values lie in the torus. -/
  mem : ∀ z : Coord, 0 < z 3 → Q z ∈ knotTorus G t
  /-- It depends only on the height and the distance in the plane. -/
  invariant : ∀ z : Coord, 0 < z 3 → ∀ w : Coord, w 3 = z 3 →
    w 1 ^ 2 + w 2 ^ 2 = z 1 ^ 2 + z 2 ^ 2 → Q w = Q z
  /-- Its behaviour under scaling. -/
  scale : ∀ z : Coord, 0 < z 3 → ∀ c : ℝ, 0 < c → Q (c • z) = Q z + Real.log c • (t 0 + H)
  /-- The equation. -/
  laplace : ∀ z : Coord, 0 < z 3 →
    fderiv ℝ (fun w => fderiv ℝ Q w (Pi.single 1 1)) z (Pi.single 1 1) +
        fderiv ℝ (fun w => fderiv ℝ Q w (Pi.single 2 1)) z (Pi.single 2 1) +
        fderiv ℝ (fun w => fderiv ℝ Q w (Pi.single 3 1)) z (Pi.single 3 1) =
      -(knotHiggs e Λ m Q z 1 * knotHiggs e Λ m Q z 2 -
        knotHiggs e Λ m Q z 2 * knotHiggs e Λ m Q z 1)
  /-- Off the plane it comes from the profile. -/
  profile : ∀ z : Coord, 0 < z 3 → z 1 ^ 2 + z 2 ^ 2 ≠ 0 →
    Q z = profilePotential (t 0 + H) q z
  /-- The equation of the profile. -/
  ode : ∀ s, 0 < s → q s ∈ knotTorus G t ∧ DifferentiableAt ℝ q s ∧
    HasDerivAt (deriv q) (rootForce e Λ h (q s)) s
  /-- The profile at zero. -/
  tendsto : Tendsto (fun s => q s - Real.log s • t 0) (𝓝[>] 0) (𝓝 0)

/-- **The potential of a model solution.** -/
theorem exists_modelPotential (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (hH : IsKnotLabel G t H)
    {A Φ : Coord → Fin 4 → Matrix n n ℂ} (hM : IsModelKnotSolution G t H A Φ) :
    ∃ (ι : Type u) (_ : Fintype ι) (e : ι → Matrix n n ℂ) (Λ : ι → Matrix n n ℂ →ₗ[ℝ] ℝ)
      (m : ι → ℕ) (h : ι → Matrix n n ℂ) (Q : Coord → Matrix n n ℂ) (q : ℝ → Matrix n n ℂ),
      IsModelPotential G t H e Λ m h Q q ∧
      ∀ z : Coord, 0 < z 3 → A z = knotConnection Q z ∧ Φ z = knotHiggs e Λ m Q z := by
  obtain ⟨ι, _, e, Λ, m, h, D⟩ := exists_rootData hG ht hH
  obtain ⟨Q, q, hQ, hprop, hf, hoff, hq, h0, -⟩ :=
    exists_profile_of_isModelKnotSolution hG ht D hH hM
  refine ⟨ι, inferInstance, e, Λ, m, h, Q, q,
    ⟨D, hQ, fun z hz => (hprop z hz).1, fun z hz => (hprop z hz).2.1,
      fun z hz => (hprop z hz).2.2, fun z hz => ?_, hoff, hq, h0⟩, hf⟩
  have hjet : ∀ {f g : Coord → Fin 4 → Matrix n n ℂ}, (∀ w : Coord, 0 < w 3 → f w = g w) →
      jet f z = jet g z := fun {f g} hfg => by
    refine Prod.ext (hfg z hz) (funext₂ fun μ ν => ?_)
    have he : (fun w => f w ν) =ᶠ[𝓝 z] fun w => g w ν :=
      eventually_of_mem (isOpen_upper.mem_nhds hz) fun w hw => congrFun (hfg w hw) ν
    exact DFunLike.congr_fun he.fderiv_eq _
  have heq := (hM.2.2.2.1 z hz).2
  rw [hjet fun w hw => (hf w hw).1, hjet fun w hw => (hf w hw).2] at heq
  refine (jetEquations_knotFields hG ht D.eigen isOpen_upper hQ
    (fun w hw => mem_knotTorus.1 (hprop w hw).1) (fun w hw => ?_) hz).1 heq
  exact fderiv_eq_of_hasDerivAt_coordLine
    ((hQ.contDiffAt (isOpen_upper.mem_nhds hw)).differentiableAt (by simp))
    ((hasDerivAt_const (0 : ℝ) (Q w)).congr_of_eventuallyEq (Eventually.of_forall fun r =>
      (hprop w hw).2.1 _ (by simp) (by simp)))

namespace IsModelPotential

variable (P : IsModelPotential G t H e Λ m h Q q)

include P

/-- The potential is differentiable. -/
theorem differentiableAt {z : Coord} (hz : 0 < z 3) : DifferentiableAt ℝ Q z :=
  (P.contDiff.contDiffAt (isOpen_upper.mem_nhds hz)).differentiableAt (by simp)

/-- Its derivatives lie in the torus. -/
theorem fderiv_mem {z : Coord} (hz : 0 < z 3) (v : Coord) :
    fderiv ℝ Q z v ∈ knotTorus G t := by
  let _ := Gauge.frobeniusInner n
  let L := (knotTorus G t).starProjection
  have he : Q =ᶠ[𝓝 z] fun w => L (Q w) := eventually_of_mem (isOpen_upper.mem_nhds hz)
    fun w hw => (Submodule.starProjection_eq_self_iff.2 (P.mem w hw)).symm
  have hd : HasFDerivAt (fun w => L (Q w)) (L.comp (fderiv ℝ Q z)) z :=
    L.hasFDerivAt.comp z (P.differentiableAt hz).hasFDerivAt
  rw [he.fderiv_eq]; erw [hd.fderiv]
  exact Submodule.starProjection_apply_mem _ _

/-- The curves of rotation about the knot see no change. -/
theorem rotation {z : Coord} (hz : 0 < z 3) :
    z 1 • fderiv ℝ Q z (Pi.single 2 1) - z 2 • fderiv ℝ Q z (Pi.single 1 1) = 0 := by
  let c : ℝ → Coord := fun θ =>
    ![z 0, Real.cos θ * z 1 - Real.sin θ * z 2, Real.sin θ * z 1 + Real.cos θ * z 2, z 3]
  have h0 : c 0 = z := by funext μ; fin_cases μ <;> simp [c]
  have hc : HasDerivAt c (z 1 • (Pi.single 2 1 : Coord) - z 2 • (Pi.single 1 1 : Coord)) 0 := by
    refine hasDerivAt_pi.2 fun μ => ?_
    fin_cases μ
    · simpa [c] using hasDerivAt_const (0 : ℝ) (z 0)
    · exact (((Real.hasDerivAt_cos 0).mul_const (z 1)).sub
        ((Real.hasDerivAt_sin 0).mul_const (z 2))).congr_deriv (by simp)
    · exact (((Real.hasDerivAt_sin 0).mul_const (z 1)).add
        ((Real.hasDerivAt_cos 0).mul_const (z 2))).congr_deriv (by simp)
    · simpa [c] using hasDerivAt_const (0 : ℝ) (z 3)
  have h1 := (P.differentiableAt hz).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc h0.symm
  have h2 : HasDerivAt (Q ∘ c) 0 0 := (hasDerivAt_const (0 : ℝ) (Q z)).congr_of_eventuallyEq
    (Eventually.of_forall fun θ => P.invariant z hz (c θ) (by simp [c]) (by
      simp [c]; linear_combination (z 1 ^ 2 + z 2 ^ 2) * Real.cos_sq_add_sin_sq θ))
  have := h1.unique h2
  erw [map_sub, map_smul, map_smul] at this
  exact this

end IsModelPotential

end KapustinWitten.KnotEstimate

end
