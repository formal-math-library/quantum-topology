/-
Closed self-dual two-forms on a four-manifold with negative definite intersection form.
-/
import Canon.Lemmas.Manifold.CechDeRham.Signature
import Canon.Lemmas.Manifold.SelfDualForms.Wedge
import Canon.Manifold.Diagonalisation.Proofs.RealForm

/-!
# No self-dual harmonic forms over a negative definite form

A closed two-form `η` is, up to an exact form, the form of a real cocycle, and `∫ η ∧ η` is the
cup square of its class.  If the intersection form is negative definite this is at most zero,
while it is positive for a self-dual `η` other than zero.

## Main results

* `BordismB.ClosedOrientedManifold.integral_wedgeForms_self_nonpos`: closed forms have
  nonpositive square.
* `BordismB.ClosedOrientedManifold.eq_zero_of_isSelfDual`: closed self-dual forms vanish.
-/

open AlgebraicTopology Bundle Module CechDeRham
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BordismB.ClosedOrientedManifold

variable {M : ClosedOrientedManifold (2 + 2)}
  {Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ M.carrier ℤ 2 ⧸
    Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2))}

/-- On a manifold with negative definite intersection form a closed two-form has nonpositive
square. -/
theorem integral_wedgeForms_self_nonpos [Nonempty M.carrier]
    (hQ : M.IsCupPairing ℤ (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)))
    (hneg : ∀ x, x ≠ 0 → Q x x < 0)
    {η : (x : M.carrier) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hs : Manifold.IsSmoothForm (𝓡 4) η) (hd : Manifold.extDeriv (𝓡 4) η = 0) :
    Manifold.integral (𝓡 4) M.orientation (Manifold.wedgeForms η η) ≤ 0 := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin (2 + 2))) = 2 * 1 + 2 * 1 :=
    finrank_euclideanSpace_fin
  have hsig : Manifold.IsSignature 1 M.orientation (Manifold.signature 1 M.orientation) := by
    rw [Manifold.signature, dif_pos hE]
    exact Exists.choose_spec _
  obtain ⟨z, R, hz, hR, -⟩ := Manifold.isSignature_iff_exists_sigPos_sub_sigNeg.1 hsig
  obtain ⟨β, hβ⟩ := exists_isCupPairing_real M
  set P := Submodule.span ℝ {η} with hPdef
  have hP : ∀ α ∈ P, Manifold.IsSmoothForm (𝓡 4) α ∧ Manifold.extDeriv (𝓡 4) α = 0 := by
    intro α hα
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hα
    exact ⟨hs.const_smul r, by rw [Manifold.extDeriv_smul, hd, smul_zero]⟩
  have : FiniteDimensional ℝ P := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton η)
  obtain ⟨T⟩ := Retract.nonempty (n := 4) (M := M.carrier)
  obtain ⟨Φ, ε, hε, hΦ⟩ := T.exists_lift P hP
  have hδ : 0 < min (T.radius / 2) ε := lt_min (half_pos T.radius_pos) hε
  obtain ⟨A, hA, p, ρ, hρ, hp⟩ := T.exists_isPartition hδ
  set α : P := ⟨η, Submodule.mem_span_singleton_self η⟩ with hα
  obtain ⟨γ, hγ, he⟩ := hΦ A ρ p hρ (fun a x ha => (hp a x ha).trans_le (min_le_right _ _)) α
  rw [← T.apply_mk_eq_integral M.orientation hρ hp
    (by linarith [min_le_left (T.radius / 2) ε]) hz hR (Φ α) hγ he]
  have hle : relativeCocycles ℝ M.carrier ℝ ((𝓡 (2 + 2)).boundary M.carrier) 2 ≤
      singularCocyclesB ℝ M.carrier ℝ 2 := fun _ h => h.2
  refine ((hR (Φ α)).trans
    (IsCupPairing.apply_mk_mk (k := 2) hβ hz ⟨(Φ α).1, hle (Φ α).2⟩
      ⟨(Φ α).1, hle (Φ α).2⟩).symm).trans_le ?_
  set c : singularCohomologyB ℝ M.carrier ℝ 2 := Submodule.Quotient.mk ⟨(Φ α).1, hle (Φ α).2⟩
  rcases eq_or_ne c 0 with h | h
  · simp [h]
  · exact (real_cupPairing_neg hQ hneg hβ h).le

/-- **A closed self-dual two-form on a manifold with negative definite intersection form
vanishes.** -/
theorem eq_zero_of_isSelfDual
    (hQ : M.IsCupPairing ℤ (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)))
    (hneg : ∀ x, x ≠ 0 → Q x x < 0)
    (g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : M.carrier => TangentSpace (𝓡 4) x))
    {η : (x : M.carrier) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hs : Manifold.IsSmoothForm (𝓡 4) η) (hsd : Manifold.IsSelfDual g M.orientation η)
    (hd : Manifold.extDeriv (𝓡 4) η = 0) : η = 0 := by
  by_contra hne
  have : Nonempty M.carrier := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hne (funext isEmptyElim)
  exact not_le.2 (Manifold.integral_wedgeForms_self_pos g M.orientation hs hsd hne)
    (integral_wedgeForms_self_nonpos hQ hneg hs hd)

end BordismB.ClosedOrientedManifold
