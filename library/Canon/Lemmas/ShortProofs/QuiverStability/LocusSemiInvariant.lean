/-
Semi-invariants that single out neighbourhoods of stable points of the open locus.
-/
import Canon.Lemmas.ShortProofs.QuiverStability.LieSemiInvariant
import Canon.QuantumGroup.QuantumQuiver.HamiltonianLocus

/-!
# Stable points of `M_fr(Q, d)°`

The semi-invariant polynomials that single out neighbourhoods of stable representations do so on the
open locus `M_fr(Q, d)°`, loops included.

## Main results

* `ShortProofs.QuiverStability.exists_locus_semiInvariant`: stable points are covered by basic open
  sets of stable points.
-/

noncomputable section

universe u v

namespace ShortProofs.QuiverStability

open QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver ReductiveDatum MvPolynomial

variable {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ} [Fintype Q.I₁]

/-- The matrices of a point of `M_fr(Q, d)°`. -/
def locusCoordinates (x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ) : Q.Entry d → ℂ := fun e =>
  x (FramedLocusRing.gen ℂ Q d e.1 e.2.1 e.2.2)

/-- A point of `M_fr(Q, d)°` is stable when changes of basis do not destabilise its matrices. -/
theorem isStablePoint_locus_iff [Fintype Q.I₀] (θ : Q.I₀ → ℤ)
    (x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ) :
    FramedLocusRing.IsStablePoint θ x ↔
      ∑ v, θ v * (d v : ℤ) = 0 ∧ (∃ v, d v ≠ 0) ∧ ¬ IsDestabilised θ (locusCoordinates x) :=
  and_congr_right fun _ => and_congr_right fun _ => forall_subspace_iff θ (locusCoordinates x)

/-- **Stable points of `M_fr(Q, d)°` are covered by semi-invariant basic open sets of stable
points**, relative to any ideal. -/
theorem exists_locus_semiInvariant [DecidableEq Q.I₀] [Fintype Q.I₀]
    (I : Ideal (FramedLocusRing ℂ Q d)) (θ : Q.I₀ → ℤ) (x : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ)
    (hx : FramedLocusRing.IsStablePoint θ x) :
    ∃ m, 0 < m ∧ ∃ f ∈ (FramedLocusRing.action Q d).semiInvariants I θ m, x f ≠ 0 ∧
      ∀ y : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ, y f ≠ 0 → FramedLocusRing.IsStablePoint θ y := by
  obtain ⟨hθ, hd, hdest⟩ := (isStablePoint_locus_iff θ x).1 hx
  obtain ⟨n, hn, f, hfx, hfW, hf⟩ := exists_trace_semiInvariant hθ hdest
  have heval : ∀ y : FramedLocusRing ℂ Q d →ₐ[ℂ] ℂ,
      y (toLocus f) = eval (locusCoordinates y) f := fun y => by
    rw [← coe_aeval_eq_eval]
    have h : (y.comp toLocus : MvPolynomial (Q.Entry d) ℂ →ₐ[ℂ] ℂ) = aeval (locusCoordinates y) :=
      MvPolynomial.algHom_ext fun e => by rw [aeval_X]; rfl
    exact DFunLike.congr_fun h f
  refine ⟨n, hn, toLocus f, mem_semiInvariants_of_trace _ I fun v X' => ?_, heval x ▸ hfx,
    fun y hy => (isStablePoint_locus_iff θ y).2 ⟨hθ, hd, fun h => hy (by rw [heval, hfW _ h])⟩⟩
  exact (locusAction_toLocus v _ f).trans ((congrArg toLocus (hf v X')).trans
    (map_smul toLocus _ f))

end ShortProofs.QuiverStability

end
