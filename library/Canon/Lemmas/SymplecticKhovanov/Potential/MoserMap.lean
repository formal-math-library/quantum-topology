import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.SlowPathSum
import Canon.Lemmas.SymplecticKhovanov.Potential.SummandPath

/-!
# Moser's maps for the potentials of the slice

On the members of each family of complex submanifolds of the slice `S_n`, such as the fibres of the
adjoint quotient and the loci of double eigenvalues, the Kähler forms of an asymptotically
homogeneous potential differ from the flat ones by diffeomorphisms and differentials.

## Main result

* `SymplecticKhovanov.IsSlicePotential.exists_isMoserFamily`
-/

open Function Set SeidelSmith SeidelSmith.Transport
open scoped ContDiff

noncomputable section

namespace SymplecticKhovanov

variable {n : ℕ} {α : ℝ} {φ : ℕ → ℂ → ℝ}

/-- The path of summands begins with the flat potential. -/
theorem slicePotential_summandPath_zero (α : ℝ) (φ : ℕ → ℂ → ℝ) (y : Slice n) :
    slicePotential n (fun i => summandPath (α / (i + 1)) (φ i) 0) y = ‖y‖ ^ 2 / 4 := by
  simp only [slicePotential, summandPath_of_nonpos le_rfl]
  rw [← Finset.sum_div, Submodule.coe_norm, EuclideanSpace.norm_sq_eq]

/-- The path of summands ends with the given potential. -/
theorem slicePotential_summandPath_one (α : ℝ) (φ : ℕ → ℂ → ℝ) :
    slicePotential n (fun i => summandPath (α / (i + 1)) (φ i) 1) = slicePotential n φ := by
  funext y
  simp only [slicePotential, summandPath_of_one_le le_rfl]

/-- **The path of potentials is slow**, up to a constant. -/
theorem IsSlicePotential.exists_isSlowPath (h : IsSlicePotential n α φ) (hn : 1 ≤ n) : ∃ C,
    IsSlowPath fun r y => slicePotential n (fun i => summandPath (α / (i + 1)) (φ i) r) y + C := by
  choose C hC using fun i => (h.isSummand i).exists_isSlowPath
  have : Nonempty (Fin n × Fin 2 × Fin 2) := ⟨⟨0, hn⟩, 0, 0⟩
  have h0 : ∀ v : Slice n, (∀ p, entry p v = 0) → v = 0 := fun v hv => Subtype.ext (PiLp.ext hv)
  have h1 := IsSlowPath.sum (E := Slice n) (fun p : Fin n × Fin 2 × Fin 2 => hC p.1) h0
  refine ⟨∑ p : Fin n × Fin 2 × Fin 2, C p.1, ?_⟩
  simpa only [slicePotential, ← Finset.sum_add_distrib, ← entry_apply] using h1

/-- **Moser's maps for the potentials of the slice.**  The members of a family of complex
submanifolds of the slice have diffeomorphisms that carry the flat form to the forms of the path of
potentials from the flat one, at the time `0`, to that of `φ`, at the time `1`, up to differentials.
They depend smoothly on the time and on the parameter and begin with the identity. -/
theorem IsSlicePotential.exists_isMoserFamily (h : IsSlicePotential n α φ) (hn : 1 ≤ n)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {B W : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] {G : B × Slice n → W} {O : Set B} (hG : IsTameFamily G O) {b : P → B}
    (hb : ContDiff ℝ ∞ b) {S : Set P} (hS : IsClosed S) (hbS : MapsTo b S O) :
    ∃ g g' : ℝ × P → Slice n → Slice n, IsMoserFamily G (fun q => b q.2) (univ ×ˢ S) 1
      (fun q => slicePotential n fun i => summandPath (α / (i + 1)) (φ i) q.1) g g' ∧
        ∀ p y, g (0, p) y = y := by
  obtain ⟨C, hC⟩ := h.exists_isSlowPath hn
  obtain ⟨g, g', hg, h0⟩ := hC.exists_isMoserFamily (N := 1) (c := C) (fun y => by
    rw [slicePotential_summandPath_zero, one_mul]) hG hb hS hbS
  obtain ⟨κ, hκ, hθ⟩ := hg.exact
  refine ⟨g, g', { hg with exact := ⟨κ, hκ, fun q hq y hy v hv => ?_⟩ }, h0⟩
  rw [← hθ q hq y hy v hv, potentialForm, potentialForm, fderiv_add_const]

end SymplecticKhovanov
