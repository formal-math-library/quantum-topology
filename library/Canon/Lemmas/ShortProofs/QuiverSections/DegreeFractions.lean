/-
Semi-invariants of parallel arrows between lines and fractions that are sections.
-/
import Canon.QuantumGroup.QuantumQuiver.Reduction
import Canon.Lemmas.ShortProofs.QuiverReduction.SemiInvariants
import Canon.Lemmas.ChainFactorization.Quiver.FramedEmbedding
import Mathlib.Tactic.FinCases

/-!
# Semi-invariants of parallel arrows and fractions that are sections

The powers of a semi-invariant have the multiple weights, every section over the open set of a
semi-invariant is one fraction, and the coordinate of each of the parallel arrows between two
lines has weight `(1, -1)`.

## Main results

* `ShortProofs.QuiverSections.exists_fraction_of_mem_sections`: a section is one fraction.
* `ShortProofs.QuiverSections.coord_semiInvariant`: the weight of the coordinate of an arrow.
-/

noncomputable section

namespace ShortProofs.QuiverSections

open QuantumGroup ReductiveDatum

section Degrees

variable {Z : Type*} [CommRing Z] [Algebra ℂ Z] {Q : SourceTargetQuiver} {d : Q.I₀ → ℕ}
  (σ : GlModuleAlgebra d Z) (θ : Q.I₀ → ℤ)

/-- A power of a semi-invariant has the multiple weight. -/
theorem pow_semiInvariant (I : Ideal Z) {m : ℕ} {a : Z} (ha : a ∈ σ.semiInvariants I θ m) (k : ℕ) :
    a ^ k ∈ σ.semiInvariants I θ (m * k) := by
  induction k with
  | zero => simpa using GlModuleAlgebra.algebraMap_semiInvariant σ I θ 1
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    exact GlModuleAlgebra.mul_semiInvariant σ I θ ih ha

/-- Every section is one fraction. -/
theorem exists_fraction_of_mem_sections (I : Ideal Z) {m : ℕ} (f : σ.semiInvariants I θ m)
    {z : Localization.Away (Ideal.Quotient.mk I (f : Z))} (hz : z ∈ σ.sections I θ f) :
    ∃ k : ℕ, ∃ r ∈ σ.semiInvariants I θ (m * k),
      z * algebraMap (Z ⧸ I) _ (Ideal.Quotient.mk I (f : Z)) ^ k =
        algebraMap (Z ⧸ I) _ (Ideal.Quotient.mk I r) := by
  induction hz using Algebra.adjoin_induction with
  | mem z hz => exact hz
  | algebraMap c =>
    exact ⟨0, algebraMap ℂ Z c, by simpa using GlModuleAlgebra.algebraMap_semiInvariant σ I θ c,
      by simp; rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨k, r, hr, e⟩ := ha
    obtain ⟨l, s, hs, e'⟩ := hb
    refine ⟨k + l, r * (f : Z) ^ l + (f : Z) ^ k * s, ?_, ?_⟩
    · rw [mul_add]
      exact GlModuleAlgebra.add_semiInvariant σ I θ
        (GlModuleAlgebra.mul_semiInvariant σ I θ hr (pow_semiInvariant σ θ I f.2 l))
        (GlModuleAlgebra.mul_semiInvariant σ I θ (pow_semiInvariant σ θ I f.2 k) hs)
    · simp only [map_add, map_mul, map_pow, ← e, ← e', pow_add]
      ring
  | mul a b _ _ ha hb =>
    obtain ⟨k, r, hr, e⟩ := ha
    obtain ⟨l, s, hs, e'⟩ := hb
    refine ⟨k + l, r * s, by rw [mul_add]; exact GlModuleAlgebra.mul_semiInvariant σ I θ hr hs, ?_⟩
    simp only [map_mul, ← e, ← e', pow_add]
    ring

end Degrees

section Arrows

/-- The quiver with two vertices and `n` parallel arrows from the first to the second. -/
abbrev parallelArrows (n : ℕ) : SourceTargetQuiver := ⟨Fin 2, Fin n, fun _ => 0, fun _ => 1⟩

/-- The coordinate of the arrow `e` between two lines. -/
abbrev coord {n : ℕ} (e : Fin n) : FramedCoordinateRing ℂ (parallelArrows n) (fun _ => 1) :=
  FramedCoordinateRing.gen ℂ (parallelArrows n) (fun _ => 1) (.inl e) 0 0

/-- For a natural action the coordinate of an arrow has weight `(1, -1)`. -/
theorem natural_coord_semiInvariant {n : ℕ} {Z : Type*} [CommRing Z] [Algebra ℂ Z]
    {G : (parallelArrows n).MatrixFamily (fun _ => 1) Z}
    {σ : GlModuleAlgebra (Q := parallelArrows n) (fun _ => 1) Z} (h : IsNaturalAction G σ)
    (e : Fin n) (I : Ideal Z) :
    G (.inl e) (0 : Fin 1) (0 : Fin 1) ∈ σ.semiInvariants I (![1, -1] : Fin 2 → ℤ) 1 := by
  refine fun v => ⟨fun μ => ?_, fun p => p.elim0⟩
  have h1 : (Pi.single (0 : Fin 1) (1 : ℤ) : Fin 1 → ℤ) = 1 := by
    funext i; fin_cases i; simp
  have h2 : (fun _ : Fin 1 => (1 : ℤ)) = 1 := rfl
  have h2' : (fun _ : Fin 1 => (-1 : ℤ)) = -1 := rfl
  have h3 := h.act_h v (.inl e) (0 : Fin 1) (0 : Fin 1) μ
  fin_cases v <;> simp [vertexWeight, h1, h2, h2'] at h3 ⊢ <;> simp [h3]

/-- The coordinate of an arrow has weight `(1, -1)`. -/
theorem coord_semiInvariant {n : ℕ} (e : Fin n)
    (I : Ideal (FramedCoordinateRing ℂ (parallelArrows n) (fun _ => 1))) :
    coord e ∈ (FramedCoordinateRing.action (parallelArrows n) (fun _ => 1)).semiInvariants I
      (![1, -1] : Fin 2 → ℤ) 1 :=
  natural_coord_semiInvariant (QuiverFrobenius.isNaturalAction_framedAction
    (Q := parallelArrows n) (d := fun _ => 1)) e I

end Arrows

end ShortProofs.QuiverSections

end
