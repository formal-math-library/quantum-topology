/-
For the trivial character the sections of the sheaf of algebras are the invariants.
-/
import Canon.Lemmas.ShortProofs.QuiverReductionTests.VarietyExamples
import Canon.Lemmas.ShortProofs.QuiverSheaf.BasicLocusSections

/-!
# The affine case of the sheaf of algebras

For `θ = 0` the variety is the basic open set of the semi-invariant one, and the sections there are
the algebra of invariants of `D_q / I_q`.

## Main results

* `ShortProofs.QuiverReductionTests.exists_invariantsHom`: that algebra.
-/

noncomputable section

open QuantumGroup

namespace ShortProofs.QuiverReductionTests

open QuiverReduction QuiverSheaf

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Fintype Q.I₁]
  {d : Q.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ} {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ} {hq : IsPrimitiveRoot (q : ℂ) ℓ}
  {ξ : Q.I₀ → ℂˣ} {Z : Type} [CommRing Z] [Algebra ℂ Z] {σ : GlModuleAlgebra d Z} {I : Ideal Z}
  {Fr : Z →ₐ[ℂ] DetLocalizedQuantumQuiverAlgebra q Q d} {hFr : ∀ z b, Fr z * b = b * Fr z}

/-- For the trivial character the semi-invariants do not depend on the degree. -/
theorem quantumSemi_zero_eq (N : ℕ) : quantumSemi (d := d) hℓ hℓ1 hq ξ (0 : Q.I₀ → ℤ) N =
    quantumSemi hℓ hℓ1 hq ξ 0 0 := by
  simp [QuantumGlModuleAlgebra.semiInvariants]

/-- **For `θ = 0` the sections on `D(1)` are the algebra of invariants of `D_q / I_q`**, an
invariant being the fraction with denominator one. -/
theorem exists_invariantsHom (H : ReductionCompatible hℓ hℓ1 hq ξ (0 : Q.I₀ → ℤ) σ I Fr) :
    ∃ (B : Subring (DetLocalizedQuantumQuiverAlgebra q Q d))
      (π : B →+* CentralSections hℓ hℓ1 hq ξ hFr (oneClass σ I)),
      (B : Set (DetLocalizedQuantumQuiverAlgebra q Q d)) = quantumSemi hℓ hℓ1 hq ξ 0 0 ∧
      Function.Surjective π ∧ (∀ b, π b = 0 ↔ b.1 ∈ reductionIdeal q ξ) ∧
        ∀ b, (π b).IsFraction b.1 0 := by
  let B : Subring (DetLocalizedQuantumQuiverAlgebra q Q d) :=
    { semiPart hℓ hℓ1 hq ξ 0 0 with
      mul_mem' := mul_mem_semiPart
      one_mem' := H.one_mem }
  choose g hg using fun b : B => exists_section hℓ hℓ1 hq ξ hFr (oneClass σ I) (k := 0) b.2
  have key : ∀ {s t : CentralSections hℓ hℓ1 hq ξ hFr (oneClass σ I)} {k k' : ℕ}
      {r r'}, s.IsFraction r k → t.IsFraction r' k' → (s = t ↔ r - r' ∈ reductionIdeal q ξ) :=
    fun hs ht => (isFraction_eq_iff _ H hs ht).trans (by
      simp only [map_one, one_pow, one_mul, exists_const])
  have hadd : ∀ a b, g (a + b) = g a + g b := fun a b =>
    (key (hg _) (isFraction_add _ H (hg a) (hg b))).2 (by simp)
  have hmul : ∀ a b, g (a * b) = g a * g b := fun a b =>
    (key (hg _) (isFraction_mul hℓ hℓ1 hq ξ (hg a) (hg b))).2 (by simp)
  have hone : g 1 = 1 := sections_ext hℓ hℓ1 hq ξ ((hg 1).trans
    ((fractionClass_eq _ _ _ _).trans (congrArg Submodule.Quotient.mk (frac_one_zero _))))
  let π : B →+* CentralSections hℓ hℓ1 hq ξ hFr (oneClass σ I) :=
    RingHom.mk' ⟨⟨g, hone⟩, hmul⟩ hadd
  refine ⟨B, π, rfl, fun s => ?_, fun b => ?_, hg⟩
  · obtain ⟨k, r, hr⟩ := exists_isFraction_eq _ H s
    let b : B := ⟨r.1, (quantumSemi_zero_eq (hℓ := hℓ) (hℓ1 := hℓ1) (hq := hq) _).le r.2⟩
    exact ⟨b, (key (hg b) hr).2 (by simp [b])⟩
  · rw [← map_zero π, ← sub_zero b.1]
    exact key (hg b) (hg 0)

end ShortProofs.QuiverReductionTests

end
