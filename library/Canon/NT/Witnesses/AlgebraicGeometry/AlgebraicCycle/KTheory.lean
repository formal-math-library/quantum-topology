import Canon.AlgebraicGeometry.AlgebraicCycle.KTheory
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

universe u

open CategoryTheory

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.AlgebraicCycle.KTheory

open _root_.AlgebraicGeometry

/-- The grading of `ℚ[x₀, x₁]` by total degree. -/
abbrev grQ2 : ℕ → Submodule ℚ (MvPolynomial (Fin 2) ℚ) :=
  MvPolynomial.homogeneousSubmodule (Fin 2) ℚ

attribute [local instance] MvPolynomial.gradedAlgebra

theorem X_mem_grQ2_one (i : Fin 2) : MvPolynomial.X i ∈ grQ2 1 :=
  MvPolynomial.isHomogeneous_X ℚ i

/-- The projective line `ℙ¹_ℚ = Proj ℚ[x₀, x₁]`. -/
abbrev projectiveLineQ : Scheme.{0} := Proj grQ2

/-- The structure map `ℙ¹_ℚ ⟶ Spec ℚ`, through `Spec (ℚ[x₀, x₁]₀)`. -/
def projectiveLineToSpec : projectiveLineQ ⟶ Spec (.of ℚ) :=
  Proj.toSpecZero grQ2 ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ (grQ2 0)))

/-- The variables lie in the irrelevant ideal. -/
theorem X_mem_irrelevant (i : Fin 2) :
    MvPolynomial.X i ∈ (HomogeneousIdeal.irrelevant grQ2).toIdeal := by
  change MvPolynomial.X i ∈ HomogeneousIdeal.irrelevant grQ2
  rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
    DirectSum.decompose_of_mem_ne grQ2 (X_mem_grQ2_one i) one_ne_zero]

/-- The ring map `ℚ[x₀, x₁] ⟶ Γ(T, ⊤)`, `xᵢ ↦ vᵢ`, over `φ : ℚ ⟶ Γ(T, ⊤)`. -/
def evalPair {T : Scheme.{0}} (φ : ℚ →+* Γ(T, ⊤)) (v : Fin 2 → Γ(T, ⊤)) :
    MvPolynomial (Fin 2) ℚ →+* Γ(T, ⊤) :=
  MvPolynomial.eval₂Hom φ v

/-- A unimodular pair `(v₀, v₁)` maps the irrelevant ideal onto the unit ideal. -/
theorem map_irrelevant_evalPair {T : Scheme.{0}} (φ : ℚ →+* Γ(T, ⊤)) (v : Fin 2 → Γ(T, ⊤))
    (hv : Ideal.span (Set.range v) = ⊤) :
    (HomogeneousIdeal.irrelevant grQ2).toIdeal.map (evalPair φ v) = ⊤ := by
  rw [eq_top_iff, ← hv, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  have h := Ideal.mem_map_of_mem (evalPair φ v) (X_mem_irrelevant i)
  rwa [evalPair, MvPolynomial.eval₂Hom_X'] at h

/-- The morphism `T ⟶ ℙ¹_ℚ`, `t ↦ [v₀(t) : v₁(t)]`, classifying the trivial line spanned by a
unimodular pair of global sections. -/
def lineHom {T : Scheme.{0}} (φ : ℚ →+* Γ(T, ⊤)) (v : Fin 2 → Γ(T, ⊤))
    (hv : Ideal.span (Set.range v) = ⊤) : T ⟶ projectiveLineQ :=
  Proj.fromOfGlobalSections grQ2 (evalPair φ v) (map_irrelevant_evalPair φ v hv)

/-- `lineHom` pulls `x₀` back to `v₀`: the preimage of the chart `D₊(x₀)` is `D(v₀)`. -/
theorem lineHom_preimage_basicOpen {T : Scheme.{0}} (φ : ℚ →+* Γ(T, ⊤)) (v : Fin 2 → Γ(T, ⊤))
    (hv : Ideal.span (Set.range v) = ⊤) (i : Fin 2) :
    lineHom φ v hv ⁻¹ᵁ Proj.basicOpen grQ2 (MvPolynomial.X i) = T.basicOpen (v i) := by
  rw [lineHom, Proj.fromOfGlobalSections_preimage_basicOpen grQ2 _ _ one_pos (X_mem_grQ2_one i),
    evalPair, MvPolynomial.eval₂Hom_X']

end NT.Witnesses.AlgebraicGeometry.AlgebraicCycle.KTheory
