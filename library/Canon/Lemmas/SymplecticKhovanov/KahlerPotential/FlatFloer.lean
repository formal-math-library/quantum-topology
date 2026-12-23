/-
Lagrangian Floer cohomology for the potential of a Hermitian vector space.
-/
import Canon.Lemmas.Supplements.SymplecticKhovanov.GradedComplex
import Canon.Lemmas.FurtherNotions.KahlerFloer.SignedComplex
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.FlatGraded
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.FloerDegrees

/-!
# Floer cohomology for the flat potential

For the potential `‖y‖² / 4` of a Hermitian vector space the auxiliary data for Floer cohomology,
the degrees of the generators and the cohomology are those of the Hermitian metric.

## Main definition

* `KahlerPotential.FloerData.flatEquiv`

## Main results

* `KahlerPotential.isRegularPath_flat`
* `KahlerPotential.FloerData.hasDegree_flatEquiv`
* `KahlerPotential.FloerData.exists_complex_flat`
-/

open EmbeddedKahler HeegaardFloer Manifold Module Set
open scoped ContDiff

namespace KahlerPotential

/-- For the flat potential the regular paths of almost complex structures are the flat ones. -/
theorem isRegularPath_flat {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
    {L₀ L₁ : Set E} : KahlerPotential.IsRegularPath (fun y => ‖y‖ ^ 2 / 4) ι J L₀ L₁ ↔
      EmbeddedKahler.IsRegularPath ι J L₀ L₁ := by
  simp only [KahlerPotential.IsRegularPath, EmbeddedKahler.IsRegularPath,
    KahlerPotential.IsFloerPath, EmbeddedKahler.IsFloerPath, KahlerPotential.inducedForm,
    EmbeddedKahler.inducedForm, kahlerForm_flat]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {Φ : E → ℝ}
  {Y L L₀ L₁ : Set E} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {θ θ₀ θ₁ : E → ℝ}

/-- The compact graded Lagrangian submanifolds are the compact exact Lagrangian submanifolds for the
flat potential, with a grading. -/
theorem isGradedLagrangian_flat [FiniteDimensional ℂ E] {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E}
    (hι : IsKahlerEmbedding (d := d) ι) : IsGradedLagrangian (range ι) η L θ ∧ IsCompact L ↔
      KahlerPotential.IsCompactExactLagrangian (fun y => ‖y‖ ^ 2 / 4) (range ι) L ∧
        IsGrading η L θ := by
  refine ⟨fun ⟨h, hc⟩ => ⟨isCompactExactLagrangian_of_isGradedLagrangian hι h hc, h.2.2.2.2⟩,
    fun ⟨h, hθ⟩ => ?_⟩
  have h1 := isCompactExactLagrangian_flat.1 h
  obtain ⟨k, hk, hkL⟩ := h1.exists_primitive
  exact ⟨⟨h1.subset, h.isSubmanifold_of_isGrading hθ, h1.symplecticForm_eq_zero,
    ⟨univ, k, isOpen_univ, subset_univ L, hk.contDiffOn, hkL⟩, hθ⟩, h1.isCompact⟩

namespace FloerData

variable (hΦ : Φ = fun y => ‖y‖ ^ 2 / 4)
include hΦ

/-- **Floer data for the flat potential are the flat data**, with the same manifold, Hamiltonian,
gradings and structures. -/
def flatEquiv : KahlerPotential.FloerData Φ Y η L₀ θ₀ L₁ θ₁ ≃
    EmbeddedKahler.FloerData Y η L₀ θ₀ L₁ θ₁ where
  toFun D :=
    have := D.isCompactExactLagrangian_fst.isSymplecticSubmanifold.finiteDimensional
    have h {L : Set E} {θ : E → ℝ} (hL : KahlerPotential.IsCompactExactLagrangian Φ Y L)
        (hθ : IsGrading η L θ) : IsGradedLagrangian Y η L θ ∧ IsCompact L := by
      rw [hΦ, ← D.range_eq] at hL
      exact D.range_eq ▸ (isGradedLagrangian_flat D.isRegularPath.1.2.2.2).2 ⟨hL, hθ⟩
    { D with
      finiteDimensional := this
      isKahlerEmbedding := D.isRegularPath.1.2.2.2
      isGradedLagrangian_fst := (h D.isCompactExactLagrangian_fst D.isGrading_fst).1
      isGradedLagrangian_snd := (h D.isCompactExactLagrangian_snd D.isGrading_snd).1
      isCompact_fst := D.isCompactExactLagrangian_fst.isCompact
      isCompact_snd := D.isCompactExactLagrangian_snd.isCompact
      isHamiltonianFlow := isHamiltonianFlow_flat.1 (hΦ ▸ D.isHamiltonianFlow)
      isRegularPath := isRegularPath_flat.1 (hΦ ▸ D.isRegularPath) }
  invFun D :=
    have := D.finiteDimensional
    have h {L : Set E} {θ : E → ℝ} (hL : IsGradedLagrangian Y η L θ) (hc : IsCompact L) :
        KahlerPotential.IsCompactExactLagrangian Φ Y L ∧ IsGrading η L θ := by
      rw [← D.range_eq] at hL ⊢
      exact hΦ ▸ (isGradedLagrangian_flat D.isKahlerEmbedding).1 ⟨hL, hc⟩
    { D with
      isKahlerPotential := hΦ ▸ isKahlerPotential_flat
      isCompactExactLagrangian_fst := (h D.isGradedLagrangian_fst D.isCompact_fst).1
      isCompactExactLagrangian_snd := (h D.isGradedLagrangian_snd D.isCompact_snd).1
      isGrading_fst := (h D.isGradedLagrangian_fst D.isCompact_fst).2
      isGrading_snd := (h D.isGradedLagrangian_snd D.isCompact_snd).2
      isHamiltonianFlow := hΦ ▸ isHamiltonianFlow_flat.2 D.isHamiltonianFlow
      isRegularPath := hΦ ▸ isRegularPath_flat.2 D.isRegularPath }

variable (D : KahlerPotential.FloerData Φ Y η L₀ θ₀ L₁ θ₁)

/-- **For the flat potential the generators have the degrees of the flat data.** -/
theorem hasDegree_flatEquiv : (flatEquiv hΦ D).HasDegree = D.HasDegree := by
  funext x k
  refine propext ⟨fun ⟨y, hy, hx, n, e, α, he, h⟩ => ⟨y, hy, hx, n, e, α, he.linearIndependent, h⟩,
    fun h => ?_⟩
  obtain ⟨m, ⟨y, hy, hx, n, e, α, he, h'⟩, -⟩ :=
    FurtherNotions.KahlerFloer.existsUnique_hasDegree (flatEquiv hΦ D) x
  obtain rfl := (D.existsUnique_hasDegree x).unique h ⟨y, hy, hx, n, e, α, he.linearIndependent, h'⟩
  exact ⟨y, hy, hx, n, e, α, he, h'⟩

/-- For the flat potential the Floer cohomology is that of the flat data. -/
theorem nonempty_cohomology_flatEquiv (k : ℤ) :
    Nonempty ((flatEquiv hΦ D).cohomology k ≃ₗ[ZMod 2] D.cohomology k) := by
  have h : ∀ P : D.Generator → ℤ → Prop, D.HasDegree = P → Nonempty
      (gradedCohomology D.differential (fun i => Finsupp.supported _ _ {x | P x i}) k ≃ₗ[ZMod 2]
        D.cohomology k) := by
    rintro _ rfl
    exact ⟨LinearEquiv.refl _ _⟩
  exact h _ (hasDegree_flatEquiv hΦ D).symm

/-- **For the flat potential the cohomology over rings is that of the flat data:** if the signed
differential squares to zero, it makes the generators in their degrees a complex with this
cohomology. -/
theorem exists_complex_flat {R : Type} [CommRing R]
    (o : CoherentOrientation {(flatEquiv hΦ D).J} (flatEquiv hΦ D).firstSet
      (flatEquiv hΦ D).secondSet)
    (hd : D.differentialOver R o ∘ₗ D.differentialOver R o = 0) :
    ∃ (C : CochainComplex (ModuleCat.{0} R) ℤ)
      (e : ∀ i, C.X i ≃ₗ[R] Finsupp.supported R R {x | D.HasDegree x i}),
      (∀ i c, (e (i + 1) (C.d i (i + 1) c) : D.Generator →₀ R) = D.differentialOver R o (e i c)) ∧
        ∀ i, Nonempty (C.homology i ≃ₗ[R] (flatEquiv hΦ D).cohomologyOver R o i) := by
  obtain ⟨C, e, he⟩ := Supplements.exists_cochainComplex hd (D.map_differentialOver_le R o)
  refine ⟨C, e, he, fun i => ?_⟩
  have h := Supplements.nonempty_homology_equiv_gradedCohomology e he i
  rwa [← hasDegree_flatEquiv hΦ D] at h

end FloerData

end KahlerPotential
