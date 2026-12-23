/-
Mapping classes that act trivially on the moduli space lie in the kernels of the quantum
representations.
-/
import Canon.Lemmas.QuantisationTheory.ClosedSurfaceKernel

/-!
# One inclusion of asymptotic faithfulness

If an automorphism induced by a mapping class fixes every point of the moduli space, the identity
of the line bundle is a lift of it, so the quantum representation moves a flat section `S` to
`h ↦ S (h ∘ α)`.  When the automorphism also fixes the points of Teichmüller space, this is
proportional to `S`, and the mapping class is in the kernel at every level.

## Main results

* `LowDimensionalTopology.SUn.idLift`: the identity as a lift of such an automorphism.
* `LowDimensionalTopology.SUn.mem_ker_of_fixes`: such a class is in the kernel.
* `LowDimensionalTopology.SUn.moduliKernel_subset_iInter`: the inclusion of the moduli kernel, from the
  triviality on Teichmüller space.
-/

noncomputable section

open FlatConnection FurtherNotions.ClosedSurface QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups

namespace LowDimensionalTopology.SUn

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)

/-- The identity of the bundle lifts an automorphism that fixes every point of the moduli
space. -/
def idLift {α : SurfaceGroupExtension.centreAut g}
    (hα : ∀ x : SpecialUnitaryModuli g n d, α • x = x) :
    Q.BundleLift fun m m' => m' = α • m where
  toHomeomorph := Homeomorph.refl _
  map_smul _ _ := rfl
  rel_proj p := (hα _).symm
  restrict := Equiv.refl _
  restrict_apply _ := rfl
  contMDiff_restrict := contMDiff_id
  contMDiff_restrict_symm := contMDiff_id
  map_θ p v := by
    rw [Equiv.coe_refl, mfderiv_id]
    rfl

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {Sg : Surface.ClosedOriented S g} {p : S} {q : ({p}ᶜ : Set S)}
  {μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g} {hg : 2 ≤ g} {hn : 1 ≤ n}
  {hμ : MarkingPreservesOrientation Sg.orientation μ}

/-- A class inducing an automorphism that fixes the moduli space and the points of Teichmüller
space acts trivially on the flat sections of every level. -/
theorem mem_ker_of_fixes {k : ℕ+}
    {u : (SurfaceGroupExtension g →* SL(2, ℝ)) →
      (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)}
    {hu : Q.IsProjectiveHitchinConnection k u}
    {ρ : Surface.Mod Sg.orientation ({p} : Set S) →*
      Equiv.Perm (Q.FlatProjectiveSection k u hu)}
    (hρ : Q.IsQuantumRepresentation k u Sg μ hg hn hμ hu ρ)
    {φ : Surface.Mod Sg.orientation ({p} : Set S)} {α : SurfaceGroupExtension.centreAut g}
    (hφ : Surface.Mod.InducesExtensionAut Sg μ φ α)
    (hM : ∀ x : SpecialUnitaryModuli g n d, α • x = x)
    (hT : ∀ h : SurfaceGroupExtension g →* SL(2, ℝ), IsTeichmullerPoint h →
      SameMarkedStructure h (h.comp α.1.toMonoidHom)) :
    φ ∈ ρ.ker := by
  rw [MonoidHom.mem_ker]
  ext x
  obtain ⟨T, rfl⟩ := Quotient.exists_rep x
  obtain ⟨h', e⟩ := (isQuantumRepresentation_singleton_iff.1 hρ).2.2.1 φ α hφ (idLift Q hM) T
  refine e.trans (Quotient.sound fun h hh => ?_)
  obtain ⟨a, ha⟩ := T.2.2.1 h (h.comp α.1.toMonoidHom) hh (hT h hh).2.1 (hT h hh)
  have ha0 : a ≠ 0 := fun h0 => (T.2.1 _ (hT h hh).2.1).2 (by rw [ha, h0, zero_smul])
  refine ⟨a⁻¹, ?_⟩
  show T.1 h = a⁻¹ • Q.translate α (idLift Q hM) T.1 h
  have hmove : Q.translate α (idLift Q hM) T.1 h = T.1 (h.comp α.1.toMonoidHom) := rfl
  rw [hmove, ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]

/-- The classes that act trivially on the moduli space are in the kernel of every level, once
every automorphism fixing the moduli space fixes the points of Teichmüller space. -/
theorem moduliKernel_subset_iInter
    (hK : ∀ α : SurfaceGroupExtension.centreAut g, (∀ x : SpecialUnitaryModuli g n d, α • x = x) →
      ∀ h : SurfaceGroupExtension g →* SL(2, ℝ), IsTeichmullerPoint h →
        SameMarkedStructure h (h.comp α.1.toMonoidHom))
    (u : ℕ+ → (SurfaceGroupExtension g →* SL(2, ℝ)) →
      (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ))
    (hu : ∀ k, Q.IsProjectiveHitchinConnection k (u k))
    (ρ : ∀ k, Surface.Mod Sg.orientation ({p} : Set S) →*
      Equiv.Perm (Q.FlatProjectiveSection k (u k) (hu k)))
    (hρ : ∀ k, Q.IsQuantumRepresentation k (u k) Sg μ hg hn hμ (hu k) (ρ k)) :
    moduliKernel Sg μ n d ⊆
      ⋂ k, {φ₀ : Surface.Mod Sg.orientation (∅ : Set S) |
        ∃ φ ∈ (ρ k).ker, ForgetsTo φ φ₀} := by
  intro φ₀ hφ₀
  obtain ⟨φ, hf, α, hα, hM⟩ := hφ₀
  exact Set.mem_iInter.2 fun k => ⟨φ, mem_ker_of_fixes Q (hρ k) hα hM (hK α hM), hf⟩

end LowDimensionalTopology.SUn

end
