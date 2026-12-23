/-
The half turn in genus two acts trivially on the flat sections of the quantum SU(2)
representations in degree zero.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Marking.Automorphism
import Canon.Lemmas.FurtherTheory.Faithful.Marking.Intertwined
import Canon.Lemmas.FurtherTheory.Faithful.Marking.MappingClass
import Canon.Lemmas.QuantisationTheory.HyperellipticKernel.ModuliAction
import Canon.Lemmas.QuantisationTheory.HyperellipticKernel.RealMatrices
import Canon.Lemmas.QuantisationTheory.KernelInclusion
import Canon.Lemmas.Surface.DiffeoTransport
import Canon.Lemmas.Surface.SmoothClassification

/-!
# The half turn and the flat sections for `(g, n, d) = (2, 2, 0)`

At a point of Teichmüller space the automorphism that a diffeomorphism inverting a system induces
is conjugation by a real matrix: the four generators have the palindromic relation, and no common
eigenvector, as the surface group is not metabelian.  So the half turn fixes the points of
Teichmüller space and those of the moduli space, and with them the flat sections of every level.

## Main results

* `QuantisationTheory.HyperellipticKernel.sameMarkedStructure_comp_of_induces`: the action on
  Teichmüller space.
* `QuantisationTheory.HyperellipticKernel.exists_isHyperellipticInvolution_forall_mem_ker`: a
  hyperelliptic involution in the kernels of all levels.
-/

open Matrix FlatConnection FurtherNotions.ClosedSurface QuantumRep.SUn Surface Surface.Hyperelliptic
open scoped Manifold ContDiff MatrixGroups commutatorElement

noncomputable section

namespace QuantisationTheory.HyperellipticKernel

/-- Modulo the central generator the extension in genus two is not metabelian. -/
theorem exists_commutator_commutator_notMem_zpowers :
    ∃ x y z w : SurfaceGroupExtension 2,
      ⁅⁅x, y⁆, ⁅z, w⁆⁆ ∉ Subgroup.zpowers (SurfaceGroupExtension.centre 2) := by
  let s : Fin 2 × Fin 2 → Equiv.Perm (Fin 4) := fun x =>
    if x.2 = 0 then if x.1 = 0 then Equiv.swap 0 1 else Equiv.addRight 1 else 1
  let f : PresentedGroup {FreeGroup.mk (surfaceWord 2)} →* Equiv.Perm (Fin 4) :=
    PresentedGroup.toGroup (f := s) fun r hr => by
      rw [Set.mem_singleton_iff.1 hr, FurtherTheory.Faithful.Marking.lift_surfaceWord]
      simp [s]
  have hf : ∀ x, f (SurfaceGroupExtension.toSurfaceGroup 2 (PresentedGroup.of (some x))) = s x :=
    fun x => by simp [f, SurfaceGroupExtension.toSurfaceGroup]
  refine ⟨.of (some (0, 0)), .of (some (1, 0)), .of (some (0, 0)), .of (some (1, 0)) ^ 2,
    fun h => ?_⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h
  have e := congrArg (fun x => f (SurfaceGroupExtension.toSurfaceGroup 2 x)) hk
  simp only [map_zpow, FurtherTheory.Faithful.Marking.toSurfaceGroup_centre, map_one,
    _root_.one_zpow, map_commutatorElement, map_pow, hf] at e
  revert e
  simp only [s]
  decide

/-- The matrices of a point of Teichmüller space have no common eigenvector. -/
theorem not_range_le_lineStabilizer {h : SurfaceGroupExtension 2 →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {u : Fin 2 → ℝ} (hu : u ≠ 0) : ¬ h.range ≤ lineStabilizer u := by
  intro hle
  obtain ⟨x, y, z, w, hxy⟩ := exists_commutator_commutator_notMem_zpowers
  refine hxy (hh.2.1 ▸ ?_)
  have hmem : ∀ v, h v ∈ lineStabilizer u := fun v => hle ⟨v, rfl⟩
  rw [Subgroup.mem_comap, map_commutatorElement, map_commutatorElement, map_commutatorElement,
    commutator_commutator_eq_one hu (hmem x) (hmem y) (hmem z) (hmem w)]
  exact one_mem _

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- **The action on Teichmüller space.**  An automorphism induced over an inverted system fixes
every point of Teichmüller space. -/
theorem sameMarkedStructure_comp_of_induces {Sg : ClosedOriented S 2} {p : S}
    {q : ({p}ᶜ : Set S)} {μ : PuncturedExtension p q ≃* SurfaceGroupExtension 2}
    {f : diffeoGroup Sg.orientation ({p} : Set S)} {α : SurfaceGroupExtension.centreAut 2}
    (hα : Mod.InducesExtensionAut Sg μ (QuotientGroup.mk f) α)
    (hinv : InvertsSystemAt (f : S ≃ₜ S) q.1) {h : SurfaceGroupExtension 2 →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) : SameMarkedStructure h (h.comp α.1.toMonoidHom) := by
  obtain ⟨A, B, C, D, c, hrel, hcl, hK⟩ := exists_quadruple_of_induces hα hinv h hh.1
  obtain ⟨M, hdet, hM⟩ := (exists_mul_eq_inv_mul hrel).resolve_right fun ⟨u, hu, hle⟩ =>
    not_range_le_lineStabilizer hh hu (hcl ▸ (Subgroup.closure_le _).2 hle)
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.2 hdet
  let θ : SL(2, ℝ) →* SL(2, ℝ) := MonoidHom.mk'
    (fun X => ⟨M * X.1 * M⁻¹, by
      rw [det_conj ((isUnit_iff_isUnit_det M).2 hunit), X.2]⟩) fun X Y => Subtype.ext (by
        change M * (X.1 * Y.1) * M⁻¹ = M * X.1 * M⁻¹ * (M * Y.1 * M⁻¹)
        rw [mul_assoc (M * X.1), ← mul_assoc M⁻¹, ← mul_assoc M⁻¹, nonsing_inv_mul M hunit, one_mul]
        simp only [mul_assoc])
  have hθ : ∀ X ∈ ({A, B, C, D} : Set SL(2, ℝ)), θ X = X⁻¹ := fun X hX => Subtype.ext (by
    change M * X.1 * M⁻¹ = (X⁻¹).1
    rw [hM X hX, mul_assoc, mul_nonsing_inv M hunit, mul_one])
  refine LowDimensionalTopology.SUn.sameMarkedStructure_of_intertwines hh
    (FurtherTheory.Faithful.Marking.isTeichmullerPoint_comp hh α) (M := c.1 * M)
    (by rw [det_mul, c.2, one_mul]; exact hdet) fun x => ?_
  have e : h ((α : MulAut (SurfaceGroupExtension 2)) (PresentedGroup.of (some x))) * c =
      c * θ (h (PresentedGroup.of (some x))) := by
    rw [hK θ hθ, inv_mul_cancel_right]
  change (h ((α : MulAut (SurfaceGroupExtension 2)) (PresentedGroup.of (some x)))).1 *
    (c.1 * M) = c.1 * M * (h (PresentedGroup.of (some x))).1
  rw [← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, e, Matrix.SpecialLinearGroup.coe_mul]
  change c.1 * (M * (h (PresentedGroup.of (some x))).1 * M⁻¹) * M = _
  rw [mul_assoc, mul_assoc (M * _), nonsing_inv_mul M hunit, mul_one, mul_assoc]

/-- A closed oriented surface of genus two has a hyperelliptic diffeomorphism that inverts a system
at every point and whose class is not the identity: the half turn, carried over. -/
theorem exists_isHyperellipticDiffeo_invertsSystemAt (Sg : ClosedOriented S 2) :
    ∃ τ : diffeoGroup Sg.orientation (∅ : Set S), IsHyperellipticDiffeo Sg τ ∧
      (QuotientGroup.mk τ : Mod Sg.orientation (∅ : Set S)) ≠ 1 ∧
        ∀ x, InvertsSystemAt (τ : S ≃ₜ S) x := by
  have : PathConnectedSpace S := Sg.isOfType.pathConnectedSpace
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_standard_of_isOfType Sg.isOfType Sg.orientation
  refine ⟨⟨conjHomeo Φ.toHomeomorph (standardRot 2),
    conjHomeo_mem_diffeoGroup Φ hΦ (standardRot_mem_diffeoGroup 2)⟩, ⟨fun x => ?_, ?_⟩,
    fun h => ?_, fun x => ?_⟩
  · change Φ.symm (standardRot 2 (Φ (Φ.symm (standardRot 2 (Φ x))))) = x
    rw [Φ.apply_symm_apply, standardRot_standardRot, Φ.symm_apply_apply]
  · exact (ncard_fixedPoints_conjHomeo _ _).trans (ncard_fixedPoints_standardRot 2)
  · have h1 : SmoothIsotopicThrough (𝓡 2) (diffeoGroup Sg.orientation ∅)
        (conjHomeo Φ.toHomeomorph (standardRot 2)) 1 := (QuotientGroup.eq_one_iff _).1 h
    refine not_homotopic_standardRot one_le_two (homotopic_of_conjHomeo Φ.toHomeomorph (g := 1) ?_)
    rw [map_one]
    exact h1.homotopic
  · refine invertsSystemAt_of_semiconj Φ.toHomeomorph.symm (fun y => ?_)
      (PathConnectedSpace.somePath _ x) ((Path.refl basePoint).cast standardRot_basePoint rfl)
      invertsSystemAt_standardRot
    change Φ.symm (standardRot 2 (Φ (Φ.symm y))) = Φ.symm (standardRot 2 y)
    rw [Φ.apply_symm_apply]

/-- **A hyperelliptic involution in all kernels.**  For `(g, n, d) = (2, 2, 0)` some class over a
hyperelliptic involution other than the identity acts trivially at every level. -/
theorem exists_isHyperellipticInvolution_forall_mem_ker {Sg : ClosedOriented S 2} {p : S}
    {q : ({p}ᶜ : Set S)} {μ : PuncturedExtension p q ≃* SurfaceGroupExtension 2}
    {hμ : MarkingPreservesOrientation Sg.orientation μ} {Q : QuantumModuli 2 2 (0 : ZMod 2)}
    {hg : 2 ≤ 2} {hn : 1 ≤ 2}
    {u : ℕ+ → (SurfaceGroupExtension 2 →* SL(2, ℝ)) →
      (Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
        ({x : Q.Total // Q.proj x ∈ irreducibleModuli 2 2 (0 : ZMod 2)} → ℂ) →ₗ[ℂ]
        ({x : Q.Total // Q.proj x ∈ irreducibleModuli 2 2 (0 : ZMod 2)} → ℂ)}
    {hu : ∀ k, Q.IsProjectiveHitchinConnection k (u k)}
    {ρ : ∀ k, Mod Sg.orientation ({p} : Set S) →*
      Equiv.Perm (Q.FlatProjectiveSection k (u k) (hu k))}
    (hρ : ∀ k, Q.IsQuantumRepresentation k (u k) Sg μ hg hn hμ (hu k) (ρ k)) :
    ∃ (H : Mod Sg.orientation (∅ : Set S)) (φ : Mod Sg.orientation ({p} : Set S)),
      IsHyperellipticInvolution Sg H ∧ H ≠ 1 ∧ ForgetsTo φ H ∧
        ∀ k, φ ∈ (ρ k).ker := by
  have : PathConnectedSpace S := Sg.isOfType.pathConnectedSpace
  obtain ⟨τ, hτ, hne, hinv⟩ := exists_isHyperellipticDiffeo_invertsSystemAt Sg
  obtain ⟨φ, hφ⟩ := exists_forgetsTo Sg p (QuotientGroup.mk τ)
  obtain ⟨α, hα, -⟩ := (isQuantumRepresentation_singleton_iff.1 (hρ 1)).2.1 φ
  obtain ⟨f, f₀, hf, rfl, hfH⟩ := id hφ
  have hiso := Mod.mk_eq_mk_iff.1 hfH
  rw [hf] at hiso
  obtain ⟨K⟩ := hiso.homotopic
  have hinv' := invertsSystemAt_of_homotopy K (PathConnectedSpace.somePath _ q.1) (hinv _)
  exact ⟨_, _, ⟨τ, hτ, rfl⟩, hne, hφ, fun k => LowDimensionalTopology.SUn.mem_ker_of_fixes Q (hρ k) hα
    (smul_moduli_eq_self_of_induces hα hinv')
    fun _ hh => sameMarkedStructure_comp_of_induces hα hinv' hh⟩

end QuantisationTheory.HyperellipticKernel

end
