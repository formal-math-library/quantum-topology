/-
Constant phases on the Coulomb slice of the Seiberg-Witten equations.
-/
import Canon.Lemmas.SeibergWitten.Four.Slice.Monopole
import Canon.Lemmas.SpectralFlow.RegularScale.Rotation

/-!
# Constant phases on the slice

A number `c` of modulus one multiplies both spinors of a section.  It commutes with the linearised
equations and fixes the constant term, so it keeps the zeros and their regularity.  On the
unknowns it is the rotation by the operator `(φ, a) ↦ (iφ, 0)`, which is bounded in every order
and vanishes exactly on the points with zero spinor.

## Main definitions and results

* `Manifold.SpincStructureFour.phase`, `phaseGenerator`: the phases and their generator.
* `Manifold.SpincStructureFour.DeterminantConnection.phaseOperator`: the generator in order `m + 1`.
* `DeterminantConnection.eqMap_rotatePhase`: rotations keep the zeros.
* `DeterminantConnection.isRegularAt_phase_iff`: phases keep regularity.
-/

open Module Set Filter Matrix MeasureTheory UniformSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace Matrix ComplexConjugate

noncomputable section

namespace Manifold.SpincStructureFour

private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ E4 (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o}

/-- The two-form of two spinors does not see a common phase. -/
theorem spinorTwoForm_smul_smul {i : S.Index} {x : M} {c : ℂ} (hc : ‖c‖ = 1) (φ ψ : Fin 2 → ℂ) :
    S.spinorTwoForm i x (c • φ) (c • ψ) = S.spinorTwoForm i x φ ψ := by
  have h : c * conj c = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    simp
  rw [spinorTwoForm_apply, spinorTwoForm_apply, star_smul, smul_vecMulVec, vecMulVec_smul,
    smul_smul c, Complex.star_def, h, one_smul]

variable (S)

/-- The generator of the phases: the positive spinor times `i`, all other parts zero. -/
def phaseGenerator : S.sliceCharts.sections →ₗ[ℝ] S.sliceCharts.sections where
  toFun p := S.slicePoint (Complex.I • S.sliceSpinor p) (isSmoothForm_zero (k := 1))
  map_add' p q := Subtype.ext <| funext fun x => by
    simp [slicePoint, DiracSystem.SectionCharts.pairSection]
  map_smul' r p := Subtype.ext <| funext fun x => by
    simp [slicePoint, DiracSystem.SectionCharts.pairSection, Prod.ext_iff]
    exact (smul_comm r Complex.I _).symm

/-- The phase `c` on both spinors of a section. -/
def phase (c : ℂ) : S.sliceCharts.sections →ₗ[ℝ] S.sliceCharts.sections where
  toFun p := ⟨fun x => (((c • (p.1 x).1.1, (p.1 x).1.2), (c • (p.1 x).2.1, (p.1 x).2.2)) :
      S.SliceFibre x),
    (S.domainCharts.pairSection S.codomainCharts
      (S.plusCharts.pairSection S.oneFormCharts
        (⟨_, (S.mem_plusCharts_sections_iff _).2 (c • S.sliceSpinor p).2⟩,
          S.plusCharts.sndSection S.oneFormCharts
            (S.domainCharts.fstSection S.codomainCharts p)),
        S.minusCharts.pairSection S.selfDualCharts
        (⟨_, (S.mem_minusCharts_sections_iff _).2 (S.minusSections.smul_mem c
          ((S.mem_minusCharts_sections_iff fun x => (p.1 (Refined.toBase.symm x)).2.1).1
            (S.minusCharts.fstSection S.selfDualCharts
              (S.domainCharts.sndSection S.codomainCharts p)).2))⟩,
          S.minusCharts.sndSection S.selfDualCharts
            (S.domainCharts.sndSection S.codomainCharts p)))).2⟩
  map_add' p q := Subtype.ext <| funext fun x => by simp
  map_smul' r p := Subtype.ext <| funext fun x => by simp [smul_comm r c]

variable {S}

/-- The value of the generator at a point. -/
theorem phaseGenerator_apply (p : S.sliceCharts.sections) (x : S.Cover) :
    (S.phaseGenerator p).1 x = (((Complex.I • (p.1 x).1.1, 0), 0) : S.SliceFibre x) :=
  rfl

/-- The value of a phase at a point. -/
theorem phase_apply (c : ℂ) (p : S.sliceCharts.sections) (x : S.Cover) :
    (S.phase c p).1 x =
      (((c • (p.1 x).1.1, (p.1 x).1.2), (c • (p.1 x).2.1, (p.1 x).2.2)) : S.SliceFibre x) :=
  rfl

/-- Phases multiply. -/
theorem phase_phase (c d : ℂ) (p : S.sliceCharts.sections) :
    S.phase c (S.phase d p) = S.phase (c * d) p :=
  Subtype.ext <| funext fun x => by simp [phase_apply, mul_smul]

/-- The phase one is the identity. -/
theorem phase_one (p : S.sliceCharts.sections) : S.phase 1 p = p :=
  Subtype.ext <| funext fun x => by simp [phase_apply]

/-- Phases keep the unknowns. -/
theorem fstGrading_phase (c : ℂ) (p : S.sliceCharts.sections) :
    S.phase c (S.domainCharts.fstGrading S.codomainCharts p) =
      S.domainCharts.fstGrading S.codomainCharts (S.phase c p) :=
  Subtype.ext <| funext fun x => by
    simp [phase_apply, DiracSystem.SectionCharts.fstGrading,
      DiracSystem.SectionCharts.pairSection, DiracSystem.SectionCharts.fstSection, Prod.ext_iff]

/-- A phase on a point of the slice. -/
theorem phase_slicePoint (c : ℂ) (φ : S.plusSections)
    {a : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ} (ha : IsSmoothForm (𝓡 4) a) :
    S.phase c (S.slicePoint φ ha) = S.slicePoint (c • φ) ha :=
  Subtype.ext <| funext fun x => by
    simp [phase_apply, slicePoint, DiracSystem.SectionCharts.pairSection, Prod.ext_iff]

/-- The generator cubed is its negative. -/
theorem phaseGenerator_cube (p : S.sliceCharts.sections) :
    S.phaseGenerator (S.phaseGenerator (S.phaseGenerator p)) = -S.phaseGenerator p :=
  Subtype.ext <| funext fun x => by simp [phaseGenerator_apply, smul_smul]

/-- The generator takes values in the unknowns. -/
theorem fstGrading_phaseGenerator (p : S.sliceCharts.sections) :
    S.domainCharts.fstGrading S.codomainCharts (S.phaseGenerator p) = S.phaseGenerator p :=
  rfl

/-- The generator kills exactly the sections with zero positive spinor. -/
theorem phaseGenerator_eq_zero_iff {p : S.sliceCharts.sections} :
    S.phaseGenerator p = 0 ↔ S.sliceSpinor p = 0 := by
  refine ⟨fun h => ?_, fun h => Subtype.ext <| funext fun x => ?_⟩
  · have h' := congrArg S.sliceSpinor h
    rw [map_zero, show S.sliceSpinor (S.phaseGenerator p) = Complex.I • S.sliceSpinor p from rfl]
      at h'
    exact (smul_eq_zero.1 h').resolve_left Complex.I_ne_zero
  · have hx : (p.1 x).1.1 = 0 := congrArg (fun φ : S.plusSections => φ.1 x.base) h
    simp [phaseGenerator_apply, hx, Prod.ext_iff]

/-- On the unknowns the phases are the rotations by the generator. -/
theorem rotatePhase_phaseGenerator (c : ℂ) {p : S.sliceCharts.sections}
    (hp : S.domainCharts.fstGrading S.codomainCharts p = p) :
    p + c.im • S.phaseGenerator p + (1 - c.re) • S.phaseGenerator (S.phaseGenerator p) =
      S.phase c p := by
  refine Subtype.ext <| funext fun x => ?_
  have h2 : (p.1 x).2 = 0 := (congrArg (fun r : S.sliceCharts.sections => (r.1 x).2) hp).symm
  simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply,
    phaseGenerator_apply, phase_apply, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_zero, add_zero, h2, Prod.fst_zero, Prod.snd_zero, and_true, and_self]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  conv_rhs => rw [← Complex.re_add_im c]
  push_cast
  linear_combination (1 - (c.re : ℂ)) * (p.1 x).1.1 i * Complex.I_mul_I

namespace DeterminantConnection

variable [T2Space M] [CompactSpace M] (A : DeterminantConnection S)

/-- The generator is bounded in every order. -/
theorem isScaleBounded_phaseGenerator (m : ℕ) :
    A.solvable_sliceOperator.IsScaleBounded (m + 1) (m + 1) S.phaseGenerator :=
  S.sliceCharts.isScaleBounded_of_fibrewise volume A.isDirac_sliceOperator S.phaseGenerator
    (fun x => ({ toFun := fun v => ((Complex.I • v.1.1, 0), 0)
                 map_add' := fun v w => by simp
                 map_smul' := fun r v => by simp [smul_comm r Complex.I] } :
      S.SliceFibre x →ₗ[ℝ] S.SliceFibre x))
    (fun _ _ => rfl) (m + 1)

omit [T2Space M] [CompactSpace M] in
/-- The quadratic term commutes with a phase of modulus one. -/
theorem sliceQuad_phase {c : ℂ} (hc : ‖c‖ = 1) (p q : S.sliceCharts.sections) :
    A.sliceQuad (S.phase c p) (S.phase c q) = S.phase c (A.sliceQuad p q) :=
  Subtype.ext <| funext fun x => by
    simp [sliceQuad_apply, phase_apply, quadAt, mulVec_smul, smul_comm c,
      spinorTwoForm_smul_smul hc]

/-- The operator commutes with phases on the unknowns. -/
theorem sliceOperator_phase (c : ℂ) {v : S.sliceCharts.sections}
    (hv : S.domainCharts.fstGrading S.codomainCharts v = v) :
    A.sliceOperator (S.phase c v) = S.phase c (A.sliceOperator v) := by
  rw [eq_slicePoint_of_fstGrading hv, phase_slicePoint]
  refine Subtype.ext <| funext fun x => ?_
  simp [phase_apply, sliceOperator_slicePoint]

variable {ξ : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ} (hξ : IsSmoothForm (𝓡 4) ξ)
  (hsd : IsSelfDual g o ξ)

/-- The constant term is fixed by phases. -/
theorem phase_src (c : ℂ) :
    S.phase c (A.sliceEquation hξ hsd).src = (A.sliceEquation hξ hsd).src :=
  Subtype.ext <| funext fun x => by
    simp [phase_apply, sliceEquation, SpectralFlow.SolvableOperator.gradedEquation, sliceValue,
      DiracSystem.SectionCharts.pairSection, Prod.ext_iff]

/-- The idempotent of the unknowns keeps the values of the generator. -/
theorem sliceEquation_P_phaseGenerator (p : S.sliceCharts.sections) :
    (A.sliceEquation hξ hsd).P (S.phaseGenerator p) = S.phaseGenerator p :=
  rfl

/-- Phases commute with the linearised equations on the unknowns. -/
theorem linearised_phase {c : ℂ} (hc : ‖c‖ = 1) (p : S.sliceCharts.sections)
    {v : S.sliceCharts.sections} (hv : S.domainCharts.fstGrading S.codomainCharts v = v) :
    (A.sliceEquation hξ hsd).linearised (S.phase c p) (S.phase c v) =
      S.phase c ((A.sliceEquation hξ hsd).linearised p v) := by
  have hB : (A.sliceEquation hξ hsd).B = A.sliceQuad := rfl
  simp only [SpectralFlow.SemilinearEquation.linearised_apply, hB, map_add,
    A.sliceOperator_phase c hv, A.sliceQuad_phase hc]

/-- **Phases keep regularity.** -/
theorem isRegularAt_phase_iff {c : ℂ} (hc : ‖c‖ = 1) (p : S.sliceCharts.sections) :
    (A.sliceEquation hξ hsd).IsRegularAt (S.phase c p) ↔
      (A.sliceEquation hξ hsd).IsRegularAt p := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  let L : S.sliceCharts.sections ≃ₗ[ℝ] S.sliceCharts.sections :=
    LinearEquiv.ofLinearMap (S.phase c) (S.phase c⁻¹)
      (LinearMap.ext fun q => by
        rw [LinearMap.comp_apply, phase_phase, mul_inv_cancel₀ hc0, phase_one]; rfl)
      (LinearMap.ext fun q => by
        rw [LinearMap.comp_apply, phase_phase, inv_mul_cancel₀ hc0, phase_one]; rfl)
  exact (A.sliceEquation hξ hsd).isRegularAt_iff_of_equiv L (S.phase c) L.injective
    (fun v => fstGrading_phase c v) fun v hv => A.linearised_phase hξ hsd hc p hv

/-- **The generator of the phases on the unknowns of order `m + 1`.** -/
def phaseOperator (m : ℕ) :
    (A.sliceEquation hξ hsd).dom m →L[ℝ] (A.sliceEquation hξ hsd).dom m :=
  (A.sliceEquation hξ hsd).domMap (A.isScaleBounded_phaseGenerator m)
    (A.sliceEquation_P_phaseGenerator hξ hsd)

/-- The operator kills a smooth point exactly if its spinor is zero. -/
theorem phaseOperator_eq_zero_iff {m : ℕ} {p : S.sliceCharts.sections}
    {x : (A.sliceEquation hξ hsd).dom m}
    (hx : A.solvable_sliceOperator.embed (m + 1) p = x.1) :
    A.phaseOperator hξ hsd m x = 0 ↔ S.sliceSpinor p = 0 :=
  ((A.sliceEquation hξ hsd).domMap_eq_zero_iff (A.isScaleBounded_phaseGenerator m)
    (A.sliceEquation_P_phaseGenerator hξ hsd) hx).trans phaseGenerator_eq_zero_iff

/-- A phase of a solution moved by the generator is one. -/
theorem phase_solution {c : ℂ} (hc : ‖c‖ = 1) {p : S.sliceCharts.sections}
    (hp : S.domainCharts.fstGrading S.codomainCharts p = p)
    (hp0 : A.sliceOperator p + (A.sliceEquation hξ hsd).B p p + (A.sliceEquation hξ hsd).src = 0)
    (hne : S.phaseGenerator p ≠ 0) :
    S.phaseGenerator (S.phase c p) ≠ 0 ∧ A.sliceOperator (S.phase c p) +
      (A.sliceEquation hξ hsd).B (S.phase c p) (S.phase c p) +
      (A.sliceEquation hξ hsd).src = 0 := by
  have hB : (A.sliceEquation hξ hsd).B = A.sliceQuad := rfl
  refine ⟨fun h => hne (phaseGenerator_eq_zero_iff.2 ?_), ?_⟩
  · have h' : c • S.sliceSpinor p = 0 := phaseGenerator_eq_zero_iff.1 h
    exact (smul_eq_zero.1 h').resolve_left (by rintro rfl; simp at hc)
  · have h := congrArg (S.phase c) hp0
    simp only [hB, map_add, map_zero, A.phase_src hξ hsd c, ← A.sliceOperator_phase c hp,
      ← A.sliceQuad_phase hc] at h ⊢
    exact h

/-- **Rotations keep the zeros**, and those moved stay moved. -/
theorem eqMap_rotatePhase {m : ℕ} (hm : 3 ≤ m) (x : (A.sliceEquation hξ hsd).dom m)
    (hx : A.phaseOperator hξ hsd m x ≠ 0) (hx0 : (A.sliceEquation hξ hsd).eqMap hm x = 0)
    (c : ℂ) (hc : ‖c‖ = 1) :
    A.phaseOperator hξ hsd m
        (ParametrisedTransversality.rotatePhase (A.phaseOperator hξ hsd m) c x) ≠ 0 ∧
      (A.sliceEquation hξ hsd).eqMap hm
        (ParametrisedTransversality.rotatePhase (A.phaseOperator hξ hsd m) c x) = 0 :=
  (A.sliceEquation hξ hsd).eqMap_rotatePhase_domMap (A.isScaleBounded_phaseGenerator m)
    (A.sliceEquation_P_phaseGenerator hξ hsd) hm (c := c)
    (fun p hp hp0 hne => by
      have hp' : S.domainCharts.fstGrading S.codomainCharts p = p := hp
      simp only [rotatePhase_phaseGenerator c hp']
      have h := A.phase_solution hξ hsd hc hp' (p := p)
      exact h hp0 hne) hx hx0

end DeterminantConnection

end Manifold.SpincStructureFour
