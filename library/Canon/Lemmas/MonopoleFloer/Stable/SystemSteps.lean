/-
The flow along the lines between the monopoles of an isolated system.
-/
import Canon.Lemmas.MonopoleFloer.Stable.SystemLines
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The flow along lines near an isolated system

The flow between the pairs below two triples depends only on the orbits of the triples.  It is
positive along the lines near an isolated system which move.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.flow_belowTriple_eq`: the flow between orbits.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsIsolatedSystem.exists_forall_isStep_lt`: **it is
  positive**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open SeibergWitten (direction)
open SpectralFlow (SolvableOperator)
open SemilinearFlow (IsCircleAction OrbitSpace)
open BrokenLines (IsStep)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.orientedFrame.isFrame D.field)}
  {hT : SolvableOperator (freeOperator (he := D.orientedFrame.isFrame) hn)} {ι : Type}
  {b : HilbertBasis ι ℝ (Completion (FrameFields D.orientedFrame.isFrame SpinorPair))}
  {lam : ι → ℝ} {J : Completion (FrameFields D.orientedFrame.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields D.orientedFrame.isFrame SpinorPair)} {hJ : IsCircleAction b lam J}

/-- The pair below a triple is smooth. -/
theorem isSmoothField_belowTriple (z : FrameFields D.orientedFrame.isFrame SpinorPair) :
    IsSmoothField (belowTriple D.frame (extendedSection.symm ⇑z)).2 :=
  isSmoothField_blowDown (isSmoothField_pairPoint (isSmoothExtended_symm z.contMDiff).2)

/-- **The flow between the pairs below two triples** depends only on their orbits. -/
theorem flow_belowTriple_eq (hR : ∀ v : FrameFields D.orientedFrame.isFrame SpinorPair,
      ∃ w : FrameFields D.orientedFrame.isFrame SpinorPair,
        ⇑w = extendedSection (0, orbitDirection D.orientedFrame.isFrame D.field
          (extendedSection.symm ⇑v).2 1) ∧ ∀ n, J (hT.embed n v) = hT.embed n w)
    {z₁ z₂ y₁ y₂ : FrameFields D.orientedFrame.isFrame SpinorPair}
    (h₁ : Inseparable (orbitPoint hJ hT z₁) (orbitPoint hJ hT y₁))
    (h₂ : Inseparable (orbitPoint hJ hT z₂) (orbitPoint hJ hT y₂)) :
    D.flow (belowTriple D.frame (extendedSection.symm ⇑z₁)).2
        (belowTriple D.frame (extendedSection.symm ⇑z₂)).2 =
      D.flow (belowTriple D.frame (extendedSection.symm ⇑y₁)).2
        (belowTriple D.frame (extendedSection.symm ⇑y₂)).2 := by
  have key {z y : FrameFields D.orientedFrame.isFrame SpinorPair}
      (h : Inseparable (orbitPoint hJ hT z) (orbitPoint hJ hT y)) : ∃ θ : ℝ,
        (belowTriple D.frame (extendedSection.symm ⇑z)).2 = gaugeField D.isLocalFrameOn D.field
          (fun _ => Complex.exp (θ * Complex.I))
            (belowTriple D.frame (extendedSection.symm ⇑y)).2 := by
    obtain ⟨θ, hθ⟩ := SemilinearFlow.exists_eq_rotate (Metric.inseparable_iff.1 h)
    obtain rfl := hT.embed_injective 2 (hθ.trans (rotate_embed D.field_ne_zero hR 2 θ y))
    refine ⟨θ, ?_⟩
    rw [coe_turnFields, LinearEquiv.symm_apply_apply]
    exact (congrArg BlownUp.blowDown (pairPoint_turn (he := D.isLocalFrameOn) D.field_ne_zero
      (Complex.norm_exp_ofReal_mul_I θ) _)).trans (blowDown_gauge _ _)
  obtain ⟨θ₁, h₁⟩ := key h₁
  obtain ⟨θ₂, h₂⟩ := key h₂
  rw [h₁, h₂]
  exact flow_gaugeField_exp_gaugeField_exp (isSmoothField_belowTriple y₁) (f := fun _ => θ₁)
    contMDiff_const (isSmoothField_belowTriple y₂) (g := fun _ => θ₂) contMDiff_const

/-- **The flow is positive** along the lines near an isolated system which move. -/
theorem IsIsolatedSystem.exists_forall_isStep_lt {G : Type*} {A : ℝ}
    {x : G → MonopoleFloer.Field D.Slice} (h : D.IsIsolatedSystem A x)
    {a : G → MonopoleFloer.CriticalClass D.isLocalFrameOn D.field D.perturbation}
    (ha : ∀ m, (a m).IsRepresentedBy D.isLocalFrameOn D.field D.perturbation
      (blowUp D.frame (x m)))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : TameFamily D.orientedFrame.isFrame D.field E}
    {N : ℕ → E → Completion (FrameFields D.orientedFrame.isFrame SpinorPair) →
      Completion (FrameFields D.orientedFrame.isFrame SpinorPair)}
    (hF : IsCoulombFlow hT b lam J 1 (fun ε => D.perturbation + Q.map ε) N) {ρ₀ : ℝ}
    (hρ₀ : ∀ y, IsStationary D.isLocalFrameOn D.field D.perturbation y → ∀ m,
      IsNearPair D.isLocalFrameOn D.field 0 ρ₀ y (x m) →
        ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g y = x m) {ρ : ℝ}
    (hρ : ρ < ρ₀)
    (hM : IsMorse D.isLocalFrameOn D.field D.perturbation (nearPairs D.isLocalFrameOn D.field x ρ))
    (M L : ℝ) : ∃ d : OrbitSpace hJ → ℤ,
      (∀ z, d (orbitPoint hJ hT z) =
        D.flow 0 (belowTriple D.frame (extendedSection.symm ⇑z)).2) ∧
      ∀ p p', IsStep (classOrbits hT hJ (range a))
        ((fun v t => orbitPoint hJ hT (v t)) '' D.systemLines x ρ A M L) p p' → d p < d p' := by
  have hinj : Function.Injective (orbitPoint hJ hT) := fun z z' h =>
    hT.embed_injective 2 (congrArg OrbitSpace.point h)
  have hd (z) := Function.leftInverse_invFun hinj z
  refine ⟨fun p => D.flow 0 (belowTriple D.frame (extendedSection.symm
    ⇑(Function.invFun (orbitPoint hJ hT) p))).2, fun z => by simp only [hd], ?_⟩
  rintro _ _ ⟨⟨y, -, rfl⟩, ⟨y', -, rfl⟩, _, ⟨v, hv, rfl⟩, hr, t, ht⟩
  by_contra hG
  obtain ⟨γ, θ, m, m', g, g', z, z', -, -, -, -, -, -, -, -, -, -, h1, h2, hl⟩ :=
    h.exists_isTrajectory ha hF hρ₀ hρ hM hv
  have h3 := flow_belowTriple_eq hF.exists_phase
    (tendsto_nhds_unique_inseparable hr.1 (tendsto_orbitPoint hJ (hl 2).1))
    (tendsto_nhds_unique_inseparable hr.2 (tendsto_orbitPoint hJ (hl 2).2))
  have h4 := flow_add (D := D) (x := 0) ⟨contMDiff_const, contMDiff_const⟩
    (isSmoothField_belowTriple y) (isSmoothField_belowTriple y')
  refine hG ?_
  simp only [hd]
  rcases h2 with h2 | h2
  · exact (ht (Metric.inseparable_iff.1 (tendsto_nhds_unique_inseparable
      (tendsto_const_nhds.congr fun s => congrArg (orbitPoint hJ hT) ((h2 t).trans (h2 s).symm))
      hr.1))).elim
  · omega

end FurtherProofs.MonopoleKnot.SliceDatum
