/-
Invariance of the parity count along a path of Seiberg-Witten data.
-/
import Canon.Lemmas.Analysis.SymmetricFamilyCount.ParityInvariance
import Canon.Lemmas.SeibergWitten.Invariance.CompactResolvent
import Canon.Lemmas.SeibergWitten.Invariance.Equivariance
import Canon.Lemmas.SeibergWitten.Invariance.Path
import Canon.Lemmas.SeibergWitten.Invariance.Representatives

/-!
# The count along a path

The equations along a path off the wall, projected to the slice, are a phase family for any
lattice action by gauge transformations which reaches every gauge equivalent point of the slice.
So the sum of the parity signs of representatives is the same at both ends.

## Main results

* `SeibergWitten.PathData.isPhaseFamily_family`: the phase family.
* `SeibergWitten.PathData.sum_paritySign_eq`: the invariance.
-/

open MeasureTheory Set Module Quaternion Manifold Filter Manifold.SobolevEmbedding
  SymmetricFamilyCount AffineMap
open scoped Manifold ContDiff Topology RealInnerProductSpace ComplexConjugate

noncomputable section

namespace SeibergWitten

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} (P : PathData he u)
  {J : sliceTarget he →L[ℝ] sliceTarget he} {JD : coclosedSlice he →L[ℝ] coclosedSlice he}
  {G F : Type*} [Group G] [MulAction G (coclosedSlice he)] [MulAction G (sliceTarget he)]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {A : G → coclosedSlice he ≃L[ℝ] coclosedSlice he}
  {U : G → sliceTarget he ≃ₗᵢ[ℝ] sliceTarget he} {π : sliceTarget he →L[ℝ] F} {τ : G → F}
  (hE : finrank ℝ E = 3)
  (hJ : ∀ y, ⇑(J y : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
    fun x => phaseAt (direction he u x) ((y : Lp TripleSpace 2 (frameVolume e)) x))
  (hlift : ∀ f, sliceIncl he (JD f) = J (sliceIncl he f))
  (hL : IsLatticeAction (sliceIncl he) J U π τ)
  (hA : ∀ (g : G) (x : coclosedSlice he),
    HasFDerivAt (g • ·) (A g : coclosedSlice he →L[ℝ] coclosedSlice he) x)
  (hincl : ∀ (g : G) (w : coclosedSlice he), sliceIncl he (A g w) = U g (sliceIncl he w))
  (hgauge : ∀ g : G, ∃ γ : M → ℂ, IsGaugeTransformation he γ ∧
    (∀ x : coclosedSlice he, IsGaugeImage he u γ x.1 (g • x).1) ∧
    ∀ y, ⇑(U g y : Lp TripleSpace 2 (frameVolume e)) =ᵐ[frameVolume e]
      fun x => spinorRightMul (spinorSMul (direction he u x) (conj (γ x)) 1)
        ((y : Lp TripleSpace 2 (frameVolume e)) x))
  {k : ℕ} (hP : ∀ t, P.pert t ∈ restrictedPerturbations (P.isFrame t) (P.field t) k)

include hE hJ hlift hL hA hincl hgauge hP in
/-- **The family along a path off the wall is a phase family.** -/
theorem PathData.isPhaseFamily_family :
    IsPhaseFamily (sliceIncl he) J JD A U P.family univ := by
  have hn := completeSpace_coclosedSlice he
  exact {
    injective := injective_sliceIncl he
    skew := hL.skew
    cube := hL.cube
    lift := hlift
    hasFDerivAt_smul := hA
    incl_smul := hincl
    skew_smul := fun g x => by
      obtain ⟨γ, hγ, him, hU⟩ := hgauge g
      exact phase_sliceIncl_gauge hU hJ hγ (him x)
    phase := fun θ => by
      obtain ⟨g, hg⟩ := hL.phase θ
      exact ⟨g, fun x => injective_sliceIncl he (by
        rw [hL.incl_smul, hg, IsLatticeAction.incl_phaseRot hlift])⟩
    isOpen := isOpen_univ
    smul_mem := fun _ _ _ => mem_univ _
    contDiff := (P.contDiff_family.of_le (by simp)).contDiffOn
    equivariant := fun g z _ => by
      obtain ⟨γ, hγ, him, hU⟩ := hgauge g
      exact P.family_gauge hU hE hγ z.1 (him z.2)
    orthogonal := fun z _ => P.inner_family_phase hJ z
    symm := fun z _ => P.inner_spaceDeriv_symm hE z
    fredholm := fun z _ _ l hl =>
      bordered_bijective_of_injective (P.compactResolvent_spaceDeriv hE z) hl
    moved := fun z _ hz => P.phase_ne_zero hE hJ (hP z.1) hz }

include hE hJ hlift hL hA hincl hgauge hP in
/-- **The sum of the parity signs is the same at both ends of a path.** -/
theorem PathData.sum_paritySign_eq [FiniteDimensional ℝ F]
    (hu : ∀ x y : coclosedSlice he, GaugeEquivalent he u x.1 y.1 → ∃ g : G, g • x = y)
    (hfs : ∀ i j, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      fun p : ℝ × M => frameMatrix he (P.frame p.1) p.2 i j) {a b : ℝ} (hab : a < b)
    (hinj : ∀ z : ℝ × coclosedSlice he, P.family z = 0 → z.1 = a ∨ z.1 = b →
      ∀ (w : coclosedSlice he) (c : ℝ),
        spaceDeriv P.family z w + c • J (sliceIncl he z.2) = 0 →
        ⟪J (sliceIncl he z.2), sliceIncl he w⟫ = 0 → w = 0 ∧ c = 0)
    {Ra Rb : Finset (coclosedSlice he)} (hRa : ∀ r ∈ Ra, P.family (a, r) = 0)
    (hRb : ∀ r ∈ Rb, P.family (b, r) = 0)
    (hRa' : ∀ x, P.family (a, x) = 0 → ∃! r, r ∈ Ra ∧ GaugeEquivalent he u x.1 r.1)
    (hRb' : ∀ x, P.family (b, x) = 0 → ∃! r, r ∈ Rb ∧ GaugeEquivalent he u x.1 r.1) :
    ∑ r ∈ Ra, paritySign (sliceIncl he) J (spaceDeriv P.family) (a, 0) ((a, r), 0, 1) =
      ∑ r ∈ Rb, paritySign (sliceIncl he) J (spaceDeriv P.family) (a, 0) ((b, r), 0, 1) := by
  have hc := completeSpace_coclosedSlice he
  have hs := separableSpace_coclosedSlice he
  have h := P.isPhaseFamily_family hE hJ hlift hL hA hincl hgauge hP
  have horb : ∀ x y : coclosedSlice he, GaugeEquivalent he u x.1 y.1 ↔ ∃ g : G, g • x = y :=
    fun x y => ⟨hu x y, by
      rintro ⟨g, rfl⟩
      obtain ⟨γ, hγ, him, -⟩ := hgauge g
      exact ⟨γ, hγ, P.base_regular, him x⟩⟩
  obtain ⟨K, hK, hKz, hKc⟩ := P.exists_compactPiece hE hfs (isCompact_Icc (a := a) (b := b))
  refine h.sum_paritySign_eq hL (isCompactOperator_sliceIncl he) P.contDiff_family
    (P.compactResolvent_spaceDeriv hE) hab (x₀ := 0) (by simp) (fun g θ w hw => ?_) hK hKz
    (fun z ht hz => ?_) hinj hRa hRb (fun x hx => ?_) (fun x hx => ?_)
  · refine P.spaceDeriv_family_eq_of_phase_eq_zero hJ a ?_ hw
    simp [lineMap_apply_module, h.skew_smul]
  · obtain ⟨y, hy, hyK⟩ := hKc z ht hz
    obtain ⟨g, rfl⟩ := hu _ _ hy
    exact ⟨g, hyK⟩
  · simpa only [horb] using hRa' x hx
  · simpa only [horb] using hRb' x hx

end SeibergWitten
