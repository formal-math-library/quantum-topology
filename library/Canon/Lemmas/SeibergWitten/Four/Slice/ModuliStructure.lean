/-
The smooth structure of the Seiberg-Witten moduli space from charts on the Coulomb slice.
-/
import Canon.Lemmas.SeibergWitten.Four.Gauge.Invariance
import Canon.Lemmas.SeibergWitten.Four.Slice.CoulombFamily
import Canon.Lemmas.SeibergWitten.Four.Slice.Monopole
import Canon.Lemmas.SeibergWitten.Four.Slice.Readings
import Canon.Lemmas.SeibergWitten.Four.Slice.Solutions
import Canon.Lemmas.SeibergWitten.Four.SmoothFamily.Composition

/-!
# From the slice to the smooth moduli structure

A manifold structure on the irreducible moduli space is the smooth moduli structure as soon as it
has local lifts to the Coulomb slice of a connection that are smooth into every order of the
scale, and maps with such lifts on open sets of Euclidean spaces are smooth: any smooth family
of configurations is gauge equivalent to a smooth family in Coulomb gauge.  In terms of the zeros
of the equations in order four it is enough that classes lift to smooth families of solutions and
that smooth families of zeros map smoothly.

## Main results

* `Manifold.SpincStructureFour.IsSmoothFamily.congr_agree`: families that agree on the frames.
* `Manifold.SpincStructureFour.isSmoothFamily_of_contMDiffOn_embed`: lifts to the slice.
* `Manifold.SpincStructureFour.isSmoothModuliStructure_of_slice`: the criterion.
* `Manifold.SpincStructureFour.isSmoothModuliStructure_of_toModuli`: in terms of the zeros in
  order four.
-/

open Bundle Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.SpincStructureFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o}

section Family

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ F H} {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
  {c c' : P → Configuration S} {W : Set P}

/-- A family that agrees on the frames with a smooth one is smooth. -/
theorem IsSmoothFamily.congr_agree (h : IsSmoothFamily J c W)
    (he : ∀ p ∈ W, Configuration.Agree (c p) (c' p)) : IsSmoothFamily J c' W :=
  ⟨fun i x₀ => (h.1 i x₀).congr fun z hz => ContinuousAlternatingMap.ext fun v => by
      simp only [formInChart_apply, (he z.1 hz.1).2 i _ hz.2.2],
    fun i => (h.2 i).congr fun z hz => by simp only [(he z.1 hz.1).1]⟩

/-- A family that is smooth near every parameter is smooth. -/
theorem IsSmoothFamily.of_locally
    (h : ∀ p ∈ W, ∃ U, IsOpen U ∧ p ∈ U ∧ IsSmoothFamily J c (W ∩ U)) :
    IsSmoothFamily J c W := by
  choose U hUo hpU hU using h
  exact ⟨fun i x₀ => contMDiffOn_of_locally_contMDiffOn fun z hz =>
      ⟨U z.1 hz.1 ×ˢ univ, (hUo z.1 hz.1).prod isOpen_univ, ⟨hpU z.1 hz.1, mem_univ _⟩,
        ((hU z.1 hz.1).1 i x₀).mono fun w hw => ⟨⟨hw.1.1, hw.2.1⟩, hw.1.2⟩⟩,
    fun i => contMDiffOn_of_locally_contMDiffOn fun z hz =>
      ⟨U z.1 hz.1 ×ˢ univ, (hUo z.1 hz.1).prod isOpen_univ, ⟨hpU z.1 hz.1, mem_univ _⟩,
        ((hU z.1 hz.1).2 i).mono fun w hw => ⟨⟨hw.1.1, hw.2.1⟩, hw.1.2⟩⟩⟩

end Family

variable {η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ}

/-- The class of a configuration is that of every gauge equivalent one. -/
theorem RepresentsClass.of_gaugeEquivalent {c c' : Configuration S}
    {q : S.irreducibleModuliSpace η} (h : S.RepresentsClass η c q)
    (he : Configuration.GaugeEquivalent c c') : S.RepresentsClass η c' q := by
  obtain ⟨hc, hq⟩ := h
  refine ⟨he.isMonopole hc, ?_⟩
  rw [← hq]
  exact Quot.sound he.symm

variable [T2Space M] [CompactSpace M]

/-- A family on a manifold of unknowns on the slice, smooth into every order, is a smooth family
of configurations. -/
theorem isSmoothFamily_of_contMDiffOn_embed (A : DeterminantConnection S) {n : ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    {W : Set N} (hW : IsOpen W) {σ : N → S.sliceCharts.sections}
    (hσP : ∀ w ∈ W, S.domainCharts.fstGrading S.codomainCharts (σ w) = σ w)
    (hσ : ∀ m, ContMDiffOn (𝓡 n)
      𝓘(ℝ, @UniformSpace.Completion S.sliceCharts.sections PseudoMetricSpace.toUniformSpace) ∞
      (fun w => A.solvable_sliceOperator.embed m (σ w)) W) :
    IsSmoothFamily (𝓡 n) (fun w => (⟨A.addForm (S.sliceForm (σ w))
      (S.isSmoothForm_sliceForm (σ w)), S.sliceSpinor (σ w)⟩ : Configuration S)) W := by
  refine IsSmoothFamily.of_locally fun p hp => ⟨(extChartAt (𝓡 n) p).source,
    isOpen_extChartAt_source p, mem_extChartAt_source p, ?_⟩
  let τ : EuclideanSpace ℝ (Fin n) → S.sliceCharts.sections :=
    fun z => σ ((extChartAt (𝓡 n) p).symm z)
  have hVo : IsOpen ((extChartAt (𝓡 n) p).target ∩ (extChartAt (𝓡 n) p).symm ⁻¹' W) :=
    (continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p) hW
  have hsm : ∀ m, ContDiffOn ℝ ∞ (fun z => A.solvable_sliceOperator.embed m
        (S.slicePoint (S.sliceSpinor (τ z)) (S.isSmoothForm_sliceForm (τ z))))
      ((extChartAt (𝓡 n) p).target ∩ (extChartAt (𝓡 n) p).symm ⁻¹' W) := fun m =>
    (contMDiffOn_iff_contDiffOn.1 ((hσ m).comp
      ((contMDiffOn_extChartAt_symm p).mono inter_subset_left) fun z hz => hz.2)).congr
      fun z hz => congrArg (A.solvable_sliceOperator.embed m)
        (eq_slicePoint_of_fstGrading (hσP _ hz.2)).symm
  have hF := (A.contDiffOn_embed_slicePoint_iff hVo fun z => S.isSmoothForm_sliceForm (τ z)).1 hsm
  refine (hF.comp_contMDiffOn (K := 𝓡 n) (f := extChartAt (𝓡 n) p)
    (contMDiffOn_extChartAt.mono fun w hw => ?_) fun w hw => ?_).congr fun w hw => ?_
  · exact (extChartAt_source (𝓡 n) p).subset hw.2
  · exact ⟨(extChartAt (𝓡 n) p).map_source hw.2,
      show (extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p w) ∈ W from
        ((extChartAt (𝓡 n) p).left_inv hw.2).symm ▸ hw.1⟩
  · have : τ (extChartAt (𝓡 n) p w) = σ w := congrArg σ ((extChartAt (𝓡 n) p).left_inv hw.2)
    simp only [this]

/-- **The smooth moduli structure from the slice.**  If a manifold structure on the irreducible
moduli space has local lifts to the slice of `A` smooth into every order, and a map into it is
smooth whenever it has such a lift with `d*b = 0`, it is the smooth moduli structure. -/
theorem isSmoothModuliStructure_of_slice (A : DeterminantConnection S) {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) (S.irreducibleModuliSpace η)]
    [IsManifold (𝓡 n) ∞ (S.irreducibleModuliSpace η)]
    (hlift : ∀ u : S.irreducibleModuliSpace η,
      ∃ (W : Set (S.irreducibleModuliSpace η))
        (σ : S.irreducibleModuliSpace η → S.sliceCharts.sections),
        IsOpen W ∧ u ∈ W ∧
        (∀ m, ContMDiffOn (𝓡 n)
          𝓘(ℝ, @UniformSpace.Completion S.sliceCharts.sections PseudoMetricSpace.toUniformSpace) ∞
          (fun w => A.solvable_sliceOperator.embed m (σ w)) W) ∧
        ∀ w ∈ W, S.domainCharts.fstGrading S.codomainCharts (σ w) = σ w ∧
          S.RepresentsClass η
            ⟨A.addForm (S.sliceForm (σ w)) (S.isSmoothForm_sliceForm (σ w)),
              S.sliceSpinor (σ w)⟩ w)
    (hfam : ∀ (k : ℕ) (V : Set (EuclideanSpace ℝ (Fin k)))
      (φ : EuclideanSpace ℝ (Fin k) → S.plusSections)
      (b : EuclideanSpace ℝ (Fin k) → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ)
      (hb : ∀ p, IsSmoothForm (𝓡 4) (b p))
      (f : EuclideanSpace ℝ (Fin k) → S.irreducibleModuliSpace η),
      IsOpen V → (∀ p, codifferentialOne g o (b p) = 0) →
      (∀ m, ContDiffOn ℝ ∞
        (fun p => A.solvable_sliceOperator.embed m (S.slicePoint (φ p) (hb p))) V) →
      (∀ p ∈ V, S.RepresentsClass η ⟨A.addForm (b p) (hb p), φ p⟩ (f p)) →
      ContMDiffOn (𝓡 k) (𝓡 n) ∞ f V) :
    S.IsSmoothModuliStructure η n := by
  refine ⟨inferInstance, fun u => ?_, fun k V c f hV hc hcf => ?_⟩
  · choose W σ hWo huW hσ hσq using hlift u
    exact ⟨W, _, hWo, huW,
      isSmoothFamily_of_contMDiffOn_embed A hWo (fun w hw => (hσq w hw).1) hσ,
      fun w hw => (hσq w hw).2⟩
  · choose v hv h1 b hsm hb using IsSmoothFamily.exists_gaugeTransform_coulomb hc hV A
    have hag : ∀ p, Configuration.Agree ((c p).gaugeTransform (v p) (hv p) (h1 p))
        ⟨A.addForm (b p) (hb p).1, ((c p).gaugeTransform (v p) (hv p) (h1 p)).spinor⟩ :=
      fun p => ⟨rfl, fun i x hx => ((hb p).2.2 i x hx).trans rfl⟩
    refine hfam k V _ b (fun p => (hb p).1) f hV (fun p => (hb p).2.1)
      ((A.contDiffOn_embed_slicePoint_iff hV fun p => (hb p).1).2
        (hsm.congr_agree fun p _ => hag p)) fun p hp => ?_
    exact (hcf p hp).of_gaugeEquivalent
      ((Configuration.gaugeEquivalent_gaugeTransform _ _ _ _).trans (hag p).gaugeEquivalent)

/-- **The smooth moduli structure from the zeros in order four.**  If the class of a zero has
local lifts to solutions smooth into every order and smooth families of zeros map smoothly, the
manifold structure is the smooth moduli structure. -/
theorem isSmoothModuliStructure_of_toModuli (A : DeterminantConnection S)
    (hη : IsSmoothForm (𝓡 4) η) (hsd : IsSelfDual g o η) {n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) (S.irreducibleModuliSpace η)]
    [IsManifold (𝓡 n) ∞ (S.irreducibleModuliSpace η)]
    (hlift : ∀ u : S.irreducibleModuliSpace η,
      ∃ (W : Set (S.irreducibleModuliSpace η))
        (σ : S.irreducibleModuliSpace η → S.sliceCharts.sections),
        IsOpen W ∧ u ∈ W ∧
        (∀ m, ContMDiffOn (𝓡 n)
          𝓘(ℝ, @UniformSpace.Completion S.sliceCharts.sections PseudoMetricSpace.toUniformSpace) ∞
          (fun w => A.solvable_sliceOperator.embed m (σ w)) W) ∧
        ∀ w ∈ W, ∃ x : A.IrreducibleZero hη hsd, x.point = σ w ∧ A.toModuli hη hsd x = w)
    (hfam : ∀ (k : ℕ) (V : Set (EuclideanSpace ℝ (Fin k)))
      (v : EuclideanSpace ℝ (Fin k) → S.sliceCharts.sections)
      (f : EuclideanSpace ℝ (Fin k) → S.irreducibleModuliSpace η),
      IsOpen V → (∀ p, (A.equationAt hη hsd).P (v p) = v p) →
      ContDiffOn ℝ ∞ (fun p => A.solvable_sliceOperator.embed 4 (v p)) V →
      (∀ p ∈ V, ∃ x : A.IrreducibleZero hη hsd, x.point = v p ∧ A.toModuli hη hsd x = f p) →
      ContMDiffOn (𝓡 k) (𝓡 n) ∞ f V) :
    S.IsSmoothModuliStructure η n := by
  refine isSmoothModuliStructure_of_slice A (fun u => ?_)
    fun k V φ b hb f hV hco hsm hcf => ?_
  · choose W σ hWo huW hσ hσq using hlift u
    choose x hxσ hxw using hσq
    refine ⟨W, σ, hWo, huW, hσ, fun w hw => ⟨?_, ?_⟩⟩
    · rw [← hxσ w hw]
      exact (x w hw).isSolution_point.1
    · rw [← hxσ w hw]
      exact ⟨_, congrArg Subtype.val (hxw w hw)⟩
  · have hsol : ∀ p ∈ V, (A.equationAt hη hsd).IsSolution (S.slicePoint (φ p) (hb p)) := fun p hp =>
      (A.isSolution_slicePoint_iff hη hsd _ _).2 ⟨(hcf p hp).1, hco p⟩
    refine hfam k V (fun p => S.slicePoint (φ p) (hb p)) f hV
      (fun p => S.fstGrading_slicePoint (φ p) (hb p)) (hsm 4) fun p hp => ?_
    have h : (⟨⟨A.addForm (b p) (hb p), φ p⟩, (hcf p hp).1⟩ :
        {c : Configuration S // c.IsMonopole η}) ∈
        S.moduliMk η ⁻¹' S.irreducibleModuliSpace η :=
      mem_preimage.2 (mem_of_eq_of_mem (hcf p hp).2 (f p).2)
    rw [preimage_moduliMk_irreducible] at h
    have hirr : (A.sliceConfiguration (S.slicePoint (φ p) (hb p))).IsIrreducible :=
      (A.sliceConfiguration_slicePoint (φ p) (hb p)).symm ▸ h
    have hz : ∃ x : A.IrreducibleZero hη hsd, x.point = S.slicePoint (φ p) (hb p) := by
      refine ⟨SpectralFlow.SemilinearEquation.ZerosWith.ofSolution ?_ ?_,
        SpectralFlow.SemilinearEquation.ZerosWith.point_ofSolution _ _⟩
      · exact hsol p hp
      · exact hirr
    exact hz.imp fun x hx =>
      ⟨hx, Subtype.ext ((congrArg (S.moduliMk η) (Subtype.ext ((congrArg A.sliceConfiguration
        hx).trans (A.sliceConfiguration_slicePoint _ _)))).trans (hcf p hp).2)⟩

end Manifold.SpincStructureFour
