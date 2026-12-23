/-
Signs of the linearised equations along rigid currents.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.CurrentSection
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveBorders
import Canon.Lemmas.SeibergWitten.VortexSurface.SwitchedCurrents

/-!
# Signs along rigid currents

The linearised equations of normal sections of the rigid currents between generators get further
unknowns and equations. Some of these are given by functions near the orbits of the generators, and
the same ones are used for all currents at a generator. The systems have the official signs of the
currents, up to a sign for each generator.

## Main result

* `SeibergWitten.VortexSurface.IsFlatPath.exists_hasSystemSign`
-/

open EmbeddedContact EmbeddedContact.Flat FarFloer.Taubes Manifold Manifold3 MonopoleFloer Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open FurtherProofs.MonopoleKnot (DataPath)
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Finitely many test functions vanish outside a bounded time. -/
private theorem exists_forall_abs_le {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {b : FunctionBorder Y}
    {Ω : Set (ℝ × Y)} (h : (∀ i, IsTestField Ω (b.unknown i)) ∧ ∀ i, IsTestField Ω (b.equation i)) :
    ∃ s : ℝ, ∀ s₀ ≥ s, ∀ f ∈ range b.unknown ∪ range b.equation, ∀ t y, f t y ≠ 0 → |t| ≤ s₀ := by
  obtain ⟨K, Q, hQ, -, h1⟩ := FunctionBorder.exists_isBounded he h.1 h.2
  obtain ⟨s, hs⟩ := (hQ.image continuous_fst).isBounded.exists_norm_le
  exact ⟨s, fun s₀ hs₀ f hf t y hy => (hs _ ⟨(t, y), (h1 f hf).1.2.2 (subset_tsupport _ hy),
    rfl⟩).trans hs₀⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {P : DataPath Y} {o : Manifold.Orientation (𝓡 3) Y}
  {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {L L₁ : ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {ι : Type*} [Fintype ι]
  {T : ι → LinearTube (P.frame 0)} {d : OrientationData α J}

/-- **The sign of a rigid current.** The linearised equations of its normal sections, with further
unknowns and equations for functions, can be solved, and their lifts have the official sign. The
functions near its ends belong to the generators there. -/
theorem IsFlatPath.exists_hasSystemSign (hP : IsFlatPath P o α α' v L₁ T)
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hJ : IsRegularStructure α J)
    (hL : L < L₁) (R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T) :
    ∃ δ₁ > 0, ∀ δ, 0 < δ → δ < δ₁ → ∃ (F F' : GeneratorBelow α Γ L → FunctionBorder Y)
      (ζ : GeneratorBelow α Γ L → ℤˣ), (∀ m, Even (F m).m) ∧ ∀ k : Fin R.card,
      let l := fun i => (R.current k).rest (T i).orbit
      let m := fun i => (R.lower k).1.1 (T i).orbit
      let m' := fun i => (R.upper k).1.1 (T i).orbit
      ∀ {ν : ι → ℝ} {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
        {x x' : Y → ℍ[ℝ]} {σ₀ : ℝ → Y → ℍ[ℝ]}, VortexEnd.IsCurrentSection (P.isLocalFrameOn 0)
          (P.datum 0).field v T l m m' ν (R.current k).graphCurve.image a a' x x' σ₀ →
      ∃ (χ : ℝ → Y → ℝ) (c : FunctionBorder Y) (N : ℕ) (s₀ K l₀ S₁ : ℝ), (∀ t y, 0 ≤ χ t y) ∧
        (∃ t y, σ₀ t y = 0 ∧ 0 < χ t y ∧ deriv (fun s => σ₀ s y) t ≠ 0) ∧
      ∀ w S, l₀ ≤ w → S₁ ≤ S → ∃ r₀ > 0, ∀ {r ε d₀ : ℝ} {σ Q B : ℝ → Y → ℍ[ℝ]}
        {foot : ℝ × Y → ℝ × Y} {G : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}, r ≤ r₀ →
        VortexEnd.IsNormalTube (P.isLocalFrameOn 0) (P.datum 0).field v T l m m' ν a a' S w r d₀
          σ Q B foot G →
        IsPositiveMultiple (simpleRegion T l m m' (S + 2 * w) r (1 / 2)) ε σ₀ σ →
        HasSystemSign v s₀ χ c (F (R.lower k)) (F' (R.lower k)) (F (R.upper k))
          ((R.current k).sign * ζ (R.upper k) * ζ (R.lower k))
          (VortexEnd.IsCurveSystem (P.isLocalFrameOn 0) (P.datum 0).field v T l m m' S w r d₀ σ Q B
            foot N K δ) := by
  have hX := isInvariantStructure_leftMul hP.isReebFrame
  have hTd := hP.isFlatBelow.disjoint
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_curveBorders hP hα hn hJ hL R
  refine ⟨δ₁, hδ₁, fun δ hδ hδ' => ?_⟩
  obtain ⟨F, F', ζ, hF, h2⟩ := h1 δ hδ hδ'
  refine ⟨F, F', ζ, fun m => (hF m).1, fun k => ?_⟩
  intro l m m' ν a a' x x' σ₀ hσ₀
  obtain ⟨n, G, i, hG⟩ := exists_isCurrentGraphs hP hα hn hJ.1 R k
  obtain ⟨hnum, h3⟩ := h2 k hG
  obtain ⟨χ, hχ, hχ0, hχσ, hχG⟩ := hG.exists_isTestField hP hα hn hJ hL hσ₀.isSectionAt
  have hF₀ := (hF (R.lower k)).2
  have hF₁ := (hF (R.upper k)).2 _ (.inl rfl)
  obtain ⟨s₁, hs₁⟩ := exists_forall_abs_le (P.isLocalFrameOn 0) (hF₀ _ (.inl rfl))
  obtain ⟨s₂, hs₂⟩ := exists_forall_abs_le (P.isLocalFrameOn 0) (hF₀ _ (.inr rfl))
  obtain ⟨s₃, hs₃⟩ := exists_forall_abs_le (P.isLocalFrameOn 0) hF₁
  obtain ⟨c, s₀, κ, hs₀, hc, hκ, h4, h5⟩ := h3 χ hχ hχ0 hχG (max 0 (max s₁ (max s₂ s₃)))
  simp only [max_le_iff] at hs₀
  obtain ⟨c₁, c₂, -, -, -, hc₁, hc₂, -⟩ := hσ₀.exists_end
  have hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, (P.datum 0).field x⟩ : TangentBundle (𝓡 3) Y)) := (P.datum 0).contMDiff_field
  obtain ⟨N, K, l₀, S₁, h6⟩ := VortexSurface.exists_hasSystemSign (ν := ν) (a := a) (a' := a') hu
    (P.datum 0).field_ne_zero hP.isReebFrame.contMDiff hP.isReebFrame.dotProduct_self G
    (hG.pairwise_disjoint hα hJ.1 hX hTd) (fun δ => hG.exists_norm_graphPart_le hP hα hn hJ δ) δ hTd
    (fun i => ((R.current k).rest_le hP.isReebFrame.isContactForm
      (isTamedStructure_leftMul hP.isReebFrame) _).symm)
    (hG.iUnion_image_eq hα hJ.1 hX) hσ₀.ne_core hσ₀.isSectionAt hc₁ hc₂ hF₀ hF₁ hnum hχ hc (by
      rintro b (rfl | rfl | rfl)
      exacts [hs₁ s₀ hs₀.2.1, hs₂ s₀ hs₀.2.2.1, hs₃ s₀ hs₀.2.2.2]) hs₀.1 hκ h4 h5
  exact ⟨χ, c, N, s₀, K, l₀, S₁, hχ0, hχσ, h6⟩

end SeibergWitten.VortexSurface
