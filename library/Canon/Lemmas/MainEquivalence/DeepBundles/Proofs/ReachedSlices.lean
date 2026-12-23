import Canon.Lemmas.MainEquivalence.DeepBundles.Proofs.ReachedBundles
import Canon.Lemmas.MainEquivalence.DeepBundles.SliceCharts

/-!
# Slices reach all bundles with bounded degrees

Near a deep stratum the stack of bundles has slices. Their bases reach all bundles of the given type
for the Levi subgroup, locally for smooth maps, and they reach all bundles with bounded degrees that
the part below the stratum does not reach.

## Main results

* `HopfAlgebra.CellDatum.exists_smooth_sliceBase`
* `HopfAlgebra.CellDatum.exists_smooth_slicePoint`
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry ClassicalLanglands CurveField DerivedGeometry LanglandsTheory.BunPicard
open ClassicalLanglands.BunG HopfAlgebra LanglandsStatement LanglandsSpectral
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)
open MainEquivalence SatakeTheory.Parabolic TensorProduct

attribute [local instance] ClassicalPrestack.ContractingChart.commRing
  ClassicalPrestack.ContractingChart.algebra ClassicalPrestack.ContractingChart.smooth_point

namespace HopfAlgebra.CellDatum

variable {k H Λ ι Y : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
  {D : CellDatum k H ι Λ Y} [D.P.IsReduced] (R : RootDecomposition D.torus D.P) {b : D.P.Base}
  {n : b.support → ℕ} (V : ∀ i : b.support, D.FundamentalRep b i (n i)) {F : Type u} [Field F]
  [Algebra k F] [IsCurveField k F] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
  [IsAffineHom ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  {J : Set b.support} {l : Λ →+ ℤ} (hJ : ∀ j ∈ J, l (D.P.root j) < 0)
  (hJ' : ∀ j ∉ J, l (D.P.root j) = 0) {r : ℕ} {κ : Fin r → H} {χ : Fin r → Λ}
  (hκ : ∀ a, FDComod.IsComatrix (k := k) (fun _ _ : Fin 1 ↦ κ a))
  (hκχ : ∀ a, D.torus (κ a) = AddMonoidAlgebra.single (χ a) 1)

include R hψ hδ hJ hJ' hκ hκχ

/-- **Deep Levi bundles are reached by bases of slices**, locally for smooth maps. -/
theorem exists_smooth_sliceBase :
    ∃ N : ℚ, ∀ (θ : b.support → ℤ) (d : Fin r → ℤ), (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ {U : ObjectProperty (BunPoint X ((Spec (.of H)).asOver (Spec (.of k))))},
        (bunStack X _).IsOpenPart U →
        (∀ e, Function.Bijective (algebraMap k e.algebra) →
          D.HasDegreesLE V κ δ (genus k F) θ d (restriction C e).family → (¬ U e ↔
            ∀ j ∈ J, ¬ (restriction C e).family.LineDegreeLE (V j).c δ (genus k F) (θ j - 1))) →
        ∀ W : BunPoint X (leviGroup (innerAction D.torus) l),
          HasLeviType V J δ (genus k F) θ (restriction C W).family →
          D.HasDegreesLE V κ δ (genus k F) θ d (restriction C
            ((inducedFunctor X (leviInclusion (innerAction D.torus) l)).obj W)).family →
          ∀ 𝔭 : PrimeSpectrum W.algebra, ∃ (S : ClassicalPrestack.SliceChart
              (bunStackMap X (parabolicInclusion (innerAction D.torus) l))
              (bunStackMap X (parabolicToLevi (innerAction D.torus) l)) U)
            (y : BunPoint X (leviGroup (innerAction D.torus) l)) (m : W ⟶ y),
            (HasLeviType V J δ (genus k F) θ (restriction C S.base).family ∧
              D.HasDegreesLE V κ δ (genus k F) θ d (restriction C
                ((bunStackMap X (parabolicInclusion (innerAction D.torus) l)).obj
                  S.chart.point)).family) ∧ Nonempty (S.base ⟶ y) ∧
            m.map.hom.toRingHom.Smooth ∧
            𝔭 ∈ Set.range (PrimeSpectrum.comap m.map.hom.toRingHom) := by
  obtain ⟨N, hN⟩ := exists_sliceChart_of_hasLeviType R V hψ hδ hJ hJ' hκ hκχ
  refine ⟨N, fun θ d hθ U hU hUθ W hW hWd 𝔭 ↦ ?_⟩
  have hT := isOpenPart_hasLeviType (δ := δ) (g := genus k F) (θ := θ) V hJ hJ' C
  have hT' := (isOpenPart_hasDegreesLE (δ := δ) (C := C) V hκ (genus k F) θ d).inverseImage
    (bunStackMap X (leviInclusion (innerAction D.torus) l))
  obtain ⟨w, y, m, ⟨S, rfl, hS⟩, hwy, hm, hp⟩ := exists_smooth_of_forall_bundle
    (isReductive_fixed R l) (V := ![_, _]) (Fin.forall_fin_two.2 ⟨hT, hT'⟩)
    (Q := fun w ↦ ∃ S : ClassicalPrestack.SliceChart (bunStackMap X (parabolicInclusion _ l))
      (bunStackMap X (parabolicToLevi _ l)) U, S.base = w ∧
        HasLeviType V J δ (genus k F) θ (restriction C S.base).family ∧
        D.HasDegreesLE V κ δ (genus k F) θ d (restriction C
          ((bunStackMap X (parabolicInclusion _ l)).obj S.chart.point)).family)
    (fun v hv h ↦ by
      obtain ⟨S, -, h₁, h₂, h₃, h₄⟩ := hN θ d hθ (.trivial _) hU hUθ v hv (h 0) (h 1)
      have := S.chart.smooth
      exact ⟨S.base, ⟨S, rfl, h₁, h₃⟩, .of_equiv S.equiv.symm, h₂, h₄⟩)
    (Fin.forall_fin_two.2 ⟨hW, hWd⟩) 𝔭
  exact ⟨S, y, m, hS, hwy, hm, hp⟩

/-- **Bundles with bounded degrees are reached by slices** and by the part below the stratum,
locally for smooth maps. -/
theorem exists_smooth_slicePoint :
    ∃ N : ℚ, ∀ (θ : b.support → ℤ) (d : Fin r → ℤ), (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ {U : ObjectProperty (BunPoint X ((Spec (.of H)).asOver (Spec (.of k))))},
        (bunStack X _).IsOpenPart U →
        (∀ e, Function.Bijective (algebraMap k e.algebra) →
          D.HasDegreesLE V κ δ (genus k F) θ d (restriction C e).family → (¬ U e ↔
            ∀ j ∈ J, ¬ (restriction C e).family.LineDegreeLE (V j).c δ (genus k F) (θ j - 1))) →
        ∀ x : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))),
          D.HasDegreesLE V κ δ (genus k F) θ d (restriction C x).family →
          ∀ 𝔭 : PrimeSpectrum x.algebra,
            ∃ (y : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) (m : x ⟶ y),
              m.map.hom.toRingHom.Smooth ∧
              𝔭 ∈ Set.range (PrimeSpectrum.comap m.map.hom.toRingHom) ∧
              ((∃ w, D.HasDegreesLE V κ δ (genus k F) θ d (restriction C w).family ∧ U w ∧
                Nonempty (w ⟶ y)) ∨ ∃ S : ClassicalPrestack.SliceChart
                  (bunStackMap X (parabolicInclusion (innerAction D.torus) l))
                  (bunStackMap X (parabolicToLevi (innerAction D.torus) l)) U,
                (HasLeviType V J δ (genus k F) θ (restriction C S.base).family ∧
                  D.HasDegreesLE V κ δ (genus k F) θ d (restriction C
                    ((bunStackMap X (parabolicInclusion (innerAction D.torus) l)).obj
                      S.chart.point)).family) ∧
                Nonempty ((bunStackMap X (parabolicInclusion (innerAction D.torus) l)).obj
                  S.chart.point ⟶ y)) := by
  obtain ⟨N, hN⟩ := exists_sliceChart R V hψ hδ hJ hJ' hκ hκχ
  refine ⟨N, fun θ d hθ U hU hUθ x hx 𝔭 ↦ ?_⟩
  have hW := isOpenPart_hasDegreesLE (δ := δ) (C := C) V hκ (genus k F) θ d
  obtain ⟨w, y, m, hw, ⟨f⟩, hm, hp⟩ := exists_smooth_of_forall_bundle (R.isReductive b)
    (fun _ : Unit ↦ hW)
    (Q := fun w ↦ (D.HasDegreesLE V κ δ (genus k F) θ d (restriction C w).family ∧ U w) ∨
      ∃ S : ClassicalPrestack.SliceChart (bunStackMap X (parabolicInclusion _ l))
        (bunStackMap X (parabolicToLevi _ l)) U,
          (HasLeviType V J δ (genus k F) θ (restriction C S.base).family ∧
            D.HasDegreesLE V κ δ (genus k F) θ d (restriction C
              ((bunStackMap X (parabolicInclusion _ l)).obj S.chart.point)).family) ∧
          (bunStackMap X (parabolicInclusion _ l)).obj S.chart.point = w)
    (fun v hv h ↦ by
      by_cases hUv : U v
      · obtain ⟨w, hs, hl, ⟨f⟩⟩ := exists_smooth_chart (R.isReductive b) v hv
        obtain ⟨a, -, h₁, h₂, h₃, h₄, -, -, -, -, h₅⟩ :=
          hl.exists_span_eq_top (X := bunStack X _) hs hv hU hW hUv (h ()) f (s := 1) (by simp)
            (.trivial _)
        exact ⟨a, .inl ⟨h₄, h₃⟩, h₁, h₂, h₅⟩
      · obtain ⟨S, -, h₁, h₂, h₃, -⟩ := hN θ d hθ (.trivial _) hU hUθ v hv (h ()) hUv
        exact ⟨_, .inr ⟨S, ⟨h₁, h₂⟩, rfl⟩, S.chart.smooth_point, S.hasInfinitesimalLifting, h₃⟩)
    (fun _ ↦ hx) 𝔭
  exact ⟨y, m, hm, hp, hw.imp (fun h ↦ ⟨w, h.1, h.2, ⟨f⟩⟩) fun ⟨S, hS, h⟩ ↦ ⟨S, hS, ⟨h ▸ f⟩⟩⟩

end HopfAlgebra.CellDatum

end
