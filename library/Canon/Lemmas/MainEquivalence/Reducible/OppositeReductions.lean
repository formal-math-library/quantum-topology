import Canon.Lemmas.MainEquivalence.DeepBundles.ParabolicDegrees
import Canon.Lemmas.MainEquivalence.Torsors.SplitReductions

/-!
# Reductions of deep bundles to subgroups of the opposite parabolic subgroup

A bundle on a deep stratum is induced from a bundle for a Levi subgroup `M`. A reduction of it to a
subgroup of the opposite parabolic subgroup that is the inverse image of a subgroup `B'` of `M`, for
instance to a Borel subgroup, comes from a bundle for `B'` if its bundle for `M` has the type of the
stratum.

## Main result

* `HopfAlgebra.CellDatum.exists_forall_nonempty_iso`
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry CurveField HopfAlgebra TensorProduct
open ClassicalLanglands ClassicalLanglands.BunG LanglandsTheory.BunPicard LanglandsSpectral
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)
open SatakeTheory.Parabolic MainEquivalence

variable {k H Λ ι Y : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
  {D : CellDatum k H ι Λ Y} [D.P.IsReduced] {b : D.P.Base} {n : b.support → ℕ}
  (V : ∀ i : b.support, D.FundamentalRep b i (n i)) {F : Type u} [Field F] [Algebra k F]
  [IsCurveField k F] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom} {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F}
  (hψ : TwoChartCurve.IsFunctionField ψ)
  {δ : ℕ} (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
  [IsAffineHom ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  {J : Set b.support} {l : Λ →+ ℤ} (hJ : ∀ j ∈ J, l (D.P.root j) < 0)
  (hJ' : ∀ j ∉ J, l (D.P.root j) = 0)
  {B B' : Over (Spec (CommRingCat.of k))} [GrpObj B] [GrpObj B'] [IsAffineHom B.hom] [Flat B.hom]
  [LocallyOfFinitePresentation B.hom] [IsAffineHom B'.hom] [Flat B'.hom]
  [LocallyOfFinitePresentation B'.hom] {a : B ⟶ parabolicGroup (innerAction D.torus) l}
  {ρ : B ⟶ B'} {i : B' ⟶ leviGroup (innerAction D.torus) l} {s : B' ⟶ B}
  {j : B ⟶ (Spec (.of H)).asOver (Spec (.of k))} [IsMonHom a] [IsMonHom ρ] [IsMonHom i]
  [IsMonHom s] [IsMonHom j] (hP : IsPullback a ρ (parabolicToLevi (innerAction D.torus) l) i)
  (hs : s ≫ ρ = 𝟙 B') (hsa : s ≫ a = i ≫ leviToParabolic (innerAction D.torus) l)
  (hj : a ≫ parabolicInclusion (innerAction D.torus) l = j)
  {r : ℕ} {κ : Fin r → H} {χ : Fin r → Λ}
  (hκ : ∀ a, FDComod.IsComatrix (k := k) (fun _ _ : Fin 1 ↦ κ a))
  (hκχ : ∀ a, D.torus (κ a) = AddMonoidAlgebra.single (χ a) 1)

include hψ hδ hJ hJ' hP hs hsa hj hκ hκχ

/-- **Reductions at the edge** of a deep stratum come from the Levi subgroup. -/
theorem HopfAlgebra.CellDatum.exists_forall_nonempty_iso
    (R : RootDecomposition D.torus D.P) :
    ∃ N : ℚ, ∀ (θ : b.support → ℤ) (d : Fin r → ℤ), (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ {U : ObjectProperty (BunPoint X ((Spec (.of H)).asOver (Spec (.of k))))},
        (∀ e, Function.Bijective (algebraMap k e.algebra) →
          D.HasDegreesLE V κ δ (genus k F) θ d (restriction C e).family → ¬ U e →
            ∀ j ∈ J, ¬ (restriction C e).family.LineDegreeLE (V j).c δ (genus k F) (θ j - 1)) →
        ∀ {E : BunPoint X B}, Function.Bijective (algebraMap k E.algebra) →
          HasLeviType V J δ (genus k F) θ
            (restriction C ((inducedFunctor X i).obj ((inducedFunctor X ρ).obj E))).family →
          D.HasDegreesLE V κ δ (genus k F) θ d (restriction C
            (leviBundle ((inducedFunctor X i).obj ((inducedFunctor X ρ).obj E)))).family →
          ¬ U ((inducedFunctor X j).obj E) →
            Nonempty ((inducedFunctor X s).obj ((inducedFunctor X ρ).obj E) ≅ E) := by
  obtain ⟨N, hN⟩ := exists_forall_leviPoint_iff V hψ hδ hJ hJ' R
  refine ⟨N, fun θ d hθ U hU E hE hM hle hlt ↦ ?_⟩
  obtain ⟨β, -⟩ := exists_inducedSquare X hP.w
  obtain ⟨m, hm⟩ := exists_hom_inducedFunctor hj E
  let E₀ := (inducedFunctor X a).obj E
  let A := restriction C ((inducedFunctor X (parabolicToLevi (innerAction D.torus) l)).obj E₀)
  let G := restriction C ((inducedFunctor X (parabolicInclusion (innerAction D.torus) l)).obj E₀)
  let G' := restriction C ((inducedFunctor X j).obj E)
  have hA : HasLeviType V J δ (genus k F) θ A.family :=
    hM.of_hom hJ hJ' ((restriction C _).hom A (β.hom.app E))
  have hG : D.HasDegreesLE V κ δ (genus k F) θ d G.family :=
    .of_leviBundle hκ hκχ (hle.of_hom hκ ((restriction C _).hom (restriction C (leviBundle _))
      ((inducedFunctor X (parabolicInclusion _ l)).map
        ((inducedFunctor X (leviToParabolic _ l)).map (β.hom.app E)))))
  have hG' := hU _ hE (hG.of_hom hκ (G.hom G' m)) hlt
  obtain ⟨W, ⟨w⟩⟩ := (hN θ hθ A G hE hA hG.weight_le).1 fun i hi h ↦
    hG' i hi (h.of_hom (V i).isComatrix _ (G.hom G' m))
  exact nonempty_iso_of_section hP (leviToParabolic_parabolicToLevi _ l) hs hsa w

end
