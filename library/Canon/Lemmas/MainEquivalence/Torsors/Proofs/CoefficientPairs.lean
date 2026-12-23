import Canon.Lemmas.MainEquivalence.Chart.AtlasRoots
import Canon.Lemmas.MainEquivalence.Chart.FrameChart
import Canon.Lemmas.MainEquivalence.Chart.GradedFamily
import Canon.Lemmas.MainEquivalence.Chart.RootGluing
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.GluedAtlas
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.BundleDegrees
import Canon.Lemmas.MainEquivalence.Torsors.PairForms
import Canon.Lemmas.MainEquivalence.Torsors.Proofs.CoefficientCovectors
import Canon.Lemmas.MainEquivalence.Torsors.Proofs.DegreeCoefficients

/-!
# Split pairs of a crystal with a top coefficient

Let a bundle under a torus have a frame over two charts, and let the top coefficient of a truncation
of a half-twisted crystal on the bundles along the cocycles of the positive roots be not zero, for
some linear forms at the simple roots. Then the covectors of all split pairs of the torus bundle
belong to the crystal.

## Main results

* `LanglandsStatement.TorusFrame.RootCocycles.exists_isSplitCovector`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Module RightComodule Limits
open HopfAlgebra TensorProduct ClassicalLanglands ClassicalLanglands.BunG DerivedGeometry
open DerivedGeometry.ClassicalPrestack ClassicalLanglands.BunG.TwoChartTorsor BunUnipotent
open HopfAlgebra.AffineTorsor (translateLeft unit)
open SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint SatakeTheory.MainEquivalence
open CategoryTheory.MonoidalCategory

namespace LanglandsStatement.TorusFrame.RootCocycles

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.torusGroup X} {w : TorusFrame F} {ι Y : Type u} [Fintype ι]
  [AddCommGroup Y] {D : CellDatum k H ι Λ Y} (c : w.RootCocycles D)
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}
  {N : StableHomotopy (isStableCategory_halfTwisted L)} {K : Type u} [Field K] [Algebra k K]
  (α : K →ₐ[k] End ((ofHalfTwisted L).obj N))

/-- **Split covectors of a crystal with a top coefficient**: if the top coefficient of a truncation
is not zero for some linear forms, then the crystal has the covectors of all others. -/
theorem exists_isSplitCovector (hG : IsReductive k H) (hD : D.torus = P.torus) {b : D.P.Base}
    (hb : P.HasBasedRootDatum D.P b) (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i})
    (A : w.GluedAtlas D c.index c.value L) {l : ι → Dual k w.curve.A}
    (hl : ∀ j, w.coboundaries (D.P.root j) ≤ LinearMap.ker (l j))
    (hl₁ : ∀ j, l j ≠ 0 ↔ j ∈ b.support) {j : ℤ}
    (h : ¬ IsZero ((DerivedCategory.homologyFunctor _ (j + c.number)).obj
      ((A.coefficient l).obj (((halfTwistedTStructure hG L).truncGELE j j).obj N))))
    {l' : ι → Dual k w.curve.A} (hl' : ∀ j, w.coboundaries (D.P.root j) ≤ LinearMap.ker (l' j))
    (hl₁' : ∀ j, l' j ≠ 0 ↔ j ∈ b.support) {q : RootPair X D b} (hq : w.IsPair l' q) :
    ∃ (T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (.op (.of k k))))
      (ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))),
      IsSplitCovector q ξ ∧ IsCovectorOf α ξ := by
  classical
  have : Algebra.Smooth k H := hG.1
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨T₀, F₀, r, e₀, e₁, e, τ₀, τ₁, he, her, hT, he'⟩ :=
    exists_gradedFamily D hG hD w.point (-D.level b)
  obtain ⟨f, hf⟩ := exists_rootForm D (T₀.ι₀.mapTrivialisation τ₀) l
  obtain ⟨f', hf'⟩ := exists_rootForm D (T₀.ι₀.mapTrivialisation τ₀) l'
  obtain ⟨τ, q₀, q₁, hτ⟩ := exists_isRealisation_torsor T₀
  have hb₁ (j : ι) : j ∈ b.support ↔ b.height j = 1 :=
    ⟨b.height_one_of_mem_support, b.mem_support_of_height_eq_one⟩
  have hν (j : ι) : (-D.level b) (D.P.root j) = -(2 * b.height j) :=
    congrArg Neg.neg (D.level_root b j)
  have hf₂ {l : ι → Dual k w.curve.A} (hl₁ : ∀ j, l j ≠ 0 ↔ j ∈ b.support)
      {f : Dual k (Module.End k T₀.P)}
      (hf : ∀ c a, f (cellDerivation D (T₀.ι₀.mapTrivialisation τ₀) (c, a)).1 =
        ∑ j, l j (Algebra.TensorProduct.lid k w.curve.A (a j))) (m : ℤ) (hm : m ≠ 2) :
      weightDerivations T₀.P e m ≤ LinearMap.ker f :=
    weightDerivations_le_ker_of_rootForm hf he' (fun j hj ↦ by
      rw [hν, (hb₁ j).1 ((hl₁ j).1 hj)]; rfl) hm
  let η (j : Fin c.number) : nilpotentDerivations T₀.P :=
    ⟨_, cellDerivation_single_mem D (T₀.ι₀.mapTrivialisation τ₀) (c.index j) (-1 ⊗ₜ c.value j)⟩
  obtain ⟨R, _, _, _, _, d, n, V, s, t, J, hV, hη, hn⟩ := c.exists_isAdapted hG hD hb hpos L r he
    her hT he' (η := η) (fun _ ↦ rfl) hl (fun j ↦ (hl₁ j).trans (hb₁ j)) hf
  have hv (i) (hi : V.weights i ≠ 1) : V.values f i = 0 :=
    ExponentialChart.values_eq_zero hV.map_action (hf₂ hl₁ hf) he.isGrading.mem hi
  have hw (i : Fin c.number) : 0 < V.weight (i.castAdd n) := by
    obtain ⟨j, hj, h⟩ := hpos ▸ c.root_mem i
    exact (hη i).2 ▸ D.P.root.injective h ▸ hj
  obtain ⟨g, hg, hk, hgx⟩ := c.exists_hom_rootPoint A.bijective_aeval A.isGluedBy (η := η)
    (fun R _ _ T₁ q x ↦ isGluedBy_twist D hT c.index c.value (fun _ ↦ rfl) T₁ q x) V (fun i a ↦ by
      rw [← (hη i).1, V.pointDerivation_map]) hw (fun i ↦ (hn i).le) hv
      (M := A.root) (hM := A.invertible) (s := A.square) (hs := A.square_surjective)
  have hcard : (Finset.univ.filter fun i ↦ 0 < V.weights i).card = c.number := by
    rw [Finset.card_filter, Fin.sum_univ_add, Fin.sum_univ_add]
    simp [-Finset.sum_boole, hw, fun i ↦ (hn i).not_gt]
  replace hgx := hgx.trans (show _ = A.character l by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← neg_smul, hf, Finset.sum_eq_single (c.index t) (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp)
  have h' := (isZero_homology_coefficient_truncGELE_iff (a := A.rootPoint)
    (isReadOn_halfTwistedTStructure hG L) (V.hasInfinitesimalLifting hμ) N j hg hk hgx hcard
      0).not.1 (by rwa [add_zero])
  have hf₀ : extensions T₀.ι₀ ⊔ extensions T₀.ι₁ ≤ LinearMap.ker (-f') := by
    rw [LinearMap.ker_neg]
    exact sup_extensions_le_ker hf' hT hl'
  have hξ (κ : T₀.P.vertical) (η : Module.End k T₀.P) (h : ∀ a, κ.1 a = -η a) :
      f' η = (_root_.MainEquivalence.formOfDual hf₀).toFun κ := by
    refine (congrArg f' (LinearMap.ext fun a ↦ ?_)).trans
      (map_neg f' (_root_.MainEquivalence.verticalEnd κ))
    exact (neg_eq_iff_eq_neg.2 (h a)).symm
  exact ⟨τ, _, hq.isSplitCovector (fun j ↦ (hl₁' j).1) hT hf' hμ hτ hξ,
    isCovectorOf_covector_of_not_exactAt α hμ he hV.map_action
      (sup_extensions_le_ker hf' hT hl') (hf₂ hl₁' hf') h' hτ hξ⟩

end LanglandsStatement.TorusFrame.RootCocycles
