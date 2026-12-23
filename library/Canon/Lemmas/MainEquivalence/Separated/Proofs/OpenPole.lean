import Canon.Lemmas.MainEquivalence.Separated.Proofs.PolarInjections
import Canon.Lemmas.MainEquivalence.Separated.StrictTriangle
import Canon.Lemmas.MainEquivalence.Separated.ZeroLocus
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.PoleModel

/-!
# Connections with poles that are connections over a larger algebra

A connection with poles over an ordinary algebra `R` that has no poles over an algebra containing
`R` has none.  So local systems are a closed part of the connections with poles, as far as points
over ordinary algebras go.

## Main results

* `MainEquivalence.factorsOver_toOpenPole`
* `MainEquivalence.liftsInjections_toOpenPole`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry LanglandsStatement
open DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.PoleChart
open SatakeTheory.CoarseFunctor
open AlgebraicGeometry (Spec)

noncomputable section

namespace InfinityCat

/-- A triangle lies in a full part if two of its sides do. -/
theorem mem_fullSubcomplex_of_sides {X : SSet.{u}} {P : Set (X _⦋0⦌)} {t : X _⦋2⦌}
    (h₀ : X.δ 0 t ∈ (fullSubcomplex X P).obj (op ⦋1⦌))
    (h₁ : X.δ 1 t ∈ (fullSubcomplex X P).obj (op ⦋1⦌)) :
    t ∈ (fullSubcomplex X P).obj (op ⦋2⦌) := by
  intro v
  have key : ∀ (j : Fin 3) (w : ⦋0⦌ ⟶ ⦋1⦌), X.map (w ≫ SimplexCategory.δ j).op t =
      X.map w.op (X.δ j t) := fun j w => Functor.map_comp_apply X (SimplexCategory.δ j).op w.op t
  obtain ⟨i, rfl⟩ := SimplexCategory.exists_eq_const_of_zero v
  fin_cases i
  · exact (key 1 (SimplexCategory.const _ _ 0)).symm ▸ h₁ _
  · exact (key 0 (SimplexCategory.const _ _ 0)).symm ▸ h₀ _
  · exact (key 0 (SimplexCategory.const _ _ 1)).symm ▸ h₀ _

end InfinityCat

namespace MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {X : Over (Spec (CommRingCat.of k))} {P : PoleChart X} {BG : Prestack k} {ι : Type (u + 1)}
  {R T : CommAlgCat.{u} k} {φ : R ⟶ T}

/-- Edges of polar parts over an injective map are determined by their bundles and their targets. -/
theorem exists_simplex_openForget (hφ : Function.Injective φ.hom)
    (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))
    (u : ι → (P.bundleStack BG).points _⦋0⦌) {v v' b : (P.openPolar BG u).points _⦋0⦌}
    (c : Edge v b) (c' : Edge v' b)
    (hc : (P.openPolar BG u).proj.app _ c.edge = (discreteEdge φ).edge)
    (hc' : (P.openPolar BG u).proj.app _ c'.edge = (discreteEdge φ).edge)
    (h : (Hom.points (P.openForget BG u)).app _ c.edge =
      (Hom.points (P.openForget BG u)).app _ c'.edge) :
    ∃ t : (P.openPolar BG u).points _⦋2⦌, (P.openPolar BG u).points.δ 0 t = c'.edge ∧
      (P.openPolar BG u).points.δ 1 t = c.edge ∧
        (P.openPolar BG u).proj.app _ t = discreteTriangle (𝟙 R) φ := by
  let j := coveredPartι (D := P.polarStack BG) (W := P.bundleStack BG) (P.forgetPolar BG) u
  have hj : ∀ x, (P.forgetPolar BG).left.app (op ⦋1⦌) (j.left.app _ x) =
      (coveredPartι (D := P.bundleStack BG) (W := P.bundleStack BG) (𝟙 _) u).left.app _
        ((Hom.points (P.openForget BG u)).app _ x) := fun x =>
    congrArg (fun q : (P.openPolar BG u).obj ⟶ (P.bundleStack BG).obj => q.left.app _ x)
      (coveredPartMap_ι (P.forgetPolar BG) (Category.comp_id _)).symm
  obtain ⟨t, ht₀, ht₁, ht⟩ := exists_simplex_of_strictPullback
    (ObjectProperty.homMk (P.forgetPolar BG) : P.polarStack BG ⟶ P.bundleStack BG)
    (fun x => @hasCartesianInjections_forgetPolar _ _ _ _ _ _ _ _ P _ ψ hψ x) hφ
    (c.map j.left) (c'.map j.left) hc hc'
    ((hj _).trans ((congrArg _ h).trans (hj _).symm))
  refine ⟨⟨t, mem_fullSubcomplex_of_sides (ht₀ ▸ c'.edge.2) (ht₁ ▸ c.edge.2)⟩,
    Subtype.ext ht₀, Subtype.ext ht₁, ht⟩

/-- **A connection with poles that has none over a larger algebra has none.** -/
theorem factorsOver_toOpenPole [IsAlgClosed k] (hP : P.IsAdapted)
    {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
    {u : ι → (P.bundleStack BG).points _⦋0⦌} (h : P.MeetsLocalSystems BG u)
    (hφ : Function.Injective φ.hom) : FactorsOver φ (toOpenPole h) := by
  obtain ⟨-, -, ψ, hψ⟩ := exists_classifyingData hη
  exact factorsOver_of_zeroLocus (s := P.openZero BG u) (f := P.openForget BG u)
    (g := P.openPolarPart BG u) (a := ObjectProperty.homMk (openRestrictBundle h))
    (P.openZero_openForget BG u) (openRestrict_comm h)
    (isEquivalence_openToZeroLocus h (isEquivalence_toZeroLocus hη hP))
    fun c c' hc hc' hcc' => @exists_simplex_openForget _ _ _ _ _ _ _ _ _ _ _ _ _ _ hφ ψ hψ u _ _ _
      c c' hc hc' hcc'

/-- Local systems lift injections to connections with poles. -/
theorem liftsInjections_toOpenPole [IsAlgClosed k] (hP : P.IsAdapted)
    {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
    {u : ι → (P.bundleStack BG).points _⦋0⦌} (h : P.MeetsLocalSystems BG u) :
    LiftsInjections (Hom.points (pathReplacement.proj (toOpenPole h))) (P.openPole BG u).proj :=
  liftsInjections_of_liftsOver (P.openPole BG u).property fun hφ =>
    (factorsOver_toOpenPole hP hη h hφ).liftsOver

end MainEquivalence
