import Canon.Bridge.Proofs.InfinityCat.PerfectPushforward
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LocalSystemsPerfectReductive
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.SpectrumFunctions
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.SystemFamilies
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.AffineSheaves.Pushforward

/-!
# Affine families of local systems

A torsor with connection over an algebra `R` gives a map from the spectrum of `R` to the stack of
local systems.

## Main results

* `SatakeTheory.MainEquivalence.exists_affineFamily_map_point`: points of prestacks.
* `SatakeTheory.MainEquivalence.exists_affineFamily`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite ClassicalLanglands LanglandsStatement
  DerivedGeometry InfinityCat SSet SatakeTheory.CoarseFunctor LanglandsSpectral
  DerivedGeometry.Prestack

namespace SatakeTheory.MainEquivalence

/-- **Points over ordinary algebras give families** on prestacks with compactly generated
sheaves. -/
theorem exists_affineFamily_map_point {k : Type u} [Field k] [CharZero k] {Y : Prestack k}
    (hY : InfinityCat.IsCompactlyGenerated.{u} (QCoh Y : SSet.{u + 1})) {R : Type u} [CommRing R]
    [Algebra k R] {y : Y.points _⦋0⦌} (hy : Y.proj.app _ y =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ (.of k R))) :
    ∃ F : AffineFamily Y R, (Prestack.Hom.points F.map).app _ F.point = y := by
  let B := (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ (.of k R))
  have hx : IsStronglyInitial (Prestack.Spec.identityPoint B) :=
    HomInitial.isStronglyInitial_identity _
  obtain ⟨f₀, hf₀, hf⟩ := Y.property.exists_map_of_isStronglyInitial (Prestack.Spec B).proj hx y
    (hy.trans (Prestack.Spec.proj_identityPoint _).symm)
  let f : Prestack.Spec B ⟶ Y := ObjectProperty.homMk (Over.homMk f₀ hf₀)
  have := quasicategory_dgAlgebra k
  have hS := isStableCategory_qcoh (Prestack.Spec B)
  have hY' := isStableCategory_qcoh Y
  have hB := Prestack.Spec.proj_identityPoint B
  obtain ⟨w, hw, hwR⟩ := Tori.exists_dgPoint_of_isStronglyInitial hx hB
  obtain ⟨G, ⟨adj⟩⟩ := InfinityCat.IsCompactlyGenerated.exists_adjunction
    (K := ⟨(QCoh Y : SSet.{u + 1}), hY'.quasicategory⟩)
    (L := ⟨(QCoh (Prestack.Spec B) : SSet.{u + 1}), hS.quasicategory⟩) hY
    (RankOne.DerivedGeometry.Prestack.isCompactlyGenerated_of_isStronglyInitial hw)
    (ObjectProperty.homMk (underlyingPullback f))
    (preservesSmallColimits_underlyingPullback_field f)
  obtain ⟨φ⟩ := nonempty_functions hx hB
  let a : hoPull f ⊣ StableHomotopy.map hS hY' G.hom := adj.homotopyCategoryAdjunction
  exact ⟨⟨_, _, hx, hB, f, _, a, φ⟩, hf⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  (hη : IsClassifyingStack k H η)

include hH hη

/-- **Local systems give families.** -/
theorem exists_affineFamily (φ : SystemMap H X BG)
    (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) :
    ∃ F : AffineFamily (localSystems X BG) A.toBunPoint.algebra, F.IsGivenBy φ A := by
  have := hH.1
  let y : (localSystems X BG).points _⦋0⦌ := φ.left.app (op ⦋0⦌) (nerveEquiv.symm ⟨A, trivial⟩)
  have hy : (localSystems X BG).proj.app _ y = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (.of k A.toBunPoint.algebra)) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w φ) (op ⦋0⦌)) _
  obtain ⟨F, hF⟩ := exists_affineFamily_map_point
    (isPerfectArtinStack_localSystems (X := X) hH hη).2.1 hy
  have h {z : (localSystems X BG).points _⦋0⦌} (hz : z = y) : ∃ E : Edge z y, IsInvertibleEdge E :=
    hz ▸ ⟨_, isInvertibleEdge_id _⟩
  exact ⟨F, h hF⟩

end SatakeTheory.MainEquivalence
