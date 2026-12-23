/-
The contribution of a curve to a skein-valued count, by its boundary bands.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.BareMap
import Canon.Homfly.FramedAnnulus.SkeinCount.Brane
import Canon.Lemmas.SkeinCount.BoundaryValue
import Canon.Lemmas.SkeinCount.PlaneSkein
import Canon.Lemmas.SkeinCount.Pushed.Linking

/-!
# The contribution of a bare map

A radial brane that is parametrised by a thickened surface gives brane data in the sense of
`SkeinCount.Brane` at each time at which its field has no zeros.  The contribution
`w z^(-χ) a^(u · C) ⟨∂u⟩` of a map to a count for these data is given by its linking numbers and its
boundary bands.

## Main definitions and results

* `SkeinsOnBranes.NodalMap.bareMap`: a map of a surface as a bare map.
* `SkeinsOnBranes.RadialBraneFamily.braneAt`: the brane data at one time.
* `SkeinsOnBranes.NodalMap.IsBoundaryBand.smul_linkClass`: the contribution.
-/

open Set Function Homfly Skein SkeinStructure.BandBridge AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X]

/-- A map which is constant on no component, with its boundary in `L`, **as a bare map**: its nodes
are forgotten. -/
def NodalMap.bareMap (u : NodalMap E X) {L : Set X}
    (hL : MapsTo u.toFun ((𝓡∂ 2).boundary u.carrier) L) (hu : u.IsBare) : SkeinCount.BareMap L where
  carrier := u.carrier
  toFun := u.toFun
  continuous_toFun := u.contMDiff_toFun.continuous
  mapsTo_boundary := hL
  isBare := hu

variable [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] {R : Set ℂ}
  [ConnectedSpace (SkeinCount.thickening R)] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {B : RadialBraneFamily σ (𝓡 3) (SkeinCount.thickening R)} {s : ℝ}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {p₀ : Manifold.OrientedFrameBundle (SkeinCount.thickeningOrientation R)}

/-- **The brane data at the time** `s` of a radial brane whose field has no zeros at this time. -/
def RadialBraneFamily.braneAt (B : RadialBraneFamily σ (𝓡 3) (SkeinCount.thickening R))
    (ho : B.orientation = SkeinCount.thickeningOrientation R)
    (hξ : ∀ m, B.vectorField s m ≠ 0) (hJ : (σ s).IsTamed J)
    (hB : B.IsCompatible s J) (𝔰 : Manifold.SpinStructureB _ p₀) :
    SkeinCount.Brane J (B.map s) 𝔰 where
  field := B.vectorField s
  chain :=
    have h : SkeinCount.IsFourChain J (B.map s) (SkeinCount.thickeningOrientation R)
        (B.vectorField s) B.chainOrientation (B.chainMap s) B.boundaryParam :=
      ho ▸ B.isFourChain hξ hJ hB
    { h with
      carrier := B.Chain
      orientation := B.chainOrientation
      toFun := B.chainMap s
      edge := B.boundaryParam }

/-- **The contribution of a map** to a count, by its linking numbers and its boundary bands. -/
theorem NodalMap.IsBoundaryBand.smul_linkClass [T2Space X] {u : NodalMap E X} (hn : u.nodes = ∅)
    (ht : u.IsTransverse B.toBraneFamily s) {n : ℕ} {b : Fin n → ℝ × ℝ → SkeinCount.thickening R}
    (hb : u.IsBoundaryBand B.toBraneFamily s b) (hw : ∀ p, B.chainWeight p = 1)
    (ho : B.orientation = SkeinCount.thickeningOrientation R)
    (hj : IsPlacement R B.orientation ((↑) : SkeinCount.thickening R → EuclideanSpace ℝ (Fin 3)))
    {hξ : ∀ m, B.vectorField s m ≠ 0}
    {hJ : (σ s).IsTamed J} {hB : B.IsCompatible s J} (ha : B.ambientOrientation =
      SkeinCount.almostComplexOrientation hJ.toIsAlmostComplexStructure)
    (hol : u.IsHolomorphicOn J ((𝓡∂ 2).boundary _)) (𝔰 : Manifold.SpinStructureB _ p₀)
    {D : ClosedLink R} (hD : SkeinCount.IsBoundaryLink (B.map s) (B.vectorField s) u.toFun D)
    (k : ℤ) :
    (HahnSeries.single (-eulerCharacteristic u.carrier) (LaurentPolynomial.C (k : ℚ) *
      LaurentPolynomial.T ((B.braneAt ho hξ hJ hB 𝔰).chain.linkingNumber
        hJ.toIsAlmostComplexStructure u.toFun)) • SkeinCount.linkClass D :
          SkeinCount.CountSkein R) =
      k • planeScalar (-u.smoothedEuler) (u.linkingNumber B s) •
        planeLink hj (OrientedLinkClass.mk b hb.1) := by
  have h1 : u.smoothedEuler = eulerCharacteristic u.carrier := by
    rw [NodalMap.smoothedEuler, hn, Finset.sum_empty, sub_zero]
  have h2 : Finsupp.degree (u.linkingNumber B s) = (B.braneAt ho hξ hJ hB 𝔰).chain.linkingNumber
      hJ.toIsAlmostComplexStructure u.toFun := ht.degree_linkingNumber hξ hJ hB hol hw ha
  rw [← h1, ← h2, planeLink, hb.linkValue_eq hj hD, ← smul_assoc]
  refine congrArg (· • _) (Eq.trans (congrArg (HahnSeries.single _) ?_)
    (map_zsmul (HahnSeries.single.addMonoidHom _) _ _))
  rw [zsmul_eq_mul, ← map_intCast (LaurentPolynomial.C (R := ℚ))]
  rfl

end SkeinsOnBranes
