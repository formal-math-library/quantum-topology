import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.ConnectiveCover
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.GluedClasses
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.UnitFactors

/-!
# Values that differ by crystals on the curve

Let two affine opens cover the curve.  If the values of two monoidal functors to half-twisted
sheaves at an irreducible representation and at its dual differ over both opens by connective
crystals, they differ by a connective crystal on the curve.

## Main definitions and results

* `SatakeTheory.OneLabelFunctor.IsFullyFaithfulIn`: full faithfulness over an open.
* `SatakeTheory.LocalHecke.classIn_eq_mul_of_le`: restriction to a smaller open.
* `SatakeTheory.LocalHecke.exists_stepClass_eq_mul`: gluing of factors.
* `SatakeTheory.LocalHecke.exists_factors_of_cover`
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Simplicial Limits MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory
open DerivedGeometry.ClassicalPrestack (restrictPointsLift)
open LanglandsTheory.CrystalPoint (openDeRham)
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

open LocalHecke

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [InnerFibration (automorphicFamily.proj k H X)] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {F G : OneLabelFunctor (FDComod.{u, u} k A) (twistedIndex k H X)}

namespace OneLabelFunctor

variable (F) in
/-- A functor of one label is full and faithful over an open. -/
def IsFullyFaithfulIn (U : X.left.Opens) : Prop :=
  ∀ V W : FDComod.{u, u} k A, Function.Bijective fun f : V ⟶ W =>
    (crystalsIn hL U).map (F.toFiber.map f)

variable {hL} in
/-- Automorphisms of a value over an open extend to the curve. -/
theorem IsFullyFaithfulIn.exists_mapIso_eq {U : X.left.Opens} (hF : F.IsFullyFaithfulIn hL U)
    {V : FDComod.{u, u} k A}
    (a : (crystalsIn hL U).obj (F.toFiber.obj V) ≅ (crystalsIn hL U).obj (F.toFiber.obj V)) :
    ∃ b : F.toFiber.obj V ≅ F.toFiber.obj V, (crystalsIn hL U).mapIso b = a := by
  let T := F.toFiber ⋙ crystalsIn hL U
  have : T.Full := ⟨fun f => (hF _ _).2 f⟩
  have : T.Faithful := ⟨fun h => (hF _ _).1 h⟩
  exact ⟨F.toFiber.mapIso (T.preimageIso a), Iso.ext (T.map_preimage a.hom)⟩

end OneLabelFunctor

namespace LocalHecke

/-- Products with classes of the curve over an open restrict to smaller opens. -/
theorem classIn_eq_mul_of_le {U V : X.left.Opens} (hUV : U ≤ V)
    {y z : (twistedIndex k H X).Fiber (steps 1)}
    {c : SheafClasses (CrystalPoint.schemePrestack X).deRham}
    (h : classIn hL V z = pullbackClass (curveIn hL V) (pullbackClass (openDeRham V) c) *
      classIn hL V y) :
    classIn hL U z = pullbackClass (curveIn hL U) (pullbackClass (openDeRham U) c) *
      classIn hL U y := by
  have key (V : X.left.Opens) : pullbackClass (ClassicalPrestack.deRhamMap (chainsInι hL V))
      (pullbackClass (ClassicalPrestack.deRhamMap (stepPoint hL)) c *
        sheafClass ((stepCrystals hL).obj y).as.as) =
          pullbackClass (curveIn hL V) (pullbackClass (openDeRham V) c) * classIn hL V y := by
    rw [map_mul, pullbackClass_pullbackClass, pullbackClass_pullbackClass, curveIn_comp]
    exact congrArg _ (pullbackClass_sheafClass _ _)
  let t : (chainsIn hL U).deRham ⟶ (chainsIn hL V).deRham := ClassicalPrestack.deRhamMap
    (restrictPointsLift (chainsInι hL U) fun a i => (a.property i).trans fun _ h => hUV h)
  have ht (m) : pullbackClass t (pullbackClass (ClassicalPrestack.deRhamMap (chainsInι hL V)) m) =
      pullbackClass (ClassicalPrestack.deRhamMap (chainsInι hL U)) m :=
    pullbackClass_pullbackClass _ _ _
  have h := congrArg (pullbackClass t) ((pullbackClass_sheafClass _ _).trans (h.trans (key V).symm))
  exact (pullbackClass_sheafClass _ _).symm.trans ((ht _).symm.trans
    (h.trans ((ht _).trans (key U))))

/-- **Gluing factors over two affine opens.** -/
theorem exists_stepClass_eq_mul {V₁ V₂ : X.left.Opens} (hV : V₁ ⊔ V₂ = ⊤) (h₁ : IsAffineOpen V₁)
    (h₂ : IsAffineOpen V₂) {y z : (twistedIndex k H X).Fiber (steps 1)}
    {c d : SheafClasses (CrystalPoint.schemePrestack X).deRham}
    (hc : pullbackClass (openDeRham V₁) c ∈ Tori.connectiveClasses _)
    (hd : pullbackClass (openDeRham V₂) d ∈ Tori.connectiveClasses _)
    (hcz : classIn hL V₁ z =
      pullbackClass (curveIn hL V₁) (pullbackClass (openDeRham V₁) c) * classIn hL V₁ y)
    (hdz : classIn hL V₂ z =
      pullbackClass (curveIn hL V₂) (pullbackClass (openDeRham V₂) d) * classIn hL V₂ y)
    (hcd : pullbackClass (openDeRham (V₁ ⊓ V₂)) c = pullbackClass (openDeRham (V₁ ⊓ V₂)) d)
    (haut : ∀ a : (crystalsIn hL (V₁ ⊓ V₂)).obj z ≅ (crystalsIn hL (V₁ ⊓ V₂)).obj z,
      ∃ b : z ≅ z, (crystalsIn hL (V₁ ⊓ V₂)).mapIso b = a) :
    ∃ c ∈ Tori.connectiveClasses (LanglandsStatement.schemeDeRham X),
      stepClass hL z = pullbackClass (kindCurve hL true) c * stepClass hL y := by
  have key (U : X.left.Opens) (y) : classIn hL U y =
      sheafClass ((hoPullback (chainsInι hL U)).obj ((stepCrystals hL).obj y)).as.as := rfl
  rw [key, key] at hcz hdz
  obtain ⟨c₀, e₁, e₂, h⟩ := exists_gluedClass hL hV h₁ h₂ hcz hdz ⟨c, rfl, d, rfl, hcd⟩ fun a =>
    (haut a).imp' (stepCrystals hL).mapIso fun _ h => h
  exact ⟨c₀, mem_connectiveClasses_of_cover hV (e₁ ▸ hc) (e₂ ▸ hd), (stepClass_eq_mul_iff hL).2 h⟩

variable [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  (hA : IsCoCartesianFibration (automorphicFamily.proj k H X)) [ConnectedSpace (PrimeSpectrum A)]
  (hHd : HopfAlgebra.IsReductive k A) (e : F.toFiber.obj (𝟙_ _) ≅ G.toFiber.obj (𝟙_ _))
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k A (Module.Dual ℤ Λ)}
  (hF : F.HasWeights P Pd) (hG : G.HasWeights P Pd)
  (hcan : Function.Injective fun c : SheafClasses (LanglandsStatement.schemeDeRham X) =>
    pullbackClass (kindCurve hL true) c * stepClass hL (G.toFiber.obj (𝟙_ _)))

include hH hA hHd e hF hG hcan

/-- **Factors over two affine opens** at an irreducible representation and at its dual give factors
on the curve. -/
theorem exists_factors_of_cover {V₁ V₂ : X.left.Opens} (hV : V₁ ⊔ V₂ = ⊤) (h₁ : IsAffineOpen V₁)
    (h₂ : IsAffineOpen V₂) (h₁₂ : IsAffineOpen (V₁ ⊓ V₂)) {x : testScheme (CommAlgCat.of k k) ⟶ X}
    (hx : Set.range x.left ⊆ (V₁ ⊓ V₂ : X.left.Opens)) (hF₁ : F.IsFullyFaithfulIn hL V₁)
    (hF₂ : F.IsFullyFaithfulIn hL V₂) (hF₁₂ : F.IsFullyFaithfulIn hL (V₁ ⊓ V₂))
    (hG₁₂ : G.IsFullyFaithfulIn hL (V₁ ⊓ V₂)) {V : FDComod.{u, u} k A} [Simple V] [HasRightDual V]
    (hloc : ∀ U, U = V₁ ∨ U = V₂ → ∀ W : FDComod.{u, u} k A, W = V ∨ W = (Vᘁ : FDComod.{u, u} k A) →
      ∃ c : SheafClasses (CrystalPoint.schemePrestack X).deRham,
        pullbackClass (openDeRham U) c ∈ Tori.connectiveClasses _ ∧ classIn hL U (F.toFiber.obj W) =
          pullbackClass (curveIn hL U) (pullbackClass (openDeRham U) c) *
            classIn hL U (G.toFiber.obj W)) :
    (∃ c ∈ Tori.connectiveClasses (LanglandsStatement.schemeDeRham X),
      stepClass hL (F.toFiber.obj V) =
        pullbackClass (kindCurve hL true) c * stepClass hL (G.toFiber.obj V)) ∧
    ∃ c ∈ Tori.connectiveClasses (LanglandsStatement.schemeDeRham X),
      stepClass hL (G.toFiber.obj V) =
        pullbackClass (kindCurve hL true) c * stepClass hL (F.toFiber.obj V) := by
  have hmul {U : X.left.Opens} (hU : IsAffineOpen U) (hxU : V₁ ⊓ V₂ ≤ U)
      (hff : F.IsFullyFaithfulIn hL U) {c d : SheafClasses (CrystalPoint.schemePrestack X).deRham}
      (hc) (hd) : pullbackClass (openDeRham U) c * pullbackClass (openDeRham U) d = 1 :=
    (map_mul _ _ _).symm.trans (pullbackClass_mul_eq_one (V := V) (c := c) (d := d) hL hH hA hHd e
      hF hG hcan hU (hx.trans hxU) hff hc hd)
  obtain ⟨c₁, hc₁, hc₁'⟩ := hloc V₁ (.inl rfl) V (.inl rfl)
  obtain ⟨c₂, hc₂, hc₂'⟩ := hloc V₂ (.inr rfl) V (.inl rfl)
  obtain ⟨d₁, hd₁, hd₁'⟩ := hloc V₁ (.inl rfl) _ (.inr rfl)
  obtain ⟨d₂, hd₂, hd₂'⟩ := hloc V₂ (.inr rfl) _ (.inr rfl)
  have hinv {U : X.left.Opens} {c d : SheafClasses (CrystalPoint.schemePrestack X).deRham}
      (h : pullbackClass (openDeRham U) c * pullbackClass (openDeRham U) d = 1)
      (hc : classIn hL U (F.toFiber.obj V) = pullbackClass (curveIn hL U)
        (pullbackClass (openDeRham U) c) * classIn hL U (G.toFiber.obj V)) :
      classIn hL U (G.toFiber.obj V) = pullbackClass (curveIn hL U)
        (pullbackClass (openDeRham U) d) * classIn hL U (F.toFiber.obj V) := by
    rw [hc, ← mul_assoc, ← map_mul, mul_comm (pullbackClass _ d), h, map_one, one_mul]
  -- the factors agree over the intersection, as both are inverse to those at the dual
  have hres {c d} (hc) (hd) := hmul h₁₂ le_rfl hF₁₂ (c := c) (d := d) hc hd
  have r₁ := classIn_eq_mul_of_le hL (U := V₁ ⊓ V₂) inf_le_left hc₁'
  have r₂ := classIn_eq_mul_of_le hL (U := V₁ ⊓ V₂) inf_le_left hd₁'
  have e₁₁ := hres r₁ r₂
  have e₁₂ := hres r₁ (classIn_eq_mul_of_le hL inf_le_right hd₂')
  have e₂₁ := hres (classIn_eq_mul_of_le hL inf_le_right hc₂') r₂
  exact ⟨exists_stepClass_eq_mul hL hV h₁ h₂ hc₁ hc₂ hc₁' hc₂'
      (left_inv_eq_right_inv e₁₁ ((mul_comm _ _).trans e₂₁)) hF₁₂.exists_mapIso_eq,
    exists_stepClass_eq_mul hL hV h₁ h₂ hd₁ hd₂ (hinv (hmul h₁ inf_le_left hF₁ hc₁' hd₁') hc₁')
      (hinv (hmul h₂ inf_le_right hF₂ hc₂' hd₂') hc₂')
      (left_inv_eq_right_inv ((mul_comm _ _).trans e₁₁) e₁₂) hG₁₂.exists_mapIso_eq⟩

end LocalHecke

end SatakeTheory

end
