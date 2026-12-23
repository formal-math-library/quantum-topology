import Canon.Lemmas.MainEquivalence.Atlas.Proofs.VacuumAtlas
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.TwistCalculus
import Canon.Lemmas.MainEquivalence.VacuumCharacter.FreeCoproducts
import Canon.Lemmas.MainEquivalence.VacuumCharacter.MovedPoints
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.KilledAt

/-!
# Coefficients at points of `Bun_N` and on orbits of loops

Let a point of `Bun_N` with fixed torus bundle be a retract of every point that maps onto it, for
example the point of an atlas. The universal loop of the Whittaker orbit of `1` at a rational point
of the curve changes its group bundle. If the coefficient of a half-twisted crystal at the changed
bundle is zero, for the character of the orbit, then so is the coefficient at the point, for the sum
of the linear forms of the simple roots.

## Main results

* `SatakeTheory.MainEquivalence.isZero_coefficient_unipotentRoot`: two points of `Bun_N`.
* `SatakeTheory.MainEquivalence.FramedPoint.exists_regluedRoot`: the changed bundle.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra HopfAlgebra.BorelTorus
open PositiveGradedBialgebra ClassicalLanglands BunUnipotent DerivedGeometry
open LanglandsStatement SatakeTheory.CoarseFunctor
open Multiplicative (ofAdd)
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

section Coefficients

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
  {X : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.toBorelTorus.torusGroup X}
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {L : StackLine (bunStack X (hopfGroup k H))} {M : ModuleCat.{u} k} [Module.Invertible k M]
  (j : StackLine.Iso ((StackLine.constant (bunUnipotentStack P.toBorelTorus X F) M).tensor
    (StackLine.constant (bunUnipotentStack P.toBorelTorus X F) M))
      (L.pullback (bunUnipotentToBunGroup P.toBorelTorus X F)))

/-- **Coefficients at two points of `Bun_N`**: if the first is a retract of the second, coefficients
along the second that vanish make those at the first vanish. -/
theorem isZero_coefficient_unipotentRoot {y y' : BunUnipotentPoint P.toBorelTorus X F}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj (unipotentRoot j y))]
    [Algebra.Smooth k ((squareRootGerbe L).p.obj (unipotentRoot j y'))]
    (φ : y ⟶ y') (ε : y' ⟶ y) (h : φ ≫ ε = 𝟙 y)
    (π : (squareRootGerbe L).p.obj (unipotentRoot j y) →ₐ[k]
      (squareRootGerbe L).p.obj (unipotentRoot j y'))
    {ψ : (squareRootGerbe L).p.obj (unipotentRoot j y)}
    {χ : (squareRootGerbe L).p.obj (unipotentRoot j y')} (hψ : φ.borel.map ψ = χ + π ψ)
    {T : StableHomotopy (Prestack.isStableCategory_qcoh (squareRootGerbe L).deRham)}
    (hT : IsZero ((Joint.coefficient (unipotentRoot j y') π χ).obj T)) :
    IsZero ((Joint.coefficient (unipotentRoot j y) (Algebra.ofId k _) ψ).obj T) := by
  let G := rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) j
  have e : (squareRootGerbe L).p.map (G.map φ) = φ.borel.map := φ.group_map
  have hε : ((squareRootGerbe L).p.map (G.map ε)).hom.comp
      ((squareRootGerbe L).p.map (G.map φ)).hom = AlgHom.id k _ := by
    let K := G.toFunctor ⋙ (squareRootGerbe L).p
    exact congrArg CommAlgCat.Hom.hom ((K.map_comp φ ε).symm.trans
      ((congrArg K.map h).trans (K.map_id y)))
  obtain ⟨ρ⟩ := Joint.nonempty_retract_coefficient (G.map φ) (Algebra.ofId k _) (π := π)
    (Subsingleton.elim _ _) hε (ψ := ψ) (χ := χ) (by rw [e]; exact hψ) T
  let K := Joint.exponentialTwist ψ ⋙ Joint.directImage (Algebra.ofId k _)
  exact (K.map_isZero hT).of_mono ρ.i

variable [IsSmoothProjectiveCurve X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t}

/-- Coefficients at a point of `Bun_N` and at the bundle that a loop makes of it. -/
theorem exists_regluedRoot_of_glueing {y y' : BunUnipotentPoint P.toBorelTorus X F}
    {s : (pointCover ht).disc.obj (.op y.borel.algebra) ⟶ y.groupPoint.torsor.tot}
    {hs : s ≫ y.groupPoint.torsor.proj = (pointCover ht).discMap.app (.op y.borel.algebra)}
    {B : CommAlgCat.{u} k} [Algebra.Smooth k B] {f : y.borel.algebra ⟶ B}
    {g : (pointCover ht).meet.obj (.op B) ⟶ hopfGroup k H}
    (E : Glueing (((OffPoint.ofFrame y.groupPoint s hs).push f).move g))
    (v : E.toBun ⟶ y'.groupPoint) (hv : IsIso v.map) {φ : y ⟶ y'} {ε : y' ⟶ y} (h : φ ≫ ε = 𝟙 y)
    [Algebra.Smooth k (OffPoint.ofFrame (C := pointCover ht) y.groupPoint s hs).algebra]
    [Algebra.Smooth k ((squareRootGerbe L).p.obj (unipotentRoot j y))]
    {ψ : y.borel.algebra} {χ : B} (hψ : φ.borel.map ψ = v.map (χ + f ψ)) :
    ∃ (w : RegluedRoot L (OffPoint.ofFrame y.groupPoint s hs) f g)
      (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj w.point)),
      ∀ T, IsZero ((w.coefficient χ).obj T) → IsZero ((Joint.coefficient (X := squareRootGerbe L)
        (unipotentRoot j y) (Algebra.ofId k _) ψ).obj ((ofHalfTwisted L).obj T)) := by
  have hs' : Algebra.Smooth k ((squareRootGerbe L).p.obj (unipotentRoot j y')) := by
    have e : B ≃ₐ[k] y'.groupPoint.algebra := CommAlgCat.algEquivOfIso (@asIso _ _ _ _ v.map hv)
    exact Algebra.Smooth.of_equiv e
  exact ⟨⟨unipotentRoot j y', E, v, hv⟩, hs', fun T hT ↦ isZero_coefficient_unipotentRoot j φ ε h
    (f ≫ v.map).hom (χ := v.map.hom χ) (hψ.trans (map_add v.map.hom _ _)) hT⟩

end Coefficients

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ} (hG : IsReductive k H) {ι Z : Type u}
  [AddCommGroup Z] [Finite ι] {D : CellDatum k H ι Λ Z} {b : D.P.Base} (hD : D.torus = P.torus)
  (hpos : ∀ i ∈ D.lpos, D.P.root i ∈ P.positiveRoots) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.toBorelTorus.torusGroup X} {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
  {R₀ R₁ R : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R} {c : TwoCharts Λ X F R₀ R₁ R a₀ a₁}
  {q : PointParameter ht c.chart₀ c.chart₁} {l : P.simpleRoots → Module.Dual k R}
  {ξ a : P.simpleRoots → H ⧸ P.borel} (ha : ∀ β, IsSimpleRootCoordinate P β.1 (ξ β) (a β))
  (i : P.simpleRoots ≃ b.support) {κ : P.simpleRoots → k}
  (hκ : ∀ β, D.HasRootValue P (a β) (i β) (κ β))
  (hl : ∀ α o₀ o₁, l α (a₀ o₀ - c.point (ofAdd α.1) * a₁ o₁) = 0)
  (hl₁ : ∀ β, κ β * l β (c.point (ofAdd β.1) * ((c.isUnit_parameter q).unit⁻¹ : Rˣ)) = 1)
  {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {L : StackLine (bunStack X (hopfGroup k H))} {M : ModuleCat.{u} k} [Module.Invertible k M]
  (j : StackLine.Iso ((StackLine.constant (bunUnipotentStack P.toBorelTorus X F) M).tensor
    (StackLine.constant (bunUnipotentStack P.toBorelTorus X F) M))
      (L.pullback (bunUnipotentToBunGroup P.toBorelTorus X F)))

include hG hD hpos hlpos ha hκ hl hl₁ hr in
/-- **Coefficients at a point of `Bun_N` and on the orbit of `1`**: those at the point vanish if
those at the bundle changed by the universal loop do. -/
theorem FramedPoint.exists_regluedRoot (Y : FramedPoint r c)
    [Algebra.Smooth k Y.point.borel.algebra]
    (hY : ∀ {y : BunUnipotentPoint P.toBorelTorus X F} (ε : y ⟶ Y.point),
      Function.Surjective ε.borel.map → ∃ φ : Y.point ⟶ y, φ ≫ ε = 𝟙 Y.point)
    [Algebra.Smooth k ((squareRootGerbe L).p.obj (unipotentRoot j Y.point))] :
    ∃ (v : RegluedRoot L (OffPoint.ofFrame Y.point.groupPoint (discFrame q Y.point Y.sect₁)
        (discFrame_proj q Y.isTransition.lift₁_proj)) (toOrbit D b b.height 0 Y.point.borel.algebra)
          (loopSection k H _ (D.orbitLoop b b.height 0 Y.point.borel.algebra)))
      (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj v.point)),
      ∀ T, IsZero ((v.coefficient (D.orbitCharacter b b.height 0 Y.point.borel.algebra)).obj T) →
        IsZero ((Joint.coefficient (X := squareRootGerbe L) (unipotentRoot j Y.point)
          (Algebra.ofId k _) (transitionForm l a Y.transition)).obj ((ofHalfTwisted L).obj T)) := by
  have h := Y.exists_orbitMove hG hD hpos hlpos ha i hκ hl hl₁ hr
  let B := MvPolynomial (D.OrbitIndex b b.height 0) Y.point.borel.algebra
  have : Algebra.Smooth Y.point.borel.algebra B := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth k B := .comp k Y.point.borel.algebra B
  obtain ⟨Y', E, v, hv, ⟨ε, hε⟩, hχ⟩ := h
  exact (hY ε hε).elim fun φ hφ ↦ exists_regluedRoot_of_glueing j E v hv hφ (hχ φ)

end SatakeTheory.MainEquivalence

end
