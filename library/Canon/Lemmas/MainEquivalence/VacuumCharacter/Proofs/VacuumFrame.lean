import Canon.Lemmas.LanglandsStatement.Whittaker.AtlasPoint
import Canon.Lemmas.LanglandsStatement.Whittaker.RootLine
import Canon.Lemmas.MainEquivalence.Atlas.Proofs.VacuumVanishing
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LoopPoints
import Canon.Lemmas.MainEquivalence.VacuumCharacter.NormalisedCharts
import Canon.Lemmas.MainEquivalence.VacuumCharacter.Proofs.OrbitCoefficients
import Canon.Lemmas.MainEquivalence.VacuumCharacter.RhoDegrees
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.PolynomialRoots
import Canon.MainEquivalence.BorelFrame

/-!
# The vacuum coefficient at one point of the curve

The vacuum coefficient of a half-twisted crystal is its coefficient along an atlas of the stack of
bundles with the torus bundle `ρ(ω)`. The bundle of the atlas has a frame on the disc at every
rational point. The universal loop of the Whittaker orbit of `1` changes it into a bundle that maps
to the atlas. So crystals without coefficients there, for the character of the orbit, have no vacuum
coefficient.

## Main definitions and results

* `SatakeTheory.MainEquivalence.framedDisc`: the frame on the disc.
* `SatakeTheory.MainEquivalence.exists_discFrame_vacuum`: the bundle of the atlas with its frame.
* `SatakeTheory.MainEquivalence.isZero_coeff_of_killedAt`: crystals killed at a point.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra HopfAlgebra.BorelTorus
open MonoidalCategory CartesianMonoidalCategory ClassicalLanglands BunUnipotent DerivedGeometry
open LanglandsStatement SatakeTheory.CoarseFunctor MainEquivalence
open scoped TensorProduct Simplicial

namespace SatakeTheory.MainEquivalence

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)

section Frame

variable {ht} {F : SchemeTorsor P.toBorelTorus.torusGroup X} {R₀ R₁ R : CommAlgCat.{u} k}
  {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R} {c : TwoCharts Λ X F R₀ R₁ R a₀ a₁}
  (q : PointParameter ht c.chart₀ c.chart₁) {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}

/-- The frame on the disc of the group bundle of a point with sections. -/
def framedDisc (Y : FramedPoint r c) : DiscFrame ht Y.point.groupPoint where
  hom := BunUnipotent.discFrame q Y.point Y.sect₁
  hom_proj := discFrame_proj q Y.isTransition.lift₁_proj

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- The frame comes from the reduction to the Borel subgroup. -/
theorem isBorelFrame_framedDisc {θ : X.left.Modules} (hF : IsRhoTorsor P.toBorelTorus θ F) {g : ℤ}
    (hθ : θ.HasLineDegree X.hom g) (Y : FramedPoint r c) :
    IsBorelFrame P.toBorelTorus (framedDisc q Y)
      (g • ∑ᶠ l ∈ P.toBorelTorus.positiveCoroots, (l : Λ →+ ℤ)) :=
  ⟨Y.point.borel.torsor, F.pullback (fst X _), Y.point.toGroup, torusPullbackLift Y.point.fixed,
    Y.point.inducesGroup, inducesTorusTorsor_torusPullbackLift Y.point.fixed,
    hF.hasFibreDegree hθ _, q.disc _ ≫ Y.sect₁, Category.assoc _ _ _⟩

end Frame

open scoped MonObj in
omit [CharZero k] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- A root over a bundle with a frame, over what the trivial loop makes of its restriction. -/
theorem exists_regluedRoot_one {L : StackLine (bunStack X (hopfGroup k H))}
    (b : (squareRootGerbe L).obj) (r : DiscFrame ht ((squareRootGerbeProj L).obj b)) :
    ∃ c : RegluedRoot L r.offPoint (𝟙 r.offPoint.algebra) (loopSection k H r.offPoint.algebra 1),
      c.point = b :=
  ⟨⟨b, .ofHom (𝟙 r.offPoint) ((Glueing.ofFrame (C := pointCover ht)
    ((squareRootGerbeProj L).obj b) r.hom r.hom_proj).reframe 1
      (by rw [MonObj.comp_one, loopSection_one]; rfl)), 𝟙 ((squareRootGerbeProj L).obj b),
        IsIso.id ((squareRootGerbeProj L).obj b).algebra⟩, rfl⟩

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {L : StackLine (bunStack X (hopfGroup k H))} (hG : IsReductive k H) {ι Z : Type u} [Finite ι]
  [AddCommGroup Z] {D : CellDatum k H ι Λ Z} {b : D.P.Base} (hD : D.torus = P.torus)
  (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i) (hb : P.HasBasedRootDatum D.P b) {θ : X.left.Modules}
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  (hcoeff : IsVacuumCoefficient P θ coeff)

include hG hD hlpos hb hθω hcoeff in
/-- The bundle of an atlas with its frame on the disc, and roots over it and over the bundle that
the universal loop of the orbit of `1` makes of it. -/
theorem exists_vacuumFrame :
    ∃ (E : BunPoint X (hopfGroup k H)) (r : DiscFrame ht E)
      (_ : Algebra.Smooth k r.offPoint.algebra)
      (c₀ : RegluedRoot L r.offPoint (𝟙 _) (loopSection k H _ 1))
      (c₁ : RegluedRoot L r.offPoint (toOrbit D b b.height 0 E.algebra)
        (loopSection k H _ (D.orbitLoop b b.height 0 E.algebra)))
      (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj c₀.point))
      (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj c₁.point)),
      (∀ g : ℤ, θ.HasLineDegree X.hom g → IsBorelFrame P.toBorelTorus r
        (g • ∑ᶠ l ∈ P.toBorelTorus.positiveCoroots, (l : Λ →+ ℤ))) ∧
      ∀ (c : RegluedRoot L r.offPoint (toOrbit D b b.height 0 E.algebra)
        (loopSection k H _ (D.orbitLoop b b.height 0 E.algebra)))
        (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj c.point))
        (T : StableHomotopy (isStableCategory_halfTwisted L)),
        IsZero ((c.coefficient (D.orbitCharacter b b.height 0 E.algebra)).obj T) →
          IsZero ((StableHomotopy.map (isStableCategory_halfTwisted L)
            (Prestack.isStableCategory_qcoh _) coeff).obj T) := by
  classical
  refine by_contra fun hcon ↦ ?_
  obtain ⟨F, χ, e, d, V, _, i, hF, hχ, he, -, htw⟩ := hcoeff
  obtain ⟨deg, hA, -⟩ := P.toBorelTorus.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨r, hr⟩ := P.toBorelTorus.exists_torusRetraction hinj hA
  obtain ⟨R₀, R₁, R, a₀, a₁, c, q, ξ, a, l, j, κ, ha, hκ, hl, hl₁, hval⟩ :=
    exists_normalisedCharts ht hθω hF hχ.isRootCharacter hG hr hD hlpos hb
  obtain ⟨n, N, y, hy, hpairs⟩ := BunUnipotentPoint.exists_atlasPoint_curve hG P.toBorelTorus X F
  obtain ⟨Y, rfl⟩ := FramedPoint.exists_point_eq (r := r) (c := c) hA hinj hr y
  have hs : Algebra.Smooth k Y.point.borel.algebra := by
    rw [hy]
    exact ⟨inferInstance, inferInstance⟩
  have hs' : Algebra.Smooth k ((squareRootGerbe L).p.obj (unipotentRoot i Y.point)) := hs
  have hpos (j) (hj : j ∈ D.lpos) : D.P.root j ∈ P.positiveRoots :=
    (hb.isReduced_and_positiveRoots_eq hG).2 ▸ Set.mem_image_of_mem _ ((hlpos j).1 hj)
  have hw := FramedPoint.exists_regluedRoot hG hD hpos hlpos ha j hκ hl hl₁ hr i Y fun ε hε ↦
    ClassicalPrestack.exists_comp_eq_id (X := bunUnipotentStack P.toBorelTorus X F) hpairs ε hε
  obtain ⟨w, hw, hT⟩ := hw
  obtain ⟨c₀, hc₀⟩ := exists_regluedRoot_one (ht := ht) (unipotentRoot i Y.point) (framedDisc q Y)
  have hs₀ : Algebra.Smooth k ((squareRootGerbe L).p.obj c₀.point) := by
    rw [hc₀]
    exact hs'
  have e₀ : Y.point.borel.algebra ≃+* MvPolynomial (Fin n) k :=
    (CommAlgCat.algEquivOfIso (eqToIso hy)).toRingEquiv
  have e₁ : MvPolynomial (D.OrbitIndex b b.height 0) Y.point.borel.algebra ≃+*
      MvPolynomial (D.OrbitIndex b b.height 0 ⊕ Fin n) k :=
    (MvPolynomial.mapEquiv _ e₀).trans (MvPolynomial.sumRingEquiv k _ _).symm
  have hval' := hval Y.point Y.sect₀ Y.sect₁ Y.transition Y.isTransition
  refine hcon ⟨Y.point.groupPoint, framedDisc q Y, hs, c₀, w, hs₀, hw, fun g hg ↦
    isBorelFrame_framedDisc q hF hg Y, fun c' hc' T hT' ↦ ?_⟩
  obtain ⟨m⟩ := RegluedRoot.nonempty_coefficient_iso w c' e₁
    (D.orbitCharacter b b.height 0 Y.point.borel.algebra)
  refine isZero_coeff_of_isZero_coefficient i he htw (isFreeAtlas hpairs) ?_
  rw [hval']
  exact hT T (hT'.of_iso (m.app T))

include hG hD hlpos hb hθω hcoeff in
/-- **The vacuum coefficient at one point of the curve**: there is a bundle with a frame on the
disc, from a reduction to the Borel subgroup, so that the vacuum coefficient of a crystal vanishes
if its coefficient at the bundle changed by the universal loop of the orbit of `1` does. -/
theorem exists_discFrame_vacuum {g : ℤ} (hθ : θ.HasLineDegree X.hom g) :
    ∃ (E : BunPoint X (hopfGroup k H)) (r : DiscFrame ht E)
      (_ : Algebra.Smooth k r.offPoint.algebra)
      (c₀ : RegluedRoot L r.offPoint (𝟙 _) (loopSection k H _ 1)),
      IsBorelFrame P.toBorelTorus r (g • ∑ᶠ l ∈ P.toBorelTorus.positiveCoroots, (l : Λ →+ ℤ)) ∧
      Algebra.Smooth k ((squareRootGerbe L).p.obj c₀.point) ∧
      ∀ (c : RegluedRoot L r.offPoint (toOrbit D b b.height 0 E.algebra)
        (loopSection k H _ (D.orbitLoop b b.height 0 E.algebra)))
        (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj c.point))
        (T : StableHomotopy (isStableCategory_halfTwisted L)),
        IsZero ((c.coefficient (D.orbitCharacter b b.height 0 E.algebra)).obj T) →
          IsZero ((StableHomotopy.map (isStableCategory_halfTwisted L)
            (Prestack.isStableCategory_qcoh _) coeff).obj T) := by
  have h := exists_vacuumFrame ht hG hD hlpos hb hθω hcoeff
  obtain ⟨E, r, hs, c₀, -, hs₀, -, hr, hc⟩ := h
  exact ⟨E, r, hs, c₀, hr g hθ, hs₀, hc⟩

variable {ht}

include hG hD hlpos hb hθω hcoeff in
/-- **What is killed at a point of the curve has no vacuum coefficient.** -/
theorem isZero_coeff_of_killedAt {T : StableHomotopy (isStableCategory_halfTwisted L)}
    (hT : killedAt L ht D b b.height T) :
    IsZero ((StableHomotopy.map (isStableCategory_halfTwisted L)
      (Prestack.isStableCategory_qcoh (Prestack.point k)) coeff).obj T) := by
  have h := exists_vacuumFrame ht hG hD hlpos hb hθω hcoeff
  obtain ⟨E, r, hs, -, c, -, hs', -, hc⟩ := h
  exact hc c hs' T (hT r.offPoint hs c hs')

end SatakeTheory.MainEquivalence

end
