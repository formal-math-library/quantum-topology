import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Proofs.NilpotentCovectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SmoothPullbacks
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Graphs.GraphPoint
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.IsolatedCovectors
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.LatticeTangents
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.ModifiedCovectors
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.SingledSources
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.TrivialModifications
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.ValueCovectors
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.VersalCovectors

/-!
# Eigenobjects have nilpotent covectors

A half-twisted crystal with an action of a ring may have values, under functors that are given by
modifications, whose covectors are constant along the curve.  If there is such a functor for each
dominant weight, the covectors of the crystal are nilpotent.  For a covector that is not nilpotent
singles out a general modification for some weight; its covector of the parameters of a versal
bundle is characteristic for the value, but it is not constant along the curve.

## Main results

* `SatakeTheory.HeckeSlices.exists_hasModifiedValues_of_hasConstantCovectors`: constant covectors are
  those of the trivial modification.
* `SatakeTheory.HeckeSlices.isNilpotent_of_hasModifiedCovectors`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open LanglandsStatement.PuncturedDiscData DerivedGeometry
open DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor
open SatakeTheory.Transforms SatakeTheory.OpenWindow SatakeTheory.MainEquivalence
open LanglandsTheory.RanTuples (Labels)
open scoped LaurentSeries PowerSeries

namespace SatakeTheory.HeckeSlices

/-- A residue form with the values of one for the trivial loop kills the velocity of the loop. -/
theorem eq_zero_of_eq_one {k H K : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing K]
    [Algebra k K] {θ₁ θ₂ : tangentSpace k H K⸨X⸩ →+ K} {g : LoopGroup k H K} (ι : K →ₐ[k] K⸨X⸩)
    (h : θ₁ (tangentAdjoint (1 : LoopGroup k H K)⁻¹
      (0 - ι 1 • velocity (LaurentSeries.derivationT k K) (1 : LoopGroup k H K))) =
        θ₂ (tangentAdjoint g⁻¹ (0 - ι 1 • velocity (LaurentSeries.derivationT k K) g))) :
    θ₂ (tangentAdjoint g⁻¹ (velocity (LaurentSeries.derivationT k K) g)) = 0 := by
  have h₁ : velocity (LaurentSeries.derivationT k K) (1 : LoopGroup k H K) = 0 := by
    have h₂ := velocity_mul (LaurentSeries.derivationT k K) (1 : LoopGroup k H K) 1
    rwa [mul_one, tangentAdjoint_one, LinearMap.id_apply, left_eq_add] at h₂
  have hsub (v w : tangentSpace k H K⸨X⸩) (e : LoopGroup k H K) (θ : tangentSpace k H K⸨X⸩ →+ K) :
      θ (tangentAdjoint e (v - w)) = θ (tangentAdjoint e v) - θ (tangentAdjoint e w) :=
    (congrArg θ (map_sub (tangentAdjoint e) v w)).trans (map_sub θ _ _)
  rw [hsub, hsub, h₁, smul_zero, sub_self, map_one, one_smul, map_zero, map_zero, zero_sub] at h
  exact neg_eq_zero.1 h.symm

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V}
  {hs : IsCoordinate X.hom s} {L : StackLine (bunStack X (hopfGroup k H))}
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {c : FramedPoint hV hs (squareRootGerbeProj L)} {F : HoHalfTwisted L} {A : Type u} [CommRing A]
  [IsNoetherianRing A] [Algebra k A] {α : A →ₐ[k] End ((onGerbe L).obj F)}
  {Φ : HoHalfTwisted L ⥤ HoHalfTwistedProd L (pointsStack X (Labels.{u} 0))}
  {β : A →ₐ[k] End ((onGerbeProd L _).obj (Φ.obj F))}

/-- **Constant covectors** of a value are those of the trivial modification. -/
theorem exists_hasModifiedValues_of_hasConstantCovectors {N : ℕ} (hc : c.IsVersal N)
    (hc' : Algebra.Smooth k (BunPoint.algebra ((squareRootGerbeProj L).obj c.point)))
    (hΦ : HasConstantCovectors α Φ)
    (hβ : ∀ a, ∃ f : F ⟶ F, (onGerbe L).map f = α a ∧ (onGerbeProd L _).map (Φ.map f) = β a)
    {y : (schemePoints (testScheme (bundleAt c.point).algebra)).obj}
    [IsDomain ((schemePoints _).p.obj y)] (hy : IsField ((schemePoints _).p.obj y))
    (hy' : letI := hy.toField; IsAlgClosed ((schemePoints _).p.obj y))
    {χ : A →ₐ[k] (schemePoints _).p.obj y} {ξ : Covector y}
    (h : Crystals.IsCharacteristic (mapAction (Crystals.pull (tupleFunctor c.point c.position))
      (mapAction (Crystals.ofStable _) β)) χ ξ) :
    ∃ (M : Modification y.1 (oneTuple c.position) (bundleAt c.point).torsor)
      (η : Covector (X := bunStack X (hopfGroup k H)) (bunPoint y.1 M.source)),
      testHom (CommAlgCat.ofHom M.map) = y.2 ∧
        modificationClass c.frame M = loopTorsorClass k H y.1 1 ∧
          HasModifiedValues c.frame ξ η := by
  have : Algebra.Smooth k H := smooth_of_charZero
  have : AlgebraicGeometry.Smooth (testScheme (bundleAt c.point).algebra).hom :=
    (smooth_iff_algSpec _).1 hc'
  let f := tupleFunctor c.point c.position
  have hfy : IsField (((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).p.obj (f.obj y)) :=
    (algebraIso f y).toMulEquiv.isField hy
  have := hfy.isDomain
  obtain ⟨ζ, rfl, hζ⟩ := exists_pullback_of_isCharacteristic hc.isFormallySmooth_tupleFunctor
    (hasFibreProducts_schemePoints _) hasFibreProducts_tuples hy (hasChartAt_schemePoints hy) h
  obtain ⟨ξ', -, h'⟩ := hΦ β hβ ζ ⟨hfy, isAlgClosed_of_ringEquiv (algebraIso f y).symm.toRingEquiv
    hy hy' hfy, _, (isCharacteristic_ofStable_iff β _ ζ).1 hζ⟩
  exact exists_hasModifiedValues_one c.frame hy h'

variable [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (T : BorelTorus k H Λ)

/-- **The covectors of eigenobjects are nilpotent**, if there are functors with the covectors of
modifications for all weights. -/
theorem isNilpotent_of_hasModifiedCovectors (hH : IsReductive k H)
    (h : ∀ l, T.IsDominant l → ∃ Φ : HoHalfTwisted L ⥤ HoHalfTwistedProd L
      (pointsStack X (Labels.{u} 0)), HasModifiedCovectors T l Φ ∧ HasConstantCovectors α Φ ∧
        ∃ β : A →ₐ[k] End ((onGerbeProd L _).obj (Φ.obj F)), ∀ a, ∃ f : F ⟶ F,
          (onGerbe L).map f = α a ∧ (onGerbeProd L _).map (Φ.map f) = β a)
    {z : (squareRootGerbe L).obj} {ζ : Covector z} (hζ : IsCovectorOf α ζ) : IsNilpotent ζ := by
  obtain ⟨hz, hz', χ, hχ⟩ := hζ
  obtain ⟨η, hη⟩ := exists_covector_point hz ζ
  refine isNilpotent_of_hasNilpotentResidues hH hη hz hz' ?_
  intro V hV s hs x hx σ hσ
  by_contra hn
  obtain ⟨l, m, hl, hm, hlm, key⟩ := exists_singled_source T hH L hz hz' ⟨σ, hσ⟩ η hn
  obtain ⟨Φ, ⟨ρ, N, hb, U, O, hU, hOU, hO, hΦ⟩, hα, β, hβ⟩ := h m hm
  obtain ⟨a, y₀, h₀, hyO, hy₀, hT⟩ := exists_lattice_tangents T hH hb (O := O)
    (Set.nonempty_iff_ne_empty.2 fun h ↦ hO (TopologicalSpace.Opens.ext h))
  have hg : OneLabel.HasLevel ρ N (ArcGroup.toLoopGroup k H k a * T.loopPoint (-m)) :=
    hasLevel_toLoopGroup_mul (R := .of k k) (OneLabel.hasLevel_iff_isBounded.2 hb) a
  obtain ⟨c, hc, hc', φ, off, τ, hτ, hθ⟩ := key a hg
  have hM := (exists_isLoopFrame_iff c.frame
    (⟨φ, BunPoint.torsor z.point, off⟩ : Modification (BunPoint.algebra z.point) _ _)).1 ⟨τ, hτ⟩
  obtain ⟨ξ, hξ⟩ := exists_hasModifiedValues c.frame (y := specPoint (CommAlgCat.ofHom φ)) hz
    (M := ⟨φ, BunPoint.torsor z.point, off⟩) rfl hM η
  have := hz.isDomain
  have : IsDomain ((schemePoints (testScheme (bundleAt c.point).algebra)).p.obj
    (specPoint (CommAlgCat.ofHom φ))) := hz.isDomain
  have h₁ := HasExtendedValues.prop_of_forall hH hc hc' hz hz' hξ hη
    ((isCharacteristic_ofStable_iff α χ ζ).2 hχ) hg hτ hθ hl hlm (range_schubertι T ρ N (-m)).le
      hy₀ hT hOU hyO (hΦ c hc hc' α β hβ (y := specPoint (CommAlgCat.ofHom φ)) hz).2
  obtain ⟨M, η₁, hM₁, hM₂, h₂⟩ :=
    exists_hasModifiedValues_of_hasConstantCovectors hc hc' hα hβ
      (y := specPoint (CommAlgCat.ofHom φ)) hz hz' h₁
  obtain ⟨τ₁, hτ₁⟩ := (exists_isLoopFrame_iff c.frame M).2 hM₂
  have h₃ := h₂.pointForm_eq hc (HasExtendedValues.hasModifiedValues hξ) hM₁ rfl
    (OneLabel.hasLevel_one N) (hg.map _) hτ₁ hτ 0 1
  exact hθ.ne_zero (eq_zero_of_eq_one (CoarseFunctor.laurentConst _).hom h₃)

end SatakeTheory.HeckeSlices

end
