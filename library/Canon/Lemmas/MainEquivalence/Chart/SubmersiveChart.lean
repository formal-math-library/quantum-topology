import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ReductiveModel
import Canon.Lemmas.ClassicalLanglands.BunG.Assembly
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.Dimension
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Exists
import Canon.Lemmas.ClassicalLanglands.LocalFrame.LocallyDomain
import Canon.Lemmas.LanglandsStatement.Whittaker.BunCharts
import Canon.Lemmas.MainEquivalence.Chart.SmoothBundle
import Canon.Lemmas.RingTheory.RegularLocal.SmoothOfRegular
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.OpenLocus

/-!
# Submersive families through a bundle

Every bundle on the curve under a connected reductive group is a member of a family over a smooth
domain whose Kodaira–Spencer map is onto at the bundle: a smooth chart of the stack of bundles.

## Main results

* `SatakeTheory.CoarseFunctor.exists_isSubmersiveAt`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry RightComodule
open ClassicalLanglands ClassicalLanglands.BunG DerivedGeometry
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor.Presentation

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom}

/-- **A submersive family through a bundle.** -/
theorem exists_isSubmersiveAt (hG : HopfAlgebra.IsReductive k H)
    (T₀ : TwoChartTorsor H C.toTwoChartCurve k) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra k R) (_ : Algebra.Smooth k R)
      (z : R →ₐ[k] k) (T : TwoChartTorsor H C.toTwoChartCurve R) (q : TwoChartTorsor.Hom z T T₀),
      IsSubmersiveAt q := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  obtain ⟨M⟩ := hG.nonempty_matrixModel
  obtain ⟨N, c, σ, hc, hσ, htop⟩ :=
    HopfAlgebra.exists_isSelfPairing_adjoin_eq_top M.isComatrix M.adjoin_eq_top
  obtain ⟨-, -, hΔ, h⟩ := isAlgebraicStack_of_universalFrames (X := X) (C := C) hc M.isIntegral
    (fun m a ↦ nonempty_universalFrames hσ hc M.isIntegral htop m a) fun {_ _} F i [_] [_] ↦
      F.finrank_derivation_eq i hc hG
  obtain ⟨ι, a, hsm, hlift, hloc⟩ := exists_smooth_bunCharts hΔ h
  obtain ⟨τ, q₀, q₁, hτ⟩ := exists_isRealisation_torsor T₀
  let w₀ : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨.of k k, τ⟩
  let W₀ : Restriction C w₀ := ⟨T₀, q₀, q₁, hτ⟩
  -- a map from a chart
  obtain ⟨i, ⟨p⟩⟩ : ∃ i, Nonempty (a i ⟶ w₀) := by
    obtain ⟨c, m, hm, ⟨s, -⟩, i, ⟨n⟩⟩ := hloc w₀ (⊥ : PrimeSpectrum k)
    have : Algebra.Smooth k c.algebra := RingHom.smooth_algebraMap.1 <| by
      rw [← m.map.hom.comp_algebraMap]
      exact hm
    have : Nontrivial c.algebra := PrimeSpectrum.nontrivial s
    obtain ⟨y, -⟩ := exists_algHom_ne_zero (k := k) (not_isNilpotent_one (R := c.algebra))
    obtain ⟨χ, -⟩ := (bunStack X _).exists_factor m (𝟙 w₀) (CommAlgCat.ofHom y)
      (CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] k) _ _))
    exact ⟨i, ⟨n ≫ χ⟩⟩
  -- a neighbourhood of the point that is a domain
  have : Algebra.Smooth k (a i).algebra := hsm i
  let z : (a i).algebra →ₐ[k] k := p.map.hom
  have : (RingHom.ker z).IsPrime := RingHom.ker_isPrime z
  have : IsRegularRing (a i).algebra := (Algebra.smooth_iff_isRegularRing k _).1 inferInstance
  have : IsDomain (Localization.AtPrime (RingHom.ker z)) := IsRegularLocalRing.isDomain _
  obtain ⟨g, hg, hdom⟩ := exists_away_isDomain (RingHom.ker z)
  obtain ⟨w, m, e, hm⟩ := (bunStack X _).exists_lift_iso (a i)
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (a i).algebra (Localization.Away g)))
  have hw := (hlift i).away m g e hm
  have hzg : IsUnit (z g) := isUnit_iff_ne_zero.2 hg
  let y : Localization.Away g →ₐ[k] k := IsLocalization.Away.liftAlgHom g hzg
  have hy : CommAlgCat.ofHom (IsScalarTower.toAlgHom k (a i).algebra (Localization.Away g)) ≫
      CommAlgCat.ofHom y = p.map :=
    CommAlgCat.hom_ext (AlgHom.ext fun x => IsLocalization.Away.lift_eq g hzg x)
  obtain ⟨χ, -⟩ := (bunStack X _).exists_factor m p (e.inv ≫ CommAlgCat.ofHom y)
    (hy.symm.trans ((congrArg (· ≫ CommAlgCat.ofHom y) ((Iso.eq_comp_inv e).2 hm.symm)).trans
      (Category.assoc _ _ _)))
  have := hdom (Localization.Away g)
  have : Algebra.Smooth k (Localization.Away g) := .comp k (a i).algebra _
  have : IsDomain w.algebra := (CommAlgCat.algEquivOfIso e).symm.toMulEquiv.isDomain
  have : Algebra.Smooth k w.algebra := .of_equiv (CommAlgCat.algEquivOfIso e)
  exact ⟨w.algebra, inferInstance, inferInstance, inferInstance, inferInstance, χ.map.hom,
    (restriction C w).family, (restriction C w).hom W₀ χ,
    isSubmersiveAt_of_hasInfinitesimalLifting hμ hw _ W₀ χ fun x =>
      ⟨algebraMap k _ x, χ.map.hom.commutes x⟩⟩

end SatakeTheory.CoarseFunctor
