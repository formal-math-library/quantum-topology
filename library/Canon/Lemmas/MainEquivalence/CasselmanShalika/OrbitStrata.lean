import Canon.Lemmas.LanglandsTheory.ChartDetect.Algebra
import Canon.Lemmas.LanglandsTheory.PushAmplitude.AwayDimension
import Canon.Lemmas.MainEquivalence.CasselmanShalika.LoopStrata
import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitDimension

/-!
# Strata of the affine space of the Whittaker orbit of `1`

Over a non-empty smooth open part of a subvariety of the affine space of loops in `N` the universal
point is, up to arcs, a translation `t ^ μ`.  The dimension of the subvariety is at most half of
`⟨2ρ, μ⟩`, and smaller if the character vanishes on it and `μ ≠ 0`.

## Main results

* `SatakeTheory.MainEquivalence.exists_smooth_stratum`: this statement.
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry HopfAlgebra
open LaurentSeries (mapCoeffAlgHom)
open Multiplicative (ofAdd)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X} {ι : Type u}
  [Finite ι] (D : CellDatum k H ι X (X →+ ℤ)) [D.P.IsReduced] (F : RootDecomposition P.torus D.P)
  (hroot : D.root = F.rootCurve) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) {b : D.P.Base}
  (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i}) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)

include hH F hroot hev htor hpos hlpos

/-- **A subvariety of the affine space of loops in `N`** has a smooth open part where the universal
point is a translation up to arcs. -/
theorem exists_smooth_stratum (Q : Ideal (MvPolynomial (D.OrbitIndex b b.height (0 : X →+ ℤ)) k))
    [Q.IsPrime] {d : ℕ} (hd : ringKrullDim (_ ⧸ Q) = d) :
    ∃ (B : CommAlgCat.{u} k) (_ : IsDomain B) (_ : Algebra.Smooth k B)
      (g : MvPolynomial (D.OrbitIndex b b.height (0 : X →+ ℤ)) k →ₐ[k] B) (μ : X →+ ℤ)
      (a c : ArcGroup k H B), RingHom.ker g = Q ∧ P.IsDominant μ ∧
        pointsMap k H (mapCoeffAlgHom g) (D.orbitLoop b b.height 0 k) =
          ArcGroup.toLoopGroup k H B a * constantLoop k H B (P.loopPoint μ) *
            ArcGroup.toLoopGroup k H B c ∧
        2 * (d : ℤ) ≤ μ P.twoRho ∧
        (D.orbitCharacter b b.height 0 k ∈ Q → 2 * (d : ℤ) = μ P.twoRho → μ = 0) := by
  let R : CommAlgCat.{u} k := .of k (_ ⧸ Q)
  have : IsDomain R := inferInstanceAs (IsDomain (_ ⧸ Q))
  have : Algebra.FiniteType k R := inferInstanceAs (Algebra.FiniteType k (_ ⧸ Q))
  obtain ⟨s, hs, μ, hμ, h⟩ := exists_eq_arc_tpow_arc hH D F hroot hev htor b hlpos (R := R)
    (pointsMap k H (mapCoeffAlgHom (Ideal.Quotient.mkₐ k Q)) (D.orbitLoop b b.height 0 k))
  obtain ⟨t, ht, hsm⟩ := LanglandsTheory.exists_ne_zero_and_smooth_away (k := k) R
  have hts : t * s ≠ 0 := mul_ne_zero ht hs
  let B : CommAlgCat.{u} k := .of k (Localization.Away (t * s))
  have : Algebra.Smooth k B := hsm s
  have hle : Submonoid.powers (t * s) ≤ nonZeroDivisors R :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hts
  have : IsDomain B := IsLocalization.isDomain_localization hle
  let φ : R →ₐ[k] B := IsScalarTower.toAlgHom k R (Localization.Away (t * s))
  have hφ : Function.Injective φ := IsLocalization.injective _ hle
  let g := φ.comp (Ideal.Quotient.mkₐ k Q)
  have hφs : IsUnit (φ s) := isUnit_of_mul_isUnit_right (x := φ t) (by
    rw [← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit (t * s))
  obtain ⟨a, c, hac⟩ := h B φ hφs
  have hac' : pointsMap k H (mapCoeffAlgHom g) (D.orbitLoop b b.height 0 k) =
      ArcGroup.toLoopGroup k H B a * constantLoop k H B (P.loopPoint μ) *
        ArcGroup.toLoopGroup k H B c := by
    rw [BorelTorus.loopPoint_eq_tpow hev htor, ← hac, pointsMap_pointsMap,
      ← LaurentSeries.mapCoeffAlgHom_comp]
  have hμ' := (BorelTorus.isDominant_iff hev hpos).2 hμ
  have hdB : ringKrullDim B = d := (LanglandsTheory.ringKrullDim_away (k := k) R hts).trans hd
  have hg (f f' : B →ₐ[k] k) (hf : f.comp g = f'.comp g) : f = f' :=
    AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext (Submonoid.powers (t * s))
      (RingHom.ext fun x => by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact DFunLike.congr_fun hf y))
  have hval (f : B →ₐ[k] k) : loopQuotientPoint k H (CommAlgCat.of k k) (pointsMap k H
      (mapCoeffAlgHom (f.comp g)) (D.orbitLoop b b.height 0 k)) ∈ P.arcOrbit μ := by
    obtain ⟨a₁, ha₁⟩ := map_mem_range_toLoopGroup ⟨a, rfl⟩ f
    obtain ⟨c₁, hc₁⟩ := map_mem_range_toLoopGroup ⟨c, rfl⟩ f
    have hμf : pointsMap k H (mapCoeffAlgHom f) (constantLoop k H B (P.loopPoint μ)) =
        P.loopPoint μ :=
      (map_constantLoop k H (CommAlgCat.ofHom f) _).trans (constantLoop_self k H _)
    rw [LaurentSeries.mapCoeffAlgHom_comp, ← pointsMap_pointsMap, hac', map_mul, map_mul, hμf,
      ← ha₁, ← hc₁]
    exact ⟨a₁, loopQuotientPoint_ground_eq_iff.2 ⟨c₁, (inv_mul_cancel_left _ _).symm⟩⟩
  have hker : RingHom.ker g = Q :=
    (RingHom.ker_comp_of_injective (Ideal.Quotient.mk Q) (f := φ.toRingHom) hφ).trans Ideal.mk_ker
  exact ⟨B, ‹_›, ‹_›, g, μ, a, c, hker, hμ', hac',
    two_mul_le_twoRho hH D F hroot hev htor hpos hlpos hg hμ' hdB hval,
    fun hψ => eq_zero_of_two_mul_eq_twoRho hH D F hroot hev htor hpos hlpos hg hμ' hdB hval
      (RingHom.mem_ker.1 (hker.symm ▸ hψ))⟩

end SatakeTheory.MainEquivalence
