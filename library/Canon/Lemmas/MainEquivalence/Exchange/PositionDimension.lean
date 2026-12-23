import Canon.LanglandsStatement.PerverseCrystal
import Canon.Lemmas.LanglandsTheory.LoopFamilies.Grassmannian
import Canon.Lemmas.LanglandsTheory.LoopPosition.OpenPosition
import Canon.Lemmas.LanglandsTheory.PushAmplitude.AwayDimension
import Canon.Lemmas.MainEquivalence.Slice.LoopTranslations
import Canon.Lemmas.FurtherNotions.SchubertVariety.OrbitMap
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.FramedChains

/-!
# The dimension of a family of loops of one position

A family of loops over a domain of finite type, in which each class of loops occurs finitely often,
has dimension at most `⟨2ρ, l⟩` if its generic member is in the orbit of `t ^ l` for a dominant
cocharacter `l`: so are the members over an open part, and the orbit has this dimension.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Proposition 2.1.5.

## Main results

* `SatakeTheory.MainEquivalence.exists_ringKrullDim_le_of_position`: the bound.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement LanglandsTheory
open _root_.MainEquivalence (toLoopGroup_arcMap map_loopTranslation)
open SatakeTheory.OneLabel (FramedChain framedChains)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hH : IsReductive k H) (P : BorelTorus k H X) {l : X →+ ℤ}
  (hl : P.IsDominant l)

include hH hl

/-- **The dimension of a family of loops of one generic position.** -/
theorem exists_ringKrullDim_le_of_position {A : CommAlgCat.{u} k} [IsDomain A]
    [Algebra.FiniteType k A] {g : LoopGroup k H A}
    (hg : HasFiniteRationalFibres (framedChains k H 1) (⟨A, fun _ => g⟩ : FramedChain k H 1))
    {K : Type u} [Field K] [Algebra k K] {ι : A →ₐ[k] K} (hι : Function.Injective ι)
    {a b : ArcGroup k H K} (e : LoopGroup.map k H ι g =
      ArcGroup.toLoopGroup k H K a * loopTranslation P l K * ArcGroup.toLoopGroup k H K b) :
    ∃ d : ℕ, (d : ℤ) = l P.twoRho ∧ ringKrullDim A ≤ d := by
  have := hH.1
  obtain ⟨D, hD, hfg, a', b', he⟩ := exists_cartan_spreading P l ι g e
  have : Algebra.FiniteType k D := D.fg_iff_finiteType.1 hfg
  have hγ : Function.Injective ((Subalgebra.inclusion hD).comp ι.rangeRestrict) :=
    (Subalgebra.inclusion_injective hD).comp fun x y h => hι (congrArg Subtype.val h)
  obtain ⟨h, hh, hlift⟩ := exists_ne_zero_forall_extend _ hγ
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors hh
  let B : CommAlgCat.{u} k := .of k (Localization.Away h)
  have : IsDomain B := IsLocalization.isDomain_localization hle
  have : Algebra.FiniteType k B :=
    (inferInstance : Algebra.FiniteType k A).trans (S := A) (A := Localization.Away h) inferInstance
  let j : A ⟶ B := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (Localization.Away h))
  have hj {z w : B ⟶ CommAlgCat.of k k} (hzw : j ≫ z = j ≫ w) : z = w :=
    CommAlgCat.hom_ext (AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext
      (Submonoid.powers h) (RingHom.ext fun x => congrArg (fun f => f.hom x) hzw)))
  have hcell (z : B ⟶ CommAlgCat.of k k) : loopQuotientPoint k H (CommAlgCat.of k k)
      ((loopGroupPresheaf k H).map z ((loopGroupPresheaf k H).map j g)) ∈ P.arcOrbit l := by
    obtain ⟨ψ, hψ⟩ := hlift k (j ≫ z).hom
      ((IsLocalization.Away.algebraMap_isUnit h).map z.hom).ne_zero
    refine ⟨ArcGroup.map k H ψ a', loopQuotientPoint_ground_eq_iff.2 ⟨ArcGroup.map k H ψ b', ?_⟩⟩
    have hz : LoopGroup.map k H (j ≫ z).hom g = ArcGroup.toLoopGroup k H k (ArcGroup.map k H ψ a') *
        P.loopPoint l * ArcGroup.toLoopGroup k H k (ArcGroup.map k H ψ b') := by
      rw [← FurtherNotions.SchubertVariety.loopTranslation_self, toLoopGroup_arcMap, toLoopGroup_arcMap,
        ← map_loopTranslation l ψ, ← map_mul, ← map_mul, ← he, ← hψ]
      rfl
    exact eq_inv_mul_of_mul_eq hz.symm
  obtain ⟨d, hd, hdim⟩ := LoopFamilies.ringKrullDim_le_twoRho P hH hl _ hcell fun s _ => by
    rcases Set.eq_empty_or_nonempty {z : B ⟶ CommAlgCat.of k k | loopQuotientPoint k H
      (CommAlgCat.of k k) ((loopGroupPresheaf k H).map z ((loopGroupPresheaf k H).map j g)) = s}
      with h0 | ⟨z₀, hz₀⟩
    · exact h0 ▸ Set.finite_empty
    let b : FramedChain k H 1 :=
      ⟨.of k k, fun _ => (loopGroupPresheaf k H).map z₀ ((loopGroupPresheaf k H).map j g)⟩
    have hb := hg b ⟨Iso.refl _⟩
    refine Set.Finite.of_finite_image (f := (j ≫ ·)) (Set.Finite.subset hb ?_) fun z _ w _ h => hj h
    rintro _ ⟨z, hz, rfl⟩
    let φ : FramedChain.Hom (⟨A, fun _ => g⟩ : FramedChain k H 1) b := ⟨j ≫ z, fun i => by
      rw [SatakeTheory.OneLabel.DiscChange.loops_ofUnit_one]
      exact loopQuotientPoint_ground_eq_iff.1 (hz₀.trans hz.symm)⟩
    exact ⟨φ, rfl⟩
  exact ⟨d, hd, (ringKrullDim_away (k := k) A hh).ge.trans hdim⟩

end SatakeTheory.MainEquivalence

end
