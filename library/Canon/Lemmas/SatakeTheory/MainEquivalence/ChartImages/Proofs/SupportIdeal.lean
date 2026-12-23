/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CategoryTheory.Triangulated.LocalEmbedding
import Canon.Lemmas.DerivedGeometry.ReachedPrimes
import Canon.Lemmas.RingTheory.FlatTorsion
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartTStructure
import Canon.Lemmas.SatakeTheory.MainEquivalence.ChartImages.Proofs.ChartFunctors

/-!
# The ideal of the complement of finitely many charts

Crystals that vanish on finitely many charts of the gerbe of square roots have their support in the
complement of these charts.  On another chart this is a closed subset, whose ideal comes from the
gerbe, and the cohomology modules of such crystals are torsion for it.

## Main result

* `SatakeTheory.MainEquivalence.exists_supportIdeal`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
open Triangulated SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open DerivedGeometry.ClassicalPrestack (reachedPrimes)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {Λ : Type (u + 1)} (a : Λ → (squareRootGerbe L).obj)
  [∀ i, Algebra.Smooth k ((squareRootGerbe L).p.obj (a i))]

/-- **The ideal of the complement of finitely many charts** on another chart: it comes from the
gerbe, it is the unit ideal over the finitely many charts, and the cohomology modules of crystals
that vanish on these are torsion for it. -/
theorem exists_supportIdeal (ha : ∀ i, (squareRootGerbe L).HasInfinitesimalLifting (a i))
    (l : Finset Λ) (i : Λ) : ∃ I : Ideal ((squareRootGerbe L).p.obj (a i)),
      IsInvariantIdeal (a i) I ∧
      (∀ j ∈ l, ∀ ⦃c⦄ (m : a i ⟶ c), Nonempty (a j ⟶ c) →
        I.map ((squareRootGerbe L).p.map m).hom = ⊤) ∧
      ∀ Z : HoHalfTwisted L, jointKernel (fun j => onChart L (a j)) l Z →
        ∀ (n : ℤ) (x : (chartCohomology (a i) n).obj ((onGerbe L).obj Z)), ∃ q : ℕ, ∀ b ∈ I ^ q,
          (mulOperator b : differentialOperators k ((squareRootGerbe L).p.obj (a i))) • x = 0 := by
  let V := squareRootGerbe L
  have hV : V.HasFibreProducts := ClassicalPrestack.hasFibreProducts_squareRootGerbe_bunStack L
  let a' : l → V.obj := fun j => a j
  have key (j : Λ) : ∃ (c : V.obj) (m : a i ⟶ c) (n : a j ⟶ c), (V.p.map m).hom.toRingHom.Smooth ∧
      (V.p.map n).hom.toRingHom.Smooth ∧
        ∀ {y : V.obj} (f : a i ⟶ y) (g : a j ⟶ y), ∃ t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g := by
    obtain ⟨c, m, n, hc, hc'⟩ := hV (a i) (a j)
    have := hc' inferInstance inferInstance
    exact ⟨c, m, n, smooth_of_coproduct (ha j) hc,
      smooth_of_coproduct (ha i) fun f g => by simpa only [and_comm] using hc g f,
      fun f g => (hc f g).exists⟩
  have hU : IsOpen (reachedPrimes a' (a i)) := ClassicalPrestack.isOpen_reachedPrimes fun j => by
    obtain ⟨c, m, n, hm, -, hc⟩ := key j
    exact ⟨c, m, ⟨n⟩, hm, fun f ⟨g⟩ => (hc f g).imp fun t ht => ht.1⟩
  let I := PrimeSpectrum.vanishingIdeal (reachedPrimes a' (a i))ᶜ
  have hI {p : PrimeSpectrum (V.p.obj (a i))} (hp : I ≤ p.asIdeal) :
      p ∉ reachedPrimes a' (a i) := by
    have h1 : p ∈ PrimeSpectrum.zeroLocus (I : Set (V.p.obj (a i))) := hp
    rwa [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hU.isClosed_compl.closure_eq] at h1
  refine ⟨I, fun b m n => ?_, fun j hj c m hc => ?_, fun Z hZ n x => ?_⟩
  · obtain ⟨c, m₀, n₀, hm₀, hn₀, hc⟩ := key i
    obtain ⟨t, rfl, rfl⟩ := hc m n
    have h1 (m₀ : a i ⟶ c) : I.map (V.p.map (m₀ ≫ t)).hom =
        (I.map (V.p.map m₀).hom.toRingHom).map (V.p.map t).hom.toRingHom := by
      rw [Ideal.map_map, V.p.map_comp]
      rfl
    exact (h1 m₀).trans ((congrArg (Ideal.map (V.p.map t).hom.toRingHom)
      (ClassicalPrestack.map_vanishingIdeal_eq hm₀ hn₀ hU)).trans (h1 n₀).symm)
  · by_contra h
    obtain ⟨q, hq, hIq⟩ := Ideal.exists_le_maximal _ h
    exact hI (p := PrimeSpectrum.comap (V.p.map m).hom.toRingHom ⟨q, hq.isPrime⟩)
      (Ideal.map_le_iff_le_comap.1 hIq) ⟨⟨j, hj⟩, c, m, hc, _, rfl⟩
  · have : IsNoetherianRing (V.p.obj (a i)) := Algebra.FiniteType.isNoetherianRing k _
    let := SmoothCrystals.functionsModule (k := k) (R := V.p.obj (a i))
      ((chartCohomology (a i) n).obj ((onGerbe L).obj Z))
    refine Module.exists_pow_smul_eq_zero_of_flat (R := V.p.obj (a i)) (IsNoetherian.noetherian I)
      (fun p hp => ?_) x
    obtain ⟨⟨j, hj⟩, b, f, ⟨g⟩, q, rfl⟩ : p ∈ reachedPrimes a' (a i) := not_not.1 fun h =>
      hp (PrimeSpectrum.subset_zeroLocus_vanishingIdeal _ h)
    obtain ⟨c, m, n₀, hm, hn₀, hc⟩ := key j
    obtain ⟨t, rfl, -⟩ := hc f g
    have : Algebra.Smooth k (V.p.obj c) := ClassicalPrestack.smooth_of_smooth_map hm
    have hz : Limits.IsZero ((chartCohomology c n).obj ((onGerbe L).obj Z)) :=
      isZero_chartCohomology_of_smooth n₀ hn₀ ((pointCohomology (a j) n).map_isZero (hZ j hj))
    obtain ⟨e⟩ := nonempty_chartCohomology_iso n m hm
    let := (V.p.map m).hom.toRingHom.toAlgebra
    have : IsScalarTower k (V.p.obj (a i)) (V.p.obj c) :=
      IsScalarTower.of_algebraMap_eq fun c => ((V.p.map m).hom.commutes c).symm
    have : Algebra.Smooth (V.p.obj (a i)) (V.p.obj c) := hm
    refine ⟨V.p.obj c, inferInstance, inferInstance, inferInstance,
      ⟨PrimeSpectrum.comap (V.p.map t).hom.toRingHom q, ?_⟩,
      ModuleCat.subsingleton_of_isZero (hz.of_iso (e.app _))⟩
    rw [V.p.map_comp]
    rfl

end SatakeTheory.MainEquivalence

end
