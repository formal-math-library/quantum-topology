import Canon.Lemmas.LanglandsStatement.Whittaker.AtlasPoint
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.SmoothDimension
import Canon.Lemmas.LanglandsStatement.Whittaker.RegularCharacterCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vacuum.LinesOnAtlas
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vacuum.Proofs.Coefficient
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.PairCoefficients
import Canon.Lemmas.SatakeTheory.VacuumChart.SliceDifferentials

/-!
# Existence of coefficients

Every torus bundle with maps of the simple roots has a coefficient functor.

## Main result

* `LanglandsStatement.CharacterPair.exists_isCoefficient`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial ClassicalLanglands HopfAlgebra DerivedGeometry SSet
  SatakeTheory SatakeTheory.CoarseFunctor
open DerivedGeometry.Prestack (QCoh)

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {U₀ U₁ : X.left.Opens} {t : Γ(Scheme.canonicalBundle X.hom, U₀ ⊓ U₁) → k}

omit [IsAlgClosed k] [CharZero k] in
/-- Two traces on the same charts are proportional. -/
theorem IsCechTrace.exists_eq_mul {t' : Γ(Scheme.canonicalBundle X.hom, U₀ ⊓ U₁) → k}
    (ht : IsCechTrace U₀ U₁ t) (ht' : IsCechTrace U₀ U₁ t') : ∃ c : k, ∀ x, t x = c * t' x := by
  obtain ⟨x₀, hx₀⟩ := ht'.surjective 1
  refine ⟨t x₀, fun x => ?_⟩
  have hsub {t : Γ(Scheme.canonicalBundle X.hom, U₀ ⊓ U₁) → k} (ht : IsCechTrace U₀ U₁ t) (x y) :
      t (x - y) = t x - t y :=
    eq_sub_of_add_eq ((ht.map_add _ _).symm.trans (congrArg t (sub_add_cancel x y)))
  have h := (ht.eq_zero_iff _).2 ((ht'.eq_zero_iff (x -
    (Scheme.Modules.scale _ (algebraMap k (overSections X.hom ⊤) (t' x))).app _ x₀)).1
      (by rw [hsub ht', ht'.app_scale, hx₀, mul_one, sub_self]))
  rw [hsub ht, ht.app_scale, sub_eq_zero] at h
  rw [h, mul_comm]

/-- **Every family of maps has a character for a given trace.** -/
theorem exists_isCharacterOn (hH : HopfAlgebra.IsReductive k H) (ht : IsCechTrace U₀ U₁ t)
    (w : CharacterPair P X) : ∃ χ, IsCharacterOn P w.map χ U₀ U₁ t := by
  obtain ⟨χ, hχ⟩ := exists_isCharacterOf hH w.map
  obtain ⟨t', ht', s, hs, hsum⟩ := hχ.exists_isCharacterOn hH ht.isAffineOpen₀ ht.isAffineOpen₁
    ht.sup_eq_top
  obtain ⟨c, hc⟩ := ht.exists_eq_mul ht'
  have hs' : ∀ α : P.simpleRoots, ∃ ξ a : H ⧸ P.borel, IsSimpleRootCoordinate P α.1 ξ a ∧
      ∀ A, HasClassValue ξ a U₀ U₁ (fun x ↦ t ((w.map α).app (U₀ ⊓ U₁) x)) A (c • s α A) := by
    intro α
    obtain ⟨ξ, a, ha, h⟩ := hs α
    refine ⟨ξ, a, ha, fun A => ?_⟩
    obtain ⟨f₀, f₁, n, x, r, h₀, h₁, h, h'⟩ := h A
    refine ⟨f₀, f₁, n, x, r, h₀, h₁, h, ?_⟩
    rw [h', Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => (smul_smul c _ _).trans (congrArg (· • r j) (hc _).symm)
  let χ' : (bunUnipotentStack P.toBorelTorus X w.torsor).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.affineLine k).toBasedCategory :=
    { obj := fun A : BunUnipotentPoint P.toBorelTorus X w.torsor =>
        ClassicalPrestack.affineLine.point k A.borel.algebra (c • lineValue χ A)
      map := fun {A A'} m => CategoryOfElements.homMk _ _ m.borel.map
        ((map_smul m.borel.map.hom c _).trans (congrArg (c • ·) (map_lineValue χ m)))
      map_id := fun _ => CategoryOfElements.ext _ _ _ rfl
      map_comp := fun _ _ => CategoryOfElements.ext _ _ _ rfl
      w := rfl }
  refine ⟨χ', _, hs', fun A => ?_⟩
  exact (congrArg (c • ·) (hsum A)).trans (smul_finsum _ _)

variable (w : CharacterPair P X) (L : StackLine (bunStack X (hopfGroup k H)))
  {e : (QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}

/-- **Coefficients exist** for all torus bundles with maps of the simple roots. -/
theorem CharacterPair.exists_isCoefficient (hH : HopfAlgebra.IsReductive k H)
    (ht : IsCechTrace U₀ U₁ t) (he : IsExponentialCrystal e) :
    ∃ coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (Prestack.point k),
      w.IsCoefficient t e coeff := by
  obtain ⟨χ, hχ⟩ := exists_isCharacterOn hH ht w
  obtain ⟨d, hd⟩ := exists_isSmoothOfDimension_bunFixedTorus hH P.toBorelTorus X w.torsor
  obtain ⟨n, N, a₀, ha₀, hpairs⟩ :=
    BunUnipotentPoint.exists_atlasPoint_curve hH P.toBorelTorus X w.torsor
  obtain ⟨g, hg, hmap⟩ := exists_generators_of_atlas
    (Z := bunUnipotentStack P.toBorelTorus X w.torsor) (eqToIso ha₀)
    (fun a => let ⟨b, m₁, m₀, x, hx, hb⟩ := hpairs a
      ⟨b, m₁, m₀, x, hx, fun f₁ f₀ => (hb f₁ f₀).exists⟩)
    (L.pullback (bunUnipotentToBunGroup P.toBorelTorus X w.torsor))
  obtain ⟨V, hV, ⟨i⟩⟩ := exists_constant_root_of_generators _ g hg hmap
  obtain ⟨coeff, hcoeff⟩ := (coefficient_clauses hH
    (rootSection (bunUnipotentToBunGroup P.toBorelTorus X w.torsor) i) χ he d).1
  exact ⟨coeff, χ, d, V, hV, i, hχ, hd, hcoeff⟩

end LanglandsStatement

end
