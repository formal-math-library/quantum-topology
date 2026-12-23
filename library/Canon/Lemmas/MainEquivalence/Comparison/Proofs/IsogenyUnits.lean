import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.CharacterTypes
import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.IsogenyClasses
import Canon.Lemmas.MainEquivalence.Comparison.ProductRank
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.ClassValues
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.IsogenyDatum
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.NonzeroValues
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.PointRank
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.ValueBounds
import Canon.Lemmas.MainEquivalence.Comparison.SummandMaps
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.PointSheaf
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.InvertibleUnit
import Canon.Lemmas.MainEquivalence.FullFaithfulness.Proofs.CompactCrystals
import Canon.Lemmas.MainEquivalence.Groups.Adjoint
import Canon.Lemmas.MainEquivalence.Isogeny.AutomorphicPullback
import Canon.Lemmas.MainEquivalence.Isogeny.FiniteTorsors
import Canon.Lemmas.MainEquivalence.Isogeny.InducedSystems
import Canon.Lemmas.MainEquivalence.Isogeny.IrreducibleLifts
import Canon.Lemmas.MainEquivalence.Isogeny.KernelScheme
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CompactTests
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.FixedValues
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.IsogenousFunctors
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.PointSheafRetraction
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.VacuumSections
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ValueCount
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.WeightVanishing
import Canon.Lemmas.MainEquivalence.Isogeny.ReducibleLifts
import Canon.Lemmas.MainEquivalence.Isogeny.RunDeterminants
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.UnitBaseChange
import Canon.Lemmas.MainEquivalence.UnitMaps.Proofs.DecidingSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.PointEvaluation
import Canon.MainEquivalence.RepresentationRestriction

/-!
# Invertible units along isogenies of semisimple groups

Let `G₁ ⟶ G₂` be an isogeny with kernel `F`, and `q` the map from the local systems of the dual of
`G₂` to those of the dual of `G₁`.  Let `A` be an irreducible local system of the dual of `G₂`, and
`N` the direct image of the point `q A`.  The values at `q^* N` are those at the local systems with
the image of `A`, as many as there are `F`-torsors on the curve.  All of these have the same values.
There is one at `q^* N` in degree `0`, and there are at most as many as local systems.  So there is
one value at `A`, in degree `0`.

## Main results

* `SatakeTheory.MainEquivalence.HasInvertibleUnits.of_isIsogeny_of_closure`: invertible units go from
  the simply connected cover to a semisimple group.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack ClassicalLanglands
  LanglandsStatement LanglandsSpectral HopfAlgebra _root_.MainEquivalence SatakeTheory.CoarseFunctor

open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **The unit is invertible at a local system** with one value, in degree `0`. -/
theorem hasUnitAt_of_finrank_value {H : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
    [Algebra.FiniteType k Hd] [ConnectedSpace (PrimeSpectrum Hd)] (hG : IsReductive k H)
    {P : Pinning k H Λ} (hGd : IsReductive k Hd) {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
    (D : LanglandsDatum X P Pd)
    {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      D.LS.obj} {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))}
    (hA : IsClosedPoint A) {N : D.Sheaves} (hN : IsPointSheaf D.LS (localSystemPoint f A).pt N)
    (h₀ : Module.finrank k (D.Value N 0) = 1) (h : ∀ i ≠ 0, ∀ a : D.Value N i, a = 0) :
    HasUnitAt D.e f A := by
  by_cases hv : ∀ v : D.unit ⟶ N, LanglandsDatum.ofSection v = 0
  · obtain ⟨G, adj, i⟩ := hN
    have h₁ := hasNoMapsAt_of_isPointSheaf hG hGd D hA ⟨G, adj, i⟩ hv N ⟨G, adj, _, i⟩ 0
    have : Subsingleton (D.Value N 0) := ⟨fun a b => (h₁ a).trans (h₁ b).symm⟩
    exact absurd (h₀.symm.trans Module.finrank_zero_of_subsingleton) one_ne_zero
  · obtain ⟨v, hv⟩ := not_forall.1 hv
    exact pointImages_le_of_isPointSheaf hG hGd D hA hN hv
      (fun a => (finrank_eq_one_iff_of_nonzero' _ hv).1 h₀ a) h

/-- **The Langlands functor is bijective on maps to compact crystals**, if its left adjoint is fully
faithful. -/
theorem bijective_map_of_factorsFiniteSums {H : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
    [Algebra.FiniteType k Hd] [ConnectedSpace (PrimeSpectrum Hd)] (hG : IsReductive k H)
    {P : Pinning k H Λ} (hGd : IsReductive k Hd) {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
    (hdual : P.IsDual Pd) (D : LanglandsDatum X P Pd) (hT : HasInvertibleUnits X P Pd)
    {y : D.Crystals} (hy : factorsFiniteSums.{u} _ y) (M : D.Crystals) :
    Function.Bijective ((StableHomotopy.map (isStableCategory_halfTwisted D.L)
      (isStableCategory_qcoh D.LS) D.c).map : (M ⟶ y) → _) := by
  have : ∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R)) :=
    fun R _ _ => (DerivedCategory.nonempty_hasDerivedCategory _).some
  exact bijective_map_of_isCardinalCompact D.nonempty_iso hG hGd hdual D.isClassifyingStack
    D.isDetLine D.isSatakeMap D.isVacuumCoefficient
    (isCompactlyCorepresented_of_isVacuumCoefficient hG D.isVacuumCoefficient)
    D.preservesSmallColimits D.hasLanglandsLaws
    ((Vanishing.factorsFiniteSums_iff_isCardinalCompact (isCocomplete_halfTwisted D.L) _).1 hy)
    (hT _ _ _ _ _ _ _ D.isLocallyFreeOfRank D.nonempty_iso D.isClassifyingStack D.isDetLine
      D.isSatakeMap D.isVacuumCoefficient D.preservesSmallColimits D.hasLanglandsLaws) M

variable {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₁)]
  [ConnectedSpace (PrimeSpectrum H₂)]
  {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂]
  [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] {Hd₁ Hd₂ : Type u} [CommRing Hd₁] [HopfAlgebra k Hd₁]
  [Algebra.FiniteType k Hd₁] [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₁)] [ConnectedSpace (PrimeSpectrum Hd₂)]
  {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂} {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)}
  {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}
  (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂) (hd₁ : IsReductive k Hd₁)
  (hd₂ : IsReductive k Hd₂)
  (hdual₁ : P₁.IsDual Pd₁) (hdual₂ : P₂.IsDual Pd₂) {φ : H₂ →ₐc[k] H₁} {f : Λ₂ →+ Λ₁}
  (h : IsIsogeny P₁ P₂ φ f) {φd : Hd₁ →ₐc[k] Hd₂}
  (hd : IsIsogeny Pd₂ Pd₁ φd f.toIntLinearMap.dualMap.toAddMonoidHom)

include h₁ h₂ hd₁ hd₂ hdual₁ hdual₂ h hd

/-- **The unit is invertible at the irreducible local systems** of a semisimple group, if it is so
for the simply connected cover. -/
theorem hasUnitAt_of_isIsogeny [LieAlgebra.IsKilling k (PointDerivation k Hd₂)]
    {D₂ : LanglandsDatum X P₂ Pd₂}
    {g₂ : Over.mk (nerveMap (localSystemAlgebras X Hd₂) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      D₂.LS.obj} (hg₂ : IsLocalSystemDictionary D₂.η g₂)
    (hP : AddSubgroup.closure P₁.toBorelTorus.positiveCoroots = ⊤)
    (hM : HasSmallerInvertibleUnits X P₂.toBorelTorus.simpleRoots.ncard)
    (hT : HasInvertibleUnits X P₁ Pd₁)
    {A : LocalSystemPoint X ((Spec (.of Hd₂)).asOver (Spec (.of k)))} (hA : IsClosedPoint A)
    (hA' : A.IsIrreducible) : HasUnitAt D₂.e g₂ A := by
  have hM₁ : HasSmallerInvertibleUnits X P₁.toBorelTorus.simpleRoots.ncard := by
    rwa [← h.image_simpleRoots h₁, Set.ncard_image_of_injective _ h.injective]
  obtain ⟨D₁, r, hθ, hr, hS⟩ := exists_langlandsDatum_isogeny h₁ h₂ hd₁ hd₂ hdual₂ h hd D₂
  obtain ⟨g₁, hg₁⟩ := exists_isLocalSystemDictionary (X := X) hd₁ D₁.isClassifyingStack
  obtain ⟨a, rfl⟩ := exists_reduction φd A
  obtain ⟨N, hN⟩ := exists_isPointSheaf hd₁ D₁ (f := g₁) a.bundle
  have := h.finite_quotient
  obtain ⟨n, ξ, hξ⟩ := exists_finite_torsors (k := k) (X := X) (Λ₁ ⧸ f.range)
  have hj := isCentralPoint_kernelInclusion h₁ h
  have hZ := isCentralPoint_centreHom h₁ P₁
  have := finite_centre h₁ hP
  obtain ⟨x, hx⟩ := exists_forall_eq_zero_of_weightSpace_eq_bot h₁ h₂ hd₁ hd₂ hdual₂ h hd hθ hr hS
  obtain ⟨b, M, g, ρ, m, V, v, α, β, hb, ⟨i, rfl⟩, hV, hρ, hαβ⟩ :=
    exists_retraction_pointSheaves hd₁ hd₂ hd hr hg₁ hg₂ hA hN hξ x
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted D₂.L) (hD := isStableCategory_qcoh D₂.LS)
    D₂.preservesSmallColimits
  have := D₂.adj.left_adjoint_additive
  -- the values at `q^* N` are those at the local systems with the image of `A`
  have e (p : ℤ) : Nonempty ((∀ j, D₂.Value (M j) p) ≃ₗ[k]
      D₂.Value ((hoPull (localSystemsMap X r)).obj N) p) :=
    nonempty_linearEquiv_of_retraction (D₂.e ⋙ shiftFunctor D₂.Crystals p) hρ hαβ fun l =>
      have := (hV l).1
      hx (V l) (hV l).2.2 (hV l).2.1 N p
  have ha' : (b i).bundle.IsIrreducible :=
    by_contra fun h' => not_isIrreducible_small hd₁ hd₂ hd h' hA'
  have hb' (j) : (b j).small.IsIrreducible :=
    isIrreducible_small hd₁ hd₂ hd (ha'.of_hom (hb j).2.1.some)
  -- there is a value in degree `0`
  have := hT _ _ _ _ _ _ _ D₁.isLocallyFreeOfRank D₁.nonempty_iso D₁.isClassifyingStack D₁.isDetLine
    D₁.isSatakeMap D₁.isVacuumCoefficient D₁.preservesSmallColimits D₁.hasLanglandsLaws _ D₁.adj
  obtain ⟨h₀, -⟩ := finrank_value_of_hasUnitAt h₁ hd₁ D₁ hA hN fun _ _ _ =>
    D₁.adj.fullyFaithfulLOfIsIsoUnit.map_bijective _ _
  have := Module.nontrivial_of_finrank_eq_succ h₀
  have := _root_.MainEquivalence.isKilling_of_closure_positiveCoroots hd₁ hdual₁ hP
  have h₁' := nontrivial_value h₁ h₂ hd₁ hd₂ hdual₂ h hd hθ hr hS hj
    (fixedValues_eq_top D₁ hZ hd₁ hd₂ h hd hj hA (fun hC hx hχ =>
      exists_eq_centreCharacter_zpow_of_not_isKilledAt h₁ hd₁ hdual₁ D₁ hg₁ hC hP hZ hM₁ hT hA hx
        hχ)
        hN 0)
  -- there are at most `n` values
  have hfin (p) : Module.Finite k (D₂.Value ((hoPull (localSystemsMap X r)).obj N) p) :=
    have := fun j =>
      finite_value h₂ hd₂ hdual₂ D₂ hg₂ (hb j).1 (hb' j) (hb j).2.2 p
    .equiv (e p).some
  obtain ⟨d, hd'⟩ := exists_forall_value_eq_zero h₂ hd₂ hdual₂ D₂
  have : Algebra.Smooth k Hd₁ := hd₁.1
  obtain ⟨_, v, hv⟩ := exists_isUniversalArrowTo_isogeny h₁ h₂ hd₁ hd₂ hdual₂ h hd D₁ D₂ hθ hr hS
  have hle := sum_finrank_value_le_of_isUniversalArrowTo h₁ h₂ hd₁ hd₂ h hv hA hN hξ
    (fun _ => bijective_map_of_factorsFiniteSums h₁ hd₁ hdual₁ D₁ hT)
    (exists_compact_finite_hom hd₁ D₁.isClassifyingStack hA hN hg₁ ha') hfin
    ⟨d, hd' _ (connectiveHo_pullback _ (connectiveHo_of_isPointSheaf
      (isPerfectArtinStack_localSystems (X := X) hd₁ D₁.isClassifyingStack).1.2.1 hN))⟩
  have hc (j) := sameClass_of_bundle hd₁ hd₂ hd hA (hb j).1 (hb j).2.1.some
  obtain ⟨hi, hi'⟩ := finrank_eq_one_of_pi_equiv e (fun j l p =>
    nonempty_value_equiv_of_sameClass h₂ hd₂ hdual₂ D₂ hg₂ (hb j).1 (hb l).1 (hb j).2.2 (hb l).2.2
      ((hc j).symm.trans (hc l)) (hb' j) (hb' l) p) h₁' hle i
  exact hasUnitAt_of_finrank_value h₂ hd₂ D₂ hA (hb i).2.2 hi hi'

/-- **Invertible units go from the simply connected cover** to a semisimple group. -/
theorem HasInvertibleUnits.of_isIsogeny_of_closure [LieAlgebra.IsKilling k (PointDerivation k Hd₂)]
    (hP : AddSubgroup.closure P₁.toBorelTorus.positiveCoroots = ⊤)
    (hM : HasSmallerInvertibleUnits X P₂.toBorelTorus.simpleRoots.ncard)
    (hT : HasInvertibleUnits X P₁ Pd₁) : HasInvertibleUnits X P₂ Pd₂ := by
  intro θ BG η L S coeff c hθ hθω hη hL hS hcoeff hc hc' e adj
  let D : LanglandsDatum X P₂ Pd₂ :=
    ⟨θ, BG, η, L, S, coeff, c, e, hθ, hθω, hη, hL, hS, hcoeff, hc, hc', adj⟩
  obtain ⟨g, hg⟩ := exists_isLocalSystemDictionary (X := X) hd₂ hη
  refine isIso_unit_of_localSystemPoints h₂ hd₂ hη hL hS hc hc' adj hg
    fun A hA => ?_
  by_cases hA' : A.IsIrreducible
  · obtain ⟨C, _, hC, ⟨m⟩⟩ := LocalSystemPoint.exists_finiteType_of_isIrreducible hd₂ hA hA'
    exact hasUnitAt_of_isClosedPoint hθω h₂ hd₂ hdual₂ hη hL hS hcoeff hc hc' adj hg hC
      (fun B hB ⟨m'⟩ => hasUnitAt_of_isIsogeny h₁ h₂ hd₁ hd₂ hdual₁ hdual₂ h hd (D₂ := D) hg hP hM
        hT hB (hC.of_hom m')) hA m
  · exact D.hasUnitAt_of_not_isIrreducible h₂ hd₂ hdual₂ hg hM hA hA'

end SatakeTheory.MainEquivalence
