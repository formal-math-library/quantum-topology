import Canon.Lemmas.MainEquivalence.DeepBundles.UniversalBundle
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PairFrames
import Canon.Lemmas.MainEquivalence.StandardChains.GluedPoints
import Canon.Lemmas.MainEquivalence.StandardChains.TupleFrames

/-!
# Pushes are glued by a cocharacter

A bundle with a reduction to a Borel subgroup and its push along a section of a line agree where the
section has no zeros.  So they are a modification at the zeros of the section.  In frames on the
disc around the zeros the modification is the value of the cocharacter of the push at the section,
which is the product of equations of the zeros.

## Main result

* `MainEquivalence.exists_isGluedBy_of_isPushPair`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral HopfAlgebra
open LanglandsTheory.BunPicard (inducedFunctor)
open LanglandsStatement.GrassmannianPoint (cocharacterPoint)
open SatakeTheory.HeckeKernel SatakeTheory.MainEquivalence

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {ι : Type} [Fintype ι]
  {T : BorelTorus k H Λ}

/-- The value of a cocharacter of the torus, as a point of the Borel subgroup. -/
theorem comp_groupMap_borelInclusion {R : CommAlgCat.{u} k} {v : (R : Type u)ˣ}
    {u : testScheme R ⟶ lineUnits k} (hu : u ≫ lineUnitsInclusion k = lineFunction (v : R))
    (ν : Λ →+ ℤ) :
    (u ≫ groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp T.torusRestriction)) ≫
      T.borelInclusion = cocharacterPoint T ν v := by
  let ψ : AddMonoidAlgebra k ℤ →ₐ[k] R :=
    AddMonoidAlgebra.lift k R ℤ ((Units.coeHom R).comp (zpowersHom _ v))
  have hψ : algHomEquivSpec ψ ≫ lineUnitsInclusion k = lineFunction (v : R) := by
    refine (algHomEquivSpec_comp ψ _).symm.trans (congrArg algHomEquivSpec ?_)
    ext
    simp [ψ, -LaurentPolynomial.single_eq_C_mul_T]
  obtain rfl : algHomEquivSpec ψ = u := eq_of_comp_lineUnitsInclusion (hψ.trans hu.symm)
  refine Eq.trans ?_
    (LanglandsTheory.testHom_eq_algHomEquivSpec (R := CommAlgCat.of k H) (R' := R) _).symm
  refine (congrArg (· ≫ T.borelInclusion) (algHomEquivSpec_comp ψ _).symm).trans ?_
  exact (algHomEquivSpec_comp _ _).symm

variable [CharZero k] [Algebra.FinitePresentation k H]

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

/-- **The modification from a bundle to its push** along a section is glued by a cocharacter at the
zeros of the section, smooth locally. -/
theorem exists_isGluedBy_of_isPushPair {S : CommAlgCat.{u} k}
    {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
    {L : StackLine (bunStack X (hopfGroup k H))} {π : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ T.borel}
    {c : Contraction T.borelGroup} {c' : Contraction T.torusGroup} {ν : Λ →+ ℤ}
    (hcν : c.cocharacter = groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp
      T.torusRestriction)) {V V₀ : BunPoint X T.torusGroup} {t : TypePush c' V V₀}
    {r : t.SectionMap s} {R : BunPoint X T.borelGroup ⥤ (squareRootGerbe L).obj}
    {i : R ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X T.borelInclusion}
    {f : S ⟶ V₀.algebra} {hf : f ≫ t.base = r.base}
    {y : (rootedPairsOff L s.partToBase s.partToCurve).obj}
    (hy : r.IsPushPair (groupMap π) i c hf y) {g : H →ₐ[k] k} {w : Λ ≃+ Λ}
    (hg : T.torus.comp (pointConjugationHom g) =
      (AddMonoidAlgebra.mapDomainBialgHom k (w : Λ →+ Λ)).comp T.torus)
    {x : ULift.{u} ι → (testScheme y.fst.point.fst.algebra ⟶ X)}
    (hx : (s.pullback (X ◁ (algSpec (.of k)).map
      (y.fst.point.snd.2 ≫ y.fst.point.iso.inv).op)).HasZeros x)
    {o : graphsComplement x ⟶ familyPullback s.partToBase
      (y.fst.point.snd.2 ≫ y.fst.point.iso.inv)}
    (ho : o ≫ familyPullbackToCurve s.partToCurve _ = graphsComplementι x)
    (p : PrimeSpectrum y.fst.point.fst.algebra) :
    ∃ (C : HeckePoint X (hopfGroup k H) (ULift.{u} ι)) (m : offModification y x o ho ⟶ C),
      (HeckePoint.Hom.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (HeckePoint.Hom.map m).hom.toRingHom) ∧
          IsGluedBy T ((-ν).comp (w : Λ →+ Λ)) C := by
  obtain ⟨Q, hQ⟩ := hy.exists_frames
  obtain ⟨B, φ, hφ, hp, ⟨e, he⟩, d, v, l, hd, hv, hl, hl'⟩ :=
    SectionOfLine.HasZeros.exists_tupleFrame (A := y.fst.point.fst.algebra) (x := x) hx Q
  refine ⟨(offModification y x o ho).push φ, (offModification y x o ho).toPush φ, hφ, hp p, ?_⟩
  obtain ⟨s₀, t₀, hs₀, ht₀, h⟩ := hQ he (l := l ≫ ℓ.pullbackFst _)
    ((Category.assoc _ _ _).trans ((congrArg (l ≫ ·) (ℓ.pullbackFst_proj _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hl))))
  -- off the points
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : tupleDiscScheme ((fun i => testHom φ ≫ x i) ∘ ULift.up) Set.univ ⟶
      (y.fst.point.fst.torsor.pullback (graphsComplementι x)).tot,
      w₀ ≫ y.fst.point.fst.torsor.pullbackFst _ =
        tuplePuncture ((fun i => testHom φ ≫ x i) ∘ ULift.up) ≫ s₀ := by
    have h := graphsComplementMap_ι (testHom φ) x (fun i => testHom φ ≫ x i) fun _ => rfl
    exact ⟨(y.fst.point.fst.torsor.isPullback_pullbackFst _).lift _
      (tuplePuncturedToCurve _ ≫ graphsComplementMap (testHom φ) x _ fun _ => rfl) (by
        rw [Category.assoc, hs₀, Category.assoc, h, ← Category.assoc, ← Category.assoc,
          tuplePuncturedToCurve_ι]), IsPullback.lift_fst ..⟩
  obtain ⟨u, hu⟩ := exists_comp_lineUnitsInclusion (k := k) v
  refine isGluedBy_of_moved_points (C := offModification y x o ho)
    ((offModification y x o ho).toPush φ) hd hv hs₀ ht₀ hw₀ ?_ hg
  let c₀ := toCommon (ofRestriction y.fst.point.fst _) ho
  have hc₀ : c₀.hom ≫ (ofRestriction _ _).hom = y.fst.point.fst.torsor.pullbackFst _ :=
    toCommon_hom _ _
  refine (congrArg (w₀ ≫ ·) (commonIso_hom _ _ _ _)).trans ((Category.assoc _ _ _).symm.trans
    ((h (tuplePuncture _) u (w₀ ≫ c₀.hom) ?_ ((Category.assoc _ _ _).trans
      ((congrArg (w₀ ≫ ·) hc₀).trans hw₀))).trans ?_))
  · refine (congrArg (tuplePuncture _ ≫ ·) ((Category.assoc _ _ _).trans hl')).trans
      ((map_comp_lineFunction (offPoints _) _).trans ?_)
    exact (congrArg lineFunction hv).trans hu.symm
  · rw [hcν]
    exact congrArg (fun m => lift _ m ≫ _) (comp_groupMap_borelInclusion hu ν)

end MainEquivalence

end
