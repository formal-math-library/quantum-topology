import Canon.Lemmas.LanglandsStatement.SatakeTorus.ReducedPoints
import Canon.Lemmas.LanglandsStatement.Torus.CocharacterPoint

/-!
# The points `t^λ` glued along a locally constant map

Over any algebra, reduced or not, a locally constant map from the spectrum to the cocharacters of a
torus gives exactly one point of the affine Grassmannian that is `t^λ` where the map is `λ`, and
this is natural in the algebra.

## Main results

* `StatementNotions.existsUnique_cocharacterValued`: existence and uniqueness.
* `StatementNotions.cocharacterValued_map`: naturality.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement

namespace StatementNotions

section Separated

variable {k : Type u} [CommRing k] {X : Type u} [AddCommGroup X] {R : CommAlgCat.{u} k}

/-- The class of a loop after a change of algebra. -/
theorem map_loopQuotientPoint {S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (g : LoopGroup k (AddMonoidAlgebra k X) R) :
    (loopQuotient k (AddMonoidAlgebra k X)).map φ (loopQuotientPoint k _ R g) =
      loopQuotientPoint k _ S (((loopGroupPresheaf k (AddMonoidAlgebra k X)).map φ).hom g) :=
  loopQuotientPoint_map φ g

/-- Points of the quotient sheaf of a torus agree when they do on a finite flat covering family. -/
theorem torusPoint_ext_of_flat_family {ι : Type u} [Finite ι] {Y : ι → CommAlgCat.{u} k}
    (φ : ∀ i, R ⟶ Y i) (hflat : ∀ i, (φ i).hom.toRingHom.Flat)
    (hsurj : ∀ p, ∃ i q, PrimeSpectrum.comap (φ i).hom.toRingHom q = p)
    {y y' : (loopQuotient k (AddMonoidAlgebra k X)).obj R}
    (h : ∀ i, (loopQuotient k (AddMonoidAlgebra k X)).map (φ i) y =
      (loopQuotient k (AddMonoidAlgebra k X)).map (φ i) y') : y = y' := by
  obtain ⟨g, rfl⟩ := loopQuotientPoint_torus_surjective k X R y
  obtain ⟨g', rfl⟩ := loopQuotientPoint_torus_surjective k X R y'
  have hn : normalLoop k X R g = normalLoop k X R g' :=
    loop_ext_of_flat_family φ hflat hsurj fun i => by
      rw [← normalLoop_map, ← normalLoop_map]
      have hi := h i
      rw [map_loopQuotientPoint, map_loopQuotientPoint] at hi
      exact normalLoop_eq_of_inv_mul_mem k X ((loopQuotientPoint_torus_eq_iff k X (Y i)).1 hi)
  rw [← torusCosetPoint_ofLoop, ← torusCosetPoint_ofLoop, ← ofLoop_normalLoop k X g,
    ← ofLoop_normalLoop k X g', hn]

/-- The loops over an algebra with one element are equal. -/
theorem subsingleton_loopGroup [Subsingleton R] :
    Subsingleton (LoopGroup k (AddMonoidAlgebra k X) R) :=
  ⟨fun _ _ => (HopfAlgebra.charactersEval_bijective k X (LaurentSeries R)).1
    (MonoidHom.ext fun _ => Units.ext (HahnSeries.ext (funext fun _ => Subsingleton.elim _ _)))⟩

/-- The loops `t^λ` are carried to each other by maps of algebras. -/
theorem map_tPowLoop {S : CommAlgCat.{u} k} (φ : R ⟶ S) (lam : X →+ ℤ) :
    ((loopGroupPresheaf k (AddMonoidAlgebra k X)).map φ).hom (tPowLoop k R lam) =
      tPowLoop k S lam := by
  refine (HopfAlgebra.charactersEval_bijective k X (LaurentSeries S)).1
    (MonoidHom.ext fun x => Units.ext ?_)
  change (HopfAlgebra.charactersEval k X (LaurentSeries S)
    (HopfAlgebra.pointsMap k _ (LaurentSeries.mapCoeffAlgHom φ.hom) (tPowLoop k R lam)) x :
      LaurentSeries S) = _
  rw [HopfAlgebra.charactersEval_pointsMap]
  obtain ⟨χ, rfl⟩ := Multiplicative.ofAdd.surjective x
  change LaurentSeries.mapCoeffAlgHom φ.hom
    ((HopfAlgebra.charactersEval k X (LaurentSeries R) (tPowLoop k R lam) (Multiplicative.ofAdd χ) :
      (LaurentSeries R)ˣ) : LaurentSeries R) = _
  rw [charactersEval_tPowLoop, charactersEval_tPowLoop]
  refine HahnSeries.ext (funext fun i => ?_)
  rw [LaurentSeries.coeff_mapCoeffAlgHom, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

end Separated

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] {R : CommAlgCat.{u} k}

/-- The localisation of an algebra away from an element. -/
abbrev awayMap (R : CommAlgCat.{u} k) (f : R) : R ⟶ CommAlgCat.of k (Localization.Away f) :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away f))

/-- Being given by a map, written with the loops `t^λ`. -/
theorem cocharacterValued_iff (y : TorusGrassmannianAt k M R)
    (l : LocallyConstant (PrimeSpectrum R) (M →+ ℤ)) :
    IsCocharacterValued y l ↔ ∀ (f : R) (lam : M →+ ℤ),
      (∀ p : PrimeSpectrum R, f ∉ p.asIdeal → l p = lam) →
        (loopQuotient k (AddMonoidAlgebra k M)).map (awayMap R f) y =
          loopQuotientPoint k _ _ (tPowLoop k (CommAlgCat.of k (Localization.Away f)) lam) := by
  refine forall_congr' fun f => forall_congr' fun lam => imp_congr_right fun _ => ?_
  rw [loopQuotientPoint_map]
  exact Iff.rfl

/-- Finitely many basic opens cover the spectrum, the map being constant on each. -/
theorem exists_finite_constant_cover (l : LocallyConstant (PrimeSpectrum R) (M →+ ℤ)) :
    ∃ (ι : Type u) (_ : Finite ι) (f : ι → R) (lam : ι → M →+ ℤ),
      (∀ p : PrimeSpectrum R, ∃ i, f i ∉ p.asIdeal) ∧
        ∀ i (p : PrimeSpectrum R), f i ∉ p.asIdeal → l p = lam i := by
  have h : ∀ p : PrimeSpectrum R, ∃ f : R, f ∉ p.asIdeal ∧ ∀ q : PrimeSpectrum R,
      f ∉ q.asIdeal → l q = l p := fun p => by
    obtain ⟨_, ⟨f, rfl⟩, hp, hle⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show p ∈ {q | l q = l p} from rfl) (l.isLocallyConstant.isOpen_fiber (l p))
    exact ⟨f, hp, fun q hq => hle hq⟩
  choose f hf hl using h
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun p => (PrimeSpectrum.basicOpen (f p) : Set (PrimeSpectrum R)))
    (fun p => (PrimeSpectrum.basicOpen (f p)).2) fun p _ => Set.mem_iUnion.2 ⟨p, hf p⟩
  refine ⟨{p // p ∈ s}, inferInstance, fun i => f i.1, fun i => l i.1, fun p => ?_,
    fun i q hq => hl i.1 q hq⟩
  obtain ⟨i, hi, hp⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ p))
  exact ⟨⟨i, hi⟩, hp⟩

/-- Localisations away from a family covering the spectrum are jointly surjective on spectra. -/
theorem surjective_awayMap {ι : Type u} {f : ι → R}
    (h : ∀ p : PrimeSpectrum R, ∃ i, f i ∉ p.asIdeal) (p : PrimeSpectrum R) :
    ∃ i q, PrimeSpectrum.comap (awayMap R (f i)).hom.toRingHom q = p := by
  obtain ⟨i, hi⟩ := h p
  obtain ⟨q, hq⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away (f i)))) := by
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (f i)) (f i)]
    exact hi
  exact ⟨i, q, hq⟩

theorem flat_awayMap (f : R) : (awayMap R f).hom.toRingHom.Flat :=
  RingHom.flat_algebraMap_iff.2 (IsLocalization.flat (Localization.Away f) (Submonoid.powers f))

/-- A point that is `t^λ` on each member of a covering is `t^λ` over every algebra on whose
spectrum the map has one value. -/
theorem map_eq_tPowLoop {ι : Type u} [Finite ι] {f : ι → R} {lam : ι → M →+ ℤ}
    (hcov : ∀ p : PrimeSpectrum R, ∃ i, f i ∉ p.asIdeal)
    {y : (loopQuotient k (AddMonoidAlgebra k M)).obj R}
    (hy : ∀ i, (loopQuotient k (AddMonoidAlgebra k M)).map (awayMap R (f i)) y =
      loopQuotientPoint k _ _ (tPowLoop k (CommAlgCat.of k (Localization.Away (f i))) (lam i)))
    {S : CommAlgCat.{u} k} (χ : R ⟶ S) (lam' : M →+ ℤ)
    (hlam : ∀ i (q : PrimeSpectrum S), χ.hom (f i) ∉ q.asIdeal → lam i = lam') :
    (loopQuotient k (AddMonoidAlgebra k M)).map χ y =
      loopQuotientPoint k _ _ (tPowLoop k S lam') := by
  refine torusPoint_ext_of_flat_family (fun i => awayMap S (χ.hom (f i))) (fun i => flat_awayMap _)
    (surjective_awayMap fun p => hcov (PrimeSpectrum.comap χ.hom.toRingHom p)) fun i => ?_
  rw [map_loopQuotientPoint, map_tPowLoop, ← Functor.map_comp_apply]
  let W := CommAlgCat.of k (Localization.Away (χ.hom (f i)))
  by_cases hW : Nontrivial W
  · let ψ : CommAlgCat.of k (Localization.Away (f i)) ⟶ W := CommAlgCat.ofHom
      (IsLocalization.liftAlgHom (M := Submonoid.powers (f i))
        (f := (χ ≫ awayMap S (χ.hom (f i))).hom) fun x => by
          obtain ⟨_, n, rfl⟩ := x
          change IsUnit ((χ ≫ awayMap S (χ.hom (f i))).hom (f i ^ n))
          rw [map_pow]
          exact (IsLocalization.map_units W
            (⟨χ.hom (f i), Submonoid.mem_powers _⟩ : Submonoid.powers (χ.hom (f i)))).pow n)
    have hψ : awayMap R (f i) ≫ ψ = χ ≫ awayMap S (χ.hom (f i)) := by
      ext r
      exact IsLocalization.lift_eq _ r
    obtain ⟨q⟩ := (inferInstance : Nonempty (PrimeSpectrum W))
    have h1 : PrimeSpectrum.comap (algebraMap S W) q ∈
        Set.range (PrimeSpectrum.comap (algebraMap S W)) := ⟨q, rfl⟩
    rw [PrimeSpectrum.localization_away_comap_range W (χ.hom (f i))] at h1
    rw [← hψ, Functor.map_comp_apply, hy, map_loopQuotientPoint, map_tPowLoop, hlam i _ h1]
  · have : Subsingleton W := not_nontrivial_iff_subsingleton.1 hW
    have := subsingleton_loopGroup (k := k) (X := M) (R := W)
    obtain ⟨a, ha⟩ := loopQuotientPoint_torus_surjective k M W
      ((loopQuotient k (AddMonoidAlgebra k M)).map (χ ≫ awayMap S (χ.hom (f i))) y)
    rw [← ha]
    exact congrArg _ (Subsingleton.elim _ _)

/-- The image in the spectrum of an algebra of a prime of its localisation avoids the element. -/
theorem notMem_comap_awayMap (g : R) (q : PrimeSpectrum (Localization.Away g)) :
    g ∉ (PrimeSpectrum.comap (awayMap R g).hom.toRingHom q).asIdeal := by
  have h : PrimeSpectrum.comap (algebraMap R (Localization.Away g)) q ∈
      Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away g))) := ⟨q, rfl⟩
  rw [PrimeSpectrum.localization_away_comap_range (Localization.Away g) g] at h
  exact h

/-- A point given by a map is carried to the point given by the map composed. -/
theorem cocharacterValued_map {S : CommAlgCat.{u} k} (φ : R ⟶ S) {y : TorusGrassmannianAt k M R}
    {l : LocallyConstant (PrimeSpectrum R) (M →+ ℤ)} (h : IsCocharacterValued y l) :
    IsCocharacterValued
      ((loopQuotient k (AddMonoidAlgebra k M)).map φ y : TorusGrassmannianAt k M S)
      (l.comap ⟨PrimeSpectrum.comap φ.hom.toRingHom, PrimeSpectrum.continuous_comap _⟩) := by
  refine (cocharacterValued_iff _ _).2 fun g lam hg => ?_
  obtain ⟨ι, _, f, lam', hcov, hf⟩ := exists_finite_constant_cover l
  refine (Functor.map_comp_apply (loopQuotient k (AddMonoidAlgebra k M)) φ (awayMap S g) y).symm.trans
    (map_eq_tPowLoop hcov (fun i => (cocharacterValued_iff y l).1 h (f i) (lam' i) (hf i))
      (φ ≫ awayMap S g) lam fun i q hq => ?_)
  exact (hf i (PrimeSpectrum.comap φ.hom.toRingHom
    (PrimeSpectrum.comap (awayMap S g).hom.toRingHom q)) hq).symm.trans
      (hg _ (notMem_comap_awayMap g q))

/-- **Every locally constant map to the cocharacters gives exactly one point.** -/
theorem existsUnique_cocharacterValued (l : LocallyConstant (PrimeSpectrum R) (M →+ ℤ)) :
    ∃! y : TorusGrassmannianAt k M R, IsCocharacterValued y l := by
  obtain ⟨ι, _, f, lam, hcov, hf⟩ := exists_finite_constant_cover l
  obtain ⟨a, ha⟩ := exists_loop_of_flat_family (fun i => awayMap R (f i))
    (fun i => flat_awayMap _) (surjective_awayMap hcov)
    (fun i => tPowLoop k (CommAlgCat.of k (Localization.Away (f i))) (lam i)) fun i j W p q hpq => by
      rw [map_tPowLoop, map_tPowLoop]
      by_cases hW : Nontrivial W
      · obtain ⟨z⟩ := (inferInstance : Nonempty (PrimeSpectrum W))
        have hmem : ∀ (i : ι) (p : CommAlgCat.of k (Localization.Away (f i)) ⟶ W),
            f i ∉ (PrimeSpectrum.comap (awayMap R (f i) ≫ p).hom.toRingHom z).asIdeal :=
          fun i p => notMem_comap_awayMap (f i) (PrimeSpectrum.comap p.hom.toRingHom z)
        rw [← hf i _ (hmem i p), hpq, hf j _ (hmem j q)]
      · have : Subsingleton W := not_nontrivial_iff_subsingleton.1 hW
        exact (subsingleton_loopGroup (k := k) (X := M) (R := W)).elim _ _
  let y₀ : TorusGrassmannianAt k M R := loopQuotientPoint k _ R a
  have hy₀ : ∀ i, (loopQuotient k (AddMonoidAlgebra k M)).map (awayMap R (f i)) y₀ =
      loopQuotientPoint k _ _ (tPowLoop k (CommAlgCat.of k (Localization.Away (f i))) (lam i)) :=
    fun i => (map_loopQuotientPoint _ _).trans (congrArg _ (ha i))
  refine ⟨y₀, (cocharacterValued_iff y₀ l).2 fun g lam' hg =>
    map_eq_tPowLoop hcov hy₀ (awayMap R g) lam' fun i q hq =>
      (hf i _ hq).symm.trans (hg _ (notMem_comap_awayMap g q)), fun y hy => ?_⟩
  exact torusPoint_ext_of_flat_family (fun i => awayMap R (f i)) (fun i => flat_awayMap _)
    (surjective_awayMap hcov) fun i =>
      ((cocharacterValued_iff y l).1 hy (f i) (lam i) (hf i)).trans (hy₀ i).symm

end StatementNotions

end
