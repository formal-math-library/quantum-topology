import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.LanglandsTheory.CurveLine.OpenLift
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence
import Canon.Lemmas.SatakeTheory.Tori.Characters.Entries
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.ElementsAffine

/-!
# Tuples of distinct points of a curve form an affine part

On a smooth curve two points agree, locally on their algebra, where one function vanishes.  So the
part of a reduced algebra over which a tuple consists of distinct points is an affine open, and the
inclusion of the tuples of distinct points in all tuples is affine on dg points.  The same holds
for the part over them of any prestack over the tuples.

## Main results

* `SatakeTheory.Tori.exists_functions_distinct`: the functions.
* `SatakeTheory.Tori.exists_isAffineOpen_distinct`: the affine open.
* `SatakeTheory.Tori.isAffineMorphism_dgPointsMap_distinctInclusion`, with
  `SatakeTheory.Tori.isAffineMorphism_dgPointsMap_distinct_preimage`: affineness.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial InfinityCat AlgebraicGeometry
  DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
open LanglandsSpectral (exists_cuts_tuple entryIncidence isReduced_reduction)

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] {ι : Type u} [Finite ι]

/-- Locally on the algebra of a tuple, its entries are distinct where one function is not zero. -/
theorem exists_functions_distinct {R : CommAlgCat.{u} k} [IsReduced R]
    (x : (tupleFunctor X ι).obj R) :
    ∃ (n : ℕ) (s c r : Fin (n + 1) → R), ∑ j, c j * s j = 1 ∧
      ∀ (j : Fin (n + 1)) (K : CommAlgCat.{u} k) (χ : R ⟶ K), IsField K → χ.hom (s j) ≠ 0 →
        (Function.Injective ((tupleFunctor X ι).map χ x).down ↔ χ.hom (r j) ≠ 0) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨n, s, c, hsum, hcut⟩ := exists_cuts_tuple x
  let A : Fin (n + 1) → CommAlgCat.{u} k := fun j => CommAlgCat.of k (Localization.Away (s j))
  let φ : ∀ j, R ⟶ A j := fun j =>
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away (s j)))
  have hred : ∀ j, IsReduced (A j) := fun j => inferInstanceAs (IsReduced (Localization _))
  choose d hd using fun j l => hcut j (A j) (φ j) (IsLocalization.Away.algebraMap_isUnit (s j))
    ((entryIncidence X l).app _ ((tupleFunctor X ι).map (φ j) x)) rfl
  let D : ∀ j, Localization.Away (s j) := fun j => ∏ l, ∏ i ∈ Finset.univ.erase l, d j l i
  choose m r hr using fun j => IsLocalization.Away.surj (s j) (D j)
  refine ⟨n, s, c, r, hsum, fun j K χ hK hs => ?_⟩
  let := hK.toField
  let ψ₀ : Localization.Away (s j) →+* K :=
    IsLocalization.Away.lift (s j) (g := χ.hom.toRingHom) (isUnit_iff_ne_zero.2 hs)
  have hψ₀ : ∀ a, ψ₀ (algebraMap R _ a) = χ.hom a := fun a => IsLocalization.Away.lift_eq (s j) _ a
  let ψ : A j ⟶ K := CommAlgCat.ofHom { ψ₀ with
    commutes' := fun a => (congrArg ψ₀ (IsScalarTower.algebraMap_apply k R _ a)).trans
      ((hψ₀ _).trans (χ.hom.commutes a)) }
  have hψ : φ j ≫ ψ = χ := CommAlgCat.hom_ext (AlgHom.ext hψ₀)
  have key : ∀ l i, ((tupleFunctor X ι).map χ x).down l = ((tupleFunctor X ι).map χ x).down i ↔
      ψ.hom (d j l i) = 0 := fun l i => by
    rw [← hψ, Functor.map_comp_apply]
    exact hd j l i K ψ
  have hD : χ.hom (r j) = ψ.hom (D j) * χ.hom (s j) ^ m j := by
    rw [← hψ₀, ← hr, map_mul, map_pow, hψ₀]
    rfl
  rw [hD, mul_ne_zero_iff_right (pow_ne_zero _ hs)]
  simp only [D, map_prod, Finset.prod_ne_zero_iff]
  refine ⟨fun h l _ i hi hz => Finset.ne_of_mem_erase hi (h ((key l i).2 hz)).symm,
    fun h l i hli => ?_⟩
  by_contra hne
  exact h l (Finset.mem_univ l) i (Finset.mem_erase.2 ⟨Ne.symm hne, Finset.mem_univ i⟩)
    ((key l i).1 hli)

/-- **The part of the spectrum of a reduced algebra where the entries of a tuple are distinct is an
affine open.** -/
theorem exists_isAffineOpen_distinct {R : CommAlgCat.{u} k} [IsReduced R]
    (x : (tupleFunctor X ι).obj R) :
    ∃ W : ((algSpec (CommRingCat.of k)).obj (op R)).left.Opens, IsAffineOpen W ∧
      ∀ {C : CommAlgCat.{u} k} (φ : R ⟶ C), IsDistinctTuple ((tupleFunctor X ι).map φ x) ↔
        Set.range ((algSpec (CommRingCat.of k)).map φ.op).left ⊆ W := by
  obtain ⟨n, s, c, r, hsum, hr⟩ := exists_functions_distinct x
  let W : (Spec (CommRingCat.of R)).Opens := ⨆ j, PrimeSpectrum.basicOpen (s j * r j)
  have hW : ∀ P : PrimeSpectrum R, P ∈ W ↔ ∃ j, s j * r j ∉ P.asIdeal := fun P =>
    TopologicalSpace.Opens.mem_iSup
  have hinf : ∀ j, W ⊓ PrimeSpectrum.basicOpen (s j) = PrimeSpectrum.basicOpen (s j * r j) := by
    refine fun j => TopologicalSpace.Opens.ext (Set.ext fun P : PrimeSpectrum R =>
      ⟨fun ⟨h, hj⟩ => ?_, fun h =>
        ⟨(hW P).2 ⟨j, h⟩, fun hj => h (P.asIdeal.mul_mem_right _ hj)⟩⟩)
    obtain ⟨i, hi⟩ := (hW P).1 h
    let K : CommAlgCat.{u} k := CommAlgCat.of k P.asIdeal.ResidueField
    let κ : R ⟶ K := CommAlgCat.ofHom (IsScalarTower.toAlgHom k R P.asIdeal.ResidueField)
    have hκ : ∀ a, κ.hom a ≠ 0 ↔ a ∉ P.asIdeal := fun a =>
      (Ideal.algebraMap_residueField_eq_zero (I := P.asIdeal)).not
    have hK : IsField K := Field.toIsField P.asIdeal.ResidueField
    have h₁ := (hκ _).2 hi
    rw [map_mul] at h₁
    exact P.isPrime.mul_notMem hj ((hκ _).1 ((hr j K κ hK ((hκ _).2 hj)).1
      ((hr i K κ hK (left_ne_zero_of_mul h₁)).2 (right_ne_zero_of_mul h₁))))
  refine ⟨W, ?_, fun {C} φ => ⟨?_, fun h L ψ hL => ?_⟩⟩
  · let σ : R →+* Γ(Spec (CommRingCat.of R), W) :=
      ((Spec (CommRingCat.of R)).presheaf.map (homOfLE le_top).op).hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
    refine isAffineOpen_of_isAffineOpen_basicOpen W (Set.range fun j => σ (s j)) ?_ ?_
    · rw [Ideal.eq_top_iff_one, ← map_one σ, ← hsum, map_sum]
      exact Ideal.sum_mem _ fun j _ => by
        rw [map_mul]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    · rintro _ ⟨j, rfl⟩
      have e : (Spec (CommRingCat.of R)).basicOpen (σ (s j)) =
          PrimeSpectrum.basicOpen (s j * r j) :=
        (Scheme.basicOpen_res _ _ _).trans
          ((congrArg (W ⊓ ·) (basicOpen_eq_of_affine (s j))).trans (hinf j))
      exact e ▸ IsAffineOpen.Spec_basicOpen (R := CommRingCat.of R) (s j * r j)
  · rintro h _ ⟨q, rfl⟩
    let q' : PrimeSpectrum C := q
    let L : CommAlgCat.{u} k := CommAlgCat.of k q'.asIdeal.ResidueField
    let ψ : C ⟶ L := CommAlgCat.ofHom (IsScalarTower.toAlgHom k C q'.asIdeal.ResidueField)
    have hL : IsField L := Field.toIsField q'.asIdeal.ResidueField
    have hψ : ∀ a, ψ.hom a ≠ 0 ↔ a ∉ q'.asIdeal := fun a =>
      (Ideal.algebraMap_residueField_eq_zero (I := q'.asIdeal)).not
    let := hL.toField
    obtain ⟨j, hj⟩ : ∃ j, (φ ≫ ψ).hom (s j) ≠ 0 := by
      by_contra! h0
      have h01 := congrArg (φ ≫ ψ).hom hsum
      rw [map_sum, map_one, Finset.sum_eq_zero fun j _ => by rw [map_mul, h0, mul_zero]] at h01
      exact zero_ne_one h01
    have hx := h L ψ hL
    rw [← Functor.map_comp_apply] at hx
    refine (hW _).2 ⟨j, (hψ (φ.hom (s j * r j))).1 ?_⟩
    rw [map_mul, map_mul]
    exact mul_ne_zero hj ((hr j L (φ ≫ ψ) hL hj).1 hx)
  · let := hL.toField
    rw [← Functor.map_comp_apply]
    let q : PrimeSpectrum C := ⟨RingHom.ker ψ.hom.toRingHom, RingHom.ker_isPrime _⟩
    obtain ⟨j, hj⟩ := (hW _).1 (h ⟨q, rfl⟩)
    have h₁ : (φ ≫ ψ).hom (s j * r j) ≠ 0 := hj
    rw [map_mul] at h₁
    exact (hr j L (φ ≫ ψ) hL (left_ne_zero_of_mul h₁)).2 (right_ne_zero_of_mul h₁)

variable [CharZero k]

variable (X ι) in
/-- **The tuples of distinct points of a curve form an affine part** of all tuples. -/
theorem isAffineMorphism_dgPointsMap_distinctInclusion :
    IsAffineMorphism (dgPointsMap (distinctInclusion X ι)) := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  refine isAffineMorphism_dgPointsMap_elements (F := tupleFunctor X ι)
    (isEquivalence_toAnimated k) (Z := tuplesDeRham X ι) (isDiscreteLeftFibration_nerveElements _ _)
    (ε := pullback.snd _ _) pullback.condition.symm (D := fun c => IsDistinctTuple c.2)
    (fun m h => (congrArg IsDistinctTuple m.2).mp (h.map m.1)) (fun _ => Iff.rfl)
    distinctPoints_closed fun a x => ?_
  have : _root_.IsReduced ((CommAlgCat.nilradicalReduction k).obj a) := isReduced_reduction a
  obtain ⟨W, hW, hx⟩ := exists_isAffineOpen_distinct x
  let S := (algSpec (CommRingCat.of k)).obj (op ((CommAlgCat.nilradicalReduction k).obj a))
  have : IsSeparated S.hom := inferInstanceAs (IsSeparated (AlgebraicGeometry.Spec.map _))
  obtain ⟨E, f, hf, hfW, huniv⟩ :=
    LanglandsTheory.CrystalPoint.exists_etale_openLift (X := S) hW a (𝟙 S)
  have key : ∀ {C : CommAlgCat.{u} k} (g : a ⟶ C),
      IsDistinctTuple ((tupleFunctor X ι).map ((CommAlgCat.nilradicalReduction k).map g) x) ↔
        ((Scheme.schemePoints (CommRingCat.of k)).obj S).map
          ((CommAlgCat.nilradicalReduction k).map g) (𝟙 S) ∈ (Scheme.pointsIn S W).obj _ :=
    fun g => (hx _).trans (Scheme.map_mem_pointsIn_iff (X := S) (𝟙 S) _).symm
  exact ⟨E, f, hf, (key f).2 hfW, fun g hg => huniv g ((key g).1 hg)⟩

/-- **The part over the tuples of distinct points is affine**, for every prestack over the
tuples. -/
theorem isAffineMorphism_dgPointsMap_distinct_preimage {Y : Prestack k}
    (t : Y ⟶ tuplesDeRham X ι) :
    IsAffineMorphism (dgPointsMap
      (subprestackMap Y (subprestack.preimage_closed distinctPoints_closed t))) := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  have := quasicategory_dgPoints Y
  have := quasicategory_dgPoints (tuplesDeRham X ι)
  exact (isAffineMorphism_dgPointsMap_distinctInclusion X ι).of_isPullback
    (isPullback_dgPointsMap_of_points (subprestack.isPullback_map distinctPoints_closed t)
      (subprestack.map_ι distinctPoints_closed t _ _))
    (leftFibrations_dgPointsMap t ((isDiscreteLeftFibration_nerveElements _ _).leftFibrations_of_comp
      (Hom.points_proj t) Y.property))

end SatakeTheory.Tori

end
