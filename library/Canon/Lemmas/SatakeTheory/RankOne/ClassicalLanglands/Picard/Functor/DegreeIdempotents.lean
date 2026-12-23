import Canon.Lemmas.ClassicalLanglands.Picard.Functor.DegreeLocal
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Functor.FibreDegree

/-!
# Idempotents of the base on which a line bundle has one degree

The degree of a line bundle on `X × Spec R` is locally constant on `Spec R`, so it takes finitely
many values, and the clopen set of each value is cut out by an idempotent.

## Main results

* `ClassicalLanglands.Picard.TwoChartCover.exists_degree_idempotents`.
-/

universe u

open CategoryTheory AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace SatakeTheory.RankOne

/-- Idempotents whose basic opens partition the spectrum are complete and orthogonal. -/
theorem CompleteOrthogonalIdempotents.of_existsUnique_notMem {R : Type u} [CommRing R] {I : Type*}
    [Fintype I] {e : I → R} (he : ∀ i, IsIdempotentElem (e i))
    (hp : ∀ p : PrimeSpectrum R, ∃! i, e i ∉ p.asIdeal) : CompleteOrthogonalIdempotents e := by
  have ho : OrthogonalIdempotents e := ⟨he, fun i j hij => by
    refine ((he i).mul (he j)).eq_zero_of_isNilpotent (nilpotent_iff_mem_prime.2 fun P hP => ?_)
    obtain ⟨l, -, hl⟩ := hp ⟨P, hP⟩
    by_contra h
    exact hij ((hl i fun hi => h (P.mul_mem_right _ hi)).trans
      (hl j fun hj => h (P.mul_mem_left _ hj)).symm)⟩
  refine ⟨ho, ?_⟩
  classical
  have hu : IsUnit (∑ i, e i) := by
    by_contra h
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ (Ideal.span_singleton_ne_top h)
    obtain ⟨i, hi, -⟩ := hp ⟨P, hP.isPrime⟩
    apply hi
    have hs : e i * ∑ j, e j ∈ P := P.mul_mem_left _ (hle (Ideal.mem_span_singleton_self _))
    rwa [ho.mul_sum_of_mem (Finset.mem_univ i)] at hs
  exact (IsIdempotentElem.iff_eq_one_of_isUnit hu).1 ho.isIdempotentElem_sum

end SatakeTheory.RankOne

namespace SatakeTheory.RankOne.ClassicalLanglands.Picard.TwoChartCover

open SatakeTheory.RankOne _root_.ClassicalLanglands.Picard

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)
  {R : Type u} [CommRing R] [Algebra k R]

include C in
/-- The base of a line bundle on `X × Spec R` splits by finitely many orthogonal idempotents such
that the bundle has one degree wherever one of them becomes the identity. -/
theorem exists_degree_idempotents (L : (X ⊗ specOver k R).left.LineBundle) :
    ∃ (n : ℕ) (e : Fin n → R) (d : Fin n → ℤ), CompleteOrthogonalIdempotents e ∧
      ∀ (i : Fin n) (S : Type u) [CommRing S] [Algebra k S] (f : R →ₐ[k] S), f (e i) = 1 →
        HasFibreDegree ((Scheme.LineBundle.pullback (X ◁ specOverMap f).left).obj L).1 (d i) := by
  let a : C.toTwoChartCurve.BundleClass R := C.bundleClass L
  let deg : PrimeSpectrum R → ℤ := fun p =>
    (TwoChartCurve.BundleClass.baseChange p.asIdeal.ResidueField a).euler -
      (1 : C.toTwoChartCurve.BundleClass p.asIdeal.ResidueField).euler
  have hnear : ∀ p : PrimeSpectrum R, ∃ r ∉ p.asIdeal, ∀ (K' : Type u) [Field K'] [Algebra k K']
      [Algebra R K'] [IsScalarTower k R K'], algebraMap R K' r ≠ 0 →
        (TwoChartCurve.BundleClass.baseChange K' a).euler =
          (1 : C.toTwoChartCurve.BundleClass K').euler + deg p := fun p => by
    obtain ⟨r, hr, hdeg⟩ := TwoChartCurve.exists_euler_baseChange_eq_near a
      (K := p.asIdeal.ResidueField) (deg p) (by simp only [deg]; omega)
    exact ⟨r, fun h => hr (Ideal.algebraMap_residueField_eq_zero.2 h), hdeg⟩
  have hlc : IsLocallyConstant deg := by
    refine IsLocallyConstant.iff_exists_open _ |>.2 fun p => ?_
    obtain ⟨r, hr, hdeg⟩ := hnear p
    refine ⟨PrimeSpectrum.basicOpen r, (PrimeSpectrum.basicOpen r).2, hr, fun q hq => ?_⟩
    have := hdeg q.asIdeal.ResidueField fun h => hq (Ideal.algebraMap_residueField_eq_zero.1 h)
    simp only [deg] at this ⊢
    omega
  obtain ⟨n, d, hd, hrange⟩ : ∃ (n : ℕ) (d : Fin n → ℤ), Function.Injective d ∧
      ∀ p, ∃ i, d i = deg p := by
    have hfin := hlc.range_finite
    refine ⟨_, fun i => (hfin.toFinset.equivFin.symm i).1, Subtype.val_injective.comp
      (Equiv.injective _), fun p => ⟨hfin.toFinset.equivFin ⟨deg p, by simp⟩, by simp⟩⟩
  choose e he heq using fun i =>
    PrimeSpectrum.isClopen_iff.1 (hlc.isClopen_fiber (d i))
  have hmem : ∀ (i : Fin n) (p : PrimeSpectrum R), e i ∉ p.asIdeal ↔ deg p = d i := fun i p =>
    (Set.ext_iff.1 (heq i) p).symm
  refine ⟨n, e, d, CompleteOrthogonalIdempotents.of_existsUnique_notMem he fun p => ?_,
    fun i S _ _ f hf => ?_⟩
  · obtain ⟨i, hi⟩ := hrange p
    exact ⟨i, (hmem i p).2 hi.symm, fun j hj => hd (((hmem j p).1 hj).symm.trans hi.symm)⟩
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k R S := .of_algebraMap_eq fun c => (f.commutes c).symm
  refine (C.hasFibreDegree_iff _ (d i)).2 fun K _ _ _ _ => ?_
  let : Algebra R K := ((algebraMap S K).comp f.toRingHom).toAlgebra
  have : IsScalarTower R S K := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k R K := .of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k S K, IsScalarTower.algebraMap_apply k R S,
      ← IsScalarTower.algebraMap_apply R S K]
  rw [show C.bundleClass ((Scheme.LineBundle.pullback (X ◁ specOverMap f).left).obj L) =
    TwoChartCurve.BundleClass.baseChange S a from C.bundleClass_pullback S L,
    TwoChartCurve.BundleClass.baseChange_baseChange]
  let p : PrimeSpectrum R := ⟨RingHom.ker (algebraMap R K), RingHom.ker_isPrime _⟩
  have hp : e i ∉ p.asIdeal := fun h => one_ne_zero (α := K) <| by
    rw [← map_one (algebraMap S K), ← hf]
    exact h
  rw [← (hmem i p).1 hp]
  obtain ⟨r, hr, hdeg⟩ := hnear p
  exact hdeg K hr

end SatakeTheory.RankOne.ClassicalLanglands.Picard.TwoChartCover

end
