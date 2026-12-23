import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.SplitCoefficients
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.CharacteristicActions
import Canon.Lemmas.SatakeTheory.VacuumChart.DualFrameSymbols

/-!
# Restriction of a module to an affine space in a chart with a dual frame

Let a noetherian algebra act on a module over the differential operators of a chart around an
affine space, and let the eigenvectors of the Euler operator span the module. If the covectors of
the module vanish on a dual frame, and those that vanish along the frame and the affine space are at
the origin, then the twisted restriction of the module to the affine space is concentrated in one
degree.

## Main result

* `DerivedGeometry.ClassicalPrestack.SliceChart.IsDualFrame.exactAt_sliceKoszul_iff`
-/

noncomputable section

universe u

open CategoryTheory TensorProduct MvPolynomial
open scoped ModuleCat

namespace DerivedGeometry.ClassicalPrestack.SliceChart

attribute [local instance] TensorProduct.Algebra.module

variable {k : Type u} [Field k] [CharZero k] {Y : ClassicalPrestack k} {a : Y.obj} {n : ℕ}
  {S : SliceChart Y a n} {c : Fin n → k} (hc : ∀ i, S.weight i ≠ 1 → c i = 0)
  {K : Type u} [CommRing K] [Algebra k K]

omit [CharZero k] in
private theorem mem_comap_bot {R L : Type*} [CommRing R] [Field L] {q : R →+* L} {η : Fin n → L}
    {p : MvPolynomial (Fin n) R} :
    p ∈ (PrimeSpectrum.comap (eval₂Hom q η) ⊥).asIdeal ↔ eval₂Hom q η p = 0 := .rfl

/-- The covectors on which the symbol of an operator vanishes. -/
theorem symbol_mem_iff {L : Type*} [Field L] (q : K ⊗[k] Y.p.obj S.point →+* L)
    (η : Fin n → L) (l : Fin n) : ((S.weightedCoordinates hc).withCoefficients K).symbol l ∈
      (PrimeSpectrum.comap (eval₂Hom q η) ⊥).asIdeal ↔ if 0 < S.weight l then
        η l = q (algebraMap k _ (c l)) else q (1 ⊗ₜ S.coordinates.coord l) = 0 := by
  rw [mem_comap_bot]
  split_ifs with h
  · refine Eq.congr_left (congrArg (eval₂Hom q η) (if_pos h)) |>.trans ?_
    rw [map_sub, coe_eval₂Hom, eval₂_X, eval₂_C, sub_eq_zero,
      IsScalarTower.algebraMap_apply k K (K ⊗[k] Y.p.obj S.point)]
    rfl
  · refine Eq.congr_left (congrArg (eval₂Hom q η) (if_neg h)) |>.trans ?_
    rw [coe_eval₂Hom, eval₂_C]
    rfl

/-- The covectors on which the symbol of the partner of an operator vanishes. -/
theorem partnerSymbol_mem_iff {L : Type*} [Field L] (q : K ⊗[k] Y.p.obj S.point →+* L)
    (η : Fin n → L) (l : Fin n) : ((S.weightedCoordinates hc).withCoefficients K).partnerSymbol l ∈
      (PrimeSpectrum.comap (eval₂Hom q η) ⊥).asIdeal ↔ if 0 < S.weight l then
        q (1 ⊗ₜ S.coordinates.coord l) = 0 else η l = 0 := by
  rw [mem_comap_bot]
  split_ifs with h
  · refine Eq.congr_left (congrArg (eval₂Hom q η) (if_pos h)) |>.trans ?_
    rw [coe_eval₂Hom, eval₂_C]
    rfl
  · refine Eq.congr_left (congrArg (eval₂Hom q η) (if_neg h)) |>.trans ?_
    rw [coe_eval₂Hom, eval₂_X]

namespace IsDualFrame

variable {I : Finset (Fin n)}
  {v : Fin n → Derivation k (Y.p.obj S.point) (Y.p.obj S.point)} (hv : S.IsDualFrame c I v)
  [IsNoetherianRing K] {M : ModuleCat.{u} (differentialOperators k (Y.p.obj S.point))}
  (α : K →ₐ[k] End M)

include hv in
/-- **The twisted restriction of a module to the affine space is concentrated in one degree**, and
zero there if and only if the module has no vacuum covector. If the module is finitely generated
over the operators and the algebra that acts on it, so is the restriction over the algebra. -/
theorem exactAt_sliceKoszul_iff
    (hE : AddSubgroup.closure {x : M |
      ∃ μ : ℤ, S.scale • (S.weightedCoordinates hc).euler • x = μ • x} = ⊤)
    (hη : ∀ (L : Type u) [Field L] (q : K ⊗[k] Y.p.obj S.point →+* L) (η : Fin n → L),
      S.coordinates.IsCharacteristic α q η → ∀ i ∈ I,
        ∑ l, q (1 ⊗ₜ v i (S.coordinates.coord l)) * η l = 0)
    (hθ : ∀ (L : Type u) [Field L] (q : K ⊗[k] Y.p.obj S.point →+* L) (η : Fin n → L),
      S.coordinates.IsCharacteristic α q η →
        (∀ l, S.weight l ≤ 0 → q (1 ⊗ₜ S.coordinates.coord l) = 0) →
        (∀ l, 0 < S.weight l → η l = q (algebraMap k _ (c l))) →
        (∀ l ∈ I, S.weight l ≤ 0 → η l = 0) → ∀ l,
          q (1 ⊗ₜ S.coordinates.coord l) = 0 ∧ (S.weight l ≤ 0 → η l = 0)) :
    (∀ m, (S.sliceKoszul hc M).ExactAt m ↔ m ≠ -(I.filter fun l => S.weight l ≤ 0).card ∨
      ∀ (L : Type u) [Field L] (q : K ⊗[k] Y.p.obj S.point →+* L) (η : Fin n → L),
        S.coordinates.IsCharacteristic α q η → ∃ l, if 0 < S.weight l then
          η l ≠ q (algebraMap k _ (c l)) else q (1 ⊗ₜ S.coordinates.coord l) ≠ 0) ∧
      ((letI := ModuleCat.actionModule α
        haveI := ModuleCat.isScalarTower_actionModule α
        haveI := ModuleCat.smulCommClass_actionModule α
        Module.Finite (K ⊗[k] differentialOperators k (Y.p.obj S.point)) M) →
          Koszul.IsFiniteAt (fun r => (α r).hom) ((S.weightedCoordinates hc).toEnd M) Finset.univ
            (I.filter fun l => S.weight l ≤ 0)ᶜ.card) := by
  have := S.smooth
  let _ := ModuleCat.actionModule α
  have := ModuleCat.isScalarTower_actionModule α
  have := ModuleCat.smulCommClass_actionModule α
  have : IsNoetherianRing (K ⊗[k] Y.p.obj S.point) := Algebra.FiniteType.isNoetherianRing K _
  let W := S.weightedCoordinates hc
  obtain ⟨e, he, he'⟩ := hv.exists_matrix hc K
  refine (W.exactAt_koszulComplex_iff_of_action (K := K) (M := M) S.scale_pos.ne' hE e
    (fun i hi j hj h => ?_)
    (DifferentialFrame.forall_characteristicPrimes_iff.2 fun L _ q η h i hi => ?_)
    (DifferentialFrame.forall_characteristicPrimes_iff.2 fun L _ q η h hσ hH l => ?_)).imp_left
      fun h1 m => (h1 _ m).trans (or_congr_right
        (DifferentialFrame.forall_characteristicPrimes_iff.trans
          (forall₅_congr fun L _ q η h => exists_congr fun l => ?_)))
  · obtain ⟨hi, hi'⟩ := Finset.mem_filter.1 hi
    obtain ⟨hj, hj'⟩ := Finset.mem_filter.1 hj
    refine he i hi hi' j hj hj' ?_
    have h2 := W.drop_of_nonpos (i := i) hi'.not_gt
    have h3 := W.drop_of_nonpos (i := j) hj'.not_gt
    change (W.drop i : ℤ) = -S.weight i at h2
    change (W.drop j : ℤ) = -S.weight j at h3
    omega
  · obtain ⟨hi, hi'⟩ := Finset.mem_filter.1 hi
    refine (congrArg (· ∈ _) (he' i hi hi')).mp (mem_comap_bot.2 ?_)
    refine Eq.trans ?_ (hη L q η h i hi)
    simp
  · have h2 := hθ L q η h (fun l hl => ?_) (fun l hl => ?_) (fun l hl hl' => ?_) l
    · rw [partnerSymbol_mem_iff]
      split_ifs with hl
      exacts [h2.1, h2.2 (not_lt.1 hl)]
    · have h3 := (symbol_mem_iff hc q η l).1 (hσ l)
      rwa [if_neg hl.not_gt] at h3
    · have h3 := (symbol_mem_iff hc q η l).1 (hσ l)
      rwa [if_pos hl] at h3
    · have h3 := (partnerSymbol_mem_iff hc q η l).1 (hH l (Finset.mem_filter.2 ⟨hl, hl'⟩))
      rwa [if_neg hl'.not_gt] at h3
  · refine (not_congr (symbol_mem_iff hc q η l)).trans ?_
    split_ifs <;> rfl

end IsDualFrame

end DerivedGeometry.ClassicalPrestack.SliceChart

end
