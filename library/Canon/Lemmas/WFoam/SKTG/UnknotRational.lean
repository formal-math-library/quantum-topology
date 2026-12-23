import Canon.Lemmas.KashiwaraVergne.DufloEvenPart
import Canon.Lemmas.KashiwaraVergne.SolutionExists
import Canon.Lemmas.WFoam.SKTG.UnknotArrows
import Canon.Lemmas.WFoam.StrandMap.BaseChange
import Canon.Lemmas.WFoam.UnknotInvariant
import Canon.WFoam.Compatible

/-!
# The invariant of the unknot as arrows over a field of characteristic zero

The even part of the Duflo functions has rational coefficients, and the change of coefficients
from the rational arrow diagrams is injective. So the formula `α ν = exp (2 ι a₊)` over the
complex numbers holds over every field of characteristic zero.

## Main results

* `WFoamB.ArrowAlgebra.codeArrows_apply_eq_exp`: `α ν = exp (2 ι a₊)`.
-/

open GradedCompletion (component exp)
open KV KV.Ass

namespace WFoamB

open SKTG LoopCode StrandWords

namespace ArrowAlgebra

variable {K : Type*} [Field K] [CharZero K]

/-- The even part of the Duflo functions comes from the rational numbers. -/
theorem evenPart_eq_map {u₀ : tder ℚ 2} (hu₀ : IsSolution u₀) {a₀ : PowerSeries ℚ}
    (ha₀ : IsDufloFunction u₀ a₀) {u : tder K 2} (hu : IsSolution u) {a : PowerSeries K}
    (ha : IsDufloFunction u a) :
    evenPart a = PowerSeries.map (algebraMap ℚ K) (evenPart a₀) := by
  obtain ⟨v, -, hv, hva⟩ := isSolution_mapTuple (algebraMap ℚ K) hu₀ ha₀
  refine PowerSeries.ext fun k => ?_
  rw [evenPart, PowerSeries.coeff_mk, PowerSeries.coeff_map, evenPart, PowerSeries.coeff_mk]
  by_cases h : Even k
  · rw [if_pos h, if_pos h, coeff_eq_of_isDufloFunction_of_even hu hv ha hva h,
      PowerSeries.coeff_map]
  · rw [if_neg h, if_neg h, map_zero]

/-- A change of coefficients carries the exponential. -/
theorem map_component_exp {χ : ArrowAlgebra ℚ 1 →+* ArrowAlgebra K 1}
    (hs : ∀ (q : ℚ) x, χ (q • x) = (q : K) • χ x) {X : Series ℚ 1} {Y : Series K 1}
    (h : ∀ d, χ (component (degreePart ℚ 1) d X) = component (degreePart K 1) d Y) (d : ℕ) :
    χ (component (degreePart ℚ 1) d (exp X)) = component (degreePart K 1) d (exp Y) := by
  have hp : ∀ m d, χ (component (degreePart ℚ 1) d (X ^ m)) =
      component (degreePart K 1) d (Y ^ m) := by
    intro m
    induction m with
    | zero =>
      intro d
      rw [pow_zero, pow_zero, GradedCompletion.component_one, GradedCompletion.component_one,
        apply_ite χ, map_one, map_zero]
    | succ m ih =>
      intro d
      rw [pow_succ, pow_succ, GradedCompletion.component_mul, GradedCompletion.component_mul,
        map_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [map_mul, ih, h]
  rw [GradedCompletion.component_exp, GradedCompletion.component_exp, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hs, hp, eq_ratCast, eq_ratCast, Rat.cast_id]

omit [CharZero K] in
/-- A power of the letter is a word. -/
theorem ι_pow_eq_basis (d : ℕ) : FreeAlgebra.ι K (0 : Fin 1) ^ d =
    FreeAlgebra.basisFreeMonoid K (Fin 1) (FreeMonoid.ofList (List.replicate d 0)) := by
  induction d with
  | zero => simp [FreeAlgebra.basisFreeMonoid_apply]
  | succ k ih =>
    rw [pow_succ', ih, List.replicate_succ]
    simp [FreeAlgebra.basisFreeMonoid_apply]

/-- A change of coefficients carries the wheels of a series in one letter. -/
theorem map_component_wheelSum_evalSeries {χ : ArrowAlgebra ℚ 1 →+* ArrowAlgebra K 1}
    (hχ : ∀ D, χ (of ℚ D) = of K D) (hs : ∀ (q : ℚ) x, χ (q • x) = (q : K) • χ x)
    (c : PowerSeries ℚ) (d : ℕ) :
    χ (component (degreePart ℚ 1) d
        ((2 : ℚ) • wheelsOfTr (tr.mk (evalSeries c (Ass.gen (0 : Fin 1)))))) =
      component (degreePart K 1) d ((2 : K) •
        wheelsOfTr (tr.mk (evalSeries (PowerSeries.map (algebraMap ℚ K) c)
          (Ass.gen (0 : Fin 1))))) := by
  have hw : ∀ v : List (Fin 1), χ (wheelClass ℚ v) = wheelClass K v := fun v => by
    rw [wheelClass, wheelClass, map_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    rw [Function.comp_apply, hs, hχ, Rat.cast_intCast]
  rw [LinearMap.map_smul, LinearMap.map_smul, hs, component_wheelSum, component_wheelSum,
    component_evalSeries_gen, component_evalSeries_gen, LinearMap.map_smul, LinearMap.map_smul,
    hs, PowerSeries.coeff_map, eq_ratCast, Rat.cast_ofNat]
  rw [ι_pow_eq_basis, ι_pow_eq_basis, wheelMap_basis, wheelMap_basis, hw]

omit [CharZero K] in
/-- Directing chords commutes with a change of coefficients. -/
theorem codeArrows_sum_cast_smul {β₀ : ChordDiagram.Space ℚ 1 →ₐ[ℚ] ArrowAlgebra ℚ 1}
    (hβ₀ : ∀ (w : Fin 1 → List ℕ) (h : ChordDiagram.IsCode w) (ms : List Mark) (n : ℕ) (ν : ℕ → ℕ),
      ms.Perm (allMarks n) → Set.InjOn ν {a | a ∈ w 0} → ms.map num = (w 0).map ν →
        β₀ (ChordDiagram.Space.of ℚ (ChordDiagram.OnCircles.mk w h)) = flipSum ℚ (fun _ => ms) n)
    {β : ChordDiagram.Space K 1 →ₐ[K] ArrowAlgebra K 1}
    (hβ : ∀ (w : Fin 1 → List ℕ) (h : ChordDiagram.IsCode w) (ms : List Mark) (n : ℕ) (ν : ℕ → ℕ),
      ms.Perm (allMarks n) → Set.InjOn ν {a | a ∈ w 0} → ms.map num = (w 0).map ν →
        β (ChordDiagram.Space.of K (ChordDiagram.OnCircles.mk w h)) = flipSum K (fun _ => ms) n)
    {χ : ArrowAlgebra ℚ 1 →+* ArrowAlgebra K 1} (hχ : ∀ D, χ (of ℚ D) = of K D)
    (hs : ∀ (q : ℚ) x, χ (q • x) = (q : K) • χ x) (c : ChordDiagram.OnCircles 1 →₀ ℚ) :
    β (c.sum fun D q => (q : K) • ChordDiagram.Space.of K D) =
      χ (c.sum fun D q => q • β₀ (ChordDiagram.Space.of ℚ D)) := by
  rw [map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun D _ => ?_
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  have hcount : ∀ a ∈ w 0, (w 0).count a = 2 := fun a ha => by
    have := hw 0 a ha
    rwa [Fin.sum_univ_one] at this
  have hinj : Set.InjOn (w 0).dedup.idxOf {a | a ∈ w 0} := fun a ha b hb e =>
    (List.idxOf_inj (List.mem_dedup.2 ha)).1 e
  rw [map_smul, hs, hβ w hw _ _ _ (firstMarks_perm hcount) hinj (num_firstMarks _ _),
    hβ₀ w hw _ _ _ (firstMarks_perm hcount) hinj (num_firstMarks _ _), flipSum, flipSum, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun T _ => (hχ _).symm)

/-- **The invariant of the unknot as arrows**: `α ν = exp (2 ι a₊)`. -/
theorem codeArrows_apply_eq_exp {β : ChordDiagram.Space K 1 →ₐ[K] ArrowAlgebra K 1}
    (hβ : ∀ (w : Fin 1 → List ℕ) (h : ChordDiagram.IsCode w) (ms : List Mark) (n : ℕ) (ν : ℕ → ℕ),
      ms.Perm (allMarks n) → Set.InjOn ν {a | a ∈ w 0} → ms.map num = (w 0).map ν →
        β (ChordDiagram.Space.of K (ChordDiagram.OnCircles.mk w h)) = flipSum K (fun _ => ms) n)
    {ν : ChordDiagram.Space.Completed K 1} (hν : IsNooseValue.IsUnknotInvariant K ν)
    {u : tder K 2} (hu : IsSolution u) {a : PowerSeries K} (ha : IsDufloFunction u a) (m : ℕ) :
    β (ν m : ChordDiagram.Space K 1) = component (degreePart K 1) m
      (exp ((2 : K) • wheelsOfTr (tr.mk (evalSeries (evenPart a) (Ass.gen (0 : Fin 1)))))) := by
  obtain ⟨u₀, hu₀, -⟩ := exists_isSolution_tau ℚ
  obtain ⟨a₀, ha₀⟩ := hu₀.2
  obtain ⟨β₀, hβ₀⟩ := exists_codeArrows (K := ℚ)
  obtain ⟨βc, hβc⟩ := exists_codeArrows (K := ℂ)
  obtain ⟨χ, hχ, hχs⟩ := exists_ringHom_of_rat (K := K) (n := 1)
  obtain ⟨χc, hχc, hχcs⟩ := exists_ringHom_of_rat (K := ℂ) (n := 1)
  obtain ⟨uc, ac, huc, hac, hC⟩ := exists_evenPart_exp_eq_codeArrows_finalFramedIntegral hβc
  obtain ⟨c, -, hcC, hcK⟩ := hν m
  have key : (c.sum fun D q => q • β₀ (ChordDiagram.Space.of ℚ D)) = component (degreePart ℚ 1) m
      (exp ((2 : ℚ) • wheelsOfTr (tr.mk (evalSeries (evenPart a₀) (Ass.gen (0 : Fin 1)))))) := by
    refine injective_of_map_of hχc hχcs ?_
    rw [← codeArrows_sum_cast_smul hβ₀ hβc hχc hχcs, ← hcC, hC m, evenPart_eq_map hu₀ ha₀ huc hac]
    exact (map_component_exp hχcs (map_component_wheelSum_evalSeries hχc hχcs _) m).symm
  rw [hcK, codeArrows_sum_cast_smul hβ₀ hβ hχ hχs, key, evenPart_eq_map hu₀ ha₀ hu ha]
  exact map_component_exp hχs (map_component_wheelSum_evalSeries hχ hχs _) m

end ArrowAlgebra

end WFoamB
