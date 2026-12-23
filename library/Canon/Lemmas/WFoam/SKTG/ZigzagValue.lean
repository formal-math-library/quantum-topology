import Canon.Lemmas.WFoam.SKTG.FoldVertex
import Canon.Lemmas.WFoam.SKTG.VertexDelete
import Canon.Lemmas.WFoam.StrandMap.Zigzag
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# The zigzag of an associator

By the associator equation the inverse of the associator is a product of four copies of the
vertex series. Its zigzag is the inverse of the square of the wheels in the fold of the vertex
series: the copies at the bends are deleted and the two others fold. This is the computation of
the value `ν` of the unknot in the proof of Bar-Natan–Dancso II, Theorem 4.27.

## Main results

* `WFoamB.ArrowAlgebra.zigzagSeries`: the zigzag on series.
* `WFoamB.ArrowAlgebra.zigzagSeries_mul_exp_eq_one`: the zigzag of the inverse of a solution of
  the associator equation.
-/

open GradedCompletion (component exp)
open FreeAlgebra (gradedPart)
open KV KV.Ass

namespace WFoamB

namespace ArrowAlgebra

open StrandWords

variable {K : Type*} [Field K] {n : ℕ}

/-- On series, the sign of all tails is the sign of the degree. -/
theorem component_tailSignSeries_all (X : Series K n) (d : ℕ) :
    component (degreePart K n) d (tailSignSeries K (fun _ => true) X) =
      (-1 : K) ^ d • component (degreePart K n) d X := by
  rw [component_tailSignSeries]
  have h : ∀ x ∈ degreePart K n d, tailSign K (fun _ => true) x = (-1 : K) ^ d • x := by
    intro x hx
    unfold degreePart at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨D, rfl, rfl⟩ := hy
      exact tailSign_of_all D
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, ha, hb, smul_add]
    | smul c a _ ha => rw [map_smul, ha, smul_comm]
  exact h _ (GradedCompletion.component_mem d X)

/-- Switching all strands is the adjoint with the sign of the degree. -/
theorem switchSeries_all_eq (X : Series K n) :
    switchSeries K (fun _ => true) X =
      tailSignSeries K (fun _ => true) (adjointSeries K X) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_tailSignSeries_all, adjointSeries, component_switchSeries, component_switchSeries,
    component_tailSignSeries_all, map_smul, smul_smul, ← pow_add,
    (Even.neg_one_pow ⟨d, rfl⟩ : (-1 : K) ^ (d + d) = 1), one_smul]

variable (K) in
/-- The zigzag of series. -/
noncomputable def zigzagSeries : Series K 3 →ₗ[K] Series K 1 :=
  GradedCompletion.mapL (zigzag K) zigzag_mem_degreePart

theorem component_zigzagSeries (X : Series K 3) (d : ℕ) :
    component (degreePart K 1) d (zigzagSeries K X) =
      zigzag K (component (degreePart K 3) d X) :=
  GradedCompletion.component_mapL _ _ d X

theorem zigzagSeries_cable_mul (Y : Series K 2) (X : Series K 3) :
    zigzagSeries K (cableSeries K ![0, 1, 1] Y * X) =
      cableSeries K ![0] Y * zigzagSeries K X := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_zigzagSeries, GradedCompletion.component_mul, GradedCompletion.component_mul,
    map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [component_cableSeries, component_cableSeries, component_zigzagSeries, zigzag_cable_mul]

theorem zigzagSeries_mul_cable (Y : Series K 2) (X : Series K 3) :
    zigzagSeries K (X * cableSeries K ![0, 0, 1] Y) =
      zigzagSeries K X * cableSeries K ![1] Y := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_zigzagSeries, GradedCompletion.component_mul, GradedCompletion.component_mul,
    map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [component_cableSeries, component_cableSeries, component_zigzagSeries, zigzag_mul_cable]

variable [CharZero K]

theorem zigzagSeries_placeSeries_mul_placeSeries (X Y : Series K 2) :
    zigzagSeries K (placeSeries K (![1, 2] : Fin 2 → Fin 3) (by decide) X *
        placeSeries K ![0, 1] (by decide) Y) =
      foldSeries K (switchSeries K (fun _ => true) Y) * foldSeries K X := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_zigzagSeries, GradedCompletion.component_mul, GradedCompletion.component_mul,
    map_sum, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [component_placeSeries, component_placeSeries, zigzag_placeHom_mul_placeHom,
    component_foldSeries, component_foldSeries, component_switchSeries]

/-- The series on one strand commute. -/
theorem commute_series_one (X Y : Series K 1) : Commute X Y := by
  refine GradedCompletion.ext fun d => ?_
  rw [GradedCompletion.component_mul, GradedCompletion.component_mul,
    ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Prod.fst_swap, Prod.snd_swap]
  have h := commute_placeHom_one (0 : Fin 1)
    (component (degreePart K 1) p.2 X) (component (degreePart K 1) p.1 Y)
  have e : (![0] : Fin 1 → Fin 1) = fun i => i := funext fun i => Subsingleton.elim _ _
  simp only [e, placeHom_id] at h
  exact h.eq

theorem foldSeries_tailSignSeries (X : Series K 2) :
    foldSeries K (tailSignSeries K (fun _ => true) X) =
      tailSignSeries K (fun _ => true) (foldSeries K X) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_foldSeries, component_tailSignSeries_all, component_tailSignSeries_all, map_smul,
    component_foldSeries]

/-- The even wheels of one letter keep their sign. -/
theorem tailSignSeries_wheelSum_evenPart (a : PowerSeries K) :
    tailSignSeries K (fun _ => true)
        (wheelsOfTr (tr.mk (evalSeries (evenPart a) (Ass.gen (0 : Fin 1)))) : Series K 1) =
      wheelsOfTr (tr.mk (evalSeries (evenPart a) (Ass.gen (0 : Fin 1)))) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_tailSignSeries_all, component_wheelSum, component_evalSeries_gen,
    evenPart, PowerSeries.coeff_mk]
  rcases Nat.even_or_odd d with he | ho
  · rw [he.neg_one_pow, one_smul]
  · rw [if_neg (Nat.not_even_iff_odd.2 ho), zero_smul, map_zero, smul_zero]

omit [CharZero K] in
/-- The short arrow changes its sign. -/
theorem tailSignSeries_treeSeries_gen :
    tailSignSeries K (fun _ => true) (treeSeries (fun _ : Fin 1 => (Ass.gen 0 : Ass K (Fin 1)))) =
      -treeSeries (fun _ : Fin 1 => (Ass.gen 0 : Ass K (Fin 1))) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_tailSignSeries_all, map_neg, component_treeSeries, Fin.sum_univ_one, component_gen]
  by_cases hd : d = 1
  · rw [hd, pow_one, neg_one_smul]
  · rw [if_neg hd, map_zero, smul_zero, neg_zero]

/-- **The zigzag of the inverse associator.** For a normalised solution `u` of the associator
equation with Duflo function `a` it is `exp (-2 ι a₊)`. -/
theorem zigzagSeries_mul_exp_eq_one {Φ : Ass K (Fin 3)} (hA : IsHorizontalChordAssociator Φ)
    {u : tder K 2} (hu : IsSolution u) {a : PowerSeries K} (ha : IsDufloFunction u a)
    (h1 : component (gradedPart K (Fin 2)) 1 ((u : Fin 2 → Ass K (Fin 2)) 1) = 0)
    (hass : IsAssociatorSolution Φ u) {W' : Series K 3}
    (hW : W' * Ass.evalGen ![chordArrows K (0 : Fin 3) 1, chordArrows K 0 2, chordArrows K 1 2] Φ =
      1) :
    zigzagSeries K W' *
      exp ((2 : K) • wheelsOfTr (tr.mk (evalSeries (evenPart a) (Ass.gen (0 : Fin 1))))) = 1 := by
  set E : Series K 1 := wheelsOfTr (tr.mk (evalSeries (evenPart a) (Ass.gen (0 : Fin 1))))
  set t : Series K 1 := treeSeries (fun _ : Fin 1 => Ass.gen 0)
  obtain ⟨D, b, hD, hVs, -⟩ := exists_isVertexSeries_of_isDufloFunction hu ha
  set V : Series K 2 := exp (wheelsOfTr b + upper D 0) with hV
  have hVu : IsVertexTangentialAut V u := by
    obtain ⟨b', e⟩ := exists_exp_wheelSum_mul_exp_treeSeries D b
    refine ⟨b', D, by rw [hV, e, treeSeries_coe, wheelSum_mk], ?_⟩
    rw [hD, ins_ins]
    refine congrArg tanExp (Eq.trans (ins_some _).symm ?_)
    congr 1
    funext i
    fin_cases i <;> rfl
  have hU : V * adjointSeries K V = 1 := hVs.unitary
  have hU' : adjointSeries K V * V = 1 := by
    obtain ⟨w, hw⟩ := GradedCompletion.isUnit_of_component_zero_eq_one V hVs.component_zero
    have e : adjointSeries K V = ↑w⁻¹ := by
      rw [← mul_one (↑w⁻¹ : Series K 2), ← hU, ← mul_assoc, ← hw, Units.inv_mul, one_mul]
    rw [e, ← hw, Units.inv_mul]
  have heq := (isAssociatorSolution_iff_series hA hVu hU).1 hass
  set V' := adjointSeries K V
  set W := Ass.evalGen ![chordArrows K (0 : Fin 3) 1, chordArrows K 0 2, chordArrows K 1 2] Φ
  set P01 := placeSeries K (![0, 1] : Fin 2 → Fin 3) (by decide) with hP01
  set P12 := placeSeries K (![1, 2] : Fin 2 → Fin 3) (by decide) with hP12
  set C001 := cableSeries K (![0, 0, 1] : Fin 3 → Fin 2)
  set C011 := cableSeries K (![0, 1, 1] : Fin 3 → Fin 2)
  have hW' : W' = C011 V' * (P12 V' * P01 V) * C001 V := by
    have e1 : (C011 V' * (P12 V' * P01 V) * C001 V) * W = 1 := by
      rw [mul_assoc (C011 V'), mul_assoc (C011 V'), mul_assoc (P12 V'), mul_assoc (P12 V'), heq,
        ← mul_assoc (P12 V'), ← map_mul, hU', map_one, one_mul, ← map_mul, hU', map_one]
    have e2 : IsUnit W := by
      refine GradedCompletion.isUnit_of_component_zero_eq_one _ ?_
      have := congrArg (component (degreePart K 3) 0) e1
      have hV0 : component (degreePart K 2) 0 V' = 1 := by
        have := congrArg (component (degreePart K 2) 0) hU
        rwa [GradedCompletion.component_zero_mul, GradedCompletion.component_zero_one,
          hVs.component_zero, one_mul] at this
      simp only [GradedCompletion.component_zero_mul, GradedCompletion.component_zero_one,
        component_placeSeries, component_cableSeries, C001, C011, P01, P12, hVs.component_zero,
        hV0, map_one, one_mul] at this
      exact this
    exact e2.mul_left_injective (hW.trans e1.symm)
  have hdel : ∀ j : Fin 2, cableSeries K ![j] V = 1 := cableSeries_single_eq_one hVu hU
  have hdel' : cableSeries K ![0] V' = 1 := by
    have := congrArg (cableSeries K (![0] : Fin 1 → Fin 2)) hU'
    rwa [map_mul, map_one, hdel, mul_one] at this
  rw [hW', zigzagSeries_mul_cable, zigzagSeries_cable_mul, hdel', hdel, one_mul, mul_one,
    zigzagSeries_placeSeries_mul_placeSeries, switchSeries_all_eq, foldSeries_tailSignSeries]
  set σ := tailSignSeries K (fun _ : Fin 1 => true)
  set G := foldSeries K V'
  set F := foldSeries K V
  have hG : G * F = 1 := by rw [← map_mul, hU', map_one]
  have hF : F = exp E * exp (-((1 / 2 : K) • t)) :=
    foldSeries_eq_of_isVertexSeries hu ha h1 hD hVs
  have hE0 : component (degreePart K 1) 0 E = 0 :=
    component_wheelSum_mk_eq_zero _ 0 fun h => absurd h (by decide)
  have ht0 : component (degreePart K 1) 0 t = 0 := by
    rw [component_treeSeries, Fin.sum_univ_one, component_gen, if_neg (by decide), map_zero]
  have hs0 : ∀ s : K, component (degreePart K 1) 0 (s • t) = 0 := fun s => by
    rw [map_smul, ht0, smul_zero]
  have hσF : σ F * F = exp ((2 : K) • E) := by
    rw [hF, map_mul, show σ (exp E) = exp (σ E) from GradedCompletion.map_exp _ _ _,
      show σ (exp (-((1 / 2 : K) • t))) = exp (σ (-((1 / 2 : K) • t))) from
        GradedCompletion.map_exp _ _ _, tailSignSeries_wheelSum_evenPart, map_neg, map_smul,
      tailSignSeries_treeSeries_gen, smul_neg, neg_neg, two_smul,
      GradedCompletion.exp_add hE0 hE0 (Commute.refl _), Commute.mul_mul_mul_comm
        (commute_series_one _ _), ← GradedCompletion.exp_add (hs0 _)
        (by rw [map_neg, hs0, neg_zero]) (commute_series_one _ _), add_neg_cancel,
      GradedCompletion.exp_zero, mul_one]
  calc σ G * G * exp ((2 : K) • E) = σ G * G * (σ F * F) := by rw [hσF]
    _ = σ (G * F) * (G * F) := by
      rw [map_mul, mul_assoc, ← mul_assoc G, (commute_series_one G (σ F)).eq, mul_assoc (σ F),
        ← mul_assoc]
    _ = 1 := by rw [hG, map_one, one_mul]

end ArrowAlgebra

end WFoamB
