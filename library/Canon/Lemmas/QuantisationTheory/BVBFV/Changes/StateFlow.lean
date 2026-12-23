/-
The flow of the generators of a polynomial path moves closed states.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.ChangePath
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.Degree
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.LaplacianCommutes
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.PathEndomorphisms
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.SimpleSeries

/-!
# The flow of the generators

Let the boundary operators along a path be a series in the time whose derivative is the commutator
with a series of simple operators.  The flow of these generators commutes with the Laplacian of the
residual fields and carries the first boundary operator to the others.  So it moves a closed state
along closed states: it is a change of data.

## Main results

* `QuantisationTheory.BVBFV.exists_areJoined_flow`: **the flow is a change of data.**
-/

open Finset hiding range
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

section Families

variable {α : Type*} {wt : α → ℤ} {R : Submodule (LaurentSeries ℂ) (α → LaurentSeries ℂ)}
  {τ Ω : ℕ → (α → LaurentSeries ℂ) → α → LaurentSeries ℂ} {r : ℤ}
  {E : (α → LaurentSeries ℂ) → α → LaurentSeries ℂ} {F : α → LaurentSeries ℂ}

/-- Sums of families add. -/
theorem IsOrderSum.add {K K' : ℕ → α → LaurentSeries ℂ} {S S' : α → LaurentSeries ℂ}
    (h : IsOrderSum K S) (h' : IsOrderSum K' S') : IsOrderSum (fun k => K k + K' k) (S + S') :=
  fun l e => ⟨((h l e).1.union (h' l e).1).subset (Function.support_add _ _), by
    rw [Pi.add_apply, HahnSeries.coeff_add, (h l e).2, (h' l e).2,
      ← finsum_add_distrib (h l e).1 (h' l e).1]
    rfl⟩

/-- A family with one member has it as its sum. -/
theorem isOrderSum_single (S : α → LaurentSeries ℂ) (t : ℂ) :
    IsOrderSum (fun k => (HahnSeries.C (t ^ k) : LaurentSeries ℂ) • if k = 0 then S else 0) S :=
  fun l e => by
    have h : ∀ k ≠ 0, (((HahnSeries.C (t ^ k) : LaurentSeries ℂ) •
        if k = 0 then S else 0) l).coeff e = 0 := fun k hk => by simp [hk]
    refine ⟨(Set.finite_singleton 0).subset fun k hk => by_contra fun h' => hk (h k h'), ?_⟩
    rw [finsum_eq_single _ 0 h]
    simp

/-- One operator as a family. -/
theorem isOrderFamily_single (hmem : ∀ F ∈ R, E F ∈ R) (hadd : ∀ F G, E (F + G) = E F + E G)
    (hsmul : ∀ (z : LaurentSeries ℂ) F, E (z • F) = z • E F)
    (hshift : ∀ F c, HasOrderAtLeast wt c F → HasOrderAtLeast wt (c + r) (E F)) :
    IsOrderFamily wt R r fun i F => if i = 0 then E F else 0 := by
  refine ⟨fun i F hF => ?_, fun i F _ G _ => ?_, fun i z F _ => ?_, fun i F _ c hc => ?_,
    fun d => ⟨1, fun i hi F _ c _ => ?_⟩⟩
  · split_ifs
    exacts [hmem F hF, R.zero_mem]
  · split_ifs
    exacts [hadd F G, (add_zero 0).symm]
  · split_ifs
    exacts [hsmul z F, (smul_zero z).symm]
  · split_ifs
    exacts [hshift F c hc, hasOrderAtLeast_zero]
  · rw [if_neg (by omega)]
    exact hasOrderAtLeast_zero

/-- **The flow keeps closed functions**: if `E` commutes with the generators and `E + Ω 0` kills
`F`, then `E` plus the sum of the family at time `t` kills the flow of `F`. -/
theorem eq_neg_of_isOrderSum_flow (hτ : IsOrderFamily wt R 1 τ) (hΩ : IsOrderFamily wt R r Ω)
    (hcomm : ∀ j : ℕ, ∀ G ∈ R, (HahnSeries.C (j + 1 : ℂ) : LaurentSeries ℂ) • Ω (j + 1) G =
      ∑ i ∈ Finset.range (j + 1), (τ i (Ω (j - i) G) - Ω (j - i) (τ i G)))
    (hE : IsOrderFamily wt R r fun i F => if i = 0 then E F else 0)
    (hτE : ∀ i, ∀ G ∈ R, τ i (E G) = E (τ i G)) (hF : F ∈ R) (h0 : E F + Ω 0 F = 0) {c : ℤ}
    (hc : HasOrderAtLeast wt c F) {t : ℂ} {S S' : α → LaurentSeries ℂ}
    (hS : IsOrderSum (fun k => (HahnSeries.C (t ^ k) : LaurentSeries ℂ) • flowTerm τ F k) S)
    (hSR : S ∈ R)
    (hS' : IsOrderSum (fun k => (HahnSeries.C (t ^ k) : LaurentSeries ℂ) • Ω k S) S') :
    E S + S' = 0 := by
  have hadd : IsOrderFamily wt R r fun i F => (if i = 0 then E F else 0) + Ω i F :=
    ⟨fun i F hF => R.add_mem (hE.mem i F hF) (hΩ.mem i F hF),
      fun i F hF G hG => by
        rw [hΩ.map_add i F hF G hG, add_add_add_comm]
        exact congrArg (· + _) (hE.map_add i F hF G hG),
      fun i z F hF => by
        rw [hΩ.map_smul i z F hF, smul_add]
        exact congrArg (· + _) (hE.map_smul i z F hF),
      fun i F hF c hc l e he => by
        rw [Pi.add_apply, HahnSeries.coeff_add, hE.shift i F hF c hc l e he,
          hΩ.shift i F hF c hc l e he, add_zero],
      fun d => by
        obtain ⟨m, hm⟩ := hE.eventually d
        obtain ⟨m', hm'⟩ := hΩ.eventually d
        refine ⟨max m m', fun i hi F hF c hc l e he => ?_⟩
        rw [Pi.add_apply, HahnSeries.coeff_add, hm i (le_of_max_le_left hi) F hF c hc l e he,
          hm' i (le_of_max_le_right hi) F hF c hc l e he, add_zero]⟩
  have hflow : ∀ k, flowTerm τ 0 k = 0 := fun k => by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      match k with
      | 0 => exact flowTerm_zero
      | k + 1 =>
        rw [flowTerm, Finset.sum_eq_zero fun i _ => by rw [ih _ (by omega), hτ.map_zero], smul_zero]
  have h := isOrderSum_intertwine (S' := 0) hτ hadd (fun j G hG => ?_) hF hc hS hSR fun l e => ?_
  · refine IsOrderSum.eq ?_ h
    have := (isOrderSum_single (E S) t).add hS'
    simpa only [smul_add] using this
  · simp only [Nat.add_one_ne_zero, if_false, zero_add, hcomm j G hG]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hτ.map_add i _ (hE.mem _ G hG) _ (hΩ.mem _ G hG)]
    split_ifs
    · rw [hτE i G hG, add_sub_add_left_eq_sub]
    · rw [hτ.map_zero, zero_add, zero_add]
  · simp [h0, hflow, Function.support]

end Families

section Modules

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (A T : Module.End R M) (x : M)

theorem commutator_neg : (A * -T - -T * A) x = T (A x) - A (T x) := by
  rw [mul_neg, neg_mul, sub_neg_eq_add, neg_add_eq_sub]
  rfl

theorem apply_zero_sub_neg : A 0 - (-T) x = T x := by
  rw [map_zero, LinearMap.neg_apply, zero_sub, neg_neg]

end Modules

variable {n : ℕ} {ι : Type} [Fintype ι] {P : PolarisedManifold n} (W : ResidualSpace P)

/-- **The flow of the generators is a change of data** with operators in every space `𝒯` to which
those of the generators belong. -/
theorem exists_areJoined_flow (hn : 1 ≤ n) {L : ℕ → OperatorCoefficients n P.N ι}
    (hL : IsPolynomialGenerator P.aPart L)
    {𝒯 : Submodule (LaurentSeries ℂ) (StateOperator P ι W.deg)}
    (h𝒯 : ∀ (t : ℝ) (T : StateOperator P ι W.deg), (∀ F l e, ((T F).1 l).coeff e =
      seriesOperator P.boundaryOrientation (timeCoefficient L t) F.1 l e) → T ∈ 𝒯)
    (hkeep : ∀ i, ∀ F ∈ boundedSymmetricFunctionals n P.N ι W.Res P.aPart W.deg,
      functionalOfValues (seriesOperator P.boundaryOrientation (L i) F) ∈
        boundedSymmetricFunctionals n P.N ι W.Res P.aPart W.deg)
    {Ω : ℕ → (List (W.gaugeData.variables ι).Point → LaurentSeries ℂ) →
      List (W.gaugeData.variables ι).Point → LaurentSeries ℂ}
    (hΩ : IsOrderFamily listWeight (boundedSymmetricFunctionals n P.N ι W.Res P.aPart W.deg) 1 Ω)
    (hcomm : ∀ j : ℕ, ∀ F ∈ boundedSymmetricFunctionals n P.N ι W.Res P.aPart W.deg,
      (HahnSeries.C (j + 1 : ℂ) : LaurentSeries ℂ) • Ω (j + 1) F =
        ∑ i ∈ Finset.range (j + 1),
          (functionalOfValues (seriesOperator P.boundaryOrientation (L i) (Ω (j - i) F)) -
            Ω (j - i) (functionalOfValues (seriesOperator P.boundaryOrientation (L i) F))))
    {D : StateOperator P ι W.deg} (hD : ∀ F, (D F).1 =
      (HahnSeries.single 2 1 : LaurentSeries ℂ) • NormalisedMaster.laplacian W F.1)
    {B : ℝ → StateOperator P ι W.deg}
    (hB : ∀ (t : ℝ) F, IsOrderSum (fun i => (HahnSeries.C ((t : ℂ) ^ i) : LaurentSeries ℂ) •
      Ω i F.1) (B t F).1)
    (φ : OrderedStates P ι W.deg) :
    ∃ ψ : OrderedStates P ι W.deg,
      IsOrderSum (flowTerm (fun i F =>
        functionalOfValues (seriesOperator P.boundaryOrientation (L i) F)) φ.1) ψ.1 ∧
      ((D + B 0) φ = 0 → AreJoined 𝒯 D (B 0) (B 1) φ ψ) := by
  let T : ℕ → (List (W.gaugeData.variables ι).Point → LaurentSeries ℂ) →
    List (W.gaugeData.variables ι).Point → LaurentSeries ℂ :=
    fun i F => functionalOfValues (seriesOperator P.boundaryOrientation (L i) F)
  have hT := isOrderFamily_seriesOperator (oN := P.boundaryOrientation) hL hkeep
  have hsub : ∀ F : OrderedStates P ι W.deg,
      F.1 ∈ boundedSymmetricFunctionals n P.N ι W.Res P.aPart W.deg := fun F =>
    mem_boundedSymmetric_of_mem_boundedOrderStates F.2
  have hTH : IsOrderFamily listWeight (OrderedStates P ι W.deg) 1 T :=
    ⟨fun i F hF => seriesOperator_mem_boundedOrderStates hn P.isClopen_aPart (hL.simple i) hF
        (hkeep i F (hsub ⟨F, hF⟩)).1.1 (hkeep i F (hsub ⟨F, hF⟩)).2,
      fun i F hF G hG => hT.map_add i F (hsub ⟨F, hF⟩) G (hsub ⟨G, hG⟩),
      fun i z F hF => hT.map_smul i z F (hsub ⟨F, hF⟩),
      fun i F hF => hT.shift i F (hsub ⟨F, hF⟩),
      fun d => (hT.eventually d).imp fun m hm i hi F hF => hm i hi F (hsub ⟨F, hF⟩)⟩
  obtain ⟨U, hU⟩ := exists_polynomialFlow_boundedOrderStates hTH
  obtain ⟨hU₀, hU⟩ := hU φ.1 φ.2
  obtain ⟨c, hc⟩ := φ.2.2
  let Ψ : ℝ → OrderedStates P ι W.deg := fun t => ⟨U t φ.1, (hU t).1⟩
  refine ⟨Ψ 1, ?_, fun hφ => ?_⟩
  · have h := (hU 1).2.1
    simp only [Complex.ofReal_one, one_pow, map_one, one_smul] at h
    exact h
  obtain ⟨τ, hτ, hder⟩ := exists_generatingPath hn P.isClopen_aPart hL hkeep hΩ hcomm hB
  have hsimple := fun t => isSimpleGenerator_timeCoefficient hL t
  have hraise : ∀ (t : ℝ) (d : ℤ) (F : OrderedStates P ι W.deg),
      HasOrderAtLeast listWeight d F.1 → HasOrderAtLeast listWeight (d + 1) (B t F).1 :=
    fun t d F hF => (hB t F).hasOrderAtLeast fun i => (hΩ.shift i F.1 (hsub F) d hF).const_smul _
  have hclosed : ∀ t : ℝ, (D + B t) (Ψ t) = 0 := fun t => Subtype.ext <| by
    refine Eq.trans ?_ (eq_neg_of_isOrderSum_flow (r := 1)
      (E := fun F => (HahnSeries.single 2 1 : LaurentSeries ℂ) • NormalisedMaster.laplacian W F)
      hT hΩ hcomm (isOrderFamily_single (fun F hF => Submodule.smul_mem _ _
        (laplacian_mem_boundedSymmetric W hF)) (fun F G => by rw [laplacian_add, smul_add])
        (fun z F => by rw [laplacian_smul, smul_comm]) fun F c hc => ?_) (fun i G hG => ?_) (hsub φ)
      ?_ hc (hU t).2.1 (hsub (Ψ t)) (hB t (Ψ t)))
    · exact congrArg (· + (B t (Ψ t)).1) (hD (Ψ t))
    · refine HasOrderAtLeast.mono (VanishesBelow.series_smul (hasOrderAtLeast_laplacian W hc) _) ?_
      rw [HahnSeries.order_single one_ne_zero]
      omega
    · rw [hT.map_smul i _ _ (laplacian_mem_boundedSymmetric W hG)]
      exact congrArg _ (seriesOperator_laplacian W hL hkeep hG i)
    · have h₀ : (B 0 φ).1 = Ω 0 φ.1 := funext fun l => HahnSeries.ext (funext fun e => by
        rw [(hB 0 φ l e).2, finsum_eq_single _ 0 fun i hi => by simp [hi]]
        simp)
      rw [← h₀, ← hD φ]
      exact congrArg Subtype.val hφ
  refine ⟨B, fun t => -τ t, Ψ, fun _ => 0, c, ⟨fun t _ => ⟨?_, fun m F hF l hl => ?_,
      fun d F hF l e he => hraise t d F hF l e (by omega), fun d F hF l e he => ?_,
        fun F l e => ?_⟩, fun t _ => ⟨hclosed t, fun _ _ => rfl, fun l e => ?_⟩⟩,
    fun t _ => ⟨?_, neg_mem (h𝒯 t _ (hτ t))⟩, rfl, rfl, Subtype.ext hU₀, rfl⟩
  · exact neg_mem (NonUnitalAlgebra.subset_adjoin _
      (Or.inr (isSimpleSeries_of_coeff (by omega) (hsimple t) (hτ t))))
  · ext e
    show (-(τ t F).1 l).coeff e = 0
    rw [HahnSeries.coeff_neg, hτ, seriesOperator_eq_zero_of_hasDegree _ (hsimple t) F.2.1.1 hF hl,
      neg_zero]
  · show (-(τ t F).1 l).coeff e = 0
    rw [HahnSeries.coeff_neg, hτ, seriesOperator_eq_zero_of_le _ (hsimple t) F.2.1.1 hF l e he,
      neg_zero]
  · refine (hder F t l e).hasDerivWithinAt.congr_deriv ?_
    rw [commutator_neg]
    exact (HahnSeries.coeff_sub).symm
  · refine ((hU t).2.2 l e).2.hasDerivWithinAt.congr_deriv ?_
    obtain ⟨⟨hform, d, hd⟩, -⟩ := hsub (Ψ t)
    rw [apply_zero_sub_neg, hτ, (seriesOperator_timeCoefficient hL hform hd t l e).2]
    exact finsum_congr fun i => by
      rw [coeff_functionalOfValues_seriesOperator (hL.simple i) hform hd]
  · exact (hU t).2.1.hasOrderAtLeast fun k => (hasOrderAtLeast_flowTerm hTH φ.2 hc k).const_smul _

end QuantisationTheory.BVBFV
