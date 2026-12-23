import Canon.Lemmas.KashiwaraVergne.Associator
import Canon.Lemmas.KashiwaraVergne.AssociatorConjugator
import Mathlib.Algebra.Star.Free

/-!
# The hexagon relation of the associators of Kashiwara–Vergne theory

The hexagon equations of `KV.IsDrinfeldAssociator Φ` hold between operators on series in three
variables.  The operators of the chords `t^{1,3}` and `t^{2,3}` generate a free algebra: applied to
the third variable they give back every series in two variables.  So the hexagon relation holds in
the free algebra, in the form that Drinfeld gives to it, for the series `Φ(B, A)`.

## Main results

* `RefinedNotions.DrinfeldSeries.eq_one_of_opSum_eq_one`: a series in `t^{1,3}` and `t^{2,3}` that is
  the identity on series in three variables is `1`.
* `RefinedNotions.DrinfeldSeries.hexagon_swap`: the hexagon relation of Drinfeld for `Φ(B, A)`.
-/

open KV KV.Ass Associator
open GradedCompletion (degreeGE component)
open FreeAlgebra (gradedPart)

namespace RefinedNotions.DrinfeldSeries

variable {K : Type*} [Field K]

/-- Zero is put for the third of three variables. -/
noncomputable def forget : Ass K (Fin 3) →ₗ[K] Ass K (Fin 2) :=
  subst ![gen 0, gen 1, 0]

theorem isFilteredAlgHom_forget : IsFilteredAlgHom (forget (K := K)) :=
  isFilteredAlgHom_subst _

theorem forget_gen (k : Fin 3) :
    forget (gen k : Ass K (Fin 3)) = (![gen 0, gen 1, 0] : Fin 3 → Ass K (Fin 2)) k :=
  subst_gen_of_coeff_nil (by fin_cases k <;> simp [coeff_gen])

/-- The tangential derivation of the chord that joins the strand `j` to the third strand. -/
noncomputable def lastDer (j : Fin 2) : Module.End K (Ass K (Fin 3)) :=
  tupleDer (infBraid K 3 j.castSucc 2)

theorem forget_lastDer (j : Fin 2) (f : Ass K (Fin 3)) : forget (lastDer j f) = 0 := by
  have h := isFilteredAlgHom_forget.apply_tupleDer (infBraid K 3 j.castSucc 2) (0 : Fin 2 → _)
    (fun k => ?_) f
  · rw [lastDer, h, tupleDer_zero, LinearMap.zero_apply]
  · rw [tupleDer_zero, LinearMap.zero_apply, tupleDer_gen, map_sub, isFilteredAlgHom_forget.2.1,
      isFilteredAlgHom_forget.2.1]
    fin_cases j <;> fin_cases k <;> simp [infBraid, forget_gen]

/-- The series without constant term in which every word contains the third variable, up to the
words that end with it. -/
def IsFar (f : Ass K (Fin 3)) : Prop :=
  coeff [] f = 0 ∧ forget (partialDeriv 0 f) = 0 ∧ forget (partialDeriv 1 f) = 0

theorem coeff_nil_infBraid (j : Fin 2) (i : Fin 3) :
    coeff [] (infBraid K 3 j.castSucc 2 i) = 0 := by
  fin_cases j <;> fin_cases i <;> simp [infBraid, coeff_gen]

theorem isFar_gen : IsFar (gen 2 : Ass K (Fin 3)) := by
  refine ⟨by simp [coeff_gen], ?_, ?_⟩ <;> simp [partialDeriv_gen]

theorem coeff_nil_lastDer (j : Fin 2) (f : Ass K (Fin 3)) : coeff [] (lastDer j f) = 0 := by
  have h := raisesDegree_tupleDer (infBraid K 3 j.castSucc 2) 0 f (mem_degreeGE_zero f)
  exact mem_degreeGE_iff_coeff.1 h [] (by simp)

theorem IsFar.lastDer {f : Ass K (Fin 3)} (hf : IsFar f) (j : Fin 2) :
    IsFar (lastDer j f) ∧ forget (partialDeriv 2 (DrinfeldSeries.lastDer j f)) =
      forget (partialDeriv 2 f) * -gen j := by
  have hd := fun k => partialDeriv_tupleDer (coeff_nil_infBraid (K := K) j) hf.1 k
  have hm := isFilteredAlgHom_forget (K := K).2.1
  have h0 := fun k => forget_lastDer j (partialDeriv k f)
  have h2 : ∀ k : Fin 2, forget (partialDeriv k.castSucc f) = 0 := fun k => by
    fin_cases k
    exacts [hf.2.1, hf.2.2]
  have key : ∀ k, forget (partialDeriv k (DrinfeldSeries.lastDer j f)) =
      if k = 2 then -(forget (partialDeriv 2 f) * gen j) else 0 := fun k => by
    have h3 : ∀ g, forget (tupleDer (infBraid K 3 j.castSucc 2) g) = 0 := forget_lastDer j
    rw [DrinfeldSeries.lastDer, hd k, map_sub, map_add, h3, map_sum, Fin.sum_univ_three]
    simp only [hm]
    have e0 := h2 0
    have e1 := h2 1
    simp only [Fin.castSucc_zero, Fin.castSucc_one] at e0 e1
    rw [e0, e1]
    fin_cases j <;> fin_cases k <;>
      simp [infBraid, forget_gen, partialDeriv_gen, e0, e1]
  refine ⟨⟨coeff_nil_lastDer j f, ?_, ?_⟩, ?_⟩
  · rw [key, if_neg (by decide)]
  · rw [key, if_neg (by decide)]
  · rw [key, if_pos rfl]
    exact (mul_neg (forget (partialDeriv 2 f)) (gen j)).symm

/-- The word of a polynomial in the two chords, read backwards and with signs. -/
noncomputable def back (P : FreeAlgebra K (Fin 2)) : FreeAlgebra K (Fin 2) :=
  FreeAlgebra.lift K (fun y => -FreeAlgebra.ι K y) (star P)

theorem lift_neg_gen (P : FreeAlgebra K (Fin 2)) :
    FreeAlgebra.lift K (fun y => -gen y : Fin 2 → Ass K (Fin 2)) P =
      FreeAlgebra.lift K (gen : Fin 2 → Ass K (Fin 2))
        (FreeAlgebra.lift K (fun y => -FreeAlgebra.ι K y) P) := by
  have h : FreeAlgebra.lift K (fun y => -gen y : Fin 2 → Ass K (Fin 2)) =
      (FreeAlgebra.lift K (gen : Fin 2 → Ass K (Fin 2))).comp
        (FreeAlgebra.lift K fun y => -FreeAlgebra.ι K y) :=
    FreeAlgebra.hom_ext (by funext y; simp)
  rw [h, AlgHom.comp_apply]

theorem back_back (P : FreeAlgebra K (Fin 2)) : back (back P) = P := by
  have h : ∀ Q : FreeAlgebra K (Fin 2), star (FreeAlgebra.lift K (fun y => -FreeAlgebra.ι K y) Q) =
      FreeAlgebra.lift K (fun y => -FreeAlgebra.ι K y) (star Q) := fun Q => by
    induction Q using FreeAlgebra.induction with
    | grade0 r => simp only [AlgHom.commutes, FreeAlgebra.star_algebraMap]
    | grade1 x => simp only [FreeAlgebra.lift_ι_apply, star_neg, FreeAlgebra.star_ι]
    | mul a b ha hb => simp only [map_mul, star_mul, ha, hb]
    | add a b ha hb => simp only [map_add, star_add, ha, hb]
  have h' : (FreeAlgebra.lift K fun y => -FreeAlgebra.ι K y).comp
      (FreeAlgebra.lift K fun y => -FreeAlgebra.ι K y) = AlgHom.id K (FreeAlgebra K (Fin 2)) :=
    FreeAlgebra.hom_ext (by funext y; simp)
  rw [back, back, h, star_star, ← AlgHom.comp_apply, h', AlgHom.id_apply]

theorem back_mem {d : ℕ} {P : FreeAlgebra K (Fin 2)} (hP : P ∈ gradedPart K (Fin 2) d) :
    back P ∈ gradedPart K (Fin 2) d := by
  refine lift_mem_gradedPart (fun x => Submodule.neg_mem _ (ι_mem_gradedPart_one x)) ?_
  have key : ∀ d, ∀ P ∈ gradedPart K (Fin 2) d, star P ∈ gradedPart K (Fin 2) d := by
    intro d
    induction d with
    | zero =>
      intro P hP
      rw [FreeAlgebra.gradedPart, pow_zero, Submodule.mem_one] at hP ⊢
      obtain ⟨r, rfl⟩ := hP
      exact ⟨r, (FreeAlgebra.star_algebraMap r).symm⟩
    | succ d ih =>
      intro P hP
      rw [FreeAlgebra.gradedPart, pow_succ] at hP
      rw [FreeAlgebra.gradedPart, pow_succ']
      induction hP using Submodule.mul_induction_on' with
      | mem_mul_mem m hm n hn =>
        rw [star_mul]
        refine Submodule.mul_mem_mul ?_ (ih m hm)
        induction hn using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨y, rfl⟩ := hx
          rw [FreeAlgebra.star_ι]
          exact Submodule.subset_span ⟨y, rfl⟩
        | zero => rw [star_zero]; exact Submodule.zero_mem _
        | add x y _ _ hx hy => rw [star_add]; exact Submodule.add_mem _ hx hy
        | smul r x _ hx =>
          rw [Algebra.smul_def, star_mul, FreeAlgebra.star_algebraMap, ← Algebra.commutes,
            ← Algebra.smul_def]
          exact Submodule.smul_mem _ r hx
      | add x _ y _ hx hy => rw [star_add]; exact Submodule.add_mem _ hx hy
  exact key d P hP

/-- A polynomial in the two chords multiplies the words that end with the third variable by the
polynomial read backwards. -/
theorem forget_partialDeriv_lift (P : FreeAlgebra K (Fin 2)) :
    ∀ f : Ass K (Fin 3), IsFar f → IsFar (FreeAlgebra.lift K lastDer P f) ∧
      forget (partialDeriv 2 (FreeAlgebra.lift K lastDer P f)) =
        forget (partialDeriv 2 f) * FreeAlgebra.lift K (gen : Fin 2 → Ass K (Fin 2)) (back P) := by
  simp only [back, ← lift_neg_gen]
  induction P using FreeAlgebra.induction with
  | grade0 r =>
    intro f hf
    rw [AlgHom.commutes, Module.algebraMap_end_apply, FreeAlgebra.star_algebraMap,
      AlgHom.commutes]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [map_smul, hf.1, smul_zero]
    · rw [map_smul, map_smul, hf.2.1, smul_zero]
    · rw [map_smul, map_smul, hf.2.2, smul_zero]
    · rw [map_smul, map_smul, ← Algebra.commutes, ← Algebra.smul_def]
  | grade1 x =>
    intro f hf
    rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.star_ι, FreeAlgebra.lift_ι_apply]
    exact hf.lastDer x
  | mul a b ha hb =>
    intro f hf
    have h1 := hb f hf
    have h2 := ha _ h1.1
    rw [map_mul, Module.End.mul_apply, star_mul, map_mul, ← mul_assoc, ← h1.2]
    exact h2
  | add a b ha hb =>
    intro f hf
    have h1 := ha f hf
    have h2 := hb f hf
    rw [map_add, LinearMap.add_apply, star_add]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [map_add, h1.1.1, h2.1.1, add_zero]
    · rw [map_add, map_add, h1.1.2.1, h2.1.2.1, add_zero]
    · rw [map_add, map_add, h1.1.2.2, h2.1.2.2, add_zero]
    · rw [map_add, map_add, h1.2, h2.2, map_add]
      exact (mul_add _ _ _).symm

/-- The operators of the two chords raise degrees. -/
theorem raisesDegree_lastDer (j : Fin 2) : RaisesDegree (lastDer (K := K) j) :=
  raisesDegree_tupleDer _

/-- **The chords `t^{1,3}` and `t^{2,3}` generate freely.**  A series in the two chords that is the
identity on series in three variables is `1`. -/
theorem eq_one_of_opSum_eq_one {g : Ass K (Fin 2)}
    (h : opSum (eval g (lastDer 0) (lastDer 1)) = (1 : Module.End K (Ass K (Fin 3)))) : g = 1 := by
  have hv : (![lastDer 0, lastDer 1] : Fin 2 → Module.End K (Ass K (Fin 3))) = lastDer := by
    funext j
    fin_cases j <;> rfl
  have hg := isGradedSeries_eval (raisesDegree_lastDer (K := K) 0) (raisesDegree_lastDer 1) g
  have hs : forget (partialDeriv 2 (gen 2 : Ass K (Fin 3))) = 1 := by
    rw [partialDeriv_gen, if_pos rfl]
    exact isFilteredAlgHom_forget.1
  have h1 : ∀ N : ℕ, (1 : Ass K (Fin 2)) - ∑ d ∈ Finset.range (N + 1),
      FreeAlgebra.lift K (gen : Fin 2 → Ass K (Fin 2)) (back (component (gradedPart K (Fin 2)) d g))
        ∈ degreeGE (gradedPart K (Fin 2)) N := fun N => by
    have h2 := isFilteredAlgHom_forget.2.2 _ _
      (partialDeriv_mem_degreeGE 2 (opSum_sub_sum_mem_degreeGE hg (gen 2) (N + 1)))
    rw [h, Module.End.one_apply, map_sub, map_sub, hs, map_sum, map_sum] at h2
    refine Eq.mp ?_ h2
    congr 2
    refine Finset.sum_congr rfl fun d _ => ?_
    have e : PowerSeries.coeff d (eval g (lastDer (K := K) 0) (lastDer 1)) =
        FreeAlgebra.lift K ![lastDer 0, lastDer 1] (component (gradedPart K (Fin 2)) d g) :=
      KV.coeff_eval g _ _ d
    rw [e, hv, (forget_partialDeriv_lift _ _ isFar_gen).2, hs, one_mul]
  have h3 : ∀ d, component (gradedPart K (Fin 2)) d g =
      component (gradedPart K (Fin 2)) d (1 : Ass K (Fin 2)) := fun d => by
    have h4 := mem_degreeGE_iff.1 (h1 (d + 1)) d (Nat.lt_succ_self d)
    rw [map_sub, map_sum, Finset.sum_eq_single d, component_lift_gen_of_mem
      (back_mem (component_mem d g)), if_pos rfl, sub_eq_zero] at h4
    · rw [← back_back (component (gradedPart K (Fin 2)) d g), ← h4,
        GradedCompletion.component_one]
      split_ifs
      · rw [back, star_one, map_one]
      · rw [back, star_zero, map_zero]
    · intro e _ he
      rw [component_lift_gen_of_mem (back_mem (component_mem e g)), if_neg (Ne.symm he)]
    · intro hd
      exact absurd (Finset.mem_range.2 (by omega)) hd
  exact Subtype.ext (PowerSeries.ext h3)

/-! ### The hexagon relation -/

section Hexagon

theorem eval_mem (Φ : Ass K (Fin 2)) {x y : FreeAlgebra K (Fin 2)}
    (hx : x ∈ gradedPart K (Fin 2) 1) (hy : y ∈ gradedPart K (Fin 2) 1) :
    eval Φ x y ∈ GradedCompletion (gradedPart K (Fin 2)) := fun d => by
  rw [KV.coeff_eval]
  refine lift_mem_gradedPart (fun i => ?_) (component_mem d Φ)
  fin_cases i
  exacts [hx, hy]

variable [Algebra ℚ K]

theorem expSeries_mem (c : K) {x : FreeAlgebra K (Fin 2)} (hx : x ∈ gradedPart K (Fin 2) 1) :
    expSeries c x ∈ GradedCompletion (gradedPart K (Fin 2)) := fun d => by
  rw [coeff_expSeries]
  refine Submodule.smul_mem _ _ ?_
  simpa using SetLike.pow_mem_graded d hx

section Shift

variable {S : Type*} [Ring S] [Algebra K S] {a b t : S}

/-- The exponential of `a + t` for elements `a`, `b`, `t` whose sum commutes with them. -/
theorem expSeries_mul_expSeries_add (ν : K) (hb : Commute (a + b + t) b) :
    expSeries ν b * expSeries ν (-(a + b + t)) * expSeries ν (a + t) = 1 := by
  have h1 : a + t = a + b + t + -b := by abel
  rw [h1, expSeries_add_of_commute ν hb.neg_right, ← mul_assoc, mul_assoc (expSeries ν b),
    expSeries_neg_mul_expSeries, mul_one, ← expSeries_add_of_commute ν (Commute.refl b).neg_right,
    add_neg_cancel, expSeries_zero]

/-- In a hexagon of elements `a`, `b`, `t` whose sum commutes with them, `-a - b` may be put for
`t`. -/
theorem hexagon_shift [CharZero K] (ν : K) {Φ : Ass K (Fin 2)} (hΦ : Ass.IsGroupLike Φ)
    (hl : ∀ y, coeff [y] Φ = 0) (ha : Commute (a + b + t) a) (hb : Commute (a + b + t) b) :
    expSeries ν b * expSeries ν (-(a + b + t)) *
        (eval Φ b a * expSeries ν a * eval Φ a t * expSeries ν t * eval Φ t b) =
      expSeries ν b * eval Φ b a * expSeries ν a * eval Φ a (-a - b) * expSeries ν (-a - b) *
        eval Φ (-a - b) b := by
  have hG := (isGroupLike_iff_comul Φ).1 hΦ
  have hC : Commute (a + b + t) (-a - b) := ha.neg_right.sub_right hb
  have hT : t = -a - b + (a + b + t) := by abel
  have e1 : eval Φ a t = eval Φ a (-a - b) := by
    have h1 := eval_add_add hG (a := a) (b := -a - b) (a' := 0) (b' := a + b + t)
      (Commute.zero_right a) ha.symm (Commute.zero_right _) hC.symm
    rwa [add_zero, ← hT, eval_zero_right hΦ (hl 1), mul_one] at h1
  have e2 : eval Φ t b = eval Φ (-a - b) b := by
    have h1 := eval_add_add hG (a := -a - b) (b := b) (a' := a + b + t) (b' := 0)
      hC.symm (Commute.zero_right _) hb.symm (Commute.zero_right b)
    rwa [add_zero, ← hT, eval_left_zero hΦ (hl 0), mul_one] at h1
  have e3 : expSeries ν t = expSeries ν (a + b + t) * expSeries ν (-a - b) := by
    rw [← expSeries_add_of_commute ν hC, add_comm, ← hT]
  have c1 := commute_expSeries_eval ν ha hC Φ
  have c2 := commute_expSeries_eval ν hb ha Φ
  have c3 : Commute (expSeries ν (a + b + t)) (expSeries ν a) := by
    refine commute_of_coeff fun i j => ?_
    rw [coeff_expSeries, coeff_expSeries]
    exact ((ha.pow_pow i j).smul_left _).smul_right _
  have c4 := (c2.mul_right c3).mul_right c1
  rw [e1, e2, e3, ← mul_assoc (eval Φ b a * expSeries ν a * eval Φ a (-a - b)), ← c4.eq]
  simp only [← mul_assoc]
  rw [mul_assoc (expSeries ν b) (expSeries ν (-(a + b + t))), expSeries_neg_mul_expSeries, mul_one]

end Shift

/-- **The hexagon relation of Drinfeld.**  If `Φ` is an associator of Kashiwara–Vergne theory, then
`Ψ(A, B) = Φ(B, A)` satisfies the hexagon relation of the associators of Drinfeld. -/
theorem hexagon_swap [CharZero K] {Φ : Ass K (Fin 2)} (h : KV.IsDrinfeldAssociator Φ) :
    expSeries ((2⁻¹ : ℚ) • (1 : K)) (FreeAlgebra.ι K (0 : Fin 2)) *
      eval (subst ![gen 1, gen 0] Φ : Ass K (Fin 2))
        (-FreeAlgebra.ι K (0 : Fin 2) - FreeAlgebra.ι K (1 : Fin 2))
        (FreeAlgebra.ι K (0 : Fin 2)) *
      expSeries ((2⁻¹ : ℚ) • (1 : K))
        (-FreeAlgebra.ι K (0 : Fin 2) - FreeAlgebra.ι K (1 : Fin 2)) *
      eval (subst ![gen 1, gen 0] Φ : Ass K (Fin 2)) (FreeAlgebra.ι K (1 : Fin 2))
        (-FreeAlgebra.ι K (0 : Fin 2) - FreeAlgebra.ι K (1 : Fin 2)) *
      expSeries ((2⁻¹ : ℚ) • (1 : K)) (FreeAlgebra.ι K (1 : Fin 2)) *
      eval (subst ![gen 1, gen 0] Φ : Ass K (Fin 2)) (FreeAlgebra.ι K (0 : Fin 2))
        (FreeAlgebra.ι K (1 : Fin 2)) = 1 := by
  have hl := coeff_letter_of_pentagonDefect h.1.1 h.2.2.1
  set ν : K := (2⁻¹ : ℚ) • (1 : K) with hν
  have hν2 : ν = 1 / 2 := by
    rw [hν, Algebra.smul_def, map_inv₀, map_ofNat, mul_one, one_div]
  -- the three chords, and their sum, which commutes with them
  let a : Module.End K (Ass K (Fin 3)) := lastDer 0
  let b : Module.End K (Ass K (Fin 3)) := lastDer 1
  let t : Module.End K (Ass K (Fin 3)) := tupleDer (infBraid K 3 0 1)
  have ha : tupleDer (infBraid K 3 0 2) = a := rfl
  have hb : tupleDer (infBraid K 3 1 2) = b := rfl
  have ht : tupleDer (infBraid K 3 0 1) = t := rfl
  have hca : Commute (a + b + t) a := by
    have h1 := commute_tupleDer_infBraid_add (K := K) (n := 3) (i := 0) (j := 2) (l := 1)
      (by decide) (by decide) (by decide)
    rw [infBraid_comm 3 2 1, tupleDer_add, ha, hb, ht] at h1
    have h2 := (Commute.refl a).add_right h1
    rw [show a + (t + b) = a + b + t by abel] at h2
    exact h2.symm
  have hcb : Commute (a + b + t) b := by
    have h1 := commute_tupleDer_infBraid_add (K := K) (n := 3) (i := 1) (j := 2) (l := 0)
      (by decide) (by decide) (by decide)
    rw [infBraid_comm 3 2 0, infBraid_comm 3 1 0, tupleDer_add, ha, hb, ht] at h1
    have h2 := (Commute.refl b).add_right h1
    rw [show b + (t + a) = a + b + t by abel] at h2
    exact h2.symm
  have ra : RaisesDegree a := raisesDegree_tupleDer _
  have rb : RaisesDegree b := raisesDegree_tupleDer _
  have rt : RaisesDegree t := raisesDegree_tupleDer _
  have rc : RaisesDegree (-(a + b + t)) := by
    rw [← ha, ← hb, ← ht, ← tupleDer_add, ← tupleDer_add, ← tupleDer_neg]
    exact raisesDegree_tupleDer _
  -- the hexagon equation of the operators
  have H : IsDrinfeldAssociator.expHalf (infBraid K 3 2 0 + infBraid K 3 1 0) =
      assocAut Φ 1 2 0 * IsDrinfeldAssociator.expHalf (infBraid K 3 2 0) * assocAut Φ 2 0 1 *
        IsDrinfeldAssociator.expHalf (infBraid K 3 1 0) * assocAut Φ 0 1 2 :=
    sub_eq_zero.1 h.2.2.2.2
  have hs : ∀ u : Fin 3 → Ass K (Fin 3), IsDrinfeldAssociator.expHalf u =
      opSum (expSeries ν (tupleDer u)) := fun u => by
    rw [opSum_expSeries_tupleDer, hν2]
    rfl
  have gE : ∀ {u v : Module.End K (Ass K (Fin 3))}, RaisesDegree u → RaisesDegree v →
      IsGradedSeries (eval Φ u v) := fun hu hv => isGradedSeries_eval hu hv Φ
  have gX : ∀ {u : Module.End K (Ass K (Fin 3))}, RaisesDegree u →
      IsGradedSeries (expSeries ν u) := fun hu => isGradedSeries_expSeries ν hu
  unfold assocAut at H
  rw [infBraid_comm 3 2 0, infBraid_comm 3 1 0, hs, hs, hs, tupleDer_add, ha, hb, ht,
    ← opSum_eval Φ rb ra, ← opSum_eval Φ ra rt, ← opSum_eval Φ rt rb,
    ← opSum_mul (gE rb ra) (gX ra), ← opSum_mul ((gE rb ra).mul (gX ra)) (gE ra rt),
    ← opSum_mul (((gE rb ra).mul (gX ra)).mul (gE ra rt)) (gX rt),
    ← opSum_mul ((((gE rb ra).mul (gX ra)).mul (gE ra rt)).mul (gX rt)) (gE rt rb)] at H
  have rat : RaisesDegree (a + t) := by
    rw [← ha, ← ht, ← tupleDer_add]
    exact raisesDegree_tupleDer _
  have H1 : opSum (1 : PowerSeries (Module.End K (Ass K (Fin 3)))) = 1 := by
    have e := opSum_expSeries_tupleDer ν (0 : Fin 3 → Ass K (Fin 3))
    rw [tupleDer_zero, smul_zero, tanExp_zero] at e
    exact (congrArg opSum (expSeries_zero (S := Module.End K (Ass K (Fin 3))) ν)).symm.trans e
  have H2 := congrArg (fun X => opSum (expSeries ν b * expSeries ν (-(a + b + t))) * X) H
  have e1 : expSeries ν b * expSeries ν (-(a + b + t)) * expSeries ν (a + t) = 1 :=
    expSeries_mul_expSeries_add ν hcb
  have e2 : expSeries ν b * expSeries ν (-(a + b + t)) *
      (eval Φ b a * expSeries ν a * eval Φ a t * expSeries ν t * eval Φ t b) =
        expSeries ν b * eval Φ b a * expSeries ν a * eval Φ a (-a - b) * expSeries ν (-a - b) *
          eval Φ (-a - b) b := hexagon_shift ν h.1 hl hca hcb
  rw [← opSum_mul ((gX rb).mul (gX rc)) (gX rat), ← opSum_mul ((gX rb).mul (gX rc))
    (((((gE rb ra).mul (gX ra)).mul (gE ra rt)).mul (gX rt)).mul (gE rt rb)), e1, e2, H1] at H2
  -- the same hexagon in the free algebra
  let A : FreeAlgebra K (Fin 2) := FreeAlgebra.ι K 0
  let B : FreeAlgebra K (Fin 2) := FreeAlgebra.ι K 1
  have hA : A ∈ gradedPart K (Fin 2) 1 := ι_mem_gradedPart_one 0
  have hB : B ∈ gradedPart K (Fin 2) 1 := ι_mem_gradedPart_one 1
  have hC : -A - B ∈ gradedPart K (Fin 2) 1 := sub_mem (neg_mem hA) hB
  let G : PowerSeries (FreeAlgebra K (Fin 2)) := expSeries ν B * eval Φ B A * expSeries ν A *
    eval Φ A (-A - B) * expSeries ν (-A - B) * eval Φ (-A - B) B
  have hGm : G ∈ GradedCompletion (gradedPart K (Fin 2)) :=
    mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (expSeries_mem ν hB) (eval_mem Φ hB hA))
      (expSeries_mem ν hA)) (eval_mem Φ hA hC)) (expSeries_mem ν hC)) (eval_mem Φ hC hB)
  have hmap : ∀ {S : Type _} [Ring S] [Algebra K S] (x y : S),
      PowerSeries.map (FreeAlgebra.lift K ![x, y]).toRingHom G =
        expSeries ν y * eval Φ y x * expSeries ν x * eval Φ x (-x - y) * expSeries ν (-x - y) *
          eval Φ (-x - y) y := fun x y => by
    simp only [G, A, B, map_mul, map_eval, map_expSeries, map_sub, map_neg,
      FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hG1 : (⟨G, hGm⟩ : Ass K (Fin 2)) = 1 := by
    refine eq_one_of_opSum_eq_one ?_
    exact (congrArg opSum (hmap a b)).trans H2.symm
  have hG2 := congrArg (PowerSeries.map (FreeAlgebra.lift K ![-A - B, A]).toRingHom)
    (congrArg Subtype.val hG1)
  dsimp only at hG2
  rw [hmap, show -(-A - B) - A = B by abel] at hG2
  have hsw : ∀ x y : FreeAlgebra K (Fin 2),
      eval (subst ![gen 1, gen 0] Φ : Ass K (Fin 2)) x y = eval Φ y x := fun x y => by
    have e := eval_subst_swap_smul (1 : K) Φ x y
    rwa [one_smul, one_smul, one_smul, one_smul] at e
  rw [hsw, hsw, hsw]
  exact hG2.trans (map_one _)

omit [Algebra ℚ K] in
/-- Exchanging the two variables twice changes nothing. -/
theorem swap_swap (Ψ : Ass K (Fin 2)) :
    subst ![gen 1, gen 0] (subst ![gen 1, gen 0] Ψ : Ass K (Fin 2)) = Ψ := by
  rw [subst_subst _ _ fun x => by fin_cases x <;> simp [coeff_gen]]
  refine Eq.trans ?_ (subst_gen_self Ψ)
  congr 2
  funext x
  fin_cases x <;>
    exact subst_gen_of_coeff_nil (by simp [coeff_gen])

/-- The hexagon relation of Drinfeld for a series `Ψ` such that `Ψ(B, A)` is an associator of
Kashiwara–Vergne theory. -/
theorem hexagon_of_swap [CharZero K] {Ψ : Ass K (Fin 2)}
    (h : KV.IsDrinfeldAssociator (subst ![gen 1, gen 0] Ψ : Ass K (Fin 2))) :
    expSeries ((2⁻¹ : ℚ) • (1 : K)) (FreeAlgebra.ι K (0 : Fin 2)) *
      eval Ψ (-FreeAlgebra.ι K (0 : Fin 2) - FreeAlgebra.ι K (1 : Fin 2))
        (FreeAlgebra.ι K (0 : Fin 2)) *
      expSeries ((2⁻¹ : ℚ) • (1 : K))
        (-FreeAlgebra.ι K (0 : Fin 2) - FreeAlgebra.ι K (1 : Fin 2)) *
      eval Ψ (FreeAlgebra.ι K (1 : Fin 2))
        (-FreeAlgebra.ι K (0 : Fin 2) - FreeAlgebra.ι K (1 : Fin 2)) *
      expSeries ((2⁻¹ : ℚ) • (1 : K)) (FreeAlgebra.ι K (1 : Fin 2)) *
      eval Ψ (FreeAlgebra.ι K (0 : Fin 2)) (FreeAlgebra.ι K (1 : Fin 2)) = 1 := by
  have e := hexagon_swap h
  rwa [swap_swap] at e

end Hexagon

end RefinedNotions.DrinfeldSeries
