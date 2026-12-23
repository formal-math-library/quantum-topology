/-
Interpolation of formal functionals by states.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.OneFieldState
import Canon.Lemmas.QuantisationTheory.BVBFV.StateMembers
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Data.List.FinRange

/-!
# Interpolation by states

On any finite set of lists a formal functional symmetric in the letters agrees with a state: it
is a sum of products of states of one field.  The words are symmetrised in their letters and the
forms that occur are read by integrals against smooth forms.

## Main definitions

* `QuantisationTheory.BVBFV.letterSign`: the sign of a permutation of letters.
* `QuantisationTheory.BVBFV.wordWeight`: the symmetrised indicator of a word.

## Main results

* `QuantisationTheory.BVBFV.map_permute_letters`: a functional symmetric in the letters.
* `QuantisationTheory.BVBFV.exists_one_field_expansion`: an expansion in states of one field.
* `QuantisationTheory.BVBFV.exists_mem_stateSpace_eqOn`: **the interpolation**.
-/

open Module Function Manifold
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

/-! ### Letters -/

section Letters

variable {ι : Type} {n m : ℕ} (inA : Bool)

/-- The parity of the field inserted at a letter, of degree `n - 1` for words of `𝔸` and `1` for words
of `𝔹`.  Letters are exchanged with the sign of these fields and not with that of the letters, see
`negOnePow_letters` in `LetterExchange`. -/
def letterExponent (n : ℕ) (inA : Bool) : ℕ :=
  if inA then n + 1 else 1

/-- The sign of a permutation of letters with inserted fields of this parity. -/
def letterSign (n : ℕ) (inA : Bool) (m : ℕ) : Equiv.Perm (Fin m) →* ℤˣ :=
  (powMonoidHom (letterExponent n inA)).comp Equiv.Perm.sign

/-- The exchange of two letters has the Koszul sign. -/
theorem koszulSign_letters (R : Type*) [Ring R] :
    koszulSign R (if inA then (n : ℤ) - 1 else 1) (if inA then (n : ℤ) - 1 else 1) =
      ((((-1 : ℤˣ) ^ letterExponent n inA : ℤˣ) : ℤ) : R) := by
  refine congrArg (fun u : ℤˣ => ((u : ℤ) : R)) (Units.ext ?_)
  rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    ← Int.coe_negOnePow_natCast, Units.val_inj, Int.negOnePow_eq_iff]
  cases inA
  · simp [letterExponent]
  · simp only [letterExponent, if_true]
    push_cast
    have h : Even (((n : ℤ) - 1) * (((n : ℤ) - 1) - 1)) := Int.even_mul_pred_self _
    obtain ⟨r, hr⟩ := h
    exact ⟨r - 1, by linear_combination hr⟩

/-- An exchange of neighbouring entries in a list given by a function. -/
theorem ofFn_comp_swap {u v : List ι} {a b : ι} {f : Fin m → ι}
    (h : List.ofFn f = u ++ b :: a :: v) (i j : Fin m) (hi : (i : ℕ) = u.length)
    (hj : (j : ℕ) = u.length + 1) :
    List.ofFn (f ∘ Equiv.swap i j) = u ++ a :: b :: v := by
  have hlen : m = (u ++ b :: a :: v).length := by rw [← h, List.length_ofFn]
  have hget : ∀ k : Fin m, f k = (u ++ b :: a :: v)[(k : ℕ)]'(hlen ▸ k.2) := fun k => by
    simp only [← h, List.getElem_ofFn]
  refine List.ext_getElem (by simp [hlen]; omega) fun k hk hk' => ?_
  rw [List.getElem_ofFn, comp_apply, hget]
  by_cases h₁ : k = u.length
  · subst h₁
    simp [show (⟨u.length, by simpa using hk⟩ : Fin m) = i from Fin.ext hi.symm, hj]
  by_cases h₂ : k = u.length + 1
  · subst h₂
    simp [show (⟨u.length + 1, by simpa using hk⟩ : Fin m) = j from Fin.ext hj.symm, hi]
  rw [Equiv.swap_apply_of_ne_of_ne (fun e => h₁ (by rw [← hi, ← e]))
    (fun e => h₂ (by rw [← hj, ← e]))]
  rcases lt_or_gt_of_ne h₁ with hlt | hgt
  · simp [hlt]
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hgt
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    simp only [List.getElem_append, show ¬ u.length + (r + 1) + 1 < u.length by omega, dite_false,
      show u.length + (r + 1) + 1 - u.length = r + 2 by omega, List.getElem_cons_succ]

/-- The weight of the word `K`: the signed share of the permutations of its letters that give
the word of the field. -/
def wordWeight (n : ℕ) (inA : Bool) (K : Fin m → ι) (c : WordKind ι) : ℂ :=
  open Classical in
  if c.1 = inA then
    (m.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin m),
      if List.ofFn (K ∘ σ) = c.2.1 then (((letterSign n inA m σ : ℤˣ) : ℤ) : ℂ) else 0
  else 0

/-- It has the symmetry of the letters. -/
theorem wordWeight_swap (K : Fin m → ι) (inB : Bool) (u v : List ι) (a b : ι) :
    wordWeight n inA K (inB, ⟨u ++ a :: b :: v, by simp⟩) =
      koszulSign ℂ (if inB then (n : ℤ) - 1 else 1) (if inB then (n : ℤ) - 1 else 1) *
        wordWeight n inA K (inB, ⟨u ++ b :: a :: v, by simp⟩) := by
  classical
  by_cases hA : inB = inA
  swap
  · simp [wordWeight, hA]
  subst hA
  simp only [wordWeight, if_true]
  rw [koszulSign_letters, mul_left_comm]
  refine congrArg _ ?_
  rw [Finset.mul_sum]
  by_cases hm : u.length + 1 < m
  swap
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [if_neg, if_neg, mul_zero] <;>
      exact fun h => hm (by
        have := congrArg List.length h
        simp at this
        omega)
  let i : Fin m := ⟨u.length, by omega⟩
  let j : Fin m := ⟨u.length + 1, hm⟩
  refine (Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) _).symm.trans
    (Finset.sum_congr rfl fun σ _ => ?_)
  simp only [Equiv.coe_mulRight, Equiv.Perm.coe_mul, ← comp_assoc]
  have hiff : List.ofFn ((K ∘ σ) ∘ Equiv.swap i j) = u ++ a :: b :: v ↔
      List.ofFn (K ∘ σ) = u ++ b :: a :: v := by
    refine ⟨fun h => ?_, fun h => ofFn_comp_swap h i j rfl rfl⟩
    have := ofFn_comp_swap h i j rfl rfl
    simpa [comp_assoc, ← Equiv.Perm.coe_mul] using this
  by_cases h : List.ofFn (K ∘ σ) = u ++ b :: a :: v
  · rw [if_pos h]
    refine (if_pos (hiff.2 h)).trans ?_
    rw [map_mul]
    have hs : letterSign n inB m (Equiv.swap i j) = (-1) ^ letterExponent n inB := by
      simp [letterSign, Equiv.Perm.sign_swap (show i ≠ j by simp [i, j])]
    rw [hs, Units.val_mul, Int.cast_mul, mul_comm]
  · rw [if_neg h, mul_zero]
    exact if_neg (mt hiff.1 h)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {aPart : Set N} {R : Type} [Ring R]

/-- **A functional symmetric in the letters changes by the sign of a permutation of them.** -/
theorem map_permute_letters {F : List (boundarySpace n N ι aPart).Point → R}
    (hF : IsLetterSymmetric F) (pre post : List (boundarySpace n N ι aPart).Point) {q : ℕ}
    (α : sideForms n N (bif inA then aPart else aPartᶜ) q) (σ : Equiv.Perm (Fin (m + 1)))
    (f : Fin (m + 1) → ι) :
    F (pre ++ ⟨Sum.inr (inA, ⟨List.ofFn (f ∘ σ), by simp⟩, q), α⟩ :: post) =
      (((letterSign n inA (m + 1) σ : ℤˣ) : ℤ) : R) *
        F (pre ++ ⟨Sum.inr (inA, ⟨List.ofFn f, by simp⟩, q), α⟩ :: post) := by
  have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    trivial
  induction hσ using Submonoid.closure_induction generalizing f with
  | mem τ hτ =>
    obtain ⟨i, rfl⟩ := hτ
    let L := List.ofFn f
    have hL : L.length = m + 1 := List.length_ofFn
    have hsplit : L = L.take i ++ f i.castSucc :: f i.succ :: L.drop (i + 2) := by
      conv_lhs => rw [← List.take_append_drop (i : ℕ) L]
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
      simp only [L, List.getElem_ofFn]
      rfl
    have htake : (L.take i).length = (i : ℕ) := by simp [hL]; omega
    have hswap : List.ofFn (f ∘ Equiv.swap i.castSucc i.succ) =
        L.take i ++ f i.succ :: f i.castSucc :: L.drop (i + 2) :=
      ofFn_comp_swap hsplit _ _ (by simp [htake]) (by simp [htake])
    have key : ∀ (L₁ L₂ : List ι) (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []) (u v : List ι) (a b : ι),
        L₁ = u ++ a :: b :: v → L₂ = u ++ b :: a :: v →
        F (pre ++ ⟨Sum.inr (inA, ⟨L₁, h₁⟩, q), α⟩ :: post) =
          koszulSign R (if inA then (n : ℤ) - 1 else 1) (if inA then (n : ℤ) - 1 else 1) *
            F (pre ++ ⟨Sum.inr (inA, ⟨L₂, h₂⟩, q), α⟩ :: post) := by
      intro L₁ L₂ h₁ h₂ u v a b e₁ e₂
      subst e₁ e₂
      exact hF pre post inA u v a b q α
    rw [key _ _ _ _ _ _ _ _ hswap hsplit, koszulSign_letters]
    refine congrArg (fun u : ℤˣ => ((u : ℤ) : R) * _) ?_
    simp [letterSign, Equiv.Perm.sign_swap (i.castSucc_lt_succ).ne]
  | one => simp
  | mul σ τ _ _ ihσ ihτ =>
    have h := ihτ (f ∘ σ)
    simp only [Equiv.Perm.coe_mul, ← comp_assoc] at *
    rw [h, ihσ f, ← mul_assoc, map_mul, mul_comm (letterSign n inA (m + 1) σ), Units.val_mul,
      Int.cast_mul]

end Letters

/-! ### States -/

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {aPart : Set N}
  {oN : Manifold.Orientation (𝓡 n) N}

/-- The constant one is a state. -/
theorem one_mem_stateSpace :
    (one : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ) ∈
      stateSpace ι aPart Empty Empty.elim oN := by
  refine ⟨one_mem, fun pre post inA u v a b q α => by simp [one],
    fun r k c => ⟨⟨0, fun e he q β => ?_⟩, fun e => ?_⟩⟩
  · simp only [orderCoefficient, one]
    split_ifs
    · simp [HahnSeries.coeff_one, he.ne]
    · rfl
  obtain rfl : r = [] := by
    rcases r with _ | ⟨x, r⟩
    exacts [rfl, x.1.2.2.elim]
  by_cases hk : k = 0 ∧ e = 0
  swap
  · rw [show orderCoefficient (one : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ)
        [] c e = fun _ _ => 0 from funext fun q => funext fun β => by
      simp only [orderCoefficient, one, variableList, List.map_nil, List.nil_append,
        List.length_ofFn]
      split_ifs with h
      · simpa [HahnSeries.coeff_one] using fun h' => hk ⟨h, h'⟩
      · rfl]
    exact isConfigurationSum_zero oN c
  obtain ⟨rfl, rfl⟩ := hk
  let t : ConfigurationTerm n N 0 :=
    ⟨1, 0, id, 0, fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) 1, fun D ε _ _ _ =>
      ⟨fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) 1, contDiff_const,
        fun _ _ _ => rfl⟩⟩
  refine ⟨[t], fun q β => ?_⟩
  have hI : ∀ F : (Fin 0 → Empty) → (Fin 0 → N) →
      (Fin (0 * (n + 1) + 0 * n) → ConfigurationVector n 0 0) → ℂ, (∀ x y w, F x y w = 1) →
      configurationIntegral (emptyOrientation n) oN F = 1 := by
    intro F hF
    rw [Supplements.configurationIntegral_eq_finsum
        (Supplements.isConfigurationIntegrable_of_eq_zero (by simp) F),
      finsum_eq_single _ (Fin.elim0, Fin.elim0) fun ce h => absurd (Subsingleton.elim _ _) h,
      setIntegral_configurationTarget]
    have hset : {z : Fin 0 → EuclideanSpace ℝ (Fin n) |
        (∀ v, z v ∈ (extChartAt (𝓡 n) ((Fin.elim0 : Fin 0 → N) v)).target) ∧
          Injective fun v => (extChartAt (𝓡 n) ((Fin.elim0 : Fin 0 → N) v)).symm (z v)} =
        Set.univ :=
      Set.eq_univ_of_forall fun z => ⟨fun v => v.elim0, injective_of_subsingleton _⟩
    rw [hset]
    simp [configurationIntegrand, configurationSign, hF, MeasureTheory.volume_pi,
      MeasureTheory.Measure.real]
  rw [List.map_singleton, List.sum_singleton, ConfigurationTerm.value,
    hI _ fun x y w => ?_]
  · simp [orderCoefficient, one, variableList, t, ConfigurationTerm.parameterExponent]
  · show ((wedgeValue _ _ : ℝ) : ℂ) = 1
    rw [List.ofFn_zero, wedgeValue_cons_wedgeForm _ _ (M := 0) rfl (by simp [t]),
      Manifold.LocalCohomology.wedgeAt_degree_zero]
    simp [t, wedgeForm_apply, wedgeValue, degreeSum, wedgeList]
    rfl

/-- The weight sees words of its kind and length only. -/
theorem wordWeight_eq_zero {inA : Bool} {m : ℕ} (K : Fin m → ι) (c : WordKind ι)
    (hc : ¬(c.1 = inA ∧ c.2.1.length = (List.ofFn K).length)) : wordWeight n inA K c = 0 := by
  simp only [wordWeight]
  split_ifs with h
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ => if_neg fun hσ => hc ⟨h, ?_⟩)
    rw [← hσ, List.length_ofFn, List.length_ofFn]
  · rfl

/-- A state of one field has the degree of the fields it sees. -/
theorem hasDegree_singleFunctional {z : WordKind ι → ℂ} {a : Bool} {I : {l : List ι // l ≠ []}}
    (hz : ∀ c : WordKind ι, ¬(c.1 = a ∧ c.2.1.length = I.1.length) → z c = 0) {p q : ℕ}
    (hpq : p + q = n) (γ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ) :
    HasDegree ((boundarySpace n N ι aPart).degree (Sum.inr (a, I, q)))
      (singleFunctional oN z γ :
        List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ) := by
  intro l hl
  rcases l with _ | ⟨⟨⟨_, _, r⟩ | ⟨a', J, q'⟩, α⟩, _ | ⟨y, l⟩⟩
  · rfl
  · exact r.elim
  · exact r.elim
  swap
  · rfl
  show HahnSeries.C (z (a', J) * _) = 0
  by_cases hJ : a' = a ∧ J.1.length = I.1.length
  swap
  · rw [hz (a', J) hJ, zero_mul, map_zero]
  obtain ⟨rfl, hJ⟩ := hJ
  have hq : p + q' ≠ n := fun h => hl (by
    obtain rfl : q' = q := by omega
    simp only [GradedSpace.listDegree, List.map_cons, List.map_nil, List.sum_singleton]
    exact congrArg (fun k => compositeDegree n a' k - (q' : ℤ)) hJ)
  rw [formPairing_of_degree_ne oN (p := p) (q := q') hq, Complex.ofReal_zero, mul_zero, map_zero]

omit [T2Space N] [CompactSpace N] in
/-- A functional symmetric in the letters is the mean over the permutations of the letters. -/
theorem map_eq_sum_wordWeight [Fintype ι]
    {φ : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}
    (hφ' : IsLetterSymmetric φ) (pre post : List (boundarySpace n N ι aPart).Point) {a : Bool}
    {p q : ℕ} (f : Fin (p + 1) → ι) (α : sideForms n N (bif a then aPart else aPartᶜ) q) :
    φ (pre ++ ⟨Sum.inr (a, ⟨List.ofFn f, by simp⟩, q), α⟩ :: post) =
      ∑ K : Fin (p + 1) → ι, HahnSeries.C (wordWeight n a K (a, ⟨List.ofFn f, by simp⟩)) *
        φ (pre ++ ⟨Sum.inr (a, ⟨List.ofFn K, by simp⟩, q), α⟩ :: post) := by
  classical
  simp only [wordWeight, if_true, map_mul, map_sum, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hσ : ∀ σ : Equiv.Perm (Fin (p + 1)),
      ∑ K : Fin (p + 1) → ι, HahnSeries.C ((p + 1).factorial : ℂ)⁻¹ *
        (HahnSeries.C (if List.ofFn (K ∘ σ) = List.ofFn f then
            (((letterSign n a (p + 1) σ : ℤˣ) : ℤ) : ℂ) else 0) *
          φ (pre ++ ⟨Sum.inr (a, ⟨List.ofFn K, by simp⟩, q), α⟩ :: post)) =
      HahnSeries.C ((p + 1).factorial : ℂ)⁻¹ *
        φ (pre ++ ⟨Sum.inr (a, ⟨List.ofFn f, by simp⟩, q), α⟩ :: post) := by
    intro σ
    rw [Fintype.sum_eq_single (f ∘ σ.symm) fun K hK => by
      rw [if_neg fun h => hK ?_]
      · simp
      · funext i
        have := congrFun (List.ofFn_inj.1 h) (σ.symm i)
        simpa using this]
    rw [if_pos (by rw [comp_assoc, Equiv.symm_comp_self]; rfl),
      map_permute_letters a hφ' pre post α σ.symm f, map_intCast]
    have hu : letterSign n a (p + 1) σ * letterSign n a (p + 1) σ.symm = 1 := by
      rw [← map_mul, show σ * σ.symm = 1 from mul_inv_cancel σ, map_one]
    rw [← mul_assoc (((letterSign n a (p + 1) σ : ℤˣ) : ℤ) : LaurentSeries ℂ), ← Int.cast_mul,
      ← Units.val_mul, hu]
    simp
  rw [Finset.sum_congr rfl fun σ _ => hσ σ, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← map_natCast (HahnSeries.C (Γ := ℤ) (R := ℂ)),
    ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), map_one, one_mul]

omit [T2Space N] [CompactSpace N] in
/-- A functional linear in a field is expanded in a basis of the forms. -/
theorem map_eq_sum_repr {φ : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}
    (hφ : φ ∈ formalFunctionals (boundarySpace n N ι aPart) (LaurentSeries ℂ))
    (pre post : List (boundarySpace n N ι aPart).Point) {a : Bool} {q : ℕ}
    (I : {l : List ι // l ≠ []}) {W : Submodule ℝ (sideForms n N (bif a then aPart else aPartᶜ) q)}
    {E : Type} [Fintype E] (b : Basis E ℝ W) (α : W) :
    φ (pre ++ ⟨Sum.inr (a, I, q), α.1⟩ :: post) =
      ∑ e, HahnSeries.C (b.repr α e : ℂ) * φ (pre ++ ⟨Sum.inr (a, I, q), (b e).1⟩ :: post) := by
  let T : sideForms n N (bif a then aPart else aPartᶜ) q →+ LaurentSeries ℂ :=
    AddMonoidHom.mk' (fun w => φ (pre ++ ⟨Sum.inr (a, I, q), w⟩ :: post))
      fun w w' => hφ.1 pre post (Sum.inr (a, I, q)) w w'
  have hT : ∀ (r : ℝ) w, T (r • w) = HahnSeries.C (r : ℂ) * T w := fun r w => by
    refine ((hφ.2.1 pre post (Sum.inr (a, I, q)) r w).trans (Algebra.smul_def r _)).trans ?_
    rw [PointFunctional.algebraMap_eq_single, ← HahnSeries.C_apply]
    rfl
  have hsum : (∑ e, b.repr α e • (b e : sideForms n N _ q)) = α.1 := by
    have := congrArg Subtype.val (b.sum_repr α)
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using this
  refine ((map_sum T _ _).symm.trans (congrArg T hsum)).symm.trans ?_
  exact Finset.sum_congr rfl fun e _ => hT _ _

omit [T2Space N] [CompactSpace N] in
/-- There are no forms above the dimension. -/
theorem sideForms_eq_zero_of_lt {u : Set N} {q : ℕ} (hq : n < q) (α : sideForms n N u q) : α = 0 :=
  Subtype.ext (funext fun y => eq_zero_of_finrank_lt
    (show finrank ℝ (EuclideanSpace ℝ (Fin n)) < q by rwa [finrank_euclideanSpace_fin]) (α.1 y))

/-- Finitely many forms of one degree are expanded by pairings with smooth forms. -/
theorem exists_form_expansion (oN : Manifold.Orientation (𝓡 n) N) (a : Bool) {q : ℕ} (hq : q ≤ n)
    (A : Finset (sideForms n N (bif a then aPart else aPartᶜ) q)) :
    ∃ (E : Type) (_ : Fintype E) (w : E → sideForms n N (bif a then aPart else aPartᶜ) q)
      (γ : E → sideForms n N Set.univ (n - q)),
      ∀ φ ∈ formalFunctionals (boundarySpace n N ι aPart) (LaurentSeries ℂ),
        ∀ (I : {l : List ι // l ≠ []}), ∀ α ∈ A, ∀ pre post,
          φ (pre ++ ⟨Sum.inr (a, I, q), α⟩ :: post) = ∑ e, HahnSeries.C
            (formPairing oN (γ e).1 α.1 : ℂ) * φ (pre ++ ⟨Sum.inr (a, I, q), w e⟩ :: post) := by
  classical
  let W := Submodule.span ℝ (A : Set (sideForms n N (bif a then aPart else aPartᶜ) q))
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ A.finite_toSet
  let b := finBasis ℝ W
  choose γ hγ using fun e => exists_formPairing_eq (p := n - q) oN (Nat.sub_add_cancel hq) W
    (b.coord e)
  refine ⟨_, inferInstance, fun e => (b e).1, γ, fun φ hφ I α hα pre post => ?_⟩
  refine (map_eq_sum_repr hφ pre post I b ⟨α, Submodule.subset_span hα⟩).trans
    (Finset.sum_congr rfl fun e _ => ?_)
  rw [hγ e ⟨α, Submodule.subset_span hα⟩]
  rfl

/-- **Composite fields from a finite set are expanded in states of one field**, the same for all
formal functionals symmetric in the letters. -/
theorem exists_one_field_expansion [Fintype ι]
    (X : Finset (boundarySpace n N ι aPart).Point) :
    ∃ (J : Type) (_ : Fintype J) (v : J → (boundarySpace n N ι aPart).Point)
      (d : J → List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ),
      (∀ j, d j ∈ stateSpace ι aPart Empty Empty.elim oN) ∧
      (∀ j l, l.length ≠ 1 → d j l = 0) ∧
      (∀ j, HasDegree ((boundarySpace n N ι aPart).degree (v j).1) (d j)) ∧
      ∀ φ ∈ formalFunctionals (boundarySpace n N ι aPart) (LaurentSeries ℂ), IsLetterSymmetric φ →
        ∀ x ∈ X, ∀ pre post, φ (pre ++ x :: post) = ∑ j, d j [x] * φ (pre ++ v j :: post) := by
  classical
  -- the words that occur and the forms that occur
  let len : (boundarySpace n N ι aPart).Point → ℕ := fun x =>
    match x with
    | ⟨Sum.inl _, _⟩ => 0
    | ⟨Sum.inr c, _⟩ => c.2.1.1.length
  let form : ∀ (a : Bool) (q : ℕ), (boundarySpace n N ι aPart).Point →
      sideForms n N (bif a then aPart else aPartᶜ) q := fun a q x =>
    match x with
    | ⟨Sum.inl _, _⟩ => 0
    | ⟨Sum.inr (a', _, q'), α⟩ => if h : a' = a ∧ q' = q then h.1 ▸ h.2 ▸ α else 0
  choose E hE w γ hexp using fun (a : Bool) (q : Fin (n + 1)) =>
    exists_form_expansion (ι := ι) oN a (Nat.lt_succ_iff.1 q.2) (X.image (form a q))
  let J : Type := Σ a : Bool, Σ p : Fin (X.sup len), Σ _ : Fin ((p : ℕ) + 1) → ι,
    Σ q : Fin (n + 1), E a q
  let v : J → (boundarySpace n N ι aPart).Point := fun j =>
    ⟨Sum.inr (j.1, ⟨List.ofFn j.2.2.1, by simp⟩, (j.2.2.2.1 : ℕ)),
      w j.1 j.2.2.2.1 j.2.2.2.2⟩
  let d : J → List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ := fun j =>
    singleFunctional oN (wordWeight n j.1 j.2.2.1) (γ j.1 j.2.2.2.1 j.2.2.2.2).1
  refine ⟨J, inferInstance, v, d, fun j => ?_, fun j l hl => singleFunctional_of_length_ne _ _ hl,
    fun j => ?_, fun φ hφ hφ' x hx pre post => ?_⟩
  · exact singleFunctional_mem_stateSpace (wordWeight_swap j.1 j.2.2.1)
      (γ j.1 j.2.2.2.1 j.2.2.2.2).2.1
  · exact hasDegree_singleFunctional (a := j.1) (I := ⟨List.ofFn j.2.2.1, by simp⟩)
      (wordWeight_eq_zero j.2.2.1) (Nat.sub_add_cancel (Nat.lt_succ_iff.1 j.2.2.2.1.2))
      (γ j.1 j.2.2.2.1 j.2.2.2.2).1
  obtain ⟨⟨_, _, r⟩ | ⟨a, I, q⟩, α⟩ := x
  · exact r.elim
  -- the word as a function
  obtain ⟨p, hp⟩ : ∃ p, I.1.length = p + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (List.length_pos_iff.2 I.2)).symm⟩
  have hpX : p < X.sup len := by
    have := Finset.le_sup (f := len) hx
    change I.1.length ≤ X.sup len at this
    omega
  obtain ⟨f, rfl⟩ : ∃ f : Fin (p + 1) → ι, I = ⟨List.ofFn f, by simp⟩ :=
    ⟨fun i => I.1.get (i.cast hp.symm), Subtype.ext (List.ext_getElem (by simp [hp])
      fun i _ _ => by rw [List.getElem_ofFn]; rfl)⟩
  let S : sideForms n N (bif a then aPart else aPartᶜ) q →+ LaurentSeries ℂ :=
    AddMonoidHom.mk' (fun w => φ (pre ++ ⟨Sum.inr (a, ⟨List.ofFn f, by simp⟩, q), w⟩ :: post))
      fun w w' => hφ.1 pre post (Sum.inr (a, ⟨List.ofFn f, by simp⟩, q)) w w'
  change sideForms n N (bif a then aPart else aPartᶜ) q at α
  have hdx : ∀ j : J, d j [⟨Sum.inr (a, ⟨List.ofFn f, by simp⟩, q), α⟩] =
      HahnSeries.C (wordWeight n j.1 j.2.2.1 (a, ⟨List.ofFn f, by simp⟩) *
        (formPairing oN (γ j.1 j.2.2.2.1 j.2.2.2.2).1 α.1 : ℂ)) := fun j => rfl
  by_cases hq : q ≤ n
  swap
  · have hα : α = 0 := sideForms_eq_zero_of_lt (Nat.lt_of_not_le hq) α
    refine (show φ _ = S α from rfl).trans ?_
    rw [hα] at hdx ⊢
    rw [map_zero]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    refine mul_eq_zero_of_left ?_ _
    have hj : n - (j.2.2.2.1 : ℕ) + q ≠ n := by omega
    refine (hdx j).trans ?_
    rw [formPairing_of_degree_ne oN hj (γ j.1 j.2.2.2.1 j.2.2.2.2).1, Complex.ofReal_zero,
      mul_zero, map_zero]
  set q₀ : Fin (n + 1) := ⟨q, Nat.lt_succ_of_le hq⟩
  set p₀ : Fin (X.sup len) := ⟨p, hpX⟩
  -- only the indices of this kind contribute
  have h₀ : ∑ j : J, d j [⟨Sum.inr (a, ⟨List.ofFn f, by simp⟩, q), α⟩] * φ (pre ++ v j :: post) =
      ∑ K : Fin (p + 1) → ι, ∑ e : E a q₀,
        HahnSeries.C (wordWeight n a K (a, ⟨List.ofFn f, by simp⟩) *
          (formPairing oN (γ a q₀ e).1 α.1 : ℂ)) *
          φ (pre ++ ⟨Sum.inr (a, ⟨List.ofFn K, by simp⟩, q), w a q₀ e⟩ :: post) := by
    refine (Finset.sum_congr rfl fun j _ => congrArg (· * _) (hdx j)).trans ?_
    rw [Fintype.sum_sigma, Fintype.sum_eq_single a fun a' ha' => Finset.sum_eq_zero fun j _ => by
      rw [wordWeight_eq_zero _ _ fun h => ha' h.1.symm, zero_mul, map_zero, zero_mul]]
    rw [Fintype.sum_sigma, Fintype.sum_eq_single p₀ fun p' hp' => Finset.sum_eq_zero fun j _ => by
      rw [wordWeight_eq_zero _ _ fun h => hp' (Fin.ext ?_), zero_mul, map_zero, zero_mul]
      simpa [p₀] using h.2.symm]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [Fintype.sum_sigma, Fintype.sum_eq_single q₀ fun q' hq' => Finset.sum_eq_zero fun e _ => by
      rw [formPairing_of_degree_ne oN (by
        have h := Nat.lt_succ_iff.1 q'.2
        have : (q' : ℕ) ≠ q := fun h' => hq' (Fin.ext h')
        show n - (q' : ℕ) + q ≠ n
        omega)]
      simp]
  rw [h₀]
  -- the forms and the letters
  have hαW : α ∈ X.image (form a q₀) := Finset.mem_image.2 ⟨_, hx, by simp [form, q₀]⟩
  refine (map_eq_sum_wordWeight hφ' pre post f α).trans (Finset.sum_congr rfl fun K _ => ?_)
  rw [hexp a q₀ φ hφ _ α hαW pre post, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by rw [map_mul, mul_assoc]

omit [T2Space N] [CompactSpace N] in
/-- The sum over states of one field times slices counts the entries of a list. -/
theorem sum_mul_expansion {J : Type} [Fintype J] (X : Finset (boundarySpace n N ι aPart).Point)
    (v : J → (boundarySpace n N ι aPart).Point)
    (d : J → List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ)
    (hlen : ∀ j l, l.length ≠ 1 → d j l = 0)
    (hdeg : ∀ j, HasDegree ((boundarySpace n N ι aPart).degree (v j).1) (d j))
    (hexp : ∀ φ ∈ formalFunctionals (boundarySpace n N ι aPart) (LaurentSeries ℂ),
      IsLetterSymmetric φ →
        ∀ x ∈ X, ∀ pre post, φ (pre ++ x :: post) = ∑ j, d j [x] * φ (pre ++ v j :: post)) :
    ∀ (l : List (boundarySpace n N ι aPart).Point), (∀ x ∈ l, x ∈ X) →
      ∀ φ ∈ formalFunctionals (boundarySpace n N ι aPart) (LaurentSeries ℂ), IsLetterSymmetric φ →
      ∀ g : J → List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ,
        (∀ j m, m.length + 1 = l.length → (∀ x ∈ m, x ∈ X) → g j m = φ (v j :: m)) →
        ∑ j, mul (d j) (g j) l = (l.length : LaurentSeries ℂ) * φ l := by
  intro l
  induction l with
  | nil =>
    intro _ φ _ _ g _
    simp [hlen _ [] (by simp)]
  | cons x m ih =>
    intro hl φ hφ hφ' g hg
    have hxX := hl x List.mem_cons_self
    have hmX : ∀ y ∈ m, y ∈ X := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have hins : ∀ j, insertion x (d j) = d j [x] • one := fun j => funext fun k => by
      rcases k with _ | ⟨y, k⟩
      · simp [insertion, one]
      · simp [insertion, one, hlen j (x :: y :: k) (by simp)]
    have htw : ∀ j, twist ((boundarySpace n N ι aPart).degree x.1) (d j) =
        koszulSign (LaurentSeries ℂ) ((boundarySpace n N ι aPart).degree x.1)
          ((boundarySpace n N ι aPart).degree (v j).1) • d j :=
      fun j => twist_of_hasDegree (hdeg j) _
    simp only [mul_cons, hins, htw, _root_.BVBFV.smul_mul', one_mul', Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib]
    have h₁ : ∑ j, d j [x] * g j m = φ (x :: m) := by
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (hexp φ hφ hφ' x hxX [] m).symm
      rw [hg j m (by simp) hmX, List.nil_append]
    have h₂ : ∑ j, mul (d j)
        (koszulSign (LaurentSeries ℂ) ((boundarySpace n N ι aPart).degree x.1)
          ((boundarySpace n N ι aPart).degree (v j).1) • insertion x (g j)) m =
        (m.length : LaurentSeries ℂ) * φ (x :: m) := by
      refine ih hmX (insertion x φ) (insertion_mem hφ x) (fun pre => hφ' (x :: pre)) _
        fun j k hk hkX => ?_
      have hsw := hφ.2.2 [] k x (v j)
      simp only [List.nil_append] at hsw
      simp only [Pi.smul_apply, smul_eq_mul, insertion]
      rw [hg j (x :: k) (by simp [hk]) (fun y hy => (List.mem_cons.1 hy).elim (· ▸ hxX) (hkX y)),
        hsw]
    simp only [_root_.BVBFV.mul_smul', Pi.smul_apply, smul_eq_mul] at h₂
    rw [h₁, h₂, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]

/-- **On finitely many lists a formal functional symmetric in the letters is a state.** -/
theorem exists_mem_stateSpace_eqOn [Fintype ι] (hn : 1 ≤ n) (hA : IsClopen aPart)
    (U : Finset (List (boundarySpace n N ι aPart).Point))
    {φ : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}
    (hφ : φ ∈ formalFunctionals (boundarySpace n N ι aPart) (LaurentSeries ℂ))
    (hφ' : IsLetterSymmetric φ) :
    ∃ ψ ∈ stateSpace ι aPart Empty Empty.elim oN, ∀ l ∈ U, ψ l = φ l := by
  classical
  let X : Finset (boundarySpace n N ι aPart).Point := U.biUnion List.toFinset
  obtain ⟨J, hJ, v, d, hd, hlen, hdeg, hexp⟩ :=
    exists_one_field_expansion (oN := oN) X
  have key : ∀ (m : ℕ) (φ : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ),
      φ ∈ formalFunctionals (boundarySpace n N ι aPart) (LaurentSeries ℂ) → IsLetterSymmetric φ →
      ∃ ψ ∈ stateSpace ι aPart Empty Empty.elim oN, (∀ l, l.length ≠ m → ψ l = 0) ∧
        ∀ l, l.length = m → (∀ x ∈ l, x ∈ X) → ψ l = φ l := by
    intro m
    induction m with
    | zero =>
      intro φ _ _
      refine ⟨φ [] • one, Submodule.smul_mem _ _ one_mem_stateSpace, fun l hl => ?_,
        fun l hl _ => ?_⟩
      · simp [one, hl]
      · simp [List.eq_nil_of_length_eq_zero hl, one]
    | succ m ih =>
      intro φ hφ hφ'
      choose ψ hψ hψ0 hψ1 using fun j =>
        ih (insertion (v j) φ) (insertion_mem hφ (v j)) (fun pre => hφ' (v j :: pre))
      refine ⟨HahnSeries.C ((m + 1 : ℕ) : ℂ)⁻¹ • ∑ j, mul (d j) (ψ j),
        Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
          mul_mem_stateSpace hn hA (hd j) (hψ j)), fun l hl => ?_, fun l hl hlX => ?_⟩
      · simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        refine mul_eq_zero_of_right _
          (Finset.sum_eq_zero fun j _ => List.sum_eq_zero fun z hz => ?_)
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hz
        have hl' := (length_and_degree_of_mem_splits hs).1
        by_cases h1 : s.1.length = 1
        · rw [hψ0 j s.2.1 (by omega)]
          simp
        · rw [hlen j s.1 h1]
          simp
      · simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        rw [sum_mul_expansion X v d hlen hdeg hexp l hlX φ hφ hφ' ψ fun j k hk hkX =>
          hψ1 j k (by omega) hkX, hl, ← map_natCast (HahnSeries.C (Γ := ℤ) (R := ℂ)), ← mul_assoc,
          ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)), map_one, one_mul]
  choose ψ hψ hψ0 hψ1 using fun m => key m φ hφ hφ'
  refine ⟨∑ m ∈ U.image List.length, ψ m, Submodule.sum_mem _ fun m _ => hψ m, fun l hl => ?_⟩
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem l.length (Finset.mem_image_of_mem _ hl)
    fun m _ hm => hψ0 m l (Ne.symm hm)]
  exact hψ1 _ l rfl fun x hx => Finset.mem_biUnion.2 ⟨l, hl, List.mem_toFinset.2 hx⟩

end QuantisationTheory.BVBFV

end
