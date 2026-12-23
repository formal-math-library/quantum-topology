/-
States as series of states of one field.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.StateMembers
import Canon.Lemmas.StatementNotions.BVBFV.ProductSeries.SlotSeries
import Canon.Lemmas.FieldTheoryResults.BVBFV.ResidualStates

/-!
# Series in states of one field

There are countably many states of one field such that each state is in each of its fields the sum
of a series over them.

## Main results

* `StatementNotions.BVBFV.exists_fieldSeries`: **the states of one field.**
-/

open Module Function
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV QuantisationTheory.BVBFV
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

/-- Series over a product which is zero outside finitely many fibres. -/
theorem hasSum_prod_of_injective {R Q E M : Type*} [Fintype R] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] {i : R → Q} (hi : Injective i) {f : Q × E → M}
    (h0 : ∀ j, j.1 ∉ Set.range i → f j = 0) {g : R → M}
    (h : ∀ r, HasSum (fun e => f (i r, e)) (g r)) : HasSum f (∑ r, g r) := by
  classical
  have h1 : ∀ r, HasSum (fun j : Q × E => if j.1 = i r then f j else 0) (g r) := fun r => by
    refine ((Prod.mk_right_injective (i r)).hasSum_iff fun j hj => ?_).1 ?_
    · exact if_neg fun h => hj ⟨j.2, Prod.ext h.symm rfl⟩
    · exact (h r).congr_fun fun e => if_pos rfl
  refine (hasSum_sum fun r (_ : r ∈ Finset.univ) => h1 r).congr_fun fun j => ?_
  by_cases hj : j.1 ∈ Set.range i
  · obtain ⟨r, hr⟩ := hj
    rw [Fintype.sum_eq_single r fun r' hr' => if_neg fun h => hr' (hi (h.symm.trans hr.symm)),
      if_pos hr.symm]
  · rw [h0 j hj]
    exact (Finset.sum_eq_zero fun r _ => if_neg fun h => hj ⟨r, h.symm⟩).symm

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {aPart : Set N}

/-- The functional of one field has constant values. -/
theorem C_coeff_singleFunctional (oN : Manifold.Orientation (𝓡 n) N) (z : WordKind ι → ℂ) {p : ℕ}
    (γ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ)
    (l : List (boundarySpace n N ι aPart).Point) :
    HahnSeries.C ((singleFunctional oN z γ l).coeff 0) = singleFunctional oN z γ l := by
  rcases l with _ | ⟨⟨⟨_, _, r⟩ | c, α⟩, _ | ⟨y, l⟩⟩
  · exact map_zero _
  · exact r.elim
  · exact r.elim
  · simp [singleFunctional, HahnSeries.C_apply]
  · exact map_zero _

/-- **The states of one field**: each state is in each field the sum of a series over them. -/
theorem exists_fieldSeries [Fintype ι] (oN : Manifold.Orientation (𝓡 n) N) (hA : IsClopen aPart) :
    ∃ (Q : Type) (_ : Countable Q)
      (v : Q × ((Fin n → ℤ) × Bool) → (boundarySpace n N ι aPart).Point)
      (v₀ : Q → (boundarySpace n N ι aPart).Point)
      (d : Q × ((Fin n → ℤ) × Bool) → List (boundarySpace n N ι aPart).Point → ℂ),
      (∀ j, (fun l => HahnSeries.C (d j l)) ∈ stateSpace ι aPart Empty Empty.elim oN) ∧
      (∀ j l, l.length ≠ 1 → d j l = 0) ∧
      (∀ j, HasDegree ((boundarySpace n N ι aPart).degree (v j).1) (d j)) ∧
      (∀ j, IsFieldMultiple (v j) (v₀ j.1)) ∧
      ∀ x, (∃ S : Finset Q, ∀ j, j.1 ∉ S → d j [x] = 0) ∧ (Summable fun j => ‖d j [x]‖) ∧
        ∀ F ∈ stateSpace ι aPart Empty Empty.elim oN, ∀ (e : ℤ) pre post,
          HasSum (fun j => d j [x] * (F (pre ++ v j :: post)).coeff e)
            ((F (pre ++ x :: post)).coeff e) := by
  classical
  have hside : ∀ a : Bool, IsClopen (bif a then aPart else aPartᶜ) := fun a => by
    cases a
    exacts [hA.compl, hA]
  choose T hT θ γ w h hγ hw hser using fun (a : Bool) (q : Fin (n + 1)) =>
    exists_sideSeries oN (Nat.sub_add_cancel (Nat.lt_succ_iff.1 q.2)) (hside a)
  let Q : Type := Σ a : Bool, Σ p : ℕ, Σ _ : Fin (p + 1) → ι, Σ q : Fin (n + 1), T a q
  let v : Q × ((Fin n → ℤ) × Bool) → (boundarySpace n N ι aPart).Point := fun j =>
    ⟨Sum.inr (j.1.1, ⟨List.ofFn j.1.2.2.1, by simp⟩, (j.1.2.2.2.1 : ℕ)),
      w j.1.1 j.1.2.2.2.1 j.1.2.2.2.2 j.2⟩
  let v₀ : Q → (boundarySpace n N ι aPart).Point := fun k =>
    ⟨Sum.inr (k.1, ⟨List.ofFn k.2.2.1, by simp⟩, (k.2.2.2.1 : ℕ)), θ k.1 k.2.2.2.1 k.2.2.2.2⟩
  let D : Q × ((Fin n → ℤ) × Bool) → List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ :=
    fun j => singleFunctional oN (wordWeight n j.1.1 j.1.2.2.1)
      (γ j.1.1 j.1.2.2.2.1 j.1.2.2.2.2 j.2)
  refine ⟨Q, inferInstance, v, v₀, fun j l => (D j l).coeff 0, fun j => ?_, fun j l hl => ?_,
    fun j => ?_, fun j => ?_, fun x => ?_⟩
  · simp only [D, C_coeff_singleFunctional]
    exact singleFunctional_mem_stateSpace (wordWeight_swap j.1.1 j.1.2.2.1) (hγ _ _ _ _)
  · simp only [D]
    rw [singleFunctional_of_length_ne _ _ hl, HahnSeries.coeff_zero]
  · intro l hl
    have h1 : D j l = 0 := hasDegree_singleFunctional (a := j.1.1)
      (I := ⟨List.ofFn j.1.2.2.1, by simp⟩) (wordWeight_eq_zero j.1.2.2.1)
      (Nat.sub_add_cancel (Nat.lt_succ_iff.1 j.1.2.2.2.1.2)) _ l hl
    dsimp only
    rw [h1, HahnSeries.coeff_zero]
  · exact ⟨(j.1.1, ⟨List.ofFn j.1.2.2.1, by simp⟩, (j.1.2.2.2.1 : ℕ)),
      w j.1.1 j.1.2.2.2.1 j.1.2.2.2.2 j.2, θ j.1.1 j.1.2.2.2.1 j.1.2.2.2.2, _, rfl, rfl,
      hw j.1.1 j.1.2.2.2.1 j.1.2.2.2.2 j.2⟩
  obtain ⟨⟨_, _, r⟩ | ⟨a, I, q⟩, α⟩ := x
  · exact r.elim
  -- the word as a function
  obtain ⟨p, hp⟩ : ∃ p, I.1.length = p + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (List.length_pos_iff.2 I.2)).symm⟩
  obtain ⟨f, rfl⟩ : ∃ f : Fin (p + 1) → ι, I = ⟨List.ofFn f, by simp⟩ :=
    ⟨fun i => I.1.get (i.cast hp.symm), Subtype.ext (List.ext_getElem (by simp [hp])
      fun i _ _ => by rw [List.getElem_ofFn]; rfl)⟩
  change sideForms n N (bif a then aPart else aPartᶜ) q at α
  have hdx : ∀ j, (D j [⟨Sum.inr (a, ⟨List.ofFn f, by simp⟩, q), α⟩]).coeff 0 =
      wordWeight n j.1.1 j.1.2.2.1 (a, ⟨List.ofFn f, by simp⟩) *
        (formPairing oN (γ j.1.1 j.1.2.2.2.1 j.1.2.2.2.2 j.2) α.1 : ℂ) := fun j => by
    simp [D, singleFunctional, HahnSeries.C_apply]
  simp only [hdx]
  by_cases hq : q ≤ n
  swap
  · have h0 : ∀ j : Q × ((Fin n → ℤ) × Bool),
        wordWeight n j.1.1 j.1.2.2.1 (a, ⟨List.ofFn f, by simp⟩) *
          (formPairing oN (γ j.1.1 j.1.2.2.2.1 j.1.2.2.2.2 j.2) α.1 : ℂ) = 0 := fun j => by
      rw [formPairing_of_degree_ne oN (by omega), Complex.ofReal_zero, mul_zero]
    simp only [h0, norm_zero, zero_mul]
    refine ⟨⟨∅, fun _ _ => trivial⟩, summable_zero, fun F hF e pre post => ?_⟩
    obtain rfl : α = 0 := sideForms_eq_zero_of_lt (Nat.lt_of_not_le hq) α
    convert hasSum_zero
    exact (congrArg (fun X => HahnSeries.coeff X e)
      (ResidualStates.map_zero_vector hF.1 pre post _)).trans HahnSeries.coeff_zero
  set q₀ : Fin (n + 1) := ⟨q, Nat.lt_succ_of_le hq⟩
  let i : (Fin (p + 1) → ι) × T a q₀ → Q := fun r => ⟨a, p, r.1, q₀, r.2⟩
  have hi : Injective i := fun r r' h => by
    have h₁ := eq_of_heq (Sigma.mk.inj_iff.1 h).2
    obtain ⟨h₂, h₃⟩ := Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h₁).2)
    exact Prod.ext h₂ (eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq h₃)).2)
  have hmem : ∀ a' p' (K : Fin (p' + 1) → ι) q' (t : T a' q'), a = a' → p = p' → q₀ = q' →
      (⟨a', p', K, q', t⟩ : Q) ∈ Set.range i := by
    rintro _ _ K _ t rfl rfl rfl
    exact ⟨(K, t), rfl⟩
  have h0 : ∀ j : Q × ((Fin n → ℤ) × Bool), j.1 ∉ Set.range i →
      wordWeight n j.1.1 j.1.2.2.1 (a, ⟨List.ofFn f, by simp⟩) *
        (formPairing oN (γ j.1.1 j.1.2.2.2.1 j.1.2.2.2.2 j.2) α.1 : ℂ) = 0 := by
    rintro ⟨⟨a', p', K, q', t⟩, e⟩ hj
    by_contra hne
    have h1 : a = a' ∧ (List.ofFn f).length = (List.ofFn K).length := by
      by_contra h
      exact hne (by dsimp only; rw [wordWeight_eq_zero _ _ h, zero_mul])
    have h2 : n - (q' : ℕ) + q = n := by
      by_contra h
      exact hne (by dsimp only; rw [formPairing_of_degree_ne oN h, Complex.ofReal_zero, mul_zero])
    have h3 := Nat.lt_succ_iff.1 q'.2
    exact hj (hmem _ _ _ _ _ h1.1 (by simpa using h1.2) (Fin.ext (show q = q' by omega)))
  obtain ⟨hsum, part, hpart, hval⟩ := hser a q₀ α
  refine ⟨⟨Finset.univ.image i, fun j hj => h0 j fun ⟨r, hr⟩ =>
    hj (hr ▸ Finset.mem_image_of_mem i (Finset.mem_univ r))⟩, ?_, fun F hF e pre post => ?_⟩
  · refine (hasSum_prod_of_injective hi (fun j hj => by rw [h0 j hj, norm_zero]) fun r =>
      ((hsum r.2).mul_left ‖wordWeight n a r.1 (a, ⟨List.ofFn f, by simp⟩)‖).hasSum.congr_fun
        fun e => ?_).summable
    rw [norm_mul, Complex.norm_real]
    rfl
  · have hφ := coeff_mem_formalFunctionals hF.1 e
    have hslot : ∀ (K : Fin (p + 1) → ι) (t : T a q₀), HasSum (fun e' =>
        (formPairing oN (γ a q₀ t e') α.1 : ℂ) *
          (F (pre ++ ⟨Sum.inr (a, ⟨List.ofFn K, by simp⟩, q), w a q₀ t e'⟩ :: post)).coeff e)
        ((F (pre ++ ⟨Sum.inr (a, ⟨List.ofFn K, by simp⟩, q), part t⟩ :: post)).coeff e) :=
      fun K t => by
        obtain ⟨C, hC⟩ := exists_norm_slot_le hF.1 (isRegularOnFields_of_isRegularState hF.2.2) e pre post
          (c := (a, ⟨List.ofFn K, by simp⟩, q)) (θ a q₀ t)
        exact hasSum_slot hφ hC (hsum t) (hw a q₀ t) (hval t)
    have hadd : ∀ K : Fin (p + 1) → ι,
        (F (pre ++ ⟨Sum.inr (a, ⟨List.ofFn K, by simp⟩, q), α⟩ :: post)).coeff e =
          ∑ t, (F (pre ++ ⟨Sum.inr (a, ⟨List.ofFn K, by simp⟩, q), part t⟩ :: post)).coeff e :=
      fun K => by
        let S : sideForms n N (bif a then aPart else aPartᶜ) q →+ ℂ := AddMonoidHom.mk'
          (fun w => (F (pre ++ ⟨Sum.inr (a, ⟨List.ofFn K, by simp⟩, q), w⟩ :: post)).coeff e)
          fun w w' => hφ.1 pre post (Sum.inr (a, ⟨List.ofFn K, by simp⟩, q)) w w'
        exact (congrArg S hpart.symm).trans (map_sum S part Finset.univ)
    have hx : (F (pre ++ ⟨Sum.inr (a, ⟨List.ofFn f, by simp⟩, q), α⟩ :: post)).coeff e =
        ∑ r : (Fin (p + 1) → ι) × T a q₀, wordWeight n a r.1 (a, ⟨List.ofFn f, by simp⟩) *
          (F (pre ++ ⟨Sum.inr (a, ⟨List.ofFn r.1, by simp⟩, q), part r.2⟩ :: post)).coeff e := by
      rw [map_eq_sum_wordWeight hF.2.1 pre post f α, HahnSeries.coeff_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, hadd K, Finset.mul_sum]
    rw [hx]
    refine hasSum_prod_of_injective hi (fun j hj => by rw [h0 j hj, zero_mul]) fun r => ?_
    simp only [mul_assoc]
    exact (hslot r.1 r.2).mul_left _

end StatementNotions.BVBFV
