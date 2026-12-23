import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.BottSamelson.Sections
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.BottSamelson.Stable
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.Dual
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.DualChart
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.WordSpan

/-!
# Matrix coefficients exhaust the Bott–Samelson modules when the charts cover

Suppose that for every word the two charts of the functionals on the integrable quotient that kill
the monomials of the word cover. Then every member of a Bott–Samelson module is a sum of matrix
coefficients of the integrable quotient, by induction on the word: lifts of the coefficients in the
first coordinate form a family whose polar part kills the monomials, so it can be corrected to a
regular family, which is the exponential of its constant term.

## Main statements

* `Canon.DividedPresentation.bottSamelson_le_span`: the surjectivity.
-/

noncomputable section

open Finset MvPolynomial WithConv
open LaurentPolynomial (T)

namespace Canon

variable {I : Type*} {C : GeneralizedCartanMatrix I} {R : Type*} [CommRing R] {n : ℕ}

namespace DividedPresentation

open BottSamelson

lemma apply_eq_zero_of_mem_iSup {l : I → ℕ} {w : Fin n → I}
    {f : WithConv (DividedPresentation C R →ₗ[R] R)}
    (hf : f ∈ ⨆ ν, dualPiece C R R l ν ⊓ wordAnnihilator C R w) :
    (∀ u ∈ integrableKernel C R l, f u = 0) ∧ ∀ m, f (wordProd w m) = 0 := by
  refine Submodule.iSup_induction _ (motive := fun f : WithConv (DividedPresentation C R →ₗ[R] R) =>
    (∀ u ∈ integrableKernel C R l, f u = 0) ∧ ∀ m, f (wordProd w m) = 0) hf (fun ν g hg => ?_)
    (by simp) fun g g' hg hg' =>
      ⟨fun u hu => by simp [hg.1 u hu, hg'.1 u hu], fun m => by simp [hg.2 m, hg'.2 m]⟩
  exact ⟨hg.1.1, mem_wordAnnihilator.1 hg.2⟩

/-- A weight projection keeps the left ideal of the integrable quotient. -/
lemma weightProj_mem_integrableKernel {l : I → ℕ} (ν : I →₀ ℕ) {u : DividedPresentation C R}
    (hu : u ∈ integrableKernel C R l) : weightProj C R ν u ∈ integrableKernel C R l := by
  suffices H : ∀ a, weightProj C R ν (a * u) ∈ integrableKernel C R l by simpa using H 1
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, k, hk, rfl⟩ := hv
    intro a
    induction a using induction_weightPiece with
    | piece μ a ha =>
      have h := mul_mem_weightPiece ha (x_mem_weightPiece (C := C) (R := R) i k)
      rcases eq_or_ne (μ + Finsupp.single i k) ν with rfl | hne
      · rw [weightProj_of_mem h]
        exact mul_mem_integrableKernel a (x_mem_integrableKernel hk)
      · rw [weightProj_of_mem_of_ne h hne]
        exact zero_mem _
    | add a b ha hb => rw [add_mul, map_add]; exact add_mem ha hb
  | zero => simp
  | add v w _ _ hv hw => intro a; rw [mul_add, map_add]; exact add_mem (hv a) (hw a)
  | smul b v _ hv => intro a; rw [smul_eq_mul, ← mul_assoc]; exact hv _

variable (C R) in
/-- The coefficient of `t ^ e` of a Laurent functional. -/
def coeffDual (e : ℤ) : LaurentDual C R →ₗ[R] WithConv (DividedPresentation C R →ₗ[R] R) where
  toFun f := toConv ((Finsupp.lapply e ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap) ∘ₗ
    f.ofConv)
  map_add' f g := by ext; simp
  map_smul' r f := by ext; simp

lemma coeffDual_apply (e : ℤ) (f : LaurentDual C R) (u : DividedPresentation C R) :
    coeffDual C R e f u = (f u).coeff e :=
  rfl

lemma coeffDual_T_smul_constDual (e a : ℤ) (ξ : WithConv (DividedPresentation C R →ₗ[R] R)) :
    coeffDual C R e ((T a : LaurentPolynomial R) • constDual C R ξ) = if a = e then ξ else 0 := by
  ext u
  simp only [coeffDual_apply, ofConv_smul, LinearMap.smul_apply, constDual_apply, smul_eq_mul]
  rw [mul_comm, coeff_C_mul_T]
  split_ifs <;> simp

lemma coeffDual_mem_of_mem_laurentDualSpan
    {N : Submodule R (WithConv (DividedPresentation C R →ₗ[R] R))} {S : Set ℤ} {f : LaurentDual C R}
    (hf : f ∈ laurentDualSpan C R N S) (e : ℤ) :
    coeffDual C R e f ∈ N ∧ (e ∉ S → coeffDual C R e f = 0) := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨a, ha, ξ, hξ, rfl⟩ := hg
    dsimp only
    rw [coeffDual_T_smul_constDual]
    split_ifs with h
    · exact ⟨hξ, fun he => absurd (h ▸ ha) he⟩
    · exact ⟨zero_mem _, fun _ => rfl⟩
  | zero => simp
  | add g g' _ _ hg hg' =>
    rw [map_add]
    exact ⟨add_mem hg.1 hg'.1, fun he => by rw [hg.2 he, hg'.2 he, add_zero]⟩
  | smul r g _ hg =>
    rw [map_smul]
    exact ⟨Submodule.smul_mem _ r hg.1, fun he => by rw [hg.2 he, smul_zero]⟩

lemma mem_valuesBelow_iff_coeffDual {D : ℤ} {f : LaurentDual C R} :
    f ∈ valuesBelow C R D ↔ ∀ e, D < e → coeffDual C R e f = 0 := by
  change (∀ u, f u ∈ laurentBelow (⊤ : Submodule R R) D) ↔ _
  simp only [mem_laurentBelow_iff, Submodule.mem_top, true_and, ← coeffDual_apply]
  exact ⟨fun h e he => WithConv.ext (LinearMap.ext fun u => by simpa using h u e he),
    fun h u e he => by rw [h e he]; rfl⟩

/-- The coefficients of the second chart. -/
lemma coeffDual_dualChart (l : I → ℤ) (i : I) (e : ℤ) {κ : I →₀ ℕ} {v : DividedPresentation C R}
    (hv : v ∈ weightPiece C R κ) (f : LaurentDual C R) :
    coeffDual C R e (dualChart C R l i f) v = ∑ q ∈ range (κ i + 1),
      (-1 : ℤ) ^ q • coeffDual C R (e + stringWeight C l i κ + q) f (raising l i q v) := by
  rw [coeffDual_apply, dualChart_apply l i hv, AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum,
    Finset.sum_apply]
  refine sum_congr rfl fun q _ => ?_
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeffDual_apply, T,
    AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  congr 2
  omega

/-- A functional of one weight on raised monomials gives the divided power of its coefficients. -/
lemma apply_raising_wordProd [DecidableEq I] (l : I → ℤ) (i : I) (q : ℕ) (w : Fin n → I)
    {μ : I →₀ ℕ} {ξ : DividedPresentation C R →ₗ[R] R}
    (hξ : ∀ μ', μ' ≠ μ → ∀ u ∈ weightPiece C R μ', ξ u = 0) (m : Fin n →₀ ℕ) :
    ξ (raising l i q (wordProd w m)) =
      coeff m (dividedE C w l i q (coefficientMap w μ ξ)) := by
  classical
  rw [dividedE_coefficientMap, coeff_coefficientMap]
  split_ifs with h
  · rfl
  · have hw := wordProd_mem_weightPiece (C := C) (R := R) w m
    set κ := Finsupp.weight (letterWeight w) m
    by_cases hq : q ≤ κ i
    · have hsub := tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hq)
      exact hξ _ (fun e => h (by rw [← e, hsub])) _ (raising_mem_weightPiece l hsub hw)
    · rw [raising_eq_zero_of_lt l (not_le.1 hq) hw, map_zero]

section step

variable [DecidableEq I] (l : I → ℕ) (i : I) (ν : I →₀ ℕ)
  {ξ : ℕ → WithConv (DividedPresentation C R →ₗ[R] R)}

/-- The Laurent functional of a finite family. -/
private def family (ξ : ℕ → WithConv (DividedPresentation C R →ₗ[R] R)) : LaurentDual C R :=
  ∑ a ∈ range (ν i + 1), (T (a : ℤ) : LaurentPolynomial R) • constDual C R (ξ a)

omit [DecidableEq I] in
private lemma coeffDual_family (h0 : ∀ a, ν i < a → ξ a = 0) (e : ℤ) :
    coeffDual C R e (family i ν ξ) = if 0 ≤ e then ξ e.toNat else 0 := by
  simp only [family, map_sum, coeffDual_T_smul_constDual]
  by_cases he : 0 ≤ e
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le he
    simp only [Int.natCast_inj, sum_ite_eq', mem_range, he, if_true, Int.toNat_natCast]
    split_ifs with hk
    · rfl
    · exact (h0 k (by omega)).symm
  · rw [if_neg he]
    exact sum_eq_zero fun a _ => if_neg (by omega)

omit [DecidableEq I] in
/-- Where the polar part of the family lives. -/
private lemma exists_of_coeffDual_dualChart_family_ne_zero (h0 : ∀ a, ν i < a → ξ a = 0)
    (hξ : ∀ a, a ≤ ν i → ξ a ∈ dualPiece C R R l (ν - Finsupp.single i a)) {e : ℤ}
    {κ : I →₀ ℕ} {v : DividedPresentation C R} (hv : v ∈ weightPiece C R κ)
    (hne : coeffDual C R e (dualChart C R (fun j => (l j : ℤ)) i (family i ν ξ)) v ≠ 0) :
    ∃ a q : ℕ, κ + Finsupp.single i a = ν + Finsupp.single i q ∧
      (a : ℤ) = e + stringWeight C (fun j => (l j : ℤ)) i κ + q := by
  rw [coeffDual_dualChart _ i e hv] at hne
  obtain ⟨q, hq, hne⟩ := exists_ne_zero_of_sum_ne_zero hne
  rw [coeffDual_family i ν h0] at hne
  split_ifs at hne with hpos
  swap
  · simp at hne
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hpos
  rw [ha, Int.toNat_natCast] at hne
  refine ⟨a, q, ?_, ha.symm⟩
  by_cases hle : a ≤ ν i
  swap
  · simp [h0 a (not_le.1 hle)] at hne
  have hsub := tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.lt_succ_iff.1 (mem_range.1 hq)))
  by_contra hκ
  refine hne ?_
  rw [(hξ a hle).2 _ (fun e' => hκ ?_) _ (raising_mem_weightPiece _ hsub hv), smul_zero]
  rw [← tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hle), ← e', add_right_comm, hsub]

omit [DecidableEq I] in
/-- The polar part has bounded exponents. -/
private lemma coeffDual_dualChart_family_eq_zero (h0 : ∀ a, ν i < a → ξ a = 0)
    (hξ : ∀ a, a ≤ ν i → ξ a ∈ dualPiece C R R l (ν - Finsupp.single i a)) {e : ℤ}
    (he : (ν i : ℤ) < e) :
    coeffDual C R e (dualChart C R (fun j => (l j : ℤ)) i (family i ν ξ)) = 0 := by
  ext v
  induction v using induction_weightPiece with
  | add v v' hv hv' => simp [hv, hv']
  | piece κ v hv =>
    by_contra hne
    obtain ⟨a, q, hκ, ha⟩ := exists_of_coeffDual_dualChart_family_ne_zero l i ν h0 hξ hv
      (by simpa using hne)
    have hi := DFunLike.congr_fun hκ i
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hi
    have hs := congrArg (stringWeight C (fun j => (l j : ℤ)) i) hκ
    rw [stringWeight_add_single, stringWeight_add_single] at hs
    have hker : v ∈ integrableKernel C R l := weightPiece_le_integrableKernel
      (show stringWeight C (fun j => (l j : ℤ)) i κ + κ i < 0 by omega) hv
    refine hne (Eq.trans ?_ (LinearMap.zero_apply v).symm)
    rw [coeffDual_dualChart _ i e hv]
    refine sum_eq_zero fun q' _ => ?_
    rw [coeffDual_family i ν h0]
    split_ifs
    · by_cases hle : (e + stringWeight C (fun j => (l j : ℤ)) i κ + q').toNat ≤ ν i
      · rw [(hξ _ hle).1 _ (raising_mem_integrableKernel l i q' hker), smul_zero]
      · simp [h0 _ (not_le.1 hle)]
    · simp

/-- The polar part kills the monomials and lies in single weights. -/
private lemma coeffDual_dualChart_family_mem {u : Fin n → I}
    {P : MvPolynomial (Fin (n + 1)) R} (h0 : ∀ a, ν i < a → ξ a = 0)
    (hξ : ∀ a, a ≤ ν i → ξ a ∈ dualPiece C R R l (ν - Finsupp.single i a))
    (hP : ∀ a, coeffFirst a P = coefficientMap u (ν - Finsupp.single i a) (ξ a).ofConv)
    (hc : BottSamelson.cech C u (fun j => (l j : ℤ)) i P = 0) {e : ℤ} (he : 0 < e) :
    coeffDual C R e (dualChart C R (fun j => (l j : ℤ)) i (family i ν ξ)) ∈
      ⨆ μ, dualPiece C R R l μ ⊓ wordAnnihilator C R u := by
  classical
  set z := coeffDual C R e (dualChart C R (fun j => (l j : ℤ)) i (family i ν ξ))
  refine Submodule.mem_iSup_of_mem (Finsupp.update ν i
    (ν i + e + stringWeight C (fun j => (l j : ℤ)) i ν).toNat)
    ⟨⟨fun v hv => ?_, fun μ hμ v hv => ?_⟩, ?_⟩
  · suffices ∀ κ, z (weightProj C R κ v) = 0 by
      rw [← sum_weightProj v, Finsupp.sum, map_sum]
      exact sum_eq_zero fun κ _ => this κ
    intro κ
    rw [coeffDual_dualChart (fun j => (l j : ℤ)) i e (weightProj_mem κ v)]
    refine sum_eq_zero fun q _ => ?_
    rw [coeffDual_family i ν h0]
    split_ifs
    · by_cases hle : (e + stringWeight C (fun j => (l j : ℤ)) i κ + q).toNat ≤ ν i
      · rw [(hξ _ hle).1 _
          (raising_mem_integrableKernel l i q (weightProj_mem_integrableKernel κ hv)), smul_zero]
      · simp [h0 _ (not_le.1 hle)]
    · simp
  · by_contra hne
    obtain ⟨a, q, hκ, ha⟩ := exists_of_coeffDual_dualChart_family_ne_zero l i ν h0 hξ hv hne
    have hs := congrArg (stringWeight C (fun j => (l j : ℤ)) i) hκ
    rw [stringWeight_add_single, stringWeight_add_single] at hs
    refine hμ (Finsupp.ext fun k => ?_)
    have hk := DFunLike.congr_fun hκ k
    simp only [Finsupp.add_apply] at hk
    rcases eq_or_ne k i with rfl | hki
    · simp only [Finsupp.single_eq_same] at hk
      rw [Finsupp.update_apply, if_pos rfl]
      omega
    · simp only [Finsupp.single_eq_of_ne hki, add_zero] at hk
      rw [Finsupp.update_apply, if_neg hki, hk]
  · refine mem_wordAnnihilator.2 fun m => ?_
    have hw := wordProd_mem_weightPiece (C := C) (R := R) u m
    set κ := Finsupp.weight (letterWeight u) m with hκ
    set k : ℤ := e + stringWeight C (fun j => (l j : ℤ)) i κ with hk
    have hreg := (BottSamelson.cech_eq_zero_iff C u (fun j => (l j : ℤ))).1 hc m (-k) (by
      rw [pairing_eq_stringWeight, ← hκ]; omega)
    set N := (finSuccEquiv R n P).natDegree + ν i + 1
    rw [coeff_chart_eq_sum C u (fun j => (l j : ℤ)) (N := N) (by omega), coeff_sum] at hreg
    rw [coeffDual_dualChart (fun j => (l j : ℤ)) i e hw, ← hreg, ← hk]
    refine Finset.sum_bij_ne_zero (fun q _ _ => (k + q).toNat) (fun q _ h => ?_)
      (fun q _ h q' _ h' hqq => ?_) (fun a ha h => ?_) fun q hq h => ?_
    · rw [coeffDual_family i ν h0] at h
      by_contra hlt
      rw [mem_range, not_lt] at hlt
      rw [h0 _ (by omega), ite_self] at h
      simp at h
    · rw [coeffDual_family i ν h0] at h h'
      by_cases h1 : 0 ≤ k + q
      swap
      · rw [if_neg h1] at h; simp at h
      by_cases h2 : 0 ≤ k + q'
      swap
      · rw [if_neg h2] at h'; simp at h'
      omega
    · simp only [apply_ite (coeff m), coeff_smul, coeff_zero] at h
      split_ifs at h with hpos
      swap
      · simp at h
      refine ⟨(-k + a).toNat, mem_range.2 ?_, fun h' => h ?_, by omega⟩
      · by_contra hlt
        refine h ?_
        rw [hP, ← apply_raising_wordProd (fun j => (l j : ℤ)) i _ u (μ := ν - Finsupp.single i a)
          ?_ m,
          raising_eq_zero_of_lt (fun j => (l j : ℤ)) (show κ i < (-k + a).toNat by omega) hw]
        · simp
        · by_cases hle : a ≤ ν i
          · exact (hξ a hle).2
          · simp [h0 a (not_le.1 hle)]
      · rw [coeffDual_family i ν h0, if_pos (by omega),
          show (k + (-k + a).toNat).toNat = a by omega] at h'
        rw [hP, ← apply_raising_wordProd (fun j => (l j : ℤ)) i _ u (μ := ν - Finsupp.single i a)
          ?_ m]
        · exact h'
        · by_cases hle : a ≤ ν i
          · exact (hξ a hle).2
          · simp [h0 a (not_le.1 hle)]
    · rw [coeffDual_family i ν h0] at h ⊢
      by_cases hpos : 0 ≤ k + q
      swap
      · rw [if_neg hpos] at h; simp at h
      rw [if_pos hpos] at h ⊢
      rw [show -k + ((k + q).toNat : ℤ) = q by omega, if_pos (Int.natCast_nonneg q),
        Int.toNat_natCast, coeff_smul, hP,
        ← apply_raising_wordProd (fun j => (l j : ℤ)) i q u
          (μ := ν - Finsupp.single i (k + q).toNat)
          ?_ m]
      by_cases hle : (k + q).toNat ≤ ν i
      · exact (hξ _ hle).2
      · simp [h0 _ (not_le.1 hle)]

end step

variable [DecidableEq I] (l : I → ℕ)
  (hV : ∀ {n : ℕ} (u : Fin n → I) (i : I),
    ∀ f ∈ laurentDualSpan C R ((⨆ μ, dualPiece C R R l μ ⊓ wordAnnihilator C R u)) Set.univ,
      ∃ P ∈ laurentDualSpan C R ((⨆ μ, dualPiece C R R l μ ⊓ wordAnnihilator C R u)) {a | 0 ≤ a},
        f - dualChart C R (fun j => (l j : ℤ)) i P ∈ valuesBelow C R 0)

include hV in
/-- Every homogeneous member of a Bott–Samelson module is a matrix coefficient of the integrable
quotient, when the charts cover. -/
theorem exists_coefficientMap_eq : ∀ {n : ℕ} (w : Fin n → I) {ν : I →₀ ℕ}
    {P : MvPolynomial (Fin n) R}, P ∈ bottSamelson C (fun j => (l j : ℤ)) w →
    IsWeightedHomogeneous (letterWeight w) P ν →
    ∃ ξ : DividedPresentation C R →ₗ[R] R, (∀ u ∈ integrableKernel C R l, ξ u = 0) ∧
      coefficientMap w ν ξ = P
  | 0, w, ν, P, _, hh => by
    classical
    refine ⟨(coeff 0 P • (1 : WithConv (DividedPresentation C R →ₗ[R] R))).ofConv, fun u hu => ?_,
      MvPolynomial.ext _ _ fun m => ?_⟩
    · rw [ofConv_smul, LinearMap.smul_apply, (one_mem_dualPiece l).1 u hu, smul_zero]
    · obtain rfl : m = 0 := Subsingleton.elim _ _
      rw [coeff_coefficientMap, wordProd_nil]
      split_ifs with h
      · simp
      · exact (not_imp_comm.1 (fun hne => hh hne) h).symm
  | n + 1, w, ν, P, hP, hh => by
    classical
    obtain ⟨i, u, rfl⟩ : ∃ i u, Fin.cons i u = w := ⟨_, _, Fin.cons_self_tail w⟩
    rw [mem_bottSamelson_cons] at hP
    have hwt : ∀ (a : ℕ) (m : Fin n →₀ ℕ), coeff m (coeffFirst a P) ≠ 0 →
        Finsupp.single i a + Finsupp.weight (letterWeight u) m = ν := fun a m hm => by
      rw [coeff_coeffFirst] at hm
      rw [← weight_letterWeight_cons]
      exact hh hm
    have hcomp : ∀ a, ∃ ξ : WithConv (DividedPresentation C R →ₗ[R] R),
        (a ≤ ν i → ξ ∈ dualPiece C R R l (ν - Finsupp.single i a)) ∧ (ν i < a → ξ = 0) ∧
          coeffFirst a P = coefficientMap u (ν - Finsupp.single i a) ξ.ofConv := fun a => by
      by_cases ha : a ≤ ν i
      swap
      · refine ⟨0, fun h => absurd h ha, fun _ => rfl, MvPolynomial.ext _ _ fun m => ?_⟩
        rw [ofConv_zero, map_zero, coeff_zero]
        by_contra hm
        refine ha ?_
        rw [← hwt a m hm]
        simp
      obtain ⟨η, hη, hηP⟩ := exists_coefficientMap_eq u (ν := ν - Finsupp.single i a) (hP.1 a)
        fun m hm => by rw [← hwt a m hm, add_tsub_cancel_left]
      refine ⟨toConv (η ∘ₗ weightProj C R (ν - Finsupp.single i a)), fun _ =>
        ⟨fun v hv => hη _ (weightProj_mem_integrableKernel _ hv), fun μ hμ v hv => ?_⟩,
        fun h => absurd h (by omega), ?_⟩
      · simp [weightProj_of_mem_of_ne hv hμ]
      · rw [← hηP]
        ext m
        rw [coeff_coefficientMap, coeff_coefficientMap]
        split_ifs with h
        · rw [ofConv_toConv, LinearMap.comp_apply,
            weightProj_of_mem (h ▸ wordProd_mem_weightPiece u m)]
        · rfl
    choose ξ hξ h0 hξP using hcomp
    set X₁ := dualChart C R (fun j => (l j : ℤ)) i (family i ν ξ)
    set g : LaurentDual C R :=
      ∑ e ∈ Finset.Icc (1 : ℤ) (ν i), (T e : LaurentPolynomial R) •
        constDual C R (coeffDual C R e X₁)
    obtain ⟨J, hJ, hgJ⟩ := hV u i g <| Submodule.sum_mem _ fun e he => Submodule.subset_span
      ⟨e, trivial, _, coeffDual_dualChart_family_mem l i ν h0 hξ hξP hP.2
        (by have := (Finset.mem_Icc.1 he).1; omega), rfl⟩
    have hfg : ∀ e, 0 < e →
        coeffDual C R e (dualChart C R (fun j => (l j : ℤ)) i (family i ν ξ - J)) = 0 := by
      refine mem_valuesBelow_iff_coeffDual.1 ?_
      rw [map_sub, ← sub_add_sub_cancel _ g]
      refine add_mem (mem_valuesBelow_iff_coeffDual.2 fun e he => ?_) hgJ
      simp only [g, map_sub, map_sum, coeffDual_T_smul_constDual, sum_ite_eq', Finset.mem_Icc]
      split_ifs with h
      · exact sub_self _
      · rw [sub_zero]
        exact coeffDual_dualChart_family_eq_zero l i ν h0 hξ (by omega)
    set Q : ℕ → DividedPresentation C R →ₗ[R] R := fun a =>
      (coeffDual C R (a : ℤ) (family i ν ξ - J)).ofConv with hQdef
    have hQ : ∀ a : ℕ, Q a = (ξ a).ofConv - (coeffDual C R (a : ℤ) J).ofConv := fun a => by
      simp [hQdef, coeffDual_family i ν h0]
    have hreg : ∀ a (v : DividedPresentation C R), Q a v = Q 0 (x i a * v) := by
      refine eq_comp_mulLeft_of_regular l i fun μ v hv k hk => ?_
      have h := congrArg (fun f : WithConv (DividedPresentation C R →ₗ[R] R) => f v)
        (hfg (k - stringWeight C (fun j => (l j : ℤ)) i μ) (by omega))
      rw [coeffDual_dualChart (fun j => (l j : ℤ)) i _ hv] at h
      refine Eq.trans (sum_congr rfl fun q _ => ?_) h
      congr 1
      rw [show k - stringWeight C (fun j => (l j : ℤ)) i μ +
          stringWeight C (fun j => (l j : ℤ)) i μ + q =
        k + q by ring]
      split_ifs with hkq
      · obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le hkq
        rw [hc, Int.toNat_natCast]
      · rw [map_sub, coeffDual_family i ν h0, if_neg hkq,
          (coeffDual_mem_of_mem_laurentDualSpan hJ _).2 hkq, sub_zero]
        rfl
    refine ⟨Q 0, fun v hv => ?_, coeffFirst_ext fun a => ?_⟩
    · rw [hQ, LinearMap.sub_apply, (hξ 0 (Nat.zero_le _)).1 v hv,
        (apply_eq_zero_of_mem_iSup (coeffDual_mem_of_mem_laurentDualSpan hJ _).1).1 v hv,
        sub_zero]
    · rw [coeffFirst_coefficientMap, hξP]
      split_ifs with ha
      · rw [show (Q 0).comp (LinearMap.mulLeft R (x i a)) = Q a from
          LinearMap.ext fun v => (hreg a v).symm, hQ, map_sub, sub_eq_self]
        ext m
        simp [coeff_coefficientMap,
          (apply_eq_zero_of_mem_iSup (coeffDual_mem_of_mem_laurentDualSpan hJ (a : ℤ)).1).2 m]
      · rw [h0 a (not_le.1 ha), ofConv_zero, map_zero]

include hV in
/-- The Bott–Samelson modules are spanned by the matrix coefficients of the integrable quotient,
when the charts cover. -/
theorem bottSamelson_le_span {n : ℕ} (w : Fin n → I) :
    bottSamelson (R := R) C (fun j => (l j : ℤ)) w ≤ Submodule.span R
      {P | ∃ (ν : I →₀ ℕ) (ξ : DividedPresentation C R →ₗ[R] R),
        (∀ u ∈ integrableKernel C R l, ξ u = 0) ∧ P = coefficientMap w ν ξ} := by
  intro P hP
  obtain ⟨S, hS⟩ := exists_sum_weightedHomogeneousComponent w P
  rw [← hS]
  refine Submodule.sum_mem _ fun ν _ => Submodule.subset_span ?_
  obtain ⟨ξ, hξ, h⟩ := exists_coefficientMap_eq l hV w
    (weightedHomogeneousComponent_mem_bottSamelson C _ w hP ν)
    (weightedHomogeneousComponent_isWeightedHomogeneous ν P)
  exact ⟨ν, ξ, hξ, h.symm⟩

end DividedPresentation

end Canon

end
