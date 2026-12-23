/-
Functionals as series of products of functionals of one field.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Product
import Canon.Lemmas.FieldTheory.BVBFV.Closure
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Series of products of functionals of one entry

If a formal functional is in each entry the sum of a series over functionals of one entry, then it
is on lists of length `r` the sum of the series of their products, divided by `r!`.

## Main definitions

* `StatementNotions.BVBFV.entryProduct`: the product of functionals of one entry.

## Main results

* `StatementNotions.BVBFV.hasSum_mul_expansion`: one entry is split off.
* `StatementNotions.BVBFV.hasSum_entryProduct`: **the series of products.**

This file contains lemmas and auxiliary definitions only.
-/

open _root_.BVBFV

noncomputable section

namespace StatementNotions.BVBFV

variable {W : GradedSpace} {J : Type}

/-- The product of the functionals `d j` over a list of indices. -/
def entryProduct (d : J → List W.Point → ℂ) : List J → List W.Point → ℂ
  | [] => one
  | j :: L => mul (d j) (entryProduct d L)

/-- Sums of finitely many series. -/
theorem hasSum_listSum {X α M : Type*} [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (l : List X) {f : X → α → M} {a : X → M}
    (h : ∀ x ∈ l, HasSum (f x) (a x)) :
    HasSum (fun i => (l.map fun x => f x i).sum) (l.map a).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simpa using (h x List.mem_cons_self).add (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

variable {v : J → W.Point} {d : J → List W.Point → ℂ} {X : Set W.Point}
  (hlen : ∀ j l, l.length ≠ 1 → d j l = 0) (hdeg : ∀ j, HasDegree (W.degree (v j).1) (d j))

include hlen hdeg in
/-- **One entry is split off**: the series of the functionals of one entry times slices counts the
entries of a list. -/
theorem hasSum_mul_expansion (l : List W.Point) (hl : ∀ x ∈ l, x ∈ X) {φ : List W.Point → ℂ}
    (hφ : φ ∈ formalFunctionals W ℂ)
    (hexp : ∀ x ∈ X, ∀ pre post, HasSum (fun j => d j [x] * φ (pre ++ v j :: post))
      (φ (pre ++ x :: post)))
    (g : J → List W.Point → ℂ)
    (hg : ∀ j m, m.length + 1 = l.length → (∀ x ∈ m, x ∈ X) → g j m = φ (v j :: m)) :
    HasSum (fun j => mul (d j) (g j) l) (l.length * φ l) := by
  induction l generalizing φ g with
  | nil =>
    simp [mul, splits, hlen _ [] (by simp)]
  | cons x m ih =>
    have hxX := hl x List.mem_cons_self
    have hmX : ∀ y ∈ m, y ∈ X := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have hins : ∀ j, insertion x (d j) = d j [x] • one := fun j => funext fun k => by
      rcases k with _ | ⟨y, k⟩
      · simp [insertion, one]
      · simp [insertion, one, hlen j (x :: y :: k) (by simp)]
    have htw : ∀ j, twist (W.degree x.1) (d j) =
        koszulSign ℂ (W.degree x.1) (W.degree (v j).1) • d j :=
      fun j => twist_of_hasDegree (hdeg j) _
    have h₁ : HasSum (fun j => d j [x] * g j m) (φ (x :: m)) := by
      refine (hexp x hxX [] m).congr_fun fun j => ?_
      rw [hg j m (by simp) hmX, List.nil_append]
    have h₂ : HasSum (fun j => mul (d j)
        (koszulSign ℂ (W.degree x.1) (W.degree (v j).1) • insertion x (g j)) m)
        (m.length * φ (x :: m)) := by
      refine ih hmX (φ := insertion x φ) (insertion_mem hφ x)
        (fun y hy pre post => hexp y hy (x :: pre) post) _ fun j k hk hkX => ?_
      have hsw := hφ.2.2 [] k x (v j)
      simp only [List.nil_append] at hsw
      simp only [Pi.smul_apply, smul_eq_mul, insertion]
      rw [hg j (x :: k) (by simp [hk]) (fun y hy => (List.mem_cons.1 hy).elim (· ▸ hxX) (hkX y)),
        hsw]
    convert h₁.add h₂ using 1
    · funext j
      rw [mul_cons, hins, htw, _root_.BVBFV.smul_mul', one_mul', _root_.BVBFV.smul_mul',
        _root_.BVBFV.mul_smul']
      rfl
    · push_cast [List.length_cons]
      ring

/-- The entries of the second part of a division are entries of the list. -/
theorem mem_of_mem_splits {l : List W.Point} {s : List W.Point × List W.Point × ℂ}
    (hs : s ∈ splits ℂ l) : ∀ x ∈ s.2.1, x ∈ l := by
  induction l generalizing s with
  | nil =>
    obtain rfl := List.mem_singleton.1 hs
    simp
  | cons y l ih =>
    obtain ⟨t, ht, hst⟩ := List.mem_flatMap.1 hs
    rcases List.mem_cons.1 hst with rfl | hst
    · exact fun x hx => List.mem_cons_of_mem _ (ih ht x hx)
    · obtain rfl := List.mem_singleton.1 hst
      exact fun x hx => (List.mem_cons.1 hx).elim (fun h => h ▸ List.mem_cons_self)
        fun h => List.mem_cons_of_mem _ (ih ht x h)

/-- The product over a list of indices sees lists of the same length only. -/
theorem entryProduct_of_length_ne (hlen : ∀ j l, l.length ≠ 1 → d j l = 0) (L : List J)
    (l : List W.Point) (h : l.length ≠ L.length) : entryProduct d L l = 0 := by
  induction L generalizing l with
  | nil => simpa [entryProduct, one] using h
  | cons j L ih =>
    refine List.sum_eq_zero fun z hz => ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hz
    have hl := (length_and_degree_of_mem_splits hs).1
    by_cases h1 : s.1.length = 1
    · rw [ih s.2.1 (by rw [List.length_cons] at h; omega)]
      simp
    · rw [hlen j s.1 h1]
      simp

include hlen hdeg in
/-- **The series of products**: if a formal functional is in each entry the sum of the series over
the functionals `d j`, then on lists of length `r` it is, up to the factor `r!`, the sum of the
series over their products, if this converges absolutely. -/
theorem hasSum_entryProduct {φ : List W.Point → ℂ} (hφ : φ ∈ formalFunctionals W ℂ)
    (hexp : ∀ x ∈ X, ∀ pre post, HasSum (fun j => d j [x] * φ (pre ++ v j :: post))
      (φ (pre ++ x :: post)))
    (hsum : ∀ l : List W.Point, (∀ x ∈ l, x ∈ X) → ∀ pre,
      Summable fun L : List J => φ (pre ++ L.map v) * entryProduct d L l)
    (l : List W.Point) (hl : ∀ x ∈ l, x ∈ X) (pre : List W.Point) :
    HasSum (fun L : List J => φ (pre ++ L.map v) * entryProduct d L l)
      (l.length.factorial * φ (pre ++ l)) := by
  obtain ⟨r, hr⟩ : ∃ r, l.length = r := ⟨_, rfl⟩
  induction r generalizing l pre with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero hr
    convert hasSum_single ([] : List J) fun L hL => ?_ using 1
    · simp [entryProduct, one]
    · rw [entryProduct_of_length_ne hlen L [] (by simpa [eq_comm] using hL), mul_zero]
  | succ r ih =>
    have hcons : Function.Injective fun p : J × List J => p.1 :: p.2 := fun p q h => by
      simpa [Prod.ext_iff] using h
    have h0 : ∀ L ∉ Set.range fun p : J × List J => p.1 :: p.2,
        φ (pre ++ L.map v) * entryProduct d L l = 0 := fun L hL => by
      rcases L with _ | ⟨j, L⟩
      · rw [entryProduct_of_length_ne hlen [] l (by simp [hr]), mul_zero]
      · exact absurd ⟨(j, L), rfl⟩ hL
    have hT := (hcons.hasSum_iff h0).2 (hsum l hl pre).hasSum
    have hfib : ∀ j, HasSum
        (fun L : List J => φ (pre ++ (j :: L).map v) * entryProduct d (j :: L) l)
        (mul (d j) (fun m => r.factorial * φ (pre ++ v j :: m)) l) := by
      intro j
      have h := hasSum_listSum (splits ℂ l)
        (f := fun s (L : List J) => s.2.2 * (d j s.1 *
          (φ ((pre ++ [v j]) ++ L.map v) * entryProduct d L s.2.1)))
        (a := fun s => s.2.2 * (d j s.1 * (r.factorial * φ (pre ++ v j :: s.2.1)))) fun s hs => ?_
      · refine h.congr_fun fun L => ?_
        rw [entryProduct, mul, ← List.sum_map_mul_left]
        refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
        simp only [List.map_cons, List.append_assoc, List.singleton_append]
        ring
      · have hl' := (length_and_degree_of_mem_splits hs).1
        by_cases h1 : s.1.length = 1
        · refine HasSum.mul_left _ (HasSum.mul_left _ ?_)
          have := ih s.2.1 (fun x hx => hl x (mem_of_mem_splits hs x hx)) (pre ++ [v j])
            (by omega)
          rw [show s.2.1.length = r by omega] at this
          simpa using this
        · simp only [hlen j s.1 h1, zero_mul, mul_zero]
          exact hasSum_zero
    have hj := hT.prod_fiberwise hfib
    have hB := hasSum_mul_expansion hlen hdeg l hl (φ := fun m => r.factorial * φ (pre ++ m)) ?_ ?_
      (fun j m => r.factorial * φ (pre ++ v j :: m)) fun j m _ _ => rfl
    · rw [← hcons.hasSum_iff h0]
      convert hT using 1
      rw [hj.unique hB, hr, Nat.factorial_succ]
      push_cast
      ring
    · refine Submodule.smul_mem _ (r.factorial : ℂ)
        (⟨fun p => ?_, fun p => ?_, fun p => ?_⟩ : (fun m => φ (pre ++ m)) ∈ formalFunctionals W ℂ)
      · simpa only [List.append_assoc] using hφ.1 (pre ++ p)
      · simpa only [List.append_assoc] using hφ.2.1 (pre ++ p)
      · simpa only [List.append_assoc] using hφ.2.2 (pre ++ p)
    · intro x hx p post
      have h := (hexp x hx (pre ++ p) post).mul_left (r.factorial : ℂ)
      simp only [List.append_assoc, mul_left_comm (r.factorial : ℂ) (d _ _)] at h
      exact h

/-! ### Absolute convergence -/

/-- Products of a summable family over the lists of one length are summable. -/
theorem summable_listProd {N : J → ℝ} (hN : Summable N) (h0 : ∀ j, 0 ≤ N j) (r : ℕ) :
    Summable fun L : List J => if L.length = r then (L.map N).prod else 0 := by
  induction r with
  | zero =>
    refine summable_of_hasFiniteSupport ((Set.finite_singleton []).subset fun L hL => ?_)
    by_contra h
    exact hL (if_neg fun h' => h (List.eq_nil_of_length_eq_zero h'))
  | succ r ih =>
    have hcons : Function.Injective fun p : J × List J => p.1 :: p.2 := fun p q h => by
      simpa [Prod.ext_iff] using h
    refine (hcons.summable_iff fun L hL => ?_).1 ?_
    · rcases L with _ | ⟨j, L⟩
      · simp
      · exact absurd ⟨(j, L), rfl⟩ hL
    · refine (hN.mul_of_nonneg ih h0 fun L => ?_).congr fun p => ?_
      · dsimp only
        split_ifs
        · exact List.prod_nonneg fun a ha => by
            obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
            exact h0 j
        · exact le_rfl
      · simp only [Function.comp_apply, List.length_cons, Nat.add_right_cancel_iff, List.map_cons,
          List.prod_cons, mul_ite, mul_zero]

/-- A Koszul sign has norm one. -/
theorem norm_koszulSign (a b : ℤ) : ‖koszulSign ℂ a b‖ = 1 := by
  rw [koszulSign]
  rcases Int.units_eq_one_or ((a * b).negOnePow) with h | h <;> simp [h]

variable {N : J → ℝ} (hN : ∀ x ∈ X, ∀ j, ‖d j [x]‖ ≤ N j)

include hlen hdeg hN in
/-- A bound for the product with a functional of one entry. -/
theorem norm_mul_le (j : J) (h0 : 0 ≤ N j) {r : ℕ} {B : ℝ} {G : List W.Point → ℂ}
    (hG : ∀ m : List W.Point, m.length = r → (∀ x ∈ m, x ∈ X) → ‖G m‖ ≤ B) (l : List W.Point)
    (hr : l.length = r + 1) (hl : ∀ x ∈ l, x ∈ X) : ‖mul (d j) G l‖ ≤ (r + 1) * (N j * B) := by
  induction r generalizing l G with
  | zero =>
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hr
    have h : mul (d j) G [x] = d j [x] * G [] := by
      simp [mul, splits, hlen j [] (by simp)]
    rw [h, norm_mul]
    have := mul_le_mul (hN x (hl x (by simp)) j) (hG [] rfl (by simp)) (norm_nonneg _) h0
    simpa using this
  | succ r ih =>
    rcases l with _ | ⟨x, m⟩
    · simp at hr
    have hm : m.length = r + 1 := by simpa using hr
    have hmX : ∀ y ∈ m, y ∈ X := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have hx := hl x List.mem_cons_self
    have hins : insertion x (d j) = d j [x] • one := funext fun k => by
      rcases k with _ | ⟨y, k⟩
      · simp [insertion, one]
      · simp [insertion, one, hlen j (x :: y :: k) (by simp)]
    rw [mul_cons, hins, twist_of_hasDegree (hdeg j), _root_.BVBFV.smul_mul', one_mul',
      _root_.BVBFV.smul_mul']
    refine (norm_add_le _ _).trans ?_
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_koszulSign, one_mul]
    have h1 := mul_le_mul (hN x hx j) (hG m hm hmX) (norm_nonneg _) h0
    have h2 := ih (G := insertion x G) (fun k hk hkX => hG (x :: k) (by simp [hk])
      fun y hy => (List.mem_cons.1 hy).elim (· ▸ hx) (hkX y)) m hm hmX
    push_cast
    linarith

include hlen hdeg hN in
/-- A bound for the products. -/
theorem norm_entryProduct_le (h0 : ∀ j, 0 ≤ N j) (L : List J) (l : List W.Point)
    (hl : ∀ x ∈ l, x ∈ X) :
    ‖entryProduct d L l‖ ≤ if L.length = l.length then l.length.factorial * (L.map N).prod
      else 0 := by
  split_ifs with h
  swap
  · rw [entryProduct_of_length_ne hlen L l (Ne.symm h), norm_zero]
  induction L generalizing l with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero h.symm
    simp [entryProduct, one]
  | cons j L ih =>
    have hp : 0 ≤ (L.map N).prod := List.prod_nonneg fun a ha => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
      exact h0 j
    refine (norm_mul_le hlen hdeg hN j (h0 j) (r := L.length)
      (B := L.length.factorial * (L.map N).prod) (fun m hm hmX => ?_) l
      (by simpa using h.symm) hl).trans_eq ?_
    · exact (ih m hmX hm.symm).trans_eq (by rw [hm])
    · rw [← h, List.length_cons, Nat.factorial_succ, List.map_cons, List.prod_cons]
      push_cast
      ring

include hlen hdeg hN in
/-- **Absolute convergence of the series of products.** -/
theorem summable_entryProduct (h0 : ∀ j, 0 ≤ N j) (hsum : Summable N) {φ : List W.Point → ℂ}
    (pre l : List W.Point) (hl : ∀ x ∈ l, x ∈ X) {M : ℝ}
    (hM : ∀ L : List J, L.length = l.length → (∀ j ∈ L, N j ≠ 0) → ‖φ (pre ++ L.map v)‖ ≤ M) :
    Summable fun L : List J => φ (pre ++ L.map v) * entryProduct d L l := by
  refine Summable.of_norm_bounded (((summable_listProd hsum h0 l.length).mul_left
    (l.length.factorial : ℝ)).mul_left M) fun L => ?_
  have h := norm_entryProduct_le hlen hdeg hN h0 L l hl
  rw [norm_mul]
  by_cases hL : L.length = l.length
  swap
  · rw [if_neg hL] at h ⊢
    rw [le_antisymm h (norm_nonneg _)]
    simp
  rw [if_pos hL] at h ⊢
  by_cases hz : ∀ j ∈ L, N j ≠ 0
  · exact mul_le_mul (hM L hL hz) h (norm_nonneg _) ((norm_nonneg _).trans (hM L hL hz))
  · push Not at hz
    obtain ⟨j, hj, hj0⟩ := hz
    have hp : (L.map N).prod = 0 := List.prod_eq_zero (List.mem_map.2 ⟨j, hj, hj0⟩)
    rw [hp, mul_zero] at h ⊢
    rw [le_antisymm h (norm_nonneg _)]
    simp

end StatementNotions.BVBFV
