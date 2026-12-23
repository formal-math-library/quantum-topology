import Canon.Lemmas.TemperleyLieb.ClosureCircles
import Canon.Lemmas.TemperleyLieb.ComposeLaws
import Canon.Lemmas.TemperleyLieb.CupCap
import Canon.Lemmas.TemperleyLieb.StackLaws
import Canon.Lemmas.TemperleyLieb.CapAt
import Canon.Lemmas.Tangle.ResolveSemantics
import Canon.Lemmas.StateSum.Extreme

/-!
# Closing combinations of Temperley–Lieb diagrams

A combination of Temperley–Lieb diagrams is closed up by a pairing `κ` of the points of its
strip: every diagram is replaced by the loop value to the power the number of closed curves that
it forms with `κ` (`TemperleyLiebB.pairSum`).  Closing a composite by `κ` is closing one factor by
the other factor stacked on `κ` (`TemperleyLiebB.pairSum_compose_single_left`,
`TemperleyLiebB.pairSum_compose_single_right`).

At the loop value `-T ^ 2 - T ^ (-2)` of the Kauffman bracket the closures by the diagrams
determine a combination of diagrams with Laurent polynomial coefficients
(`TemperleyLiebB.eq_of_pairSum_eq`): the top coefficient of the closure of the combination by a
diagram of highest top exponent cannot cancel.  Hence a relation between the closures of two
combinations on `n + 2` and on `n` strands makes a cup, or a cap, pass through them
(`TemperleyLiebB.compose_cupAt_eq_of_pairSum`, `TemperleyLiebB.compose_capAt_eq_of_pairSum`).

## Main statements

* `TemperleyLiebB.trace_colMatrix_mul_transpose`: the number of closed curves of two maps, by
  colourings;
* `TemperleyLiebB.stack_numCircles_left`, `TemperleyLiebB.stack_numCircles_right`: closing a stack
  of two pairings;
* `TemperleyLiebB.pairSum`: the value of a combination of diagrams closed up by a map;
* `StateSum.eq_zero_of_sum_mul_loopValue_pow_eq_zero`, `TemperleyLiebB.eq_zero_of_pairSum_eq_zero`,
  `TemperleyLiebB.eq_of_pairSum_eq`: nondegeneracy at the loop value of the Kauffman bracket;
* `TemperleyLiebB.compose_cupAt_eq_of_pairSum`, `TemperleyLiebB.compose_capAt_eq_of_pairSum`: cups
  and caps pass through families whose closures are related.
-/

namespace TemperleyLiebB

open StateCircles

variable {a b l m p : ℕ}

/-- **Counting closed curves by colourings.**  For two maps `f`, `κ` on the points of a strip,
the number of colourings compatible with both is the trace of the product of the colouring
matrix of `f` with the transpose of that of `κ`; it is the number of colours to the power the
number of closed curves that `f` and `κ` form. -/
theorem trace_colMatrix_mul_transpose (C : Type*) [Fintype C]
    (f κ : Fin a ⊕ Fin b → Fin a ⊕ Fin b) :
    (colMatrix C f * (colMatrix C κ).transpose).trace = Fintype.card C ^ numCircles f κ := by
  classical
  have h := card_constant_on_circles (C := C) f κ
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  rw [← h, Fintype.card_subtype, Finset.card_filter]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [← Finset.sum_product']
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) C).symm _ _ fun x => ?_
  have e : ((Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) C).symm x : Fin a ⊕ Fin b → C) =
      Sum.elim x.1 x.2 := rfl
  rw [e]
  unfold colMatrix wt Compat
  by_cases h1 : ∀ w, Sum.elim x.1 x.2 (f w) = Sum.elim x.1 x.2 w
  · by_cases h2 : ∀ w, Sum.elim x.1 x.2 (κ w) = Sum.elim x.1 x.2 w
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, mul_one]
    · rw [if_pos h1, if_neg h2, mul_zero, if_neg fun h => h2 h.2]
  · rw [if_neg h1, zero_mul, if_neg fun h => h1 h.1]

/-- **Closing a stack of two pairings.**  Stack `τ` on `σ` and close the result up by `κ`: the
loops closed in the middle and the closed curves formed with `κ` are as many as the loops closed
when `κ` is stacked on the reflection of `σ` together with the closed curves that the result
forms with `τ`. -/
theorem stack_numCircles_left {σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m}
    {τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p} {κ : Fin l ⊕ Fin p → Fin l ⊕ Fin p}
    (hσ : IsPairing σ ∅) (hτ : IsPairing τ ∅) (hκ : IsPairing κ ∅) :
    (stack σ τ).2 + numCircles (stack σ τ).1 κ =
      (stack (flipPartner σ) κ).2 + numCircles τ (stack (flipPartner σ) κ).1 := by
  have h1 := trace_colMatrix_mul_transpose Bool (stack σ τ).1 κ
  have h2 := trace_colMatrix_mul_transpose Bool τ (stack (flipPartner σ) κ).1
  have e1 := colMatrix_mul (C := Bool) hσ hτ
  have e2 := colMatrix_mul (C := Bool) (isPairing_flipPartner hσ) hκ
  rw [colMatrix_flipPartner] at e2
  have key : (colMatrix Bool σ * colMatrix Bool τ * (colMatrix Bool κ).transpose).trace =
      (colMatrix Bool τ * ((colMatrix Bool σ).transpose * colMatrix Bool κ).transpose).trace := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [e1, e2, Matrix.smul_mul, Matrix.trace_smul, Matrix.transpose_smul, Matrix.mul_smul,
    Matrix.trace_smul, h1, h2, smul_eq_mul, smul_eq_mul, ← pow_add, ← pow_add] at key
  exact Nat.pow_right_injective (le_refl 2) (by simpa using key)

/-- **Closing a stack of two pairings**, from the other side: the loops closed in the middle and
the closed curves formed with `κ` are as many as the loops closed when the reflection of `τ` is
stacked on `κ` together with the closed curves that the result forms with `σ`. -/
theorem stack_numCircles_right {σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m}
    {τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p} {κ : Fin l ⊕ Fin p → Fin l ⊕ Fin p}
    (hσ : IsPairing σ ∅) (hτ : IsPairing τ ∅) (hκ : IsPairing κ ∅) :
    (stack σ τ).2 + numCircles (stack σ τ).1 κ =
      (stack κ (flipPartner τ)).2 + numCircles σ (stack κ (flipPartner τ)).1 := by
  have h1 := trace_colMatrix_mul_transpose Bool (stack σ τ).1 κ
  have h2 := trace_colMatrix_mul_transpose Bool σ (stack κ (flipPartner τ)).1
  have e1 := colMatrix_mul (C := Bool) hσ hτ
  have e2 := colMatrix_mul (C := Bool) hκ (isPairing_flipPartner hτ)
  rw [colMatrix_flipPartner] at e2
  have key : (colMatrix Bool σ * colMatrix Bool τ * (colMatrix Bool κ).transpose).trace =
      (colMatrix Bool σ * (colMatrix Bool κ * (colMatrix Bool τ).transpose).transpose).trace := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [e1, e2, Matrix.smul_mul, Matrix.trace_smul, Matrix.transpose_smul, Matrix.mul_smul,
    Matrix.trace_smul, h1, h2, smul_eq_mul, smul_eq_mul, ← pow_add, ← pow_add] at key
  exact Nat.pow_right_injective (le_refl 2) (by simpa using key)

section PairSum

variable {R : Type*} [CommRing R]

/-- The value of a combination of diagrams closed up by a map `κ` of the points of the strip:
the linear form that sends a diagram to the loop value to the power the number of closed curves
that the diagram forms with `κ`. -/
noncomputable def pairSum (δ : R) (κ : Fin a ⊕ Fin b → Fin a ⊕ Fin b) :
    (Diagram a b →₀ R) →ₗ[R] R :=
  Finsupp.lift R R (Diagram a b) fun d => δ ^ numCircles d.1 κ

/-- The value of a multiple of a diagram closed up by `κ`. -/
theorem pairSum_single (δ : R) (κ : Fin a ⊕ Fin b → Fin a ⊕ Fin b) (d : Diagram a b) (r : R) :
    pairSum δ κ (Finsupp.single d r) = r * δ ^ numCircles d.1 κ := by
  simp [pairSum]

/-- The value of a combination of diagrams closed up by `κ`, as a sum over all diagrams. -/
theorem pairSum_eq_sum (δ : R) (κ : Fin a ⊕ Fin b → Fin a ⊕ Fin b) (x : Diagram a b →₀ R) :
    pairSum δ κ x = ∑ d : Diagram a b, x d * δ ^ numCircles d.1 κ :=
  (Finsupp.lift_apply (M := R) (R := R) (X := Diagram a b)
    (fun d => δ ^ numCircles d.1 κ) x).trans (Finsupp.sum_fintype _ _ fun _ => zero_smul _ _)

/-- Closing up a composite with a diagram on the lower side: the diagram can be reflected and
stacked under the closing pairing instead. -/
theorem pairSum_compose_single_left (δ : R) (f : Diagram l m) (y : Diagram m p →₀ R)
    {κ : Fin l ⊕ Fin p → Fin l ⊕ Fin p} (hκ : IsPairing κ ∅) :
    pairSum δ κ (compose δ (Finsupp.single f 1) y) =
      δ ^ (stack (flipPartner f.1) κ).2 * pairSum δ (stack (flipPartner f.1) κ).1 y := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂, mul_add]
  | single g r =>
    have h := stack_numCircles_left f.isPairing g.isPairing hκ
    rw [compose_single_single, pairSum_single, pairSum_single, one_mul, mul_assoc, ← pow_add,
      mul_left_comm, ← pow_add]
    exact congrArg (fun e => r * δ ^ e) h

/-- Closing up a composite with a diagram on the upper side: the diagram can be reflected and
stacked on the closing pairing instead. -/
theorem pairSum_compose_single_right (δ : R) (x : Diagram l m →₀ R) (g : Diagram m p)
    {κ : Fin l ⊕ Fin p → Fin l ⊕ Fin p} (hκ : IsPairing κ ∅) :
    pairSum δ κ (compose δ x (Finsupp.single g 1)) =
      δ ^ (stack κ (flipPartner g.1)).2 * pairSum δ (stack κ (flipPartner g.1)).1 x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ =>
    rw [map_add, LinearMap.add_apply, map_add, map_add, h₁, h₂, mul_add]
  | single f r =>
    have h := stack_numCircles_right f.isPairing g.isPairing hκ
    rw [compose_single_single, pairSum_single, pairSum_single, mul_one, mul_assoc, ← pow_add,
      mul_left_comm, ← pow_add]
    exact congrArg (fun e => r * δ ^ e) h

/-- Closing up a reflected combination of diagrams by `κ` is closing up the combination by the
reflection of `κ`. -/
theorem pairSum_flipLin (δ : R) (κ : Fin b ⊕ Fin a → Fin b ⊕ Fin a) (x : Diagram a b →₀ R) :
    pairSum δ κ (flipLin x) = pairSum δ (flipPartner κ) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  | single d r =>
    rw [flipLin_single, pairSum_single, pairSum_single]
    have h1 := trace_colMatrix_mul_transpose Bool d.flip.1 κ
    have h2 := trace_colMatrix_mul_transpose Bool d.1 (flipPartner κ)
    have e : (d.flip.1 : Fin b ⊕ Fin a → Fin b ⊕ Fin a) = flipPartner d.1 := rfl
    rw [e, colMatrix_flipPartner, ← Matrix.transpose_mul, Matrix.trace_transpose,
      Matrix.trace_mul_comm] at h1
    rw [colMatrix_flipPartner, Matrix.transpose_transpose, h1] at h2
    have h3 : numCircles (flipPartner d.1) κ = numCircles d.1 (flipPartner κ) :=
      Nat.pow_right_injective (le_refl 2) (by simpa using h2)
    rw [e, h3]

end PairSum

end TemperleyLiebB

namespace StateSum

open LaurentPolynomial Equiv

/-- Multiplying a Laurent polynomial with exponents at most `d` by the `m`-th power of the loop
value gives exponents at most `d + 2 m`, and the coefficient of `T ^ (d + 2 m)` is `(-1) ^ m`
times that of `T ^ d`. -/
theorem coeff_loopValue_pow_mul_top (f : ℤ[T;T⁻¹]) (d : ℤ) (hf : ∀ k, d < k → f.coeff k = 0)
    (m : ℕ) :
    (∀ k, d + 2 * (m : ℤ) < k → (loopValue ^ m * f).coeff k = 0) ∧
      (loopValue ^ m * f).coeff (d + 2 * (m : ℤ)) = (-1) ^ m * f.coeff d := by
  induction m with
  | zero => simpa using hf
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih
    constructor
    · intro k hk
      rw [pow_succ', mul_assoc, coeff_loopValue_mul,
        ih1 (k - 2) (by push_cast at hk; linarith), ih1 (k + 2) (by push_cast at hk; linarith)]
      simp
    · rw [pow_succ', mul_assoc, coeff_loopValue_mul]
      have e1 : d + 2 * ((m + 1 : ℕ) : ℤ) - 2 = d + 2 * (m : ℤ) := by push_cast; ring
      rw [e1, ih2, ih1 _ (by push_cast; linarith)]
      ring

/-- **The pairing of pairings is nondegenerate at the loop value of the Kauffman bracket.**  Let
`S` be a set of permutations of a finite set and `X` a family of Laurent polynomials indexed by
the permutations, zero outside the pairings (the involutions without fixed points) in `S`.  If
for every pairing `κ` in `S` the sum of `X ρ * δ ^ c(ρ, κ)` vanishes, where `δ = -T ^ 2 - T ^ (-2)`
and `c(ρ, κ)` is the number of closed curves obtained by drawing `ρ` and `κ` on the two sides of
a line, then `X` vanishes. -/
theorem eq_zero_of_sum_mul_loopValue_pow_eq_zero {E : Type*} [Fintype E] [DecidableEq E]
    (S : Set (Perm E)) (X : Perm E → ℤ[T;T⁻¹])
    (hX : ∀ ρ, X ρ ≠ 0 → ρ ∈ S ∧ (∀ x, ρ (ρ x) = x) ∧ ∀ x, ρ x ≠ x)
    (h : ∀ κ ∈ S, (∀ x, κ (κ x) = x) → (∀ x, κ x ≠ x) →
      ∑ ρ, X ρ * loopValue ^ StateCircles.numCircles (⇑ρ) (⇑κ) = 0) (ρ : Perm E) :
    X ρ = 0 := by
  classical
  by_contra hne
  let top : Perm E → ℤ := fun ρ => if h : X ρ ≠ 0 then (exists_top_coeff h).choose else 0
  have htop : ∀ ρ (h : X ρ ≠ 0), (X ρ).coeff (top ρ) ≠ 0 ∧ ∀ k, top ρ < k → (X ρ).coeff k = 0 := by
    intro ρ h
    have := (exists_top_coeff h).choose_spec
    simpa only [top, dif_pos h] using this
  obtain ⟨ρ₀, hρ₀, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun ρ => X ρ ≠ 0) top
    ⟨ρ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩⟩
  have h0 : X ρ₀ ≠ 0 := (Finset.mem_filter.1 hρ₀).2
  obtain ⟨hS0, i0, f0⟩ := hX ρ₀ h0
  have hg0 := (StateCircles.two_mul_numCircles_eq_iff i0 f0 i0 f0).2 rfl
  have hsum := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff (top ρ₀ +
    2 * (StateCircles.numCircles (⇑ρ₀) (⇑ρ₀) : ℤ))) (h ρ₀ hS0 i0 f0)
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
    AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hsum
  rw [Finset.sum_eq_single ρ₀] at hsum
  · rw [mul_comm, (coeff_loopValue_pow_mul_top _ _ (htop ρ₀ h0).2 _).2] at hsum
    exact (htop ρ₀ h0).1 ((mul_eq_zero.1 hsum).resolve_left (pow_ne_zero _ (by norm_num)))
  · intro ρ' _ hρ'
    by_cases h' : X ρ' = 0
    · simp [h']
    · obtain ⟨-, i', f'⟩ := hX ρ' h'
      have hle := StateCircles.two_mul_numCircles_le i' f' i0 f0
      have hneq : 2 * StateCircles.numCircles (⇑ρ') (⇑ρ₀) ≠ Fintype.card E := fun e =>
        hρ' ((StateCircles.two_mul_numCircles_eq_iff i' f' i0 f0).1 e).symm
      have hlt : StateCircles.numCircles (⇑ρ') (⇑ρ₀) < StateCircles.numCircles (⇑ρ₀) (⇑ρ₀) := by
        omega
      have htl : top ρ' ≤ top ρ₀ := hmax ρ' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)
      rw [mul_comm]
      refine (coeff_loopValue_pow_mul_top _ (top ρ₀)
        (fun k hk => (htop ρ' h').2 k (lt_of_le_of_lt htl hk)) _).1 _ ?_
      have : (StateCircles.numCircles (⇑ρ') (⇑ρ₀) : ℤ) < StateCircles.numCircles (⇑ρ₀) (⇑ρ₀) := by
        exact_mod_cast hlt
      linarith
  · intro hn
    exact absurd (Finset.mem_univ _) hn

end StateSum

namespace TemperleyLiebB

open StateCircles LaurentPolynomial

variable {a b : ℕ}

/-- **Combinations of diagrams are determined by their closures.**  A combination of diagrams
with Laurent polynomial coefficients whose value closed up by every diagram vanishes, at the
loop value of the Kauffman bracket, is zero. -/
theorem eq_zero_of_pairSum_eq_zero (x : Diagram a b →₀ ℤ[T;T⁻¹])
    (h : ∀ κ : Diagram a b, pairSum StateSum.loopValue κ.1 x = 0) : x = 0 := by
  classical
  let ι : Diagram a b → Equiv.Perm (Fin a ⊕ Fin b) := fun d =>
    Function.Involutive.toPerm d.1 d.2.1
  have hι : Function.Injective ι := by
    intro d d' hdd'
    apply Subtype.ext
    funext w
    exact congrArg (fun π : Equiv.Perm (Fin a ⊕ Fin b) => π w) hdd'
  let X : Equiv.Perm (Fin a ⊕ Fin b) → ℤ[T;T⁻¹] := fun ρ =>
    if hρ : IsDiagram ⇑ρ then x ⟨⇑ρ, hρ⟩ else 0
  have hXι : ∀ d : Diagram a b, X (ι d) = x d := fun d => dif_pos d.2
  have key : ∀ ρ, X ρ = 0 := by
    refine StateSum.eq_zero_of_sum_mul_loopValue_pow_eq_zero {ρ | IsDiagram ⇑ρ} X ?_ ?_
    · intro ρ hρ
      have hd : IsDiagram ⇑ρ := by
        by_contra hd
        exact hρ (dif_neg hd)
      exact ⟨hd, hd.1, hd.2.1⟩
    · intro κ hκ _ _
      have h1 := h ⟨⇑κ, hκ⟩
      rw [pairSum_eq_sum] at h1
      rw [← h1]
      symm
      refine Fintype.sum_of_injective ι hι _ _ ?_ ?_
      · intro ρ hρ
        have hd : ¬ IsDiagram ⇑ρ := fun hd => hρ ⟨⟨⇑ρ, hd⟩, Equiv.ext fun _ => rfl⟩
        show X ρ * _ = 0
        rw [show X ρ = 0 from dif_neg hd, zero_mul]
      · intro d
        rw [hXι]
        rfl
  ext d
  rw [← hXι, key]
  rfl

/-- Two combinations of diagrams with Laurent polynomial coefficients that have the same value
closed up by every diagram, at the loop value of the Kauffman bracket, are equal. -/
theorem eq_of_pairSum_eq (x y : Diagram a b →₀ ℤ[T;T⁻¹])
    (h : ∀ κ : Diagram a b, pairSum StateSum.loopValue κ.1 x = pairSum StateSum.loopValue κ.1 y) :
    x = y := by
  refine sub_eq_zero.1 (eq_zero_of_pairSum_eq_zero _ fun κ => ?_)
  rw [map_sub, h κ, sub_self]

section Slides

open Sum

/-- A splice commutes with an injection that intertwines the two pairings. -/
theorem splice_apply_of_injective {W W' : Type*} [DecidableEq W] [DecidableEq W'] {e : W → W'}
    (he : Function.Injective e) {σ : W → W} {σ' : W' → W'} (h : ∀ w, σ' (e w) = e (σ w))
    (y y' w : W) : splice σ' (e y) (e y') (e w) = e (splice σ y y' w) := by
  unfold splice
  simp only [h, he.eq_iff]
  split_ifs <;> rfl

variable {n j : ℕ} (hj : j ≤ n)

/-- The cap at `j`, `j + 1` stacked on a pairing `f`, with the number of loops: the result joins
the top points `j` and `j + 1` of `f`, and a loop is closed when `f` joined them. -/
theorem exists_stack_capAtPartner {m : ℕ} {f : Fin m ⊕ Fin (n + 2) → Fin m ⊕ Fin (n + 2)}
    (hf : IsPairing f ∅) :
    ∃ g : Fin m ⊕ Fin n → Fin m ⊕ Fin n,
      (∀ x, Sum.map id (skipTwo j) (g x) =
        splice f (inr ⟨j, by omega⟩) (inr ⟨j + 1, by omega⟩) (Sum.map id (skipTwo j) x)) ∧
      stack f (capAtPartner j hj) =
        (g, if f (inr ⟨j, by omega⟩) = inr ⟨j + 1, by omega⟩ then 1 else 0) := by
  have hne : (inr ⟨j, by omega⟩ : Fin m ⊕ Fin (n + 2)) ≠ inr ⟨j + 1, by omega⟩ := fun e => by
    have := congrArg Fin.val (inr_injective e)
    simp at this
  have hsp := isPairing_splice hf (Set.notMem_empty _) (Set.notMem_empty _) hne
  choose g hg using exists_sumMap_skipTwo_eq_splice hj hf
  have hgP : IsPairing g ∅ := by
    refine ⟨fun x => sumMap_skipTwo_injective (j := j) ?_, fun x => ?_⟩
    · rw [hg, hg, hsp.1]
    · simp only [Set.mem_empty_iff_false, iff_false]
      intro e
      have h1 := hg x
      rw [e] at h1
      have h2 := (hsp.2 _).1 h1.symm
      simp only [Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at h2
      rcases h2 with h2 | h2
      · exact sumMap_skipTwo_ne_left hj x h2
      · exact sumMap_skipTwo_ne_right hj x h2
  exact ⟨g, hg, stack_capAtPartner_eq hj hf hgP hg⟩

/-- **A cup passes through a family, from its closures.**  Let `x'` and `x` be combinations of
diagrams on `n + 2` and on `n` strands with Laurent polynomial coefficients.  Suppose that for
every diagram `κ''` on `n + 2` strands that joins the bottom points `j` and `j + 1`, and the
diagram `κ₀` on `n` strands obtained from it by removing these two points and joining the top
points `j` and `j + 1` to each other, the value of `x'` closed up by `κ''` is the value of `x`
closed up by `κ₀`, times the loop value when `κ''` joins the top points `j` and `j + 1`.  Then
`x'` above the cup at `j` is the cup above `x`. -/
theorem compose_cupAt_eq_of_pairSum (x' : Diagram (n + 2) (n + 2) →₀ ℤ[T;T⁻¹])
    (x : Diagram n n →₀ ℤ[T;T⁻¹])
    (H : ∀ (κ'' : Diagram (n + 2) (n + 2)) (κ₀ : Diagram n n),
      κ''.1 (inl ⟨j, by omega⟩) = inl ⟨j + 1, by omega⟩ →
      (∀ w, Sum.map (skipTwo j) (skipTwo j) (κ₀.1 w) =
        splice κ''.1 (inr ⟨j, by omega⟩) (inr ⟨j + 1, by omega⟩)
          (Sum.map (skipTwo j) (skipTwo j) w)) →
      pairSum StateSum.loopValue κ''.1 x' =
        StateSum.loopValue ^ (if κ''.1 (inr ⟨j, by omega⟩) = inr ⟨j + 1, by omega⟩ then 1 else 0) *
          pairSum StateSum.loopValue κ₀.1 x) :
    compose StateSum.loopValue (Finsupp.single (Diagram.cupAt j hj) 1) x' =
      compose StateSum.loopValue x (Finsupp.single (Diagram.cupAt j hj) 1) := by
  refine eq_of_pairSum_eq _ _ fun κ => ?_
  have hflip : flipPartner (Diagram.cupAt j hj).1 = capAtPartner j hj :=
    flipPartner_flipPartner _
  rw [pairSum_compose_single_left _ _ _ κ.isPairing,
    pairSum_compose_single_right _ _ _ κ.isPairing, hflip]
  obtain ⟨h1, h2, h3⟩ := capAtPartner_stack_spec hj κ.isPairing
  obtain ⟨g, hg, hstack⟩ := exists_stack_capAtPartner hj κ.isPairing
  have hemb : Function.Injective
      (Sum.map (skipTwo j) id : Fin n ⊕ Fin (n + 2) → Fin (n + 2) ⊕ Fin (n + 2)) :=
    sumMap_skipTwo_id_injective
  have hJ : (stack (capAtPartner j hj) κ.1).1 (inr ⟨j, by omega⟩) = inr ⟨j + 1, by omega⟩ ↔
      κ.1 (inr ⟨j, by omega⟩) = inr ⟨j + 1, by omega⟩ := by
    have e := h2 (inr ⟨j, by omega⟩)
    rw [Sum.map_inr, id] at e
    rw [e]
    exact ⟨fun h => hemb h, fun h => congrArg _ h⟩
  have key := H ((Diagram.capAt j hj).comp κ) (κ.comp (Diagram.capAt j hj)) h1 (fun w => by
    have e1 : ∀ v : Fin n ⊕ Fin n, Sum.map (skipTwo j) (skipTwo j) v =
        Sum.map (skipTwo j) id (Sum.map id (skipTwo j) v) := by
      rintro (v | v) <;> rfl
    have e2 : ((κ.comp (Diagram.capAt j hj)).1 : Fin n ⊕ Fin n → Fin n ⊕ Fin n) = g :=
      congrArg Prod.fst hstack
    rw [e1, e1, e2, hg]
    exact (splice_apply_of_injective hemb h2 (inr ⟨j, by omega⟩) (inr ⟨j + 1, by omega⟩) _).symm)
  have e3 : ((Diagram.capAt j hj).comp κ).1 = (stack (capAtPartner j hj) κ.1).1 := rfl
  have e4 : (κ.comp (Diagram.capAt j hj)).1 = (stack κ.1 (capAtPartner j hj)).1 := rfl
  rw [e3, e4] at key
  rw [h3, pow_zero, one_mul, key]
  have e5 : (stack κ.1 (capAtPartner j hj)).2 =
      if κ.1 (inr ⟨j, by omega⟩) = inr ⟨j + 1, by omega⟩ then 1 else 0 :=
    congrArg Prod.snd hstack
  rw [e5]
  by_cases hc : κ.1 (inr ⟨j, by omega⟩) = inr ⟨j + 1, by omega⟩
  · rw [if_pos hc, if_pos (hJ.2 hc)]
  · rw [if_neg hc, if_neg fun h => hc (hJ.1 h)]

/-- **A cap passes through a family, from its closures.**  Let `x'` and `x` be combinations of
diagrams on `n + 2` and on `n` strands with Laurent polynomial coefficients.  Suppose that for
every diagram `κ''` on `n + 2` strands that joins the top points `j` and `j + 1`, and the
diagram `κ₀` on `n` strands obtained from it by removing these two points and joining the bottom
points `j` and `j + 1` to each other, the value of `x'` closed up by `κ''` is the value of `x`
closed up by `κ₀`, times the loop value when `κ''` joins the bottom points `j` and `j + 1`.
Then the cap at `j` above `x'` is `x` above the cap. -/
theorem compose_capAt_eq_of_pairSum (x' : Diagram (n + 2) (n + 2) →₀ ℤ[T;T⁻¹])
    (x : Diagram n n →₀ ℤ[T;T⁻¹])
    (H : ∀ (κ'' : Diagram (n + 2) (n + 2)) (κ₀ : Diagram n n),
      κ''.1 (inr ⟨j, by omega⟩) = inr ⟨j + 1, by omega⟩ →
      (∀ w, Sum.map (skipTwo j) (skipTwo j) (κ₀.1 w) =
        splice κ''.1 (inl ⟨j, by omega⟩) (inl ⟨j + 1, by omega⟩)
          (Sum.map (skipTwo j) (skipTwo j) w)) →
      pairSum StateSum.loopValue κ''.1 x' =
        StateSum.loopValue ^ (if κ''.1 (inl ⟨j, by omega⟩) = inl ⟨j + 1, by omega⟩ then 1 else 0) *
          pairSum StateSum.loopValue κ₀.1 x) :
    compose StateSum.loopValue x' (Finsupp.single (Diagram.capAt j hj) 1) =
      compose StateSum.loopValue (Finsupp.single (Diagram.capAt j hj) 1) x := by
  have hswap : Function.Injective (Sum.swap : Fin (n + 2) ⊕ Fin (n + 2) → _) :=
    Sum.swap_leftInverse.injective
  have key := compose_cupAt_eq_of_pairSum hj (flipLin x') (flipLin x) (fun κ'' κ₀ hb hrel => by
    have hfl : ∀ w, flipPartner κ''.1 (Sum.swap w) = Sum.swap (κ''.1 w) := by
      intro w
      simp [flipPartner]
    have h := H κ''.flip κ₀.flip
      (by
        show Sum.swap (κ''.1 (Sum.swap (inr ⟨j, by omega⟩))) = inr ⟨j + 1, by omega⟩
        rw [Sum.swap_inr, hb, Sum.swap_inl])
      (fun w => by
        show Sum.map (skipTwo j) (skipTwo j) (Sum.swap (κ₀.1 (Sum.swap w))) =
          splice (flipPartner κ''.1) (inl ⟨j, by omega⟩) (inl ⟨j + 1, by omega⟩)
            (Sum.map (skipTwo j) (skipTwo j) w)
        have e1 : ∀ v : Fin n ⊕ Fin n, Sum.map (skipTwo j) (skipTwo j) (Sum.swap v) =
            Sum.swap (Sum.map (skipTwo j) (skipTwo j) v) := by
          rintro (v | v) <;> rfl
        have e2 := splice_apply_of_injective hswap hfl (inr ⟨j, by omega⟩)
          (inr ⟨j + 1, by omega⟩) (Sum.map (skipTwo j) (skipTwo j) (Sum.swap w))
        rw [Sum.swap_inr, Sum.swap_inr, e1, Sum.swap_swap] at e2
        rw [e2, e1, hrel, e1])
    rw [pairSum_flipLin, pairSum_flipLin]
    have e3 : (κ''.flip.1 (inl ⟨j, by omega⟩) = inl ⟨j + 1, by omega⟩) ↔
        (κ''.1 (inr ⟨j, by omega⟩) = inr ⟨j + 1, by omega⟩) := by
      show Sum.swap (κ''.1 (Sum.swap (inl ⟨j, by omega⟩))) = inl ⟨j + 1, by omega⟩ ↔ _
      rw [Sum.swap_inl]
      constructor
      · intro h'
        have := congrArg Sum.swap h'
        rwa [Sum.swap_swap, Sum.swap_inl] at this
      · intro h'
        rw [h', Sum.swap_inr]
    by_cases hc : κ''.1 (inr ⟨j, by omega⟩) = inr ⟨j + 1, by omega⟩
    · rw [if_pos (e3.2 hc)] at h
      rw [if_pos hc]
      exact h
    · rw [if_neg fun h' => hc (e3.1 h')] at h
      rw [if_neg hc]
      exact h)
  have h2 := congrArg flipLin key
  rw [flipLin_compose, flipLin_compose, flipLin_flipLin, flipLin_flipLin, flipLin_single] at h2
  have e : (Diagram.cupAt j hj).flip = Diagram.capAt j hj := Diagram.flip_flip _
  rw [e] at h2
  exact h2

end Slides

end TemperleyLiebB
