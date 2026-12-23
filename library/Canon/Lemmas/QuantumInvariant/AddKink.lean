/-
The state sum of the quantum invariant on a braid word with a crossing on two new strands.
-/
import Canon.Lemmas.ReshetikhinTuraev.SplitKink
import Canon.Lemmas.QuantumInvariant.StateSum

/-!
# The state sum and a crossing on two new strands

The closure of the word `ReshetikhinTuraev.addKink w b` is the closure of `w` together with an
unknot of framing `±1` that is not linked with it.  The state sum of the quantum invariant is
multiplicative for this operation:
`QuantumInvariant.braidValue_addKink`.
-/

open scoped Kronecker

namespace QuantumInvariant

open QuantumGroup IsLinkValue ReshetikhinTuraev

variable {n : ℕ} {ι : Type*} {K : Type*} [Field K]

/-- The states on `n + 2` slots: a state on the `n` old slots and the states of the two new
slots. -/
def kinkEquiv : (Fin (n + 2) → ι) ≃ (Fin n → ι) × (ι × ι) where
  toFun f := (fun x => f (liftPos x), (f (newPos₀ n), f (newPos₁ n)))
  invFun p := Fin.snoc (α := fun _ => ι) (Fin.snoc (α := fun _ => ι) p.1 p.2.1) p.2.2
  left_inv f := by
    funext y
    rcases eq_liftPos_or y with ⟨x, rfl⟩ | rfl | rfl
    · exact (Fin.snoc_castSucc (α := fun _ => ι) _ _ x.castSucc).trans
        (Fin.snoc_castSucc (α := fun _ => ι) _ _ x)
    · exact (Fin.snoc_castSucc (α := fun _ => ι) _ _ (Fin.last n)).trans
        (Fin.snoc_last (α := fun _ => ι) _ _)
    · exact Fin.snoc_last (α := fun _ => ι) _ _
  right_inv p := by
    refine Prod.ext (funext fun x => ?_) (Prod.ext ?_ ?_)
    · exact (Fin.snoc_castSucc (α := fun _ => ι) _ _ x.castSucc).trans
        (Fin.snoc_castSucc (α := fun _ => ι) _ _ x)
    · exact (Fin.snoc_castSucc (α := fun _ => ι) _ _ (Fin.last n)).trans
        (Fin.snoc_last (α := fun _ => ι) _ _)
    · exact Fin.snoc_last (α := fun _ => ι) _ _

theorem kinkEquiv_apply (f : Fin (n + 2) → ι) :
    kinkEquiv f = (fun x => f (liftPos x), (f (newPos₀ n), f (newPos₁ n))) :=
  rfl

/-- A property holds at all `n + 2` positions exactly when it holds at the old positions and at
the two new ones. -/
theorem forall_fin_add_two (P : Fin (n + 2) → Prop) :
    (∀ y, P y) ↔ (∀ x : Fin n, P (liftPos x)) ∧ P (newPos₀ n) ∧ P (newPos₁ n) := by
  refine ⟨fun h => ⟨fun _ => h _, h _, h _⟩, fun h y => ?_⟩
  rcases eq_liftPos_or y with ⟨x, rfl⟩ | rfl | rfl
  · exact h.1 x
  · exact h.2.1
  · exact h.2.2

/-- The tensor power of a matrix on `n + 2` slots. -/
theorem powOp_add_two (G : Matrix ι ι K) :
    (powOp G : Matrix (Fin (n + 2) → ι) (Fin (n + 2) → ι) K) =
      ((powOp G : Matrix (Fin n → ι) (Fin n → ι) K) ⊗ₖ (G ⊗ₖ G)).submatrix kinkEquiv
        kinkEquiv := by
  ext f g
  simp only [powOp, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    kinkEquiv_apply]
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, mul_assoc]
  rfl

variable [DecidableEq ι]

/-- A letter of the word on the old strands acts on the old slots. -/
theorem siteOp_liftLetter (l : Fin (n - 1) × Bool) (X : Matrix (ι × ι) (ι × ι) K) :
    (siteOp (liftLetter l).1 X : Matrix (Fin (n + 2) → ι) (Fin (n + 2) → ι) K) =
      ((siteOp l.1 X : Matrix (Fin n → ι) (Fin n → ι) K) ⊗ₖ
        (1 : Matrix (ι × ι) (ι × ι) K)).submatrix kinkEquiv kinkEquiv := by
  ext f g
  have hl := l.1.isLt
  simp only [siteOp, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    kinkEquiv_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : ∀ j : Fin n, j.val ≠ l.1.val → j.val ≠ l.1.val.succ →
      f (liftPos j) = g (liftPos j)
  · by_cases h2 : f (newPos₀ n) = g (newPos₀ n) ∧ f (newPos₁ n) = g (newPos₁ n)
    · rw [if_pos ((forall_fin_add_two _).2 ⟨h1, fun _ _ => h2.1, fun _ _ => h2.2⟩), if_pos h1,
        if_pos h2, mul_one]
      rfl
    · rw [if_neg fun h => h2 ⟨h (newPos₀ n)
          (by simp only [liftLetter, newPos₀, Fin.val_castLE]; omega)
          (by simp only [liftLetter, newPos₀, Fin.val_castLE]; omega),
        h (newPos₁ n)
          (by simp only [liftLetter, newPos₁, Fin.val_castLE]; omega)
          (by simp only [liftLetter, newPos₁, Fin.val_castLE]; omega)⟩, if_neg h2, mul_zero]
  · rw [if_neg fun h => h1 fun j => h (liftPos j), if_neg h1, zero_mul]

/-- The new letter acts on the two new slots. -/
theorem siteOp_new (X : Matrix (ι × ι) (ι × ι) K) :
    (siteOp (⟨n, by omega⟩ : Fin (n + 2 - 1)) X :
        Matrix (Fin (n + 2) → ι) (Fin (n + 2) → ι) K) =
      ((1 : Matrix (Fin n → ι) (Fin n → ι) K) ⊗ₖ X).submatrix kinkEquiv kinkEquiv := by
  ext f g
  simp only [siteOp, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    kinkEquiv_apply, Matrix.one_apply]
  by_cases h1 : (fun x : Fin n => f (liftPos x)) = fun x => g (liftPos x)
  · rw [if_pos ((forall_fin_add_two _).2 ⟨fun x _ _ => congrFun h1 x, fun h => absurd rfl h,
      fun _ h => absurd rfl h⟩), if_pos h1, one_mul]
    rfl
  · rw [if_neg fun h => h1 (funext fun x => h (liftPos x)
      (by simp only [liftPos, Fin.val_castLE]; omega)
      (by simp only [liftPos, Fin.val_castLE]; omega)), if_neg h1, zero_mul]

variable [Fintype ι]

/-- The word on the old strands acts on the old slots. -/
theorem wordOp_map_liftLetter (c : Matrix (ι × ι) (ι × ι) K) (w : List (Fin (n - 1) × Bool)) :
    (wordOp c (w.map liftLetter) : Matrix (Fin (n + 2) → ι) (Fin (n + 2) → ι) K) =
      ((wordOp c w : Matrix (Fin n → ι) (Fin n → ι) K) ⊗ₖ
        (1 : Matrix (ι × ι) (ι × ι) K)).submatrix kinkEquiv kinkEquiv := by
  induction w with
  | nil =>
    rw [List.map_nil, wordOp, wordOp, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  | cons l w ih =>
    rw [List.map_cons, wordOp, wordOp, ih]
    have : (liftLetter l).2 = l.2 := rfl
    rw [this, siteOp_liftLetter, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul]

/-- The word with a new crossing acts by the word on the old slots and by the new crossing on
the two new slots. -/
theorem wordOp_addKink (c : Matrix (ι × ι) (ι × ι) K) (w : List (Fin (n - 1) × Bool))
    (b : Bool) :
    (wordOp c (addKink w b) : Matrix (Fin (n + 2) → ι) (Fin (n + 2) → ι) K) =
      ((wordOp c w : Matrix (Fin n → ι) (Fin n → ι) K) ⊗ₖ
        (if b then c else c⁻¹)).submatrix kinkEquiv kinkEquiv := by
  rw [addKink, wordOp, wordOp_map_liftLetter, siteOp_new, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- A product over `n + 2` positions: the old positions and the two new ones. -/
theorem prod_fin_add_two {A : Type*} [CommMonoid A] (F : Fin (n + 2) → A) :
    ∏ y, F y = (∏ x : Fin n, F (liftPos x)) * F (newPos₀ n) * F (newPos₁ n) := by
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  rfl

/-- The weight of a state of the word with a new crossing: the weight of its restriction to the
old slots, and the coefficient of the colour of the first new slot. -/
theorem prod_first_slot_addKink {J : Type*} (w : List (Fin (n - 1) × Bool)) (b : Bool)
    (ω : Component (addKink w b) → J → K) (φ : Fin (n + 2) → J) :
    (∏ j : Fin (n + 2),
        if ∀ i : Fin j.val, Component.mk (addKink w b) (Fin.castLE j.isLt.le i) ≠
            Component.mk (addKink w b) j then
          ω (Component.mk (addKink w b) j) (φ j)
        else 1) =
      (∏ x : Fin n,
        if ∀ i : Fin x.val, Component.mk w (Fin.castLE x.isLt.le i) ≠ Component.mk w x then
          ω (liftComponent w b (Component.mk w x)) (φ (liftPos x))
        else 1) * ω (Component.mk (addKink w b) (newPos₀ n)) (φ (newPos₀ n)) := by
  have h0 : ∀ i : Fin (newPos₀ n).val,
      Component.mk (addKink w b) (Fin.castLE (newPos₀ n).isLt.le i) ≠
        Component.mk (addKink w b) (newPos₀ n) := fun i =>
    liftComponent_ne_mk_newPos₀ w b (Component.mk w i)
  have h1 : ¬ ∀ i : Fin (newPos₁ n).val,
      Component.mk (addKink w b) (Fin.castLE (newPos₁ n).isLt.le i) ≠
        Component.mk (addKink w b) (newPos₁ n) := fun h =>
    h ⟨n, Nat.lt_succ_self n⟩ (mk_addKink_newPos₁ w b).symm
  rw [prod_fin_add_two, if_pos h0, if_neg h1, mul_one]
  congr 1
  refine Finset.prod_congr rfl fun x _ => if_congr ?_ rfl rfl
  refine forall_congr' fun i => not_congr ?_
  exact (liftComponent_injective w b).eq_iff (a := Component.mk w (Fin.castLE x.isLt.le i))
    (b := Component.mk w x)

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (s : Kˣ)
  (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K) (col : ι → I → ℤ)
  (c : Matrix (ι × ι) (ι × ι) K)

/-- The unknot with framing `1` or `-1`, the closure of a one-letter word on two strands, with
the colour `∑ μ, ω μ • V_μ`: the invariant is the trace of `(K_{-2ρ} ⊗ K_{-2ρ}) c` or of
`(K_{-2ρ} ⊗ K_{-2ρ}) c⁻¹` over the tensor square, each basis vector `a ⊗ a'` being weighted
once, by `ω (col a)`. -/
theorem braidValue_two_strands_singleton (b : Bool)
    (ω : Component ([(0, b)] : List (Fin (2 - 1) × Bool)) → (I → ℤ) → K) :
    braidValue C s ρ col c ([(0, b)] : List (Fin (2 - 1) × Bool)) ω =
      ∑ a, ∑ a', ω (Component.mk [(0, b)] 0) (col a) *
        ((ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) ⊗ₖ
            ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) *
          (if b then c else c⁻¹)) (a, a') (a, a') := by
  cases b
  · rw [braidValue_two_strands_singleton_false]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rfl
  · rw [braidValue_two_strands_singleton_true]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rfl

/-- **The state sum and an unlinked unknot of framing `±1`**: the quantum invariant of the
closure of the word with a crossing on two new strands is the product of the invariant of the
closure of the word and of the invariant of the unknot with framing `1` or `-1`, the closure of
the one-letter word on two strands, with the colour of the new component. -/
theorem braidValue_addKink (w : List (Fin (n - 1) × Bool)) (b : Bool)
    (ω : Component (addKink w b) → (I → ℤ) → K) :
    braidValue C s ρ col c (addKink w b) ω =
      braidValue C s ρ col c w (fun k => ω (liftComponent w b k)) *
        braidValue C s ρ col c ([(0, b)] : List (Fin (2 - 1) × Bool))
          (fun _ => ω (Component.mk (addKink w b) (newPos₀ n))) := by
  rw [braidValue_two_strands_singleton, braidValue, braidValue, Finset.sum_mul,
    ← kinkEquiv.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [prod_first_slot_addKink w b ω fun j => col (kinkEquiv.symm (g, (a, a')) j), powOp_add_two,
    wordOp_addKink, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.kroneckerMap_apply]
  have h1 : ∀ x : Fin n, kinkEquiv.symm (g, (a, a')) (liftPos x) = g x := fun x =>
    congrFun (congrArg Prod.fst (kinkEquiv.apply_symm_apply (g, (a, a')))) x
  have h2 : kinkEquiv.symm (g, (a, a')) (newPos₀ n) = a :=
    congrArg (fun p => p.2.1) (kinkEquiv.apply_symm_apply (g, (a, a')))
  simp only [h1, h2]
  ring

end QuantumInvariant
