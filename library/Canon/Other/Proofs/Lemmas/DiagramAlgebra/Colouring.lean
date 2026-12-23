import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PlanarMatching
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Two-colour matrices of planar matchings

The matrix of a planar matching has an entry `1` where a pair of two-colourings of the bottom and
top points is constant on every arc. Stacking multiplies these matrices up to a power of two that
counts the loops, and a matching is determined by its matrix. Identities between stacks, with
their loop counts, therefore reduce to identities between matrices.
-/

namespace Canon.PlanarMatching

open Function Sum Matrix

variable {n m k n' m' : ℕ}

/-- The colouring `a` of the bottom and `b` of the top points is constant on each arc. -/
def IsColouring (D : PlanarMatching n m) (a : Fin n → Bool) (b : Fin m → Bool) : Prop :=
  ∀ x, Sum.elim a b (D.partner x) = Sum.elim a b x

instance (D : PlanarMatching n m) (a : Fin n → Bool) (b : Fin m → Bool) :
    Decidable (D.IsColouring a b) :=
  inferInstanceAs (Decidable (∀ _, _))

/-- The incidence matrix of the colourings of a matching. -/
def colourMatrix (D : PlanarMatching n m) : Matrix (Fin n → Bool) (Fin m → Bool) ℕ :=
  Matrix.of fun a b => if D.IsColouring a b then 1 else 0

theorem colourMatrix_apply (D : PlanarMatching n m) (a : Fin n → Bool) (b : Fin m → Bool) :
    D.colourMatrix a b = if D.IsColouring a b then 1 else 0 :=
  rfl

theorem colourMatrix_mul (D : PlanarMatching n m) (E : PlanarMatching m k) :
    D.colourMatrix * E.colourMatrix = 2 ^ D.loopCount E • (D.comp E).colourMatrix := by
  classical
  ext a e
  rw [mul_apply]
  simp only [colourMatrix_apply, ite_zero_mul_ite_zero, mul_one, Matrix.smul_apply]
  rw [Finset.sum_boole, smul_eq_mul, mul_ite, mul_one, mul_zero, Nat.cast_id]
  let s := stackSetoid D E
  let col : (Fin m → Bool) → Fin n ⊕ (Fin m ⊕ Fin k) → Bool := fun b =>
    Sum.elim a (Sum.elim b e)
  have hcol : ∀ b, (D.IsColouring a b ∧ E.IsColouring b e) ↔
      ∀ u v, s.r u v → col b u = col b v := by
    intro b
    refine ⟨fun h u v huv => ?_, fun h => ⟨fun x => ?_, fun x => ?_⟩⟩
    · refine (Setoid.eqvGen_le (s := Setoid.ker (col b)) ?_) huv
      rintro p _ (rfl | rfl) <;> change col b p = col b _
      · rcases p with i | j | t
        · have := h.1 (inl i)
          change Sum.elim a b (inl i) = col b ((D.partner (inl i)).map id inl)
          cases hp : D.partner (inl i) <;> rw [hp] at this <;> exact this.symm
        · have := h.1 (inr j)
          change Sum.elim a b (inr j) = col b ((D.partner (inr j)).map id inl)
          cases hp : D.partner (inr j) <;> rw [hp] at this <;> exact this.symm
        · rfl
      · rcases p with i | v
        · rfl
        · exact (h.2 v).symm
    · have := h _ _ (stackSetoid_rel_lower D E x)
      rcases x with i | j <;> cases hp : D.partner _ <;> rw [hp] at this <;> exact this.symm
    · exact (h _ _ (stackSetoid_rel_upper D E x)).symm
  have houter : ∀ b x, col b (outer x) = Sum.elim a e x := by
    rintro b (i | t) <;> rfl
  by_cases hc : (D.comp E).IsColouring a e
  · rw [if_pos hc]
    have hwell : ∀ x y, Quotient.mk s (outer x) = Quotient.mk s (outer y) →
        Sum.elim a e x = Sum.elim a e y := by
      intro x y h
      rcases (stackSetoid_outer_iff D E x y).1 (Quotient.exact h) with rfl | rfl
      exacts [rfl, (hc x).symm]
    let P := {c : Quotient s // ∀ x : Fin n ⊕ Fin k, Quotient.mk s (outer x) ≠ c}
    let val : (P → Bool) → Quotient s → Bool := fun g c =>
      if h : ∃ x, Quotient.mk s (outer x) = c then Sum.elim a e h.choose
      else g ⟨c, fun x hx => h ⟨x, hx⟩⟩
    have hval : ∀ g x, val g (Quotient.mk s (outer x)) = Sum.elim a e x := fun g x => by
      have h : ∃ y, Quotient.mk s (outer y) = Quotient.mk s (outer x) := ⟨x, rfl⟩
      rw [show val g (Quotient.mk s (outer x)) = Sum.elim a e h.choose from dif_pos h]
      exact hwell _ _ h.choose_spec
    have hmid : ∀ g u, col (fun j => val g (Quotient.mk s (inr (inl j)))) u =
        val g (Quotient.mk s u) := by
      rintro g (i | j | t)
      exacts [(hval g (inl i)).symm, rfl, (hval g (inr t)).symm]
    let e' : {b // D.IsColouring a b ∧ E.IsColouring b e} ≃ (P → Bool) :=
      { toFun := fun b c => Quotient.lift (col b.1) ((hcol b.1).1 b.2) c.1
        invFun := fun g => ⟨fun j => val g (Quotient.mk s (inr (inl j))), (hcol _).2
          fun u v h => by rw [hmid, hmid, Quotient.sound (s := s) h]⟩
        left_inv := fun b => by
          refine Subtype.ext (funext fun j => ?_)
          let g : P → Bool := fun c => Quotient.lift (col b.1) ((hcol b.1).1 b.2) c.1
          change val g (Quotient.mk s (inr (inl j))) = col b.1 (inr (inl j))
          by_cases h : ∃ x, Quotient.mk s (outer x) = Quotient.mk s (inr (inl j))
          · rw [show val g _ = Sum.elim a e h.choose from dif_pos h, ← houter b.1]
            exact (hcol b.1).1 b.2 _ _ (Quotient.exact h.choose_spec)
          · exact dif_neg h
        right_inv := fun g => by
          funext ⟨c, hc'⟩
          induction c using Quotient.inductionOn with
          | h u =>
            refine (hmid g u).trans ?_
            exact dif_neg fun ⟨x, hx⟩ => hc' x hx }
    rw [← Fintype.card_subtype, Fintype.card_congr e', Fintype.card_fun, Fintype.card_bool,
      loopCount, Nat.card_eq_fintype_card]
  · rw [if_neg hc, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    refine fun b _ h => hc fun x => ?_
    rw [← houter b, ← houter b]
    exact ((hcol b).1 h _ _ ((stackSetoid_outer_iff D E x _).2 (.inr rfl))).symm

theorem colourMatrix_injective :
    Injective (colourMatrix : PlanarMatching n m → Matrix (Fin n → Bool) (Fin m → Bool) ℕ) := by
  intro D E h
  refine PlanarMatching.ext (funext fun x => ?_)
  let c : Fin n ⊕ Fin m → Bool := fun y => decide (y = x ∨ y = D.partner x)
  have hc : D.IsColouring (c ∘ inl) (c ∘ inr) := by
    intro y
    simp only [Sum.elim_comp_inl_inr, c]
    refine decide_eq_decide.2 ⟨?_, ?_⟩ <;> rintro (rfl | h)
    · simp
    · exact .inl (D.partner_involutive.injective h)
    · simp
    · subst h
      simp
  have h' := congrFun (congrFun h (c ∘ inl)) (c ∘ inr)
  rw [colourMatrix_apply, colourMatrix_apply, if_pos hc] at h'
  have hE : E.IsColouring (c ∘ inl) (c ∘ inr) := by
    by_contra hE
    rw [if_neg hE] at h'
    exact one_ne_zero h'
  have := hE x
  simp only [Sum.elim_comp_inl_inr, c] at this
  rcases (decide_eq_decide.1 this).2 (by simp) with h₁ | h₁
  · exact absurd h₁ (E.partner_ne x)
  · exact h₁.symm

/-- Equal matrices up to powers of two come from equal matchings with equal exponents. -/
theorem eq_of_pow_smul_colourMatrix_eq {D E : PlanarMatching n m} {s t : ℕ}
    (h : 2 ^ s • D.colourMatrix = 2 ^ t • E.colourMatrix) : D = E ∧ s = t := by
  have h0 := congrFun (congrFun h fun _ => true) fun _ => true
  have hD : D.IsColouring (fun _ => true) fun _ => true := by
    intro x
    cases x <;> cases D.partner _ <;> rfl
  have hE : E.IsColouring (fun _ => true) fun _ => true := by
    intro x
    cases x <;> cases E.partner _ <;> rfl
  simp only [Matrix.smul_apply, colourMatrix_apply, if_pos hD, if_pos hE, smul_eq_mul, mul_one]
    at h0
  obtain rfl : s = t := Nat.pow_right_injective le_rfl h0
  refine ⟨colourMatrix_injective (Matrix.ext fun a b => ?_), rfl⟩
  have := congrFun (congrFun h a) b
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  exact Nat.eq_of_mul_eq_mul_left (by positivity) this

theorem colourMatrix_id (n : ℕ) : (PlanarMatching.id n).colourMatrix = 1 := by
  ext a b
  rw [colourMatrix_apply, Matrix.one_apply]
  refine if_congr ⟨fun h => funext fun i => (h (inl i)).symm, ?_⟩ rfl rfl
  rintro rfl (i | i) <;> rfl

/-- The colourings of a juxtaposed pair of point sets. -/
def appendEquiv (n n' : ℕ) : (Fin n → Bool) × (Fin n' → Bool) ≃ (Fin (n + n') → Bool) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (Equiv.arrowCongr finSumFinEquiv (Equiv.refl _))

theorem appendEquiv_apply (a : Fin n → Bool) (a' : Fin n' → Bool) (i : Fin n ⊕ Fin n') :
    appendEquiv n n' (a, a') (finSumFinEquiv i) = Sum.elim a a' i := by
  change Sum.elim a a' (finSumFinEquiv.symm (finSumFinEquiv i)) = _
  rw [Equiv.symm_apply_apply]

theorem colourMatrix_tensor (D : PlanarMatching n m) (E : PlanarMatching n' m') :
    (D.tensor E).colourMatrix = Matrix.reindex (appendEquiv n n') (appendEquiv m m')
      (kroneckerMap (· * ·) D.colourMatrix E.colourMatrix) := by
  ext p q
  obtain ⟨⟨a, a'⟩, rfl⟩ := (appendEquiv n n').surjective p
  obtain ⟨⟨b, b'⟩, rfl⟩ := (appendEquiv m m').surjective q
  simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, kroneckerMap_apply,
    colourMatrix_apply, ite_zero_mul_ite_zero, mul_one]
  have hpos : ∀ z, Sum.elim (appendEquiv n n' (a, a')) (appendEquiv m m' (b, b'))
      (tensorEquiv n m n' m' z) = Sum.elim (Sum.elim a b) (Sum.elim a' b') z := by
    rintro ((i | i) | (i | i))
    exacts [appendEquiv_apply a a' (inl i), appendEquiv_apply b b' (inl i),
      appendEquiv_apply a a' (inr i), appendEquiv_apply b b' (inr i)]
  refine if_congr ⟨fun h => ⟨fun x => ?_, fun x => ?_⟩, fun h x => ?_⟩ rfl rfl
  · have := h (tensorEquiv n m n' m' (inl x))
    simpa [tensor, hpos] using this
  · have := h (tensorEquiv n m n' m' (inr x))
    simpa [tensor, hpos] using this
  · obtain ⟨z, rfl⟩ := (tensorEquiv n m n' m').surjective x
    rcases z with z | z
    · simpa [tensor, hpos] using h.1 z
    · simpa [tensor, hpos] using h.2 z

end Canon.PlanarMatching
