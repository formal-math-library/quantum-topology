import Canon.Lemmas.Stratified.TriangularTwoModules
import Canon.RepresentationTheory.Stratified.Basic

/-!
# The other standard stratification of the upper triangular `2 × 2` matrices

The algebra `A = TriangularTwo k` is also standardly stratified by the chain of idempotents
`e₁₁, e₂₂`: the ideal of `e₁₁` is the first row, which is the direct sum of two copies of the
projective module `A e₁₁`, and the quotient by it is `k`, on which a matrix acts through its
entry `(2, 2)`. This quotient is projective over `A / J₁ = k` and not over `A`.
-/

universe u

open StandardStratification

namespace TriangularTwo

variable (k : Type u) [Field k]

/-- The ideal of `e₁₁` is the first row: the matrices `[[a, b], [0, 0]]`. -/
theorem mem_chainIdeal_opposite_one_iff (x : TriangularTwo k) :
    x ∈ chainIdeal ![e₁₁ k, e₂₂ k] 1 ↔ x.c = 0 := by
  constructor
  · intro hx
    have hle : TwoSidedIdeal.span {a | ∃ j : Fin 2, (j : ℕ) < 1 ∧ ![e₁₁ k, e₂₂ k] j = a} ≤
        TwoSidedIdeal.ker (sndHom k) := by
      rw [TwoSidedIdeal.span_le]
      rintro _ ⟨j, hj, rfl⟩
      obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.1 hj)
      exact (TwoSidedIdeal.mem_ker _).2 rfl
    exact (TwoSidedIdeal.mem_ker _).1 (hle (TwoSidedIdeal.mem_asIdeal.1 hx))
  · intro hx
    have h : x = e₁₁ k * x := by ext <;> simp [e₁₁, hx]
    rw [h]
    exact TwoSidedIdeal.mem_asIdeal.2 (TwoSidedIdeal.mul_mem_right _ _ _
      (TwoSidedIdeal.subset_span ⟨0, Nat.zero_lt_one, rfl⟩))

/-- The ideal of `e₁₁` and `e₂₂` is the algebra. -/
theorem chainIdeal_opposite_two : chainIdeal ![e₁₁ k, e₂₂ k] 2 = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← e₁₁_add_e₂₂ k]
  exact add_mem
    (TwoSidedIdeal.mem_asIdeal.2 (TwoSidedIdeal.subset_span ⟨0, Nat.zero_lt_two, rfl⟩))
    (TwoSidedIdeal.mem_asIdeal.2 (TwoSidedIdeal.subset_span ⟨1, Nat.one_lt_two, rfl⟩))

/-- The first row is the direct sum of two copies of the first column: `[[a, b], [0, 0]]` goes to
the pair of `a e₁₁` and `b e₁₁`, and a pair `(u, v)` to `u + v e₁₂`. So it is projective. -/
theorem projective_chainIdeal_opposite_one :
    Module.Projective (TriangularTwo k) (chainIdeal ![e₁₁ k, e₂₂ k] 1) := by
  have := projective_colOne k
  let i : chainIdeal ![e₁₁ k, e₂₂ k] 1 →ₗ[TriangularTwo k] colOne k × colOne k :=
    { toFun := fun x => (⟨⟨x.1.a, 0, 0⟩, rfl, rfl⟩, ⟨⟨x.1.b, 0, 0⟩, rfl, rfl⟩)
      map_add' := fun x y => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> ext <;> simp
      map_smul' := fun z x => by
        have hx := (mem_chainIdeal_opposite_one_iff k x.1).1 x.2
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> ext <;> simp [hx] }
  let s : colOne k × colOne k →ₗ[TriangularTwo k] chainIdeal ![e₁₁ k, e₂₂ k] 1 :=
    { toFun := fun p => ⟨p.1.1 + p.2.1 * e₁₂ k,
        (mem_chainIdeal_opposite_one_iff k _).2 (by simp [e₁₂, (mem_colOne.1 p.1.2).2])⟩
      map_add' := fun p q => Subtype.ext (by
        show (p.1.1 + q.1.1) + (p.2.1 + q.2.1) * e₁₂ k =
          p.1.1 + p.2.1 * e₁₂ k + (q.1.1 + q.2.1 * e₁₂ k)
        rw [add_mul]
        abel)
      map_smul' := fun z p => Subtype.ext (by
        show z * p.1.1 + z * p.2.1 * e₁₂ k = z * (p.1.1 + p.2.1 * e₁₂ k)
        rw [mul_add, mul_assoc]) }
  refine Module.Projective.of_split i s (LinearMap.ext fun x => Subtype.ext ?_)
  have hx := (mem_chainIdeal_opposite_one_iff k x.1).1 x.2
  show (⟨x.1.a, 0, 0⟩ : TriangularTwo k) + ⟨x.1.b, 0, 0⟩ * e₁₂ k = x.1
  ext <;> simp [e₁₂, hx]

/-- The ideal of no idempotent is zero. -/
private theorem chainIdeal_zero {A : Type*} [Ring A] {n : ℕ} (e : Fin n → A) :
    chainIdeal e 0 = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hle : TwoSidedIdeal.span {a | ∃ j : Fin n, (j : ℕ) < 0 ∧ e j = a} ≤ ⊥ := by
    rw [TwoSidedIdeal.span_le]
    rintro _ ⟨j, hj, -⟩
    exact absurd hj (Nat.not_lt_zero _)
  exact (Ideal.mem_bot).2 ((TwoSidedIdeal.mem_bot _).1 (hle (TwoSidedIdeal.mem_asIdeal.1 hx)))

/-- Over the quotient of a ring by the zero ideal, the image of a projective left ideal is a
projective module. -/
private theorem projective_map_mk_of_eq_bot {A : Type*} [Ring A] {I : Ideal A} [I.IsTwoSided]
    (hI : I = ⊥) (J : Ideal A) [Module.Projective A J] :
    Module.Projective (A ⧸ I) (J.map (Ideal.Quotient.mk I)) := by
  have hinj : Function.Injective (Ideal.Quotient.mk I) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [Ideal.Quotient.eq_zero_iff_mem, hI] at hx
    exact (Ideal.mem_bot).1 hx
  let e₁ : A ≃+* A ⧸ I :=
    RingEquiv.ofBijective (Ideal.Quotient.mk I) ⟨hinj, Ideal.Quotient.mk_surjective⟩
  have := RingHomInvPair.of_ringEquiv e₁
  have := RingHomInvPair.of_ringEquiv_symm e₁
  let f : J →ₛₗ[(e₁ : A →+* A ⧸ I)] J.map (Ideal.Quotient.mk I) :=
    { toFun := fun x => ⟨Ideal.Quotient.mk I x.1, Ideal.mem_map_of_mem _ x.2⟩
      map_add' := fun x y => Subtype.ext (map_add (Ideal.Quotient.mk I) x.1 y.1)
      map_smul' := fun a x => Subtype.ext (map_mul (Ideal.Quotient.mk I) a x.1) }
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      exact Subtype.ext (hinj (congrArg Subtype.val hxy))
    · rintro ⟨y, hy⟩
      obtain ⟨x, hx, rfl⟩ :=
        (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hy
      exact ⟨⟨x, hx⟩, rfl⟩
  exact Module.Projective.of_equiv (LinearEquiv.ofBijective f hf)

/-- The standard stratification of the upper triangular matrices by `e₁₁`, then `e₂₂`. -/
noncomputable def stratificationOpposite : StandardStratification (TriangularTwo k) where
  length := 2
  idem := ![e₁₁ k, e₂₂ k]
  isIdempotentElem := by
    intro i
    fin_cases i
    · exact isIdempotentElem_e₁₁ k
    · exact isIdempotentElem_e₂₂ k
  chainIdeal_length := chainIdeal_opposite_two k
  projective := by
    intro i
    fin_cases i
    · have := projective_chainIdeal_opposite_one k
      exact projective_map_mk_of_eq_bot (chainIdeal_zero _) (chainIdeal ![e₁₁ k, e₂₂ k] 1)
    · have h : chainIdeal ![e₁₁ k, e₂₂ k] (((1 : Fin 2) : ℕ) + 1) = ⊤ := chainIdeal_opposite_two k
      show Module.Projective (TriangularTwo k ⧸ chainIdeal ![e₁₁ k, e₂₂ k] 1)
        ((chainIdeal ![e₁₁ k, e₂₂ k] (((1 : Fin 2) : ℕ) + 1)).map
          (Ideal.Quotient.mk (chainIdeal ![e₁₁ k, e₂₂ k] 1)))
      rw [h, Ideal.map_top]
      exact Module.Projective.of_equiv' Submodule.topEquiv.symm

theorem stratificationOpposite_length : (stratificationOpposite k).length = 2 := rfl

theorem stratificationOpposite_idem : (stratificationOpposite k).idem = ![e₁₁ k, e₂₂ k] := rfl

end TriangularTwo
