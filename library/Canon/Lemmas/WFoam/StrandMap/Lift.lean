import Canon.WFoam.ArrowAlgebra

/-!
# Linear maps out of the algebra of arrow diagrams on strands

A function on arrow diagrams on `n` strands gives a linear map on the algebra `𝒜ˢʷ(↑ₙ)`
(`WFoamB.ArrowAlgebra.lift`) as soon as it takes the same value on diagrams that differ by a
renumbering of their arrows and vanishes on the signed sums TC, 4T and RI of every diagram
(`WFoamB.ArrowAlgebra.Respects`): a relation read between two diagrams is a relation of their
stack.

## Main results

* `WFoamB.ArrowAlgebra.of_eq_of_rename`, `WFoamB.ArrowAlgebra.mk_formalSum_eq_sumTerms`: the
  relations as equations between classes.
* `WFoamB.ArrowAlgebra.lift`, `WFoamB.ArrowAlgebra.lift_of`: the induced linear map.
* `WFoamB.ArrowAlgebra.hom_ext`, `WFoamB.ArrowAlgebra.induction_of`: linear maps and properties
  are determined on the classes of diagrams.
-/

namespace WFoamB

namespace ArrowAlgebra

variable {K : Type*} [Field K] {n : ℕ} {M : Type*} [AddCommGroup M] [Module K M]

/-- The value of a function of diagrams on a signed list of diagrams. -/
def sumTerms (f : StrandDiagram n → M) (ts : List (ℤ × StrandDiagram n)) : M :=
  (ts.map fun t => (t.1 : K) • f t.2).sum

variable (K) in
/-- The function `f` of arrow diagrams respects renumbering of the arrows, TC, 4T and RI. -/
structure Respects (f : StrandDiagram n → M) : Prop where
  /-- Diagrams that differ by the numbering of their arrows have the same value. -/
  rename : ∀ (D D' : StrandDiagram n) (σ : ℕ → ℕ), D'.1 = ArrowWord.rename σ D.1 → f D = f D'
  /-- The two terms of a TC relation have sum zero. -/
  tc : ∀ (D : StrandDiagram n) (a b : ℕ), a < D.degree → b < D.degree → a ≠ b →
    sumTerms (K := K) f (D.tcTerms a b) = 0
  /-- The four terms of a 4T relation have sum zero. -/
  fourT : ∀ (D : StrandDiagram n) (a b : ℕ), a < D.degree → b < D.degree → a ≠ b →
    sumTerms (K := K) f (D.fourTTerms a b) = 0
  /-- The two terms of an RI relation have sum zero. -/
  ri : ∀ (D : StrandDiagram n) (a : ℕ), a < D.degree → sumTerms (K := K) f (D.riTerms a) = 0

/-- The linear extension of a function of diagrams to formal combinations. -/
noncomputable def extendLin (f : StrandDiagram n → M) :
    MonoidAlgebra K (StrandDiagram n) →ₗ[K] M :=
  Finsupp.linearCombination K f ∘ₗ (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

theorem extendLin_single (f : StrandDiagram n → M) (D : StrandDiagram n) (c : K) :
    extendLin f (MonoidAlgebra.single D c) = c • f D := by
  simp [extendLin, MonoidAlgebra.coeff_single]

/-- A respectful function vanishes on a relation read between two diagrams. -/
theorem Respects.context_rel {f : StrandDiagram n → M} (hf : Respects K f)
    (D₀ E₀ : StrandDiagram n) {r : MonoidAlgebra K (StrandDiagram n)}
    (hr : r ∈ arrowRelations K n) :
    extendLin f (MonoidAlgebra.single D₀ 1 * r * MonoidAlgebra.single E₀ 1) = 0 := by
  have key : ∀ (X : StrandDiagram n) (c : K),
      extendLin f (MonoidAlgebra.single D₀ (1 : K) * MonoidAlgebra.single X c *
        MonoidAlgebra.single E₀ (1 : K)) =
        c • f (StrandDiagram.stack (StrandDiagram.stack D₀ X) E₀) := by
    intro X c
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, mul_one,
      extendLin_single]
    rfl
  have hmem : ∀ (D : StrandDiagram n) (x : ℕ ⊕ ℕ), Sum.elim id id x < D.degree →
      x ∈ ArrowWord.ends D.1 := fun D x h => (ArrowWord.IsValid.mem_ends D.2 x).2 h
  have hlt : ∀ (D : StrandDiagram n) (a : ℕ), a < D.degree → a + D₀.degree <
      (StrandDiagram.stack (StrandDiagram.stack D₀ D) E₀).degree := by
    intro D a h
    rw [StrandDiagram.degree_stack, StrandDiagram.degree_stack]
    omega
  rcases hr with
    (⟨D, D', σ, hσ, rfl⟩ | ⟨D, a, b, ha, hb, hab, rfl | rfl⟩) | ⟨D, a, ha, rfl⟩
  · rw [mul_sub, sub_mul, map_sub, key, key, sub_eq_zero,
      hf.rename _ _ _ (StrandDiagram.stack_rename_stack D₀ D D' E₀ σ hσ)]
  · rw [Finset.mem_range] at ha hb
    have h := hf.tc _ _ _ (hlt D a ha) (hlt D b hb) fun h => hab (Nat.add_right_cancel h)
    have hne : (Sum.inl a : ℕ ⊕ ℕ) ≠ Sum.inl b := fun h => hab (Sum.inl.inj h)
    simp only [formalSum, StrandDiagram.tcTerms, sumTerms, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, mul_add, add_mul, map_add, key] at h ⊢
    rw [StrandDiagram.stack_reattach_stack _ _ _ (hmem D (Sum.inl a) ha) (hmem D (Sum.inl b) hb) hne,
      StrandDiagram.stack_reattach_stack _ _ _ (hmem D (Sum.inl a) ha) (hmem D (Sum.inl b) hb) hne]
    exact h
  · rw [Finset.mem_range] at ha hb
    have h := hf.fourT _ _ _ (hlt D a ha) (hlt D b hb) fun h => hab (Nat.add_right_cancel h)
    have hne : (Sum.inr a : ℕ ⊕ ℕ) ≠ Sum.inl b := Sum.inr_ne_inl
    have hne' : (Sum.inr a : ℕ ⊕ ℕ) ≠ Sum.inr b := fun h => hab (Sum.inr.inj h)
    simp only [formalSum, StrandDiagram.fourTTerms, sumTerms, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, mul_add, add_mul, map_add, key] at h ⊢
    rw [StrandDiagram.stack_reattach_stack _ _ _ (hmem D (Sum.inr a) ha) (hmem D (Sum.inl b) hb) hne,
      StrandDiagram.stack_reattach_stack _ _ _ (hmem D (Sum.inr a) ha) (hmem D (Sum.inl b) hb) hne,
      StrandDiagram.stack_reattach_stack _ _ _ (hmem D (Sum.inr a) ha) (hmem D (Sum.inr b) hb) hne',
      StrandDiagram.stack_reattach_stack _ _ _ (hmem D (Sum.inr a) ha) (hmem D (Sum.inr b) hb) hne']
    exact h
  · rw [Finset.mem_range] at ha
    have h := hf.ri _ _ (hlt D a ha)
    have hne : (Sum.inr a : ℕ ⊕ ℕ) ≠ Sum.inl a := Sum.inr_ne_inl
    simp only [formalSum, StrandDiagram.riTerms, sumTerms, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, mul_add, add_mul, map_add, key] at h ⊢
    rw [StrandDiagram.stack_reattach_stack _ _ _ (hmem D (Sum.inr a) ha) (hmem D (Sum.inl a) ha) hne,
      StrandDiagram.stack_reattach_stack _ _ _ (hmem D (Sum.inr a) ha) (hmem D (Sum.inl a) ha) hne]
    exact h

/-- A respectful function vanishes on the two-sided ideal of the relations. -/
theorem Respects.extendLin_eq_zero {f : StrandDiagram n → M} (hf : Respects K f)
    {z : MonoidAlgebra K (StrandDiagram n)}
    (hz : z ∈ TwoSidedIdeal.span (arrowRelations K n)) : extendLin f z = 0 := by
  let J : TwoSidedIdeal (MonoidAlgebra K (StrandDiagram n)) := TwoSidedIdeal.mk'
    {z | ∀ D₀ E₀ : StrandDiagram n,
      extendLin f (MonoidAlgebra.single D₀ (1 : K) * z * MonoidAlgebra.single E₀ 1) = 0}
    (fun D₀ E₀ => by rw [mul_zero, zero_mul, map_zero])
    (fun {z w} hz hw D₀ E₀ => by rw [mul_add, add_mul, map_add, hz D₀ E₀, hw D₀ E₀, add_zero])
    (fun {z} hz D₀ E₀ => by rw [mul_neg, neg_mul, map_neg, hz D₀ E₀, neg_zero])
    (fun {a z} hz D₀ E₀ => by
      induction a using MonoidAlgebra.induction_linear with
      | zero => rw [zero_mul, mul_zero, zero_mul, map_zero]
      | add a b ha hb => rw [add_mul, mul_add, add_mul, map_add, ha, hb, add_zero]
      | single F c =>
        have h1 : MonoidAlgebra.single D₀ (1 : K) * (MonoidAlgebra.single F c * z) *
            MonoidAlgebra.single E₀ 1 =
            c • (MonoidAlgebra.single (D₀ * F) (1 : K) * z * MonoidAlgebra.single E₀ 1) := by
          rw [← mul_assoc, MonoidAlgebra.single_mul_single, one_mul, ← smul_mul_assoc,
            ← smul_mul_assoc, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [h1, map_smul, hz (D₀ * F) E₀, smul_zero])
    (fun {z a} hz D₀ E₀ => by
      induction a using MonoidAlgebra.induction_linear with
      | zero => rw [mul_zero, mul_zero, zero_mul, map_zero]
      | add a b ha hb => rw [mul_add, mul_add, add_mul, map_add, ha, hb, add_zero]
      | single F c =>
        have h1 : MonoidAlgebra.single D₀ (1 : K) * (z * MonoidAlgebra.single F c) *
            MonoidAlgebra.single E₀ 1 =
            c • (MonoidAlgebra.single D₀ (1 : K) * z * MonoidAlgebra.single (F * E₀) 1) := by
          rw [mul_assoc, mul_assoc, MonoidAlgebra.single_mul_single, mul_one, ← mul_assoc,
            ← mul_smul_comm, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [h1, map_smul, hz D₀ (F * E₀), smul_zero])
  have hle : TwoSidedIdeal.span (arrowRelations K n) ≤ J :=
    TwoSidedIdeal.span_le.2 fun r hr =>
      (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).2 fun D₀ E₀ => hf.context_rel D₀ E₀ hr
  have h2 := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).1 (hle hz) 1 1
  rwa [← MonoidAlgebra.one_def, one_mul, mul_one] at h2

/-- Combinations with the same class differ by an element of the ideal of the relations. -/
theorem sub_mem_span_of_mk_eq {x y : MonoidAlgebra K (StrandDiagram n)}
    (h : mk K n x = mk K n y) : x - y ∈ TwoSidedIdeal.span (arrowRelations K n) :=
  TwoSidedIdeal.mem_asIdeal.1 (Ideal.Quotient.eq.1 h)

/-- A relation is zero in the algebra. -/
theorem mk_eq_zero_of_mem_arrowRelations {r : MonoidAlgebra K (StrandDiagram n)}
    (hr : r ∈ arrowRelations K n) : mk K n r = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (TwoSidedIdeal.mem_asIdeal.2 (TwoSidedIdeal.subset_span hr))

theorem mk_surjective : Function.Surjective (mk K n) :=
  Ideal.Quotient.mk_surjective

/-- The linear map on the algebra of arrow diagrams given by a respectful function of
diagrams. -/
noncomputable def lift (f : StrandDiagram n → M) (hf : Respects K f) :
    ArrowAlgebra K n →ₗ[K] M where
  toFun a := Quotient.liftOn' a (extendLin f) fun x y h =>
    sub_eq_zero.1 (by
      rw [← map_sub]
      exact hf.extendLin_eq_zero (sub_mem_span_of_mk_eq (Quotient.sound' h)))
  map_add' a b := by
    induction a using Quotient.inductionOn' with | _ x => ?_
    induction b using Quotient.inductionOn' with | _ y => ?_
    exact map_add (extendLin f) x y
  map_smul' c a := by
    induction a using Quotient.inductionOn' with | _ x => ?_
    exact map_smul (extendLin f) c x

theorem lift_mk (f : StrandDiagram n → M) (hf : Respects K f)
    (x : MonoidAlgebra K (StrandDiagram n)) : lift f hf (mk K n x) = extendLin f x :=
  rfl

/-- The induced map on the class of a diagram. -/
@[simp] theorem lift_of (f : StrandDiagram n → M) (hf : Respects K f) (D : StrandDiagram n) :
    lift f hf (of K D) = f D := by
  rw [of, lift_mk, extendLin_single, one_smul]

/-- The classes of the diagrams span the algebra. -/
theorem induction_of {P : ArrowAlgebra K n → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hof : ∀ (c : K) D, P (c • of K D))
    (x : ArrowAlgebra K n) : P x := by
  obtain ⟨a, rfl⟩ := mk_surjective x
  induction a using MonoidAlgebra.induction_linear with
  | zero => rwa [map_zero]
  | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb
  | single D c =>
    have h : MonoidAlgebra.single D c = c • MonoidAlgebra.single D (1 : K) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [h, map_smul]
    exact hof c D

/-- Linear maps out of the algebra of arrow diagrams that agree on diagrams are equal. -/
theorem hom_ext {N : Type*} [AddCommMonoid N] [Module K N] {φ ψ : ArrowAlgebra K n →ₗ[K] N}
    (h : ∀ D, φ (of K D) = ψ (of K D)) : φ = ψ := by
  refine LinearMap.ext fun x => ?_
  induction x using induction_of with
  | h0 => rw [map_zero, map_zero]
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hof c D => rw [map_smul, map_smul, h]

/-- Diagrams that differ by a renumbering of the arrows have the same class. -/
theorem of_eq_of_rename' {D D' : StrandDiagram n} (σ : ℕ → ℕ)
    (h : D'.1 = ArrowWord.rename σ D.1) : of K D = of K D' :=
  sub_eq_zero.1 (by
    rw [of, of, ← map_sub]
    exact mk_eq_zero_of_mem_arrowRelations (Or.inl (Or.inl ⟨D, D', σ, h, rfl⟩)))

theorem mk_formalSum_eq_sumTerms (ts : List (ℤ × StrandDiagram n)) :
    mk K n (formalSum K ts) = sumTerms (K := K) (of K) ts := by
  induction ts with
  | nil => simp [formalSum, sumTerms]
  | cons t ts ih =>
    simp only [formalSum, sumTerms, List.map_cons, List.sum_cons] at ih ⊢
    rw [map_add, ih, of, ← map_smul, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- Taking the class respects the relations. -/
theorem respects_of : Respects K (of K : StrandDiagram n → ArrowAlgebra K n) where
  rename _ _ σ h := of_eq_of_rename' σ h
  tc D a b ha hb hab := by
    rw [← mk_formalSum_eq_sumTerms]
    exact mk_eq_zero_of_mem_arrowRelations (Or.inl (Or.inr
      ⟨D, a, b, Finset.mem_range.2 ha, Finset.mem_range.2 hb, hab, Or.inl rfl⟩))
  fourT D a b ha hb hab := by
    rw [← mk_formalSum_eq_sumTerms]
    exact mk_eq_zero_of_mem_arrowRelations (Or.inl (Or.inr
      ⟨D, a, b, Finset.mem_range.2 ha, Finset.mem_range.2 hb, hab, Or.inr rfl⟩))
  ri D a ha := by
    rw [← mk_formalSum_eq_sumTerms]
    exact mk_eq_zero_of_mem_arrowRelations (Or.inr ⟨D, a, Finset.mem_range.2 ha, rfl⟩)

end ArrowAlgebra

end WFoamB
