/-
A module of quantum `sl₂` with two colours, its braiding, and state sums of links of two
components with different colours.
-/
import Canon.Lemmas.QuantumInvariant.HopfValue
import Canon.QuantumInvariant.LinkValue

/-!
# Two colours

The sum `V₁ ⊕ V₀` of the module of dimension `2` and the trivial module of quantum `sl₂` (the
Cartan datum `A₁`, `v = s ^ 2`), in matrix form, for values of the quantum invariant of links
whose components carry different colours.

* `QuantumInvariant.sumCharacter ρ χ`: the direct sum of a matrix module of dimension `2` and a
  character, as matrices of size `3`.
* `QuantumInvariant.twoColourRep s hs`: the module `V₁ ⊕ V₀`; it is a sum of highest weight
  modules with the colours `1`, `1`, `0` (`QuantumInvariant.isHighestWeightSum_twoColourRep`).
* `QuantumGroup.braiding_twoColourRep_singleton`: its braiding along the longest word `[0]`.
* `Braid.isFramedClosure_kink_three`: the closed braid of a word of one letter on three strands,
  with the framings `±1`, `0`, is the framed closure of the word.
* `QuantumInvariant.braidValue_three_strands_kink`: the state sum of that word is the product of
  the state sums of the two components.
* `QuantumInvariant.braidValue_twoColourRep_kink_three` and `braidValue_twoColourRep_sq`: the
  state sums of the words `σ₀` on three strands and `σ₀ σ₀` on two strands for `V₁ ⊕ V₀`, for
  arbitrary colours of the two components.
* `QuantumInvariant.isLinkValue_kink_three_twoColourRep`: the first of these state sums is a
  value of the quantum invariant of the closed braid, with the framings `1`, `0`.
-/

open scoped Manifold

namespace Braid


/-- The slots `0` and `2` are base slots of the two components of the closure of a word of one
letter in the first two slots of three strands. -/
theorem existsUnique_sameCycle_kink_three (b : Bool) (k : Fin 3) :
    ∃! c : Fin 2, (strandPerm ([(0, b)] : List (Fin (3 - 1) × Bool))).SameCycle
      ((![0, 2] : Fin 2 → Fin 3) c) k := by
  revert b k
  unfold ExistsUnique
  decide

/-- In the closure of a word of one letter in the first two slots of three strands, the slots
`0` and `1` lie on one component and the slot `2` on another. -/
theorem component_mk_kink_three (b : Bool) :
    ReshetikhinTuraev.Component.mk ([(0, b)] : List (Fin (3 - 1) × Bool)) 1 =
        ReshetikhinTuraev.Component.mk _ 0 ∧
      ReshetikhinTuraev.Component.mk ([(0, b)] : List (Fin (3 - 1) × Bool)) 2 ≠
        ReshetikhinTuraev.Component.mk _ 0 ∧
      ReshetikhinTuraev.Component.mk ([(0, b)] : List (Fin (3 - 1) × Bool)) 2 ≠
        ReshetikhinTuraev.Component.mk _ 1 := by
  revert b
  decide

/-- The framings of the two components of the closure of a word of one letter in the first two
slots of three strands: `1` or `-1`, the sign of the crossing, for the component of the slots
`0`, `1`, and `0` for the component of the slot `2`. -/
theorem linkingMatrix_kink_three (b : Bool) :
    ReshetikhinTuraev.linkingMatrix ([(0, b)] : List (Fin (3 - 1) × Bool))
        (ReshetikhinTuraev.Component.mk _ 0) (ReshetikhinTuraev.Component.mk _ 0) =
        (if b then 1 else -1) ∧
      ReshetikhinTuraev.linkingMatrix ([(0, b)] : List (Fin (3 - 1) × Bool))
        (ReshetikhinTuraev.Component.mk _ 2) (ReshetikhinTuraev.Component.mk _ 2) = 0 := by
  revert b
  decide

/-- The closed braid of the word `σ₀` (or `σ₀⁻¹`) on three strands, whose components start in
the slots `0` and `2`, seen in the 3-sphere with the framings `1` (or `-1`) and `0`, is the
framed closure of the word.  Its first component passes through the slots `0` and `1` and
crosses itself once; the second is the strand of the slot `2`, which meets no crossing: an
unknot with one kink and an unknot, unlinked. -/
theorem isFramedClosure_kink_three (b : Bool)
    (hf : ∀ k : Fin 3, ∃! c : Fin 2,
      (strandPerm ([(0, b)] : List (Fin (3 - 1) × Bool))).SameCycle
        ((![0, 2] : Fin 2 → Fin 3) c) k) :
    IsFramedClosure ([(0, b)] : List (Fin (3 - 1) × Bool))
      (⟨(ClosedBraid.closedBraid _ ![0, 2] hf).toSphere, ![if b then 1 else -1, 0]⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      (fun c => ReshetikhinTuraev.Component.mk _ ((![0, 2] : Fin 2 → Fin 3) c)) := by
  refine ⟨![0, 2], ClosedBraid.closedBraid _ _ hf,
    ClosedBraid.isClosedBraidFrom_closedBraid _ _ hf, Knot.Link.IsotopicB.refl _, fun c => rfl,
    fun c => ?_⟩
  fin_cases c
  · exact (linkingMatrix_kink_three b).1.symm
  · exact (linkingMatrix_kink_three b).2.symm

end Braid

namespace QuantumInvariant

open QuantumGroup CartanDatum IsLinkValue

section SumCharacter

variable {K : Type*} [Field K] {A : Type*} [Semiring A] [Algebra K A]

/-- The block diagonal matrix of size `3` with a block `X` of size `2` and the entry `y`. -/
def blockTwoOne (X : Matrix (Fin 2) (Fin 2) K) (y : K) : Matrix (Fin 3) (Fin 3) K :=
  !![X 0 0, X 0 1, 0; X 1 0, X 1 1, 0; 0, 0, y]

/-- Block diagonal matrices multiply blockwise. -/
theorem blockTwoOne_mul (X X' : Matrix (Fin 2) (Fin 2) K) (y y' : K) :
    blockTwoOne (X * X') (y * y') = blockTwoOne X y * blockTwoOne X' y' := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockTwoOne, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]

/-- Block diagonal matrices add blockwise. -/
theorem blockTwoOne_add (X X' : Matrix (Fin 2) (Fin 2) K) (y y' : K) :
    blockTwoOne (X + X') (y + y') = blockTwoOne X y + blockTwoOne X' y' := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockTwoOne]

/-- The block diagonal matrix of the identity and `1` is the identity. -/
theorem blockTwoOne_one : blockTwoOne (1 : Matrix (Fin 2) (Fin 2) K) 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockTwoOne]

/-- The block diagonal matrix of zero and `0` is zero. -/
theorem blockTwoOne_zero : blockTwoOne (0 : Matrix (Fin 2) (Fin 2) K) 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockTwoOne]

/-- The direct sum of a matrix module of dimension `2` of an algebra and a character of the
algebra, as matrices of size `3`: the module acts on the first two basis vectors and the
character on the third. -/
def sumCharacter (ρ : A →ₐ[K] Matrix (Fin 2) (Fin 2) K) (χ : A →ₐ[K] K) :
    A →ₐ[K] Matrix (Fin 3) (Fin 3) K where
  toFun u := blockTwoOne (ρ u) (χ u)
  map_one' := by rw [map_one, map_one, blockTwoOne_one]
  map_mul' x y := by rw [map_mul, map_mul, blockTwoOne_mul]
  map_zero' := by rw [map_zero, map_zero, blockTwoOne_zero]
  map_add' x y := by rw [map_add, map_add, blockTwoOne_add]
  commutes' r := by
    rw [AlgHom.commutes, AlgHom.commutes]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blockTwoOne, Matrix.algebraMap_matrix_apply]

/-- The matrix of an element in the direct sum of a module of dimension `2` and a character. -/
theorem sumCharacter_apply (ρ : A →ₐ[K] Matrix (Fin 2) (Fin 2) K) (χ : A →ₐ[K] K) (u : A) :
    sumCharacter ρ χ u = blockTwoOne (ρ u) (χ u) :=
  rfl

end SumCharacter

section TwoColour

variable {K : Type*} [Field K] (s : Kˣ) (hs : (s : K) ^ 4 ≠ 1)

/-- The sum `V₁ ⊕ V₀` of the module of dimension `2` and the trivial module of quantum `sl₂`,
in the basis `e_0`, `e_1` of `V₁` (`e_0` the highest weight vector) followed by the basis vector
`e_2` of `V₀`. -/
noncomputable def twoColourRep :
    Uq K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[K]
      Matrix (Fin 3) (Fin 3) K :=
  sumCharacter (weylRep s 1 hs)
    (Uq.trivialHom (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)))

/-- The colours of the basis vectors of `V₁ ⊕ V₀`: the highest weight `1` for `e_0`, `e_1` and
the highest weight `0` for `e_2`. -/
def twoColour (a : Fin 3) : Fin 1 → ℤ := fun _ => if a = 2 then 0 else 1

/-- On `V₁ ⊕ V₀`, `E e_1 = e_0` and `E` kills `e_0` and `e_2`. -/
theorem twoColourRep_E (i : Fin 1) :
    twoColourRep s hs (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) i) =
      !![0, 1, 0; 0, 0, 0; 0, 0, 0] := by
  rw [twoColourRep, sumCharacter_apply, weylRep_one_E, Uq.trivialHom_E]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [blockTwoOne]

/-- On `V₁ ⊕ V₀`, `F e_0 = e_1` and `F` kills `e_1` and `e_2`. -/
theorem twoColourRep_F (i : Fin 1) :
    twoColourRep s hs (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) i) =
      !![0, 0, 0; 1, 0, 0; 0, 0, 0] := by
  rw [twoColourRep, sumCharacter_apply, weylRep_one_F, Uq.trivialHom_F]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [blockTwoOne]

/-- On `V₁ ⊕ V₀`, `K_μ e_0 = v ^ (μ 0) e_0`, `K_μ e_1 = v ^ (-μ 0) e_1` and `K_μ e_2 = e_2`,
with `v = s ^ 2`. -/
theorem twoColourRep_K (μ : Fin 1 →₀ ℤ) :
    twoColourRep s hs (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) μ) =
      !![((s ^ (2 * μ 0) : Kˣ) : K), 0, 0; 0, ((s ^ (-(2 * μ 0)) : Kˣ) : K), 0; 0, 0, 1] := by
  rw [twoColourRep, sumCharacter_apply, weylRep_one_K, Uq.trivialHom_K]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [blockTwoOne]

/-- The module `V₁ ⊕ V₀` of quantum `sl₂` is a sum of highest weight modules with the colours
`1` (on `e_0`, `e_1`) and `0` (on `e_2`). -/
theorem isHighestWeightSum_twoColourRep :
    IsLinkValue.IsHighestWeightSum (typeA 1) s (twoColourRep s hs) twoColour := by
  have hE := twoColourRep_E s hs 0
  have hF := twoColourRep_F s hs 0
  refine ⟨fun u a b h => ?_, fun a => ?_⟩
  · rw [twoColourRep, sumCharacter_apply]
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | simp [blockTwoOne]
  · by_cases ha : a = 2
    · subst ha
      refine ⟨⟨![0, 0, 1], ?_, fun b hb => ?_, ?_, ?_⟩, ?_⟩
      · exact fun h => one_ne_zero (congrFun h 2)
      · fin_cases b <;> first | exact absurd rfl hb | simp
      · intro i
        have hd : ((typeA 1).d i : ℤ) = 1 := rfl
        rw [twoColourRep_K, index_typeA_one, hd, Subsingleton.elim i 0]
        funext b
        fin_cases b <;> simp [twoColour, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · intro i
        rw [Subsingleton.elim i 0, hE]
        funext b
        fin_cases b <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · intro y hy hy' t ht
        have hy0 : y 0 = 0 := hy' 0 (by decide)
        have hy1 : y 1 = 0 := hy' 1 (by decide)
        have ht0 : t 0 = 0 := ht 0 (by decide)
        have ht1 : t 1 = 0 := ht 1 (by decide)
        have hy2 : y 2 ≠ 0 := fun h =>
          hy (funext fun b => by fin_cases b <;> simp [hy0, hy1, h])
        refine ⟨algebraMap K _ (t 2 / y 2), ?_⟩
        rw [AlgHom.commutes, Matrix.algebraMap_eq_diagonal]
        funext b
        fin_cases b <;>
          simp [Matrix.mulVec, dotProduct, Matrix.diagonal, hy0, hy1, ht0, ht1,
            div_mul_cancel₀ _ hy2]
    · have hcol : twoColour a = fun _ => 1 := by
        funext j
        simp [twoColour, ha]
      have hblock : ∀ z : Fin 3 → K, (∀ b, twoColour b ≠ twoColour a → z b = 0) → z 2 = 0 :=
        fun z hz => hz 2 (by rw [hcol]; exact fun h => by simpa [twoColour] using congrFun h 0)
      refine ⟨⟨![1, 0, 0], ?_, fun b hb => ?_, ?_, ?_⟩, ?_⟩
      · exact fun h => one_ne_zero (congrFun h 0)
      · rw [hcol] at hb
        fin_cases b <;> first | exact absurd rfl hb | simp
      · intro i
        have hd : ((typeA 1).d i : ℤ) = 1 := rfl
        rw [twoColourRep_K, index_typeA_one, hd, Subsingleton.elim i 0, hcol]
        funext b
        fin_cases b <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · intro i
        rw [Subsingleton.elim i 0, hE]
        funext b
        fin_cases b <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · intro y hy hy' t ht
        have hy2 : y 2 = 0 := hblock y hy'
        have ht2 : t 2 = 0 := hblock t ht
        by_cases h1 : y 1 = 0
        · have h0 : y 0 ≠ 0 := fun h =>
            hy (funext fun b => by fin_cases b <;> simp [h, h1, hy2])
          refine ⟨algebraMap K _ (t 0 / y 0) +
            (t 1 / y 0) • Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0, ?_⟩
          rw [map_add, map_smul, AlgHom.commutes, hF, Matrix.algebraMap_eq_diagonal]
          funext b
          fin_cases b <;>
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.diagonal, h1, hy2, ht2,
              div_mul_cancel₀ _ h0]
        · refine ⟨(t 0 / y 1) •
              Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 +
            (t 1 / y 1) • (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0 *
              Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0), ?_⟩
          rw [map_add, map_smul, map_smul, map_mul, hF, hE]
          funext b
          fin_cases b <;>
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hy2, ht2,
              div_mul_cancel₀ _ h1]

end TwoColour

section ThreeStrands

/-- The states on three strands, functions from the slots to the basis, as triples. -/
def tripleEquiv (ι : Type*) : ι × ι × ι ≃ (Fin 3 → ι) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun f := (f 0, f 1, f 2)
  left_inv p := rfl
  right_inv f := by
    funext i
    fin_cases i <;> rfl

/-- The state of a triple. -/
@[simp]
theorem tripleEquiv_apply {ι : Type*} (p : ι × ι × ι) :
    tripleEquiv ι p = ![p.1, p.2.1, p.2.2] :=
  rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (s : Kˣ)
  (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K) (col : ι → I → ℤ)

/-- The state sum of a word of one letter in the first two slots of three strands, whose closure
has the component of the slots `0`, `1` and the component of the slot `2`: the product of the
state sum of the letter on two strands, the first basis vector being weighted by the coefficient
of its colour for the first component, and of the trace of `K_{-2ρ}` weighted by the
coefficients of the colours for the second component. -/
theorem braidValue_three_strands_kink (c : Matrix (ι × ι) (ι × ι) K) (b : Bool)
    (ω : ReshetikhinTuraev.Component ([(0, b)] : List (Fin (3 - 1) × Bool)) → (I → ℤ) → K) :
    braidValue C s ρ col c ([(0, b)] : List (Fin (3 - 1) × Bool)) ω =
      (∑ a, ∑ a₁, ω (ReshetikhinTuraev.Component.mk _ 0) (col a) *
        ∑ a', ∑ a₁', ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) a a' *
          ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) a₁ a₁' *
            (if b then c else c⁻¹) (a', a₁') (a, a₁)) *
        ∑ d, ω (ReshetikhinTuraev.Component.mk _ 2) (col d) *
          ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) d d := by
  obtain ⟨h10, h20, h21⟩ := Braid.component_mk_kink_three b
  rw [braidValue, ← (tripleEquiv ι).sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fin.prod_univ_three, Matrix.mul_apply, ← (tripleEquiv ι).sum_comp]
  rw [if_pos fun i => i.elim0, if_neg fun h => h ⟨0, Nat.one_pos⟩ h10.symm, if_pos fun i => by
    have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; simp at this; omega
    rcases hi with hi | hi
    · have : Fin.castLE (2 : Fin 3).isLt.le i = 0 := Fin.ext (by simp [hi])
      rw [this]
      exact fun h => h20 h.symm
    · have : Fin.castLE (2 : Fin 3).isLt.le i = 1 := Fin.ext (by simp [hi])
      rw [this]
      exact fun h => h21 h.symm]
  have hpow : ∀ (G : Matrix ι ι K) (p q : ι × ι × ι), powOp G (tripleEquiv ι p) (tripleEquiv ι q) =
      G p.1 q.1 * G p.2.1 q.2.1 * G p.2.2 q.2.2 := by
    intro G p q
    simp [powOp, Fin.prod_univ_three]
  have hword : ∀ p q : ι × ι × ι, wordOp c ([(0, b)] : List (Fin (3 - 1) × Bool))
      (tripleEquiv ι p) (tripleEquiv ι q) =
      if p.2.2 = q.2.2 then (if b then c else c⁻¹) (p.1, p.2.1) (q.1, q.2.1) else 0 := by
    intro p q
    have hcond : (∀ j : Fin 3, j.val ≠ (0 : Fin (3 - 1)).val → j.val ≠ (0 : Fin (3 - 1)).val.succ →
        tripleEquiv ι p j = tripleEquiv ι q j) ↔ p.2.2 = q.2.2 := by
      constructor
      · intro h
        exact h 2 (by decide) (by decide)
      · intro h j h0 h1
        fin_cases j
        · exact absurd rfl h0
        · exact absurd rfl h1
        · exact h
    simp only [wordOp, Matrix.one_mul, siteOp, Matrix.of_apply]
    by_cases h : p.2.2 = q.2.2
    · rw [if_pos (hcond.2 h), if_pos h]
      rfl
    · rw [if_neg (fun h' => h (hcond.1 h')), if_neg h]
  simp only [hpow, hword, Fintype.sum_prod_type]
  have hsum : ∀ a' a₁' : ι, (∑ d' : ι,
      ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) a a' *
          ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) a₁ a₁' *
          ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) d d' *
        if d' = d then (if b then c else c⁻¹) (a', a₁') (a, a₁) else 0) =
      ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) a a' *
          ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) a₁ a₁' *
          ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) d d *
        (if b then c else c⁻¹) (a', a₁') (a, a₁) := by
    intro a' a₁'
    rw [Finset.sum_eq_single d]
    · rw [if_pos rfl]
    · intro d' _ hd'
      rw [if_neg hd', mul_zero]
    · intro h
      exact absurd (Finset.mem_univ d) h
  simp only [hsum, tripleEquiv_apply, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun a₁' _ => ?_
  ring

end ThreeStrands

end QuantumInvariant

namespace QuantumGroup

section TwoColourBraiding

open CartanDatum QuantumInvariant

open scoped Kronecker TensorProduct

variable {K : Type*} [Field K] (s : Kˣ) (hs : (s : K) ^ 4 ≠ 1)

/-- The weights of the basis vectors of the module `V₁ ⊕ V₀` of quantum `sl₂`: `e_0` has the
weight `1`, `e_1` the weight `-1` and `e_2` the weight `0`. -/
def twoColourBasisWeight (a : Fin 3) : Fin 1 → ℤ := fun _ => ![1, -1, 0] a

/-- The basis vectors of `V₁ ⊕ V₀` have different weights. -/
theorem twoColourBasisWeight_injective : Function.Injective twoColourBasisWeight := by
  intro a b h
  have h0 := congrFun h 0
  fin_cases a <;> fin_cases b <;> simp [twoColourBasisWeight] at h0 ⊢

/-- In the module `V₁ ⊕ V₀` the basis vector `e_a` has the weight `twoColourBasisWeight a`. -/
theorem isWeightVector_single_twoColourRep (a : Fin 3) :
    IsWeightVector (typeA 1) s (twoColourRep s hs) (twoColourBasisWeight a) (Pi.single a 1) := by
  intro i
  have hd : (typeA 1).d i = 1 := rfl
  have hi : (Finsupp.single i (1 : ℤ)) 0 = 1 := by
    rw [Subsingleton.elim i 0, Finsupp.single_eq_same]
  rw [twoColourRep_K, index_typeA_one, hd, hi]
  fin_cases a <;>
  · funext b
    fin_cases b <;>
      simp [twoColourBasisWeight, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The diagonal factor of the R-matrix of the module `V₁ ⊕ V₀` of quantum `sl₂`: the sum over
the pairs of basis vectors `e_a ⊗ e_b` of `s` to the product of their weights times the
projection onto `e_a ⊗ e_b`. -/
theorem finsum_weightProj_tmul_twoColourRep
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) :
    (∑ᶠ x : (Fin 1 → ℤ) × (Fin 1 → ℤ), ((s ^ (typeA 1).scaledWeightForm x.1 x.2 : Kˣ) : K) •
      (weightProj (typeA 1) s (twoColourRep s hs) x.1 ⊗ₜ[K]
        weightProj (typeA 1) s (twoColourRep s hs) x.2)) =
    ∑ p : Fin 3 × Fin 3,
      ((s ^ ((twoColourBasisWeight p.1 0) * (twoColourBasisWeight p.2 0)) : Kˣ) : K) •
        ((Matrix.diagonal fun a => if a = p.1 then (1 : K) else 0) ⊗ₜ[K]
          (Matrix.diagonal fun a => if a = p.2 then (1 : K) else 0)) := by
  classical
  have hP := weightProj_eq_diagonal hq (isWeightVector_single_twoColourRep s hs)
  have hform : ∀ x y : Fin 1 → ℤ, (typeA 1).scaledWeightForm x y = x 0 * y 0 := by
    intro x y
    have hc : (typeA 1).cartan = !![2] := by decide
    have hd : ∀ i, (typeA 1).d i = 1 := fun _ => rfl
    simp [scaledWeightForm, hc, hd, Matrix.adjugate_fin_one, dotProduct, Matrix.mulVec]
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image
    fun p : Fin 3 × Fin 3 => (twoColourBasisWeight p.1, twoColourBasisWeight p.2))]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [hform, hP, hP]
      congr 3
      · funext a
        simp [twoColourBasisWeight_injective.eq_iff]
      · funext a
        simp [twoColourBasisWeight_injective.eq_iff]
    · intro p _ q _ h
      have h1 := twoColourBasisWeight_injective (congrArg Prod.fst h)
      have h2 := twoColourBasisWeight_injective (congrArg Prod.snd h)
      exact Prod.ext h1 h2
  · intro x hx
    rw [Function.mem_support] at hx
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    by_contra hmem
    apply hx
    have hzero : ∀ μ : Fin 1 → ℤ, (∀ a, twoColourBasisWeight a ≠ μ) →
        weightProj (typeA 1) s (twoColourRep s hs) μ = 0 := by
      intro μ hμ
      rw [hP]
      ext a b
      simp [Matrix.diagonal_apply, hμ a]
    have : weightProj (typeA 1) s (twoColourRep s hs) x.1 = 0 ∨
        weightProj (typeA 1) s (twoColourRep s hs) x.2 = 0 := by
      by_contra hne
      rw [not_or] at hne
      apply hmem
      have h1 : ∃ a, twoColourBasisWeight a = x.1 := by
        by_contra h
        exact hne.1 (hzero _ fun a ha => h ⟨a, ha⟩)
      have h2 : ∃ a, twoColourBasisWeight a = x.2 := by
        by_contra h
        exact hne.2 (hzero _ fun a ha => h ⟨a, ha⟩)
      obtain ⟨a, ha⟩ := h1
      obtain ⟨b, hb⟩ := h2
      exact ⟨(a, b), Prod.ext ha hb⟩
    rcases this with h | h
    · rw [h, TensorProduct.zero_tmul, smul_zero]
    · rw [h, TensorProduct.tmul_zero, smul_zero]

/-- The second factor of the R-matrix of the module `V₁ ⊕ V₀` of quantum `sl₂` along the word
of one letter: `1 + (v - v⁻¹) E ⊗ F`, the divided powers of order at least `2` being zero. -/
theorem finsum_dividedPower_tmul_twoColourRep :
    (∑ᶠ t : ℕ, (((((s ^ (typeA 1).index) ^ (typeA 1).d 0) ^ (t * (t + 1) / 2) : Kˣ) : K) *
          (1 - ((((s ^ (typeA 1).index) ^ (typeA 1).d 0) ^ (-2 : ℤ) : Kˣ) : K)) ^ t *
            qFactorial ((s ^ (typeA 1).index) ^ (typeA 1).d 0) t) •
        (twoColourRep s hs (dividedPowerB ((s ^ (typeA 1).index) ^ (typeA 1).d 0)
            (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) t) ⊗ₜ[K]
          twoColourRep s hs (dividedPowerB ((s ^ (typeA 1).index) ^ (typeA 1).d 0)
            (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) t))) =
      1 + (((s ^ (2 : ℤ) : Kˣ) : K) - ((s ^ (-2 : ℤ) : Kˣ) : K)) •
        ((!![0, 1, 0; 0, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) K) ⊗ₜ[K]
          (!![0, 0, 0; 1, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) K)) := by
  have hE := twoColourRep_E s hs 0
  have hF := twoColourRep_F s hs 0
  have hzero : ∀ (t : ℕ) (v : Kˣ), 2 ≤ t → twoColourRep s hs (dividedPowerB v
      (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) t) = 0 := by
    intro t v ht
    unfold dividedPowerB
    rw [map_smul, map_pow, hE]
    have h2 : (!![0, 1, 0; 0, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) K) ^ 2 = 0 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_three]
    rw [pow_eq_zero_of_le ht h2, smul_zero]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    have hv : (s ^ (typeA 1).index) ^ (typeA 1).d 0 = s ^ 2 := typeA_one_param s
    rw [hv]
    simp only [dividedPower_zero, dividedPower_one, map_one, hE, hF]
    have h0 : (0 * (0 + 1) / 2 : ℕ) = 0 := by norm_num
    have h1 : (1 * (1 + 1) / 2 : ℕ) = 1 := by norm_num
    have hf1 : qFactorial (s ^ 2 : Kˣ) 1 = (1 : K) := by simp [qFactorial, qInt_one]
    rw [h0, h1, qFactorial_zero, hf1, pow_zero, pow_zero, pow_one, pow_one, mul_one, mul_one,
      mul_one, Units.val_one, one_smul, Algebra.TensorProduct.one_def]
    congr 2
    have hs0 : (s : K) ≠ 0 := s.ne_zero
    have e1 : (((s ^ 2) ^ (-2 : ℤ) : Kˣ) : K) = ((s : K) ^ 4)⁻¹ := by
      rw [← zpow_natCast s 2, ← zpow_mul]
      norm_num [zpow_neg]
    have e2 : ((s ^ (-2 : ℤ) : Kˣ) : K) = ((s : K) ^ 2)⁻¹ := by
      norm_num [zpow_neg]
    have e3 : ((s ^ (2 : ℤ) : Kˣ) : K) = (s : K) ^ 2 := by norm_num
    rw [e1, e2, e3]
    push_cast
    field_simp
  · intro t ht
    rw [Function.mem_support] at ht
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h
    apply ht
    rw [hzero t _ (by omega), TensorProduct.zero_tmul, smul_zero]

/-- A sum of multiples of the projections onto the basis vectors `e_a ⊗ e_b` of a tensor square
is a diagonal matrix. -/
theorem sum_smul_kronecker_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (χ : ι × ι → K) :
    (∑ p : ι × ι, χ p • Matrix.kroneckerMap (fun x1 x2 => x1 * x2)
        (Matrix.diagonal fun a => if a = p.1 then (1 : K) else 0)
        (Matrix.diagonal fun a => if a = p.2 then (1 : K) else 0)) = Matrix.diagonal χ := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [Matrix.sum_apply, Finset.sum_eq_single (a, b)]
  · by_cases h : (a, b) = (a', b')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp
    · rw [Matrix.diagonal_apply_ne _ h]
      rw [Prod.mk.injEq, not_and_or] at h
      rcases h with h | h
      · simp [Matrix.diagonal_apply_ne _ h]
      · simp [Matrix.diagonal_apply_ne _ h]
  · rintro ⟨c, d⟩ _ hne
    rw [Ne, Prod.mk.injEq, not_and_or] at hne
    rcases hne with h | h
    · by_cases h' : a = a'
      · subst h'
        simp [Ne.symm h]
      · simp [Matrix.diagonal_apply_ne _ h']
    · by_cases h' : b = b'
      · subst h'
        simp [Ne.symm h]
      · simp [Matrix.diagonal_apply_ne _ h']
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The braiding of the module `V₁ ⊕ V₀` of quantum `sl₂`**, along the longest word `[0]`, in
the basis `e_a ⊗ e_b` of the tensor square, when `v = s ^ 2` is not a root of unity: it sends
`e_a ⊗ e_b` to `s ^ (a, b) e_b ⊗ e_a`, where `(a, b)` is the product of the weights `1`, `-1`,
`0` of the basis vectors, except that `e_0 ⊗ e_1 ↦ s⁻¹ e_1 ⊗ e_0 + (s - s⁻³) e_0 ⊗ e_1`.  The
entry at `p`, `q` is the coefficient of `e_p` in the image of `e_q`. -/
theorem braiding_twoColourRep_singleton
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) :
    braiding (typeA 1) s (twoColourRep s hs) (twoColourRep s hs) [0] =
      Matrix.of fun p q : Fin 3 × Fin 3 =>
      (if p.1 = q.2 ∧ p.2 = q.1 then
        ((s ^ (twoColourBasisWeight p.1 0 * twoColourBasisWeight p.2 0) : Kˣ) : K) else 0) +
      if p = (0, 1) ∧ q = (0, 1) then (s : K) - ((s ^ (-3 : ℤ) : Kˣ) : K) else 0 := by
  rw [braiding_of_isLongestWord isLongestWord_typeA_one, rMatrix_one_letter,
    finsum_weightProj_tmul_twoColourRep s hs hq,
    finsum_dividedPower_tmul_twoColourRep s hs]
  rw [map_mul, map_sum, map_add, map_one, map_smul]
  simp only [map_smul, Matrix.kroneckerAlgEquiv_apply, kroneckerLinearEquiv_tmul]
  rw [sum_smul_kronecker_diagonal
    (fun x : Fin 3 × Fin 3 =>
      ((s ^ (twoColourBasisWeight x.1 0 * twoColourBasisWeight x.2 0) : Kˣ) : K))]
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [Matrix.submatrix_apply, Matrix.diagonal_mul]
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [twoColourBasisWeight, zpow_neg]
  all_goals field_simp

end TwoColourBraiding

end QuantumGroup

namespace QuantumInvariant

open QuantumGroup CartanDatum IsLinkValue

section TwoColourValues

variable {K : Type*} [Field K] (s : Kˣ) (hs : (s : K) ^ 4 ≠ 1)

/-- The state sum of the word `σ₀` on three strands for the module `V₁ ⊕ V₀` of quantum `sl₂`
and its braiding.  The closure has two components: the one through the slots `0` and `1`, an
unknot with the framing `1`, and the one through the slot `2`, an unknot with the framing `0`.
If the first carries `x₁ V₁ + x₀ V₀` and the second `y₁ V₁ + y₀ V₀`, the value is
`(x₁ s³ (v + v⁻¹) + x₀) (y₁ (v + v⁻¹) + y₀)` with `v = s ^ 2`: the twist scalar `s³` of `V₁`
goes with the colour of the component with the framing `1`. -/
theorem braidValue_twoColourRep_kink_three
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1)
    (ω : ReshetikhinTuraev.Component ([(0, true)] : List (Fin (3 - 1) × Bool)) →
      (Fin 1 → ℤ) → K) :
    braidValue (typeA 1) s (twoColourRep s hs) twoColour
        (braiding (typeA 1) s (twoColourRep s hs) (twoColourRep s hs) [0])
        ([(0, true)] : List (Fin (3 - 1) × Bool)) ω =
      (ω (ReshetikhinTuraev.Component.mk _ 0) (fun _ => 1) *
          (((s ^ (5 : ℤ) : Kˣ) : K) + (s : K)) +
        ω (ReshetikhinTuraev.Component.mk _ 0) (fun _ => 0)) *
      (ω (ReshetikhinTuraev.Component.mk _ 2) (fun _ => 1) *
          (((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K)) +
        ω (ReshetikhinTuraev.Component.mk _ 2) (fun _ => 0)) := by
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  have c0 : twoColour 0 = fun _ => 1 := by funext j; simp [twoColour]
  have c1 : twoColour 1 = fun _ => 1 := by funext j; simp [twoColour]
  have c2 : twoColour 2 = fun _ => 0 := by funext j; simp [twoColour]
  rw [braidValue_three_strands_kink, if_pos rfl, braiding_twoColourRep_singleton s hs hq,
    twoColourRep_K]
  simp [Fin.sum_univ_three, c0, c1, c2, twoRho_typeA_one, twoColourBasisWeight, zpow_neg]
  field_simp
  ring

/-- The state sum of the word `σ₀ σ₀` on two strands, whose closure is the positive Hopf link
with the framings `0`, `0`, for the module `V₁ ⊕ V₀` of quantum `sl₂` and its braiding.  If the
component of the slot `0` carries `x₁ V₁ + x₀ V₀` and that of the slot `1` carries
`y₁ V₁ + y₀ V₀`, the value is
`x₁ y₁ (s⁶ + s² + s⁻² + s⁻⁶) + (x₁ y₀ + x₀ y₁) (v + v⁻¹) + x₀ y₀` with `v = s ^ 2`. -/
theorem braidValue_twoColourRep_sq
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1)
    (ω : ReshetikhinTuraev.Component ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) →
      (Fin 1 → ℤ) → K) :
    braidValue (typeA 1) s (twoColourRep s hs) twoColour
        (braiding (typeA 1) s (twoColourRep s hs) (twoColourRep s hs) [0])
        ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) ω =
      ω (ReshetikhinTuraev.Component.mk _ 0) (fun _ => 1) *
          ω (ReshetikhinTuraev.Component.mk _ 1) (fun _ => 1) *
          (((s ^ (6 : ℤ) : Kˣ) : K) + ((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K) +
            ((s ^ (-6 : ℤ) : Kˣ) : K)) +
        (ω (ReshetikhinTuraev.Component.mk _ 0) (fun _ => 1) *
            ω (ReshetikhinTuraev.Component.mk _ 1) (fun _ => 0) +
          ω (ReshetikhinTuraev.Component.mk _ 0) (fun _ => 0) *
            ω (ReshetikhinTuraev.Component.mk _ 1) (fun _ => 1)) *
          (((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K)) +
        ω (ReshetikhinTuraev.Component.mk _ 0) (fun _ => 0) *
          ω (ReshetikhinTuraev.Component.mk _ 1) (fun _ => 0) := by
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  have c0 : twoColour 0 = fun _ => 1 := by funext j; simp [twoColour]
  have c1 : twoColour 1 = fun _ => 1 := by funext j; simp [twoColour]
  have c2 : twoColour 2 = fun _ => 0 := by funext j; simp [twoColour]
  rw [braidValue_two_strands_of_mk_ne _ _ _ _ _ _ Braid.component_mk_sq_ne]
  simp only [twoStrandOp, if_true, Matrix.one_mul]
  rw [braiding_twoColourRep_singleton s hs hq, twoColourRep_K]
  simp [Fin.sum_univ_three, c0, c1, c2, twoRho_typeA_one, twoColourBasisWeight, Matrix.mul_apply,
    Fintype.sum_prod_type, zpow_neg]
  field_simp
  ring

/-- The closed braid of the word `σ₀` on three strands, seen in the 3-sphere with the framings
`1`, `0`, for colours `wt` of its two components among those of `V₁ ⊕ V₀`: for `s` not a root of
unity, the state sum of that module, with its braiding along the longest word `[0]` and each
component carrying its colour, is a value of the quantum invariant. -/
theorem isLinkValue_kink_three_twoColourRep (hs' : ¬ IsOfFinOrder s)
    (hw₀ : (typeA 1).IsLongestWord [0]) (wt : Fin 2 → Fin 1 → ℤ)
    (hwt : ∀ c, ∃ a, twoColour a = wt c) (x : K)
    (hx : x = braidValue (typeA 1) s (twoColourRep s hs) twoColour
      (braiding (typeA 1) s (twoColourRep s hs) (twoColourRep s hs) [0])
      ([(0, true)] : List (Fin (3 - 1) × Bool))
      (fun k μ => if ∃ c, ReshetikhinTuraev.Component.mk _ ((![0, 2] : Fin 2 → Fin 3) c) = k ∧
        wt c = μ then 1 else 0)) :
    IsLinkValue (typeA 1) s
      (⟨(Braid.ClosedBraid.closedBraid ([(0, true)] : List (Fin (3 - 1) × Bool)) ![0, 2]
          (Braid.existsUnique_sameCycle_kink_three true)).toSphere, ![1, 0]⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      wt x :=
  ⟨hs', 3, [(0, true)], fun c => ReshetikhinTuraev.Component.mk _ ((![0, 2] : Fin 2 → Fin 3) c),
    Braid.isFramedClosure_kink_three true (Braid.existsUnique_sameCycle_kink_three true), 3,
    twoColourRep s hs, twoColour, isHighestWeightSum_twoColourRep s hs, hwt, [0], hw₀, hx⟩

end TwoColourValues

end QuantumInvariant
