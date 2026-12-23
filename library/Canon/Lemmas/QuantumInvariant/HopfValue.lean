/-
The framed closure of the braid word `σ₀ σ₀` on two strands, a link of two components, and its
state sum for the module of dimension two of quantum `sl₂`.
-/
import Canon.Lemmas.QuantumInvariant.Sl2Braiding
import Canon.Lemmas.QuantumInvariant.UnknotValue

/-!
# The closure of `σ₀ σ₀` and its quantum invariant

The word `σ₀ σ₀` on two strands has the identity as its permutation, so its closure has two
components, one through each slot; they cross twice, both times positively, so each has the
blackboard framing `0` and their linking number is `1`: the closure is the positive Hopf link.

* `Braid.isFramedClosure_sq`: the closed braid of `σ₀ σ₀`, seen in the 3-sphere with the
  framings `0`, `0`, is the framed closure of the word, the component `c` being the cycle of the
  slot `c`.
* `ReshetikhinTuraev.linkingMatrix_sq`: the linking matrix of the word.
* `QuantumInvariant.braidValue_two_strands_of_mk_ne`: the state sum of a word on two strands
  whose closure has two components.
* `QuantumInvariant.braidValue_typeA_one_sq`: for the module of dimension `2` of quantum `sl₂`
  on both components the state sum of `σ₀ σ₀` is `s⁶ + s² + s⁻² + s⁻⁶`.
-/

open scoped Manifold

namespace Braid

/-- The permutation of the strands of the word `σ₀ σ₀` on two strands is the identity. -/
theorem strandPerm_sq :
    strandPerm ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) = 1 := by
  decide

/-- Each slot of the word `σ₀ σ₀` on two strands is a cycle of its own: the slots `0`, `1` are
base slots of the two components of the closure. -/
theorem existsUnique_sameCycle_sq (k : Fin 2) :
    ∃! c : Fin 2, (strandPerm ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))).SameCycle
      ((id : Fin 2 → Fin 2) c) k := by
  rw [strandPerm_sq]
  exact ⟨k, Equiv.Perm.SameCycle.refl _ _, fun c hc => Equiv.Perm.sameCycle_one.1 hc⟩

/-- The two slots of the word `σ₀ σ₀` on two strands lie on different components of its
closure. -/
theorem component_mk_sq_ne :
    ReshetikhinTuraev.Component.mk ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) 1 ≠
      ReshetikhinTuraev.Component.mk _ 0 := by
  decide

/-- The linking matrix of the word `σ₀ σ₀` on two strands: both components have the blackboard
framing `0`, and their linking number is `1`. -/
theorem linkingMatrix_sq (c d : Fin 2) :
    ReshetikhinTuraev.linkingMatrix ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))
        (ReshetikhinTuraev.Component.mk _ c) (ReshetikhinTuraev.Component.mk _ d) =
      if c = d then 0 else 1 := by
  revert c d
  decide

/-- The closed braid of the word `σ₀ σ₀` on two strands, whose components start in the slots
`0` and `1`, seen in the 3-sphere with the framings `0`, `0`, is the framed closure of the word;
its component `c` is the cycle of the slot `c`.  It is the positive Hopf link: two unknotted
components (each is a strand closed up without crossing itself) with the linking number `1`
(`Braid.linkingMatrix_sq`). -/
theorem isFramedClosure_sq
    (hf : ∀ k : Fin 2, ∃! c : Fin 2,
      (strandPerm ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))).SameCycle
        ((id : Fin 2 → Fin 2) c) k) :
    IsFramedClosure ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))
      (⟨(ClosedBraid.closedBraid _ id hf).toSphere, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      (fun c => ReshetikhinTuraev.Component.mk _ c) := by
  refine ⟨id, ClosedBraid.closedBraid _ id hf, ClosedBraid.isClosedBraidFrom_closedBraid _ id hf,
    Knot.Link.IsotopicB.refl _, fun c => rfl, fun c => ?_⟩
  rw [linkingMatrix_sq, if_pos rfl]

end Braid

namespace QuantumInvariant

open QuantumGroup CartanDatum IsLinkValue

section TwoStrands

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (s : Kˣ)
  (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K) (col : ι → I → ℤ)

/-- The state sum of a word on two strands whose two slots lie on different components of the
closure, so that the closure is a link of two components: the trace of `(K_{-2ρ} ⊗ K_{-2ρ})`
times the product of the matrices of the letters over the tensor square, the basis vector
`a ⊗ b` being weighted by the coefficient of the colour of `a` for the component of the slot `0`
times the coefficient of the colour of `b` for the component of the slot `1`. -/
theorem braidValue_two_strands_of_mk_ne (c : Matrix (ι × ι) (ι × ι) K)
    (w : List (Fin (2 - 1) × Bool))
    (hw : ReshetikhinTuraev.Component.mk w 1 ≠ ReshetikhinTuraev.Component.mk w 0)
    (ω : ReshetikhinTuraev.Component w → (I → ℤ) → K) :
    braidValue C s ρ col c w ω =
      ∑ a, ∑ b, ω (ReshetikhinTuraev.Component.mk w 0) (col a) *
        ω (ReshetikhinTuraev.Component.mk w 1) (col b) *
        ∑ a', ∑ b', ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) a a' *
          ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) b b' *
            twoStrandOp c w (a', b') (a, b) := by
  rw [braidValue, ← (finTwoArrowEquiv ι).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Fin.prod_univ_two, Matrix.mul_apply, ← (finTwoArrowEquiv ι).symm.sum_comp,
    Fintype.sum_prod_type]
  rw [if_pos fun i => i.elim0, if_pos fun i => by
    have hi : Fin.castLE (1 : Fin 2).isLt.le i = 0 :=
      Fin.ext (by have := i.isLt; simp at this ⊢)
    rw [hi]
    exact fun h => hw h.symm]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [wordOp_two_strands]
  simp [powOp, Fin.prod_univ_two]

end TwoStrands

section Sl2Values

variable {K : Type*} [Field K] {s : Kˣ}
  {ρ : Uq K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[K]
    Matrix (Fin 2) (Fin 2) K}

/-- The state sum of the word `σ₀ σ₀` on two strands, whose closure is the positive Hopf link
with the framings `0`, `0`, for the module of dimension `2` of quantum `sl₂` on both components
and its braiding: `s⁶ + s² + s⁻² + s⁻⁶`.  With `v = s ^ 2` this is `s² [3] + s⁻⁶`: the square of
the braiding is `s²` on the summand of dimension `3` of the tensor square, of quantum dimension
`[3] = v² + 1 + v⁻²`, and `s⁻⁶` on the trivial summand. -/
theorem braidValue_typeA_one_sq
    (hE : ρ (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) = !![0, 1; 0, 0])
    (hF : ρ (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) = !![0, 0; 1, 0])
    (hK : ∀ μ : Fin 1 →₀ ℤ,
      ρ (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) μ) =
        !![((s ^ (2 * μ 0) : Kˣ) : K), 0; 0, ((s ^ (-(2 * μ 0)) : Kˣ) : K)])
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1)
    (ω : ReshetikhinTuraev.Component ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) →
      (Fin 1 → ℤ) → K)
    (hω₀ : ω (ReshetikhinTuraev.Component.mk _ 0) (fun _ => 1) = 1)
    (hω₁ : ω (ReshetikhinTuraev.Component.mk _ 1) (fun _ => 1) = 1) :
    braidValue (typeA 1) s ρ (fun _ _ => 1) (braiding (typeA 1) s ρ ρ [0])
        ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) ω =
      ((s ^ (6 : ℤ) : Kˣ) : K) + ((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K) +
        ((s ^ (-6 : ℤ) : Kˣ) : K) := by
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  rw [braidValue_two_strands_of_mk_ne _ _ _ _ _ _ Braid.component_mk_sq_ne, hω₀, hω₁]
  simp only [twoStrandOp, if_true, Matrix.one_mul]
  rw [braiding_typeA_one_singleton hE hF hK hq, hK]
  simp [Fin.sum_univ_two, twoRho_typeA_one, Matrix.mul_apply, Fintype.sum_prod_type, zpow_neg]
  field_simp
  ring

end Sl2Values

end QuantumInvariant
