/-
The toric code on the plane: its vacuum and its ground states with one anyon.
-/
import Canon.Lemmas.Quantum.Lattice.Stabilizer.AnyonStates
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Finsupp.Indicator

/-!
# The toric code on the plane

The qubits are the edges of the square lattice. The stabilizers are the products of `σˣ` over the
edges at a vertex and of `σᶻ` over the edges of a face, and every stabilizer `W` gives the term
`(1 - W) / 2` of the interaction. There is exactly one state with the value one at all stabilizers,
the vacuum, and it satisfies the inequality of a gap. But it is not the only ground state: a Pauli
word violates an even number of stabilizers, so the states with exactly one violation are ground
states too.

## Main definitions

* `Quantum.Lattice.toricWord`: the stabilizers.

## Main results

* `Quantum.Lattice.mem_span_toricWord`: only their products commute with all of them.
* `Quantum.Lattice.exists_toricVacuum`: the vacuum and its gap.
* `Quantum.Lattice.exists_hasBulkGap_toricWord`: ground states with one anyon.
* `Quantum.Lattice.not_isGappedGroundState_toricWord`: no ground state is unique.
-/

open Filter Topology

namespace Quantum.Lattice

/-- The four edges at the vertex `(i, j)` of the square lattice. The edge `(i, j, 0)` joins `(i, j)`
and `(i + 1, j)`, and the edge `(i, j, 1)` joins `(i, j)` and `(i, j + 1)`. -/
def vertexEdges (i j : ℤ) : Finset (ℤ × ℤ × Fin 2) :=
  {(i, j, 0), (i - 1, j, 0), (i, j, 1), (i, j - 1, 1)}

/-- The four edges of the face of the square lattice with the lower left corner `(i, j)`. -/
def faceEdges (i j : ℤ) : Finset (ℤ × ℤ × Fin 2) :=
  {(i, j, 0), (i, j + 1, 0), (i, j, 1), (i + 1, j, 1)}

/-- The stabilizers of the toric code: `σˣ` on the edges at a vertex, and `σᶻ` on the edges of a
face. -/
noncomputable def toricWord : (ℤ × ℤ) ⊕ (ℤ × ℤ) → (ℤ × ℤ × Fin 2) →₀ ZMod 2 × ZMod 2
  | .inl p => Finsupp.indicator (vertexEdges p.1 p.2) fun _ _ => (1, 0)
  | .inr p => Finsupp.indicator (faceEdges p.1 p.2) fun _ _ => (0, 1)

theorem toricWord_inl_apply (i j : ℤ) (e : ℤ × ℤ × Fin 2) :
    toricWord (.inl (i, j)) e = if e ∈ vertexEdges i j then (1, 0) else 0 := by
  rw [toricWord, Finsupp.indicator_apply]
  rfl

theorem toricWord_inr_apply (i j : ℤ) (e : ℤ × ℤ × Fin 2) :
    toricWord (.inr (i, j)) e = if e ∈ faceEdges i j then (0, 1) else 0 := by
  rw [toricWord, Finsupp.indicator_apply]
  rfl

theorem support_toricWord_inl (i j : ℤ) : (toricWord (.inl (i, j))).support = vertexEdges i j := by
  ext e
  rw [Finsupp.mem_support_iff, toricWord_inl_apply]
  split_ifs with h <;> simp [h]

theorem support_toricWord_inr (i j : ℤ) : (toricWord (.inr (i, j))).support = faceEdges i j := by
  ext e
  rw [Finsupp.mem_support_iff, toricWord_inr_apply]
  split_ifs with h <;> simp [h]

/-- A word violates the stabilizer of a vertex if it has `σᶻ` at an odd number of its edges. -/
theorem wordPairing_toricWord_inl (i j : ℤ) (q : (ℤ × ℤ × Fin 2) →₀ ZMod 2 × ZMod 2) :
    wordPairing (toricWord (.inl (i, j))) q =
      (q (i, j, 0)).2 + (q (i - 1, j, 0)).2 + (q (i, j, 1)).2 + (q (i, j - 1, 1)).2 := by
  have h1 : wordSign (toricWord (.inl (i, j))) q = 0 := by
    rw [wordSign_eq_sum subset_rfl]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [toricWord_inl_apply]
    split_ifs <;> simp
  rw [wordPairing, h1, zero_add, wordSign, Finsupp.sum_of_support_subset
    (s := vertexEdges i j ∪ q.support) _ Finset.subset_union_right _ (by simp)]
  simp only [toricWord_inl_apply, apply_ite Prod.fst, Prod.fst_zero, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.2 Finset.subset_union_left, vertexEdges,
    Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp; omega), Finset.sum_singleton, add_assoc, add_assoc]

/-- A word violates the stabilizer of a face if it has `σˣ` at an odd number of its edges. -/
theorem wordPairing_toricWord_inr (i j : ℤ) (q : (ℤ × ℤ × Fin 2) →₀ ZMod 2 × ZMod 2) :
    wordPairing (toricWord (.inr (i, j))) q =
      (q (i, j, 0)).1 + (q (i, j + 1, 0)).1 + (q (i, j, 1)).1 + (q (i + 1, j, 1)).1 := by
  have h1 : wordSign q (toricWord (.inr (i, j))) = 0 := by
    rw [wordSign_eq_sum subset_rfl]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [toricWord_inr_apply]
    split_ifs <;> simp
  rw [wordPairing, h1, add_zero, wordSign_eq_sum (support_toricWord_inr i j).subset]
  rw [Finset.sum_congr rfl fun e he => by rw [toricWord_inr_apply, if_pos he, one_mul], faceEdges,
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_singleton, add_assoc, add_assoc]

/-- The products of stabilizers at the edges. -/
theorem linearCombination_toricWord (l : (ℤ × ℤ) ⊕ (ℤ × ℤ) →₀ ZMod 2) (i j : ℤ) :
    Finsupp.linearCombination (ZMod 2) toricWord l (i, j, 0) =
        (l (.inl (i, j)) + l (.inl (i + 1, j)), l (.inr (i, j)) + l (.inr (i, j - 1))) ∧
      Finsupp.linearCombination (ZMod 2) toricWord l (i, j, 1) =
        (l (.inl (i, j)) + l (.inl (i, j + 1)), l (.inr (i, j)) + l (.inr (i - 1, j))) := by
  induction l using Finsupp.induction_linear with
  | zero => exact ⟨rfl, rfl⟩
  | add f g hf hg =>
    simp only [map_add, Finsupp.add_apply, hf.1, hf.2, hg.1, hg.2, Prod.mk_add_mk]
    constructor <;> congr 1 <;> ring
  | single p c =>
    rw [Finsupp.linearCombination_single, Finsupp.smul_apply, Finsupp.smul_apply]
    rcases p with ⟨k, l⟩ | ⟨k, l⟩
    · simp only [toricWord_inl_apply, vertexEdges, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Finsupp.single_apply, Sum.inl.injEq, reduceCtorEq, zero_ne_one, one_ne_zero,
        and_true, and_false, or_false, false_or, if_false, add_zero]
      constructor <;> split_ifs <;> first | omega | exact smul_zero c | simp
    · simp only [toricWord_inr_apply, faceEdges, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Finsupp.single_apply, Sum.inr.injEq, reduceCtorEq, zero_ne_one, one_ne_zero,
        and_true, and_false, or_false, false_or, if_false, add_zero]
      constructor <;> split_ifs <;> first | omega | exact smul_zero c | simp

/-- The stabilizers of the toric code are self-adjoint and commute: a vertex and a face have an even
number of common edges. -/
theorem isStabilizerFamily_toricWord : IsStabilizerFamily toricWord := by
  refine ⟨?_, ?_⟩
  · rintro (⟨i, j⟩ | ⟨i, j⟩) <;> rw [wordSign_eq_sum subset_rfl] <;>
      refine Finset.sum_eq_zero fun e _ => ?_
    · rw [toricWord_inl_apply]
      split_ifs <;> simp
    · rw [toricWord_inr_apply]
      split_ifs <;> simp
  · have h : ∀ b, toricWord b =
        Finsupp.linearCombination (ZMod 2) toricWord (Finsupp.single b 1) := fun b => by
      rw [Finsupp.linearCombination_single, one_smul]
    have h2 : ∀ a b c d : ZMod 2, a + b + (c + d) + (a + c) + (b + d) = 0 := by decide
    rintro (⟨i, j⟩ | ⟨i, j⟩) b
    · rw [wordPairing_toricWord_inl, h b]
      simp only [linearCombination_toricWord]
      exact h2 _ _ _ _
    · rw [wordPairing_toricWord_inr, h b]
      simp only [linearCombination_toricWord]
      exact h2 _ _ _ _

/-- A function on the integers with equal neighbouring values is constant. -/
theorem eq_of_forall_add_one {α : Type*} {g : ℤ → α} (h : ∀ i, g (i + 1) = g i) (i j : ℤ) :
    g i = g j := by
  have hp : Function.Periodic g 1 := h
  have h1 := fun k : ℤ => hp.int_mul_eq k
  simp only [mul_one, Int.cast_id] at h1
  rw [h1, h1 j]

/-- A finitely supported function that is constant along an infinite row vanishes on it. -/
theorem eq_zero_of_forall_add_one {α : Type*} (l : α →₀ ZMod 2) {f : ℤ → α}
    (hf : Function.Injective f) (h : ∀ i, l (f (i + 1)) = l (f i)) (i : ℤ) : l (f i) = 0 := by
  by_contra h0
  refine Set.infinite_of_injective_forall_mem hf (s := l.support) (fun k => ?_)
    l.support.finite_toSet
  rwa [Finset.mem_coe, Finsupp.mem_support_iff,
    eq_of_forall_add_one (g := fun i => l (f i)) h k i]

/-- The stabilizers of the toric code are independent. -/
theorem linearIndependent_toricWord : LinearIndependent (ZMod 2) toricWord := by
  refine linearIndependent_iff.2 fun l hl => ?_
  have h1 := fun i j => linearCombination_toricWord l i j
  simp only [hl, Finsupp.zero_apply, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h1
  refine Finsupp.ext fun a => ?_
  rcases a with ⟨i, j⟩ | ⟨i, j⟩
  · exact eq_zero_of_forall_add_one l (f := fun i => .inl (i, j)) (fun i k h => by simpa using h)
      (fun i => (CharTwo.add_eq_zero.1 (h1 i j).1.1.symm).symm) i
  · exact eq_zero_of_forall_add_one l (f := fun i => .inr (i, j)) (fun i k h => by simpa using h)
      (fun i => by simpa using CharTwo.add_eq_zero.1 (h1 (i + 1) j).2.2.symm) i

/-- Different stabilizers have different supports. -/
theorem injective_support_toricWord : Function.Injective fun a => (toricWord a).support := by
  have h0 : ∀ i j k l, vertexEdges i j ≠ faceEdges k l := fun i j k l h => by
    have h1 : (i, j, 0) ∈ faceEdges k l := h ▸ by simp [vertexEdges]
    have h2 : (i - 1, j, 0) ∈ faceEdges k l := h ▸ by simp [vertexEdges]
    simp [faceEdges] at h1 h2
    omega
  rintro (⟨i, j⟩ | ⟨i, j⟩) (⟨k, l⟩ | ⟨k, l⟩) h <;>
    simp only [support_toricWord_inl, support_toricWord_inr] at h
  · have h1 : (i, j, 0) ∈ vertexEdges k l := h ▸ by simp [vertexEdges]
    have h2 : (k, l, 0) ∈ vertexEdges i j := h ▸ by simp [vertexEdges]
    simp [vertexEdges] at h1 h2
    rw [show i = k by omega, show j = l by omega]
  · exact absurd h (h0 i j k l)
  · exact absurd h.symm (h0 k l i j)
  · have h1 : (i, j, 0) ∈ faceEdges k l := h ▸ by simp [faceEdges]
    have h2 : (k, l, 0) ∈ faceEdges i j := h ▸ by simp [faceEdges]
    simp [faceEdges] at h1 h2
    rw [show i = k by omega, show j = l by omega]

/-- **Potentials.** Two finitely supported functions on `ℤ × ℤ` with equal mixed differences are the
differences of a finitely supported function, modulo two. -/
theorem exists_potential {a b : ℤ → ℤ → ZMod 2} {N : ℤ}
    (hN : ∀ i j, N ≤ |i| ∨ N ≤ |j| → a i j = 0 ∧ b i j = 0)
    (h : ∀ i j, a i j + a i (j + 1) = b i j + b (i + 1) j) :
    ∃ f : ℤ × ℤ →₀ ZMod 2, ∀ i j, a i j = f (i, j) + f (i + 1, j) ∧
      b i j = f (i, j) + f (i, j + 1) := by
  set f : ℤ → ℤ → ZMod 2 := fun i j => ∑ k ∈ Finset.Ico i N, a k j with hf
  have h1 : ∀ i j, a i j = f i j + f (i + 1) j := fun i j => by
    rcases lt_or_ge i N with hi | hi
    · have h2 : f i j = a i j + f (i + 1) j := by
        rw [hf]
        beta_reduce
        rw [← Finset.insert_Ico_add_one_left_eq_Ico hi, Finset.sum_insert (by simp)]
      rw [h2, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · rw [hf]
      beta_reduce
      rw [Finset.Ico_eq_empty_of_le hi, Finset.Ico_eq_empty_of_le (by omega),
        (hN i j (.inl (le_abs.2 (.inl hi)))).1]
      rfl
  have h2 : ∀ i j, b i j = f i j + f i (j + 1) := fun i j => by
    have h3 := eq_of_forall_add_one (g := fun i => f i j + f i (j + 1) + b i j) (fun i => by
      have h4 := h i j
      rw [h1, h1] at h4
      linear_combination h4 + (b (i + 1) j - f i j - f i (j + 1)) *
        CharTwo.two_eq_zero (R := ZMod 2)) i N
    have h5 : ∀ j, f N j = 0 := fun j => by simp [hf]
    rw [h5, h5, (hN N j (.inl (le_abs_self N))).2, add_zero, add_zero] at h3
    exact (CharTwo.add_eq_zero.1 h3).symm
  have h3 : ∀ i j, N ≤ |i| ∨ N ≤ |j| → f i j = 0 := fun i j hij => by
    have h4 : ∀ i j, N ≤ |j| → f i j = 0 := fun i j hj =>
      Finset.sum_eq_zero fun k _ => (hN k j (.inr hj)).1
    rcases hij with hi | hj
    · rcases le_abs.1 hi with hi' | hi'
      · exact Finset.sum_eq_zero fun k hk => by
          rw [Finset.mem_Ico] at hk
          omega
      · rw [eq_of_forall_add_one (g := f i) (fun j => ?_) j N, h4 i N (le_abs_self N)]
        have h5 := h2 i j
        rw [(hN i j (.inl hi)).2] at h5
        exact (CharTwo.add_eq_zero.1 h5.symm).symm
    · exact h4 i j hj
  refine ⟨Finsupp.onFinset (Finset.Ioo (-N) N ×ˢ Finset.Ioo (-N) N) (fun p => f p.1 p.2)
    fun p hp => ?_, fun i j => ⟨h1 i j, h2 i j⟩⟩
  · by_contra hn
    refine hp (h3 _ _ ?_)
    rw [Finset.mem_product, Finset.mem_Ioo, Finset.mem_Ioo, ← abs_lt, ← abs_lt] at hn
    rwa [not_and_or, not_lt, not_lt] at hn

/-- **The stabilizers are complete.** A word that commutes with all stabilizers of the toric code is
a product of stabilizers: on the plane every closed string is a boundary. -/
theorem mem_span_toricWord {q : (ℤ × ℤ × Fin 2) →₀ ZMod 2 × ZMod 2}
    (hq : ∀ a, wordPairing (toricWord a) q = 0) :
    q ∈ Submodule.span (ZMod 2) (Set.range toricWord) := by
  obtain ⟨N, hN⟩ : ∃ N : ℤ, ∀ i j b, N ≤ |i| ∨ N ≤ |j| → q (i, j, b) = 0 := by
    obtain ⟨M, hM⟩ := (q.support.image fun e => max |e.1| |e.2.1|).exists_le
    refine ⟨M + 1, fun i j b hij => ?_⟩
    by_contra h
    have h1 := hM _ (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 h))
    rw [max_le_iff] at h1
    dsimp only at h1
    omega
  obtain ⟨f, hf⟩ := exists_potential (a := fun i j => (q (i, j, 0)).1)
    (b := fun i j => (q (i, j, 1)).1) (N := N) (fun i j h => by rw [hN i j 0 h, hN i j 1 h]; simp)
    fun i j => by
      have h := wordPairing_toricWord_inr i j q
      rw [hq, add_assoc] at h
      exact CharTwo.add_eq_zero.1 h.symm
  obtain ⟨g, hg⟩ := exists_potential (a := fun i j => (q (-i, -j, 1)).2)
    (b := fun i j => (q (-i, -j, 0)).2) (N := N) (fun i j h => by
      rw [hN (-i) (-j) 0 (by simpa using h), hN (-i) (-j) 1 (by simpa using h)]; simp)
    fun i j => by
      have h := wordPairing_toricWord_inl (-i) (-j) q
      rw [hq, add_assoc] at h
      have h1 := CharTwo.add_eq_zero.1 h.symm
      rw [neg_add, neg_add]
      exact h1.symm
  rw [← Finsupp.range_linearCombination]
  refine ⟨Finsupp.sumElim f (Finsupp.equivMapDomain (Equiv.neg _) g), Finsupp.ext fun e => ?_⟩
  obtain ⟨i, j, b⟩ := e
  have h1 := hg (-i) (-j)
  simp only [neg_neg] at h1
  fin_cases b
  · refine (linearCombination_toricWord _ i j).1.trans (Prod.ext (hf i j).1.symm ?_)
    show g (-i, -j) + g (-i, -(j - 1)) = (q (i, j, 0)).2
    rw [h1.2, neg_sub', sub_neg_eq_add]
  · refine (linearCombination_toricWord _ i j).2.trans (Prod.ext (hf i j).2.symm ?_)
    show g (-i, -j) + g (-(i - 1), -j) = (q (i, j, 1)).2
    rw [h1.1, neg_sub', sub_neg_eq_add]

/-- Every edge is in finitely many stabilizers. -/
theorem finite_toricWord_ne_zero (e : ℤ × ℤ × Fin 2) : {a | toricWord a e ≠ 0}.Finite := by
  obtain ⟨i, j, b⟩ := e
  refine (Finset.finite_toSet ({.inl (i, j), .inl (i + 1, j), .inl (i, j + 1), .inr (i, j),
    .inr (i, j - 1), .inr (i - 1, j)} : Finset ((ℤ × ℤ) ⊕ (ℤ × ℤ)))).subset fun a ha => ?_
  by_contra h
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
    not_or] at h
  have h1 := linearCombination_toricWord (Finsupp.single a 1) i j
  rw [Finsupp.linearCombination_single, one_smul] at h1
  simp only [Finsupp.single_apply, h, if_false, add_zero] at h1
  fin_cases b
  · exact ha h1.1
  · exact ha h1.2

/-- The factors of all stabilizers together cancel at every edge: it has two ends and is in two
faces. -/
theorem sum_toricWord_eq_zero (e : ℤ × ℤ × Fin 2) (U : Finset ((ℤ × ℤ) ⊕ (ℤ × ℤ)))
    (hU : ∀ a, toricWord a e ≠ 0 → a ∈ U) : ∑ a ∈ U, toricWord a e = 0 := by
  obtain ⟨i, j, b⟩ := e
  have h1 := linearCombination_toricWord (∑ a ∈ U, Finsupp.single a 1) i j
  simp only [map_sum, Finsupp.linearCombination_single, one_smul, Finsupp.finsetSum_apply,
    Finsupp.single_apply, Finset.sum_ite_eq'] at h1
  fin_cases b
  · refine h1.1.trans ?_
    rw [if_pos (hU _ ?_), if_pos (hU _ ?_), if_pos (hU _ ?_), if_pos (hU _ ?_)]
    · rfl
    all_goals simp [toricWord_inl_apply, toricWord_inr_apply, vertexEdges, faceEdges]
  · refine h1.2.trans ?_
    rw [if_pos (hU _ ?_), if_pos (hU _ ?_), if_pos (hU _ ?_), if_pos (hU _ ?_)]
    · rfl
    all_goals simp [toricWord_inl_apply, toricWord_inr_apply, vertexEdges, faceEdges]

variable {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset (ℤ × ℤ × Fin 2), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}

/-- **The vacuum.** The toric code has exactly one state with the value one at all stabilizers. It
is a ground state and satisfies the inequality of a gap with the constant two. -/
theorem exists_toricVacuum (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    ∃ φ : A →ₗ[ℂ] ℂ, IsSignState ι toricWord 1 φ ∧ (∀ φ', IsSignState ι toricWord 1 φ' → φ' = φ) ∧
      IsGroundState ι (stabilizerInteraction toricWord) φ ∧
      ∀ (X : Finset (ℤ × ℤ × Fin 2)) (a : VolumeOp (fun _ => 2) X) (b : A),
        Tendsto (fun Λ => ι Λ (volumeHamiltonian (stabilizerInteraction toricWord) Λ) * ι X a -
          ι X a * ι Λ (volumeHamiltonian (stabilizerInteraction toricWord) Λ)) atTop (𝓝 b) →
        2 * ((φ (star (ι X a) * ι X a)).re - ‖φ (ι X a)‖ ^ 2) ≤ (φ (star (ι X a) * b)).re := by
  have hs := isStabilizerFamily_toricWord
  have hσ : ∀ a, (1 : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℝ) a * (1 : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℝ) a = 1 :=
    fun _ => mul_one 1
  have hfin := finite_wordPairing_ne_zero finite_toricWord_ne_zero
  have hE : ∀ q, ∑ a ∈ (hfin q).toFinset, (1 : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℝ) a =
      (hfin q).toFinset.card := fun q => by simp
  obtain ⟨φ, hφ⟩ := hs.exists_isSignState hι linearIndependent_toricWord hσ
  refine ⟨φ, hφ, fun φ' h => h.ext hs hι hσ (fun q => mem_span_toricWord) hφ,
    hφ.isGroundState hs hι hσ injective_support_toricWord hfin fun q => ?_, fun X a b hb =>
    hφ.gap_le hs hι hσ injective_support_toricWord hfin (fun q => mem_span_toricWord)
      (fun q i hi => ?_) hb⟩
  · rw [hE]
    positivity
  · rw [hE]
    obtain ⟨n, hn⟩ := even_card_wordPairing_ne_zero finite_toricWord_ne_zero sum_toricWord_eq_zero q
    have h1 := Finset.card_pos.2 ⟨i, (hfin q).mem_toFinset.2 hi⟩
    exact_mod_cast show 2 ≤ (hfin q).toFinset.card by omega

/-- **Anyons.** For every stabilizer of the toric code and both signs there is a ground state with
this sign at it and the value one at the others, and it has the bulk gap two. With the sign `-1` it
has an anyon there. -/
theorem exists_hasBulkGap_toricWord (hι : IsQuasiLocalAlgebra (fun _ => 2) ι)
    (a : (ℤ × ℤ) ⊕ (ℤ × ℤ)) {c : ℝ} (hc : c * c = 1) :
    ∃ φ : A →ₗ[ℂ] ℂ, IsSignState ι toricWord (Function.update 1 a c) φ ∧
      HasBulkGap ι (stabilizerInteraction toricWord) φ 2 :=
  isStabilizerFamily_toricWord.exists_hasBulkGap hι linearIndependent_toricWord
    injective_support_toricWord finite_toricWord_ne_zero sum_toricWord_eq_zero a hc

/-- **The toric code has no unique ground state.** -/
theorem not_isGappedGroundState_toricWord (φ : A →ₗ[ℂ] ℂ) (γ : ℝ) :
    ¬ IsGappedGroundState ι (stabilizerInteraction toricWord) φ γ :=
  isStabilizerFamily_toricWord.not_isGappedGroundState linearIndependent_toricWord
    injective_support_toricWord finite_toricWord_ne_zero sum_toricWord_eq_zero φ γ

end Quantum.Lattice
