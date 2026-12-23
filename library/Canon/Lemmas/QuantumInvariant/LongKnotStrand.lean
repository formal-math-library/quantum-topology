/-
The operator of a long knot as a sum of ordered products along the strand.
-/
import Canon.Lemmas.QuantumInvariant.PermTensor
import Canon.Lemmas.QuantumInvariant.LongKnotAction
import Canon.Lemmas.QuantumInvariant.BraidingHighestWeight
import Canon.Lemmas.QuantumInvariant.WordTrace

/-!
# The operator of a long knot along its strand

Let `w` be a braid word on `m + 1` strands whose closure is a knot, and let the matrix at each
letter be a sum of terms `x ⊗ y ↦ A y ⊗ B x`.  Then the operator of the word is a sum, over the
choices of a term at every letter, of operators that permute the tensor factors and act on each
of them by a product of matrices `A` and `B`: the legs of the crossings that the strand through
that factor meets (`wordOp_eq_sum_permTensor`).  Closing all strands but the first, with a matrix
`G` on each closing arc, strings these products together along the knot: the twisted partial
trace over all factors but the first is the sum of the ordered products of the matrices met
along the long knot (`longTrace_wordOp_eq_sum`).

## Main definitions

* `QuantumInvariant.strandWord w j`: the legs of the crossings of `w` along the strand that
  starts at the position `j`, the last one first.
* `QuantumInvariant.longKnotVisits w`: the legs of the crossings and the closing arcs met along
  the long knot, the last one first; it depends on the braid word only.

## Main results

* `QuantumInvariant.mem_longKnotVisits`: the long knot meets both legs of every crossing.
* `QuantumInvariant.exists_longKnot`: for the braiding of an irreducible highest weight module of
  a quantum group, the sum of the ordered products along the long knot is a scalar `J'`, and the
  trace of the closed braid is `J'` times the trace of `K_{-2ρ}`.
-/

namespace QuantumInvariant

open IsLinkValue SiteMatrix QuantumGroup Equiv.Perm

section Words

variable {n : ℕ}

/-- The legs of the crossings of the braid word `w` along the strand that starts at the position
`j`, the last one first: `(l, false)` stands for the leg of the `l`-th letter that leaves its
first position, `(l, true)` for the leg that leaves its second position. -/
def strandWord : (w : List (Fin (n - 1) × Bool)) → Fin n → List (Fin w.length × Bool)
  | [], _ => []
  | l :: w, j =>
    (strandWord w (Braid.BraidGroup.adjSwap n l.1 j)).map (Prod.map Fin.succ id) ++
      if j = fstSlot l.1 then [(0, false)] else if j = sndSlot l.1 then [(0, true)] else []

/-- The strands of a braid word meet both legs of every crossing. -/
theorem exists_mem_strandWord :
    ∀ (w : List (Fin (n - 1) × Bool)) (l : Fin w.length) (b : Bool), ∃ j, (l, b) ∈ strandWord w j
  | [], l, _ => l.elim0
  | l₀ :: w, l, b => by
    refine Fin.cases ?_ (fun l' => ?_) l
    · rcases b with _ | _
      · refine ⟨fstSlot l₀.1, List.mem_append_right _ ?_⟩
        rw [if_pos rfl]
        exact List.mem_singleton_self _
      · refine ⟨sndSlot l₀.1, List.mem_append_right _ ?_⟩
        rw [if_neg (fstSlot_ne_sndSlot l₀.1).symm, if_pos rfl]
        exact List.mem_singleton_self _
    · obtain ⟨j, hj⟩ := exists_mem_strandWord w l' b
      refine ⟨Braid.BraidGroup.adjSwap n l₀.1 j, List.mem_append_left _ ?_⟩
      have hjj : Braid.BraidGroup.adjSwap n l₀.1 (Braid.BraidGroup.adjSwap n l₀.1 j) = j :=
        Equiv.swap_apply_self _ _ j
      rw [hjj]
      exact List.mem_map.mpr ⟨(l', b), hj, rfl⟩

variable {α : Type*}

/-- Closing the last strand: the word of the strand that ends at the last position is continued
by the closing arc `none` and by the word of the strand that starts there. -/
def traceStep {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (W : Fin (m + 1) → List (Option α))
    (j : Fin m) : List (Option α) :=
  if σ j.castSucc = Fin.last m then W (Fin.last m) ++ none :: W j.castSucc else W j.castSucc

/-- The word of the long strand that is left when all strands but the first are closed, for
strands that are permuted by `σ` and carry the words `W`. -/
def longWord : (m : ℕ) → Equiv.Perm (Fin (m + 1)) → (Fin (m + 1) → List (Option α)) →
    List (Option α)
  | 0, _, W => W 0
  | m + 1, σ, W => longWord m (dropLast σ) (traceStep σ W)

/-- When the strands form one cycle, the long strand carries the letters of all of them. -/
theorem mem_longWord_of_mem {x : Option α} :
    ∀ (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))), (∀ j k, σ.SameCycle j k) →
      ∀ (W : Fin (m + 1) → List (Option α)) (j : Fin (m + 1)), x ∈ W j → x ∈ longWord m σ W
  | 0, _, _, W, j, hx => by
    have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    rw [hj] at hx
    exact hx
  | m + 1, σ, hσ, W, j, hx => by
    refine Fin.lastCases ?_ (fun j' => ?_) j hx
    · intro hx
      have hne : σ.symm (Fin.last (m + 1)) ≠ Fin.last (m + 1) := fun h =>
        apply_last_ne_last hσ (by rw [← h, Equiv.apply_symm_apply, h])
      obtain ⟨j₀, hj₀⟩ := Fin.exists_castSucc_eq.mpr hne
      refine mem_longWord_of_mem m _ (sameCycle_dropLast hσ) _ j₀ ?_
      rw [traceStep, hj₀, Equiv.apply_symm_apply, if_pos rfl]
      exact List.mem_append_left _ hx
    · intro hx
      refine mem_longWord_of_mem m _ (sameCycle_dropLast hσ) _ j' ?_
      rw [traceStep]
      split_ifs
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
      · exact hx

/-- The legs of the crossings and the closing arcs met along the long knot of a braid word on
`m + 1` strands, the last one first: `some (l, false)` and `some (l, true)` are the two legs of
the `l`-th letter, as in `strandWord`, and `none` is a closing arc. -/
def longKnotVisits {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool)) :
    List (Option (Fin w.length × Bool)) :=
  longWord m (Braid.strandPerm w) fun j => (strandWord w j).map some

/-- The long knot of a braid word whose strands form one cycle meets both legs of every
crossing. -/
theorem mem_longKnotVisits {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool))
    (hw : ∀ j k, (Braid.strandPerm w).SameCycle j k) (l : Fin w.length) (b : Bool) :
    some (l, b) ∈ longKnotVisits w := by
  obtain ⟨j, hj⟩ := exists_mem_strandWord w l b
  exact mem_longWord_of_mem m _ hw _ j (List.mem_map_of_mem hj)

end Words

section Expansion

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

omit [Fintype ι] in
/-- The operator on two sites of a finite sum of matrices. -/
theorem pair_sum {κ : Type*} [Fintype κ] [DecidableEq κ] {Ω : Type*} (S : Finset Ω) (p q : κ)
    (X : Ω → Matrix (ι × ι) (ι × ι) K) :
    pair p q (∑ x ∈ S, X x) = ∑ x ∈ S, pair p q (X x) := by
  ext b a
  rw [pair_apply, Matrix.sum_apply, Matrix.sum_apply]
  split_ifs with h
  · exact Finset.sum_congr rfl fun x _ => by rw [pair_apply, if_pos h]
  · exact (Finset.sum_eq_zero fun x _ => by rw [pair_apply, if_neg h]).symm

/-- A sum over the families indexed by `Fin (n + 1)` with values in a finite set, split at the
first member. -/
theorem sum_piFinset_succ {M : Type*} [AddCommMonoid M] {Ω : Type*} (S : Finset Ω) (n : ℕ)
    (F : (Fin (n + 1) → Ω) → M) :
    ∑ κ ∈ Fintype.piFinset fun _ : Fin (n + 1) => S, F κ =
      ∑ κ₀ ∈ S, ∑ κ' ∈ Fintype.piFinset fun _ : Fin n => S, F (Fin.cons κ₀ κ') := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun κ => (κ 0, Fin.tail κ)) (fun p => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro κ hκ
    rw [Fin.mem_piFinset_iff_zero_tail] at hκ
    exact Finset.mem_product.mpr hκ
  · intro p hp
    rw [Finset.mem_product] at hp
    rw [Fin.mem_piFinset_iff_zero_tail, Fin.cons_zero, Fin.tail_cons]
    exact hp
  · intro κ _
    exact Fin.cons_self_tail κ
  · intro p _
    rw [Fin.cons_zero, Fin.tail_cons]
  · intro κ _
    rw [Fin.cons_self_tail]

/-- **The operator of a braid word along its strands.**  If the matrix at each letter is a sum
of terms `x ⊗ y ↦ A y ⊗ B x`, the operator of the word is the sum, over the choices of a term
at every letter, of the operators that move the tensor factors along the strands and act on
each factor by the product of the legs that its strand meets. -/
theorem wordOp_eq_sum_permTensor {Ω : Type*} {c : Matrix (ι × ι) (ι × ι) K} (S : Finset Ω) :
    ∀ (w : List (Fin (n - 1) × Bool)) (A B : Fin w.length → Ω → Matrix ι ι K),
      (∀ l, (if (w.get l).2 then c else c⁻¹) =
        ∑ κ ∈ S, Matrix.of fun p q => A l κ p.1 q.2 * B l κ p.2 q.1) →
      wordOp c w = ∑ κ ∈ Fintype.piFinset fun _ : Fin w.length => S,
        permTensor (Braid.strandPerm w) fun j =>
          ((strandWord w j).map fun y => if y.2 then A y.1 (κ y.1) else B y.1 (κ y.1)).prod
  | [], A, B, _ => by
    change wordOp c [] = ∑ κ ∈ Fintype.piFinset fun _ : Fin 0 => S, _
    rw [Fintype.piFinset_of_isEmpty, Finset.univ_unique, Finset.sum_singleton]
    exact permTensor_one.symm
  | l :: w, A, B, h => by
    have ih := wordOp_eq_sum_permTensor S w (fun l' => A l'.succ) (fun l' => B l'.succ)
      fun l' => h l'.succ
    have h0 : (if l.2 then c else c⁻¹) =
        ∑ κ ∈ S, Matrix.of fun p q => A 0 κ p.1 q.2 * B 0 κ p.2 q.1 := h 0
    have hw : wordOp c (l :: w) = wordOp c w * siteOp l.1 (if l.2 then c else c⁻¹) := rfl
    rw [hw, h0, siteOp_eq_pair, pair_sum, ih, Finset.sum_mul]
    refine ((sum_piFinset_succ S w.length _).trans ?_).symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ₀ _ => ?_
    rw [pair_eq_permTensor (fstSlot_ne_sndSlot l.1), permTensor_mul]
    have hσ : Braid.strandPerm (l :: w) =
        Braid.strandPerm w * Equiv.swap (fstSlot l.1) (sndSlot l.1) := rfl
    rw [hσ]
    congr 1
    funext j
    have hj : strandWord (l :: w) j =
        (strandWord w (Equiv.swap (fstSlot l.1) (sndSlot l.1) j)).map (Prod.map Fin.succ id) ++
          if j = fstSlot l.1 then [(0, false)] else if j = sndSlot l.1 then [(0, true)] else [] :=
      rfl
    rw [hj, List.map_append, List.prod_append, List.map_map]
    congr 1
    split_ifs with h1 h2
    · simp
    · simp
    · simp

/-- **Closing a cycle of strands.**  For strands that form one cycle and carry products of
matrices along words, the twisted partial trace over all factors but the first of the operator
that moves the factors along the strands is the product along the word of the long strand. -/
theorem longTrace_permTensor {α : Type*} (ev : Option α → Matrix ι ι K) :
    ∀ (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))), (∀ j k, σ.SameCycle j k) →
      ∀ W : Fin (m + 1) → List (Option α),
        longTrace (ev none) m (permTensor σ fun j => ((W j).map ev).prod) =
          ((longWord m σ W).map ev).prod
  | 0, σ, _, W => longTrace_zero_permTensor _ σ _
  | m + 1, σ, hσ, W => by
    rw [longTrace_succ, ptraceLast_single_mul_permTensor σ (apply_last_ne_last hσ)]
    have hz : (fun j : Fin (m + 1) =>
        if σ j.castSucc = Fin.last (m + 1) then
          ((W (Fin.last (m + 1))).map ev).prod * ev none * ((W j.castSucc).map ev).prod
        else ((W j.castSucc).map ev).prod) = fun j => ((traceStep σ W j).map ev).prod := by
      funext j
      rw [traceStep]
      split_ifs
      · rw [List.map_append, List.prod_append, List.map_cons, List.prod_cons, mul_assoc]
      · rfl
    rw [hz]
    exact longTrace_permTensor ev m (dropLast σ) (sameCycle_dropLast hσ) (traceStep σ W)

/-- **The operator of a long knot along its strand.**  For a braid word on `m + 1` strands that
form one cycle, whose matrix at each letter is a sum of terms `x ⊗ y ↦ A y ⊗ B x`, the partial
trace over all factors but the first of the operator of the word, twisted by `G`, is the sum,
over the choices of a term at every letter, of the ordered products of the matrices met along
the long knot. -/
theorem longTrace_wordOp_eq_sum {Ω : Type*} {c : Matrix (ι × ι) (ι × ι) K} (G : Matrix ι ι K)
    {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool))
    (hw : ∀ j k, (Braid.strandPerm w).SameCycle j k) (S : Finset Ω)
    (A B : Fin w.length → Ω → Matrix ι ι K)
    (h : ∀ l, (if (w.get l).2 then c else c⁻¹) =
      ∑ κ ∈ S, Matrix.of fun p q => A l κ p.1 q.2 * B l κ p.2 q.1) :
    longTrace G m (wordOp c w) =
      ∑ κ ∈ Fintype.piFinset fun _ : Fin w.length => S,
        ((longKnotVisits w).map fun x =>
          x.elim G fun y => if y.2 then A y.1 (κ y.1) else B y.1 (κ y.1)).prod := by
  rw [wordOp_eq_sum_permTensor S w A B h, longTrace_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  have h1 := longTrace_permTensor
    (fun x : Option (Fin w.length × Bool) =>
      x.elim G fun y => if y.2 then A y.1 (κ y.1) else B y.1 (κ y.1)) m (Braid.strandPerm w) hw
    fun j => (strandWord w j).map some
  simp only [List.map_map] at h1
  exact h1

end Expansion

section Braiding

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
variable {K : Type*} [Field K] {s : Kˣ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}

/-- **The invariant of a long knot.**  Let `ρ` be an irreducible highest weight module of the
quantum group of a Cartan datum of finite type, `c` its braiding and `w` a braid word on `m + 1`
strands that form one cycle, so that the closure of `w` is a knot.  There is a scalar `J'` such
that the trace of the operator of `w`, twisted by `K_{-2ρ}` on all factors, is `J'` times the
trace of `K_{-2ρ}`, and such that, whenever the braiding or its inverse at each letter of `w` is
written as a sum of terms `x ⊗ y ↦ A y ⊗ B x`, the sum over the choices of a term at every
letter of the ordered products of the matrices `A`, `B` and `K_{-2ρ}` met along the long knot
`longKnotVisits w` is the scalar matrix `J'`. -/
theorem exists_longKnot (hs : ¬ IsOfFinOrder s) (hC : C.IsFiniteType) {wt : I → ℤ}
    (hρ : IsHighestWeightSum C s ρ fun _ => wt) {w₀ : List I} (hw₀ : C.IsLongestWord w₀) {m : ℕ}
    (w : List (Fin (m + 1 - 1) × Bool)) (hw : ∀ j k, (Braid.strandPerm w).SameCycle j k) :
    ∃ J' : K,
      (powOp (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) *
          wordOp (braiding C s ρ ρ w₀) w : Matrix (Fin (m + 1) → ι) (Fin (m + 1) → ι) K).trace =
        J' * (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))).trace ∧
      ∀ {Ω : Type*} (S : Finset Ω) (A B : Fin w.length → Ω → Matrix ι ι K),
        (∀ l, (if (w.get l).2 then braiding C s ρ ρ w₀ else (braiding C s ρ ρ w₀)⁻¹) =
          ∑ κ ∈ S, Matrix.of fun p q => A l κ p.1 q.2 * B l κ p.2 q.1) →
        ∑ κ ∈ Fintype.piFinset fun _ : Fin w.length => S,
          ((longKnotVisits w).map fun x =>
            x.elim (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)))
              fun y => if y.2 then A y.1 (κ y.1) else B y.1 (κ y.1)).prod =
          J' • (1 : Matrix ι ι K) := by
  have hq := pow_index_pow_ne_one C s hC hs
  obtain ⟨hE, hF, hK, -⟩ := isBraiding_braiding C s hq ρ (fun _ => wt) hρ w₀ hw₀
  obtain ⟨J, hJ, htr⟩ := exists_longTrace_wordOp_eq_smul_one hC hq hρ hE hF hK w
  exact ⟨J, htr, fun S A B h => (longTrace_wordOp_eq_sum _ w hw S A B h).symm.trans hJ⟩

end Braiding

end QuantumInvariant
