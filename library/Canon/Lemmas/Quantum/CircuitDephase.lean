import Canon.Lemmas.Quantum.CircuitReach
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Copying the measured qubits by one layer

A circuit on a register acts on a register with further qubits as the same circuit. One further
layer of controlled negations copies each physical qubit onto a new ancilla, which is measuring in
the basis of bit strings.

## Main results

* `Quantum.Reach.exists_copy`: one more layer copies the physical qubits.
-/

noncomputable section

namespace Quantum.Reach

open scoped Kronecker

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a n : ℕ}

/-- The bits of a register with `n` further ancillas, split off. -/
def split (ι : Type*) (a n : ℕ) :
    (ι ⊕ Fin (a + n) → ZMod 2) ≃ (ι ⊕ Fin a → ZMod 2) × (Fin n → ZMod 2) where
  toFun x := (Sum.elim (fun i => x (.inl i)) fun j => x (.inr (Fin.castAdd n j)),
    fun j => x (.inr (Fin.natAdd a j)))
  invFun p := Sum.elim (fun i => p.1 (.inl i)) (Fin.append (fun j => p.1 (.inr j)) p.2)
  left_inv x := funext fun q => by
    rcases q with i | j
    · rfl
    · induction j using Fin.addCases <;> simp
  right_inv p := Prod.ext (funext fun q => by rcases q with i | j <;> simp)
    (funext fun j => by simp)

/-- The inclusion of a register in that with `n` further ancillas. -/
def widen (ι : Type*) (a n : ℕ) : ι ⊕ Fin a ↪ ι ⊕ Fin (a + n) :=
  ⟨Sum.map id (Fin.castAdd n), Function.injective_id.sumMap (Fin.castAdd_injective a n)⟩

/-- The matrix of an operator acting as before, the further ancillas idle. -/
def liftMatrix (n : ℕ) (M : Matrix (ι ⊕ Fin a → ZMod 2) (ι ⊕ Fin a → ZMod 2) ℂ) :
    Matrix (ι ⊕ Fin (a + n) → ZMod 2) (ι ⊕ Fin (a + n) → ZMod 2) ℂ :=
  (M ⊗ₖ (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ)).submatrix (split ι a n) (split ι a n)

/-- A unitary with further idle ancillas. -/
def liftUnitary (n : ℕ) :
    unitary (QubitSpace (ι ⊕ Fin a) →L[ℂ] QubitSpace (ι ⊕ Fin a)) →*
      unitary (QubitSpace (ι ⊕ Fin (a + n)) →L[ℂ] QubitSpace (ι ⊕ Fin (a + n))) where
  toFun U := ⟨Matrix.toEuclideanCLM (𝕜 := ℂ)
      (liftMatrix n ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
        (U : QubitSpace (ι ⊕ Fin a) →L[ℂ] QubitSpace (ι ⊕ Fin a)))),
    Unitary.map_mem _ (by
      set M := (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
        (U : QubitSpace (ι ⊕ Fin a) →L[ℂ] QubitSpace (ι ⊕ Fin a))
      have hM : star M * M = 1 ∧ M * star M = 1 := by
        constructor <;> apply EquivLike.injective
            (Matrix.toEuclideanCLM (n := ι ⊕ Fin a → ZMod 2) (𝕜 := ℂ)) <;>
          rw [map_mul, map_star, map_one, StarAlgEquiv.apply_symm_apply]
        exacts [Unitary.coe_star_mul_self U, Unitary.coe_mul_star_self U]
      rw [Unitary.mem_iff]
      simp only [liftMatrix, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.submatrix_mul_equiv,
        ← Matrix.mul_kronecker_mul] at hM ⊢
      simp [hM.1, hM.2])⟩
  map_one' := Subtype.ext (by simp [liftMatrix])
  map_mul' U V := Subtype.ext (by
    simp only [Submonoid.coe_mul]
    rw [← map_mul, map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm, liftMatrix, liftMatrix,
      liftMatrix, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, one_mul])

/-- A gate stays a gate on the same qubits. -/
theorem supportedOn_lift (n : ℕ) {S : Finset (ι ⊕ Fin a)}
    {U : unitary (QubitSpace (ι ⊕ Fin a) →L[ℂ] QubitSpace (ι ⊕ Fin a))}
    (h : SupportedOn S (U : QubitSpace (ι ⊕ Fin a) →L[ℂ] QubitSpace (ι ⊕ Fin a))) :
    SupportedOn (S.map (widen ι a n)) (liftUnitary n U :
      QubitSpace (ι ⊕ Fin (a + n)) →L[ℂ] QubitSpace (ι ⊕ Fin (a + n))) := by
  obtain ⟨h0, ht⟩ := (supportedOn_iff _ _).1 h
  have hfst : ∀ x : ι ⊕ Fin (a + n) → ZMod 2, (split ι a n x).1 = x ∘ widen ι a n := fun x =>
    funext fun q => by rcases q with i | j <;> rfl
  rw [supportedOn_iff]
  simp only [liftUnitary, MonoidHom.coe_mk, OneHom.coe_mk, StarAlgEquiv.symm_apply_apply,
    liftMatrix, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  refine ⟨fun x y hxy => ?_, fun x y t htS => ?_⟩
  · push Not at hxy
    obtain ⟨q, hq, hne⟩ := hxy
    rcases q with i | j
    · rw [h0 _ _ fun e => hne ?_, zero_mul]
      have hi : (Sum.inl i : ι ⊕ Fin a) ∉ S := fun hi =>
        hq (Finset.mem_map.2 ⟨_, hi, rfl⟩)
      simpa [hfst, widen] using e _ hi
    · induction j using Fin.addCases with
      | left j =>
        rw [h0 _ _ fun e => hne ?_, zero_mul]
        have hj : (Sum.inr j : ι ⊕ Fin a) ∉ S := fun hj =>
          hq (Finset.mem_map.2 ⟨_, hj, rfl⟩)
        simpa [hfst, widen] using e _ hj
      | right j =>
        rw [if_neg fun e => hne (congrFun e j), mul_zero]
  · have h1 : ∀ u : ι ⊕ Fin (a + n) → ZMod 2,
        (split ι a n (u + t)).1 = (split ι a n u).1 + (split ι a n t).1 := fun u => by
      simp only [hfst]; rfl
    have h2 : ∀ u : ι ⊕ Fin (a + n) → ZMod 2,
        (split ι a n (u + t)).2 = (split ι a n u).2 + (split ι a n t).2 := fun u => rfl
    have hts : ∀ q ∈ S, (split ι a n t).1 q = 0 := fun q hq => by
      rw [hfst]
      exact htS _ (Finset.mem_map_of_mem _ hq)
    simp only [h1, h2, ht _ _ _ hts, add_left_inj]

/-- A circuit stays a circuit of the same depth. -/
theorem isTwoQubitCircuit_lift (n : ℕ) {d : ℕ}
    {U : unitary (QubitSpace (ι ⊕ Fin a) →L[ℂ] QubitSpace (ι ⊕ Fin a))}
    (h : IsTwoQubitCircuit d U) : IsTwoQubitCircuit d (liftUnitary n U) := by
  obtain ⟨L, hL, rfl⟩ := h
  refine ⟨fun j => liftUnitary n (L j), fun j => ?_, ?_⟩
  · obtain ⟨m, g, A, hd, hA, hs, hg⟩ := hL j
    refine ⟨m, fun i => liftUnitary n (g i), fun i => (A i).map (widen ι a n),
      fun i k hik => Finset.disjoint_map _ |>.2 (hd hik), fun i => by simpa using hA i,
      fun i => supportedOn_lift n (hs i), ?_⟩
    show liftUnitary n (L j) = _
    rw [hg, map_list_prod, List.map_ofFn]
    rfl
  · rw [map_list_prod, List.map_reverse, List.map_ofFn]
    rfl

/-- One layer of controlled negations copies the physical qubits onto the new ancillas, and one
circuit of one more layer leaves the amplitude `ψ (x, z)` at `(x, z, x)` and `0` elsewhere. -/
theorem exists_copy {d : ℕ} {U : unitary (QubitSpace (ι ⊕ Fin a) →L[ℂ] QubitSpace (ι ⊕ Fin a))}
    (h : IsTwoQubitCircuit d U) (e : Fin n ≃ ι) :
    ∃ U' : unitary (QubitSpace (ι ⊕ Fin (a + n)) →L[ℂ] QubitSpace (ι ⊕ Fin (a + n))),
      IsTwoQubitCircuit (d + 1) U' ∧ ∀ x z w,
        ((U' : QubitSpace (ι ⊕ Fin (a + n)) →L[ℂ] QubitSpace (ι ⊕ Fin (a + n)))
          (EuclideanSpace.single 0 1)).ofLp (Sum.elim x (Fin.append z w)) =
        if w = x ∘ e then ((U : QubitSpace (ι ⊕ Fin a) →L[ℂ] QubitSpace (ι ⊕ Fin a))
          (EuclideanSpace.single 0 1)).ofLp (Sum.elim x z) else 0 := by
  have hne : ∀ j : Fin n, (Sum.inr (Fin.natAdd a j) : ι ⊕ Fin (a + n)) ≠ Sum.inl (e j) :=
    fun j => Sum.inr_ne_inl
  set g : Fin n → unitary (QubitSpace (ι ⊕ Fin (a + n)) →L[ℂ] QubitSpace (ι ⊕ Fin (a + n))) :=
    fun j => permUnitary (cnot (hne j)) with hg
  have hprod : ∀ l : List (Fin n), ∀ (φ : QubitSpace (ι ⊕ Fin (a + n))) (x),
      (((l.map g).prod : unitary _) : QubitSpace (ι ⊕ Fin (a + n)) →L[ℂ]
          QubitSpace (ι ⊕ Fin (a + n))) φ x =
        φ.ofLp
          (x + (l.map fun j => Pi.single (Sum.inr (Fin.natAdd a j)) (x (.inl (e j)))).sum) := by
    intro l
    induction l with
    | nil => intro φ x; simp
    | cons j l ih =>
      intro φ x
      rw [List.map_cons, List.prod_cons, Submonoid.coe_mul, mul_apply_eq_comp, hg,
        permUnitary_apply, ← hg, ih, List.map_cons, List.sum_cons, cnot_apply, add_assoc]
      simp
  have hlayer : IsTwoQubitLayer ((List.finRange n).map g).prod := by
    refine ⟨n, g, fun j => {Sum.inr (Fin.natAdd a j), Sum.inl (e j)}, fun i j hij => ?_,
      fun j => Finset.card_le_two, fun j => ?_, by rw [List.ofFn_eq_map]⟩
    · simp [e.injective.ne hij.symm, (Fin.natAdd_injective n a).ne hij.symm]
    · refine supportedOn_permUnitary _ _ (fun x k hk => ?_) fun x t ht => ?_
      · rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [cnot_apply, hk.1]
      · simp [cnot_apply, ht (Sum.inl (e j)) (by simp), add_right_comm]
  refine ⟨((List.finRange n).map g).prod * liftUnitary n U, ?_, fun x z w => ?_⟩
  · obtain ⟨L, hL, hU⟩ := isTwoQubitCircuit_lift n h
    refine ⟨Fin.snoc L ((List.finRange n).map g).prod, fun j => ?_, ?_⟩
    · induction j using Fin.lastCases with
      | last => simpa using hlayer
      | cast j => simpa using hL j
    · rw [hU, List.ofFn_succ_last, List.reverse_append, List.prod_append]
      simp
  · rw [Submonoid.coe_mul, mul_apply_eq_comp, hprod, ← List.ofFn_eq_map, List.sum_ofFn]
    simp only [liftUnitary, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.ofLp_toEuclideanCLM,
      PiLp.ofLp_single, Matrix.mulVec_single_one, Matrix.col_apply, liftMatrix,
      Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    set y : ι ⊕ Fin (a + n) → ZMod 2 := Sum.elim x (Fin.append z w) +
      ∑ j, Pi.single (Sum.inr (Fin.natAdd a j)) (Sum.elim x (Fin.append z w) (.inl (e j)))
    have h1 : (split ι a n y).1 = Sum.elim x z := funext fun q => by
      rcases q with i | j
      · simp [split, y, Finset.sum_apply]
      · have hj : ∀ k : Fin n, Fin.castAdd n j ≠ Fin.natAdd a k := fun k h => by
          have := congrArg Fin.val h
          simp at this
          have := j.2
          omega
        simp [split, y, Finset.sum_apply, Pi.single_apply, hj]
    have h2 : (split ι a n y).2 = w + x ∘ e := funext fun j => by
      simp [split, y, Finset.sum_apply, Pi.single_apply]
    have h0 : split ι a n 0 = (0, 0) := Prod.ext (funext fun q => by
      rcases q with i | j <;> rfl) rfl
    rw [h1, h2, h0]
    have heq : w + x ∘ e = 0 ↔ w = x ∘ e := by
      rw [add_eq_zero_iff_eq_neg, ZModModule.neg_eq_self]
    simp only [heq]
    by_cases hw : w = x ∘ e
    swap
    · rw [if_neg hw, if_neg hw, mul_zero]
    rw [if_pos hw, if_pos hw, mul_one]
    conv_rhs => rw [← StarAlgEquiv.apply_symm_apply (Matrix.toEuclideanCLM (𝕜 := ℂ))
      (U : QubitSpace (ι ⊕ Fin a) →L[ℂ] QubitSpace (ι ⊕ Fin a))]
    rw [Matrix.ofLp_toEuclideanCLM, PiLp.ofLp_single, Matrix.mulVec_single_one, Matrix.col_apply]

end Quantum.Reach
