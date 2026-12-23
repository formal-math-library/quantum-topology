import Canon.Lemmas.QuantumGroup.FreeOrthogonal.Kernel
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.TLGraph
import Mathlib.Data.Matrix.Basis

/-!
# The irreducible pieces of the tensor powers of a cup datum

The common kernel of all contractions in the `k`-th tensor power of `ℂⁿ` plays the part of the
spin `k/2` representation of `SU(2)`. We show that Temperley–Lieb operators act between two such
pieces by zero or by a scalar, that the projection onto each piece is a Temperley–Lieb operator,
and that the piece `k + 1` tensored with `ℂⁿ` is the orthogonal sum of the pieces `k + 2` and `k`.

## Main definitions

* `FreeOrth.spinDim`, `FreeOrth.spinIso`: dimension and isometric parametrisation of the piece.
* `FreeOrth.addFactor`: a matrix tensored with the identity of one more factor on the right.

## Main results

* `FreeOrth.spinIso_TL_spinIso`: the Schur lemma for the pieces.
* `FreeOrth.exists_spin_succ_decomp`: the decomposition of the piece `k + 1` tensored with `ℂⁿ`.
* `FreeOrth.spinDim_add_of_pos`, `FreeOrth.spinDim_pos`: the dimensions.
-/

namespace FreeOrth

open Matrix CupData Polynomial
open scoped Kronecker

variable {n k l m : ℕ} {ι κ : Type*}

variable {D : CupData n}

/-- A polynomial in a Temperley–Lieb operator is one. -/
theorem aeval_mem_TL {x : TMat n k k} (hx : x ∈ TL D k k) (p : ℂ[X]) : aeval x p ∈ TL D k k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial r a =>
    rw [aeval_monomial, ← Algebra.smul_def]
    refine (TL D k k).smul_mem a ?_
    induction r with
    | zero => rw [pow_zero]; exact TLPair.one k
    | succ r ih => rw [pow_succ]; exact TLPair.comp ih hx

/-- The piece killed by all contractions has an isometric parametrisation whose range projection
is a Temperley–Lieb operator. -/
theorem exists_spin (D : CupData n) (k : ℕ) :
    ∃ (d : ℕ) (W : Matrix (Fin k → Fin n) (Fin d) ℂ),
      Wᴴ * W = 1 ∧ Killed D W ∧ W * Wᴴ ∈ TL D k k ∧
        ∀ v : (Fin k → Fin n) → ℂ,
          (∀ (p : ℕ) (h : p + 2 = k) (i : Fin (p + 1)),
            (castM rfl h (D.cupAt i))ᴴ *ᵥ v = 0) → (W * Wᴴ) *ᵥ v = v := by
  rcases lt_or_ge k 2 with hk | hk
  · obtain ⟨d, W, p, hW, -, hp, hker⟩ := exists_commonKernel (m := Fin k → Fin n)
      (ι := Fin 0) (r := fun _ => Fin 0) (fun i => i.elim0)
    refine ⟨d, W, hW, Killed.of_lt_two W hk, ?_, fun v _ => hker v fun i => i.elim0⟩
    rw [hp]
    refine aeval_mem_TL ?_ p
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact zero_mem _
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    obtain ⟨d, W, p, hW, hkill, hp, hker⟩ :=
      exists_commonKernel (fun i : Fin (m + 1) => (D.cupAt i)ᴴ)
    refine ⟨d, W, hW, (killed_add_two_iff _).2 hkill, ?_, fun v hv => hker v fun i => ?_⟩
    · rw [hp]
      refine aeval_mem_TL (Submodule.sum_mem _ fun i _ => ?_) p
      rw [conjTranspose_conjTranspose]
      exact TLPair.comp (cupAt_mem_TL D i) (TLPair.adjoint (cupAt_mem_TL D i))
    · simpa using hv m rfl i

/-- The dimension of the piece killed by all contractions in the `k`-th tensor power. -/
noncomputable def spinDim (D : CupData n) (k : ℕ) : ℕ := (exists_spin D k).choose

/-- An isometry onto the piece killed by all contractions in the `k`-th tensor power. -/
noncomputable def spinIso (D : CupData n) (k : ℕ) :
    Matrix (Fin k → Fin n) (Fin (spinDim D k)) ℂ :=
  (exists_spin D k).choose_spec.choose

/-- The parametrisation is isometric. -/
theorem spinIso_isometry (D : CupData n) (k : ℕ) : (spinIso D k)ᴴ * spinIso D k = 1 :=
  (exists_spin D k).choose_spec.choose_spec.1

/-- The parametrised columns are killed. -/
theorem killed_spinIso (D : CupData n) (k : ℕ) : Killed D (spinIso D k) :=
  (exists_spin D k).choose_spec.choose_spec.2.1

/-- The projection onto the piece is a Temperley–Lieb operator. -/
theorem spinProj_mem_TL (D : CupData n) (k : ℕ) : spinIso D k * (spinIso D k)ᴴ ∈ TL D k k :=
  (exists_spin D k).choose_spec.choose_spec.2.2.1

/-- The projection fixes every killed column. -/
theorem spinProj_mul {V : Matrix (Fin k → Fin n) ι ℂ} (hV : Killed D V) :
    spinIso D k * (spinIso D k)ᴴ * V = V := by
  ext I a
  have h := (exists_spin D k).choose_spec.choose_spec.2.2.2 (fun J => V J a) fun p h i =>
    funext fun J => congrFun (congrFun (hV p h i) J) a
  exact congrFun h I

/-- A Temperley–Lieb operator acts on a piece by a scalar. -/
theorem spinIso_TL_spinIso {x : TMat n k k} (hx : x ∈ TL D k k) :
    ∃ z : ℂ, (spinIso D k)ᴴ * x * spinIso D k = z • 1 := by
  obtain ⟨z, hz⟩ := TL.exists_scalar (ι := Fin (spinDim D k)) (ι' := Fin (spinDim D k)) hx
  exact ⟨z, by rw [hz _ _ (killed_spinIso D k) (killed_spinIso D k), spinIso_isometry]⟩

/-- A matrix tensored with the identity of one more factor on the right. -/
def addFactor (V : Matrix (Fin k → Fin n) ι ℂ) :
    Matrix (Fin (k + 1) → Fin n) (ι × Fin n) ℂ :=
  Matrix.of fun I a => if I (Fin.last k) = a.2 then V (Fin.init I) a.1 else 0

/-- A sum over multi-indices of length `k + 1`, split at the last place. -/
theorem sum_snoc {M : Type*} [AddCommMonoid M] (f : (Fin (k + 1) → Fin n) → M) :
    ∑ I, f I = ∑ s : Fin n, ∑ J : Fin k → Fin n, f (Fin.snoc J s) := by
  rw [← (Fin.snocEquiv fun _ => Fin n).sum_comp f, Fintype.sum_prod_type]
  rfl

/-- Tensored matrices compose as Kronecker products. -/
theorem addFactor_conjTranspose_mul (V : Matrix (Fin k → Fin n) ι ℂ)
    (W : Matrix (Fin k → Fin n) κ ℂ) :
    (addFactor V)ᴴ * addFactor W = (Vᴴ * W) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext a b
  rw [Matrix.mul_apply, sum_snoc]
  simp [addFactor, Matrix.mul_apply, Matrix.one_apply, Fin.init_snoc, eq_comm]
  by_cases h : a.2 = b.2 <;> simp [h]

/-- The range of a tensored matrix. -/
theorem addFactor_mul_conjTranspose [Fintype ι] (V : Matrix (Fin k → Fin n) ι ℂ) :
    addFactor V * (addFactor V)ᴴ = tens (V * Vᴴ) (1 : TMat n 1 1) := by
  ext I J
  rw [Matrix.mul_apply, Fintype.sum_prod_type, tens_apply]
  have hI : (fun i => I (Fin.castAdd 1 i)) = Fin.init I := rfl
  have hJ : (fun i => J (Fin.castAdd 1 i)) = Fin.init J := rfl
  rw [hI, hJ, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have key : ((fun i => I (Fin.natAdd k i)) = fun i : Fin 1 => J (Fin.natAdd k i)) ↔
      I (Fin.last k) = J (Fin.last k) := by
    refine ⟨fun h => congrFun h 0, fun h => funext fun i => ?_⟩
    rw [Subsingleton.elim i 0]; exact h
  simp [addFactor, Matrix.one_apply, key]
  by_cases h : I (Fin.last k) = J (Fin.last k) <;> simp [h, Ne.symm]

/-- An insertion away from the last place commutes with adding a factor. -/
theorem ins_snoc {α : Type*} (i : Fin (k + 1)) (J : Fin k → α) (a b s : α) :
    ins (⟨i, by omega⟩ : Fin (k + 2)) (Fin.snoc J s) a b = Fin.snoc (ins i J a b) s := by
  funext p
  have := i.isLt
  induction p using Fin.lastCases with
  | last => simp [ins, Fin.snoc]; grind
  | cast p => simp [ins, Fin.snoc]; grind

/-- The last slice of a killed piece is killed. -/
theorem Killed.slice {V : Matrix (Fin (k + 1) → Fin n) ι ℂ} (hV : Killed D V) (s : Fin n) :
    Killed D (Matrix.of fun J a => V (Fin.snoc J s) a) := by
  intro p h i
  subst h
  rw [castM_rfl]
  ext J a
  have h0 := congrFun
    (congrFun ((killed_add_two_iff (p := p + 1) _).1 hV ⟨i, by omega⟩) (Fin.snoc J s)) a
  rw [capAt_mul_apply] at h0
  rw [capAt_mul_apply]
  simp only [ins_snoc, Matrix.zero_apply] at h0
  simpa only [Matrix.of_apply, Matrix.zero_apply] using h0

/-- The projection on all factors but the last fixes a killed piece. -/
theorem tens_spinProj_mul {V : Matrix (Fin (k + 1) → Fin n) ι ℂ} (hV : Killed D V) :
    tens (spinIso D k * (spinIso D k)ᴴ) (1 : TMat n 1 1) * V = V := by
  ext I a
  obtain ⟨I, s, rfl⟩ : ∃ J s, I = Fin.snoc J s :=
    ⟨_, _, (Fin.snoc_init_self I).symm⟩
  have h := congrFun (congrFun (spinProj_mul (hV.slice s)) I) a
  rw [Matrix.mul_apply] at h ⊢
  rw [sum_snoc, Finset.sum_eq_single s]
  · refine Eq.trans (Finset.sum_congr rfl fun J _ => ?_) h
    have e : ∀ (K : Fin k → Fin n) (i : Fin 1),
        (Fin.snoc K s : Fin (k + 1) → Fin n) (Fin.natAdd k i) = s := fun K i => by
      rw [Subsingleton.elim i 0]; exact Fin.snoc_last (α := fun _ => Fin n) s K
    have e' : ∀ (K : Fin k → Fin n),
        (fun i => (Fin.snoc K s : Fin (k + 1) → Fin n) (Fin.castAdd 1 i)) = K := fun K =>
      funext fun i => Fin.snoc_castSucc (α := fun _ => Fin n) s K i
    have e'' : (fun i : Fin 1 => (Fin.snoc I s : Fin (k + 1) → Fin n) (Fin.natAdd k i)) =
        fun i => (Fin.snoc J s : Fin (k + 1) → Fin n) (Fin.natAdd k i) :=
      funext fun i => (e I i).trans (e J i).symm
    simp [tens_apply, e', e'', Matrix.one_apply]
  · intro t _ hts
    refine Finset.sum_eq_zero fun J _ => ?_
    have e : ¬((fun i => (Fin.snoc I s : Fin (k + 1) → Fin n) (Fin.natAdd k i)) =
        fun i : Fin 1 => (Fin.snoc J t : Fin (k + 1) → Fin n) (Fin.natAdd k i)) := fun h =>
      hts ((Fin.snoc_last (α := fun _ => Fin n) s I).symm.trans
        ((congrFun h 0).trans (Fin.snoc_last (α := fun _ => Fin n) t J))).symm
    simp [tens_apply, e]
  · simp

/-- The contractions away from the last place kill a killed piece with a factor added. -/
theorem capAt_addFactor {V : Matrix (Fin (k + 2) → Fin n) ι ℂ} (hV : Killed D V)
    (i : Fin (k + 1)) : (D.cupAt (⟨i, by omega⟩ : Fin (k + 2)))ᴴ * addFactor V = 0 := by
  ext J a
  obtain ⟨J, s, rfl⟩ : ∃ J' s, J = Fin.snoc J' s :=
    ⟨_, _, (Fin.snoc_init_self J).symm⟩
  have h := congrFun (congrFun ((killed_add_two_iff _).1 hV i) J) a.1
  rw [capAt_mul_apply] at h ⊢
  simp only [ins_snoc, addFactor, Matrix.of_apply, Fin.snoc_last, Fin.init_snoc]
  by_cases hs : s = a.2
  · simpa [hs] using h
  · simp [hs]

/-- Two insertions at distant places commute. -/
theorem ins_ins_comm {α : Type*} {J : Fin k → α} {a b c d : α} (i : Fin (k + 1))
    (j : Fin (k + 3)) (i' : Fin (k + 3)) (j' : Fin (k + 1)) (hi : (i' : ℕ) = i)
    (hj : (j' : ℕ) + 2 = j) (hij : (i : ℕ) + 2 ≤ j) :
    ins j (ins i J a b) c d = ins i' (ins j' J c d) a b := by
  funext p
  have hp := p.isLt
  have hj' := j.isLt
  rcases lt_trichotomy (p : ℕ) i with h | h | h
  · simp only [ins, hi]
    grind
  · simp only [ins, hi]
    grind
  · rcases lt_or_ge (p : ℕ) j with h' | h'
    · simp only [ins, hi]
      grind
    · rcases lt_or_ge (p : ℕ) (j + 2) with h'' | h''
      · simp only [ins, hi]
        grind
      · have e : (p : ℕ) - 2 - 2 = p - 4 := by omega
        simp only [ins, hi]
        grind

/-- Two contractions at distant places commute. -/
theorem capAt_capAt_comm (Y : Matrix (Fin (k + 4) → Fin n) ι ℂ) (i : Fin (k + 1))
    (j : Fin (k + 3)) (i' : Fin (k + 3)) (j' : Fin (k + 1)) (hi : (i' : ℕ) = i)
    (hj : (j' : ℕ) + 2 = j) (hij : (i : ℕ) + 2 ≤ j) :
    (D.cupAt i)ᴴ * ((D.cupAt j)ᴴ * Y) = (D.cupAt j')ᴴ * ((D.cupAt i')ᴴ * Y) := by
  ext J K
  simp only [capAt_mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  rw [ins_ins_comm i j i' j' hi hj hij]
  ring

/-- The last contraction maps the piece `m + 1` with a factor added into the piece `m`. -/
theorem killed_capAt_addFactor (V : Matrix (Fin (m + 1) → Fin n) ι ℂ) (hV : Killed D V) :
    Killed D ((D.cupAt (Fin.last m))ᴴ * addFactor V) := by
  intro p h i
  subst h
  rw [castM_rfl, capAt_capAt_comm _ i (Fin.last _) ⟨i, by omega⟩ (Fin.last p) rfl (by simp)
    (by simp; omega)]
  rw [show (⟨(i : ℕ), _⟩ : Fin (p + 3)) = ⟨((⟨i, by omega⟩ : Fin (p + 2)) : ℕ), by omega⟩ from
      rfl,
    capAt_addFactor hV, Matrix.mul_zero]

/-- The matrix of a cup datum is injective on row vectors. -/
theorem eq_zero_of_forall_sum_mat {c : Fin n → ℂ}
    (h : ∀ s, ∑ a, star (D.mat a s) * c a = 0) : c = 0 := by
  funext a
  have key : ∑ b, ((D.beta : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) b a * c b = 0 := by
    rw [← D.conj_mul]
    simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    simp only [starRingEnd_apply, mul_right_comm _ (D.mat s a)]
    rw [← Finset.sum_mul, h s, zero_mul]
  simpa [Matrix.one_apply, D.beta_ne] using key

/-- When the last contraction kills the piece `m + 1` with a factor added, the piece is zero. -/
theorem eq_zero_of_capAt_addFactor {V : Matrix (Fin (m + 1) → Fin n) ι ℂ}
    (h : (D.cupAt (Fin.last m))ᴴ * addFactor V = 0) : V = 0 := by
  ext I a
  obtain ⟨J, s, rfl⟩ : ∃ J s, I = Fin.snoc J s :=
    ⟨_, _, (Fin.snoc_init_self I).symm⟩
  refine congrFun (eq_zero_of_forall_sum_mat (D := D)
    (c := fun t => V (Fin.snoc J t) a) fun r => ?_) s
  have h0 := congrFun (congrFun h J) (a, r)
  rw [capAt_mul_apply] at h0
  have e₁ : ∀ x b : Fin n, ins (Fin.last m) J x b (Fin.last (m + 1)) = b := fun x b => by
    simp [ins]
  have e₂ : ∀ x b : Fin n, Fin.init (ins (Fin.last m) J x b) = Fin.snoc J x := fun x b => by
    funext p
    induction p using Fin.lastCases with
    | last => simp [ins, Fin.init]
    | cast p => simp [ins, Fin.init]
  simpa [addFactor, e₁, e₂] using h0

/-- The last contraction sends the piece `m + 1` with a factor added onto a scalar multiple of a
co-isometry onto the piece `m`. -/
theorem exists_spinCap_mul_conjTranspose (D : CupData n) (m : ℕ) :
    ∃ z : ℂ,
      ((spinIso D m)ᴴ * ((D.cupAt (Fin.last m))ᴴ * addFactor (spinIso D (m + 1)))) *
        ((spinIso D m)ᴴ * ((D.cupAt (Fin.last m))ᴴ * addFactor (spinIso D (m + 1))))ᴴ = z • 1 ∧
      (0 < spinDim D (m + 1) → 0 < spinDim D m → z ≠ 0) := by
  set W := spinIso D m with hW
  set S := addFactor (spinIso D (m + 1)) with hS
  set C := D.cupAt (Fin.last m) with hC
  obtain ⟨z, hz⟩ := spinIso_TL_spinIso (D := D) (k := m)
    (x := Cᴴ * (tens (spinIso D (m + 1) * (spinIso D (m + 1))ᴴ) (1 : TMat n 1 1) * C))
    (TLPair.comp (TLPair.adjoint (cupAt_mem_TL D _))
      (TLPair.comp (TLPair.tensor (spinProj_mem_TL D (m + 1)) (.one 1)) (cupAt_mem_TL D _)))
  refine ⟨z, ?_, fun h₁ h₀ hz0 => ?_⟩
  · rw [← hz, ← addFactor_mul_conjTranspose]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, hS, hW]
  · open scoped ComplexOrder in
    have hG : Wᴴ * (Cᴴ * S) = 0 := by
      rw [← conjTranspose_eq_zero, ← Matrix.conjTranspose_mul_self_eq_zero,
        conjTranspose_conjTranspose]
      rw [← addFactor_mul_conjTranspose] at hz
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, hS, hW] at hz ⊢
      rw [hz, hz0, zero_smul]
    have hg : Cᴴ * S = 0 := by
      rw [← spinProj_mul (killed_capAt_addFactor _ (killed_spinIso D (m + 1))), Matrix.mul_assoc,
        hG, Matrix.mul_zero]
    have h := congrFun (congrFun (spinIso_isometry D (m + 1)) ⟨0, h₁⟩) ⟨0, h₁⟩
    rw [eq_zero_of_capAt_addFactor hg] at h
    simp at h

/-- The piece `m + 1` tensored with `ℂⁿ` splits into the piece `m + 2` and, through a
Temperley–Lieb operator, the piece `m`, provided the last two pieces are nonzero. -/
theorem exists_spin_succ_decomp (D : CupData n) (m : ℕ) (h₁ : 0 < spinDim D (m + 1))
    (h₀ : 0 < spinDim D m) :
    ∃ (U : Matrix (Fin (spinDim D (m + 1)) × Fin n) (Fin (spinDim D (m + 2))) ℂ)
      (V : Matrix (Fin (spinDim D (m + 1)) × Fin n) (Fin (spinDim D m)) ℂ),
      Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ Uᴴ * V = 0 ∧ U * Uᴴ + V * Vᴴ = 1 ∧
      addFactor (spinIso D (m + 1)) * U = spinIso D (m + 2) ∧
      ∃ x ∈ TL D m (m + 2), addFactor (spinIso D (m + 1)) * V = x * spinIso D m := by
  obtain ⟨z, hz, hz0⟩ := exists_spinCap_mul_conjTranspose D m
  set S := addFactor (spinIso D (m + 1)) with hS
  set C := D.cupAt (Fin.last m) with hC
  set G := (spinIso D m)ᴴ * (Cᴴ * S) with hG
  have hSS : Sᴴ * S = 1 := by
    rw [hS, addFactor_conjTranspose_mul, spinIso_isometry, one_kronecker_one]
  have hSP : S * Sᴴ = tens (spinIso D (m + 1) * (spinIso D (m + 1))ᴴ) (1 : TMat n 1 1) :=
    addFactor_mul_conjTranspose _
  have hPW : S * Sᴴ * spinIso D (m + 2) = spinIso D (m + 2) := by
    rw [hSP]; exact tens_spinProj_mul (killed_spinIso D (m + 2))
  obtain ⟨μ, hμ, hVV⟩ := exists_smul_isometry (M := Gᴴ)
    (by rw [conjTranspose_conjTranspose, hz]) (hz0 h₁ h₀)
  set V := μ • Gᴴ with hV
  set U := Sᴴ * spinIso D (m + 2) with hU
  have hUV : Uᴴ * V = 0 := by
    rw [hV, Matrix.mul_smul, smul_eq_zero]
    refine Or.inr ?_
    rw [← conjTranspose_eq_zero, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose, hU, hG]
    have : Cᴴ * spinIso D (m + 2) = 0 := by
      simpa using (killed_spinIso D (m + 2)) m rfl (Fin.last m)
    simp only [Matrix.mul_assoc] at hPW ⊢
    rw [hPW, this, Matrix.mul_zero]
  have hUU : Uᴴ * U = 1 := by
    rw [hU, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc S, hPW, spinIso_isometry]
  have hGV : G * V * Vᴴ = G := by
    have hV' : Vᴴ = star μ • G := by rw [hV, conjTranspose_smul, conjTranspose_conjTranspose]
    have : G * V * Vᴴ = (Vᴴ * V) * G := by
      rw [hV', hV]
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, mul_comm]
    rw [this, hVV, Matrix.one_mul]
  set Q := 1 - V * Vᴴ with hQ
  have hspin : Killed D (S * Q) := by
    rw [killed_add_two_iff]
    intro i
    rcases Nat.lt_or_ge i m with hi | hi
    · obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
      rw [← Matrix.mul_assoc, show i = (⟨((⟨i, hi⟩ : Fin (p + 1)) : ℕ), by omega⟩ : Fin (p + 2))
        from rfl, hS, capAt_addFactor (killed_spinIso D (p + 2)), Matrix.zero_mul]
    · obtain rfl : i = Fin.last m := Fin.ext (by simp; omega)
      have hg := spinProj_mul (killed_capAt_addFactor _ (killed_spinIso D (m + 1)))
      rw [Matrix.mul_assoc] at hg
      rw [← Matrix.mul_assoc, ← hC, ← hg, Matrix.mul_assoc, ← hG, hQ, Matrix.mul_sub,
        ← Matrix.mul_assoc G, hGV, Matrix.mul_one, sub_self, Matrix.mul_zero]
  have hUQ : U * Uᴴ * Q = Q := by
    have := congrArg (Sᴴ * ·) (spinProj_mul hspin)
    simp only [← Matrix.mul_assoc, hSS, Matrix.one_mul] at this
    rw [hU, conjTranspose_mul, conjTranspose_conjTranspose]
    simpa only [← Matrix.mul_assoc] using this
  have hQU : Q * U = U := by
    rw [hQ, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
      show Vᴴ * U = 0 by simpa using congrArg conjTranspose hUV, Matrix.mul_zero, sub_zero]
  have hQh : Qᴴ = Q := by simp [hQ]
  have hQU' : U * Uᴴ = Q := by
    have := congrArg conjTranspose hUQ
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hQh,
      ← Matrix.mul_assoc, hQU] at this
    exact this
  refine ⟨U, V, hUU, hVV, hUV, by rw [hQU', hQ, sub_add_cancel],
    by rw [hU, ← Matrix.mul_assoc, hPW], μ • (S * Sᴴ * C), ?_, ?_⟩
  · rw [hSP]
    exact (TL D m (m + 2)).smul_mem μ
      (TLPair.comp (TLPair.tensor (spinProj_mem_TL D (m + 1)) (.one 1)) (cupAt_mem_TL D _))
  · rw [hV, hG]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc]

/-- With fewer than two factors the piece is everything. -/
theorem spinProj_eq_one (D : CupData n) (hk : k < 2) :
    spinIso D k * (spinIso D k)ᴴ = 1 := by
  have h := spinProj_mul (D := D) (Killed.of_lt_two (1 : TMat n k k) hk)
  rwa [Matrix.mul_one] at h

/-- The dimensions of the first two pieces. -/
theorem spinDim_of_lt_two (D : CupData n) (hk : k < 2) : spinDim D k = n ^ k := by
  have := congrArg Matrix.trace (spinProj_eq_one D hk)
  rw [Matrix.trace_mul_comm, spinIso_isometry, Matrix.trace_one, Matrix.trace_one] at this
  simpa using (by exact_mod_cast this :
    Fintype.card (Fin (spinDim D k)) = Fintype.card (Fin k → Fin n))

/-- The recursion of the dimensions, for nonzero pieces. -/
theorem spinDim_add_of_pos (D : CupData n) (m : ℕ) (h₁ : 0 < spinDim D (m + 1))
    (h₀ : 0 < spinDim D m) :
    spinDim D (m + 2) + spinDim D m = spinDim D (m + 1) * n := by
  obtain ⟨U, V, hU, hV, -, hsum, -⟩ := exists_spin_succ_decomp D m h₁ h₀
  simpa using card_add_card_eq hU hV hsum

/-- For `2 ≤ n` the dimensions strictly increase. -/
theorem spinDim_strictMono (D : CupData n) (hn : 2 ≤ n) : StrictMono (spinDim D) := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  suffices H : 0 < spinDim D m ∧ spinDim D m < spinDim D (m + 1) from H.2
  induction m with
  | zero =>
    rw [spinDim_of_lt_two D (by omega), spinDim_of_lt_two D (by omega)]
    simp
    omega
  | succ m ih =>
    have h : spinDim D (m + 1 + 1) + spinDim D m = spinDim D (m + 1) * n :=
      spinDim_add_of_pos D m (by omega) ih.1
    refine ⟨by omega, ?_⟩
    have h2 : spinDim D (m + 1) * 2 ≤ spinDim D (m + 1) * n := Nat.mul_le_mul_left _ hn
    omega

/-- For `2 ≤ n` every piece is nonzero. -/
theorem spinDim_pos (D : CupData n) (hn : 2 ≤ n) (k : ℕ) : 0 < spinDim D k := by
  have h0 : spinDim D 0 = 1 := by simpa using spinDim_of_lt_two D (k := 0) (by omega)
  have := (spinDim_strictMono D hn).monotone (Nat.zero_le k)
  omega

end FreeOrth
