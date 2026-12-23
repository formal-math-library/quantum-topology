/-
Weighted products of the entries on the line of complex numbers, all of whose vectors are odd,
or all of whose vectors are even.
-/
import Canon.Lemmas.OpenClosedTFT.ScalarTheory

/-!
# Weighted products of the entries on the odd line

Families of products which are not those of a theory, for the tests of the permutation symmetry
axiom of open-closed topological field theories.  Every state space is the line `ℂ`, and the
product of a surface is a multiple of the product of the entries,
`x₁ ⊗ ⋯ ⊗ x_m ↦ (x₁ ⋯ x_m) • 1 ⊗ ⋯ ⊗ 1`, by a weight which depends on the numbers of string
boundaries or on the sector of the first incoming one.

## Main definitions

* `OpenClosedTopologicalFieldTheory.oddGrading V`: the grading all of whose vectors are odd.
* `OpenClosedTopologicalFieldTheory.endWeight u v m n`: a weight which depends on whether the
  numbers `m` and `n` of incoming and outgoing string boundaries are below two.
* `OpenClosedTopologicalFieldTheory.firstSectorWeight s w a`: the weight `w` when the first
  incoming string boundary is of the sector `s`, and `1` otherwise.
* `OpenClosedTopologicalFieldTheory.mixedWeight s w a b`: the same weight when some outgoing
  string boundary is open, and `1` otherwise.
* `OpenClosedTopologicalFieldTheory.cyclicWeight s w a`: the weight `w` when the sectors of the
  incoming string boundaries are a cyclic shift of three given sectors, and `1` otherwise.
* `OpenClosedTopologicalFieldTheory.orderWeight w a inc`: the weight `w` when the incoming
  string boundaries are three open ones listed in a cyclic shift of the order of their places
  among the pieces of the boundary, and `1` otherwise.

## Main statements

* `OpenClosedTopologicalFieldTheory.koszulSign_of_lt_two`: fewer than two vectors are permuted
  without a sign.
* `OpenClosedTopologicalFieldTheory.scalarProduct_comp_gradedReindex_odd`,
  `OpenClosedTopologicalFieldTheory.gradedReindex_odd_comp_scalarProduct`: the product of the
  entries of fewer than two odd vectors does not see a permutation.
* `OpenClosedTopologicalFieldTheory.isCyclicShift_comp_iff`,
  `OpenClosedTopologicalFieldTheory.isCyclicallyIncreasing_comp_iff`: the permutations to which
  the symmetry axiom applies keep the cyclic shifts of three open sectors, and of the places of
  three open string boundaries.
-/

noncomputable section

namespace OpenClosedTopologicalFieldTheory

open TensorProduct

/-- The grading of a space all of whose vectors are odd. -/
def oddGrading (V : Type) [AddCommGroup V] [Module ℂ V] : SuperVectorSpace ℂ V where
  part e := if e = 0 then ⊥ else ⊤
  isCompl := by
    simp only [if_true, show (1 : ZMod 2) ≠ 0 by decide, if_false]
    exact isCompl_bot_top

/-- Every vector is odd for the grading all of whose vectors are odd. -/
theorem mem_oddGrading_one {V : Type} [AddCommGroup V] [Module ℂ V] (x : V) :
    x ∈ (oddGrading V).part 1 := by
  simp only [oddGrading, show (1 : ZMod 2) ≠ 0 by decide, if_false]
  exact Submodule.mem_top

/-- The Koszul sign of a permutation of fewer than two vectors is `1`. -/
theorem koszulSign_of_lt_two {n : ℕ} (hn : n < 2) (σ : Equiv.Perm (Fin n))
    (d : Fin n → ZMod 2) : OpenClosedTFT.koszulSign σ d = 1 := by
  unfold OpenClosedTFT.koszulSign
  refine Finset.prod_eq_one fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have h1 := Fin.lt_def.1 hp.1
  have h2 := p.2.isLt
  omega

/-- The graded permutation of odd numbers: the new factor `i` is the old factor `σ i`, and the
sign is the Koszul sign of odd vectors. -/
theorem gradedReindex_oddGrading_tprod {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℂ) :
    gradedReindex (fun _ : Fin n => oddGrading ℂ) σ (⨂ₜ[ℂ] i, x i) =
      OpenClosedTFT.koszulSign σ (fun _ => 1) • ⨂ₜ[ℂ] i, x (σ i) :=
  gradedReindex_tprod (fun _ : Fin n => oddGrading ℂ) σ (d := fun _ => 1)
    fun i => mem_oddGrading_one (x i)

/-- The product of the entries of fewer than two odd numbers does not see a permutation of
them. -/
theorem scalarProduct_comp_gradedReindex_odd {m : ℕ} (hm : m < 2) (n : ℕ)
    (σ : Equiv.Perm (Fin m)) :
    scalarProduct m n ∘ₗ gradedReindex (fun _ : Fin m => oddGrading ℂ) σ =
      scalarProduct m n := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  change scalarProduct m n (gradedReindex (fun _ : Fin m => oddGrading ℂ) σ (⨂ₜ[ℂ] i, x i)) =
    scalarProduct m n (⨂ₜ[ℂ] i, x i)
  rw [gradedReindex_oddGrading_tprod, koszulSign_of_lt_two hm, one_smul, scalarProduct_tprod,
    scalarProduct_tprod, Equiv.prod_comp σ x]

/-- A permutation of fewer than two odd factors fixes the tensor `1 ⊗ ⋯ ⊗ 1`. -/
theorem gradedReindex_odd_comp_scalarProduct (m : ℕ) {n : ℕ} (hn : n < 2)
    (τ : Equiv.Perm (Fin n)) :
    scalarProduct m n =
      gradedReindex (fun _ : Fin n => oddGrading ℂ) τ ∘ₗ scalarProduct m n := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  change scalarProduct m n (⨂ₜ[ℂ] i, x i) =
    gradedReindex (fun _ : Fin n => oddGrading ℂ) τ (scalarProduct m n (⨂ₜ[ℂ] i, x i))
  rw [scalarProduct_tprod, map_smul, gradedReindex_oddGrading_tprod, koszulSign_of_lt_two hn,
    one_smul]

/-- A weight for the product of a surface with `m` incoming and `n` outgoing string boundaries:
`1` when both numbers are below two, `u` when only `n` is, `v` when only `m` is, and `0` when
neither is. -/
def endWeight (u v : ℂ) (m n : ℕ) : ℂ :=
  if m < 2 then if n < 2 then 1 else v else if n < 2 then u else 0

section Sector

variable {L : Type}

open Classical in
/-- A weight for the product of a surface whose incoming string boundaries have the sectors
`a`: the number `w` when there is a first incoming string boundary and its sector is `s`, and
`1` otherwise. -/
def firstSectorWeight (s : Option (L × L)) (w : ℂ) {m : ℕ} (a : Fin m → Option (L × L)) : ℂ :=
  if ∃ h : 0 < m, a ⟨0, h⟩ = s then w else 1

/-- With the number `1` for the sector `s` every weight is `1`. -/
theorem firstSectorWeight_one (s : Option (L × L)) {m : ℕ} (a : Fin m → Option (L × L)) :
    firstSectorWeight s 1 a = 1 := by
  unfold firstSectorWeight
  exact ite_self 1

/-- A permutation which keeps each open string boundary in its place keeps the list of the
sectors. -/
theorem comp_eq_of_fix {m : ℕ} {a : Fin m → Option (L × L)} {σ : Equiv.Perm (Fin m)}
    (hσ : ∀ i, (a i).isSome = true → σ i = i) : (fun i => a (σ i)) = a := by
  funext i
  by_cases hi : (a i).isSome = true
  · rw [hσ i hi]
  · by_cases hj : (a (σ i)).isSome = true
    · have h1 := hσ (σ i) hj
      rw [σ.injective h1] at hj
      exact absurd hj hi
    · rw [Option.not_isSome_iff_eq_none.1 hj, Option.not_isSome_iff_eq_none.1 hi]

open Classical in
/-- A weight for the product of a surface whose incoming and outgoing string boundaries have
the sectors `a` and `b`: `firstSectorWeight s w a` when some outgoing string boundary is open,
and `1` when all of them are closed. -/
def mixedWeight (s : Option (L × L)) (w : ℂ) {m n : ℕ} (a : Fin m → Option (L × L))
    (b : Fin n → Option (L × L)) : ℂ :=
  if ∀ j, b j = none then 1 else firstSectorWeight s w a

/-- The sectors `a` are a cyclic shift of the three sectors `s`. -/
def IsCyclicShift (s : Fin 3 → Option (L × L)) {m : ℕ} (a : Fin m → Option (L × L)) : Prop :=
  m = 3 ∧ ∃ t : ℕ, ∀ i : Fin m, a i = s ⟨(i.val + t) % 3, Nat.mod_lt _ (by norm_num)⟩

/-- The three sectors are a cyclic shift of themselves. -/
theorem isCyclicShift_self (s : Fin 3 → Option (L × L)) : IsCyclicShift s s :=
  ⟨rfl, 0, fun i => congrArg s (Fin.ext (Nat.mod_eq_of_lt i.isLt).symm)⟩

/-- Three different sectors with the first two exchanged are not a cyclic shift of the
three. -/
theorem not_isCyclicShift_swap {s : Fin 3 → Option (L × L)} (hs : Function.Injective s) :
    ¬ IsCyclicShift s fun i => s (Equiv.swap 0 1 i) := by
  rintro ⟨-, t, ht⟩
  have h0 := Fin.ext_iff.1 (hs (ht 0))
  have h1 := Fin.ext_iff.1 (hs (ht 1))
  have e0 : ((Equiv.swap (0 : Fin 3) 1 0 : Fin 3) : ℕ) = 1 := by decide
  have e1 : ((Equiv.swap (0 : Fin 3) 1 1 : Fin 3) : ℕ) = 0 := by decide
  rw [e0] at h0
  rw [e1] at h1
  have h0' : 1 = (0 + t) % 3 := h0
  have h1' : 0 = (1 + t) % 3 := h1
  omega

/-- A cyclic permutation of three open string boundaries by `k` steps moves the place `i` to
the place `i + k` modulo `3`. -/
theorem val_eq_of_cyclic {a : Fin 3 → Option (L × L)} (ha : ∀ i, (a i).isSome = true)
    {σ : Equiv.Perm (Fin 3)} {k : ℕ}
    (hk : ∀ i, (a i).isSome = true →
      (Finset.univ.filter fun j => (a j).isSome = true ∧ j < σ i).card =
        ((Finset.univ.filter fun j => (a j).isSome = true ∧ j < i).card + k) %
          (Finset.univ.filter fun j => (a j).isSome = true).card) (i : Fin 3) :
    (σ i : ℕ) = ((i : ℕ) + k) % 3 := by
  have h := hk i (ha i)
  simp only [ha, true_and] at h
  have e : (Finset.univ.filter fun _ : Fin 3 => True).card = 3 := by decide
  have c : ∀ x : Fin 3, (Finset.univ.filter fun j : Fin 3 => j < x).card = x := by decide
  rw [c, c, e] at h
  exact h

/-- A permutation to which the symmetry axiom applies carries the cyclic shifts of three open
sectors to cyclic shifts of them, and nothing else. -/
theorem isCyclicShift_comp_iff {s : Fin 3 → Option (L × L)} (hs : ∀ i, (s i).isSome = true)
    {m : ℕ} {a : Fin m → Option (L × L)} {σ : Equiv.Perm (Fin m)} {P : Prop}
    (hσ : σ.IsStringAdmissible (fun i => (a i).isSome) P) :
    IsCyclicShift s (fun i => a (σ i)) ↔ IsCyclicShift s a := by
  rcases hσ with hfix | ⟨-, -, k, hk⟩
  · rw [comp_eq_of_fix hfix]
  · constructor
    · rintro ⟨rfl, t, ht⟩
      have ht' : ∀ i, a i = s ⟨((σ.symm i : ℕ) + t) % 3, Nat.mod_lt _ (by norm_num)⟩ :=
        fun i => by
          have h1 : a (σ (σ.symm i)) = _ := ht (σ.symm i)
          rwa [Equiv.apply_symm_apply] at h1
      have hopen : ∀ i, (a i).isSome = true := fun i => by
        rw [ht' i]
        exact hs _
      refine ⟨rfl, t + 2 * k, fun i => ?_⟩
      have h2 := val_eq_of_cyclic hopen hk (σ.symm i)
      rw [Equiv.apply_symm_apply] at h2
      rw [ht' i]
      refine congrArg s (Fin.ext ?_)
      change ((σ.symm i : ℕ) + t) % 3 = ((i : ℕ) + (t + 2 * k)) % 3
      omega
    · rintro ⟨rfl, t, ht⟩
      have hopen : ∀ i, (a i).isSome = true := fun i => by
        rw [ht i]
        exact hs _
      refine ⟨rfl, k + t, fun i => ?_⟩
      have h2 := val_eq_of_cyclic hopen hk i
      change a (σ i) = _
      rw [ht (σ i)]
      refine congrArg s (Fin.ext ?_)
      change ((σ i : ℕ) + t) % 3 = ((i : ℕ) + (k + t)) % 3
      omega

open Classical in
/-- A weight for the product of a surface whose incoming string boundaries have the sectors
`a`: the number `w` when `a` is a cyclic shift of the three sectors `s`, and `1` otherwise. -/
def cyclicWeight (s : Fin 3 → Option (L × L)) (w : ℂ) {m : ℕ} (a : Fin m → Option (L × L)) :
    ℂ :=
  if IsCyclicShift s a then w else 1

/-- The three places `inc 0`, `inc 1`, `inc 2` are a cyclic shift of an increasing triple. -/
def IsCyclicallyIncreasing {m N : ℕ} (inc : Fin m → Fin N) : Prop :=
  m = 3 ∧ ∃ t : ℕ, ∀ i j : Fin m, ((i : ℕ) + t) % 3 < ((j : ℕ) + t) % 3 → inc i < inc j

/-- An increasing triple is cyclically increasing. -/
theorem isCyclicallyIncreasing_of_lt {N : ℕ} {inc : Fin 3 → Fin N} (h01 : inc 0 < inc 1)
    (h12 : inc 1 < inc 2) : IsCyclicallyIncreasing inc := by
  refine ⟨rfl, 0, fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> first | exact h01 | exact h12 | exact h01.trans h12 | skip
  all_goals exact absurd hij (by decide)

/-- An increasing triple with its first two places exchanged is not cyclically increasing. -/
theorem not_isCyclicallyIncreasing_swap {N : ℕ} {inc : Fin 3 → Fin N} (h01 : inc 0 < inc 1)
    (h12 : inc 1 < inc 2) : ¬ IsCyclicallyIncreasing fun i => inc (Equiv.swap 0 1 i) := by
  rintro ⟨-, t, ht⟩
  have e0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
  have e1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
  have e2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have h3 : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases h3 with h3 | h3 | h3
  · have h : inc (Equiv.swap 0 1 0) < inc (Equiv.swap 0 1 1) :=
      ht 0 1 (by change (0 + t) % 3 < (1 + t) % 3; omega)
    rw [e0, e1] at h
    exact lt_asymm h h01
  · have h : inc (Equiv.swap 0 1 2) < inc (Equiv.swap 0 1 0) :=
      ht 2 0 (by change (2 + t) % 3 < (0 + t) % 3; omega)
    rw [e2, e0] at h
    exact lt_asymm h h12
  · have h : inc (Equiv.swap 0 1 2) < inc (Equiv.swap 0 1 0) :=
      ht 2 0 (by change (2 + t) % 3 < (0 + t) % 3; omega)
    rw [e2, e0] at h
    exact lt_asymm h h12

/-- A permutation to which the symmetry axiom applies keeps the cyclically increasing lists of
the places of three open string boundaries. -/
theorem isCyclicallyIncreasing_comp_iff {m N : ℕ} {a : Fin m → Option (L × L)}
    (ha : ∀ i, (a i).isSome = true) {inc : Fin m → Fin N} {σ : Equiv.Perm (Fin m)} {P : Prop}
    (hσ : σ.IsStringAdmissible (fun i => (a i).isSome) P) :
    IsCyclicallyIncreasing (fun i => inc (σ i)) ↔ IsCyclicallyIncreasing inc := by
  rcases hσ with hfix | ⟨-, -, k, hk⟩
  · have h1 : σ = 1 := Equiv.ext fun i => hfix i (ha i)
    rw [h1]
    rfl
  · constructor
    · rintro ⟨rfl, t, ht⟩
      refine ⟨rfl, t + 2 * k, fun i j hij => ?_⟩
      have hi := val_eq_of_cyclic ha hk (σ.symm i)
      have hj := val_eq_of_cyclic ha hk (σ.symm j)
      rw [Equiv.apply_symm_apply] at hi hj
      have h : inc (σ (σ.symm i)) < inc (σ (σ.symm j)) := ht (σ.symm i) (σ.symm j) (by omega)
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    · rintro ⟨rfl, t, ht⟩
      refine ⟨rfl, k + t, fun i j hij => ?_⟩
      have hi := val_eq_of_cyclic ha hk i
      have hj := val_eq_of_cyclic ha hk j
      exact ht (σ i) (σ j) (by omega)

open Classical in
/-- A weight for the product of a surface whose incoming string boundaries have the sectors
`a` and are the pieces `inc` of the boundary: the number `w` when they are three open string
boundaries whose places are a cyclic shift of an increasing triple, and `1` otherwise. -/
def orderWeight (w : ℂ) {m N : ℕ} (a : Fin m → Option (L × L)) (inc : Fin m → Fin N) : ℂ :=
  if (∀ i, (a i).isSome = true) ∧ IsCyclicallyIncreasing inc then w else 1

end Sector

end OpenClosedTopologicalFieldTheory

end
