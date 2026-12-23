/-
Properties of the Markov trace on the Temperley–Lieb algebras, from the colouring semantics of
diagrams: the number of loops of the closure of a pairing is read off the trace of its colouring
matrix. Consequences: the trace of a composite does not depend on the order of the two factors,
and the negligible morphisms are closed under sums, scalars and composition.
-/
import Canon.TemperleyLieb.MarkovTrace
import Canon.Lemmas.TemperleyLieb.Interchange

namespace TemperleyLiebB

open Sum CategoryTheory

section Raw

variable {C : Type*}

/-- The nested arcs above `n + n` points form a pairing without fixed points. -/
theorem isPairing_map_id_rev (n : ℕ) :
    IsPairing (Sum.map id Fin.rev : Fin 0 ⊕ Fin (n + n) → Fin 0 ⊕ Fin (n + n)) ∅ := by
  refine ⟨fun w => ?_, fun w => ?_⟩
  · rcases w with i | j
    · exact i.elim0
    · simp
  · rcases w with i | j
    · exact i.elim0
    · simp only [Sum.map_inr, Sum.inr.injEq, Set.mem_empty_iff_false, iff_false]
      intro h
      have := congrArg Fin.val h
      rw [Fin.val_rev] at this
      omega

/-- The nested arcs below `n + n` points form a pairing without fixed points. -/
theorem isPairing_map_rev_id (n : ℕ) :
    IsPairing (Sum.map Fin.rev id : Fin (n + n) ⊕ Fin 0 → Fin (n + n) ⊕ Fin 0) ∅ := by
  refine ⟨fun w => ?_, fun w => ?_⟩
  · rcases w with i | j
    · simp
    · exact j.elim0
  · rcases w with i | j
    · simp only [Sum.map_inl, Sum.inl.injEq, Set.mem_empty_iff_false, iff_false]
      intro h
      have := congrArg Fin.val h
      rw [Fin.val_rev] at this
      omega
    · exact j.elim0

/-- A colouring is compatible with the nested arcs exactly when it is symmetric. -/
theorem colMatrix_map_id_rev (n : ℕ) (c : Fin 0 → C) (Y : Fin (n + n) → C)
    [Decidable (∀ j, Y j.rev = Y j)] :
    colMatrix C (Sum.map id Fin.rev : Fin 0 ⊕ Fin (n + n) → Fin 0 ⊕ Fin (n + n)) c Y =
      if ∀ j, Y j.rev = Y j then 1 else 0 := by
  classical
  unfold colMatrix wt
  have h : Compat (Sum.map id Fin.rev : Fin 0 ⊕ Fin (n + n) → Fin 0 ⊕ Fin (n + n))
      (Sum.elim c Y) ↔ ∀ j, Y j.rev = Y j := by
    constructor
    · intro H j
      exact H (inr j)
    · intro H w
      rcases w with i | j
      · exact i.elim0
      · exact H j
  by_cases hY : ∀ j, Y j.rev = Y j
  · rw [if_pos (h.2 hY), if_pos hY]
  · rw [if_neg (fun hc => hY (h.1 hc)), if_neg hY]

/-- A colouring is compatible with the nested arcs exactly when it is symmetric. -/
theorem colMatrix_map_rev_id (n : ℕ) (Y : Fin (n + n) → C) (c : Fin 0 → C)
    [Decidable (∀ j, Y j.rev = Y j)] :
    colMatrix C (Sum.map Fin.rev id : Fin (n + n) ⊕ Fin 0 → Fin (n + n) ⊕ Fin 0) Y c =
      if ∀ j, Y j.rev = Y j then 1 else 0 := by
  classical
  unfold colMatrix wt
  have h : Compat (Sum.map Fin.rev id : Fin (n + n) ⊕ Fin 0 → Fin (n + n) ⊕ Fin 0)
      (Sum.elim Y c) ↔ ∀ j, Y j.rev = Y j := by
    constructor
    · intro H j
      exact H (inl j)
    · intro H w
      rcases w with i | j
      · exact H i
      · exact j.elim0
  by_cases hY : ∀ j, Y j.rev = Y j
  · rw [if_pos (h.2 hY), if_pos hY]
  · rw [if_neg (fun hc => hY (h.1 hc)), if_neg hY]

/-- A colouring of `n + n` points is symmetric exactly when its second half is the first half
read backwards. -/
theorem forall_rev_eq_iff (n : ℕ) (Y : Fin (n + n) → C) :
    (∀ j, Y j.rev = Y j) ↔
      (fun i => Y (Fin.natAdd n i)) = fun i : Fin n => Y (Fin.castAdd n i.rev) := by
  have r1 : ∀ i : Fin n, (Fin.natAdd n i).rev = Fin.castAdd n i.rev := by
    intro i
    apply Fin.ext
    simp only [Fin.val_rev, Fin.val_natAdd, Fin.val_castAdd]
    omega
  have r2 : ∀ i : Fin n, (Fin.castAdd n i).rev = Fin.natAdd n i.rev := by
    intro i
    apply Fin.ext
    simp only [Fin.val_rev, Fin.val_natAdd, Fin.val_castAdd]
    omega
  constructor
  · intro H
    funext i
    rw [← r1]
    exact (H _).symm
  · intro H j
    have H' : ∀ i : Fin n, Y (Fin.natAdd n i) = Y (Fin.castAdd n i.rev) := fun i => congrFun H i
    induction j using Fin.addCases with
    | left i => rw [r2, H', Fin.rev_rev]
    | right i => rw [r1, H']

/-- A sum over the symmetric colourings of `n + n` points is a sum over the colourings of the
first `n` points. -/
theorem sum_symmetric [Fintype C] (n : ℕ) (G : (Fin (n + n) → C) → ℕ)
    [∀ Y : Fin (n + n) → C, Decidable (∀ j, Y j.rev = Y j)] :
    ∑ Y : Fin (n + n) → C, (if ∀ j, Y j.rev = Y j then 1 else 0) * G Y =
      ∑ c : Fin n → C, G (Fin.append c fun i => c i.rev) := by
  classical
  have h := sum_fin_add_pi (C := C) (m := n) (m' := n) fun Y₁ Y₂ =>
    (if Y₂ = fun i => Y₁ i.rev then 1 else 0) * G (Fin.append Y₁ Y₂)
  have e : ∀ Y : Fin (n + n) → C, (if ∀ j, Y j.rev = Y j then 1 else 0) * G Y =
      (if (fun i => Y (Fin.natAdd n i)) = fun i : Fin n => Y (Fin.castAdd n i.rev) then 1 else 0) *
        G (Fin.append (fun i => Y (Fin.castAdd n i)) fun i => Y (Fin.natAdd n i)) := by
    intro Y
    have hY : Fin.append (fun i => Y (Fin.castAdd n i)) (fun i => Y (Fin.natAdd n i)) = Y := by
      funext j
      induction j using Fin.addCases with
      | left i => rw [Fin.append_left]
      | right i => rw [Fin.append_right]
    rw [hY]
    by_cases hs : ∀ j, Y j.rev = Y j
    · rw [if_pos hs, if_pos ((forall_rev_eq_iff n Y).1 hs)]
    · rw [if_neg hs, if_neg fun hc => hs ((forall_rev_eq_iff n Y).2 hc)]
  rw [Finset.sum_congr rfl fun Y _ => e Y, h]
  refine Finset.sum_congr rfl fun Y₁ _ => ?_
  rw [Finset.sum_eq_single fun i => Y₁ i.rev]
  · rw [if_pos rfl, one_mul]
  · intro Y₂ _ hne
    rw [if_neg hne, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

variable [Fintype C]

/-- Colour formula for the closure: the number of colourings of the `n` closing arcs that are
compatible with a pairing is (number of colours) ^ (number of loops of the closure). -/
theorem sum_colMatrix_diag [Nonempty C] {n : ℕ} {f : Fin n ⊕ Fin n → Fin n ⊕ Fin n}
    (hf : IsPairing f ∅) :
    ∑ c : Fin n → C, colMatrix C f c c = Fintype.card C ^ closureLoops f := by
  classical
  have hU := isPairing_map_id_rev n
  have hV := isPairing_map_rev_id n
  have hT := isPairing_tensorPartner hf (isPairing_idPartner n)
  have hs := isPairing_stack hU hT
  have e1 := colMatrix_mul (C := C) hU hT
  have e2 := colMatrix_mul (C := C) hs hV
  -- the entry of the triple product at the colourings of no point
  have e3 : (colMatrix C (Sum.map id Fin.rev : Fin 0 ⊕ Fin (n + n) → Fin 0 ⊕ Fin (n + n)) *
      colMatrix C (tensorPartner f (idPartner n)) *
      colMatrix C (Sum.map Fin.rev id : Fin (n + n) ⊕ Fin 0 → Fin (n + n) ⊕ Fin 0))
        Fin.elim0 Fin.elim0 = Fintype.card C ^ closureLoops f := by
    rw [e1, Matrix.smul_mul, e2, smul_smul, ← pow_add]
    have hw : colMatrix C (stack (stack (Sum.map id Fin.rev :
        Fin 0 ⊕ Fin (n + n) → Fin 0 ⊕ Fin (n + n)) (tensorPartner f (idPartner n))).1
        (Sum.map Fin.rev id : Fin (n + n) ⊕ Fin 0 → Fin (n + n) ⊕ Fin 0)).1
        Fin.elim0 Fin.elim0 = 1 := by
      unfold colMatrix wt
      rw [if_pos]
      intro w
      rcases w with i | i <;> exact i.elim0
    rw [Matrix.smul_apply, hw, smul_eq_mul, mul_one]
    rfl
  rw [← e3, Matrix.mul_apply]
  simp only [Matrix.mul_apply, colMatrix_map_id_rev, colMatrix_map_rev_id]
  -- the sum over the colourings below the strip, then over those above it
  have k1 : ∀ Z : Fin (n + n) → C,
      ∑ Y : Fin (n + n) → C, (if ∀ j, Y j.rev = Y j then 1 else 0) *
        colMatrix C (tensorPartner f (idPartner n)) Y Z =
      ∑ c : Fin n → C, colMatrix C (tensorPartner f (idPartner n))
        (Fin.append c fun i => c i.rev) Z :=
    fun Z => sum_symmetric n fun Y => colMatrix C (tensorPartner f (idPartner n)) Y Z
  simp only [k1]
  have k2 := sum_symmetric (C := C) n fun Z => ∑ c : Fin n → C,
    colMatrix C (tensorPartner f (idPartner n)) (Fin.append c fun i => c i.rev) Z
  rw [Finset.sum_congr rfl fun Z _ => mul_comm _ _, k2, Finset.sum_comm]
  have ha : ∀ c : Fin n → C, (fun i => Fin.append c (fun i => c i.rev) (Fin.castAdd n i)) = c :=
    fun c => funext fun i => Fin.append_left _ _ i
  have hb : ∀ c : Fin n → C, (fun i => Fin.append c (fun i => c i.rev) (Fin.natAdd n i)) =
      fun i => c i.rev := fun c => funext fun i => Fin.append_right _ _ i
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single c]
  · rw [colMatrix_tensorPartner, colMatrix_idPartner, ha, hb, Matrix.one_apply_eq, mul_one]
  · intro c' _ hne
    rw [colMatrix_tensorPartner, colMatrix_idPartner, ha, ha, hb, hb, Matrix.one_apply_ne,
      mul_zero]
    intro h
    apply hne
    funext i
    have := congrFun h i.rev
    simpa using this.symm
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The colour formula for the closure as a trace: the trace of the colouring matrix of a
pairing is (number of colours) ^ (number of loops of the closure). -/
theorem trace_colMatrix [Nonempty C] {n : ℕ} {f : Fin n ⊕ Fin n → Fin n ⊕ Fin n}
    (hf : IsPairing f ∅) : (colMatrix C f).trace = Fintype.card C ^ closureLoops f := by
  rw [← sum_colMatrix_diag hf]
  rfl

/-- Closing up a stack of two strips does not depend on which of the two is on top: the total
number of loops, those closed in the middle and those of the closure, is the same. -/
theorem stack_closureLoops_comm {m n : ℕ} {a : Fin m ⊕ Fin n → Fin m ⊕ Fin n}
    {b : Fin n ⊕ Fin m → Fin n ⊕ Fin m} (ha : IsPairing a ∅) (hb : IsPairing b ∅) :
    (stack a b).2 + closureLoops (stack a b).1 = (stack b a).2 + closureLoops (stack b a).1 := by
  have e1 : (colMatrix Bool a * colMatrix Bool b).trace =
      2 ^ ((stack a b).2 + closureLoops (stack a b).1) := by
    rw [colMatrix_mul ha hb, Matrix.trace_smul, trace_colMatrix (isPairing_stack ha hb),
      Fintype.card_bool, smul_eq_mul, pow_add]
  have e2 : (colMatrix Bool b * colMatrix Bool a).trace =
      2 ^ ((stack b a).2 + closureLoops (stack b a).1) := by
    rw [colMatrix_mul hb ha, Matrix.trace_smul, trace_colMatrix (isPairing_stack hb ha),
      Fintype.card_bool, smul_eq_mul, pow_add]
  rw [Matrix.trace_mul_comm, e2] at e1
  exact (Nat.pow_right_injective (le_refl 2) e1).symm

/-- The closure of the identity pairing on `n` strands has `n` loops. -/
theorem closureLoops_idPartner (n : ℕ) : closureLoops (idPartner n) = n := by
  have e := trace_colMatrix (C := Bool) (isPairing_idPartner n)
  rw [colMatrix_idPartner, Matrix.trace_one, Fintype.card_bool] at e
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at e
  exact (Nat.pow_right_injective (le_refl 2) e).symm

/-- Reflection in a horizontal line does not change the number of loops of the closure. -/
theorem closureLoops_flipPartner {n : ℕ} {a : Fin n ⊕ Fin n → Fin n ⊕ Fin n}
    (ha : IsPairing a ∅) : closureLoops (flipPartner a) = closureLoops a := by
  have e := trace_colMatrix (C := Bool) (isPairing_flipPartner ha)
  rw [colMatrix_flipPartner, Matrix.trace_transpose, trace_colMatrix ha] at e
  exact (Nat.pow_right_injective (le_refl 2) e).symm

/-- The closure of two pairings placed side by side has the loops of both closures. -/
theorem closureLoops_tensorPartner {m n : ℕ} {a : Fin m ⊕ Fin m → Fin m ⊕ Fin m}
    {b : Fin n ⊕ Fin n → Fin n ⊕ Fin n} (ha : IsPairing a ∅) (hb : IsPairing b ∅) :
    closureLoops (tensorPartner a b) = closureLoops a + closureLoops b := by
  have e := sum_colMatrix_diag (C := Bool) (isPairing_tensorPartner ha hb)
  simp only [colMatrix_tensorPartner] at e
  rw [sum_fin_add_pi (fun Y₁ Y₂ => colMatrix Bool a Y₁ Y₁ * colMatrix Bool b Y₂ Y₂)] at e
  simp only [← Finset.mul_sum] at e
  rw [← Finset.sum_mul, sum_colMatrix_diag ha, sum_colMatrix_diag hb, ← pow_add,
    Fintype.card_bool] at e
  exact (Nat.pow_right_injective (le_refl 2) e).symm

end Raw

namespace Diagram

variable {m n : ℕ}

/-- The loops closed by stacking `b` on `a` together with the loops of the closure of the
result are as many as for `a` stacked on `b`. -/
theorem loops_add_closureLoops_comm (a : Diagram m n) (b : Diagram n m) :
    a.loops b + (a.comp b).closureLoops = b.loops a + (b.comp a).closureLoops :=
  stack_closureLoops_comm a.isPairing b.isPairing

/-- The closure of the identity diagram on `n` strands consists of `n` loops. -/
theorem closureLoops_id (n : ℕ) : (Diagram.id n).closureLoops = n :=
  closureLoops_idPartner n

/-- A diagram and its reflection have closures with the same number of loops. -/
theorem closureLoops_flip (a : Diagram n n) : a.flip.closureLoops = a.closureLoops :=
  closureLoops_flipPartner a.isPairing

/-- The closure of two diagrams side by side has the loops of both closures. -/
theorem closureLoops_tensor (a : Diagram m m) (b : Diagram n n) :
    (a.tensor b).closureLoops = a.closureLoops + b.closureLoops :=
  closureLoops_tensorPartner a.isPairing b.isPairing

end Diagram

universe u

variable {k : Type u} [CommRing k] {δ : k}

/-- The linear form on combinations of diagrams that underlies the Markov trace: a diagram goes
to `δ ^ (number of loops of its closure)`. Local to this file; the lemmas below about it are
restated for `markovTrace`. -/
private noncomputable abbrev trLin (δ : k) (n : ℕ) : (Diagram n n →₀ k) →ₗ[k] k :=
  Finsupp.lift k k (Diagram n n) fun a => δ ^ a.closureLoops

private theorem trLin_single {n : ℕ} (a : Diagram n n) (r : k) :
    trLin δ n (Finsupp.single a r) = r * δ ^ a.closureLoops := by
  simp [trLin]

private theorem trLin_compose_comm {m n : ℕ} (x : Diagram m n →₀ k) (y : Diagram n m →₀ k) :
    trLin δ m (compose δ x y) = trLin δ n (compose δ y x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ =>
    rw [LinearMap.map_add₂, map_add, map_add, map_add, h₁, h₂]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ =>
      rw [LinearMap.map_add₂, map_add, map_add, map_add, h₁, h₂]
    | single b s =>
      rw [compose_single_single, compose_single_single, trLin_single, trLin_single]
      calc r * s * δ ^ a.loops b * δ ^ (a.comp b).closureLoops
          = r * s * δ ^ (a.loops b + (a.comp b).closureLoops) := by rw [pow_add]; ring
        _ = s * r * δ ^ (b.loops a + (b.comp a).closureLoops) := by
          rw [Diagram.loops_add_closureLoops_comm a b, mul_comm r s]
        _ = s * r * δ ^ b.loops a * δ ^ (b.comp a).closureLoops := by rw [pow_add]; ring

private theorem trLin_flipLin {n : ℕ} (x : Diagram n n →₀ k) :
    trLin δ n (flipLin x) = trLin δ n x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  | single a r => rw [flipLin_single, trLin_single, trLin_single, Diagram.closureLoops_flip]

private theorem trLin_tensorLin {m n : ℕ} (x : Diagram m m →₀ k) (y : Diagram n n →₀ k) :
    trLin δ (m + n) (tensorLin x y) = trLin δ m x * trLin δ n y := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [LinearMap.map_add₂, map_add, map_add, h₁, h₂, add_mul]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂, mul_add]
    | single b s =>
      have e : tensorLin (Finsupp.single a r) (Finsupp.single b s) =
          Finsupp.single (a.tensor b) (r * s) := by
        simp [tensorLin]
      rw [e, trLin_single, trLin_single, trLin_single, Diagram.closureLoops_tensor, pow_add]
      ring

/-- The Markov trace of a multiple of a diagram. -/
theorem markovTrace_single {n : ℕ} (a : Diagram n n) (r : k) :
    markovTrace k δ n (Finsupp.single a r) = r * δ ^ a.closureLoops :=
  trLin_single a r

/-- The Markov trace of the identity of `n` is `δ ^ n`. -/
theorem markovTrace_one (n : ℕ) : markovTrace k δ n 1 = δ ^ n := by
  have h := markovTrace_single (δ := δ) (Diagram.id n) (1 : k)
  rw [Diagram.closureLoops_id, one_mul] at h
  exact h

/-- The Markov trace of a composite of two combinations of diagrams does not depend on the
order of the factors. -/
theorem markovTrace_compose_comm {m n : ℕ} (x : Diagram m n →₀ k) (y : Diagram n m →₀ k) :
    markovTrace k δ m (compose δ x y) = markovTrace k δ n (compose δ y x) :=
  trLin_compose_comm x y

/-- The Markov trace of a composite of two morphisms of the Temperley–Lieb category does not
depend on the order of the factors. -/
theorem markovTrace_comp_comm {m n : ℕ} (a : TLCat.obj k δ m ⟶ TLCat.obj k δ n)
    (b : TLCat.obj k δ n ⟶ TLCat.obj k δ m) :
    markovTrace k δ m (a ≫ b) = markovTrace k δ n (b ≫ a) :=
  trLin_compose_comm a b

/-- The Markov trace is a trace: it takes the same value on `x * y` and on `y * x`. -/
theorem markovTrace_mul_comm {n : ℕ} (x y : TL k δ n) :
    markovTrace k δ n (x * y) = markovTrace k δ n (y * x) :=
  trLin_compose_comm y x

/-- The Markov trace is invariant under reflection in a horizontal line. -/
theorem markovTrace_flipLin {n : ℕ} (x : Diagram n n →₀ k) :
    markovTrace k δ n (flipLin x) = markovTrace k δ n x :=
  trLin_flipLin x

/-- The Markov trace is multiplicative for juxtaposition. -/
theorem markovTrace_tensorLin {m n : ℕ} (x : Diagram m m →₀ k) (y : Diagram n n →₀ k) :
    markovTrace k δ (m + n) (tensorLin x y) = markovTrace k δ m x * markovTrace k δ n y :=
  trLin_tensorLin x y

section Negligible

section Aux

variable {l m n : ℕ}

private theorem zero_aux (y : TLCat.obj k δ n ⟶ TLCat.obj k δ m) :
    markovTrace k δ n (y ≫ (0 : TLCat.obj k δ m ⟶ TLCat.obj k δ n)) = 0 := by
  rw [Limits.comp_zero]
  exact map_zero _

private theorem add_aux {x x' : TLCat.obj k δ m ⟶ TLCat.obj k δ n}
    (h : ∀ y : TLCat.obj k δ n ⟶ TLCat.obj k δ m, markovTrace k δ n (y ≫ x) = 0)
    (h' : ∀ y : TLCat.obj k δ n ⟶ TLCat.obj k δ m, markovTrace k δ n (y ≫ x') = 0)
    (y : TLCat.obj k δ n ⟶ TLCat.obj k δ m) : markovTrace k δ n (y ≫ (x + x')) = 0 := by
  rw [Preadditive.comp_add]
  erw [map_add]
  rw [h y, h' y, add_zero]

private theorem smul_aux {x : TLCat.obj k δ m ⟶ TLCat.obj k δ n}
    (h : ∀ y : TLCat.obj k δ n ⟶ TLCat.obj k δ m, markovTrace k δ n (y ≫ x) = 0) (r : k)
    (y : TLCat.obj k δ n ⟶ TLCat.obj k δ m) : markovTrace k δ n (y ≫ (r • x)) = 0 := by
  rw [Linear.comp_smul]
  erw [map_smul]
  rw [h y, smul_zero]

private theorem comp_left_aux {x : TLCat.obj k δ m ⟶ TLCat.obj k δ n}
    (h : ∀ y : TLCat.obj k δ n ⟶ TLCat.obj k δ m, markovTrace k δ n (y ≫ x) = 0)
    (u : TLCat.obj k δ l ⟶ TLCat.obj k δ m) (y : TLCat.obj k δ n ⟶ TLCat.obj k δ l) :
    markovTrace k δ n (y ≫ u ≫ x) = 0 := by
  rw [← Category.assoc]
  exact h (y ≫ u)

private theorem comp_right_aux {x : TLCat.obj k δ l ⟶ TLCat.obj k δ m}
    (h : ∀ y : TLCat.obj k δ m ⟶ TLCat.obj k δ l, markovTrace k δ m (y ≫ x) = 0)
    (u : TLCat.obj k δ m ⟶ TLCat.obj k δ n) (y : TLCat.obj k δ n ⟶ TLCat.obj k δ l) :
    markovTrace k δ n (y ≫ x ≫ u) = 0 := by
  rw [← Category.assoc, markovTrace_comp_comm, ← Category.assoc]
  exact h (u ≫ y)

end Aux

variable {a b c : TLCat k δ}

/-- Negligibility of a morphism between the objects `m` and `n` in terms of the Markov trace on
`n` strands. -/
theorem isNegligible_iff {m n : ℕ} (x : TLCat.obj k δ m ⟶ TLCat.obj k δ n) :
    IsNegligible k δ x ↔
      ∀ y : TLCat.obj k δ n ⟶ TLCat.obj k δ m, markovTrace k δ n (y ≫ x) = 0 :=
  Iff.rfl

/-- A morphism is negligible exactly when the traces of its composites taken in the other order
vanish. -/
theorem isNegligible_iff_comp {m n : ℕ} (x : TLCat.obj k δ m ⟶ TLCat.obj k δ n) :
    IsNegligible k δ x ↔
      ∀ y : TLCat.obj k δ n ⟶ TLCat.obj k δ m, markovTrace k δ m (x ≫ y) = 0 := by
  rw [isNegligible_iff]
  constructor
  · intro h y
    rw [markovTrace_comp_comm]
    exact h y
  · intro h y
    rw [markovTrace_comp_comm]
    exact h y

/-- The zero morphism is negligible. -/
theorem isNegligible_zero : IsNegligible k δ (0 : a ⟶ b) :=
  fun y => zero_aux (m := a) (n := b) y

/-- The sum of two negligible morphisms is negligible. -/
theorem IsNegligible.add {x x' : a ⟶ b} (h : IsNegligible k δ x) (h' : IsNegligible k δ x') :
    IsNegligible k δ (x + x') :=
  fun y => add_aux (m := a) (n := b) h h' y

/-- A scalar multiple of a negligible morphism is negligible. -/
theorem IsNegligible.smul {x : a ⟶ b} (h : IsNegligible k δ x) (r : k) :
    IsNegligible k δ (r • x) :=
  fun y => smul_aux (m := a) (n := b) h r y

/-- The negative of a negligible morphism is negligible. -/
theorem IsNegligible.neg {x : a ⟶ b} (h : IsNegligible k δ x) : IsNegligible k δ (-x) := by
  have := h.smul (-1)
  rwa [neg_smul, one_smul] at this

/-- The difference of two negligible morphisms is negligible. -/
theorem IsNegligible.sub {x x' : a ⟶ b} (h : IsNegligible k δ x) (h' : IsNegligible k δ x') :
    IsNegligible k δ (x - x') := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

/-- A negligible morphism preceded by any morphism is negligible. -/
theorem IsNegligible.comp_left {x : b ⟶ c} (h : IsNegligible k δ x) (u : a ⟶ b) :
    IsNegligible k δ (u ≫ x) :=
  fun y => comp_left_aux (l := a) (m := b) (n := c) h u y

/-- A negligible morphism followed by any morphism is negligible. -/
theorem IsNegligible.comp_right {x : a ⟶ b} (h : IsNegligible k δ x) (u : b ⟶ c) :
    IsNegligible k δ (x ≫ u) :=
  fun y => comp_right_aux (l := a) (m := b) (n := c) h u y

end Negligible

end TemperleyLiebB
