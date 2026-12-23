import Canon.Lemmas.Quantum.Wire.Control

/-!
# Product states of independent copies of a register

A labelled register contains copies of a register of `q` qubits, on pairwise disjoint sets of
wires, and classical wires that hold fixed values. A *product state* is a tensor product of
states of the copies and of the basis state of the classical wires.

* `Quantum.Wire.prodState ι s φ`: the product state.
* `opAt_mulVec_prodState`: a gate on wires of one copy acts on the state of that copy.
* `opAt_ctrl_mulVec_prodState`: a gate controlled by a classical wire acts on the state of that
  copy or not at all.
* `sum_normSq_prodState_mul`: the outcome probabilities of one qubit of each copy are those of
  independent trials.
-/

namespace Quantum

open Complexity.CircuitAcceptance

namespace Wire

variable {X : Type} {Tt : Type} [Fintype Tt] {q : ℕ}

/-- The wire `i` is classical: it is not a wire of any copy. -/
def IsClassical (ι : Tt → Fin q → X) (i : X) : Prop :=
  ∀ t m, ι t m ≠ i

/-- The product state of the states `φ t` of the copies, the classical wires holding the values
`s`: its amplitude at a bit string `y` is the product of the amplitudes of the `φ t` at the
restrictions of `y` to the copies if `y` agrees with `s` on the classical wires, and `0`
otherwise. -/
noncomputable def prodState (ι : Tt → Fin q → X) (s : X → Bool)
    (φ : Tt → (Fin q → Bool) → ℂ) : (X → Bool) → ℂ :=
  fun y =>
    haveI := Classical.propDecidable (∀ i, IsClassical ι i → y i = s i)
    if ∀ i, IsClassical ι i → y i = s i then ∏ t, φ t fun m => y (ι t m) else 0

/-- A product state vanishes at the bit strings that differ from `s` at a classical wire. -/
theorem prodState_eq_zero_of_ne (ι : Tt → Fin q → X) (s : X → Bool)
    (φ : Tt → (Fin q → Bool) → ℂ) {c : X} (hc : IsClassical ι c) (y : X → Bool)
    (hy : y c ≠ s c) : prodState ι s φ y = 0 := by
  unfold prodState
  rw [if_neg fun h => hy (h c hc)]

/-- A basis state is the product state of the basis states of the copies. -/
theorem single_eq_prodState [Fintype X] (ι : Tt → Fin q → X) (s : X → Bool) :
    (Pi.single s 1 : (X → Bool) → ℂ) =
      prodState ι s fun t => Pi.single (fun m => s (ι t m)) 1 := by
  classical
  funext y
  unfold prodState
  by_cases hy : y = s
  · subst hy
    rw [Pi.single_eq_same, if_pos fun _ _ => rfl]
    simp
  · rw [Pi.single_eq_of_ne hy]
    split_ifs with hcl
    · have : ∃ t m, y (ι t m) ≠ s (ι t m) := by
        by_contra hcon
        simp only [not_exists, not_not] at hcon
        apply hy
        funext i
        by_cases hi : IsClassical ι i
        · exact hcl i hi
        · unfold IsClassical at hi
          simp only [not_forall, not_not] at hi
          obtain ⟨t, m, rfl⟩ := hi
          exact hcon t m
      obtain ⟨t, m, htm⟩ := this
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
      exact Pi.single_eq_of_ne (fun h => htm (congrFun h m)) _
    · rfl

/-- A gate applied to wires of one copy sends a product state to the product state in which the
gate has been applied to the state of that copy. -/
theorem opAt_mulVec_prodState [Fintype X] [DecidableEq X] [DecidableEq Tt] {k : ℕ}
    (g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
    (ι : Tt → Fin q → X) (hι : ∀ t t' m m', ι t m = ι t' m' → t = t' ∧ m = m') (s : X → Bool)
    (φ : Tt → (Fin q → Bool) → ℂ) (t₀ : Tt) {v : Fin k → Fin q} (hv : Function.Injective v) :
    (opAt g fun m => ι t₀ (v m)).mulVec (prodState ι s φ) =
      prodState ι s (Function.update φ t₀ ((opAt g v).mulVec (φ t₀))) := by
  classical
  have hw : Function.Injective fun m => ι t₀ (v m) := fun m m' h => hv (hι _ _ _ _ h).2
  funext y
  rw [opAt_mulVec_apply g hw]
  have hcl : ∀ u : Fin k → Bool, (∀ i, IsClassical ι i →
      override y (fun m => ι t₀ (v m)) u i = s i) ↔ ∀ i, IsClassical ι i → y i = s i := by
    intro u
    refine forall₂_congr fun i hi => ?_
    rw [override_of_forall_ne y u fun m => hi t₀ (v m)]
  have hother : ∀ (u : Fin k → Bool) (t : Tt), t ≠ t₀ →
      (fun m => override y (fun m => ι t₀ (v m)) u (ι t m)) = fun m => y (ι t m) := by
    intro u t ht
    funext m
    exact override_of_forall_ne y u fun m' h => ht (hι _ _ _ _ h).1.symm
  have hself : ∀ u : Fin k → Bool,
      (fun m => override y (fun m => ι t₀ (v m)) u (ι t₀ m)) =
        override (fun m => y (ι t₀ m)) v u := by
    intro u
    funext m
    by_cases hm : ∃ m', v m' = m
    · obtain ⟨m', rfl⟩ := hm
      rw [override_apply hv, override_apply hw]
    · rw [override_of_forall_ne _ u fun m' h => hm ⟨m', h⟩,
        override_of_forall_ne y u fun m' h => hm ⟨m', (hι _ _ _ _ h).2⟩]
  unfold prodState
  by_cases hy : ∀ i, IsClassical ι i → y i = s i
  · rw [if_pos hy]
    simp only [if_pos ((hcl _).2 hy)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₀), Function.update_self,
      opAt_mulVec_apply g hv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₀), hself u, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun t ht => ?_
    have htne : t ≠ t₀ := Finset.ne_of_mem_erase ht
    rw [hother u t htne, Function.update_of_ne htne]
  · rw [if_neg hy]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [if_neg fun h => hy ((hcl u).1 h), mul_zero]

/-- A controlled gate whose control is a classical wire and whose other wires lie in one copy
sends a product state to the product state in which the gate has been applied to the state of
that copy, when the control holds `true`, and does nothing when it holds `false`. -/
theorem opAt_ctrl_mulVec_prodState [Fintype X] [DecidableEq X] [DecidableEq Tt] {k : ℕ}
    (g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
    (ι : Tt → Fin q → X) (hι : ∀ t t' m m', ι t m = ι t' m' → t = t' ∧ m = m') (s : X → Bool)
    (φ : Tt → (Fin q → Bool) → ℂ) {c : X} (hc : IsClassical ι c) (t₀ : Tt) {v : Fin k → Fin q}
    (hv : Function.Injective v) :
    (opAt (ctrl g) (Fin.cons c fun m => ι t₀ (v m) : Fin (k + 1) → X)).mulVec
        (prodState ι s φ) =
      if s c then prodState ι s (Function.update φ t₀ ((opAt g v).mulVec (φ t₀)))
      else prodState ι s φ := by
  have hw : Function.Injective (Fin.cons c fun m => ι t₀ (v m) : Fin (k + 1) → X) := by
    refine Fin.cons_injective_iff.2 ⟨?_, fun m m' h => hv (hι _ _ _ _ h).2⟩
    rintro ⟨m, hm⟩
    exact hc t₀ (v m) hm
  by_cases hs : s c = true
  · rw [if_pos hs, opAt_ctrl_mulVec_of_true g hw fun y hy =>
      prodState_eq_zero_of_ne ι s φ hc y (by simpa [hs] using hy)]
    exact opAt_mulVec_prodState g ι hι s φ t₀ hv
  · rw [if_neg hs, opAt_ctrl_mulVec_of_false g hw fun y hy =>
      prodState_eq_zero_of_ne ι s φ hc y (by simpa [hs] using hy)]

/-- The bit string that shows `z t m` at the wire `ι t m` of each copy and the values `s` at the
classical wires. -/
noncomputable def assemble (ι : Tt → Fin q → X) (s : X → Bool) (z : Tt → Fin q → Bool) :
    X → Bool :=
  fun i =>
    haveI := Classical.propDecidable (∃ p : Tt × Fin q, ι p.1 p.2 = i)
    if h : ∃ p : Tt × Fin q, ι p.1 p.2 = i then z h.choose.1 h.choose.2 else s i

omit [Fintype Tt] in
/-- The assembled bit string at a wire of a copy. -/
theorem assemble_apply (ι : Tt → Fin q → X)
    (hι : ∀ t t' m m', ι t m = ι t' m' → t = t' ∧ m = m') (s : X → Bool)
    (z : Tt → Fin q → Bool) (t : Tt) (m : Fin q) : assemble ι s z (ι t m) = z t m := by
  have h : ∃ p : Tt × Fin q, ι p.1 p.2 = ι t m := ⟨(t, m), rfl⟩
  unfold assemble
  rw [dif_pos h]
  obtain ⟨h1, h2⟩ := hι _ _ _ _ h.choose_spec
  rw [h1, h2]

omit [Fintype Tt] in
/-- The assembled bit string at a classical wire. -/
theorem assemble_of_isClassical (ι : Tt → Fin q → X) (s : X → Bool) (z : Tt → Fin q → Bool)
    {i : X} (hi : IsClassical ι i) : assemble ι s z i = s i := by
  have h : ¬∃ p : Tt × Fin q, ι p.1 p.2 = i := fun ⟨p, hp⟩ => hi p.1 p.2 hp
  unfold assemble
  rw [dif_neg h]

/-- The sum, over all bit strings, of the squared absolute values of the amplitudes of a product
state times a weight that, on the bit strings that agree with `s` on the classical wires,
depends only on the bits at the wire `m₀` of each copy: it is the sum over the values `b t` of
these bits of the weight times the product, over the copies, of the probability that the wire
`m₀` of the copy shows `b t`. -/
theorem sum_normSq_prodState_mul [Fintype X] [DecidableEq X] [DecidableEq Tt] (ι : Tt → Fin q → X)
    (hι : ∀ t t' m m', ι t m = ι t' m' → t = t' ∧ m = m') (s : X → Bool)
    (φ : Tt → (Fin q → Bool) → ℂ) (m₀ : Fin q) (F' : (X → Bool) → ℝ) (F : (Tt → Bool) → ℝ)
    (hF : ∀ y, (∀ i, IsClassical ι i → y i = s i) → F' y = F fun t => y (ι t m₀)) :
    ∑ y, Complex.normSq (prodState ι s φ y) * F' y =
      ∑ b : Tt → Bool, F b *
        ∏ t, ∑ v : Fin q → Bool, if v m₀ = b t then Complex.normSq (φ t v) else 0 := by
  classical
  -- restrict the sum to the assembled bit strings
  have hinj : Function.Injective (assemble ι s) := by
    intro z z' h
    funext t m
    have := congrFun h (ι t m)
    rwa [assemble_apply ι hι, assemble_apply ι hι] at this
  have hstep1 : ∑ y, Complex.normSq (prodState ι s φ y) * F' y =
      ∑ z : Tt → Fin q → Bool, (∏ t, Complex.normSq (φ t (z t))) * F fun t => z t m₀ := by
    symm
    refine Fintype.sum_of_injective (assemble ι s) hinj _ _ ?_ ?_
    · intro y hy
      have hcl : ¬∀ i, IsClassical ι i → y i = s i := by
        intro hcl
        apply hy
        refine ⟨fun t m => y (ι t m), ?_⟩
        funext i
        by_cases hi : IsClassical ι i
        · rw [assemble_of_isClassical ι s _ hi, hcl i hi]
        · unfold IsClassical at hi
          simp only [not_forall, not_not] at hi
          obtain ⟨t, m, rfl⟩ := hi
          rw [assemble_apply ι hι]
      unfold prodState
      rw [if_neg hcl, Complex.normSq_zero, zero_mul]
    · intro z
      have hcl : ∀ i, IsClassical ι i → assemble ι s z i = s i := fun i hi =>
        assemble_of_isClassical ι s z hi
      rw [hF _ hcl]
      unfold prodState
      rw [if_pos hcl, map_prod]
      simp only [assemble_apply ι hι]
  rw [hstep1]
  -- group the bit strings of the copies by the bits at the wire `m₀`
  have hstep2 : ∀ b : Tt → Bool,
      (∏ t, ∑ v : Fin q → Bool, if v m₀ = b t then Complex.normSq (φ t v) else 0) =
        ∑ z : Tt → Fin q → Bool, if (fun t => z t m₀) = b then
          ∏ t, Complex.normSq (φ t (z t)) else 0 := by
    intro b
    have h1 : ∀ t, (∑ v : Fin q → Bool, if v m₀ = b t then Complex.normSq (φ t v) else 0) =
        ∑ v ∈ Finset.univ.filter (fun v : Fin q → Bool => v m₀ = b t),
          Complex.normSq (φ t v) := fun t => (Finset.sum_filter _ _).symm
    simp only [h1]
    rw [Finset.prod_univ_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext z
    simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => funext h, fun h t => congrFun h t⟩
  simp only [hstep2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single fun t => z t m₀]
  · rw [if_pos rfl, mul_comm]
  · intro b _ hb
    rw [if_neg fun h => hb h.symm, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Wire

end Quantum
