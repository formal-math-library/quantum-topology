/-
Two chiral halves of a free boson pair, tensored, with two anticommuting charged fields.
-/
import Canon.Lemmas.Virasoro.BosonPair
import Canon.Lemmas.Virasoro.OuterTensor

/-!
# Two fields that anticommute

The first copy of the Virasoro algebra makes `Sector 0 × Sector μ` a chiral module `Chiral μ`.
On `Chiral μ ⊗ Chiral μ` both copies act.  The charged vertex operator on the left factor, and
the charged operator on the right factor preceded by the parity of the left one, are fields of
weights `(μ²/2, 0)` and `(0, μ²/2)`; for `μ = 1` they are a left and a right moving fermion, and
their product has weights `(1/2, 1/2)`.

## Main definitions and results

* `VirasoroAlgebra.FermionPair.Space μ`, `state μ p`: the state space and its primary states.
* `VirasoroAlgebra.FermionPair.field μ p`: the fields, `isPrimaryField_field`.
-/

noncomputable section

namespace VirasoroAlgebra

namespace FermionPair

open BosonPair (Sector vac atInt between constantTerm)

/-- The sectors of momenta `0` and `μ` as a module of one copy of the Virasoro algebra. -/
def Chiral (μ : ℝ) : Type := Sector 0 × Sector μ

variable (μ : ℝ)

instance : AddCommGroup (Chiral μ) := inferInstanceAs (AddCommGroup (Sector 0 × Sector μ))

instance : Module ℂ (Chiral μ) := inferInstanceAs (Module ℂ (Sector 0 × Sector μ))

instance : LieRingModule VirasoroAlgebra (Chiral μ) where
  bracket x v := (⁅x, v.1⁆, ⁅x, v.2⁆)
  add_lie _ _ _ := Prod.ext (add_lie _ _ _) (add_lie _ _ _)
  lie_add _ _ _ := Prod.ext (lie_add _ _ _) (lie_add _ _ _)
  leibniz_lie _ _ _ := Prod.ext (leibniz_lie _ _ _) (leibniz_lie _ _ _)

instance : LieModule ℂ VirasoroAlgebra (Chiral μ) where
  smul_lie _ _ _ := Prod.ext (smul_lie _ _ _) (smul_lie _ _ _)
  lie_smul _ _ _ := Prod.ext (lie_smul _ _ _) (lie_smul _ _ _)

/-- The pair of sector states as a chiral state. -/
def mk : (Sector 0 × Sector μ) ≃ₗ[ℂ] Chiral μ where
  toFun p := p
  invFun p := p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The action on a pair. -/
theorem lie_mk (x : VirasoroAlgebra) (v : Sector 0) (w : Sector μ) :
    ⁅x, mk μ (v, w)⁆ = mk μ (⁅x, v⁆, ⁅x, w⁆) :=
  rfl

/-- The two chiral primary states. -/
def chiralState (i : Fin 2) : Chiral μ := ![mk μ (vac 0, 0), mk μ (0, vac μ)] i

/-- Their weights and the property of being killed by the raising modes. -/
theorem lie_chiralState (i : Fin 2) :
    ⁅L 0, chiralState μ i⁆ = (BosonPair.weight μ i : ℂ) • chiralState μ i ∧
      ∀ k : ℤ, 0 < k → ⁅L k, chiralState μ i⁆ = 0 := by
  fin_cases i <;>
    exact ⟨by simp [chiralState, BosonPair.weight, lie_mk, (BosonPair.lie_vac _).1,
        ← map_smul, Prod.smul_mk],
      fun k hk => by simp [chiralState, lie_mk, (BosonPair.lie_vac _).2 k hk]⟩

/-- The central element acts by one. -/
theorem lie_C (v : Chiral μ) : ⁅C, v⁆ = v :=
  Prod.ext
    (((OscillatorModule.hasCentralCharge ((0 : ℝ) : ℂ)).lieSubmodule _ v.1).trans (one_smul _ _))
    (((OscillatorModule.hasCentralCharge (μ : ℂ)).lieSubmodule _ v.2).trans (one_smul _ _))

/-- The vacuum is killed by `L_{-1}`. -/
theorem lie_neg_one_chiralState : ⁅L (-1), chiralState μ 0⁆ = 0 := by
  have h : ⁅L (-1), vac 0⁆ = 0 := BosonPair.poly_injective 0 (by
    rw [BosonPair.poly_lie, map_zero, BosonPair.poly_vac, Complex.ofReal_zero,
      Virasoro.Oscillator.L_neg_one_apply_one, zero_smul])
  simp [chiralState, lie_mk, h]

/-- A subspace with both states that is stable under the lowering modes is everything. -/
theorem mem_of_chiralState (Q : Submodule ℂ (Chiral μ)) (hs : ∀ i, chiralState μ i ∈ Q)
    (hl : ∀ k : ℤ, 0 < k → ∀ v ∈ Q, ⁅L (-k), v⁆ ∈ Q) (v : Chiral μ) : v ∈ Q := by
  obtain ⟨⟨x, y⟩, rfl⟩ := (mk μ).surjective v
  have key : ∀ l, mk μ (descendant (vac 0) l, 0) ∈ Q ∧ mk μ (0, descendant (vac μ) l) ∈ Q := by
    intro l
    induction l with
    | nil => exact ⟨hs 0, hs 1⟩
    | cons n l ih =>
      have h1 := hl ((n : ℤ) + 1) (by omega) _ ih.1
      have h2 := hl ((n : ℤ) + 1) (by omega) _ ih.2
      rw [lie_mk, lie_zero] at h1 h2
      simp only [descendant_cons]
      exact ⟨h1, h2⟩
  have hx : mk μ (x, 0) ∈ Q := by
    suffices Virasoro.Oscillator.cyclicSpan ((0 : ℝ) : ℂ) ≤
        (Q.comap ((mk μ).toLinearMap ∘ₗ LinearMap.inl ℂ _ _)).map (BosonPair.poly 0) by
      obtain ⟨u, hu, he⟩ := this (BosonPair.poly_mem 0 x)
      exact BosonPair.poly_injective 0 he ▸ hu
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, rfl⟩
    exact ⟨_, (key l).1, BosonPair.poly_descendant 0 l⟩
  have hy : mk μ (0, y) ∈ Q := by
    suffices Virasoro.Oscillator.cyclicSpan (μ : ℂ) ≤
        (Q.comap ((mk μ).toLinearMap ∘ₗ LinearMap.inr ℂ _ _)).map (BosonPair.poly μ) by
      obtain ⟨u, hu, he⟩ := this (BosonPair.poly_mem μ y)
      exact BosonPair.poly_injective μ he ▸ hu
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, rfl⟩
    exact ⟨_, (key l).2, BosonPair.poly_descendant μ l⟩
  simpa [← map_add] using Q.add_mem hx hy

/-- The constant terms of the two sectors. -/
def chiralComponent : Chiral μ →ₗ[ℂ] (Fin 2 → ℂ) :=
  LinearMap.pi
    ![constantTerm 0 ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ (mk μ).symm.toLinearMap,
      constantTerm μ ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ (mk μ).symm.toLinearMap]

/-- The constant terms of a pair. -/
theorem chiralComponent_mk (v : Sector 0) (w : Sector μ) :
    chiralComponent μ (mk μ (v, w)) = ![constantTerm 0 v, constantTerm μ w] := by
  funext i
  fin_cases i <;> rfl

/-- Lowering modes have no constant terms. -/
theorem chiralComponent_lie {k : ℤ} (hk : 0 < k) (v : Chiral μ) :
    chiralComponent μ ⁅L (-k), v⁆ = 0 := by
  funext i
  fin_cases i
  · exact BosonPair.constantTerm_lie_neg 0 hk v.1
  · exact BosonPair.constantTerm_lie_neg μ hk v.2

/-- The constant terms of the states. -/
theorem chiralComponent_state (i : Fin 2) :
    chiralComponent μ (chiralState μ i) = Pi.single i 1 := by
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [chiralState, chiralComponent_mk, BosonPair.constantTerm_vac]

/-- The parity: `1` on the sector of momentum `0`, `-1` on the other. -/
def parity : Module.End ℂ (Chiral μ) :=
  (mk μ).toLinearMap ∘ₗ LinearMap.prodMap LinearMap.id (-LinearMap.id) ∘ₗ (mk μ).symm.toLinearMap

/-- The parity on a pair. -/
theorem parity_mk (v : Sector 0) (w : Sector μ) : parity μ (mk μ (v, w)) = mk μ (v, -w) :=
  rfl

/-- The parity on the states. -/
theorem parity_chiralState (i : Fin 2) :
    parity μ (chiralState μ i) = (-1 : ℂ) ^ (i : ℕ) • chiralState μ i := by
  fin_cases i <;> simp [chiralState, parity_mk, ← map_smul]

/-- The chiral vertex operator: coefficients of `z^a`. -/
def vertex (a : ℝ) : Module.End ℂ (Chiral μ) :=
  (mk μ).toLinearMap ∘ₗ LinearMap.prod (atInt (between μ 0) (a + μ ^ 2) ∘ₗ LinearMap.snd ℂ _ _)
    (atInt (between 0 μ) a ∘ₗ LinearMap.fst ℂ _ _) ∘ₗ (mk μ).symm.toLinearMap

/-- The vertex operator on a pair. -/
theorem vertex_mk (a : ℝ) (v : Sector 0) (w : Sector μ) :
    vertex μ a (mk μ (v, w)) =
      mk μ (atInt (between μ 0) (a + μ ^ 2) w, atInt (between 0 μ) a v) :=
  rfl

/-- The chiral fields of the two labels: the identity and the vertex operator. -/
def chiralField (i : Fin 2) (a : ℝ) : Module.End ℂ (Chiral μ) :=
  ![if a = 0 then 1 else 0, vertex μ a] i

/-- The commutator of a chiral field with the parity placed after it `j` times and `L m`. -/
theorem lie_chiralField (i : Fin 2) (j : ℕ) (m : ℤ) (a : ℝ) (x : Chiral μ) :
    ⁅L m, chiralField μ i a ((parity μ ^ j) x)⁆ - chiralField μ i a ((parity μ ^ j) ⁅L m, x⁆) =
      ((a - m + BosonPair.weight μ i * (m + 1) : ℝ) : ℂ) •
        chiralField μ i (a - m) ((parity μ ^ j) x) := by
  have hp : ∀ y : Chiral μ, parity μ ⁅L m, y⁆ = ⁅L m, parity μ y⁆ := fun y => by
    obtain ⟨⟨v, w⟩, rfl⟩ := (mk μ).surjective y
    rw [lie_mk, parity_mk, parity_mk, lie_mk, lie_neg]
  have hpj : (parity μ ^ j) ⁅L m, x⁆ = ⁅L m, (parity μ ^ j) x⁆ := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, hp]; rfl
  rw [hpj]
  obtain ⟨⟨v, w⟩, hy⟩ := (mk μ).surjective ((parity μ ^ j) x)
  rw [← hy]
  fin_cases i
  · dsimp only [chiralField, BosonPair.weight]
    by_cases ha : a = 0
    · subst ha
      by_cases hm : (m : ℝ) = 0 <;> simp [hm]
    · by_cases ham : a = (m : ℝ)
      · subst ham
        simp [show m ≠ 0 from fun h => ha (by simp [h])]
      · simp [ha, sub_ne_zero.2 ham]
  · change ⁅L m, vertex μ a _⁆ - vertex μ a _ = (_ : ℂ) • vertex μ (a - m) _
    rw [lie_mk, vertex_mk, vertex_mk, vertex_mk, lie_mk, ← map_sub, ← map_smul]
    congr 1
    refine Prod.ext ?_ ?_
    · change ⁅L m, _⁆ - _ = _ • _
      rw [BosonPair.lie_atInt_between, show a - m + μ ^ 2 = a + μ ^ 2 - m by ring]
      congr 2
      simp [BosonPair.weight]
      ring
    · change ⁅L m, _⁆ - _ = _ • _
      rw [BosonPair.lie_atInt_between]
      congr 2
      simp [BosonPair.weight]
      ring

/-- Powers of `L_{-1}` act sector by sector. -/
theorem toEnd_pow_chiralState_one (n : ℕ) :
    ((LieModule.toEnd ℂ VirasoroAlgebra (Chiral μ) (L (-1))) ^ n) (chiralState μ 1) =
      mk μ (0, ((LieModule.toEnd ℂ VirasoroAlgebra (Sector μ) (L (-1))) ^ n) (vac μ)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, LieModule.toEnd_apply_apply, lie_mk, lie_zero,
      pow_succ', Module.End.mul_apply, LieModule.toEnd_apply_apply]

/-- The chiral fields on the vacuum translate their states. -/
theorem chiralField_vacuum (i : Fin 2) (a : ℝ) :
    chiralField μ i a (chiralState μ 0) = if a = ⌊a⌋₊ then (⌊a⌋₊.factorial : ℂ)⁻¹ •
      ((LieModule.toEnd ℂ VirasoroAlgebra (Chiral μ) (L (-1))) ^ ⌊a⌋₊) (chiralState μ i) else 0 := by
  fin_cases i
  · simp only [chiralField, Fin.zero_eta, Matrix.cons_val_zero]
    by_cases ha : a = 0
    · subst ha
      simp
    · rw [if_neg ha, LinearMap.zero_apply]
      split_ifs with hn
      · rcases hA : ⌊a⌋₊ with _ | n
        · rw [hA, Nat.cast_zero] at hn
          exact absurd hn ha
        · rw [pow_succ, Module.End.mul_apply, LieModule.toEnd_apply_apply,
            lie_neg_one_chiralState, map_zero, smul_zero]
      · rfl
  · change vertex μ a (mk μ (vac 0, 0)) = _
    rw [vertex_mk, map_zero]
    by_cases hn : a = ⌊a⌋₊
    · rw [if_pos hn]
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, a = m := ⟨_, hn⟩
      rw [Nat.floor_natCast, Fin.mk_one, toEnd_pow_chiralState_one, ← BosonPair.between_vac,
        ← map_smul, Prod.smul_mk, smul_zero,
        inv_smul_smul₀ (Nat.cast_ne_zero.2 m.factorial_ne_zero), ← Int.cast_natCast (R := ℝ) m,
        BosonPair.atInt_intCast]
    · rw [if_neg hn]
      by_cases ha : (⌊a⌋ : ℝ) = a
      · have hneg : ⌊a⌋ < 0 := by
          by_contra hge
          refine hn ?_
          rw [← ha, show ((⌊a⌋ : ℤ) : ℝ) = ((⌊a⌋.toNat : ℕ) : ℝ) by
            exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm, Nat.floor_natCast]
        rw [BosonPair.atInt, if_pos ha, BosonPair.between_vac_of_neg μ hneg, Prod.mk_zero_zero,
          map_zero]
      · rw [BosonPair.atInt, if_neg ha, LinearMap.zero_apply, Prod.mk_zero_zero, map_zero]

/-- The field of `i` takes the state `k` to the state `i + k` at the exponent of their weights. -/
theorem chiralComponent_chiralField (i k l : Fin 2) :
    chiralComponent μ (chiralField μ i
      (BosonPair.weight μ l - BosonPair.weight μ i - BosonPair.weight μ k) (chiralState μ k)) l =
      if l = i + k then 1 else 0 := by
  fin_cases i
  · fin_cases k <;> fin_cases l <;>
      simp [chiralField, BosonPair.weight, chiralState, chiralComponent_mk,
        BosonPair.constantTerm_vac] <;>
      split_ifs <;> simp [chiralComponent_mk, BosonPair.constantTerm_vac]
  · change chiralComponent μ (vertex μ _ _) l = _
    fin_cases k <;> fin_cases l
    all_goals
      simp only [chiralState, BosonPair.weight, vertex_mk, chiralComponent_mk, map_zero,
        Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    · simp
    · rw [show μ ^ 2 / 2 - μ ^ 2 / 2 - 0 = ((0 : ℤ) : ℝ) by simp, BosonPair.atInt_intCast,
        show between 0 μ 0 (vac 0) = vac μ from by
          have h := BosonPair.between_vac μ 0
          simpa using h]
      simp [BosonPair.constantTerm_vac]
    · rw [show 0 - μ ^ 2 / 2 - μ ^ 2 / 2 + μ ^ 2 = ((0 : ℤ) : ℝ) by simp; ring,
        BosonPair.atInt_intCast, BosonPair.between_back_zero]
      simp [BosonPair.constantTerm_vac]
    · simp

/-! ### The state space -/

/-- The state space: two copies of the Virasoro algebra act on the two factors. -/
abbrev Space (μ : ℝ) : Type := OuterTensor (Chiral μ) (Chiral μ)

/-- The four primary states. -/
def state (p : Fin 2 × Fin 2) : Space μ :=
  OuterTensor.tmul (chiralState μ p.1) (chiralState μ p.2)

/-- Induction on pure tensors. -/
theorem space_induction {μ : ℝ} {motive : Space μ → Prop} (zero : motive 0)
    (tmul : ∀ v w : Chiral μ, motive (OuterTensor.tmul v w))
    (add : ∀ a b : Space μ, motive a → motive b → motive (a + b)) (v : Space μ) : motive v :=
  TensorProduct.induction_on (motive := motive) v zero tmul add

/-- The first copy acts on the left factor. -/
theorem lie_left (x : VirasoroAlgebra) (v w : Chiral μ) :
    ⁅((x, 0) : VirasoroAlgebra × VirasoroAlgebra), OuterTensor.tmul v w⁆ =
      OuterTensor.tmul ⁅x, v⁆ w := by
  rw [OuterTensor.lie_tmul, zero_lie, OuterTensor.tmul_zero, add_zero]

/-- The second copy acts on the right factor. -/
theorem lie_right (x : VirasoroAlgebra) (v w : Chiral μ) :
    ⁅((0, x) : VirasoroAlgebra × VirasoroAlgebra), OuterTensor.tmul v w⁆ =
      OuterTensor.tmul v ⁅x, w⁆ := by
  rw [OuterTensor.lie_tmul, zero_lie, OuterTensor.zero_tmul, zero_add]

/-- A multiple of the left factor. -/
theorem smul_tmul (c : ℂ) (v w : Chiral μ) :
    OuterTensor.tmul (c • v) w = c • OuterTensor.tmul v w :=
  (TensorProduct.smul_tmul' c v w).symm

/-- A multiple of the right factor. -/
theorem tmul_smul (c : ℂ) (v w : Chiral μ) :
    OuterTensor.tmul v (c • w) = c • OuterTensor.tmul v w :=
  TensorProduct.tmul_smul c v w

/-- Both central elements act by one. -/
theorem lie_C_space (v : Space μ) :
    ⁅((C, 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ = (1 : ℂ) • v ∧
      ⁅((0, C) : VirasoroAlgebra × VirasoroAlgebra), v⁆ = (1 : ℂ) • v := by
  induction v using space_induction with
  | zero => simp
  | tmul v w => rw [lie_left, lie_right, lie_C, lie_C, one_smul]; exact ⟨rfl, rfl⟩
  | add a b ha hb => simp [lie_add, ha, hb]

/-- The weights of the states, and the raising modes kill them. -/
theorem lie_state (p : Fin 2 × Fin 2) :
    (⁅((L 0, 0) : VirasoroAlgebra × VirasoroAlgebra), state μ p⁆ =
        (BosonPair.weight μ p.1 : ℂ) • state μ p ∧
      ⁅((0, L 0) : VirasoroAlgebra × VirasoroAlgebra), state μ p⁆ =
        (BosonPair.weight μ p.2 : ℂ) • state μ p) ∧
      ∀ k : ℤ, 0 < k → ⁅((L k, 0) : VirasoroAlgebra × VirasoroAlgebra), state μ p⁆ = 0 ∧
        ⁅((0, L k) : VirasoroAlgebra × VirasoroAlgebra), state μ p⁆ = 0 := by
  simp only [state, lie_left, lie_right, (lie_chiralState μ _).1, smul_tmul, tmul_smul, and_self,
    true_and]
  intro k hk
  rw [(lie_chiralState μ p.1).2 k hk, (lie_chiralState μ p.2).2 k hk]
  exact ⟨OuterTensor.zero_tmul _, OuterTensor.tmul_zero _⟩

/-- The coefficients along the states. -/
def component : Space μ →ₗ[ℂ] (Fin 2 × Fin 2 → ℂ) :=
  LinearMap.pi fun p => TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂
    (LinearMap.proj p.1 ∘ₗ chiralComponent μ) (LinearMap.proj p.2 ∘ₗ chiralComponent μ))

/-- The coefficients of a pure tensor. -/
theorem component_tmul (v w : Chiral μ) (p : Fin 2 × Fin 2) :
    component μ (OuterTensor.tmul v w) p =
      chiralComponent μ v p.1 * chiralComponent μ w p.2 :=
  rfl

/-- The coefficients of a combination of the states. -/
theorem component_combination (f : Fin 2 × Fin 2 →₀ ℂ) :
    component μ (Finsupp.linearCombination ℂ (state μ) f) = f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]; rfl
  | single q t =>
    rw [Finsupp.linearCombination_single, map_smul]
    funext p
    obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := q
    simp [state, component_tmul, chiralComponent_state, Pi.single_apply, Finsupp.single_apply]
    grind

/-- The images of the lowering modes. -/
def lowering : Submodule ℂ (Space μ) :=
  Submodule.span ℂ {x | ∃ n : ℤ, 0 < n ∧ ∃ v : Space μ,
    x = ⁅((L (-n), 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ ∨
      x = ⁅((0, L (-n)) : VirasoroAlgebra × VirasoroAlgebra), v⁆}

/-- They have no coefficients along the states. -/
theorem component_eq_zero_of_mem_lowering {x : Space μ} (hx : x ∈ lowering μ) :
    component μ x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, hk, u, hu⟩ := hx
    induction u using space_induction generalizing x with
    | zero => rcases hu with rfl | rfl <;> rw [lie_zero, map_zero]
    | tmul v w =>
      rcases hu with rfl | rfl <;> funext p
      · rw [lie_left, component_tmul, chiralComponent_lie μ hk]; simp
      · rw [lie_right, component_tmul, chiralComponent_lie μ hk]; simp
    | add a b ha hb =>
      rcases hu with rfl | rfl
      · rw [lie_add, map_add, ha _ (Or.inl rfl), hb _ (Or.inl rfl), add_zero]
      · rw [lie_add, map_add, ha _ (Or.inr rfl), hb _ (Or.inr rfl), add_zero]
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul t a _ ha => rw [map_smul, ha, smul_zero]

/-- A subspace with the states that is stable under the lowering modes is everything. -/
theorem mem_of_state (S : Submodule ℂ (Space μ)) (hs : ∀ p, state μ p ∈ S)
    (hl : ∀ k : ℤ, 0 < k → ∀ v ∈ S,
      ⁅((L (-k), 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ ∈ S ∧
        ⁅((0, L (-k)) : VirasoroAlgebra × VirasoroAlgebra), v⁆ ∈ S) (v : Space μ) : v ∈ S := by
  induction v using space_induction with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem ha hb
  | tmul v w =>
    have h1 : ∀ (x : Chiral μ) j, OuterTensor.tmul x (chiralState μ j) ∈ S := fun x j =>
      mem_of_chiralState μ
        (S.comap ((TensorProduct.mk ℂ (Chiral μ) (Chiral μ)).flip (chiralState μ j)))
        (fun i => hs (i, j))
        (fun k hk y hy => by
          change OuterTensor.tmul ⁅L (-k), y⁆ (chiralState μ j) ∈ S
          rw [← lie_left]
          exact (hl k hk _ hy).1) x
    exact mem_of_chiralState μ (S.comap (TensorProduct.mk ℂ (Chiral μ) (Chiral μ) v)) (h1 v)
      (fun k hk y hy => by
        change OuterTensor.tmul v ⁅L (-k), y⁆ ∈ S
        rw [← lie_right]
        exact (hl k hk _ hy).2) w

/-- The states are linearly independent. -/
theorem linearIndependent_state : LinearIndependent ℂ (state μ) :=
  linearIndependent_iff.2 fun f hf => Finsupp.ext fun i => by
    have h := congrFun (component_combination μ f) i
    rw [hf, map_zero] at h
    exact h.symm

/-- The states span a complement of the lowering images. -/
theorem isCompl_state : IsCompl (Submodule.span ℂ (Set.range (state μ))) (lowering μ) := by
  refine ⟨Submodule.disjoint_def.2 fun x hx hx' => ?_,
    codisjoint_iff.2 (eq_top_iff.2 fun x _ => mem_of_state μ
      (Submodule.span ℂ (Set.range (state μ)) ⊔ lowering μ)
      (fun p => Submodule.mem_sup_left (Submodule.subset_span ⟨p, rfl⟩))
      (fun k hk v _ =>
        ⟨Submodule.mem_sup_right (show _ ∈ lowering μ from
            Submodule.subset_span ⟨k, hk, v, Or.inl rfl⟩),
          Submodule.mem_sup_right (show _ ∈ lowering μ from
            Submodule.subset_span ⟨k, hk, v, Or.inr rfl⟩)⟩) x)⟩
  obtain ⟨f, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx
  have h := component_eq_zero_of_mem_lowering μ hx'
  rw [← Finsupp.linearCombination_apply] at h ⊢
  rw [component_combination] at h
  rw [show f = 0 from Finsupp.ext fun i => congrFun h i, map_zero]

/-- The states generate. -/
theorem lieSpan_state :
    LieSubmodule.lieSpan ℂ (VirasoroAlgebra × VirasoroAlgebra) (Set.range (state μ)) = ⊤ :=
  eq_top_iff.2 fun v _ => mem_of_state μ
    (LieSubmodule.lieSpan ℂ (VirasoroAlgebra × VirasoroAlgebra)
      (Set.range (state μ))).toSubmodule
    (fun p => LieSubmodule.subset_lieSpan ⟨p, rfl⟩)
    (fun _ _ _ hw => ⟨LieSubmodule.lie_mem _ hw, LieSubmodule.lie_mem _ hw⟩) v

/-- The field of the label `(i, j)`: the chiral fields of `i` and `j` on the two factors, the
left one preceded by `j` parities. -/
def field (p : Fin 2 × Fin 2) (a b : ℝ) : Module.End ℂ (Space μ) :=
  TensorProduct.map (chiralField μ p.1 a * parity μ ^ (p.2 : ℕ)) (chiralField μ p.2 b)

/-- A field on a pure tensor. -/
theorem field_tmul (p : Fin 2 × Fin 2) (a b : ℝ) (v w : Chiral μ) :
    field μ p a b (OuterTensor.tmul v w) =
      OuterTensor.tmul (chiralField μ p.1 a ((parity μ ^ (p.2 : ℕ)) v))
        (chiralField μ p.2 b w) :=
  TensorProduct.map_tmul _ _ _ _

/-- The fields are primary. -/
theorem isPrimaryField_field (p : Fin 2 × Fin 2) :
    IsPrimaryField (field μ p) (BosonPair.weight μ p.1) (BosonPair.weight μ p.2) := by
  intro m a b
  dsimp only
  constructor <;>
    refine LinearMap.ext fun x => ?_ <;>
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LieModule.toEnd_apply_apply,
      LinearMap.smul_apply] <;>
    induction x using space_induction with
    | zero => simp
    | add u v hu hv => rw [map_add, lie_add, lie_add, map_add, map_add, smul_add, ← hu, ← hv]; abel
    | tmul v w => ?_
  · rw [field_tmul, lie_left, lie_left, field_tmul, field_tmul, ← smul_tmul,
      ← lie_chiralField μ p.1 p.2 m a v]
    exact (TensorProduct.sub_tmul _ _ _).symm
  · rw [field_tmul, lie_right, lie_right, field_tmul, field_tmul, ← tmul_smul]
    have h := lie_chiralField μ p.2 0 m b w
    simp only [pow_zero, Module.End.one_apply] at h
    rw [← h]
    exact (TensorProduct.tmul_sub _ _ _).symm

end FermionPair

end VirasoroAlgebra

end
