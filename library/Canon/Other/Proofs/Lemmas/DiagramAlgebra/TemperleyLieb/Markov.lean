import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Assoc
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Trace

/-!
# The Markov property of the trace

Juxtaposing a strand and then capping it against its neighbour does not change the trace, on
either side.
-/

noncomputable section

universe u

namespace Canon

open CategoryTheory Matrix

namespace PlanarMatching

variable {n : ℕ}

/-- The colour matrix of the cup is the indicator of equal colours at its two ends. -/
theorem colourMatrix_cup (a : Fin 0 → Bool) (b : Fin 2 → Bool) :
    cup.colourMatrix a b = if b 0 = b 1 then 1 else 0 := by
  rw [colourMatrix_apply]
  refine if_congr ⟨fun h => (h (Sum.inr 1) : _), fun h x => ?_⟩ rfl rfl
  rcases x with i | i
  · exact i.elim0
  · fin_cases i
    · exact h.symm
    · exact h

/-- The colour matrix of the cap is the indicator of equal colours at its two ends. -/
theorem colourMatrix_cap (a : Fin 2 → Bool) (b : Fin 0 → Bool) :
    cap.colourMatrix a b = if a 0 = a 1 then 1 else 0 := by
  rw [colourMatrix_apply]
  refine if_congr ⟨fun h => (h (Sum.inl 1) : _), fun h x => ?_⟩ rfl rfl
  rcases x with i | i
  · fin_cases i
    · exact h.symm
    · exact h
  · exact i.elim0

/-- A colouring of juxtaposed points restricts to colourings of the two blocks. -/
theorem appendEquiv_symm_apply {k l : ℕ} (c : Fin (k + l) → Bool) :
    (appendEquiv k l).symm c = (fun i => c (Fin.castAdd l i), fun i => c (Fin.natAdd k i)) :=
  rfl

/-- Extending a colouring by one point with a given colour. -/
theorem sum_snoc (f : (Fin (n + 1) → Bool) → ℕ) :
    ∑ c, f c = ∑ a : Fin n → Bool, ∑ u, f (Fin.snoc a u) := by
  rw [← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- Markov property at the right end: closing the added strand through a cap-cup leaves the colour
trace unchanged. -/
theorem trace_markov_right (Y : PlanarMatching (n + 1) (n + 1)) :
    ((Y.tensor (PlanarMatching.id 1)).colourMatrix *
        (reindex (appendEquiv n 2) (appendEquiv n 2)
          (kroneckerMap (· * ·) 1 (cap.colourMatrix * cup.colourMatrix)))).trace =
      Y.colourMatrix.trace := by
  have e₁ : ∀ (a : Fin (n + 1) → Bool) (u : Bool) (i : Fin (n + 1)),
      (Fin.snoc a u : Fin (n + 1 + 1) → Bool) (Fin.castAdd 1 i) = a i := fun a u i =>
    Fin.snoc_castSucc (α := fun _ => Bool) u a i
  have e₂ : ∀ (a : Fin (n + 1) → Bool) (u : Bool) (i : Fin 1),
      (Fin.snoc a u : Fin (n + 1 + 1) → Bool) (Fin.natAdd (n + 1) i) = u := fun a u i => by
    rw [show Fin.natAdd (n + 1) i = Fin.last (n + 1) from Fin.ext (by simp), Fin.snoc_last]
  have e₃ : ∀ (a : Fin (n + 1) → Bool) (u : Bool) (i : Fin n),
      (Fin.snoc a u : Fin (n + 1 + 1) → Bool) (Fin.castAdd 2 i) = a i.castSucc := fun a u i => by
    rw [show Fin.castAdd 2 i = i.castSucc.castSucc from rfl, Fin.snoc_castSucc]
  have e₄ : ∀ (a : Fin (n + 1) → Bool) (u : Bool),
      (Fin.snoc a u : Fin (n + 1 + 1) → Bool) (Fin.natAdd n (0 : Fin 2)) = a (Fin.last n) :=
    fun a u => by
      rw [show Fin.natAdd n (0 : Fin 2) = (Fin.last n).castSucc from Fin.ext (by simp),
        Fin.snoc_castSucc]
  have e₅ : ∀ (a : Fin (n + 1) → Bool) (u : Bool),
      (Fin.snoc a u : Fin (n + 1 + 1) → Bool) (Fin.natAdd n (1 : Fin 2)) = u := fun a u => by
    rw [show Fin.natAdd n (1 : Fin 2) = Fin.last (n + 1) from Fin.ext (by simp), Fin.snoc_last]
  simp only [Matrix.trace, diag_apply, mul_apply, colourMatrix_tensor, colourMatrix_id,
    reindex_apply, submatrix_apply, appendEquiv_symm_apply, kroneckerMap_apply]
  rw [sum_snoc (n := n + 1)]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [sum_snoc (n := n + 1), colourMatrix_cap, colourMatrix_cup, Fintype.sum_unique,
    one_apply, funext_iff, Fin.forall_fin_one, e₁, e₂, e₃, e₄, e₅]
  rw [Finset.sum_eq_single (a (Fin.last n))]
  · rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single (a (Fin.last n))]
      · simp
      · intro v _ hv
        simp [Ne.symm hv]
      · simp
    · intro b _ hb
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases h : a (Fin.last n) = v ∧ (∀ i : Fin n, b i.castSucc = a i.castSucc) ∧
          b (Fin.last n) = v
      · refine absurd (funext fun i => ?_) hb
        exact i.lastCases (h.2.2.trans h.1.symm) h.2.1
      · split_ifs <;> simp_all
    · simp
  · intro u _ hu
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun v _ => ?_
    split_ifs <;> simp_all
  · simp

/-- The colourings of a line that begins with two single points. -/
def consTwoEquiv (n : ℕ) :
    (Bool × Bool) × (Fin n → Bool) ≃ (Fin (1 + (1 + n)) → Bool) :=
  (Equiv.prodAssoc _ _ _).trans <|
    (Equiv.prodCongr (Equiv.funUnique (Fin 1) Bool).symm
      ((Equiv.prodCongr (Equiv.funUnique (Fin 1) Bool).symm (Equiv.refl _)).trans
        (appendEquiv 1 n))).trans (appendEquiv 1 (1 + n))

/-- Splitting a colouring after two prepended colours returns the two colours and the rest. -/
theorem consTwoEquiv_symm_cast (v u : Bool) (r : Fin n → Bool) :
    (appendEquiv 2 n).symm (fun i => consTwoEquiv n ((v, u), r) (Fin.cast (by omega) i)) =
      (![v, u], r) := by
  have hp : ∀ (i : Fin 1 ⊕ Fin n),
      appendEquiv 1 n (Function.const _ u, r) (finSumFinEquiv i) =
        Sum.elim (Function.const _ u) r i := appendEquiv_apply _ _
  have hq : ∀ (i : Fin 1 ⊕ Fin (1 + n)), consTwoEquiv n ((v, u), r) (finSumFinEquiv i) =
      Sum.elim (Function.const _ v) (appendEquiv 1 n (Function.const _ u, r)) i :=
    appendEquiv_apply _ _
  rw [appendEquiv_symm_apply]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i
    · refine (congrArg (consTwoEquiv n ((v, u), r)) (Fin.ext ?_)).trans (hq (Sum.inl 0))
      simp
    · refine (congrArg (consTwoEquiv n ((v, u), r)) (Fin.ext ?_)).trans
        ((hq (Sum.inr (finSumFinEquiv (Sum.inl 0)))).trans (hp (Sum.inl 0)))
      simp
  · refine (congrArg (consTwoEquiv n ((v, u), r)) (Fin.ext ?_)).trans
      ((hq (Sum.inr (finSumFinEquiv (Sum.inr i)))).trans (hp (Sum.inr i)))
    simp
    omega

/-- Markov property at the left end: closing the added strand through a cap-cup leaves the colour
trace unchanged. -/
theorem trace_markov_left (Y : PlanarMatching (1 + n) (1 + n)) :
    (((PlanarMatching.id 1).tensor Y).colourMatrix *
        (reindex (appendEquiv 2 n) (appendEquiv 2 n)
          (kroneckerMap (· * ·) (cap.colourMatrix * cup.colourMatrix) 1)).submatrix
          (fun (a : Fin (1 + (1 + n)) → Bool) (i : Fin (2 + n)) => a (Fin.cast (by omega) i))
          (fun (a : Fin (1 + (1 + n)) → Bool) (i : Fin (2 + n)) => a
              (Fin.cast (by omega) i))).trace =
      Y.colourMatrix.trace := by
  have h₁ : ∀ (v u : Bool) (r : Fin n → Bool),
      (appendEquiv 1 (1 + n)).symm (consTwoEquiv n ((v, u), r)) =
        (Function.const _ v, appendEquiv 1 n (Function.const _ u, r)) := fun v u r =>
    Equiv.symm_apply_apply _ _
  have h₂ : ∀ f : (Fin (1 + n) → Bool) → ℕ, ∑ u, ∑ r, f (appendEquiv 1 n (Function.const _ u, r)) =
      ∑ c, f c := fun f => by
    rw [← ((Equiv.prodCongr (Equiv.funUnique (Fin 1) Bool).symm (Equiv.refl _)).trans
      (appendEquiv 1 n)).sum_comp f, Fintype.sum_prod_type]
    rfl
  simp only [Matrix.trace, diag_apply, mul_apply, colourMatrix_tensor, colourMatrix_id,
    reindex_apply, submatrix_apply, kroneckerMap_apply]
  rw [← (consTwoEquiv n).sum_comp, ← h₂]
  simp only [← (consTwoEquiv n).sum_comp (fun c : Fin (1 + (1 + n)) → Bool => (_ : ℕ)),
    Fintype.sum_prod_type, h₁, consTwoEquiv_symm_cast, colourMatrix_cap, colourMatrix_cup,
    Fintype.sum_unique, one_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single r]
        · simp
        · intro r' _ hr'
          simp [hr']
        · simp
      · intro u' _ hu'
        refine Finset.sum_eq_zero fun r' _ => ?_
        simp [Ne.symm hu']
      · simp
    · intro v' _ hv'
      refine Finset.sum_eq_zero fun u' _ => Finset.sum_eq_zero fun r' _ => ?_
      have : (Function.const (Fin 1) u : Fin 1 → Bool) ≠ Function.const _ v' := fun e =>
        hv' (congrFun e 0).symm
      simp [this]
    · simp
  · intro v _ hv
    refine Finset.sum_eq_zero fun v' _ => Finset.sum_eq_zero fun u' _ =>
      Finset.sum_eq_zero fun r' _ => ?_
    simp [hv]
  · simp

end PlanarMatching

namespace TL

open PlanarMatching

variable {R : Type u} [CommRing R] {δ : R} {n k : ℕ}

/-- The Markov property on the right: capping a juxtaposed strand against the last one. -/
theorem closureTrace_markov_right (y : TLCat.of δ (n + 1) ⟶ TLCat.of δ (n + 1)) :
    closureTrace (tensorHom δ y (𝟙 (TLCat.of δ 1)) ≫
        tensorHom δ (n := n) (m := n) (n' := 2) (m' := 2) (𝟙 (TLCat.of δ n))
          (diagram δ cap ≫ diagram δ cup)) = closureTrace y := by
  induction y using hom_induction with
  | h0 => rw [zero_tensorHom]; exact (congrArg _ Limits.zero_comp).trans (by simp)
  | hadd y y' h h' =>
    rw [add_tensorHom, map_add, ← h, ← h', ← map_add]
    exact congrArg _ (Preadditive.add_comp _ _ _ _ _ _)
  | hsingle Y a =>
    rw [smul_tensorHom, map_smul]
    refine (congrArg _ (Linear.smul_comp _ _ _ a _ _)).trans ((map_smul _ _ _).trans ?_)
    congr 1
    rw [← diagram_id, ← diagram_id, diagram_comp, tensorHom_smul, tensorHom_diagram,
      tensorHom_diagram]
    refine (congrArg _ ((Linear.comp_smul _ _ _ _ _ _).trans
      (congrArg _ (diagram_comp δ _ _)))).trans ?_
    rw [map_smul, map_smul, closureTrace_diagram, closureTrace_diagram, smul_eq_mul, smul_eq_mul,
      ← pow_add, ← pow_add]
    congr 1
    refine Nat.pow_right_injective le_rfl ?_
    simp only [pow_add, ← trace_colourMatrix, ← smul_eq_mul, ← Matrix.trace_smul]
    rw [← colourMatrix_mul, ← trace_markov_right Y]
    refine congrArg _ ?_
    rw [← Matrix.mul_smul]
    congr 1
    rw [colourMatrix_tensor, colourMatrix_id, colourMatrix_mul, Matrix.kronecker_smul]
    rfl

/-- The Markov property on the left. -/
theorem closureTrace_markov_left (y : TLCat.of δ (1 + n) ⟶ TLCat.of δ (1 + n)) :
    closureTrace (tensorHom δ (𝟙 (TLCat.of δ 1)) y ≫
        eqToHom (of_congr (show 1 + (1 + n) = 2 + n by omega)) ≫
          tensorHom δ (diagram δ cap ≫ diagram δ cup) (𝟙 (TLCat.of δ n)) ≫
            eqToHom (of_congr (show 2 + n = 1 + (1 + n) by omega))) = closureTrace y := by
  induction y using hom_induction with
  | h0 => simp [tensorHom_zero]
  | hadd y y' h h' => simp [tensorHom_add, h, h']
  | hsingle Y a =>
    simp only [tensorHom_smul, map_smul, Linear.smul_comp]
    congr 1
    rw [← diagram_id, ← diagram_id, diagram_comp, smul_tensorHom, tensorHom_diagram,
      tensorHom_diagram, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, ← diagram_cast,
      diagram_comp, map_smul, map_smul, closureTrace_diagram, closureTrace_diagram, smul_eq_mul,
      smul_eq_mul, ← pow_add, ← pow_add]
    congr 1
    refine Nat.pow_right_injective le_rfl ?_
    simp only [pow_add, ← trace_colourMatrix, ← smul_eq_mul, ← Matrix.trace_smul]
    rw [← colourMatrix_mul, ← trace_markov_left Y]
    refine congrArg _ ?_
    rw [← Matrix.mul_smul]
    congr 1
    rw [colourMatrix_cast, colourMatrix_tensor, colourMatrix_id, colourMatrix_mul,
      Matrix.smul_kronecker]
    rfl

end TL

end Canon
