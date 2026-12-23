/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.GeneratorRegularity

/-!
# The derivatives of the equations of the generators along root subgroups

Along the root subgroups of the two copies of the Borel subgroup the derivative of an equation of
the unit or of a crossing is a combination, with invariant coefficients, of equations of higher
level, the level of the entry `(k, l)` being `k - l` and that of the equation of a crossing zero.

## Main results

* `OblomkovRozansky.exists_lie_unitRow`, `OblomkovRozansky.exists_lie_crossingRow`.
-/

noncomputable section

open Matrix MatrixFactorization

namespace OblomkovRozansky

variable {n : ℕ}

/-- The matrix unit of a root. -/
def rootMatrix (r : Root n 2) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.single r.row r.col 1

/-- The derivative of `X̃` along a root. -/
def framedDeriv (r : Root n 2) (z : (configurationSpace n 2).Point) :
    Matrix (Fin n) (Fin n) ℂ :=
  if r.copy = 0 then framedX z * rootMatrix r - rootMatrix r * framedX z else 0

/-- The derivative of `u` along a root. -/
def transitionDeriv (r : Root n 2) (z : (configurationSpace n 2).Point) :
    Matrix (Fin n) (Fin n) ℂ :=
  if r.copy = 0 then -(rootMatrix r * transition z) else transition z * rootMatrix r

/-- A function quadratic along a root has the linear coefficient as derivative. -/
theorem lie_eq_of_quadratic {r : Root n 2} {f f₁ f₂ : (configurationSpace n 2).Point → ℂ}
    (h : ∀ (t : ℂ) z, f ((rootSubgroup (G := GL (Fin n) ℂ) r t)⁻¹ • z) =
      f z + t * f₁ z + t ^ 2 * f₂ z) :
    (configurationSpace n 2).lie (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) ℂ)
      r f = f₁ := by
  rw [BorelSpace.lie]
  refine curveDeriv_eq fun φ => ?_
  have e : (fun t => φ ((configurationSpace n 2).mapRep (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) ℂ)
      (rootSubgroup r t) f)) =
      fun t => φ f + t * φ f₁ + t ^ 2 * φ f₂ := by
    funext t
    rw [show (configurationSpace n 2).mapRep (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) ℂ)
      (rootSubgroup r t) f =
      f + t • f₁ + t ^ 2 • f₂ from funext fun z => by simp [h t z]]
    simp
  rw [e]
  have h1 : HasDerivAt (fun t : ℂ => t * φ f₁) (φ f₁) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).mul_const (φ f₁)
  have h2 : HasDerivAt (fun t : ℂ => t ^ 2 * φ f₂) 0 0 := by
    simpa [pow_two] using ((hasDerivAt_id (0 : ℂ)).fun_mul (hasDerivAt_id 0)).mul_const (φ f₂)
  simpa using ((hasDerivAt_const (0 : ℂ) (φ f)).fun_add h1).fun_add h2

theorem transvection_eq (r : Root n 2) (t : ℂ) :
    transvection r.row r.col t = 1 + t • rootMatrix r := by
  simp [transvection, rootMatrix, Matrix.smul_single]

theorem inv_borelTransvection (r : Root n 2) (t : ℂ) :
    ((borelTransvection r.row r.col r.row_lt_col t : GL (Fin n) ℂ)⁻¹).val =
      1 + (-t) • rootMatrix r := by
  rw [← transvection_eq]
  rfl

/-- `X̃` along a root. -/
theorem framedX_rootSubgroup (r : Root n 2) (t : ℂ) (z : (configurationSpace n 2).Point) :
    framedX ((rootSubgroup (G := GL (Fin n) ℂ) r t)⁻¹ • z) = framedX z + t • framedDeriv r z +
      t ^ 2 • (if r.copy = 0 then -(rootMatrix r * framedX z * rootMatrix r) else 0) := by
  rw [rootSubgroup_inv, framedX_smul]
  by_cases h : r.copy = 0
  · simp only [rootSubgroup, h, Function.update_self, inv_borelTransvection,
      coe_borelTransvection, transvection_eq, framedDeriv, if_true, neg_neg, inv_one, one_pow,
      Units.val_one, one_smul, Prod.fst_one]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, neg_smul, Matrix.neg_mul, smul_sub, smul_neg, smul_smul, Matrix.mul_assoc,
      pow_two, smul_add]
    abel
  · have hz : (Function.update (1 : Fin 2 → borelSubgroup n) r.copy
        (borelTransvection r.row r.col r.row_lt_col (-t))) 0 = 1 :=
      Function.update_of_ne (Ne.symm h) _ _
    simp [rootSubgroup, hz, framedDeriv, h]

/-- `u` along a root. -/
theorem transition_rootSubgroup (r : Root n 2) (t : ℂ) (z : (configurationSpace n 2).Point) :
    transition ((rootSubgroup (G := GL (Fin n) ℂ) r t)⁻¹ • z) =
      transition z + t • transitionDeriv r z := by
  rw [rootSubgroup_inv, transition_smul]
  rcases Fin.exists_fin_two.1 ⟨r.copy, rfl⟩ with h | h
  · simp only [rootSubgroup, transitionDeriv, h, if_true]
    simp [coe_borelTransvection, transvection_eq, Matrix.add_mul]
  · simp only [rootSubgroup, transitionDeriv, h, Function.update_self, inv_borelTransvection,
      neg_neg]
    simp [Matrix.mul_add]

theorem lie_framedX (r : Root n 2) (k l : Fin n) :
    (configurationSpace n 2).lie (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) ℂ)
      r (fun z => framedX z k l) =
      fun z => framedDeriv r z k l :=
  lie_eq_of_quadratic (f₂ := fun z =>
    (if r.copy = 0 then -(rootMatrix r * framedX z * rootMatrix r) else 0) k l) fun t z => by
      rw [framedX_rootSubgroup]
      split_ifs <;> simp

theorem lie_transition (r : Root n 2) (k l : Fin n) :
    (configurationSpace n 2).lie (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) ℂ)
      r (fun z => transition z k l) =
      fun z => transitionDeriv r z k l :=
  lie_eq_of_quadratic (f₂ := fun _ => 0) fun t z => by
    rw [transition_rootSubgroup]
    simp

theorem mul_rootMatrix_apply (M : Matrix (Fin n) (Fin n) ℂ) (r : Root n 2) (k l : Fin n) :
    (M * rootMatrix r) k l = if l = r.col then M k r.row else 0 := by
  by_cases h : l = r.col
  · subst h
    simp [rootMatrix]
  · simp [rootMatrix, h]

theorem rootMatrix_mul_apply (M : Matrix (Fin n) (Fin n) ℂ) (r : Root n 2) (k l : Fin n) :
    (rootMatrix r * M) k l = if k = r.row then M r.col l else 0 := by
  by_cases h : k = r.row
  · subst h
    simp [rootMatrix]
  · simp [rootMatrix, h]

/-- The combinations, with invariant coefficients, of the equations of level above `m`. -/
def upperSpan (row : Root n 2 → (configurationSpace n 2).Point → ℂ) (level : Root n 2 → ℕ)
    (m : ℕ) : Submodule ℂ ((configurationSpace n 2).Point → ℂ) where
  carrier := {f | ∃ C : Root n 2 → (configurationSpace n 2).Point → ℂ,
    (∀ c, C c ∈ (configurationSpace n 2).leftInvariants) ∧
    (∀ c, ¬m < level c → C c = 0) ∧ f = ∑ c, C c * row c}
  zero_mem' := ⟨0, fun _ => zero_mem _, fun _ _ => rfl, by simp⟩
  add_mem' := by
    rintro f g ⟨C, hC, hC0, rfl⟩ ⟨D, hD, hD0, rfl⟩
    exact ⟨C + D, fun c => add_mem (hC c) (hD c), fun c h => by simp [hC0 c h, hD0 c h],
      by simp [add_mul, Finset.sum_add_distrib]⟩
  smul_mem' := by
    rintro a f ⟨C, hC, hC0, rfl⟩
    exact ⟨a • C, fun c => Subalgebra.smul_mem _ (hC c) a, fun c h => by simp [hC0 c h],
      by simp [Finset.smul_sum]⟩

variable {row : Root n 2 → (configurationSpace n 2).Point → ℂ} {level : Root n 2 → ℕ} {m : ℕ}

theorem row_mem_upperSpan {c : Root n 2} (h : m < level c) : row c ∈ upperSpan row level m := by
  classical
  refine ⟨fun d => if d = c then 1 else 0, fun d => ?_, fun d hd => if_neg ?_, ?_⟩
  · dsimp only
    split_ifs
    exacts [one_mem _, zero_mem _]
  · rintro rfl
    exact hd h
  · simp

theorem mul_mem_upperSpan {a f : (configurationSpace n 2).Point → ℂ}
    (ha : a ∈ (configurationSpace n 2).leftInvariants) (hf : f ∈ upperSpan row level m) :
    a * f ∈ upperSpan row level m := by
  obtain ⟨C, hC, hC0, rfl⟩ := hf
  exact ⟨fun c => a * C c, fun c => mul_mem ha (hC c), fun c h => by simp [hC0 c h],
    by simp [Finset.mul_sum, mul_assoc]⟩

theorem fun_if_mem_upperSpan {P : Prop} [Decidable P]
    {f : (configurationSpace n 2).Point → ℂ} (h : P → f ∈ upperSpan row level m) :
    (fun z => if P then f z else 0) ∈ upperSpan row level m := by
  by_cases hP : P
  · simpa [hP] using h hP
  · rw [show (fun z => if P then f z else 0) = 0 from funext fun z => if_neg hP]
    exact zero_mem _

/-- The derivative of an entry of `X̃` involves entries further below the diagonal. -/
theorem framedDeriv_mem
    (hX : ∀ k l : Fin n, l < k → m < (k : ℕ) - (l : ℕ) →
      (fun z => framedX z k l) ∈ upperSpan row level m)
    {k l : Fin n} (hkl : l ≤ k) (hm : m ≤ (k : ℕ) - (l : ℕ)) (r : Root n 2)
    (hne : ¬(k = r.row ∧ l = r.col)) :
    (fun z => framedDeriv r z k l) ∈ upperSpan row level m := by
  have hrc : (r.row : ℕ) < r.col := r.row_lt_col
  have hkl' : (l : ℕ) ≤ k := hkl
  rw [show (fun z => framedDeriv r z k l) = fun z => if r.copy = 0 then
    ((fun y => if l = r.col then framedX y k r.row else 0) -
      fun y => if k = r.row then framedX y r.col l else 0) z else 0 from funext fun z => by
    unfold framedDeriv
    split_ifs <;> simp [mul_rootMatrix_apply, rootMatrix_mul_apply, *]]
  refine fun_if_mem_upperSpan fun _ => Submodule.sub_mem _ (fun_if_mem_upperSpan fun h => ?_)
    (fun_if_mem_upperSpan fun h => ?_)
  · subst h
    exact hX k r.row (lt_of_lt_of_le r.row_lt_col hkl) (by omega)
  · subst h
    exact hX r.col l (lt_of_le_of_lt hkl r.row_lt_col) (by omega)

/-- The level of an equation of the unit. -/
def rootLevel (a : Root n 2) : ℕ :=
  (a.col : ℕ) - (a.row : ℕ)

theorem framedX_mem_upperSpan_unit {k l : Fin n} (h : l < k) (hm : m < (k : ℕ) - (l : ℕ)) :
    (fun z => framedX z k l) ∈ upperSpan unitRow rootLevel m := by
  rw [show (fun z => framedX z k l) = unitRow (⟨0, l, k, h⟩ : Root n 2) from
    funext fun z => by simp [unitRow]]
  exact row_mem_upperSpan hm

theorem transition_mem_upperSpan_unit {k l : Fin n} (h : l < k) (hm : m < (k : ℕ) - (l : ℕ)) :
    (fun z => transition z k l) ∈ upperSpan unitRow rootLevel m := by
  rw [show (fun z => transition z k l) = unitRow (⟨1, l, k, h⟩ : Root n 2) from
    funext fun z => by simp [unitRow]]
  exact row_mem_upperSpan hm

theorem transitionDeriv_mem
    {k l : Fin n} (r : Root n 2)
    (h₀ : r.copy = 0 → k = r.row → (fun z => transition z r.col l) ∈ upperSpan row level m)
    (h₁ : r.copy ≠ 0 → l = r.col → (fun z => transition z k r.row) ∈ upperSpan row level m) :
    (fun z => transitionDeriv r z k l) ∈ upperSpan row level m := by
  by_cases h : r.copy = 0
  · rw [show (fun z => transitionDeriv r z k l) =
      -fun z => if k = r.row then transition z r.col l else 0 from funext fun z => by
      simp [transitionDeriv, h, rootMatrix_mul_apply]]
    exact Submodule.neg_mem _ (fun_if_mem_upperSpan (h₀ h))
  · rw [show (fun z => transitionDeriv r z k l) =
      fun z => if l = r.col then transition z k r.row else 0 from funext fun z => by
      simp [transitionDeriv, h, mul_rootMatrix_apply]]
    exact fun_if_mem_upperSpan (h₁ h)

/-- The derivatives of the equations of the unit. -/
theorem exists_lie_unitRow (r b : Root n 2) :
    (configurationSpace n 2).lie (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) ℂ)
      r (unitRow b) ∈ upperSpan unitRow rootLevel (rootLevel b) := by
  have hb : (b.row : ℕ) < b.col := b.row_lt_col
  have hr : (r.row : ℕ) < r.col := r.row_lt_col
  by_cases h : b.copy = 0
  · rw [show unitRow b = fun z => framedX z b.col b.row from funext fun z => if_pos h,
      lie_framedX]
    refine framedDeriv_mem (fun k l => framedX_mem_upperSpan_unit) b.row_lt_col.le le_rfl r ?_
    rintro ⟨e, e'⟩
    rw [e, e'] at hb
    omega
  · rw [show unitRow b = fun z => transition z b.col b.row from funext fun z => if_neg h,
      lie_transition]
    refine transitionDeriv_mem r (fun _ e => ?_) fun _ e => ?_
    · exact transition_mem_upperSpan_unit (b.row_lt_col.trans (e ▸ r.row_lt_col))
        (by rw [rootLevel, e]; rw [e] at hb; omega)
    · exact transition_mem_upperSpan_unit ((e ▸ r.row_lt_col : r.row < b.row).trans b.row_lt_col)
        (by rw [rootLevel, e]; rw [e] at hb; omega)

/-- The level of an equation of a crossing. -/
def crossingLevel (i : Fin (n - 1)) (a : Root n 2) : ℕ :=
  if a = crossingRoot i then 0 else rootLevel a

theorem framedX_mem_upperSpan_crossing {i : Fin (n - 1)} {k l : Fin n} (h : l < k)
    (hm : m < (k : ℕ) - (l : ℕ)) :
    (fun z => framedX z k l) ∈ upperSpan (crossingRow i) (crossingLevel i) m := by
  have hne : (⟨0, l, k, h⟩ : Root n 2) ≠ crossingRoot i := fun e =>
    absurd (congrArg Root.copy e) (by simp [crossingRoot])
  rw [show (fun z => framedX z k l) = crossingRow i (⟨0, l, k, h⟩ : Root n 2) from
    funext fun z => by simp [crossingRow_of_ne i hne, unitRow]]
  exact row_mem_upperSpan (by rw [crossingLevel, if_neg hne]; exact hm)

theorem transition_mem_upperSpan_crossing {i : Fin (n - 1)} {k l : Fin n} (h : l < k)
    (hm : m < (k : ℕ) - (l : ℕ)) (hkl : ¬(k = rightStrand i ∧ l = leftStrand i)) :
    (fun z => transition z k l) ∈ upperSpan (crossingRow i) (crossingLevel i) m := by
  have hne : (⟨1, l, k, h⟩ : Root n 2) ≠ crossingRoot i := fun e => by
    obtain ⟨-, h1, h2⟩ := (Root.ext_iff).1 e
    exact hkl ⟨h2, h1⟩
  rw [show (fun z => transition z k l) = crossingRow i (⟨1, l, k, h⟩ : Root n 2) from
    funext fun z => by simp [crossingRow_of_ne i hne, unitRow]]
  exact row_mem_upperSpan (by rw [crossingLevel, if_neg hne]; exact hm)

theorem lie_sub {r : Root n 2} {f g : (configurationSpace n 2).Point → ℂ}
    (hf : f ∈ regularMaps (configurationSpace n 2).ring ℂ)
    (hg : g ∈ regularMaps (configurationSpace n 2).ring ℂ) :
    (configurationSpace n 2).lie (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) ℂ)
      r (f - g) =
      (configurationSpace n 2).lie (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) ℂ)
      r f - (configurationSpace n 2).lie (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) ℂ)
      r g := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ g,
    BorelSpace.lie_add isRationalRep_trivial r hf (Submodule.smul_mem _ _ hg),
    BorelSpace.lie_smul isRationalRep_trivial r _ hg, neg_one_smul, ← sub_eq_add_neg]

theorem lie_mul {r : Root n 2} {f g : (configurationSpace n 2).Point → ℂ}
    (hf : f ∈ regularMaps (configurationSpace n 2).ring ℂ)
    (hg : g ∈ regularMaps (configurationSpace n 2).ring ℂ) :
    (configurationSpace n 2).lie (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) ℂ)
      r (f * g) =
      (configurationSpace n 2).lie (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) ℂ)
      r f * g + f * (configurationSpace n 2).lie (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) ℂ)
      r g :=
  BorelSpace.lie_bilinear isRationalRep_trivial isRationalRep_trivial (LinearMap.mul ℂ ℂ)
    (fun _ _ _ => rfl) r hf hg

/-- The derivatives of the equation of a crossing. -/
theorem exists_lie_crossingRoot (i : Fin (n - 1)) (r : Root n 2) :
    (configurationSpace n 2).lie (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) ℂ)
      r (crossingRow i (crossingRoot i)) ∈
      upperSpan (crossingRow i) (crossingLevel i) 0 := by
  set lo := leftStrand i
  set hi := rightStrand i
  set S := configurationSpace n 2
  have hlov : (lo : ℕ) = i := rfl
  have hhiv : (hi : ℕ) = i + 1 := rfl
  have hr : (r.row : ℕ) < r.col := r.row_lt_col
  have hmem : ∀ {f}, f ∈ S.leftInvariants → f ∈ regularMaps S.ring ℂ := fun hf =>
    regularMaps_complex.2 (BorelSpace.mem_leftInvariants.1 hf).1
  have ha := transition_mem (n := n) lo lo
  have hb := transition_mem (n := n) hi lo
  have hd := sub_mem (framedX_mem (n := n) lo lo) (framedX_mem hi hi)
  have hw := framedX_mem (n := n) lo hi
  have hlie : S.lie (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) ℂ)
      r (crossingRow i (crossingRoot i)) =
      (fun z => transitionDeriv r z lo lo) *
          ((fun z => framedX z lo lo) - fun z => framedX z hi hi) +
        (fun z => transition z lo lo) *
          ((fun z => framedDeriv r z lo lo) - fun z => framedDeriv r z hi hi) +
        ((fun z => transitionDeriv r z hi lo) * (fun z => framedX z lo hi) +
          (fun z => transition z hi lo) * fun z => framedDeriv r z lo hi) := by
    rw [crossingRow_crossingRoot, ← lie_transition, ← lie_transition, ← lie_framedX, ← lie_framedX,
      ← lie_framedX, ← lie_sub (hmem (framedX_mem lo lo)) (hmem (framedX_mem hi hi)),
      ← lie_mul (hmem ha) (hmem hd), ← lie_mul (hmem hb) (hmem hw),
      ← BorelSpace.lie_add isRationalRep_trivial r (hmem (mul_mem ha hd)) (hmem (mul_mem hb hw))]
    rfl
  rw [hlie]
  have hX : ∀ k l : Fin n, l < k → 0 < (k : ℕ) - (l : ℕ) →
      (fun z => framedX z k l) ∈ upperSpan (crossingRow i) (crossingLevel i) 0 :=
    fun k l => framedX_mem_upperSpan_crossing
  have hdiag : ∀ k : Fin n, (fun z => framedDeriv r z k k) ∈
      upperSpan (crossingRow i) (crossingLevel i) 0 := fun k =>
    framedDeriv_mem hX le_rfl (by omega) r fun h => r.row_lt_col.ne (h.1.symm.trans h.2)
  have hu : ∀ k l : Fin n, l < k → ¬(k = hi ∧ l = lo) →
      (fun z => transition z k l) ∈ upperSpan (crossingRow i) (crossingLevel i) 0 :=
    fun k l h hne => transition_mem_upperSpan_crossing h (by omega) hne
  have hji : (fun z => transitionDeriv r z hi lo) ∈
      upperSpan (crossingRow i) (crossingLevel i) 0 := by
    refine transitionDeriv_mem r (fun _ e => hu _ _ ?_ ?_) fun _ e => hu _ _ ?_ ?_
    · rw [Fin.lt_def]; rw [← e] at hr; omega
    · rintro ⟨e', -⟩; rw [← e, e'] at hr; omega
    · rw [Fin.lt_def]; rw [← e] at hr; omega
    · rintro ⟨-, e'⟩; rw [← e, e'] at hr; omega
  by_cases hsimple : r.copy = 0 ∧ r.row = lo ∧ r.col = hi
  · obtain ⟨h0, hp, hq⟩ := hsimple
    have e₁ : (fun z => transitionDeriv r z lo lo) = -fun z => transition z hi lo := funext fun z =>
      by simp [transitionDeriv, h0, rootMatrix_mul_apply, hp, hq]
    have e₂ : (fun z => framedDeriv r z lo hi) =
        (fun z => framedX z lo lo) - fun z => framedX z hi hi := funext fun z => by
      simp [framedDeriv, h0, rootMatrix_mul_apply, mul_rootMatrix_apply, hp, hq]
    rw [e₁, e₂]
    convert Submodule.add_mem _
      (mul_mem_upperSpan ha (Submodule.sub_mem _ (hdiag lo) (hdiag hi)))
      (mul_mem_upperSpan hw hji) using 1
    ring
  have hii : (fun z => transitionDeriv r z lo lo) ∈
      upperSpan (crossingRow i) (crossingLevel i) 0 := by
    refine transitionDeriv_mem r (fun h0 e => hu _ _ ?_ ?_) fun _ e => hu _ _ ?_ ?_
    · rw [Fin.lt_def]; rw [← e] at hr; omega
    · rintro ⟨e', -⟩; exact hsimple ⟨h0, e.symm, e'⟩
    · rw [Fin.lt_def]; rw [← e] at hr; omega
    · rintro ⟨e', -⟩; rw [← e, e'] at hr; omega
  have hij : (fun z => framedDeriv r z lo hi) ∈
      upperSpan (crossingRow i) (crossingLevel i) 0 := by
    rw [show (fun z => framedDeriv r z lo hi) = fun z => if r.copy = 0 then
      ((fun y => if hi = r.col then framedX y lo r.row else 0) -
        fun y => if lo = r.row then framedX y r.col hi else 0) z else 0 from funext fun z => by
      unfold framedDeriv
      split_ifs <;> simp [mul_rootMatrix_apply, rootMatrix_mul_apply, *]]
    refine fun_if_mem_upperSpan fun h0 => Submodule.sub_mem _ (fun_if_mem_upperSpan fun e => ?_)
      (fun_if_mem_upperSpan fun e => ?_)
    · have hlt : (r.row : ℕ) < lo := by
        have : (r.row : ℕ) ≠ lo := fun e' => hsimple ⟨h0, Fin.ext e', e.symm⟩
        rw [← e] at hr
        omega
      exact hX lo r.row hlt (by omega)
    · have hlt : (hi : ℕ) < r.col := by
        have : (r.col : ℕ) ≠ hi := fun e' => hsimple ⟨h0, e.symm, Fin.ext e'⟩
        rw [← e] at hr
        omega
      exact hX r.col hi hlt (by omega)
  exact Submodule.add_mem _
    (Submodule.add_mem _ (by rw [mul_comm]; exact mul_mem_upperSpan hd hii)
      (mul_mem_upperSpan ha (Submodule.sub_mem _ (hdiag lo) (hdiag hi))))
    (Submodule.add_mem _ (by rw [mul_comm]; exact mul_mem_upperSpan hw hji)
      (mul_mem_upperSpan hb hij))

/-- The derivatives of the equations of a crossing. -/
theorem exists_lie_crossingRow (i : Fin (n - 1)) (r b : Root n 2) :
    (configurationSpace n 2).lie (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) ℂ)
      r (crossingRow i b) ∈
      upperSpan (crossingRow i) (crossingLevel i) (crossingLevel i b) := by
  by_cases hcb : b = crossingRoot i
  · subst hcb
    rw [show crossingLevel i (crossingRoot i) = 0 from if_pos rfl]
    exact exists_lie_crossingRoot i r
  rw [show crossingLevel i b = rootLevel b from if_neg hcb, crossingRow_of_ne i hcb]
  have hb : (b.row : ℕ) < b.col := b.row_lt_col
  have hr : (r.row : ℕ) < r.col := r.row_lt_col
  have hhiv : (rightStrand i : ℕ) = i + 1 := rfl
  have hlov : (leftStrand i : ℕ) = i := rfl
  by_cases h : b.copy = 0
  · rw [show unitRow b = fun z => framedX z b.col b.row from funext fun z => if_pos h,
      lie_framedX]
    refine framedDeriv_mem (fun k l => framedX_mem_upperSpan_crossing) b.row_lt_col.le le_rfl r ?_
    rintro ⟨e, e'⟩
    rw [e, e'] at hb
    omega
  · rw [show unitRow b = fun z => transition z b.col b.row from funext fun z => if_neg h,
      lie_transition]
    refine transitionDeriv_mem r (fun _ e => ?_) fun _ e => ?_
    · refine transition_mem_upperSpan_crossing (b.row_lt_col.trans (e ▸ r.row_lt_col))
        (by rw [rootLevel, e]; rw [e] at hb; omega) ?_
      rintro ⟨e1, e2⟩
      rw [← e, e1] at hr
      rw [e2] at hb
      omega
    · refine transition_mem_upperSpan_crossing
        ((e ▸ r.row_lt_col : r.row < b.row).trans b.row_lt_col)
        (by rw [rootLevel, e]; rw [e] at hb; omega) ?_
      rintro ⟨e1, e2⟩
      rw [← e, e2] at hr
      rw [e1] at hb
      omega

end OblomkovRozansky
