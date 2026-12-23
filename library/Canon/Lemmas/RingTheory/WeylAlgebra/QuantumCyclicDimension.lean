import Canon.RingTheory.WeylAlgebra.Quantum
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The q-Weyl algebra in one variable: two cyclic modules of known dimension

Homological dimensions of recursion ideals in `A_1 = QWeylAlgebra K p (Fin 1)` that need no
further definition:

* for `p` of infinite order the constant function `1` on `ℕ` and on `ℤ` has a module of dimension
  exactly `1` (`ConstantQHolonomic.homologicalDimension_one_nat`,
  `ConstantQHolonomic.homologicalDimension_one_int`): the images of `Q^a` are the independent
  functions `n ↦ p^{a n}`;
* for every unit `p` the delta function at `0` on `ℕ` has a module of dimension `0`
  (`QHolonomicWidening.homologicalDimension_annihilatorIdeal_delta`).
-/

open QWeylAlgebra Polynomial

noncomputable section

namespace ConstantQHolonomic

variable {K : Type*} [Field K] {p : Kˣ} {V : Type*} [AddCommGroup V] [Module K V]

/-- The span `W_j = span{g_a : a < j}` of the first `j` vectors of a family `g`. -/
def W (g : ℕ → V) (j : ℕ) : Submodule K V :=
  Submodule.span K (Set.range fun a : Fin j => g a)

/-- `W_j ⊆ W_{j'}` for `j ≤ j'`. -/
theorem W_mono (g : ℕ → V) {j j' : ℕ} (h : j ≤ j') : W (K := K) g j ≤ W g j' :=
  Submodule.span_mono (by rintro _ ⟨a, rfl⟩; exact ⟨⟨a, by omega⟩, rfl⟩)

/-- The elements `x` of `A_1` whose action raises the index of the span by at most `k`:
`ρ(x) W_j ⊆ W_{j+k}` for every `j`. -/
def raising (ρ : QWeylAlgebra K p (Fin 1) →ₐ[K] Module.End K V) (g : ℕ → V) (k : ℕ) :
    Submodule K (QWeylAlgebra K p (Fin 1)) where
  carrier := {x | ∀ j, ∀ w ∈ W (K := K) g j, ρ x w ∈ W (K := K) g (j + k)}
  add_mem' := fun hx hy j w hw => by
    rw [map_add, LinearMap.add_apply]; exact add_mem (hx j w hw) (hy j w hw)
  zero_mem' := fun j w _ => by rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  smul_mem' := fun c x hx j w hw => by
    rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c (hx j w hw)

/-- Membership in `raising ρ g k`, unfolded. -/
theorem mem_raising {ρ : QWeylAlgebra K p (Fin 1) →ₐ[K] Module.End K V} {g : ℕ → V} {k : ℕ}
    {x : QWeylAlgebra K p (Fin 1)} :
    x ∈ raising ρ g k ↔ ∀ j, ∀ w ∈ W (K := K) g j, ρ x w ∈ W (K := K) g (j + k) :=
  Iff.rfl

section Generic

variable (ρ : QWeylAlgebra K p (Fin 1) →ₐ[K] Module.End K V) (g : ℕ → V)
  (hQ : ∀ a, ρ (Q 0) (g a) = g (a + 1)) (hE : ∀ a, ρ (E 0) (g a) = ((p : K) ^ a) • g a)

include hQ hE in
/-- The generating space `1 + K Q + K E` raises the index by at most one. -/
theorem gen_le_raising :
    (1 ⊔ Submodule.span K (Set.range Q ∪ Set.range E) : Submodule K (QWeylAlgebra K p (Fin 1))) ≤
      raising ρ g 1 := by
  refine sup_le (Submodule.one_le.2 (mem_raising.2 fun j w hw => ?_)) (Submodule.span_le.2 ?_)
  · rw [map_one, Module.End.one_apply]; exact W_mono g (by omega) hw
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> obtain rfl := Subsingleton.elim i 0 <;>
      refine mem_raising.2 fun j w hw => ?_
    · refine (Submodule.map_span_le (ρ (Q 0)) _ (W (K := K) g (j + 1))).2 ?_
        (Submodule.mem_map_of_mem hw)
      rintro _ ⟨a, rfl⟩
      rw [hQ]
      exact Submodule.subset_span ⟨⟨a + 1, by omega⟩, rfl⟩
    · refine (Submodule.map_span_le (ρ (E 0)) _ (W (K := K) g (j + 1))).2 ?_
        (Submodule.mem_map_of_mem hw)
      rintro _ ⟨a, rfl⟩
      rw [hE]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, by omega⟩, rfl⟩)

include hQ hE in
/-- The filtration piece `F_m` raises the index by at most `m`. -/
theorem degFiltration_le_raising (m : ℕ) : degFiltration (p := p) m ≤ raising ρ g m := by
  induction m with
  | zero =>
    refine Submodule.one_le.2 (mem_raising.2 fun j w hw => ?_)
    rw [map_one, Module.End.one_apply]; exact hw
  | succ m ih =>
    rw [degFiltration, pow_succ]
    refine Submodule.mul_le.2 fun x hx y hy => mem_raising.2 fun j w hw => ?_
    have hx' := mem_raising.1 (ih hx)
    have hy' := mem_raising.1 (gen_le_raising ρ g hQ hE hy)
    rw [map_mul, Module.End.mul_apply, show j + (m + 1) = j + 1 + m by omega]
    exact hx' _ _ (hy' j w hw)

/-- `Q^a ∈ F_m` for `a ≤ m`. -/
theorem Q_pow_mem_degFiltration {a m : ℕ} (h : a ≤ m) :
    (Q 0 : QWeylAlgebra K p (Fin 1)) ^ a ∈ degFiltration m := by
  set S : Submodule K (QWeylAlgebra K p (Fin 1)) :=
    1 ⊔ Submodule.span K (Set.range Q ∪ Set.range E)
  have hQS : (Q 0 : QWeylAlgebra K p (Fin 1)) ∈ S :=
    Submodule.mem_sup_right (Submodule.subset_span (Or.inl ⟨0, rfl⟩))
  have h1 : (1 : QWeylAlgebra K p (Fin 1)) ∈ S ^ (m - a) := by
    simpa using Submodule.pow_mem_pow S
      (Submodule.mem_sup_left (Submodule.one_le.1 le_rfl) : (1 : QWeylAlgebra K p (Fin 1)) ∈ S)
      (m - a)
  have := Submodule.mul_mem_mul (Submodule.pow_mem_pow S hQS a) h1
  rw [mul_one, ← pow_add, Nat.add_sub_cancel' h] at this
  exact this

include hQ in
/-- `Q^a g_0 = g_a`. -/
theorem Q_pow_apply (a : ℕ) : ρ ((Q 0) ^ a) (g 0) = g a := by
  induction a with
  | zero => rw [pow_zero, map_one, Module.End.one_apply]
  | succ a ih => rw [pow_succ', map_mul, Module.End.mul_apply, ih, hQ]

include hQ hE in
/-- The image of `F_m` under `P ↦ ρ(P) g_0` is `W_{m+1} = span{g_a : a ≤ m}`. -/
theorem map_degFiltration (m : ℕ) :
    (degFiltration (p := p) m).map ((LinearMap.applyₗ (g 0)).comp ρ.toLinearMap) =
      W g (m + 1) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨x, hx, rfl⟩
    have h0 : g 0 ∈ W (K := K) g 1 := Submodule.subset_span ⟨0, rfl⟩
    have := mem_raising.1 (degFiltration_le_raising ρ g hQ hE m hx) 1 (g 0) h0
    rw [add_comm] at this
    exact this
  · rintro _ ⟨a, rfl⟩
    exact ⟨Q 0 ^ (a : ℕ), Q_pow_mem_degFiltration (by omega), Q_pow_apply ρ g hQ a⟩

include hE in
/-- For `p` of infinite order and nonzero `g_a`, the `g_a` are linearly independent: they are
eigenvectors of `E` with the distinct eigenvalues `p^a`. -/
theorem linearIndependent_g (hp : ¬ IsOfFinOrder p) (hg : ∀ a, g a ≠ 0) :
    LinearIndependent K g := by
  have hinj : Function.Injective fun a : ℕ => (p : K) ^ a := fun a b h =>
    injective_pow_iff_not_isOfFinOrder.2 hp (Units.ext (by simpa using h))
  exact Module.End.eigenvectors_linearIndependent' (ρ (E 0)) _ hinj g
    fun a => Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 (hE a), hg a⟩

include hQ hE in
/-- `dim_K F_m/(F_m ∩ I_{g_0}) = m + 1`. -/
theorem finrank_map_mkQ (hp : ¬ IsOfFinOrder p) (hg : ∀ a, g a ≠ 0) (m : ℕ) :
    Module.finrank K ((degFiltration (p := p) m).map
      ((annihilatorIdeal ρ (g 0)).restrictScalars K).mkQ) = m + 1 := by
  set φ := (LinearMap.applyₗ (g 0)).comp ρ.toLinearMap
  have hker : (annihilatorIdeal ρ (g 0)).restrictScalars K = LinearMap.ker φ := by
    ext x; exact Iff.rfl
  rw [hker]
  have hinj : Function.Injective ((LinearMap.ker φ).liftQ φ le_rfl) := by
    rw [← LinearMap.ker_eq_bot]; exact Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
  rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _), ← Submodule.map_comp,
    Submodule.liftQ_mkQ, map_degFiltration ρ g hQ hE, W]
  exact (finrank_span_eq_card ((linearIndependent_g ρ g hE hp hg).comp _ Fin.val_injective)).trans
    (Fintype.card_fin _)

include hQ hE in
/-- For `p` of infinite order: `d(A_1/I_{g_0}) = 1`, the Hilbert polynomial being `X + 1`. -/
theorem homologicalDimension_eq_one (hp : ¬ IsOfFinOrder p) (hg : ∀ a, g a ≠ 0) :
    homologicalDimension (annihilatorIdeal ρ (g 0)) = 1 := by
  have hrank : ∀ m : ℕ, (Module.finrank K ((degFiltration (p := p) m).map
      ((annihilatorIdeal ρ (g 0)).restrictScalars K).mkQ) : ℚ) = (X + C 1 : ℚ[X]).eval (m : ℚ) := by
    intro m; rw [finrank_map_mkQ ρ g hQ hE hp hg]; simp
  refine le_antisymm (iInf₂_le_of_le (X + C 1) (Filter.Eventually.of_forall hrank) ?_)
    (le_iInf₂ fun P hP => ?_)
  · rw [degree_X_add_C]; rfl
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hP
    have hP1 : P = X + C 1 := by
      refine eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
        (f := fun k : ℕ => ((N + k : ℕ) : ℚ)) (fun a b h => by simpa using h) fun k => ?_)
      show P.eval _ = (X + C 1 : ℚ[X]).eval _
      rw [← hN (N + k) (by omega), hrank]
    rw [hP1, degree_X_add_C]; rfl

end Generic

/-- The functions `g_a(n) = p^{a n}` on `ℕ^1`, values in `K`. -/
def gNat (p : Kˣ) (a : ℕ) : (Fin 1 → ℕ) → K := fun n => ((p ^ n 0 : Kˣ) : K) ^ a

/-- Constructed example: for `p` of infinite order, the constant function `1 : ℕ → K` has
homological dimension exactly `1 = r`, so it is q-holonomic and not of the degenerate kinds
`d = ⊥` (the zero function) or `d = 0` (no variables, or a delta function).
Catalogue: qt-def-q-holonomic-function. -/
theorem homologicalDimension_one_nat (hp : ¬ IsOfFinOrder p) :
    homologicalDimension (annihilatorIdeal (actNat (q := p) K) (fun _ : Fin 1 → ℕ => (1 : K))) =
      1 := by
  have h0 : gNat p 0 = fun _ => 1 := funext fun n => pow_zero _
  rw [← h0]
  refine homologicalDimension_eq_one _ (gNat p) (fun a => ?_) (fun a => ?_) hp (fun a h => ?_)
  · funext n; simp [actNat, actOn, Q, ops, gNat, pow_succ']
  · funext n; simp [actNat, actOn, E, ops, gNat, pow_succ]; ring
  · have := congrFun h 0; simp [gNat] at this

/-- The functions `g_a(n) = p^{a n}` on `ℤ^1`, values in `K`. -/
def gInt (p : Kˣ) (a : ℕ) : (Fin 1 → ℤ) → K := fun n => ((p ^ n 0 : Kˣ) : K) ^ a

/-- On `ℤ^1`, a generator `x` of `A_1` (`Q` or `E`) acts by the torus operator on `inl x`. -/
theorem actInt_gen (x : Fin 1 ⊕ Fin 1) :
    actInt (q := p) K (RingQuot.mkAlgHom K (QWeylAlgebra.Rel K p (Fin 1)) (FreeAlgebra.ι K x)) =
      QTorusAlgebra.ops (q := p) K (.inl x) := by
  have h1 : QWeylAlgebra.toQTorus
      (RingQuot.mkAlgHom K (QWeylAlgebra.Rel K p (Fin 1)) (FreeAlgebra.ι K x)) =
        RingQuot.mkAlgHom K (QTorusAlgebra.Rel K p (Fin 1)) (FreeAlgebra.ι K (.inl x)) := by
    rw [QWeylAlgebra.toQTorus]
    erw [RingQuot.liftAlgHom_mkAlgHom_apply]
    simp
  rw [QWeylAlgebra.actInt, AlgHom.comp_apply, h1, QTorusAlgebra.act]
  erw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp

/-- Constructed example: for `p` of infinite order, the constant function `1 : ℤ → K` (acted on
through the q-torus algebra) has homological dimension exactly `1 = r`.
Catalogue: qt-def-q-holonomic-function. -/
theorem homologicalDimension_one_int (hp : ¬ IsOfFinOrder p) :
    homologicalDimension (annihilatorIdeal (actInt (q := p) K) (fun _ : Fin 1 → ℤ => (1 : K))) =
      1 := by
  have h0 : gInt p 0 = fun _ => 1 := funext fun n => pow_zero _
  rw [← h0]
  refine homologicalDimension_eq_one _ (gInt p) (fun a => ?_) (fun a => ?_) hp (fun a h => ?_)
  · funext n
    rw [Q, actInt_gen]
    simp [QTorusAlgebra.ops, QWeylAlgebra.ops, gInt, pow_succ']
  · funext n
    rw [E, actInt_gen]
    simp [QTorusAlgebra.ops, QWeylAlgebra.ops, gInt, zpow_add_one₀, mul_pow]
    ring
  · have := congrFun h 0; simp [gInt] at this

/-- `2` is a unit of `ℚ` of infinite order. -/
theorem two_not_isOfFinOrder : ¬ IsOfFinOrder (Units.mk0 (2 : ℚ) two_ne_zero) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, h⟩
  have h2 : (2 : ℚ) ^ n = 1 := by simpa using congrArg Units.val h
  have : (1 : ℚ) < 2 ^ n := one_lt_pow₀ (by norm_num) hn.ne'
  linarith

end ConstantQHolonomic

namespace QHolonomicWidening

open QWeylAlgebra

variable {K : Type*} [Field K]

/-- For `ι = Fin 1`, `M = K` and any unit `p`, the delta function at `0` has homological
dimension `d(A_1/I_δ) = 0`: `A_1·δ = K·δ`. This checks a statement of Garoufalidis–Lê, §2.1
(arXiv:math/0309214v3), about the homological dimension of the delta function: on `ℕ^1`,
`E δ = 0` with `δ ≠ 0`.
Checks: qt-def-q-holonomic-function. -/
theorem homologicalDimension_annihilatorIdeal_delta (p : Kˣ) :
    homologicalDimension (annihilatorIdeal (actNat (q := p) K)
      (fun n : Fin 1 → ℕ => if n = 0 then (1 : K) else 0)) = 0 := by
  generalize hδ : (fun n : Fin 1 → ℕ => if n = 0 then (1 : K) else 0) = δ
  have hδ0 : δ ≠ 0 := by
    intro h
    have := congrFun (hδ.trans h) 0
    simp at this
  have hQ : ∀ i : Fin 1, actNat K (Q i : QWeylAlgebra K p (Fin 1)) δ = δ := by
    intro i
    funext n
    have h : actNat K (Q i : QWeylAlgebra K p (Fin 1)) δ n = ((p ^ n i : Kˣ) : K) • δ n := by
      simp [actNat, actOn, Q, ops]
    rw [h]
    by_cases hn : n = 0
    · simp [hn]
    · simp [← hδ, hn]
  have hE : ∀ i : Fin 1, actNat K (E i : QWeylAlgebra K p (Fin 1)) δ = 0 := by
    intro i
    funext n
    have h : actNat K (E i : QWeylAlgebra K p (Fin 1)) δ n = δ (n + Pi.single i 1) := by
      simp [actNat, actOn, E, ops]
    rw [h, ← hδ]
    have hne : n + Pi.single i 1 ≠ 0 := by
      intro h0
      have := congrFun h0 i
      simp at this
    simp [hne]
  have hchar : ∀ P : QWeylAlgebra K p (Fin 1), actNat K P δ ∈ K ∙ δ := by
    intro P
    obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective K (Rel K p (Fin 1)) P
    induction x using FreeAlgebra.induction with
    | grade0 r =>
      rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self δ)
    | grade1 g =>
      rcases g with i | i
      · change actNat K (Q i : QWeylAlgebra K p (Fin 1)) δ ∈ K ∙ δ
        rw [hQ]
        exact Submodule.mem_span_singleton_self δ
      · change actNat K (E i : QWeylAlgebra K p (Fin 1)) δ ∈ K ∙ δ
        rw [hE]
        exact Submodule.zero_mem _
    | mul a b ha hb =>
      rw [map_mul, map_mul, Module.End.mul_apply]
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hb
      rw [← hc, map_smul]
      exact Submodule.smul_mem _ _ ha
    | add a b ha hb =>
      rw [map_add, map_add, LinearMap.add_apply]
      exact add_mem ha hb
  set J := (annihilatorIdeal (actNat (q := p) K) δ).restrictScalars K with hJ
  let ev : QWeylAlgebra K p (Fin 1) →ₗ[K] ((Fin 1 → ℕ) → K) :=
    (LinearMap.applyₗ δ).comp (actNat (q := p) K).toLinearMap
  have hker : LinearMap.ker ev = J := by
    ext P
    rw [LinearMap.mem_ker, hJ, Submodule.restrictScalars_mem]
    exact Iff.rfl
  have hinj : Function.Injective (J.liftQ ev hker.ge) :=
    LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ hker.le)
  have hfin : ∀ m, Module.finrank K ((degFiltration (p := p) (ι := Fin 1) m).map J.mkQ) = 1 := by
    intro m
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _), ← Submodule.map_comp,
      Submodule.liftQ_mkQ]
    have h1 : (1 : QWeylAlgebra K p (Fin 1)) ∈ degFiltration (p := p) (ι := Fin 1) m := by
      unfold degFiltration
      simpa using Submodule.pow_mem_pow _
        (Submodule.mem_sup_left (Submodule.one_le.1 le_rfl) :
          (1 : QWeylAlgebra K p (Fin 1)) ∈
            1 ⊔ Submodule.span K (Set.range Q ∪ Set.range E)) m
    have hmap : (degFiltration (p := p) (ι := Fin 1) m).map ev = K ∙ δ := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨P, -, rfl⟩
        exact hchar P
      · rw [Submodule.span_singleton_le_iff_mem]
        exact ⟨1, h1, by simp [ev]⟩
    rw [hmap, finrank_span_singleton hδ0]
  unfold homologicalDimension
  refine le_antisymm (iInf₂_le_of_le (Polynomial.C 1)
    (Filter.Eventually.of_forall fun m => by rw [hfin]; simp) (by simp)) ?_
  refine le_iInf₂ fun P hP => ?_
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hP
  have hPN := hN N le_rfl
  rw [hfin] at hPN
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at hPN
  rw [Polynomial.degree_eq_natDegree hP0]
  simp

end QHolonomicWidening
