import Canon.Lemmas.RingTheory.WeylAlgebra.QuantumCyclicDimension
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.LinearAlgebra.StdBasis

/-!
# The q-Weyl algebra in one variable: cyclic modules of linear growth

A criterion for a cyclic module `A_1 g_0` over `A_1 = QWeylAlgebra K p (Fin 1)` to have dimension
exactly `1` (`CyclicGrowth.homologicalDimension_eq_one`): a linearly independent family `g_0`,
`g_1`, … such that `Q` and `E` send `span{g_a : a < j}` into `span{g_a : a < j + s}` and such
that the step `F_m` of the filtration reaches `g_0`, …, `g_{s m}`. Then `dim F_m g_0 = s m + 1`.

Two uses:

* for `p` of infinite order the Gaussian `n ↦ p^{n²}` on `ℕ` has a module of dimension `1`
  (`CyclicGrowth.homologicalDimension_gaussian`), with `g_c(n) = p^{c n + n²}` and `s = 2`:
  `E g_c = p^{c + 1} g_{c + 2}`;
* for every unit `p` the delta function at `0` on `ℤ` has a module of dimension `1`
  (`CyclicGrowth.homologicalDimension_deltaInt`), with `g_b = δ_{-b}` and `s = 1`: `E g_b = g_{b + 1}`.
-/

open QWeylAlgebra Polynomial ConstantQHolonomic

noncomputable section

namespace QWeylAlgebra

namespace CyclicGrowth

variable {K : Type*} [Field K] {p : Kˣ} {V : Type*} [AddCommGroup V] [Module K V]

/-- `Q^a E^b ∈ F_m` for `a + b ≤ m`. -/
theorem monomial_mem_degFiltration {a b m : ℕ} (h : a + b ≤ m) :
    (Q 0 ^ a * E 0 ^ b : QWeylAlgebra K p (Fin 1)) ∈ degFiltration m := by
  set S : Submodule K (QWeylAlgebra K p (Fin 1)) :=
    1 ⊔ Submodule.span K (Set.range Q ∪ Set.range E)
  have hQ : (Q 0 : QWeylAlgebra K p (Fin 1)) ∈ S :=
    Submodule.mem_sup_right (Submodule.subset_span (Or.inl ⟨0, rfl⟩))
  have hE : (E 0 : QWeylAlgebra K p (Fin 1)) ∈ S :=
    Submodule.mem_sup_right (Submodule.subset_span (Or.inr ⟨0, rfl⟩))
  have h1 : (1 : QWeylAlgebra K p (Fin 1)) ∈ S ^ (m - (a + b)) := by
    simpa using Submodule.pow_mem_pow S
      (Submodule.mem_sup_left (Submodule.one_le.1 le_rfl) : (1 : QWeylAlgebra K p (Fin 1)) ∈ S)
      (m - (a + b))
  have := Submodule.mul_mem_mul (Submodule.mul_mem_mul (Submodule.pow_mem_pow S hQ a)
    (Submodule.pow_mem_pow S hE b)) h1
  rw [mul_one, ← pow_add, ← pow_add, Nat.add_sub_cancel' h] at this
  exact this

section Criterion

variable (ρ : QWeylAlgebra K p (Fin 1) →ₐ[K] Module.End K V) (g : ℕ → V) (s : ℕ)
  (hQ : (Q 0 : QWeylAlgebra K p (Fin 1)) ∈ raising ρ g s)
  (hE : (E 0 : QWeylAlgebra K p (Fin 1)) ∈ raising ρ g s)

include hQ hE in
/-- If `Q` and `E` raise the index by at most `s`, the step `F_m` raises it by at most `s m`. -/
theorem degFiltration_le_raising (m : ℕ) : degFiltration (p := p) m ≤ raising ρ g (s * m) := by
  have hgen : (1 ⊔ Submodule.span K (Set.range Q ∪ Set.range E) :
      Submodule K (QWeylAlgebra K p (Fin 1))) ≤ raising ρ g s := by
    refine sup_le (Submodule.one_le.2 (mem_raising.2 fun j w hw => ?_)) (Submodule.span_le.2 ?_)
    · rw [map_one, Module.End.one_apply]; exact W_mono g (by omega) hw
    · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> obtain rfl := Subsingleton.elim i 0
      exacts [hQ, hE]
  induction m with
  | zero =>
    refine Submodule.one_le.2 (mem_raising.2 fun j w hw => ?_)
    rw [map_one, Module.End.one_apply]; exact hw
  | succ m ih =>
    rw [degFiltration, pow_succ]
    refine Submodule.mul_le.2 fun x hx y hy => mem_raising.2 fun j w hw => ?_
    have hx' := mem_raising.1 (ih hx)
    have hy' := mem_raising.1 (hgen hy)
    rw [map_mul, Module.End.mul_apply, show j + s * (m + 1) = j + s + s * m by ring]
    exact hx' _ _ (hy' j w hw)

variable (hspan : ∀ m, W g (s * m + 1) ≤
    (degFiltration (p := p) m).map ((LinearMap.applyₗ (g 0)).comp ρ.toLinearMap))
  (hli : LinearIndependent K g)

include hQ hE hspan hli in
/-- `dim_K F_m/(F_m ∩ I_{g_0}) = s m + 1`. -/
theorem finrank_map_mkQ (m : ℕ) :
    Module.finrank K ((degFiltration (p := p) m).map
      ((annihilatorIdeal ρ (g 0)).restrictScalars K).mkQ) = s * m + 1 := by
  set φ := (LinearMap.applyₗ (g 0)).comp ρ.toLinearMap
  have hker : (annihilatorIdeal ρ (g 0)).restrictScalars K = LinearMap.ker φ := by
    ext x; exact Iff.rfl
  rw [hker]
  have hinj : Function.Injective ((LinearMap.ker φ).liftQ φ le_rfl) := by
    rw [← LinearMap.ker_eq_bot]; exact Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
  have hmap : (degFiltration (p := p) m).map φ = W g (s * m + 1) := by
    refine le_antisymm ?_ (hspan m)
    rintro _ ⟨x, hx, rfl⟩
    have h0 : g 0 ∈ W (K := K) g 1 := Submodule.subset_span ⟨0, rfl⟩
    have := mem_raising.1 (degFiltration_le_raising ρ g s hQ hE m hx) 1 (g 0) h0
    rw [add_comm] at this
    exact this
  rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _), ← Submodule.map_comp,
    Submodule.liftQ_mkQ, hmap, W]
  exact (finrank_span_eq_card (hli.comp _ Fin.val_injective)).trans (Fintype.card_fin _)

include hQ hE hspan hli in
/-- For `s ≠ 0`: `d(A_1/I_{g_0}) = 1`, the Hilbert polynomial being `s X + 1`. -/
theorem homologicalDimension_eq_one (hs : s ≠ 0) :
    homologicalDimension (annihilatorIdeal ρ (g 0)) = 1 := by
  have hrank : ∀ m : ℕ, (Module.finrank K ((degFiltration (p := p) m).map
      ((annihilatorIdeal ρ (g 0)).restrictScalars K).mkQ) : ℚ) =
        (C (s : ℚ) * X + C 1 : ℚ[X]).eval (m : ℚ) := by
    intro m; rw [finrank_map_mkQ ρ g s hQ hE hspan hli]; simp
  have hdeg : (C (s : ℚ) * X + C 1 : ℚ[X]).degree = 1 := degree_linear (Nat.cast_ne_zero.2 hs)
  refine le_antisymm (iInf₂_le_of_le _ (Filter.Eventually.of_forall hrank) ?_)
    (le_iInf₂ fun P hP => ?_)
  · rw [hdeg]; rfl
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hP
    have hP1 : P = C (s : ℚ) * X + C 1 := by
      refine eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
        (f := fun k : ℕ => ((N + k : ℕ) : ℚ)) (fun a b h => by simpa using h) fun k => ?_)
      show P.eval _ = (C (s : ℚ) * X + C 1 : ℚ[X]).eval _
      rw [← hN (N + k) (by omega), hrank]
    rw [hP1, hdeg]; rfl

end Criterion

section Gaussian

/-- `(Q h)(n) = p^n h(n)` on `ℕ^1`. -/
theorem actNat_Q_apply (h : (Fin 1 → ℕ) → K) (n : Fin 1 → ℕ) :
    actNat (q := p) K (Q 0) h n = ((p ^ n 0 : Kˣ) : K) * h n := by
  simp [actNat, actOn, Q, ops]

/-- `(E h)(n) = h(n + 1)` on `ℕ^1`. -/
theorem actNat_E_apply (h : (Fin 1 → ℕ) → K) (n : Fin 1 → ℕ) :
    actNat (q := p) K (E 0) h n = h (n + Pi.single 0 1) := by
  simp [actNat, actOn, E, ops]

/-- The functions `g_c(n) = p^{c n + n²}` on `ℕ^1`: the Gaussian `p^{n²}` is `g_0`, and
`g_c = Q^c g_0`. -/
def gaussNat (p : Kˣ) (c : ℕ) : (Fin 1 → ℕ) → K := fun n => ((p ^ (c * n 0 + n 0 ^ 2) : Kˣ) : K)

/-- `Q g_c = g_{c + 1}`. -/
theorem actNat_Q_gaussNat (c : ℕ) :
    actNat (q := p) K (Q 0) (gaussNat p c) = gaussNat p (c + 1) := by
  funext n
  rw [actNat_Q_apply]
  simp only [gaussNat]
  rw [← Units.val_mul, ← pow_add]
  congr 2
  ring

/-- `E g_c = p^{c + 1} g_{c + 2}`. -/
theorem actNat_E_gaussNat (c : ℕ) :
    actNat (q := p) K (E 0) (gaussNat p c) = ((p : K) ^ (c + 1)) • gaussNat p (c + 2) := by
  funext n
  rw [actNat_E_apply]
  simp only [gaussNat, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.single_eq_same]
  rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← pow_add]
  congr 2
  ring

/-- `E^b g_0 = p^{b²} g_{2b}`. -/
theorem actNat_E_pow_gaussNat (b : ℕ) :
    actNat (q := p) K (E 0 ^ b) (gaussNat p 0) = ((p : K) ^ (b ^ 2)) • gaussNat p (2 * b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, ih, map_smul, actNat_E_gaussNat, smul_smul,
      ← pow_add]
    congr 2
    ring

/-- The operator `h ↦ (n ↦ p^{-(2n + 1)} h(n + 1))` on functions `ℕ^1 → K`. -/
def gaussShift (p : Kˣ) : Module.End K ((Fin 1 → ℕ) → K) where
  toFun h n := (((p ^ (2 * n 0 + 1))⁻¹ : Kˣ) : K) * h (n + Pi.single 0 1)
  map_add' g h := by funext n; simp [mul_add]
  map_smul' c g := by funext n; simp [mul_left_comm]

/-- `g_c` is an eigenvector of `gaussShift` with eigenvalue `p^c`. -/
theorem gaussShift_gaussNat (c : ℕ) :
    gaussShift p (gaussNat p c) = ((p : K) ^ c) • gaussNat p c := by
  funext n
  simp only [gaussShift, LinearMap.coe_mk, AddHom.coe_mk, gaussNat, Pi.add_apply,
    Pi.single_eq_same, Pi.smul_apply, smul_eq_mul]
  rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul]
  congr 1
  rw [inv_mul_eq_iff_eq_mul, ← pow_add, ← pow_add]
  congr 1
  ring

/-- For `p` of infinite order the functions `g_c` are linearly independent. -/
theorem linearIndependent_gaussNat (hp : ¬ IsOfFinOrder p) :
    LinearIndependent K (gaussNat (K := K) p) := by
  have hinj : Function.Injective fun a : ℕ => (p : K) ^ a := fun a b h =>
    injective_pow_iff_not_isOfFinOrder.2 hp (Units.ext (by simpa using h))
  exact Module.End.eigenvectors_linearIndependent' (gaussShift p) _ hinj _ fun a =>
    Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 (gaussShift_gaussNat a),
      fun h => by have := congrFun h 0; simp [gaussNat] at this⟩

/-- For `p` of infinite order the Gaussian `n ↦ p^{n²}` on `ℕ` has a module of dimension exactly
`1`: `E f = p Q² f`, the step `F_m` of the filtration sends `f` onto the span of the `2m + 1`
independent functions `Q^c f`, `c ≤ 2m`, and the Hilbert polynomial is `2X + 1`. -/
theorem homologicalDimension_gaussian (hp : ¬ IsOfFinOrder p) :
    homologicalDimension (annihilatorIdeal (actNat (q := p) K)
      (fun n : Fin 1 → ℕ => (p : K) ^ (n 0 ^ 2))) = 1 := by
  have h0 : gaussNat p 0 = fun n : Fin 1 → ℕ => (p : K) ^ (n 0 ^ 2) :=
    funext fun n => by simp [gaussNat]
  rw [← h0]
  refine homologicalDimension_eq_one _ (gaussNat p) 2 ?_ ?_ (fun m => ?_)
    (linearIndependent_gaussNat hp) two_ne_zero
  · refine mem_raising.2 fun j w hw => ?_
    refine (Submodule.map_span_le (actNat (q := p) K (Q 0)) _ (W (K := K) (gaussNat p) (j + 2))).2
      ?_ (Submodule.mem_map_of_mem hw)
    rintro _ ⟨a, rfl⟩
    rw [actNat_Q_gaussNat]
    exact Submodule.subset_span ⟨⟨a + 1, by omega⟩, rfl⟩
  · refine mem_raising.2 fun j w hw => ?_
    refine (Submodule.map_span_le (actNat (q := p) K (E 0)) _ (W (K := K) (gaussNat p) (j + 2))).2
      ?_ (Submodule.mem_map_of_mem hw)
    rintro _ ⟨a, rfl⟩
    rw [actNat_E_gaussNat]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a + 2, by omega⟩, rfl⟩)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨c, rfl⟩
    have hpb : ∀ b : ℕ, (p : K) ^ (b ^ 2) ≠ 0 := fun b => pow_ne_zero _ p.ne_zero
    obtain ⟨b, hb | hb⟩ := Nat.even_or_odd' (c : ℕ)
    · refine ⟨((p : K) ^ (b ^ 2))⁻¹ • (Q 0 ^ 0 * E 0 ^ b), Submodule.smul_mem _ _
        (monomial_mem_degFiltration (by omega)), ?_⟩
      rw [pow_zero, one_mul, map_smul, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        LinearMap.applyₗ_apply_apply, actNat_E_pow_gaussNat, inv_smul_smul₀ (hpb b)]
      exact congrArg (gaussNat p) hb.symm
    · refine ⟨((p : K) ^ (b ^ 2))⁻¹ • (Q 0 ^ 1 * E 0 ^ b), Submodule.smul_mem _ _
        (monomial_mem_degFiltration (by omega)), ?_⟩
      rw [pow_one, map_smul, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        LinearMap.applyₗ_apply_apply, map_mul, Module.End.mul_apply, actNat_E_pow_gaussNat,
        map_smul, inv_smul_smul₀ (hpb b), actNat_Q_gaussNat]
      exact congrArg (gaussNat p) hb.symm

end Gaussian

section DeltaInt

/-- `(Q h)(n) = p^n h(n)` on `ℤ^1`. -/
theorem actInt_Q_apply (h : (Fin 1 → ℤ) → K) (n : Fin 1 → ℤ) :
    actInt (q := p) K (Q 0) h n = ((p ^ n 0 : Kˣ) : K) * h n := by
  rw [Q, actInt_gen]
  simp [QTorusAlgebra.ops, QWeylAlgebra.ops]

/-- `(E h)(n) = h(n + 1)` on `ℤ^1`. -/
theorem actInt_E_apply (h : (Fin 1 → ℤ) → K) (n : Fin 1 → ℤ) :
    actInt (q := p) K (E 0) h n = h (n + Pi.single 0 1) := by
  rw [E, actInt_gen]
  simp [QTorusAlgebra.ops, QWeylAlgebra.ops]

/-- The delta functions `g_b = δ_{-b}` on `ℤ^1`: the delta function at `0` is `g_0`, and
`g_b = E^b g_0`. -/
def deltaInt (b : ℕ) : (Fin 1 → ℤ) → K := Pi.single (fun _ => -(b : ℤ)) 1

/-- `E g_b = g_{b + 1}`. -/
theorem actInt_E_deltaInt (b : ℕ) :
    actInt (q := p) K (E 0) (deltaInt b) = deltaInt (b + 1) := by
  funext n
  rw [actInt_E_apply]
  simp only [deltaInt, Pi.single_apply]
  refine if_congr ⟨fun h => funext fun i => ?_, fun h => funext fun i => ?_⟩ rfl rfl <;>
    obtain rfl := Subsingleton.elim i 0 <;> have h0 := congrFun h 0 <;>
    simp only [Pi.add_apply, Pi.single_eq_same, Nat.cast_add, Nat.cast_one] at h0 ⊢ <;> omega

/-- `Q g_b = p^{-b} g_b`. -/
theorem actInt_Q_deltaInt (b : ℕ) :
    actInt (q := p) K (Q 0) (deltaInt b) = ((p ^ (-(b : ℤ)) : Kˣ) : K) • deltaInt b := by
  funext n
  rw [actInt_Q_apply]
  simp only [deltaInt, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · rw [h]
  · rw [mul_zero, mul_zero]

/-- The delta functions `g_b` are linearly independent. -/
theorem linearIndependent_deltaInt : LinearIndependent K (deltaInt (K := K)) :=
  (Pi.linearIndependent_single_one (Fin 1 → ℤ) K).comp (fun (b : ℕ) (_ : Fin 1) => -(b : ℤ))
    fun a b h => by simpa using congrFun h 0

/-- For every unit `p` the delta function at `0` on `ℤ` has a module of dimension exactly `1`:
`Q δ = δ`, the step `F_m` of the filtration sends `δ` onto the span of the `m + 1` independent
delta functions `E^b δ = δ_{-b}`, `b ≤ m`, and the Hilbert polynomial is `X + 1`. -/
theorem homologicalDimension_deltaInt (p : Kˣ) :
    homologicalDimension (annihilatorIdeal (actInt (q := p) K)
      (fun n : Fin 1 → ℤ => if n = 0 then (1 : K) else 0)) = 1 := by
  have h0 : deltaInt (K := K) 0 = fun n : Fin 1 → ℤ => if n = 0 then (1 : K) else 0 :=
    funext fun n => by
      simp only [deltaInt, Pi.single_apply, Nat.cast_zero, neg_zero]
      rfl
  rw [← h0]
  have hEpow : ∀ b : ℕ, actInt (q := p) K (E 0 ^ b) (deltaInt 0) = deltaInt b := by
    intro b
    induction b with
    | zero => simp
    | succ b ih => rw [pow_succ', map_mul, Module.End.mul_apply, ih, actInt_E_deltaInt]
  refine homologicalDimension_eq_one _ (deltaInt (K := K)) 1 ?_ ?_ (fun m => ?_)
    linearIndependent_deltaInt one_ne_zero
  · refine mem_raising.2 fun j w hw => ?_
    refine (Submodule.map_span_le (actInt (q := p) K (Q 0)) _ (W (K := K) deltaInt (j + 1))).2
      ?_ (Submodule.mem_map_of_mem hw)
    rintro _ ⟨a, rfl⟩
    rw [actInt_Q_deltaInt]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, by omega⟩, rfl⟩)
  · refine mem_raising.2 fun j w hw => ?_
    refine (Submodule.map_span_le (actInt (q := p) K (E 0)) _ (W (K := K) deltaInt (j + 1))).2
      ?_ (Submodule.mem_map_of_mem hw)
    rintro _ ⟨a, rfl⟩
    rw [actInt_E_deltaInt]
    exact Submodule.subset_span ⟨⟨a + 1, by omega⟩, rfl⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨b, rfl⟩
    refine ⟨Q 0 ^ 0 * E 0 ^ (b : ℕ), monomial_mem_degFiltration (by omega), ?_⟩
    rw [pow_zero, one_mul, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.applyₗ_apply_apply, hEpow]

end DeltaInt

end CyclicGrowth

end QWeylAlgebra
