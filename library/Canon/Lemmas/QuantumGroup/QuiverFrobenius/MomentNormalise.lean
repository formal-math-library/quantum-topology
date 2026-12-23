/-
Invariants of the small quantum group normalise the quantum moment ideal.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.LambdaCartan
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.MomentEquation
import Canon.QuantumGroup.QuantumQuiver.Reduction

/-!
# The invariants normalise the moment ideal

Modulo the left ideal `I_q` both block homomorphisms take an invariant `b` of the small quantum
group to the scalar matrix `b`: next to the diagonal by the values of `Λ^±`, further off by their
exchange relation.  The moment map equation `μ Λ^+(b) = Λ^-(b) μ` then gives
`(μ - ξ) b ∈ I_q`, so `I_q b ⊆ I_q` and the invariants are closed under products.

* `QuantumGroup.QuiverFrobenius.momentMap_mul_detLambdaHom`: the moment map equation on all
  elements.
* `QuantumGroup.QuiverFrobenius.mul_mem_reductionIdeal`: the invariants normalise the ideal.
* `QuantumGroup.QuiverFrobenius.mul_mem_smallInvariants`, `mul_mem_semiInvariants`: products.
-/

noncomputable section

universe u v

open Matrix SourceTargetQuiver
open scoped Kronecker TensorProduct Coalgebra

namespace QuantumGroup.QuiverFrobenius

section Exchange

variable {k : Type*} [Field k] {q : kˣ} {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}

/-- The exchange relation of a matrix through the index `m`. -/
theorem exchange_through {B : Type*} [Ring B] [Algebra k B] {N : ℕ} {Ψ : Matrix (Fin N) (Fin N) B}
    (h : rMat q N * legTwo N Ψ * legOne Ψ N = legOne Ψ N * legTwo N Ψ * rMat q N)
    {a m c : Fin N} (ha : a ≠ m) (hc : m ≠ c) :
    (glROff q a m - glROff q c m) • (Ψ a c * Ψ m m) = Ψ a m * Ψ m c - Ψ m c * Ψ a m := by
  have e := congrFun (congrFun h (a, m)) (m, c)
  rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply] at e
  simp only [rMat, Matrix.map_apply, glRMatrix_apply_eq, map_add, add_mul, mul_add,
    Finset.sum_add_distrib, apply_ite (algebraMap k B), map_zero, ite_mul, zero_mul, mul_ite,
    mul_zero, legTwo_mul_legOne_apply, legOne_mul_legTwo_apply, eq_comm (a := ((m, c) : Fin N × Fin N)),
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Prod.swap, ← Algebra.commutes, ← Algebra.smul_def,
    glRDiag, if_neg ha, if_neg hc, map_one, one_mul, mul_one] at e
  simp [Fintype.sum_prod_type, Prod.ext_iff, ite_and] at e
  rw [sub_smul]
  linear_combination (norm := abel) e

set_option backward.isDefEq.respectTransparency false in
/-- The exchange of two operators through the index `m`. -/
theorem detLambdaHom_exchange (v : Q.I₀) (σ : Bool) {a m c : Fin (d v)} (ha : a ≠ m) (hc : m ≠ c)
    (f : DetLocalizedQuantumQuiverAlgebra q Q d) :
    (glROff q a m - glROff q c m) •
        detLambdaHom q Q d v σ (detLambdaHom q Q d v σ f m m) a c =
      detLambdaHom q Q d v σ (detLambdaHom q Q d v σ f m c) a m -
        detLambdaHom q Q d v σ (detLambdaHom q Q d v σ f a m) m c := by
  obtain ⟨g, rfl⟩ := (DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d).surjective f
  have key : ∀ i j x y, detLambdaHom q Q d v σ (detLambdaHom q Q d v σ
      (DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d g) i j) x y =
      DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d
        ((psi q Q d σ v x y * psi q Q d σ v i j) g) := fun i j x y => by
    rw [detLambdaHom_localizationEquiv v σ g, Matrix.map_apply, detLambdaHom_localizationEquiv,
      Matrix.map_apply]
    rfl
  have h := psi_exchange (q := q) (Q := Q) d σ σ v v (Or.inl rfl)
  erw [vertexRMatrix_self] at h
  rw [key, key, key, ← map_smul, ← map_sub]
  exact congrArg _ (LinearMap.congr_fun (exchange_through h ha hc) g)

theorem exists_side_succ {N : ℕ} (σ : Bool) {a c : Fin N} (h : side σ a < side σ c) :
    ∃ m : Fin N, side σ m = side σ a + 1 := by
  cases σ <;> simp only [side, Bool.false_eq_true, if_false, if_true] at h ⊢
  · exact ⟨⟨a + 1, by omega⟩, by simp⟩
  · exact ⟨⟨a - 1, by omega⟩, by simp; omega⟩

/-- A left ideal that `Λ^σ_v` keeps and that holds the entries of `Λ^σ_v f - f` on and next to
the diagonal holds all entries off it. -/
theorem detLambdaHom_mem_of_adjacent (v : Q.I₀) (σ : Bool)
    (J : Submodule (DetLocalizedQuantumQuiverAlgebra q Q d)
      (DetLocalizedQuantumQuiverAlgebra q Q d))
    (hJ : ∀ z ∈ J, ∀ a b, detLambdaHom q Q d v σ z a b ∈ J)
    (f : DetLocalizedQuantumQuiverAlgebra q Q d)
    (hdiag : ∀ a, detLambdaHom q Q d v σ f a a - f ∈ J)
    (hadj : ∀ a c, side σ c = side σ a + 1 → detLambdaHom q Q d v σ f a c ∈ J)
    (a c : Fin (d v)) (hac : a ≠ c) : detLambdaHom q Q d v σ f a c ∈ J := by
  have hne : side σ a ≠ side σ c := fun h => hac (side_injective σ h)
  rcases hne.lt_or_gt with h | h
  swap
  · rw [blockTriangular_detLambdaHom v σ σ (.inl rfl) f h]
    exact zero_mem _
  by_cases hq : q = q⁻¹
  · have h' : side (!σ) c < side (!σ) a := by
      cases σ <;> simp [side] at h ⊢ <;> omega
    rw [blockTriangular_detLambdaHom v σ (!σ) (.inr hq) f h']
    exact zero_mem _
  obtain ⟨n, hn⟩ : ∃ n : ℕ, side σ c = side σ a + 1 + n := ⟨(side σ c - side σ a - 1).toNat, by omega⟩
  clear h hne hac
  induction n generalizing a c with
  | zero => exact hadj a c (by omega)
  | succ n ih =>
    obtain ⟨m, hm⟩ := exists_side_succ σ (show side σ a < side σ c by omega)
    have hmc := ih m c (by omega)
    have ham := hadj a m hm
    have e := detLambdaHom_exchange (q := q) (Q := Q) v σ (a := a) (m := m) (c := c)
      (fun e => by simp [e] at hm) (fun e => by subst e; omega) f
    have he := J.sub_mem (hJ _ hmc a m) (hJ _ ham m c)
    rw [← e, show detLambdaHom q Q d v σ f m m = (detLambdaHom q Q d v σ f m m - f) + f by abel,
      map_add, Matrix.add_apply, smul_add] at he
    have he' := (Submodule.add_mem_iff_right J
      (Submodule.smul_of_tower_mem J _ (hJ _ (hdiag m) a c))).1 he
    have hκ : (q : k) - ↑q⁻¹ ≠ 0 := sub_ne_zero.2 fun e => hq (Units.ext e)
    have hne : (glROff q a m - glROff q c m : k) ≠ 0 := by
      unfold glROff
      cases σ <;> simp only [side, Bool.false_eq_true, if_false, if_true] at hm hn <;>
        split_ifs <;> first | (exfalso; omega) | simpa [sub_eq_zero, eq_comm] using hκ
    have := Submodule.smul_of_tower_mem J
      ((glROff q a m - glROff q c m : k))⁻¹ he'
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this

end Exchange

section Equation

variable {k : Type*} [Field k] {q : kˣ} {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀]
  [LinearOrder Q.I₁] [Fintype Q.I₁] {d : Q.I₀ → ℕ}

omit [LinearOrder Q.I₁] [Fintype Q.I₁] in
theorem flipMat_conj_apply {B : Type*} [Ring B] {n r c : ℕ}
    (X : Matrix (Fin r × Fin n) (Fin c × Fin n) B) (a b : Fin n) (i : Fin r) (j : Fin c) :
    (flipMat B n r * X * flipMat B c n) (a, i) (b, j) = X (i, a) (j, b) := by
  simp [Matrix.mul_apply, flipMat, Fintype.sum_prod_type, ite_and]

set_option backward.isDefEq.respectTransparency false in
/-- **The moment map equation on all elements**: `μ Λ^+(b) = Λ^-(b) μ` at every vertex. -/
theorem momentMap_mul_detLambdaHom (v : Q.I₀) (b : DetLocalizedQuantumQuiverAlgebra q Q d) :
    DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v * detLambdaHom q Q d v true b =
      detLambdaHom q Q d v false b * DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v := by
  suffices b ∈ transportSubalgebra (detLambdaHom q Q d v false) (detLambdaHom q Q d v true)
      (DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v) from this.symm
  obtain ⟨g, rfl⟩ := (DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d).surjective b
  refine apply_mem_of_gen_mem (DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d).toAlgHom
    (isInverseClosed_transportSubalgebra _ _ _) (fun x i j => ?_) g
  show DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d _ ∈ _
  rw [DetLocalizedQuantumQuiverAlgebra.localizationEquiv_gen]
  have h : Crosses q (DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v)
      (DetLocalizedQuantumQuiverAlgebra.gen q Q d x) := by
    rw [DetLocalizedQuantumQuiverAlgebra.momentMap_eq]
    exact crosses_momentProduct DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen v x
  show _ * _ = _ * _
  refine Matrix.ext fun a c => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [(isGauged_detLambdaHom_gen v true x).apply_true,
    (isGauged_detLambdaHom_gen v false x).apply_false]
  have e := congrFun (congrFun h (a, i)) (c, j)
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  have hp : (stdBraiding (DetLocalizedQuantumQuiverAlgebra q Q d) q d).conj v
      (DetLocalizedQuantumQuiverAlgebra.gen q Q d x) =
      vertexRMatrix q d v (Q.doubledSource x) * legTwo (d v)
        (DetLocalizedQuantumQuiverAlgebra.gen q Q d x) *
        vertexRMatrix q⁻¹ d v (Q.doubledTarget x) := by
    simp only [Braiding.conj, stdBraiding, legTwo_eq_flip, Matrix.mul_assoc]
  have hn : (stdBraiding (DetLocalizedQuantumQuiverAlgebra q Q d) q d).symm.conj v
      (DetLocalizedQuantumQuiverAlgebra.gen q Q d x) =
      flipMat _ (d v) (d (Q.doubledSource x)) * (vertexRMatrix q⁻¹ d (Q.doubledSource x) v *
        legOne (DetLocalizedQuantumQuiverAlgebra.gen q Q d x) (d v) *
        vertexRMatrix q d (Q.doubledTarget x) v) * flipMat _ (d (Q.doubledTarget x)) (d v) := by
    simp only [Braiding.conj, Braiding.symm, stdBraiding, Matrix.mul_assoc]
  rw [hp, hn] at e
  simp only [flipMat_conj_apply] at e
  simpa [legOne, kroneckerMap_apply, Matrix.one_apply] using e.symm

end Equation

section Degree

variable {k : Type*} [CommRing k] {q : kˣ} {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {a b : DetLocalizedQuantumQuiverAlgebra q Q d}

/-- Degrees add in products. -/
theorem mul_mem_degreePart {δ δ' γ : Q.I₀ → ℤ} (hγ : δ + δ' = γ)
    (ha : a ∈ DetLocalizedQuantumQuiverAlgebra.degreePart Q d q δ)
    (hb : b ∈ DetLocalizedQuantumQuiverAlgebra.degreePart Q d q δ') :
    a * b ∈ DetLocalizedQuantumQuiverAlgebra.degreePart Q d q γ := by
  subst hγ
  induction ha using Submodule.span_induction with
  | mem x hx =>
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, hl, rfl⟩ := hx
      obtain ⟨l', hl', rfl⟩ := hy
      exact Submodule.subset_span ⟨l ++ l', fun v => by
        rw [List.map_append, List.sum_append, hl, hl', Pi.add_apply],
        ((congrArg List.prod List.map_append).trans List.prod_append).symm⟩
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [add_mul]; exact Submodule.add_mem _ hy hz
  | smul r y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hy

end Degree

open ReductiveDatum
open DetLocalizedQuantumQuiverAlgebra (action isStandardAction_action)

variable {q : ℂˣ} {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [LinearOrder Q.I₁]
  [Fintype Q.I₁] {d : Q.I₀ → ℕ} {ξ : Q.I₀ → ℂˣ} {a b : DetLocalizedQuantumQuiverAlgebra q Q d}

/-- **Modulo the moment ideal the block homomorphisms fix an invariant.** -/
theorem detLambdaHom_sub_mem (hb : b ∈ QuantumGlModuleAlgebra.smallInvariantLifts q ξ) (v : Q.I₀)
    (σ : Bool) (i j : Fin (d v)) :
    detLambdaHom q Q d v σ b i j - (if i = j then b else 0) ∈ reductionIdeal q ξ := by
  have hJ := fun (z : DetLocalizedQuantumQuiverAlgebra q Q d) (hz : z ∈ reductionIdeal q ξ)
      (i j : Fin (d v)) =>
    detLambdaHom_mem_momentIdeal v σ (fun v => (ξ v : ℂ)) hz i j
  have hdiag : ∀ i, detLambdaHom q Q d v σ b i i - b ∈ reductionIdeal q ξ := fun i => by
    rw [detLambdaHom_apply_self (isStandardAction_action Q d q)]
    exact (hb v).1 _
  split_ifs with h
  · exact h ▸ hdiag i
  rw [sub_zero]
  refine detLambdaHom_mem_of_adjacent v σ _ hJ b hdiag (fun i j hij => ?_) i j h
  cases σ <;> simp only [side, Bool.false_eq_true, if_false, if_true] at hij
  · obtain ⟨p, rfl, rfl⟩ : ∃ p : Fin (d v - 1), i = lowIdx p ∧ j = highIdx p :=
      ⟨⟨i, by omega⟩, rfl, Fin.ext (by simp [highIdx]; omega)⟩
    rw [detLambdaHom_false_succ (isStandardAction_action Q d q), map_mul, Module.End.mul_apply]
    exact Submodule.smul_of_tower_mem _ _
      (act_mem_momentIdeal (isStandardAction_action Q d q) v _ ((hb v).2 _).1 _)
  · obtain ⟨p, rfl, rfl⟩ : ∃ p : Fin (d v - 1), i = highIdx p ∧ j = lowIdx p :=
      ⟨⟨j, by omega⟩, Fin.ext (by simp [highIdx]; omega), rfl⟩
    rw [detLambdaHom_true_succ (isStandardAction_action Q d q), map_mul, Module.End.mul_apply]
    exact Submodule.smul_of_tower_mem _ _
      (act_mem_momentIdeal (isStandardAction_action Q d q) v _ ((hb v).2 _).2 _)

set_option backward.isDefEq.respectTransparency false in
/-- **An invariant of the small quantum group normalises the moment ideal.** -/
theorem mul_mem_reductionIdeal (hb : b ∈ QuantumGlModuleAlgebra.smallInvariantLifts q ξ)
    {z : DetLocalizedQuantumQuiverAlgebra q Q d} (hz : z ∈ reductionIdeal q ξ) :
    z * b ∈ reductionIdeal q ξ := by
  induction hz using Submodule.span_induction with
  | zero => simp
  | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
  | smul y z _ hz => rw [smul_eq_mul, mul_assoc]; exact Submodule.smul_mem _ _ hz
  | mem z hz =>
    obtain ⟨v, i, j, rfl⟩ := hz
    have hp := sum_mem (t := Finset.univ) fun m (_ : m ∈ Finset.univ) =>
      Submodule.smul_mem (reductionIdeal q ξ)
        (DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v i m) (detLambdaHom_sub_mem hb v true m j)
    have hn := sum_mem (t := Finset.univ) fun m (_ : m ∈ Finset.univ) =>
      Submodule.smul_mem (reductionIdeal q ξ) (detLambdaHom q Q d v false b i m)
        (Submodule.subset_span ⟨v, m, j, rfl⟩)
    have hd := Submodule.smul_of_tower_mem _ (ξ v : ℂ) (detLambdaHom_sub_mem hb v false i j)
    have e := congrFun (congrFun (momentMap_mul_detLambdaHom (q := q) v b) i) j
    rw [Matrix.mul_apply, Matrix.mul_apply] at e
    simp only [smul_eq_mul, mul_sub, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_ite, smul_zero, mul_ite, mul_zero, mul_smul_comm, mul_one, smul_sub,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hp hn hd
    convert add_mem (sub_mem hn hp) hd using 1
    simp only [e, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_ite, smul_zero,
      sub_mul, ite_mul, zero_mul, smul_mul_assoc, one_mul]
    abel

/-- **The invariants of the small quantum group are closed under products.** -/
theorem mul_mem_smallInvariants (ha : a ∈ QuantumGlModuleAlgebra.smallInvariantLifts q ξ)
    (hb : b ∈ QuantumGlModuleAlgebra.smallInvariantLifts q ξ) :
    a * b ∈ QuantumGlModuleAlgebra.smallInvariantLifts q ξ := by
  intro v
  have hl : ∀ x y, y - b ∈ reductionIdeal q ξ → x * y - x * b ∈ reductionIdeal q ξ := fun x y hy => by
    rw [← mul_sub]; exact Submodule.smul_mem _ x hy
  refine ⟨fun μ => ?_, fun p => ⟨?_, ?_⟩⟩
  · rw [((action Q d q).atVertex v).act_mul, RestrictedUq.comul_K]
    simpa [sub_mul] using add_mem
      (hl (((action Q d q).atVertex v).act (RestrictedUq.K _ ℂ q μ) a) _ ((hb v).1 μ))
      (mul_mem_reductionIdeal hb ((ha v).1 μ))
  · rw [((action Q d q).atVertex v).act_mul, RestrictedUq.comul_E_one, TensorProduct.add_tmul]
    have := add_mem (hl (((action Q d q).atVertex v).act (RestrictedUq.E _ ℂ q p 1) a) _
      ((hb v).1 ((gl (d v)).latticeDatum.root p))) (mul_mem_reductionIdeal hb ((ha v).2 p).1)
    simpa using add_mem this (Submodule.smul_mem _ a ((hb v).2 p).1)
  · rw [((action Q d q).atVertex v).act_mul, RestrictedUq.comul_F_one, TensorProduct.add_tmul]
    simpa using add_mem (mul_mem_reductionIdeal hb ((ha v).2 p).2)
      (Submodule.smul_mem _ _ ((hb v).2 p).2)

set_option backward.isDefEq.respectTransparency false in
/-- A class is invariant under the small quantum group if its lifts are so modulo the ideal. -/
theorem mk_mem_smallInvariants : ⟦a⟧ ∈ QuantumGlModuleAlgebra.smallInvariants q ξ ↔
    a ∈ QuantumGlModuleAlgebra.smallInvariantLifts q ξ := by
  refine ⟨?_, fun h => ⟨a, h, rfl⟩⟩
  rintro ⟨b, hb, e⟩ v
  have h : a - b ∈ reductionIdeal q ξ := (Submodule.Quotient.eq _).1 e.symm
  have hs := fun x => act_mem_momentIdeal (isStandardAction_action Q d q) v _ h x
  simp only [map_sub] at hs
  refine ⟨fun μ => ?_, fun p => ⟨?_, ?_⟩⟩
  · convert add_mem (sub_mem (hs (RestrictedUq.K _ ℂ q μ)) h) ((hb v).1 μ) using 1
    abel
  · simpa using add_mem (hs (RestrictedUq.E _ ℂ q p 1)) ((hb v).2 p).1
  · simpa using add_mem (hs (RestrictedUq.F _ ℂ q p 1)) ((hb v).2 p).2

set_option backward.isDefEq.respectTransparency false in
/-- The product of two invariants of the small quantum group in `D_q / I_q` is that of any lifts. -/
theorem exists_mul_smallInvariants
    {x y : DetLocalizedQuantumQuiverAlgebra q Q d ⧸ reductionIdeal (d := d) q ξ}
    (hx : x ∈ QuantumGlModuleAlgebra.smallInvariants q ξ)
    (hy : y ∈ QuantumGlModuleAlgebra.smallInvariants q ξ) :
    ∃ z ∈ QuantumGlModuleAlgebra.smallInvariants q ξ,
      ∀ a b : DetLocalizedQuantumQuiverAlgebra q Q d, ⟦a⟧ = x → ⟦b⟧ = y → ⟦a * b⟧ = z := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  refine ⟨_, ⟨a * b, mul_mem_smallInvariants ha hb, rfl⟩, fun a' b' h h' => ?_⟩
  refine (Submodule.Quotient.eq (reductionIdeal q ξ)).2 ?_
  rw [← sub_add_sub_cancel (a' * b') (a' * b), ← mul_sub, ← sub_mul]
  exact add_mem (Submodule.smul_mem _ a' ((Submodule.Quotient.eq _).1 h'))
    (mul_mem_reductionIdeal hb ((Submodule.Quotient.eq _).1 h))

variable {ℓ : ℕ} {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ} {hq : IsPrimitiveRoot (q : ℂ) ℓ} {θ : Q.I₀ → ℤ}
  {m n : ℕ}

/-- Modulo the moment ideal the quantum group acts on a semi-invariant by the counit. -/
theorem act_sub_counit_mem
    (ha : a ∈ QuantumGlModuleAlgebra.semiInvariants (isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ m)
    (v : Q.I₀)
    (h : VertexUq d q v) :
    ((action Q d q).atVertex v).act h a - Coalgebra.counit (R := ℂ) h • a ∈ reductionIdeal q ξ := by
  induction h using gl_induction with
  | halg c => simp [Algebra.algebraMap_eq_smul_one]
  | hK μ => simpa [RestrictedUq.counit_K] using (ha.2 v).1 μ
  | hE p k =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [RestrictedUq.E_zero]
    · simpa [RestrictedUq.counit_E, hk.ne'] using ((ha.2 v).2 p k hk.ne').1
  | hF p k =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [RestrictedUq.F_zero]
    · simpa [RestrictedUq.counit_F, hk.ne'] using ((ha.2 v).2 p k hk.ne').2
  | hadd g h hg hh =>
    rw [map_add, LinearMap.add_apply, map_add, add_smul, add_sub_add_comm]
    exact add_mem hg hh
  | hmul g h hg hh =>
    rw [map_mul, Module.End.mul_apply, Bialgebra.counit_mul]
    convert add_mem (act_mem_momentIdeal (isStandardAction_action Q d q) v _ hh g)
      (Submodule.smul_of_tower_mem _ (Coalgebra.counit (R := ℂ) h) hg) using 1
    rw [map_sub, map_smul, smul_sub, smul_smul, mul_comm]
    abel

set_option backward.isDefEq.respectTransparency false in
/-- **Semi-invariants multiply with added degrees.** -/
theorem mul_mem_semiInvariants
    (ha : a ∈ QuantumGlModuleAlgebra.semiInvariants (isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ m)
    (hb : b ∈
      QuantumGlModuleAlgebra.semiInvariants (isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ n) :
    a * b ∈ QuantumGlModuleAlgebra.semiInvariants (isStandardAction_action Q d q) hℓ hℓ1 hq ξ θ
      (m + n) := by
  have hb' : b ∈ QuantumGlModuleAlgebra.smallInvariantLifts q ξ := fun v =>
    ⟨(hb.2 v).1, fun p => (hb.2 v).2 p 1 one_ne_zero⟩
  obtain ⟨a', ha', haa⟩ := ha.1
  obtain ⟨b', hb₁, hbb⟩ := hb.1
  have key : ∀ v h, ((action Q d q).atVertex v).act h (a * b) -
      Coalgebra.counit (R := ℂ) h • (a * b) ∈
      reductionIdeal q ξ := fun v h => by
    have e := act_mul_eq_sum ((action Q d q).atVertex v) h a 1
    rw [mul_one] at e
    convert add_mem (mul_mem_reductionIdeal hb' (act_sub_counit_mem ha v h))
      (sum_mem fun i (_ : i ∈ (ℛ ℂ h).index) => Submodule.smul_mem _
        (((action Q d q).atVertex v).act ((ℛ ℂ h).left i) a)
        (act_sub_counit_mem hb v ((ℛ ℂ h).right i))) using 1
    rw [act_mul_eq_sum, e]
    simp [Finset.sum_mul, Finset.sum_sub_distrib, mul_sub, sub_mul,
      ((action Q d q).atVertex v).act_one]
  refine ⟨⟨a' * b', ?_, ?_⟩, fun v => ⟨fun μ => ?_, fun p k hk => ⟨?_, ?_⟩⟩⟩
  · refine mul_mem_degreePart ?_ ha' hb₁
    funext v
    simp only [Pi.add_apply, Nat.cast_add]
    ring
  · convert add_mem (mul_mem_reductionIdeal hb' haa) (Submodule.smul_mem _ a' hbb) using 1
    rw [smul_eq_mul, sub_mul, mul_sub]
    abel
  · simpa [RestrictedUq.counit_K] using key v (RestrictedUq.K _ ℂ q μ)
  · simpa [RestrictedUq.counit_E, hk] using key v (RestrictedUq.E _ ℂ q p k)
  · simpa [RestrictedUq.counit_F, hk] using key v (RestrictedUq.F _ ℂ q p k)

end QuantumGroup.QuiverFrobenius

end
