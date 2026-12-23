import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Borromean.CartanSquare
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.SimpleGenerators
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.CartanPochhammer

/-!
# The adjoint action twisted by the Cartan part of a clasp

Let `U` be a unit of the square of `U_√ℏ` that moves an element of weight `γ` in the second leg at
the cost of `K (2 σ γ)` in the first, as `D^{±2}` does with `σ = ±1`. The twisted action of `u` is
`z ↦ (1 ⊗ ad u) (z U) U⁻¹`, multiplicative in `u`. The divided powers of `E_i` and `F_i` take a
pair of even monomials to sums in which the `j`-th divided power in the second leg comes with a
symbol in the first that is `(q; q)_j` times an element of the even binomials, so the twisted action
of the integral form preserves both lattices of pairs. At `1` it gives the commutator of `ad u`
with `D^{±2}`, of weights `0` and that of `u`.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Lemma 7.16 (c).

## Main definitions

* `Canon.FormalQuantumGroup.twistedAdjoint`: the twisted action.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.twistedAdjoint_mem_integralPart`: stability of the
  lattices of pairs.
* `Canon.FormalQuantumGroup.IsStandardData.sandwichLeg_cartanUnit_sq_mem`,
  `sandwichLeg_cartanUnit_sq_inv_mem`: the commutators with `D²` and `D⁻²`.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)
open Finsupp (single lsingle)
open PowerSeries (X)

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}

section Algebra

omit [Fintype I] [DecidableEq I] in
/-- `H i` has weight `0`. -/
theorem isRootWeight_rootLeg_H (i : I) : IsRootWeight D d 0 (rootLeg D.a d 0 (H D.a d i)) :=
  fun l ↦ by
    rw [← map_mul, ← map_mul, ← map_sub, (commute_H D.a d l i).eq, sub_self, map_zero]
    simp

omit [Fintype I] [DecidableEq I] in
/-- Pure pairs of copies multiply leg by leg. -/
theorem rootLeg_pair_mul (a b a' b' : FormalQuantumGroup D.a d) :
    rootLeg D.a d (0 : Fin 2) a * rootLeg D.a d 1 b *
        (rootLeg D.a d (0 : Fin 2) a' * rootLeg D.a d 1 b') =
      rootLeg D.a d (0 : Fin 2) (a * a') * rootLeg D.a d 1 (b * b') := by
  have hc : Commute (rootLeg D.a d (1 : Fin 2) b) (rootLeg D.a d 0 a') := by
    rw [← rootPlace_singleLeg_rootLeg (1 : Fin 2) b, ← rootPlace_singleLeg_rootLeg (0 : Fin 2) a']
    exact commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide) _ _
  rw [map_mul, map_mul, mul_assoc, ← mul_assoc (rootLeg D.a d (1 : Fin 2) b), hc.eq]
  simp only [mul_assoc]

omit [Fintype I] [DecidableEq I] in
/-- A second leg passes the first of a pair. -/
theorem rootLeg_one_mul_pair (b a : FormalQuantumGroup D.a d) (z : RootPower D.a d 2) :
    rootLeg D.a d (1 : Fin 2) b * (rootLeg D.a d 0 a * z) =
      rootLeg D.a d 0 a * (rootLeg D.a d 1 b * z) := by
  have e := rootLeg_pair_mul (D := D) (d := d) 1 b a 1
  simp only [map_one, one_mul, mul_one] at e
  rw [← mul_assoc, e, mul_assoc]

omit [Fintype I] [DecidableEq I] in
/-- Powers of an element past one it commutes with up to a scalar. -/
theorem pow_mul_eq_smul {R B : Type*} [CommRing R] [Ring B] [Algebra R B] {x y : B} {c : R}
    (hxy : x * y = c • (y * x)) (n : ℕ) : x ^ n * y = c ^ n • (y * x ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, hxy, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
      mul_assoc, ← pow_succ']

/-- Two commuting shapes of operators on sequences: `a j` in place `j` and `b` one place up. -/
theorem lsum_lsingle_pow_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (a : ℕ → Module.End R M) (b : Module.End R M) (m j : ℕ) (v : M) :
    ((Finsupp.lsum R fun i ↦ lsingle i ∘ₗ a i : Module.End R (ℕ →₀ M)) ^ m) (single j v) =
        single j ((a j ^ m) v) ∧
      ((Finsupp.lsum R fun i ↦ lsingle (i + 1) ∘ₗ b : Module.End R (ℕ →₀ M)) ^ m) (single j v) =
        single (j + m) ((b ^ m) v) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ', pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      Module.End.mul_apply, Module.End.mul_apply, ih.1, ih.2]
    simp [add_assoc]

omit [Fintype I] [DecidableEq I] in
/-- Powers of an operator that shifts along a family of maps, in divided form. -/
theorem smul_pow_apply_eq_lsum {ψ : ℕ → FormalQuantumGroup D.a d →+ RootPower D.a d 2}
    (hψ : ∀ j (c : PowerSeries ℂ) v, ψ j (c • v) = HAdic.squareParameter (k := ℂ) c • ψ j v)
    (a : ℕ → Module.End (PowerSeries ℂ) (FormalQuantumGroup D.a d))
    (b : Module.End (PowerSeries ℂ) (FormalQuantumGroup D.a d))
    (L : Module.End (PowerSeries ℂ) (RootPower D.a d 2))
    (hL : ∀ j v, L (ψ j v) = ψ j (a j v) + ψ (j + 1) (b v)) (c : PowerSeries ℂ) (n : ℕ)
    (v : FormalQuantumGroup D.a d) :
    HAdic.squareParameter (k := ℂ) c • (L ^ n) (ψ 0 v) =
      Finsupp.liftAddHom ψ ((c • ((Finsupp.lsum (PowerSeries ℂ) fun i ↦ lsingle i ∘ₗ a i) +
        Finsupp.lsum (PowerSeries ℂ) fun i ↦ lsingle (i + 1) ∘ₗ b :
          Module.End (PowerSeries ℂ) (ℕ →₀ FormalQuantumGroup D.a d)) ^ n) (single 0 v)) := by
  set A : Module.End (PowerSeries ℂ) (ℕ →₀ FormalQuantumGroup D.a d) :=
    Finsupp.lsum (PowerSeries ℂ) fun i ↦ lsingle i ∘ₗ a i
  set B : Module.End (PowerSeries ℂ) (ℕ →₀ FormalQuantumGroup D.a d) :=
    Finsupp.lsum (PowerSeries ℂ) fun i ↦ lsingle (i + 1) ∘ₗ b
  have hsmul : ∀ x, Finsupp.liftAddHom ψ (c • x) =
      HAdic.squareParameter (k := ℂ) c • Finsupp.liftAddHom ψ x := fun x ↦ by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
    | single j u => simp [hψ]
  have hstep : ∀ x, L (Finsupp.liftAddHom ψ x) = Finsupp.liftAddHom ψ ((A + B) x) := fun x ↦ by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | single j u => simp [A, B, hL, map_add]
  rw [LinearMap.smul_apply, hsmul]
  congr 1
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, hstep]

end Algebra

variable (h : IsStandardData D d w) (U : (RootPower D.a d 2)ˣ) {σ : ℤ}

/-- The adjoint action on the second leg twisted by a unit: `z ↦ (1 ⊗ ad x) (z U) U⁻¹`. -/
def twistedAdjoint :
    RootPower D.a d 1 →ₐ[PowerSeries ℂ] Module.End (PowerSeries ℂ) (RootPower D.a d 2) :=
  ((U⁻¹).mulRightLinearEquiv (PowerSeries ℂ)).conjAlgEquiv (PowerSeries ℂ) |>.toAlgHom.comp
    ((sandwichLeg h (1 : Fin 2)).comp h.rootComul)

/-- The twisted action in terms of the adjoint action. -/
theorem twistedAdjoint_apply (x : RootPower D.a d 1) (z : RootPower D.a d 2) :
    twistedAdjoint h U x z =
      sandwichLeg h (1 : Fin 2) (h.rootComul x) (z * U) * (↑U⁻¹ : RootPower D.a d 2) := by
  simp [twistedAdjoint, LinearEquiv.conjAlgEquiv_apply]

variable (hU : ∀ (γ : I →₀ ℤ) (v : FormalQuantumGroup D.a d),
  IsRootWeight D d γ (rootLeg D.a d 0 v) →
  (U : RootPower D.a d 2) * rootLeg D.a d 1 v * (↑U⁻¹ : RootPower D.a d 2) =
    rootLeg D.a d 0 (K D.a d (2 • (σ • γ))) * rootLeg D.a d 1 v)

section Generators

/-- A second leg of a sandwiching pair multiplies from the right with its antipode. -/
theorem sandwichLeg_rootLeg_one (x : FormalQuantumGroup D.a d) (z : RootPower D.a d 2) :
    sandwichLeg h (1 : Fin 2) (rootLeg D.a d (1 : Fin 2) x) z =
      z * rootLeg D.a d 1 (h.antipode x).unop := by
  rw [← rootPlace_singleLeg_rootLeg (1 : Fin 2) x, sandwichLeg,
    legAction_singleLeg_right h _ (i := (1 : Fin 2)) rfl, rootAntipode_rootLeg,
    rootPlace_singleLeg_rootLeg]

/-- A first leg of a sandwiching pair multiplies from the left. -/
theorem sandwichLeg_rootLeg_zero (x : FormalQuantumGroup D.a d) (z : RootPower D.a d 2) :
    sandwichLeg h (1 : Fin 2) (rootLeg D.a d (0 : Fin 2) x) z = rootLeg D.a d 1 x * z :=
  legAction_rootLeg_left h _ (i := (0 : Fin 2)) rfl x z

variable (a v : FormalQuantumGroup D.a d) (i : I)

include hU in
/-- The twisted action of `K γ` on a pair. -/
theorem twistedAdjoint_K_pair (γ : I →₀ ℤ) :
    twistedAdjoint h U (rootLeg D.a d 0 (K D.a d γ))
        (rootLeg D.a d 0 a * rootLeg D.a d 1 v) =
      rootLeg D.a d 0 a * rootLeg D.a d 1 (h.adjoint (K D.a d γ) v) := by
  have hS : (h.antipode (K D.a d γ)).unop = K D.a d (-γ) := by
    refine rootLeg_injective ?_
    rw [← rootAntipode_rootLeg, rootAntipode_K]
  rw [twistedAdjoint_apply, h.rootComul_K, map_mul (sandwichLeg h (1 : Fin 2)),
    Module.End.mul_apply, sandwichLeg_rootLeg_zero, sandwichLeg_rootLeg_one, hS, h.adjoint_K]
  have e := hU 0 _ (isRootWeight_rootLeg_K (D := D) (d := d) (-γ))
  rw [smul_zero, smul_zero, K_zero_eq_one, map_one, one_mul, mul_assoc] at e
  simp only [map_mul, mul_assoc, e, rootLeg_one_mul_pair]

include hU in
/-- The twisted action of `E i` on a pair. -/
theorem twistedAdjoint_E_pair :
    twistedAdjoint h U (rootLeg D.a d 0 (E D.a d i)) (rootLeg D.a d 0 a * rootLeg D.a d 1 v) =
      rootLeg D.a d 0 a * rootLeg D.a d 1 (E D.a d i * v) +
        rootLeg D.a d 0 (a * K D.a d (2 • (σ • single i (1 : ℤ)))) *
          rootLeg D.a d 1 (K D.a d (single i (1 : ℤ)) * v * (h.antipode (E D.a d i)).unop) := by
  have hw : IsRootWeight D d (single i 1)
      (rootLeg D.a d 0 (h.antipode (E D.a d i)).unop) := by
    rw [← rootAntipode_rootLeg]
    exact (isRootWeight_rootLeg_E i).rootAntipode h
  rw [twistedAdjoint_apply, h.rootComul_E, map_add, map_mul (sandwichLeg h (1 : Fin 2)),
    LinearMap.add_apply, Module.End.mul_apply, sandwichLeg_rootLeg_zero,
    sandwichLeg_rootLeg_one, sandwichLeg_rootLeg_zero, add_mul, add_comm]
  congr 1
  · rw [mul_assoc, mul_assoc _ (U : RootPower D.a d 2), Units.mul_inv, mul_one,
      rootLeg_one_mul_pair, map_mul]
  · have e := hU _ _ hw
    rw [mul_assoc] at e
    simp only [map_mul, mul_assoc, e, rootLeg_one_mul_pair]

include hU in
/-- The twisted action of `F i` on a pair. -/
theorem twistedAdjoint_F_pair :
    twistedAdjoint h U (rootLeg D.a d 0 (F D.a d i)) (rootLeg D.a d 0 a * rootLeg D.a d 1 v) =
      rootLeg D.a d 0 a * rootLeg D.a d 1 (F D.a d i * v * K D.a d (single i (1 : ℤ))) +
        rootLeg D.a d 0 (a * K D.a d (2 • (σ • -single i (1 : ℤ)))) *
          rootLeg D.a d 1 (v * (h.antipode (F D.a d i)).unop) := by
  have hw : IsRootWeight D d (-single i 1)
      (rootLeg D.a d 0 (h.antipode (F D.a d i)).unop) := by
    rw [← rootAntipode_rootLeg]
    exact (isRootWeight_rootLeg_F i).rootAntipode h
  have hS : (h.antipode (K D.a d (single i (-1 : ℤ)))).unop = K D.a d (single i (1 : ℤ)) := by
    refine rootLeg_injective ?_
    rw [← rootAntipode_rootLeg, rootAntipode_K, ← Finsupp.single_neg, neg_neg]
  rw [twistedAdjoint_apply, h.rootComul_F, map_add, map_mul (sandwichLeg h (1 : Fin 2)),
    LinearMap.add_apply, Module.End.mul_apply, sandwichLeg_rootLeg_zero,
    sandwichLeg_rootLeg_one, sandwichLeg_rootLeg_one, add_mul]
  congr 1
  · have e := hU 0 _ (isRootWeight_rootLeg_K (D := D) (d := d) (single i (1 : ℤ)))
    rw [smul_zero, smul_zero, K_zero_eq_one, map_one, one_mul, mul_assoc] at e
    simp only [hS, map_mul, mul_assoc, e, rootLeg_one_mul_pair]
  · have e := hU _ _ hw
    rw [mul_assoc] at e
    simp only [mul_assoc, e]
    rw [← rootLeg_pair_mul]
    simp only [mul_assoc]

/-- Sandwiching the second leg of a pure pair leaves the first alone. -/
theorem sandwichLeg_one_pair (W : RootPower D.a d 2) (x y : RootPower D.a d 1) :
    sandwichLeg h 1 W (rootPlace D.a d (singleLeg (0 : Fin 2)) x *
        rootPlace D.a d (singleLeg 1) y) =
      rootPlace D.a d (singleLeg (0 : Fin 2)) x *
        rootPlace D.a d (singleLeg 1) (sandwichLeg h (0 : Fin 1) W y) := by
  refine LinearMap.congr_fun (linearMap_ext_pair
    (F := (sandwichLeg h (1 : Fin 2)).toLinearMap.flip _)
    (G := LinearMap.mulLeft (PowerSeries ℂ) (rootPlace D.a d (singleLeg (0 : Fin 2)) x) ∘ₗ
      (rootPlace D.a d (singleLeg (1 : Fin 2))).toLinearMap ∘ₗ
        (sandwichLeg h (0 : Fin 1)).toLinearMap.flip y) fun p q ↦ ?_) W
  simp only [LinearMap.flip_apply, AlgHom.toLinearMap_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply]
  rw [sandwichLeg_pair, sandwichLeg_pair]
  simp only [rootPlace_singleLeg_zero, map_mul, ← mul_assoc]
  rw [(commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide) p x).eq]

end Generators

namespace IsStandardData

omit [Fintype I] [DecidableEq I] in
/-- Scalars from `ℤ[v, v⁻¹]` preserve the integral part of pairs. -/
theorem squareParameter_smul_mem_integralPart {ι : Type*} {e : ι → RootPower D.a d 2}
    {s : ι → PowerSeries ℂ} {c : PowerSeries ℂ} (hc : c ∈ formalParameterHom.range)
    {x : RootPower D.a d 2} (hx : x ∈ parameterSpan e) {r : PowerSeries ℂ}
    (hx' : r • x ∈ dilatation e s) :
    HAdic.squareParameter (k := ℂ) c • x ∈ parameterSpan e ∧
      r • HAdic.squareParameter (k := ℂ) c • x ∈ dilatation e s := by
  obtain ⟨g, rfl⟩ := hc
  exact ⟨(parameterSpan e).smul_mem (⟨parameterHom g, g, rfl⟩ : ↥parameterHom.range) hx, by
    rw [smul_comm]
    exact (dilatation e s).smul_mem (⟨parameterHom g, parameterHom_mem g⟩ : rootCyclotomicRing)
      hx'⟩

include h

/-- A symbol of length `n` in the first leg balances in both lattices of pairs an element with
factor `(q; q)_n` in the second. -/
theorem pair_cartanPochhammer_mem (J : Fin 2 → PBWIndex w) {u G : FormalQuantumGroup D.a d}
    (hu : u ∈ integralForm D.a d) (i : I) (τ s : ℤ) (n : ℕ)
    (hG : G ∈ integralSpan D d (evenMonomial D d w))
    (hG' : formalParameterHom (qPochhammer (T (2 * D.d i : ℤ)) n) • G ∈ evenDualLattice D d w) :
    rootLeg D.a d (0 : Fin 2) (evenMonomial D d w (J 0) * cartanPochhammer D d i τ s n) *
          rootLeg D.a d 1 (h.adjoint u (evenMonomial D d w (J 1)) * G) ∈
        parameterSpan (fun K : Fin 2 → PBWIndex w ↦
          legTensor D.a d 2 (rootLeg D.a d 0 ∘ evenMonomial D d w ∘ K)) ∧
      (∏ l, pbwScaleRoot D (J l)) •
          (rootLeg D.a d (0 : Fin 2) (evenMonomial D d w (J 0) * cartanPochhammer D d i τ s n) *
            rootLeg D.a d 1 (h.adjoint u (evenMonomial D d w (J 1)) * G)) ∈
        dilatation (fun K : Fin 2 → PBWIndex w ↦
          legTensor D.a d 2 (rootLeg D.a d 0 ∘ evenMonomial D d w ∘ K))
          (fun K ↦ ∏ l, pbwScaleRoot D (K l)) := by
  have he := linearIndependent_rootLeg_evenMonomial h
  obtain ⟨Y, hY, eY⟩ := exists_pochhammer_smul_eq_cartanPochhammer h.coe_scaling i τ s n
  set P := cartanPochhammer D d i τ s n with hP
  have hPd : P ∈ evenDualLattice D d w :=
    h.evenCartanLattice_le_evenDualLattice (cartanPochhammer_mem_evenCartanLattice i τ s n)
  have hYs : Y ∈ integralSpan D d (evenMonomial D d w) := by
    rw [h.integralSpan_evenMonomial_eq]
    have := Submodule.mul_mem_mul (M := Subalgebra.toSubmodule (integralEvenNegative D d))
      (one_mem (integralEvenNegative D d))
      (Submodule.mul_mem_mul (N := Subalgebra.toSubmodule (integralPositive D d))
        hY (one_mem (integralPositive D d)))
    simpa [evenLattice] using this
  have ht : ∀ x y : FormalQuantumGroup D.a d, rootLeg D.a d (0 : Fin 2) x * rootLeg D.a d 1 y =
      legTensor D.a d 2 ![rootLeg D.a d 0 x, rootLeg D.a d 0 y] := fun x y ↦ by
    rw [legTensor_pair]
    simp [rootPlace_singleLeg_rootLeg]
  have h01 : ∀ j, evenMonomial D d w j ∈ integralSpan D d (evenMonomial D d w) :=
    fun j ↦ Submodule.subset_span ⟨j, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [ht]
    refine multilinearMap_mem_span (legTensor D.a d 2) parameterHom.range
      (fun _ j ↦ rootLeg D.a d (0 : Fin 1) (evenMonomial D d w j)) fun l ↦ ?_
    fin_cases l
    · exact rootLeg_mem_parameterSpan
        (h.mul_mem_integralSpan_evenMonomial (h01 _) (scaledSpan_le_integralSpan _ hPd))
    · exact rootLeg_mem_parameterSpan (h.mul_mem_integralSpan_evenMonomial
        (h.adjoint_mem_integralSpan_evenMonomial hu (h01 _)) hG)
  have hs := qFactorialRoot_sq (D.d i) n
  set r := qFactorialRoot (D.d i) n
  have hmul := fun x y hx hy ↦ legLattice_mul_mem he
    (fun J L ↦ h.mul_mem_integralSpan_evenMonomial (h01 J) (h01 L))
    h.smul_evenMonomial_mul_mem_scaledSpan (x := x) (y := y) hx hy
  have h0 : pbwScaleRoot D (J 0) • rootLeg D.a d (0 : Fin 1) (evenMonomial D d w (J 0)) *
      (r • rootLeg D.a d 0 Y) ∈ legLattice D d (evenMonomial D d w) :=
    hmul _ _ (smul_mem_dilatation _ _ _)
      (smul_rootLeg_mem_legLattice he hs hYs (by rw [eY]; exact hPd))
  have h1 : pbwScaleRoot D (J 1) • rootLeg D.a d (0 : Fin 1)
        (h.adjoint u (evenMonomial D d w (J 1))) * (r • rootLeg D.a d 0 G) ∈
      legLattice D d (evenMonomial D d w) :=
    hmul _ _ (smul_rootLeg_mem_legLattice he (pbwScaleRoot_sq D _)
      (h.adjoint_mem_integralSpan_evenMonomial hu (h01 _))
      (by
        rw [← map_smul]
        exact h.adjoint_mem_evenDualLattice hu (scale_smul_evenMonomial_mem _)))
      (smul_rootLeg_mem_legLattice he hs hG hG')
  have key := multilinearMap_mem_span (legTensor D.a d 2) rootCyclotomicRing
    (fun _ j ↦ pbwScaleRoot D j • rootLeg D.a d (0 : Fin 1) (evenMonomial D d w j))
    (x := ![_, _]) (Fin.forall_fin_two.2 ⟨h0, h1⟩)
  rw [dilatation]
  convert key using 1
  · congr 1
    refine congrArg Set.range (funext fun K ↦ ?_)
    rw [← MultilinearMap.map_smul_univ]
    rfl
  · rw [← eY, mul_smul_comm, rootLeg_smul, smul_mul_assoc, show
      HAdic.squareParameter (k := ℂ) (formalParameterHom (qPochhammer (T (2 * D.d i : ℤ)) n)) =
        r * r by rw [← sq, hs]; rfl, ht, Fin.prod_univ_two]
    rw [legTensor_pair, legTensor_pair]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_mul_assoc,
      mul_smul_comm, map_smul, smul_smul, map_mul]
    congr 1
    ring

include hU

/-- The twisted action of `E i` moves along the family of pairs with `E i ^ j` in the second
leg. -/
theorem twistedAdjoint_E_step (i : I) (y x : FormalQuantumGroup D.a d) (j : ℕ) :
    twistedAdjoint h U (rootLeg D.a d 0 (E D.a d i))
        (rootLeg D.a d (0 : Fin 2) (y * cartanPochhammer D d i σ 0 j) *
          rootLeg D.a d 1 (x * E D.a d i ^ j)) =
      rootLeg D.a d (0 : Fin 2) (y * cartanPochhammer D d i σ 0 j) *
          rootLeg D.a d 1 (h.adjoint (E D.a d i) x * E D.a d i ^ j) +
        rootLeg D.a d (0 : Fin 2) (y * cartanPochhammer D d i σ 0 (j + 1)) *
          rootLeg D.a d 1
            (h.adjoint (K D.a d (single i (1 : ℤ))) x * E D.a d i ^ (j + 1)) := by
  have hd := h.coe_scaling
  set α := single i (1 : ℤ) with hα
  set sE := (h.antipode (E D.a d i)).unop with hsE
  have hs : sE = -(K D.a d (single i (-1 : ℤ)) * E D.a d i) := by
    rw [hsE, IsStandardData.antipode, antipodeHom_E, K_single_neg_one]
  have hEK : ∀ j : ℕ, E D.a d i ^ j * sE = -(formalParameterHom (T (2 * D.d i * j : ℤ)) •
      (K D.a d (single i (-1 : ℤ)) * E D.a d i ^ (j + 1))) := fun j ↦ by
    have hc : E D.a d i * K D.a d (single i (-1 : ℤ)) = formalParameterHom (T (2 * D.d i : ℤ)) •
        (K D.a d (single i (-1 : ℤ)) * E D.a d i) := by
      have hv : D.form (single i (-1 : ℤ)) (single i 1) = -(2 * (D.d i : ℤ)) := by
        rw [Finsupp.single_neg, map_neg, LinearMap.neg_apply, form_single_self]
      rw [K_mul_E hd, hv, smul_smul, formalParameterHom, LaurentPolynomial.eval₂_T, ← vParam,
        ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_smul]
    rw [hs, mul_neg, ← mul_assoc, pow_mul_eq_smul hc, smul_mul_assoc, ← map_pow,
      LaurentPolynomial.T_pow, mul_assoc, ← pow_succ, mul_comm (j : ℤ)]
  rw [twistedAdjoint_E_pair h U hU, h.adjoint_E, ← K_single_one, ← hα, ← hsE, h.adjoint_K,
    cartanPochhammer_succ, mul_assoc y, ← hα]
  have e1 : K D.a d α * (x * E D.a d i ^ j) * sE =
      -(formalParameterHom (T (2 * D.d i * j : ℤ)) •
        (K D.a d α * x * K D.a d (-α) * E D.a d i ^ (j + 1))) := by
    rw [mul_assoc (K D.a d α), mul_assoc x, hEK, hα, Finsupp.single_neg]
    simp only [mul_neg, mul_smul_comm, mul_assoc]
  have e2 : E D.a d i * (x * E D.a d i ^ j) =
      (E D.a d i * x + K D.a d α * x * sE) * E D.a d i ^ j +
        K D.a d α * x * K D.a d (-α) * E D.a d i ^ (j + 1) := by
    rw [hs, hα, ← Finsupp.single_neg, pow_succ']
    noncomm_ring
  rw [e1, e2, zero_add, mul_sub, mul_one, mul_smul_comm]
  simp only [map_add, map_sub, map_neg, rootLeg_smul, mul_add, mul_neg, sub_mul, smul_mul_assoc,
    mul_smul_comm, mul_sub, mul_assoc]
  abel

/-- The twisted action of a divided power of `E i` on a pair of even monomials. -/
theorem twistedAdjoint_dividedE_mem (i : I) (n : ℕ) (J : Fin 2 → PBWIndex w) :
    let t := fun K : Fin 2 → PBWIndex w ↦
      legTensor D.a d 2 (rootLeg D.a d 0 ∘ evenMonomial D d w ∘ K)
    twistedAdjoint h U (rootLeg D.a d 0 (dividedE D.a d i n)) (t J) ∈ parameterSpan t ∧
      (∏ l, pbwScaleRoot D (J l)) •
          twistedAdjoint h U (rootLeg D.a d 0 (dividedE D.a d i n)) (t J) ∈
        dilatation t (fun K ↦ ∏ l, pbwScaleRoot D (K l)) := by
  intro t
  have hd := h.coe_scaling
  set y := evenMonomial D d w (J 0)
  set v := evenMonomial D d w (J 1)
  set α := single i (1 : ℤ) with hα
  let ψ : ℕ → FormalQuantumGroup D.a d →+ RootPower D.a d 2 := fun j ↦
    AddMonoidHom.mk' (fun x ↦ rootLeg D.a d (0 : Fin 2) (y * cartanPochhammer D d i σ 0 j) *
      rootLeg D.a d 1 (x * E D.a d i ^ j)) fun x x' ↦ by rw [add_mul, map_add, mul_add]
  have hψ : ∀ j (c : PowerSeries ℂ) x, ψ j (c • x) = HAdic.squareParameter (k := ℂ) c • ψ j x :=
    fun j c x ↦ by simp [ψ, rootLeg_smul]
  have hT : ∀ z : ℤ, formalParameterHom (T ((D.d i : ℤ) * z)) =
      ((q d i ^ z : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) := formalParameterHom_T_mul hd i
  have hL : ∀ j x, twistedAdjoint h U (rootLeg D.a d 0 (E D.a d i)) (ψ j x) =
      ψ j (h.adjoint (E D.a d i) x) + ψ (j + 1) (h.adjoint (K D.a d α) x) :=
    fun j x ↦ h.twistedAdjoint_E_step U hU i y x j
  have hrel : (Finsupp.lsum (PowerSeries ℂ) fun j ↦ lsingle j ∘ₗ h.adjoint (E D.a d i) :
        Module.End (PowerSeries ℂ) (ℕ →₀ FormalQuantumGroup D.a d)) *
        Finsupp.lsum (PowerSeries ℂ) (fun j ↦ lsingle (j + 1) ∘ₗ h.adjoint (K D.a d α)) =
      ((q d i ^ (-2 : ℤ) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) •
        (Finsupp.lsum (PowerSeries ℂ) (fun j ↦ lsingle (j + 1) ∘ₗ h.adjoint (K D.a d α)) *
          Finsupp.lsum (PowerSeries ℂ) (fun j ↦ lsingle j ∘ₗ h.adjoint (E D.a d i))) := by
    have hKE : E D.a d i * K D.a d α = ((q d i ^ (-2 : ℤ) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) •
        (K D.a d α * E D.a d i) := by
      rw [hα, K_mul_E hd, form_single_self, q_eq_vParam_pow (hd i), ← vParam, smul_smul,
        ← Units.val_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add,
        show (D.d i : ℤ) * -2 + 2 * (D.d i : ℤ) = 0 by ring, zpow_zero, Units.val_one, one_smul]
    refine Finsupp.lhom_ext fun j x ↦ ?_
    simp only [Module.End.mul_apply, Finsupp.lsum_single, LinearMap.comp_apply,
      LinearMap.smul_apply, Finsupp.lsingle_apply, Finsupp.smul_single]
    rw [← Module.End.mul_apply, ← map_mul, hKE, map_smul, LinearMap.smul_apply, map_mul,
      Module.End.mul_apply]
  have e : t J = ψ 0 v := by
    simp [t, ψ, legTensor_pair, rootPlace_singleLeg_rootLeg, cartanPochhammer_zero, y, v]
  rw [e, dividedE, rootLeg_smul, map_smul, map_pow, map_pow, LinearMap.smul_apply,
    smul_pow_apply_eq_lsum hψ (fun _ ↦ h.adjoint (E D.a d i)) (h.adjoint (K D.a d α)) _ hL,
    add_comm (Finsupp.lsum (PowerSeries ℂ) fun j ↦ lsingle j ∘ₗ h.adjoint (E D.a d i)),
    invFactorial_smul_add_pow (i := i)
      (B := Module.End (PowerSeries ℂ) (ℕ →₀ FormalQuantumGroup D.a d)) hrel n,
    LinearMap.sum_apply, map_sum, Finset.smul_sum]
  refine (fun H : ∀ j : ℕ, _ ∧ _ ↦
    ⟨Submodule.sum_mem _ fun j _ ↦ (H j).1, Submodule.sum_mem _ fun j _ ↦ (H j).2⟩) fun j ↦ ?_
  rw [smul_mul_smul_comm]
  simp only [LinearMap.smul_apply, Module.End.mul_apply, Finsupp.smul_single, Nat.zero_add,
    (lsum_lsingle_pow_apply (fun _ ↦ h.adjoint (E D.a d i)) (h.adjoint (K D.a d α)) _ _ _).1,
    (lsum_lsingle_pow_apply (fun _ ↦ h.adjoint (E D.a d i)) (h.adjoint (K D.a d α)) _ _ _).2,
    Finsupp.liftAddHom_apply_single, hψ]
  rw [mul_comm (invFactorial d i j), ← hψ, mul_smul]
  set u := K D.a d α ^ j * dividedE D.a d i (n - j) with hu
  have eu : ψ j (invFactorial d i (n - j) • invFactorial d i j •
      (h.adjoint (K D.a d α) ^ j) ((h.adjoint (E D.a d i) ^ (n - j)) v)) =
      rootLeg D.a d (0 : Fin 2) (y * cartanPochhammer D d i σ 0 j) *
        rootLeg D.a d 1 (h.adjoint u v * dividedE D.a d i j) := by
    simp only [hu, ψ, AddMonoidHom.mk'_apply, dividedE, map_mul h.adjoint, map_pow h.adjoint,
      map_smul, LinearMap.smul_apply, Module.End.mul_apply, smul_mul_assoc, mul_smul_comm,
      smul_smul, mul_comm]
  rw [eu]
  have key := h.pair_cartanPochhammer_mem J (u := u)
    (mul_mem (pow_mem (K_mem_integralForm α) j) (dividedE_mem_integralForm i _)) i σ 0 j
    (G := dividedE D.a d i j)
    (by rw [h.integralSpan_evenMonomial_eq]; exact h.dividedE_mem_evenLattice i j)
    (by
      have := Submodule.mul_mem_mul (Submodule.mul_mem_mul (one_mem_evenNegativeHalf (D := D)
        (d := d) (w := w)) one_mem_evenCartanLattice)
        (h.qPochhammer_smul_dividedE_mem_positiveHalf i j)
      rwa [← h.evenDualLattice_eq_mul, one_mul, one_mul] at this)
  exact squareParameter_smul_mem_integralPart ⟨_, hT _⟩ key.1 key.2

omit h hU [DecidableEq I] in
/-- One more factor of the symbols met by the twisted action of `F i`. -/
theorem negativeSymbol_succ (i : I) (σ : ℤ) (j : ℕ) :
    formalParameterHom (T ((D.d i : ℤ) * (((j + 1 : ℕ) : ℤ) * (((j + 1 : ℕ) : ℤ) - 1)))) •
        cartanPochhammer D d i (-σ) (1 - ((j + 1 : ℕ) : ℤ)) (j + 1) =
      formalParameterHom (T (2 * D.d i * j : ℤ)) •
          formalParameterHom (T ((D.d i : ℤ) * (j * (j - 1)))) •
            cartanPochhammer D d i (-σ) (1 - j) j -
        (formalParameterHom (T ((D.d i : ℤ) * (j * (j - 1)))) •
            cartanPochhammer D d i (-σ) (1 - j) j) *
          K D.a d (2 • (σ • -single i (1 : ℤ))) := by
  rw [show (1 : ℤ) - ((j + 1 : ℕ) : ℤ) = -(j : ℤ) by push_cast; ring, cartanPochhammer_succ',
    show -(j : ℤ) + 1 = 1 - j by ring, smul_neg σ, ← neg_smul]
  simp only [mul_sub, mul_one, mul_smul_comm, smul_sub, smul_smul, smul_mul_assoc, ← map_mul,
    ← LaurentPolynomial.T_add]
  congr 4 <;> push_cast <;> ring

/-- The twisted action of `F i` moves along the family of pairs with `(F i K_i) ^ j` in the
second leg. -/
theorem twistedAdjoint_F_step (i : I) (y x : FormalQuantumGroup D.a d) (j : ℕ) :
    let P := fun m : ℕ ↦ formalParameterHom (T ((D.d i : ℤ) * (m * (m - 1)))) •
      cartanPochhammer D d i (-σ) (1 - m) m
    let G := F D.a d i * K D.a d (single i (1 : ℤ))
    twistedAdjoint h U (rootLeg D.a d 0 (F D.a d i))
        (rootLeg D.a d (0 : Fin 2) (y * P j) * rootLeg D.a d 1 (x * G ^ j)) =
      rootLeg D.a d (0 : Fin 2) (y * P j) * rootLeg D.a d 1
          (formalParameterHom (T (2 * D.d i * j : ℤ)) • h.adjoint (F D.a d i) x * G ^ j) +
        rootLeg D.a d (0 : Fin 2) (y * P (j + 1)) * rootLeg D.a d 1 (x * G ^ (j + 1)) := by
  intro P G
  simp only [P]
  have hG : G = F D.a d i * K D.a d (single i (1 : ℤ)) := rfl
  have hd := h.coe_scaling
  set α := single i (1 : ℤ) with hα
  set sF := (h.antipode (F D.a d i)).unop with hsF
  have hs : sF = -G := by
    rw [hsF, IsStandardData.antipode, antipodeHom_F, hG, hα, K_single_one]
  have hGK : ∀ j : ℕ, G ^ j * K D.a d α = formalParameterHom (T (2 * D.d i * j : ℤ)) •
      (K D.a d α * G ^ j) := fun j ↦ by
    have hc : G * K D.a d α = formalParameterHom (T (2 * D.d i : ℤ)) • (K D.a d α * G) := by
      rw [hG, ← mul_assoc (K D.a d α), hα, K_mul_F hd, form_single_self, smul_mul_assoc,
        smul_smul, formalParameterHom, LaurentPolynomial.eval₂_T, ← vParam, ← Units.val_mul,
        ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_smul]
    rw [pow_mul_eq_smul hc, ← map_pow, LaurentPolynomial.T_pow, mul_comm (j : ℤ)]
  rw [twistedAdjoint_F_pair h U hU, h.adjoint_F, ← K_single_one, ← hα, ← hsF,
    negativeSymbol_succ, hs]
  have e1 : F D.a d i * (x * G ^ j) * K D.a d α =
      formalParameterHom (T (2 * D.d i * j : ℤ)) •
        ((F D.a d i * x * K D.a d α + x * -G) * G ^ j + x * G ^ (j + 1)) := by
    rw [mul_assoc, mul_assoc x, hGK, mul_smul_comm, mul_smul_comm, pow_succ']
    congr 1
    noncomm_ring
  rw [e1, pow_succ]
  simp only [map_add, map_sub, map_neg, rootLeg_smul, mul_add, mul_neg, sub_mul, smul_mul_assoc,
    mul_smul_comm, mul_sub, mul_assoc, add_mul, neg_mul, smul_add, smul_neg]
  abel

/-- The twisted action of a divided power of `F i` on a pair of even monomials. -/
theorem twistedAdjoint_dividedF_mem (i : I) (n : ℕ) (J : Fin 2 → PBWIndex w) :
    let t := fun K : Fin 2 → PBWIndex w ↦
      legTensor D.a d 2 (rootLeg D.a d 0 ∘ evenMonomial D d w ∘ K)
    twistedAdjoint h U (rootLeg D.a d 0 (dividedF D.a d i n)) (t J) ∈ parameterSpan t ∧
      (∏ l, pbwScaleRoot D (J l)) •
          twistedAdjoint h U (rootLeg D.a d 0 (dividedF D.a d i n)) (t J) ∈
        dilatation t (fun K ↦ ∏ l, pbwScaleRoot D (K l)) := by
  intro t
  have hd := h.coe_scaling
  set y := evenMonomial D d w (J 0)
  set v := evenMonomial D d w (J 1)
  set α := single i (1 : ℤ) with hα
  set G := F D.a d i * K D.a d α with hG
  -- the symbols, times their powers of `v`
  set P : ℕ → FormalQuantumGroup D.a d := fun j ↦
    formalParameterHom (T ((D.d i : ℤ) * (j * (j - 1)))) •
      cartanPochhammer D d i (-σ) (1 - j) j with hP
  let ψ : ℕ → FormalQuantumGroup D.a d →+ RootPower D.a d 2 := fun j ↦
    AddMonoidHom.mk' (fun x ↦ rootLeg D.a d (0 : Fin 2) (y * P j) *
      rootLeg D.a d 1 (x * G ^ j)) fun x x' ↦ by rw [add_mul, map_add, mul_add]
  have hψ : ∀ j (c : PowerSeries ℂ) x, ψ j (c • x) = HAdic.squareParameter (k := ℂ) c • ψ j x :=
    fun j c x ↦ by simp [ψ, rootLeg_smul]
  have hT : ∀ z : ℤ, formalParameterHom (T ((D.d i : ℤ) * z)) =
      ((q d i ^ z : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) := formalParameterHom_T_mul hd i
  have hL : ∀ j x, twistedAdjoint h U (rootLeg D.a d 0 (F D.a d i)) (ψ j x) =
      ψ j (formalParameterHom (T (2 * D.d i * j : ℤ)) • h.adjoint (F D.a d i) x) +
        ψ (j + 1) x := fun j x ↦ h.twistedAdjoint_F_step U hU i y x j
  have hrel : (Finsupp.lsum (PowerSeries ℂ) fun j ↦ lsingle (j + 1) ∘ₗ LinearMap.id :
        Module.End (PowerSeries ℂ) (ℕ →₀ FormalQuantumGroup D.a d)) *
        Finsupp.lsum (PowerSeries ℂ) (fun j : ℕ ↦ lsingle j ∘ₗ
          (formalParameterHom (T (2 * D.d i * j : ℤ)) • h.adjoint (F D.a d i))) =
      ((q d i ^ (-2 : ℤ) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) •
        (Finsupp.lsum (PowerSeries ℂ) (fun j : ℕ ↦ lsingle j ∘ₗ
            (formalParameterHom (T (2 * D.d i * j : ℤ)) • h.adjoint (F D.a d i))) *
          Finsupp.lsum (PowerSeries ℂ) (fun j ↦ lsingle (j + 1) ∘ₗ LinearMap.id)) := by
    refine Finsupp.lhom_ext fun j x ↦ ?_
    simp only [Module.End.mul_apply, Finsupp.lsum_single, LinearMap.comp_apply,
      LinearMap.smul_apply, Finsupp.lsingle_apply, Finsupp.smul_single, LinearMap.id_apply,
      smul_smul, ← hT, ← map_mul, ← LaurentPolynomial.T_add]
    congr 5
    push_cast
    ring
  have e : t J = ψ 0 v := by
    simp [t, ψ, hP, legTensor_pair, rootPlace_singleLeg_rootLeg, cartanPochhammer_zero, y, v]
  rw [e, dividedF, rootLeg_smul, map_smul, map_pow, map_pow, LinearMap.smul_apply,
    smul_pow_apply_eq_lsum hψ
      (fun j : ℕ ↦ formalParameterHom (T (2 * D.d i * j : ℤ)) • h.adjoint (F D.a d i))
      LinearMap.id _ (fun j x ↦ hL j x),
    invFactorial_smul_add_pow (i := i)
      (B := Module.End (PowerSeries ℂ) (ℕ →₀ FormalQuantumGroup D.a d)) hrel n,
    LinearMap.sum_apply, map_sum, Finset.smul_sum]
  refine (fun H : ∀ j : ℕ, _ ∧ _ ↦
    ⟨Submodule.sum_mem _ fun j _ ↦ (H j).1, Submodule.sum_mem _ fun j _ ↦ (H j).2⟩) fun j ↦ ?_
  rw [smul_mul_smul_comm]
  simp only [LinearMap.smul_apply, Module.End.mul_apply, Finsupp.smul_single, Nat.zero_add,
    (lsum_lsingle_pow_apply
      (fun j : ℕ ↦ formalParameterHom (T (2 * D.d i * j : ℤ)) • h.adjoint (F D.a d i))
      LinearMap.id _ _ _).1,
    (lsum_lsingle_pow_apply
      (fun j : ℕ ↦ formalParameterHom (T (2 * D.d i * j : ℤ)) • h.adjoint (F D.a d i))
      LinearMap.id _ _ _).2,
    Finsupp.liftAddHom_apply_single, hψ]
  set m := n - j
  set e₂ := -2 * (m.choose 2 : ℤ)
  have eG : invFactorial d i m • G ^ m = formalParameterHom (T ((D.d i : ℤ) * e₂)) •
      (dividedF D.a d i m * K D.a d ((m : ℤ) • α)) := by
    rw [hG, hα, invFactorial_smul_F_mul_K_pow hd, hT]
  have eu : ψ m ((invFactorial d i j * invFactorial d i m) •
        ((formalParameterHom (T (2 * D.d i * m : ℤ)) • h.adjoint (F D.a d i)) ^ j)
          ((LinearMap.id (R := PowerSeries ℂ) ^ m) v)) =
      HAdic.squareParameter (k := ℂ) (formalParameterHom (T (2 * D.d i * m : ℤ) ^ j *
          T ((D.d i : ℤ) * e₂) * T ((D.d i : ℤ) * (m * (m - 1))))) •
        (rootLeg D.a d (0 : Fin 2) (y * cartanPochhammer D d i (-σ) (1 - m) m) *
          rootLeg D.a d 1 (h.adjoint (dividedF D.a d i j) v *
            (dividedF D.a d i m * K D.a d ((m : ℤ) • α)))) := by
    rw [← Module.End.one_eq_id, one_pow, Module.End.one_apply, smul_pow, LinearMap.smul_apply,
      ← map_pow, smul_smul]
    simp only [ψ, AddMonoidHom.mk'_apply]
    rw [show (invFactorial d i j * invFactorial d i m *
          formalParameterHom (T (2 * D.d i * m : ℤ) ^ j)) • (h.adjoint (F D.a d i) ^ j) v * G ^ m =
        formalParameterHom (T (2 * D.d i * m : ℤ) ^ j) • ((invFactorial d i j •
          (h.adjoint (F D.a d i) ^ j) v) * (invFactorial d i m • G ^ m)) by
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1; ring, eG]
    simp only [hP, dividedF, map_smul, map_pow, LinearMap.smul_apply, mul_smul_comm,
      smul_mul_assoc, rootLeg_smul, smul_smul, map_mul]
    congr 1
    ring
  rw [← hψ, eu, smul_smul (HAdic.squareParameter (k := ℂ) _), ← map_mul]
  have key := h.pair_cartanPochhammer_mem J (dividedF_mem_integralForm i j) i (-σ) (1 - m) m
    (G := dividedF D.a d i m * K D.a d ((m : ℤ) • α))
    (by rw [h.integralSpan_evenMonomial_eq]; exact h.dividedF_mul_K_mem_evenLattice i m)
    (by
      have := Submodule.mul_mem_mul (Submodule.mul_mem_mul
        (h.qPochhammer_smul_dividedF_mul_K_mem_evenNegativeHalf i m) one_mem_evenCartanLattice)
        (one_mem_positiveHalf (D := D) (d := d) (w := w))
      rwa [← h.evenDualLattice_eq_mul, mul_one, mul_one] at this)
  exact squareParameter_smul_mem_integralPart
    (mul_mem ⟨_, hT _⟩ ⟨_, rfl⟩) key.1 key.2

/-- The twisted action of the integral form preserves the integral part of pairs. -/
theorem twistedAdjoint_mem_integralPart {u : FormalQuantumGroup D.a d}
    (hu : u ∈ integralForm D.a d) {x : RootPower D.a d 2}
    (hx : x ∈ integralPart (fun K : Fin 2 → PBWIndex w ↦
        legTensor D.a d 2 (rootLeg D.a d 0 ∘ evenMonomial D d w ∘ K))
      (fun K ↦ ∏ l, pbwScaleRoot D (K l))) :
    twistedAdjoint h U (rootLeg D.a d 0 u) x ∈ integralPart (fun K : Fin 2 → PBWIndex w ↦
        legTensor D.a d 2 (rootLeg D.a d 0 ∘ evenMonomial D d w ∘ K))
      (fun K ↦ ∏ l, pbwScaleRoot D (K l)) := by
  set t := fun K : Fin 2 → PBWIndex w ↦
    legTensor D.a d 2 (rootLeg D.a d 0 ∘ evenMonomial D d w ∘ K) with ht
  set r := fun K : Fin 2 → PBWIndex w ↦ ∏ l, pbwScaleRoot D (K l)
  let S : Subring (Module.End (PowerSeries ℂ) (RootPower D.a d 2)) :=
    { carrier := {f | ∀ y ∈ integralPart t r, f y ∈ integralPart t r}
      mul_mem' := fun hf hg y hy => hf _ (hg y hy)
      one_mem' := fun y hy => hy
      add_mem' := fun hf hg y hy => add_mem (hf y hy) (hg y hy)
      zero_mem' := fun y _ => zero_mem _
      neg_mem' := fun hf y hy => neg_mem (hf y hy) }
  refine map_mem_of_mem_integralForm
    ((twistedAdjoint h U).toRingHom.comp (rootLeg D.a d (0 : Fin 1)).toRingHom) S
    (fun i m y hy => map_mem_integralPart _
      (fun J ↦ (h.twistedAdjoint_dividedE_mem U hU i m J).1)
      (fun J ↦ (h.twistedAdjoint_dividedE_mem U hU i m J).2) hy)
    (fun i m y hy => map_mem_integralPart _
      (fun J ↦ (h.twistedAdjoint_dividedF_mem U hU i m J).1)
      (fun J ↦ (h.twistedAdjoint_dividedF_mem U hU i m J).2) hy)
    (fun γ y hy => ?_) (fun z y hy => ?_) hu x hx
  · change twistedAdjoint h U (rootLeg D.a d 0 (K D.a d γ)) y ∈ _
    rcases isEmpty_or_nonempty I with hI | ⟨⟨i⟩⟩
    · rwa [Subsingleton.elim γ 0, K_zero_eq_one, map_one, map_one, Module.End.one_apply]
    have h1 : (1 : FormalQuantumGroup D.a d) ∈ evenDualLattice D d w :=
      h.evenCartanLattice_le_evenDualLattice one_mem_evenCartanLattice
    have key := fun J ↦ h.pair_cartanPochhammer_mem J (K_mem_integralForm γ) i 0 0 0 (G := 1)
      (scaledSpan_le_integralSpan _ h1) (by simpa [qPochhammer] using h1)
    have e : ∀ J, twistedAdjoint h U (rootLeg D.a d 0 (K D.a d γ)) (t J) =
        rootLeg D.a d 0 (evenMonomial D d w (J 0) * cartanPochhammer D d i 0 0 0) *
          rootLeg D.a d 1 (h.adjoint (K D.a d γ) (evenMonomial D d w (J 1)) * 1) := fun J ↦ by
      rw [show t J = rootLeg D.a d 0 (evenMonomial D d w (J 0)) *
          rootLeg D.a d 1 (evenMonomial D d w (J 1)) by
        simp [ht, legTensor_pair, rootPlace_singleLeg_rootLeg], twistedAdjoint_K_pair h U hU,
        cartanPochhammer_zero, mul_one, mul_one]
    exact map_mem_integralPart _ (fun J ↦ e J ▸ (key J).1) (fun J ↦ e J ▸ (key J).2) hy
  · change twistedAdjoint h U (rootLeg D.a d 0 (_ • 1)) y ∈ _
    rw [rootLeg_smul, map_smul, map_one, map_one]
    obtain ⟨g, hg⟩ := vParam_zpow_mem z
    rw [← hg]
    exact parameterHom_smul_mem_integralPart g hy

omit hU in
/-- An element with weights in the legs in the span of weight tensors is in the span of those of
its weights. -/
theorem mem_span_of_isLegWeight {R : Subring (PowerSeries ℂ)} {ι : Type*}
    {t : ι → RootPower D.a d 2} {ν : ι → Fin 2 → I →₀ ℤ}
    (ht : ∀ p l, IsLegWeight D d l (ν p l) (t p)) {g : Fin 2 → I →₀ ℤ} {x : RootPower D.a d 2}
    (hx : x ∈ Submodule.span R (Set.range t)) (hg : ∀ l, IsLegWeight D d l (g l) x) :
    x ∈ Submodule.span R (Set.range fun p : {p // ν p = g} ↦ t p.1) := by
  classical
  obtain ⟨f, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx
  have key : (f.sum fun p c ↦ c • t p) = ∑ p ∈ f.support with ν p = g, f p • t p := by
    refine sub_eq_zero.1 (rootPower_eq_zero _ fun N ↦ ?_)
    obtain ⟨y, hy⟩ := exists_sum_filter_weight_eq_smul h.isFiniteType id
      (fun o ↦ Option.elim o g ν) g (Finset.insertNone f.support)
      (fun o ↦ Option.elim o (f.sum fun p c ↦ c • t p) fun p ↦ -(f p • t p))
      (fun o _ l ↦ by
        rcases o with _ | p
        · exact hg l
        · intro j
          have := (ht p l).smul (f p : PowerSeries ℂ) j
          simp only [Option.elim_some, mul_neg, neg_mul, smul_neg, Subring.smul_def,
            Function.id_def] at this ⊢
          rw [← this]
          abel) N
      ⟨0, by
        rw [Finset.sum_insertNone, smul_zero]
        simp [Finsupp.sum, Finset.sum_neg_distrib]⟩
    refine ⟨y, ?_⟩
    rw [← hy, show (Finset.insertNone f.support).filter (fun o ↦ Option.elim o g ν = g) =
        Finset.insertNone (f.support.filter fun p ↦ ν p = g) by
      ext (_ | p) <;> simp, Finset.sum_insertNone]
    simp [sub_eq_add_neg, Finset.sum_neg_distrib]
  rw [key]
  exact Submodule.sum_mem _ fun p hp ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨p, (Finset.mem_filter.1 hp).2⟩, rfl⟩)

/-- The commutator of `1 ⊗ ad u` with the unit lies in the integral part of the pairs of weights
`0` and that of `u`. -/
theorem sandwichLeg_mul_inv_mem
    (hU₀ : ∀ i, Commute (U : RootPower D.a d 2) (rootLeg D.a d 0 (H D.a d i)))
    {u : FormalQuantumGroup D.a d} (hu : u ∈ integralForm D.a d) {β : I →₀ ℤ}
    (hβ : IsRootWeight D d β (rootLeg D.a d 0 u)) :
    sandwichLeg h (1 : Fin 2) (h.rootComul (rootLeg D.a d 0 u)) U * (↑U⁻¹ : RootPower D.a d 2) ∈
      weightTensorCore (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) ![0, β] := by
  set t := fun K : Fin 2 → PBWIndex w ↦
    legTensor D.a d 2 (rootLeg D.a d 0 ∘ evenMonomial D d w ∘ K) with ht
  set r := fun K : Fin 2 → PBWIndex w ↦ ∏ l, pbwScaleRoot D (K l)
  have h1 : (1 : RootPower D.a d 2) ∈ integralPart t r := by
    have e : t 0 = 1 := by
      simp [ht, legTensor_pair, show (0 : PBWIndex w) = (0, 0, 0) from rfl, evenMonomial_zero]
    have er : r 0 = 1 := by simp [r, pbwScaleRoot, qFactorialRoot]
    exact ⟨by have := smul_mem_dilatation t r 0; rwa [e, er, one_smul] at this,
      e ▸ Submodule.subset_span ⟨0, rfl⟩⟩
  have hmem := h.twistedAdjoint_mem_integralPart U hU hu h1
  rw [twistedAdjoint_apply, one_mul] at hmem
  set ρ := (sandwichLeg h (1 : Fin 2)).comp h.rootComul with hρ
  set x := ρ (rootLeg D.a d 0 u) U * (↑U⁻¹ : RootPower D.a d 2)
  have hpair : ∀ (W : RootPower D.a d 2) (a : FormalQuantumGroup D.a d) (z : RootPower D.a d 2),
      sandwichLeg h (1 : Fin 2) W (rootLeg D.a d 0 a * z) =
          rootLeg D.a d 0 a * sandwichLeg h (1 : Fin 2) W z ∧
        sandwichLeg h (1 : Fin 2) W (z * rootLeg D.a d 0 a) =
          sandwichLeg h (1 : Fin 2) W z * rootLeg D.a d 0 a := fun W a z ↦ by
    have hc : ∀ p : RootPower D.a d 1,
        Commute (rootPlace D.a d (singleLeg (1 : Fin 2)) p) (rootLeg D.a d 0 a) := fun p ↦ by
      rw [← rootPlace_singleLeg_rootLeg (0 : Fin 2) a]
      exact commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide) _ _
    constructor
    · refine LinearMap.congr_fun (linearMap_ext_pair
        (F := (sandwichLeg h (1 : Fin 2)).toLinearMap.flip (rootLeg D.a d 0 a * z))
        (G := LinearMap.mulLeft (PowerSeries ℂ) (rootLeg D.a d 0 a) ∘ₗ
          (sandwichLeg h (1 : Fin 2)).toLinearMap.flip z) fun p q ↦ ?_) W
      simp only [LinearMap.flip_apply, AlgHom.toLinearMap_apply, LinearMap.comp_apply,
        LinearMap.mulLeft_apply, sandwichLeg_pair]
      rw [← mul_assoc (rootPlace _ _ _ p), ← mul_assoc (rootPlace _ _ _ p), (hc p).eq]
      simp only [mul_assoc]
    · refine LinearMap.congr_fun (linearMap_ext_pair
        (F := (sandwichLeg h (1 : Fin 2)).toLinearMap.flip (z * rootLeg D.a d 0 a))
        (G := LinearMap.mulRight (PowerSeries ℂ) (rootLeg D.a d 0 a) ∘ₗ
          (sandwichLeg h (1 : Fin 2)).toLinearMap.flip z) fun p q ↦ ?_) W
      simp only [LinearMap.flip_apply, AlgHom.toLinearMap_apply, LinearMap.comp_apply,
        LinearMap.mulRight_apply, sandwichLeg_pair, mul_assoc, (hc _).eq]
  have hH : ∀ (j : I) (z : RootPower D.a d 2), ρ (rootLeg D.a d 0 (H D.a d j)) z =
      rootLeg D.a d 1 (H D.a d j) * z - z * rootLeg D.a d 1 (H D.a d j) := fun j z ↦ by
    refine LinearMap.congr_fun (linearMap_ext_pair (F := ρ (rootLeg D.a d 0 (H D.a d j)))
      (G := LinearMap.mulLeft (PowerSeries ℂ) (rootLeg D.a d 1 (H D.a d j)) -
        LinearMap.mulRight (PowerSeries ℂ) (rootLeg D.a d 1 (H D.a d j))) fun p q ↦ ?_) z
    simp only [hρ, AlgHom.comp_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply]
    refine (sandwichLeg_one_pair h _ p q).trans ?_
    rw [sandwichLeg_rootComul_H, map_sub, map_mul, map_mul, rootPlace_singleLeg_rootLeg, mul_sub,
      ← mul_assoc, ← mul_assoc (rootLeg D.a d (1 : Fin 2) _)]
    rw [← rootPlace_singleLeg_rootLeg (D := D) (d := d) (1 : Fin 2) (H D.a d j),
      (commute_rootPlace (a := D.a) (d := d)
        (show singleLeg (0 : Fin 2) 0 ≠ singleLeg 1 0 by decide) p
        (rootLeg D.a d 0 (H D.a d j))).eq]
    simp only [mul_assoc]
  have hU₁ : ∀ j, Commute (U : RootPower D.a d 2) (rootLeg D.a d 1 (H D.a d j)) := fun j ↦ by
    have e := hU 0 (H D.a d j) (isRootWeight_rootLeg_H j)
    rw [smul_zero, smul_zero, K_zero_eq_one, map_one, one_mul] at e
    exact (Units.mul_inv_eq_iff_eq_mul U).1 e
  have hwt : ∀ (J : Fin 2 → PBWIndex w) (l : Fin 2),
      IsLegWeight D d l ((pbwWeight D ∘ J) l) (t J) := fun J ↦ Fin.forall_fin_two.2 <| by
    simp only [ht, legTensor_pair, Function.comp_apply]
    refine ⟨(isRootWeight_evenMonomial h (J 0)).isLegWeight_pair _,
      zero_add (pbwWeight D (J 1)) ▸ IsLegWeight.mul (IsLegWeight.of_commute fun j ↦ ?_)
        (IsLegWeight.rootPlace_singleLeg (isRootWeight_evenMonomial h (J 1)))⟩
    rw [← rootPlace_singleLeg_rootLeg (1 : Fin 2)]
    exact commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide) _ _
  have hg : ∀ l, IsLegWeight D d l (![0, β] l) x := Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · exact ⟨mem_span_of_isLegWeight h (R := rootCyclotomicRing) (t := fun J ↦ r J • t J)
        (ν := fun J ↦ pbwWeight D ∘ J) (fun J l ↦ (hwt J l).smul _) hmem.1 hg,
      mem_span_of_isLegWeight h (R := parameterHom.range) (t := t)
        (ν := fun J ↦ pbwWeight D ∘ J) hwt hmem.2 hg⟩
  · refine IsLegWeight.of_commute fun j ↦ ?_
    simp only [x, hρ, AlgHom.comp_apply, Commute, SemiconjBy]
    rw [← mul_assoc, ← (hpair _ _ _).1, ← (hU₀ j).eq, (hpair _ _ _).2, mul_assoc, mul_assoc,
      ((hU₀ j).units_inv_left).eq]
  · intro j
    have e := LinearMap.congr_fun (congrArg ρ (hβ j)) (U : RootPower D.a d 2)
    rw [map_sub, map_mul, map_mul, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      hH, hH, (hU₁ j).eq, sub_self, map_zero, sub_zero, Int.cast_smul_eq_zsmul, map_zsmul,
      LinearMap.smul_apply] at e
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, x]
    rw [mul_assoc (ρ _ _), ((hU₁ j).units_inv_left).eq, ← mul_assoc, ← mul_assoc, ← sub_mul, e,
      Int.cast_smul_eq_zsmul, smul_mul_assoc]

omit hU

/-- `D²` moves an element of weight `γ` in the second leg at the cost of `K (2 γ)` in the first,
and commutes with the `H i` there. -/
theorem cartanUnit_sq_hypotheses :
    let Q := cartanUnit D d ^ 2
    (∀ (γ : I →₀ ℤ) (v : FormalQuantumGroup D.a d), IsRootWeight D d γ (rootLeg D.a d 0 v) →
      (Q : RootPower D.a d 2) * rootLeg D.a d 1 v * (↑Q⁻¹ : RootPower D.a d 2) =
        rootLeg D.a d 0 (K D.a d (2 • ((1 : ℤ) • γ))) * rootLeg D.a d 1 v) ∧
      ∀ i, Commute (Q : RootPower D.a d 2) (rootLeg D.a d 0 (H D.a d i)) := by
  have hone : IsRootWeight D d 0 (rootLeg D.a d 0 (1 : FormalQuantumGroup D.a d)) := by
    simpa [K_zero_eq_one] using isRootWeight_rootLeg_K (D := D) (d := d) 0
  refine ⟨fun γ v hv ↦ ?_, fun i ↦ ?_⟩
  · simpa [rootPlace_singleLeg_rootLeg, two_nsmul, K_zero_eq_one] using
      h.cartanUnit_sq_conj_pair hone hv
  · refine (Units.mul_inv_eq_iff_eq_mul (cartanUnit D d ^ 2)).1 ?_
    simpa [rootPlace_singleLeg_rootLeg, K_zero_eq_one] using
      h.cartanUnit_sq_conj_pair (isRootWeight_rootLeg_H i) hone

/-- The commutators of `1 ⊗ ad u` with `D²`. -/
theorem sandwichLeg_cartanUnit_sq_mem {u : FormalQuantumGroup D.a d}
    (hu : u ∈ integralForm D.a d) {β : I →₀ ℤ} (hβ : IsRootWeight D d β (rootLeg D.a d 0 u)) :
    let Q := cartanUnit D d ^ 2
    sandwichLeg h (1 : Fin 2) (h.rootComul (rootLeg D.a d 0 u)) Q * (↑Q⁻¹ : RootPower D.a d 2) ∈
      weightTensorCore (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) ![0, β] :=
  h.sandwichLeg_mul_inv_mem _ (σ := 1) h.cartanUnit_sq_hypotheses.1 h.cartanUnit_sq_hypotheses.2
    hu hβ

/-- The commutators of `1 ⊗ ad u` with `D⁻²`. -/
theorem sandwichLeg_cartanUnit_sq_inv_mem {u : FormalQuantumGroup D.a d}
    (hu : u ∈ integralForm D.a d) {β : I →₀ ℤ} (hβ : IsRootWeight D d β (rootLeg D.a d 0 u)) :
    let Q := cartanUnit D d ^ 2
    sandwichLeg h (1 : Fin 2) (h.rootComul (rootLeg D.a d 0 u)) (↑Q⁻¹ : RootPower D.a d 2) * Q ∈
      weightTensorCore (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) ![0, β] := by
  intro Q
  obtain ⟨hQ, hQ₀⟩ := h.cartanUnit_sq_hypotheses
  have hmem := h.sandwichLeg_mul_inv_mem Q⁻¹ (σ := -1) (fun γ v hv ↦ ?_)
    (fun i ↦ (hQ₀ i).units_inv_left) hu hβ
  · rwa [inv_inv] at hmem
  have e := (Units.mul_inv_eq_iff_eq_mul Q).1 (hQ γ v hv)
  rw [inv_inv, mul_assoc, Units.inv_mul_eq_iff_eq_mul, ← mul_assoc]
  refine Eq.symm ?_
  have hKK : rootLeg D.a d (0 : Fin 2) (K D.a d (2 • ((-1 : ℤ) • γ))) *
      rootLeg D.a d 0 (K D.a d (2 • ((1 : ℤ) • γ))) = 1 := by
    rw [← map_mul, K_mul_K, show 2 • ((-1 : ℤ) • γ) + 2 • ((1 : ℤ) • γ) = 0 by module,
      K_zero_eq_one, map_one]
  have hK : ∀ θ : I →₀ ℤ, Commute (Q : RootPower D.a d 2)
      (rootLeg D.a d (0 : Fin 2) (K D.a d θ)) := fun θ ↦ by
    have e' := h.cartanUnit_sq_conj_pair (isRootWeight_rootLeg_K θ)
      (isRootWeight_rootLeg_K (D := D) (d := d) 0)
    simp only [rootPlace_singleLeg_rootLeg, add_zero, K_zero_eq_one, mul_one, map_one] at e'
    exact (Units.mul_inv_eq_iff_eq_mul Q).1 e'
  rw [(hK _).eq, mul_assoc, e, ← mul_assoc, ← mul_assoc, hKK, one_mul]

end IsStandardData

end Canon.FormalQuantumGroup

end
