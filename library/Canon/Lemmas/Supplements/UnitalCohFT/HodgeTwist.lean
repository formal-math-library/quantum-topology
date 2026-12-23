/-
Homogeneous cohomological field theories with the Chern classes of the Hodge bundle.
-/
import Canon.AlgebraicGeometry.Moduli.UnitalCohFT
import Canon.Lemmas.FurtherTheory.UnitalCohFT.HomogeneityWeights
import Canon.Lemmas.GromovWitten.Mumford.HodgeFamily
import Canon.Lemmas.Supplements.UnitalCohFT.PushForward
import Mathlib.LinearAlgebra.Trace

/-!
# Homogeneous theories with Hodge classes

A commutative Frobenius algebra `A` with trace `ε` and Euler element `χ`, and an element `c` of `A`,
give the cohomological field theory

  `Ω_{g,n}(v) = ∑_j ε(χ^{g-j} c^j v₁ ⋯ v_n) λ_j`,

where the `λ_j` are the Chern classes of the Hodge bundle.  For the cohomology of the projective
line and `c = -1` it counts constant maps.  The classes are pulled back from the spaces with fewer
points, so the Euler field acts by its operator alone, and the theory is homogeneous of weight `δ`
exactly when that operator is a derivation, the trace has weight `δ`, and `c` has weight `δ - 1`.

## Main definitions

* `Supplements.hodgeTwist`: the theory.

## Main results

* `Supplements.isHomogeneous_hodgeTwist_iff`: its weights.
-/

open AlgebraicTopology ModuliIntersectionData GromovWitten Finset

noncomputable section

namespace Supplements

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- The pairing `(a, b) ↦ ε(ab)` of an algebra with a functional. -/
abbrev algebraPairing (ε : A →ₗ[ℂ] ℂ) : LinearMap.BilinForm ℂ A := (LinearMap.mul ℂ A).compr₂ ε

section Algebra

variable {ε : A →ₗ[ℂ] ℂ} (hε : (algebraPairing ε).Nondegenerate)

/-- Two values contracted with a basis and its dual basis. -/
theorem sum_mul_apply_dualBasis {r : ℕ} (b : Module.Basis (Fin r) ℂ A) (x y : A) :
    ∑ i, ε (x * b i) * ε (y * (algebraPairing ε).dualBasis hε b i) = ε (x * y) := by
  conv_rhs => rw [mul_comm, ← ((algebraPairing ε).dualBasis hε b).sum_repr x, Finset.mul_sum,
    map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, map_smul, LinearMap.BilinForm.dualBasis_repr_apply]
  rfl

variable {χ : A} (hχ : ∀ x, ε (χ * x) = LinearMap.trace ℂ A (LinearMap.mulLeft ℂ x))
include hχ

/-- **The Euler element** `χ`, for which `ε(χ x)` is the trace of multiplication by `x`, is a basis
contracted with its dual basis. -/
theorem sum_mul_dualBasis_eq {r : ℕ} (b : Module.Basis (Fin r) ℂ A) :
    ∑ i, b i * (algebraPairing ε).dualBasis hε b i = χ := by
  refine sub_eq_zero.1 (hε.1 _ fun x => ?_)
  show ε ((_ - χ) * x) = 0
  rw [sub_mul, map_sub, hχ, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, Finset.sum_mul,
    map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ => sub_eq_zero.2 ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply]
  have hd (y : A) :
      b.repr y i = algebraPairing ε ((algebraPairing ε).dualBasis hε b i) y := by
    conv_rhs => rw [← b.sum_repr y]
    simp only [map_sum, map_smul, LinearMap.BilinForm.apply_dualBasis_left, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hd]
  show ε _ = ε (_ * (x * b i))
  exact congrArg ε (by ring)

end Algebra

/-! ### Derivations of a Frobenius algebra -/

/-- A derivation of a product, factor by factor. -/
theorem sum_prod_update (D : Derivation ℂ A A) {n : ℕ} (v : Fin n → A) :
    ∑ i, ∏ j, Function.update v i (D (v i)) j = D (∏ i, v i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h (i : Fin n) (x : A) (j : Fin n) : Function.update v i.succ x j.succ =
        Function.update (fun k => v k.succ) i x j := by
      simp [Function.update_apply]
    simp only [Fin.sum_univ_succ, Fin.prod_univ_succ, Function.update_self, ne_eq, Fin.succ_ne_zero,
      not_false_eq_true, Function.update_of_ne, (Fin.succ_ne_zero _).symm, h, ← Finset.mul_sum,
      D.leibniz, smul_eq_mul, ih (fun k => v k.succ)]
    ring

/-- A power of an element of weight `t` under a derivation has weight `n t`. -/
theorem derivation_pow {D : Derivation ℂ A A} {x : A} {t : ℂ} (h : D x = t • x) (n : ℕ) :
    D (x ^ n) = ((n : ℂ) * t) • x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, D.leibniz, ih, h, smul_eq_mul, smul_eq_mul, mul_smul_comm, mul_smul_comm,
      mul_comm x, ← add_smul, Nat.cast_succ]
    congr 1
    ring

/-- **The Euler element has the weight of the trace** under a derivation. -/
theorem derivation_eulerElement {ε : A →ₗ[ℂ] ℂ} {χ : A}
    (hε : (algebraPairing ε).Nondegenerate)
    (hχ : ∀ x, ε (χ * x) = LinearMap.trace ℂ A (LinearMap.mulLeft ℂ x)) {D : Derivation ℂ A A}
    {δ : ℂ} (hD : ∀ x, ε (D x) = δ * ε x) : D χ = δ • χ := by
  refine sub_eq_zero.1 (hε.1 _ fun x => ?_)
  have h1 : LinearMap.mulLeft ℂ (D x) =
      (D : A →ₗ[ℂ] A) * LinearMap.mulLeft ℂ x - LinearMap.mulLeft ℂ x * (D : A →ₗ[ℂ] A) := by
    ext y
    simp [D.leibniz]
    ring
  have h2 := hD (χ * x)
  rw [D.leibniz, map_add, smul_eq_mul, smul_eq_mul, hχ, h1, map_sub, LinearMap.trace_mul_comm,
    sub_self, zero_add] at h2
  show ε ((D χ - δ • χ) * x) = 0
  rw [sub_mul, map_sub, smul_mul_assoc, map_smul, mul_comm, h2, smul_eq_mul, sub_self]

/-! ### The classes -/

variable {M : ModuliIntersectionData.{1}} {lam : ∀ g n, ℕ → evenRing (M.space g n)}
  {ε : A →ₗ[ℂ] ℂ} {χ : A}

variable (ε χ lam) in
/-- The classes `Ω_{g,n}(v) = ∑_j ε(χ^{g-j} c^j v₁ ⋯ v_n) λ_j`. -/
def hodgeTwistClass (c : A) (g n : ℕ) :
    MultilinearMap ℂ (fun _ : Fin n => A) (ComplexCohomology (M.space g n)) :=
  ∑ p ∈ antidiagonal g, ((ε.comp (LinearMap.mulLeft ℂ (χ ^ p.1 * c ^ p.2))).smulRight
    (lam g n p.2 : ComplexCohomology (M.space g n))).compMultilinearMap
      (MultilinearMap.mkPiAlgebra ℂ (Fin n) A)

/-- The classes on given vectors. -/
theorem hodgeTwistClass_apply (c : A) (g n : ℕ) (v : Fin n → A) :
    hodgeTwistClass lam ε χ c g n v = ∑ p ∈ antidiagonal g,
      ε (χ ^ p.1 * c ^ p.2 * ∏ i, v i) • (lam g n p.2 : ComplexCohomology (M.space g n)) := by
  simp [hodgeTwistClass, mul_assoc]

/-- A sum over the ways to split `g₁ + g₂` into three parts is one over the ways to split both
numbers, if the terms vanish whose last two parts are too large. -/
theorem sum_antidiagonal_antidiagonal {β : Type*} [AddCommMonoid β]
    (f : ℕ → ℕ → ℕ → β) {g₁ g₂ : ℕ} (hf : ∀ a p q, g₁ < p ∨ g₂ < q → f a p q = 0) :
    ∑ s ∈ antidiagonal (g₁ + g₂), ∑ t ∈ antidiagonal s.2, f s.1 t.1 t.2 =
      ∑ s ∈ antidiagonal g₁, ∑ t ∈ antidiagonal g₂, f (s.1 + t.1) s.2 t.2 := by
  rw [Finset.sum_sigma', ← Finset.sum_product']
  refine (Finset.sum_of_injOn (fun x : (ℕ × ℕ) × (ℕ × ℕ) =>
    (⟨(x.1.1 + x.2.1, x.1.2 + x.2.2), (x.1.2, x.2.2)⟩ : Σ _ : ℕ × ℕ, ℕ × ℕ)) ?_
    ?_ ?_ fun _ _ => rfl).symm
  · rintro ⟨⟨a, p⟩, ⟨b, q⟩⟩ hx ⟨⟨a', p'⟩, ⟨b', q'⟩⟩ hy h
    simp only [coe_product, Set.mem_prod, mem_coe, HasAntidiagonal.mem_antidiagonal] at hx hy
    simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at h ⊢
    omega
  · rintro ⟨⟨a, p⟩, ⟨b, q⟩⟩ hx
    simp only [coe_product, Set.mem_prod, mem_coe, HasAntidiagonal.mem_antidiagonal] at hx
    simp only [mem_coe, mem_sigma, HasAntidiagonal.mem_antidiagonal, and_true]
    omega
  · rintro ⟨⟨a, b⟩, ⟨p, q⟩⟩ hx hn
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at hx
    refine hf _ _ _ (by_contra fun h => hn ?_)
    simp only [not_or, not_lt] at h
    refine ⟨((g₁ - p, p), (g₂ - q, q)), ?_, Sigma.ext (Prod.ext ?_ ?_) HEq.rfl⟩
    · simp only [coe_product, Set.mem_prod, mem_coe, HasAntidiagonal.mem_antidiagonal]
      omega
    · dsimp only
      omega
    · dsimp only
      omega

section Laws

variable (H : IsHodgeFamily M lam) (c : A) {g n : ℕ}
include H

/-- The classes do not depend on the labels. -/
theorem pullback_relabel_hodgeTwistClass (h : 2 < 2 * g + n) (σ : Equiv.Perm (Fin n))
    (v : Fin n → A) :
    ComplexCohomology.pullback (M.relabel σ).hom (hodgeTwistClass lam ε χ c g n v) =
      hodgeTwistClass lam ε χ c g n (v ∘ σ) := by
  rw [hodgeTwistClass_apply, hodgeTwistClass_apply, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, ← coe_evenPullback, H.relabel g n h σ]
  simp [Equiv.prod_comp σ v]

/-- The classes with the unit are pulled back when the last point is forgotten. -/
theorem pullback_forget_hodgeTwistClass (h : 2 < 2 * g + n) (v : Fin n → A) :
    ComplexCohomology.pullback (M.forget h) (hodgeTwistClass lam ε χ c g n v) =
      hodgeTwistClass lam ε χ c g (n + 1) (Fin.snoc v 1) := by
  rw [hodgeTwistClass_apply, hodgeTwistClass_apply, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, ← coe_evenPullback, H.forget g n h]
  simp [Fin.prod_univ_castSucc]

variable (hε : (algebraPairing ε).Nondegenerate)

/-- The classes at a separating node. -/
theorem pullback_glueSep_hodgeTwistClass {g₁ n₁ g₂ n₂ : ℕ} (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
    (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1)) {r : ℕ}
    (b : Module.Basis (Fin r) ℂ A) (v : Fin n → A) :
    ComplexCohomology.pullback (M.glueSep h h').hom (hodgeTwistClass lam ε χ c g n v) =
      ∑ i, ComplexCohomology.pullback
          (ContinuousMap.fst : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 1)))
          (hodgeTwistClass lam ε χ c g₁ (n₁ + 1)
            (Fin.snoc (fun a => v (Fin.cast h' (Fin.castAdd n₂ a))) (b i))) *
        ComplexCohomology.pullback
          (ContinuousMap.snd : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₂ (n₂ + 1)))
          (hodgeTwistClass lam ε χ c g₂ (n₂ + 1)
            (Fin.snoc (fun a => v (Fin.cast h' (Fin.natAdd n₁ a)))
              ((algebraPairing ε).dualBasis hε b i))) := by
  subst h h'
  let x (j : ℕ) := ComplexCohomology.pullback
    (ContinuousMap.fst : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 1)))
    (lam g₁ (n₁ + 1) j)
  let y (j : ℕ) := ComplexCohomology.pullback
    (ContinuousMap.snd : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₂ (n₂ + 1)))
    (lam g₂ (n₂ + 1) j)
  let f (a p q : ℕ) := ε (χ ^ a * c ^ (p + q) * ∏ i, v i) • (x p * y q)
  have e (j : ℕ) : ComplexCohomology.pullback (M.glueSep rfl rfl).hom
      (lam (g₁ + g₂) (n₁ + n₂) j : ComplexCohomology _) =
        ∑ a ∈ antidiagonal j, x a.1 * y a.2 := by
    rw [← coe_evenPullback, H.glueSep _ _ _ _ _ _ rfl rfl h₁ h₂ j,
      AddSubmonoidClass.coe_finsetSum]
    rfl
  simp only [hodgeTwistClass_apply, map_sum, map_smul, e, Finset.smul_sum]
  calc _ = ∑ s ∈ antidiagonal (g₁ + g₂), ∑ t ∈ antidiagonal s.2, f s.1 t.1 t.2 :=
        Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t ht => by
          rw [← HasAntidiagonal.mem_antidiagonal.1 ht]
    _ = ∑ s ∈ antidiagonal g₁, ∑ t ∈ antidiagonal g₂, f (s.1 + t.1) s.2 t.2 :=
        sum_antidiagonal_antidiagonal f fun a p q h => by
          rcases h with h | h
          · simp only [f, x, H.eq_zero _ _ h₁ _ h, ZeroMemClass.coe_zero, map_zero, zero_mul,
              smul_zero]
          · simp only [f, y, H.eq_zero _ _ h₂ _ h, ZeroMemClass.coe_zero, map_zero, mul_zero,
              smul_zero]
    _ = _ := by
        simp only [Finset.sum_mul_sum]
        rw [Finset.sum_comm (s := univ)]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm (s := univ)]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [smul_mul_smul_comm, ← Finset.sum_smul, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
          Fin.snoc_last, Fin.cast_eq_self, ← mul_assoc]
        rw [sum_mul_apply_dualBasis hε b]
        refine congrArg (ε · • _) ?_
        rw [Fin.prod_univ_add]
        ring

variable (hχ : ∀ x, ε (χ * x) = LinearMap.trace ℂ A (LinearMap.mulLeft ℂ x))
include hχ

/-- The classes at a non-separating node. -/
theorem pullback_glueNonsep_hodgeTwistClass {g' : ℕ} (h : g' + 1 = g) (h₁ : 2 < 2 * g' + (n + 2))
    {r : ℕ} (b : Module.Basis (Fin r) ℂ A) (v : Fin n → A) :
    ComplexCohomology.pullback (M.glueNonsep h).hom (hodgeTwistClass lam ε χ c g n v) =
      ∑ i, hodgeTwistClass lam ε χ c g' (n + 2)
        (Fin.snoc (Fin.snoc v (b i)) ((algebraPairing ε).dualBasis hε b i)) := by
  subst h
  have e (j : ℕ) : ComplexCohomology.pullback (M.glueNonsep rfl).hom
      (lam (g' + 1) n j : ComplexCohomology (M.space (g' + 1) n)) = lam g' (n + 2) j := by
    rw [← coe_evenPullback, H.glueNonsep _ _ _ rfl h₁ j]
  simp only [hodgeTwistClass_apply, map_sum, map_smul, e]
  rw [Finset.sum_comm, Finset.Nat.sum_antidiagonal_succ, H.eq_zero _ _ h₁ _ (Nat.lt_succ_self g'),
    ZeroMemClass.coe_zero, smul_zero, zero_add]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_smul, ← map_sum]
  refine congrArg (ε · • _) ?_
  simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  rw [← Finset.mul_sum, pow_succ, ← sum_mul_dualBasis_eq hε hχ b]
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

end Laws

variable [FiniteDimensional ℂ A] (hM : M.IsDeligneMumford) (H : IsHodgeFamily M lam)
  (hε : (algebraPairing ε).Nondegenerate)
  (hχ : ∀ x, ε (χ * x) = LinearMap.trace ℂ A (LinearMap.mulLeft ℂ x)) (c : A)

open Classical in
/-- **A theory with Hodge classes**: the classes `∑_j ε(χ^{g-j} c^j v₁ ⋯ v_n) λ_j` of a commutative
Frobenius algebra with Euler element `χ` and any element `c` of it. -/
def hodgeTwist : UnitalCohFT M A where
  isDeligneMumford := hM
  pairing := algebraPairing ε
  pairing_isSymm := ⟨fun a b => congrArg ε (mul_comm a b)⟩
  pairing_nondegenerate := hε
  unit := 1
  omega g n := if 2 < 2 * g + n then hodgeTwistClass lam ε χ c g n else 0
  omega_relabel h σ v := by
    rw [if_pos h, pullback_relabel_hodgeTwistClass H c h]
  omega_glueSep h h' h₁ h₂ r b v := by
    rw [if_pos (by omega), if_pos h₁, if_pos h₂]
    exact pullback_glueSep_hodgeTwistClass H c hε h h' h₁ h₂ b v
  omega_glueNonsep h h₁ r b v := by
    rw [if_pos (by omega), if_pos h₁]
    exact pullback_glueNonsep_hodgeTwistClass H c hε hχ h h₁ b v
  omega_forget h v := by
    rw [if_pos h, if_pos (by omega), pullback_forget_hodgeTwistClass H c h]
  omega_three u w := by
    rw [if_pos (by norm_num), hodgeTwistClass_apply]
    simp [H.zero 0 3 (by norm_num), Fin.prod_univ_three]
  omega_unstable h := if_neg (by omega)

/-- The classes of the theory. -/
theorem omega_hodgeTwist {g n : ℕ} (h : 2 < 2 * g + n) (v : Fin n → A) :
    (hodgeTwist hM H hε hχ c).omega g n v = ∑ p ∈ antidiagonal g,
      ε (χ ^ p.1 * c ^ p.2 * ∏ i, v i) • (lam g n p.2 : ComplexCohomology (M.space g n)) := by
  rw [← hodgeTwistClass_apply]
  exact congrArg (fun f : MultilinearMap ℂ (fun _ : Fin n => A) _ => f v) (if_pos h)

/-- The classes push forward to zero when a point is forgotten. -/
theorem isPushforward_hodgeTwist {g n : ℕ} (h : 2 < 2 * g + n) (v : Fin n → A) (r : A) :
    IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n)
      ((hodgeTwist hM H hε hχ c).omega g (n + 1) (Fin.snoc v r)) 0 := fun γ => by
  have e : (hodgeTwist hM H hε hχ c).omega g (n + 1) (Fin.snoc v r) =
      ComplexCohomology.pullback (M.forget h) (∑ p ∈ antidiagonal g,
        ε (χ ^ p.1 * c ^ p.2 * ∏ i, (Fin.snoc v r : Fin (n + 1) → A) i) •
          (lam g n p.2 : ComplexCohomology (M.space g n))) := by
    rw [omega_hodgeTwist hM H hε hχ c (by omega), map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, ← coe_evenPullback, H.forget g n h]
  rw [e, ← map_mul, StableMappingClass.Recon.integral_pullback_forget hM h, zero_mul, map_zero]

/-- Half the degree of a Hodge class. -/
theorem halfDegree_lambda (H : IsHodgeFamily M lam) {g n : ℕ} (h : 2 < 2 * g + n) (j : ℕ) :
    ComplexCohomology.halfDegree _ (lam g n j : ComplexCohomology (M.space g n)) =
      (j : ℂ) • (lam g n j : ComplexCohomology (M.space g n)) := by
  obtain ⟨a, ha⟩ := H.isPureDegree g n h j
  rw [ha]
  refine (DirectSum.toModule_lof ℂ (2 * j) a).trans ?_
  rw [Nat.cast_mul, Nat.cast_two, mul_div_cancel_left₀ _ (two_ne_zero' ℂ)]
  rfl

/-- **Homogeneity of a theory with Hodge classes.**  If the trace has weight `δ` under a derivation
and `c` has the weight `δ - 1`, the theory is homogeneous of weight `δ` for every vector `r`: the
class `λ_j` has half-degree `j`. -/
theorem isHomogeneous_hodgeTwist {D : Derivation ℂ A A} {δ : ℂ} (hD : ∀ x, ε (D x) = δ * ε x)
    (hc : D c = (δ - 1) • c) (r : A) :
    (hodgeTwist hM H hε hχ c).IsHomogeneous (D : A →ₗ[ℂ] A) δ r := by
  refine (isHomogeneous_iff_forall _ _ _ _).2 fun g n h v β hβ => ?_
  obtain rfl := (existsUnique_isPushforward hM h (M.forget h) _ _).unique hβ
    (isPushforward_hodgeTwist hM H hε hχ c h v r)
  simp only [omega_hodgeTwist hM H hε hχ c h, map_sum, map_smul, halfDegree_lambda H h, add_zero,
    Finset.smul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.sum_smul, smul_smul, smul_smul, ← add_smul, ← map_sum, ← Finset.mul_sum]
  refine congrArg (· • _) ?_
  have hp' : (p.1 : ℂ) + p.2 = g := by
    exact_mod_cast HasAntidiagonal.mem_antidiagonal.1 hp
  have h1 : D (χ ^ p.1 * c ^ p.2) = ((p.1 : ℂ) * δ + p.2 * (δ - 1)) • (χ ^ p.1 * c ^ p.2) := by
    rw [D.leibniz, derivation_pow (derivation_eulerElement hε hχ hD), derivation_pow hc,
      smul_eq_mul, smul_eq_mul, mul_smul_comm, mul_smul_comm, mul_comm (c ^ p.2), ← add_smul,
      add_comm]
  have h2 := hD (χ ^ p.1 * c ^ p.2 * ∏ i, v i)
  rw [D.leibniz, h1, smul_eq_mul, smul_eq_mul, mul_smul_comm, map_add, map_smul, smul_eq_mul,
    mul_comm (∏ i, v i)] at h2
  have h3 : ∑ i, ∏ j, Function.update v i ((D : A →ₗ[ℂ] A) (v i)) j = D (∏ i, v i) :=
    sum_prod_update D v
  rw [h3]
  linear_combination (-1 : ℂ) * h2 + δ * ε (χ ^ p.1 * c ^ p.2 * ∏ i, v i) * hp'

/-- The product of the theory is that of the algebra. -/
theorem mul_hodgeTwist (u w : A) : (hodgeTwist hM H hε hχ c).mul u w = u * w := by
  have := StableMappingClass.Recon.nonempty_space_zero_three hM
  refine ((algebraPairing ε).toDual hε).injective (LinearMap.ext fun x => ?_)
  refine FurtherTheory.CohFT.smul_one_injective (X := M.space 0 3) ?_
  refine (FurtherTheory.CohFT.omega_three_eq hM (hodgeTwist hM H hε hχ c) u w x).symm.trans ?_
  rw [omega_hodgeTwist hM H hε hχ c (by norm_num)]
  simp [H.zero 0 3 (by norm_num), Fin.prod_univ_three]
  rfl

/-- **The weights of a theory with Hodge classes.**  If `λ_1` is not zero on the curves of genus
one, the theory is homogeneous of weight `δ` exactly for the derivations under which the trace has
the weight `δ` and `c` the weight `δ - 1`. -/
theorem isHomogeneous_hodgeTwist_iff (hlam : M.integral 1 1 (lam 1 1 1) ≠ 0) (μ : Module.End ℂ A)
    (δ : ℂ) (r : A) : (hodgeTwist hM H hε hχ c).IsHomogeneous μ δ r ↔
      (∀ x y, μ (x * y) = μ x * y + x * μ y) ∧ (∀ x, ε (μ x) = δ * ε x) ∧ μ c = (δ - 1) • c := by
  constructor
  · intro hF
    have : Nonempty (M.space 0 3) := StableMappingClass.Recon.nonempty_space_zero_three hM
    have hp (x y : A) : ε (μ x * y) + ε (x * μ y) = δ * ε (x * y) :=
      FurtherTheory.CohFT.pairing_operator_add hM hF x y
    have hu : μ 1 = 0 := FurtherTheory.CohFT.operator_unit_eq_zero hM hF
    have hl (x y : A) : μ (x * y) = μ x * y + x * μ y := by
      refine (sub_eq_zero.1 (hε.1 _ fun z => ?_)).symm
      have h := FurtherTheory.CohFT.pairing_mul_defect hM hF x y z (β := 0) (by
        rw [show ![x, y, z, r] = Fin.snoc (α := fun _ => A) ![x, y, z] r from
          funext fun i => by fin_cases i <;> rfl]
        exact isPushforward_hodgeTwist hM H hε hχ c _ _ r)
      simp only [mul_hodgeTwist] at h
      exact (FurtherTheory.CohFT.smul_one_injective (X := M.space 0 3)
        ((zero_smul ℂ _).trans h)).symm
    have ht (x : A) : ε (μ x) = δ * ε x := by simpa [hu] using hp x 1
    refine ⟨hl, ht, sub_eq_zero.1 (hε.1 _ fun x => ?_)⟩
    have h11 : 2 < 2 * 1 + 1 := by norm_num
    have h := congrArg (M.integral 1 1) ((isHomogeneous_iff_forall _ _ _ _).1 hF 1 1 h11 ![x] 0
      (isPushforward_hodgeTwist hM H hε hχ c h11 _ r))
    have h0 : M.integral 1 1 1 = 0 :=
      (StableMappingClass.Moduli.integralFacts_of_isDeligneMumford hM).eq_zero h11
        StableMappingClass.Moduli.isPureDegree_one (by norm_num)
    have hd : ComplexCohomology.halfDegree (M.space 1 1) 1 = 0 := by
      simpa using FurtherTheory.CohFT.halfDegree_smul_one (X := M.space 1 1) 1
    have h1 : ε (c * x) = ε (c * μ x) := by
      simpa [omega_hodgeTwist hM H hε hχ c h11, halfDegree_lambda H h11, H.zero 1 1 h11, h0, hd,
        hlam, Finset.Nat.sum_antidiagonal_succ] using h
    have h2 := ht (c * x)
    rw [hl, map_add, ← h1] at h2
    show ε ((μ c - (δ - 1) • c) * x) = 0
    rw [sub_mul, map_sub, smul_mul_assoc, map_smul, smul_eq_mul]
    linear_combination h2
  · rintro ⟨hl, ht, hc⟩
    exact isHomogeneous_hodgeTwist hM H hε hχ c (D := Derivation.mk' μ fun a b => by
      rw [hl, smul_eq_mul, smul_eq_mul, add_comm, mul_comm b]) ht hc r

end Supplements
