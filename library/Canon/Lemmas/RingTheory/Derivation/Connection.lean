import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Filtration
import Mathlib.LinearAlgebra.Contraction

/-!
# Modules with connections over smooth algebras

Over a smooth domain in characteristic zero, a nonzero ideal that all derivations keep is the whole
ring (`Ideal.eq_top_of_derivation_mem`). Hence a finite module with connections is projective
(`Module.projective_of_connections`), and its horizontal elements vanish nowhere
(`Module.one_tmul_ne_zero_of_connections`).
-/

noncomputable section

open KaehlerDifferential TensorProduct

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]

namespace Ideal

/-- **An Euler field**: at a point of a smooth algebra there is a field whose linear part is the
identity. -/
theorem exists_eulerField [CharZero k] [Algebra.FormallySmooth k R] (I : Ideal R) [I.IsMaximal] :
    ∃ φ : Ω[R⁄k] →ₗ[R] I, ∀ x ∈ I, (φ (D k R x) - x : R) ∈ I ^ 2 := by
  let : Field (R ⧸ I) := Ideal.Quotient.field I
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k (R ⧸ I)
  have := hs.isAlgebraic_field
  have := Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1
  obtain ⟨J, hJ⟩ : ∃ J : Ideal R, J = RingHom.ker (algebraMap R (R ⧸ I)) := ⟨_, rfl⟩
  have hI : J = I := hJ.trans (I.mk_ker)
  obtain ⟨l, hl⟩ := (Algebra.FormallySmooth.iff_split_injection (R := k) (P := R) (A := R ⧸ I)
    Ideal.Quotient.mk_surjective).1 inferInstance
  rw [← hI]
  subst hJ
  obtain ⟨φ, hφ⟩ := Module.projective_lifting_property
    (Ideal.toCotangent (RingHom.ker (algebraMap R (R ⧸ I))))
    (l ∘ₗ (TensorProduct.mk R (R ⧸ I) Ω[R⁄k] 1)) (Ideal.toCotangent_surjective _)
  refine ⟨φ, fun x hx => ?_⟩
  have h := (LinearMap.congr_fun hφ (D k R x)).trans
    (LinearMap.congr_fun hl (Ideal.toCotangent _ ⟨x, hx⟩))
  exact (Ideal.toCotangent_eq _).1 h

/-- An Euler field multiplies functions that vanish to the order `n` by `n`, up to higher order. -/
theorem eulerField_sub_mem {I : Ideal R} {φ : Ω[R⁄k] →ₗ[R] I}
    (hφ : ∀ x ∈ I, (φ (D k R x) - x : R) ∈ I ^ 2) (n : ℕ) {f : R} (hf : f ∈ I ^ n) :
    (φ (D k R f) - n • f : R) ∈ I ^ (n + 1) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ'] at hf
    induction hf using Submodule.mul_induction_on' with
    | mem_mul_mem x hx g hg =>
      have h : (φ (D k R (x * g)) - (n + 1) • (x * g) : R) =
          x * (φ (D k R g) - n • g) + g * (φ (D k R x) - x) := by
        simp only [Derivation.leibniz, map_add, map_smul, Submodule.coe_add, SetLike.val_smul,
          smul_eq_mul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring
      rw [h]
      refine add_mem ?_ ?_
      · rw [pow_succ' I (n + 1)]
        exact mul_mem_mul hx (ih hg)
      · rw [show n + 1 + 1 = n + 2 from rfl, pow_add]
        exact mul_mem_mul hg (hφ x hx)
    | add x _ y _ hx hy =>
      have h : (φ (D k R (x + y)) - (n + 1) • (x + y) : R) =
          (φ (D k R x) - (n + 1) • x) + (φ (D k R y) - (n + 1) • y) := by
        simp only [map_add, Submodule.coe_add, smul_add]
        ring
      rw [h]
      exact add_mem hx hy

/-- If the derivatives of a function lie in an ideal, then those along fields with zeros have higher
order. -/
theorem map_D_mem_mul [Module.Projective R Ω[R⁄k]] {I J : Ideal R} {f : R}
    (hf : ∀ δ : Derivation k R R, δ f ∈ J) (φ : Ω[R⁄k] →ₗ[R] I) :
    (φ (D k R f) : R) ∈ J * I := by
  obtain ⟨s, hs⟩ := Module.Projective.out (R := R) (P := Ω[R⁄k])
  rw [← hs (D k R f), Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
    AddSubmonoidClass.coe_finsetSum]
  refine Submodule.sum_mem _ fun ω _ => ?_
  rw [map_smul, SetLike.val_smul, smul_eq_mul]
  exact mul_mem_mul (hf ((Finsupp.lapply ω ∘ₗ s).compDer (D k R))) (φ (id ω)).2

/-- Over a smooth domain in characteristic zero, a nonzero ideal that all derivations keep is the
whole ring. -/
theorem eq_top_of_derivation_mem [CharZero k] [Algebra.Smooth k R] [IsDomain R] {J : Ideal R}
    (h0 : J ≠ ⊥) (hJ : ∀ δ : Derivation k R R, ∀ f ∈ J, δ f ∈ J) : J = ⊤ := by
  by_contra hn
  obtain ⟨I, hI, hJI⟩ := J.exists_le_maximal hn
  obtain ⟨φ, hφ⟩ := exists_eulerField (k := k) I
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have h (n : ℕ) : J ≤ I ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      cases n with
      | zero => simpa using hJI
      | succ n =>
        intro f hf
        have h := eulerField_sub_mem hφ (n + 1) (ih hf)
        have h' : (φ (D k R f) : R) ∈ I ^ (n + 1 + 1) := by
          rw [pow_succ]
          exact mul_mono_left ih (map_D_mem_mul (fun δ => hJ δ f hf) φ)
        have h'' := (I ^ (n + 1 + 1)).sub_mem h' h
        rw [sub_sub_cancel] at h''
        have hk : f = algebraMap k R ((n + 1 : ℕ) : k)⁻¹ * ((n + 1) • f) := by
          rw [nsmul_eq_mul, ← mul_assoc, ← map_natCast (algebraMap k R), ← map_mul,
            inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.succ_ne_zero), map_one, one_mul]
        rw [hk]
        exact mul_mem_left _ _ h''
  exact h0 (le_bot_iff.1 ((le_iInf h).trans (iInf_pow_eq_bot_of_isDomain I hI.ne_top).le))

end Ideal

namespace Module

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- A nonzero multiple of a finite module over a domain lies in a free module of finite rank. -/
theorem exists_smul_one_mem_range_dualTensorHom [IsDomain R] [Module.Finite R M] :
    ∃ a : R, a ≠ 0 ∧ a • (1 : M →ₗ[R] M) ∈ LinearMap.range (dualTensorHom R M M) := by
  classical
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := M)
  obtain ⟨s, hs, h⟩ := exists_maximal_linearIndepOn R v
  choose! a ha h using h
  let b := Basis.span hs
  have hb (m : M) : (∏ i with i ∉ s, a i) • m ∈
      Submodule.span R (Set.range fun x : s => v x) := by
    rw [← Set.image_eq_range]
    induction hv ▸ Submodule.mem_top (x := m) using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      by_cases hi : i ∈ s
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      · rw [← Finset.prod_erase_mul _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩), mul_smul]
        exact Submodule.smul_mem _ _ (h i hi)
    | zero => simp
    | add x y _ _ hx hy => simpa using add_mem hx hy
    | smul r x _ hx =>
      rw [smul_comm]
      exact Submodule.smul_mem _ _ hx
  refine ⟨∏ i with i ∉ s, a i,
    Finset.prod_ne_zero_iff.2 fun i hi => ha i (Finset.mem_filter.1 hi).2,
    ∑ j : s, (b.coord j ∘ₗ LinearMap.codRestrict _ ((∏ i with i ∉ s, a i) • 1) hb) ⊗ₜ v j, ?_⟩
  ext m
  have h := congrArg Subtype.val (b.sum_repr ⟨_, hb m⟩)
  rw [AddSubmonoidClass.coe_finsetSum] at h
  refine Eq.trans ?_ h
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dualTensorHom_apply, Submodule.coe_smul, Basis.span_apply hs]
  rfl

section Connection

variable {δ : Derivation k R R} {D : M →+ M} (hD : ∀ r m, D (r • m) = δ r • m + r • D m)

/-- The dual connection. -/
def dualConnection (φ : Dual R M) : Dual R M where
  toFun m := δ (φ m) - φ (D m)
  map_add' x y := by
    simp only [map_add]
    abel
  map_smul' r m := by
    simp only [hD, map_add, map_smul, smul_eq_mul, Derivation.leibniz, RingHom.id_apply]
    ring

include hD in
/-- Connections act on the endomorphisms of finite rank. -/
theorem exists_dualTensorHom_eq_sub (t : Dual R M ⊗[R] M) : ∃ t', ∀ m,
    dualTensorHom R M M t' m = D (dualTensorHom R M M t m) - dualTensorHom R M M t (D m) := by
  induction t with
  | zero => exact ⟨0, by simp⟩
  | tmul φ x =>
    refine ⟨dualConnection hD φ ⊗ₜ x + φ ⊗ₜ D x, fun m => ?_⟩
    simp only [map_add, LinearMap.add_apply, dualTensorHom_apply, hD, dualConnection,
      LinearMap.coe_mk, AddHom.coe_mk, sub_smul]
    abel
  | add x y hx hy =>
    obtain ⟨x', hx⟩ := hx
    obtain ⟨y', hy⟩ := hy
    refine ⟨x' + y', fun m => ?_⟩
    simp only [map_add, LinearMap.add_apply, hx, hy]
    abel

end Connection

variable [CharZero k] [IsDomain R] [Algebra.Smooth k R] [Module.Finite R M]

/-- **Finite modules with connections** over a smooth domain in characteristic zero are
projective. -/
theorem projective_of_connections
    (h : ∀ δ : Derivation k R R, ∃ D : M →+ M, ∀ r m, D (r • m) = δ r • m + r • D m) :
    Module.Projective R M := by
  obtain ⟨a, ha, ha'⟩ := exists_smul_one_mem_range_dualTensorHom (R := R) (M := M)
  have hJ := Ideal.eq_top_of_derivation_mem (k := k)
    (J := (LinearMap.range (dualTensorHom R M M)).comap (LinearMap.toSpanSingleton R _ 1))
    (fun h => ha (by simpa using h.le ha')) fun δ f hf => by
      obtain ⟨D, hD⟩ := h δ
      obtain ⟨t, ht⟩ := hf
      obtain ⟨t', ht'⟩ := exists_dualTensorHom_eq_sub hD t
      refine ⟨t', ?_⟩
      ext m
      rw [ht', ht]
      simp [hD]
  refine .of_one_mem_range_dualTensorHom ?_
  simpa using hJ.ge (Submodule.mem_top (x := 1))

/-- **Horizontal elements** of a finite module over a smooth domain in characteristic zero vanish
nowhere. -/
theorem one_tmul_ne_zero_of_connections {m : M} (hm : m ≠ 0)
    (h : ∀ δ : Derivation k R R, ∃ D : M →+ M,
      (∀ r m, D (r • m) = δ r • m + r • D m) ∧ D m = 0) (K : Type*) [Field K] [Algebra R K] :
    (1 : K) ⊗ₜ[R] m ≠ 0 := by
  have := projective_of_connections fun δ => (h δ).imp fun _ => And.left
  have hJ := Ideal.eq_top_of_derivation_mem (k := k) (J := LinearMap.range (Dual.eval R M m))
    (fun h => hm ((forall_dual_apply_eq_zero_iff R m).1 fun φ => by
      simpa using h.le (LinearMap.mem_range_self _ φ))) fun δ f hf => by
      obtain ⟨D, hD, hm⟩ := h δ
      obtain ⟨φ, rfl⟩ := hf
      exact ⟨dualConnection hD φ, by simp [dualConnection, hm]⟩
  obtain ⟨φ, hφ⟩ := hJ.ge (Submodule.mem_top (x := 1))
  intro h
  have h := congrArg (TensorProduct.rid R K ∘ LinearMap.lTensor K φ) h
  rw [Dual.eval_apply] at hφ
  simp [hφ] at h

end Module
