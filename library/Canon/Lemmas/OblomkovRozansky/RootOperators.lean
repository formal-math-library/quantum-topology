/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.NilpotentFiltration
import Canon.MatrixFactorization.Equivariant.Commutator
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# The operators of the roots on a rational representation

The derivatives at zero of the root subgroups act on a rational representation by locally
nilpotent operators, and their brackets are the operators of the composite roots. So every vector
is annihilated by all long words in them.

## Main definitions

* `MatrixFactorization.rootOperator`.

## Main results

* `MatrixFactorization.exists_rootOperator_pow_eq_zero`.
* `MatrixFactorization.exists_mem_annihilatedFiltration_rootOperator`.
-/

noncomputable section

open Polynomial

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {W : Type*} [AddCommGroup W]
  [Module ℂ W] {ρ : Representation ℂ (EquivGroup G n ℓ) W}

/-- The orbit of a vector along a root subgroup is a polynomial curve. -/
theorem rootCurve_mem (hρ : IsRationalRep R₀ ρ) (a : Root n ℓ) (v : W) :
    (fun t => ρ (rootSubgroup a t) v) ∈ regularMaps polyRing W := by
  simpa using comp_mem_regularMaps (R' := polyRing) (fun t => rootSubgroup a ((1 : ℂ) * t))
    (fun f hf => comp_rootSubgroup_mem_polyRing a 1 hf) (hρ v)

/-- The operator of a root: the derivative at zero of its subgroup. -/
def rootOperator (hρ : IsRationalRep R₀ ρ) (a : Root n ℓ) : Module.End ℂ W where
  toFun v := curveDeriv fun t => ρ (rootSubgroup a t) v
  map_add' v w := by
    rw [← curveDeriv_add (rootCurve_mem hρ a v) (rootCurve_mem hρ a w)]
    exact congrArg curveDeriv (funext fun t => map_add _ v w)
  map_smul' c v := by
    rw [RingHom.id_apply, ← curveDeriv_smul c (rootCurve_mem hρ a v)]
    exact congrArg curveDeriv (funext fun t => map_smul _ c v)

/-- The root operators preserve invariant subspaces. -/
theorem rootOperator_mem (hρ : IsRationalRep R₀ ρ) (a : Root n ℓ) {U : Submodule ℂ W}
    (hU : ∀ h, ∀ w ∈ U, ρ h w ∈ U) {v : W} (hv : v ∈ U) : rootOperator hρ a v ∈ U :=
  BorelSpace.curveDeriv_mem (rootCurve_mem hρ a v) fun _ => hU _ v hv

/-- A root acts on a constant map by its operator. -/
theorem BorelSpace.lie_const_eq_rootOperator (S : BorelSpace G R₀ n ℓ) (hρ : IsRationalRep R₀ ρ)
    (a : Root n ℓ) (v : W) : S.lie ρ a (fun _ => v) = fun _ => rootOperator hρ a v := by
  show curveDeriv (fun t => (LinearMap.pi fun _ : S.Point => (LinearMap.id : W →ₗ[ℂ] W))
    (ρ (rootSubgroup a t) v)) = _
  rw [curveDeriv_linearMap _ (rootCurve_mem hρ a v)]
  rfl

/-- A polynomial function is the evaluation of a polynomial. -/
theorem exists_eval_eq_of_mem_polyRing {f : ℂ → ℂ} (hf : f ∈ polyRing) :
    ∃ p : ℂ[X], f = fun t => p.eval t := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact ⟨X, by simp [Set.mem_singleton_iff.1 hx]⟩
  | algebraMap c => exact ⟨C c, by funext t; simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨p + q, by funext t; simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨p * q, by funext t; simp⟩

/-- A polynomial curve has a finite sequence of derivatives. -/
theorem exists_derivatives {c : ℂ → W} (hc : c ∈ regularMaps polyRing W) :
    ∃ (m : ℕ) (f : ℕ → ℂ → W), f 0 = c ∧ (∀ k, m ≤ k → f k = 0) ∧
      ∀ k (φ : Module.Dual ℂ W) t,
        HasDerivAt (fun s => φ (f k s)) (φ (f (k + 1) t)) t := by
  refine regularMaps_induction (P := fun c => ∃ (m : ℕ) (f : ℕ → ℂ → W), f 0 = c ∧
    (∀ k, m ≤ k → f k = 0) ∧ ∀ k (φ : Module.Dual ℂ W) t,
      HasDerivAt (fun s => φ (f k s)) (φ (f (k + 1) t)) t) hc (fun b hb v => ?_) ?_
  · obtain ⟨p, rfl⟩ := exists_eval_eq_of_mem_polyRing hb
    refine ⟨p.natDegree + 1, fun k t => (derivative^[k] p).eval t • v, rfl, fun k hk => ?_,
      fun k φ t => ?_⟩
    · funext t
      simp [iterate_derivative_eq_zero (Nat.lt_of_succ_le hk)]
    · simp only [Function.iterate_succ_apply', map_smul, smul_eq_mul]
      exact ((derivative^[k] p).hasDerivAt t).mul_const (φ v)
  · rintro x y ⟨m, f, rfl, hf0, hf⟩ ⟨m', g, rfl, hg0, hg⟩
    refine ⟨max m m', fun k => f k + g k, rfl, fun k hk => ?_, fun k φ t => ?_⟩
    · simp [hf0 k (le_of_max_le_left hk), hg0 k (le_of_max_le_right hk)]
    · simpa using (hf k φ t).fun_add (hg k φ t)

/-- The operator of a root is locally nilpotent. -/
theorem exists_rootOperator_pow_eq_zero (hρ : IsRationalRep R₀ ρ) (a : Root n ℓ) (v : W) :
    ∃ m : ℕ, (rootOperator hρ a ^ m) v = 0 := by
  obtain ⟨m, f, hf0, hfm, hf⟩ := exists_derivatives (rootCurve_mem hρ a v)
  refine ⟨m, ?_⟩
  have hN : ∀ k t, rootOperator hρ a (f k t) = f (k + 1) t := by
    intro k
    induction k with
    | zero =>
      intro t
      refine curveDeriv_eq fun φ => ?_
      have h0 : HasDerivAt (fun s => φ (f 0 s)) (φ (f 1 t)) (id (0 : ℂ) + t) := by
        simpa using hf 0 φ t
      have h := h0.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).add_const t)
      simpa [Function.comp_def, hf0, rootSubgroup_add] using h
    | succ k ih =>
      intro t
      rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
      intro φ
      have h := hf k (φ ∘ₗ rootOperator hρ a) t
      simp only [LinearMap.comp_apply, ih] at h
      rw [map_sub, h.unique (hf (k + 1) φ t), sub_self]
  have hpow : ∀ k, (rootOperator hρ a ^ k) v = f k 0 := by
    intro k
    induction k with
    | zero => simp [hf0, rootSubgroup_zero]
    | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, hN]
  rw [hpow, hfm m le_rfl, Pi.zero_apply]

/-- Every vector is annihilated by all long words in the root operators, at any point. -/
theorem exists_mem_annihilatedFiltration_rootOperator (S : BorelSpace G R₀ n ℓ) (z : S.Point)
    (hρ : IsRationalRep R₀ ρ) (v : W) :
    ∃ j, v ∈ OblomkovRozansky.annihilatedFiltration (rootOperator hρ) Set.univ j := by
  refine OblomkovRozansky.exists_mem_annihilatedFiltration
    (ht := fun a : Root n ℓ => (a.col : ℕ) - a.row) (fun a b => ?_)
    (exists_rootOperator_pow_eq_zero hρ) v
  have happ : ∀ w : W, (rootOperator hρ a * rootOperator hρ b -
      rootOperator hρ b * rootOperator hρ a) w =
        ((if h : a.Composes b then rootOperator hρ (a.comp b h) else 0) -
          if h : b.Composes a then rootOperator hρ (b.comp a h) else 0 : Module.End ℂ W) w :=
    fun w => by
      have h := congrFun (S.lie_lie_sub hρ a b (const_mem_regularMaps w)) z
      simp only [S.lie_const_eq_rootOperator hρ, Pi.sub_apply] at h
      simp only [LinearMap.sub_apply, Module.End.mul_apply, h]
      split_ifs <;> simp
  rw [LinearMap.ext happ]
  have hlt : ∀ {p q : Root n ℓ} (h : p.Composes q),
      (p.col : ℕ) - p.row < ((p.comp q h).col : ℕ) - (p.comp q h).row ∧
        (q.col : ℕ) - q.row < ((p.comp q h).col : ℕ) - (p.comp q h).row := fun {p q} h => by
    have h1 := Fin.lt_def.1 p.row_lt_col
    have h2 := Fin.lt_def.1 q.row_lt_col
    have h3 : (p.col : ℕ) = q.row := congrArg Fin.val h.2
    show _ < (q.col : ℕ) - p.row ∧ _ < (q.col : ℕ) - p.row
    omega
  refine sub_mem ?_ ?_
  · split_ifs with h
    · exact Submodule.subset_span ⟨_, hlt h, rfl⟩
    · exact zero_mem _
  · split_ifs with h
    · exact Submodule.subset_span ⟨_, (hlt h).symm, rfl⟩
    · exact zero_mem _

end MatrixFactorization
