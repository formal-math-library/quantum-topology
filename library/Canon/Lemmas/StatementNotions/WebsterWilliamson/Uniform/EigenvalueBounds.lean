import Canon.Lemmas.StatementNotions.WebsterWilliamson.HypercohomologyExact
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Bounds for the eigenvalues of an operator

Let two commuting operators act on a vector space. There is an upper and a lower bound for the first
one: a polynomial with roots in a set `A` kills it, or its eigenvalues on the elements that the
second operator fixes lie in a set `B`. If `A` and `B` are disjoint, then a map from a space with
the first bound to one with the second bound kills the fixed elements.

## Main definitions and results

* `WebsterWilliamson.IsKilledBy A X`, `WebsterWilliamson.HasEigenvaluesIn A X`: the bounds.
* `WebsterWilliamson.IsKilledBy.map_eq_zero`
-/

open CategoryTheory Polynomial

noncomputable section

namespace WebsterWilliamson

variable {K : Type} [Field K]

theorem comp_aeval_eq {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module K M] [Module K N]
    {f : Module.End K M} {g : Module.End K N} {h : M →ₗ[K] N} (hfg : h ∘ₗ f = g ∘ₗ h) (p : K[X]) :
    h ∘ₗ aeval f p = aeval g p ∘ₗ h := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hp, hq]
  | monomial n r =>
    rw [← smul_X_eq_monomial, map_smul, map_smul, map_pow, map_pow, aeval_X, aeval_X,
      LinearMap.comp_smul, LinearMap.smul_comp, Module.End.commute_pow_left_of_commute hfg.symm]

/-- Some polynomial with roots in `A` kills the first operator. -/
def IsKilledBy (A : Set K) :
    ObjectProperty (Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ)) := fun X ↦
  ∃ p : K[X], p ≠ 0 ∧ (∀ α, p.IsRoot α → α ∈ A) ∧ aeval (X.ρ (.ofAdd 1, 1)) p = 0

/-- On the elements that the second operator fixes, the eigenvalues of the first one lie in `A`. -/
def HasEigenvaluesIn (A : Set K) :
    ObjectProperty (Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ)) := fun X ↦
  ∀ (α : K) (v : X), v ≠ 0 → X.ρ (1, .ofAdd 1) v = v → X.ρ (.ofAdd 1, 1) v = α • v → α ∈ A

variable {X Y Z : Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ)} {A B : Set K}

theorem HasEigenvaluesIn.eq_zero [IsAlgClosed K] (hX : HasEigenvaluesIn B X) (hAB : Disjoint A B)
    {p : K[X]} (hp : p ≠ 0) (hp' : ∀ α, p.IsRoot α → α ∈ A) {v : X} (hv : X.ρ (1, .ofAdd 1) v = v)
    (hv' : aeval (X.ρ (.ofAdd 1, 1)) p v = 0) : v = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, p.natDegree = n := ⟨_, rfl⟩
  induction n generalizing p with
  | zero =>
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 hn
    rw [aeval_C] at hv'
    exact (smul_eq_zero.1 hv').resolve_left (C_ne_zero.1 hp)
  | succ n ih =>
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root p (by
      rw [degree_eq_natDegree hp, hn]
      exact_mod_cast n.succ_ne_zero)
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.2 hα
    have hq : q ≠ 0 := right_ne_zero_of_mul hp
    refine ih hq (fun β hβ ↦ hp' β (root_mul_left_of_isRoot _ hβ)) ?_ (by
      rw [natDegree_mul (X_sub_C_ne_zero α) hq, natDegree_X_sub_C] at hn
      lia)
    by_contra h
    refine hAB.ne_of_mem (hp' α hα) (hX α _ h ?_ ?_) rfl
    · have h₁ : X.ρ (1, .ofAdd 1) ∘ₗ X.ρ (.ofAdd 1, 1) = X.ρ (.ofAdd 1, 1) ∘ₗ X.ρ (1, .ofAdd 1) :=
        (map_mul X.ρ _ _).symm.trans ((congrArg X.ρ (mul_comm _ _)).trans (map_mul X.ρ _ _))
      exact (congr($(comp_aeval_eq h₁ q) v)).trans (congrArg _ hv)
    · rw [map_mul, map_sub, aeval_X, aeval_C] at hv'
      exact sub_eq_zero.1 hv'

theorem IsKilledBy.map_eq_zero [IsAlgClosed K] (hX : IsKilledBy A X) (hY : HasEigenvaluesIn B Y)
    (hAB : Disjoint A B) (g : X ⟶ Y) {v : X} (hv : X.ρ (1, .ofAdd 1) v = v) : g.hom v = 0 := by
  obtain ⟨p, hp, hp', h⟩ := hX
  refine hY.eq_zero hAB hp hp' ?_ ?_
  · exact (congr($(g.hom.isIntertwining' _) v)).symm.trans (congrArg _ hv)
  · exact (congr($(comp_aeval_eq (g.hom.isIntertwining' (.ofAdd 1, 1)) p) v)).symm.trans
      ((congrArg g.hom congr($h v)).trans (map_zero _))

/-- Extensions. -/
theorem IsKilledBy.of_exact {T : ShortComplex (Rep.{1} K (Multiplicative ℕ × Multiplicative ℕ))}
    (hT : T.Exact) (h₁ : IsKilledBy A T.X₁) (h₃ : IsKilledBy A T.X₃) : IsKilledBy A T.X₂ := by
  obtain ⟨p, hp, hp', h⟩ := h₁
  obtain ⟨q, hq, hq', h'⟩ := h₃
  refine ⟨p * q, mul_ne_zero hp hq, fun α hα ↦ (root_mul.1 hα).elim (hp' α) (hq' α),
    LinearMap.ext fun v ↦ ?_⟩
  have hT' : Function.Exact T.f.hom T.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (hT.map (forget₂ (Rep.{1} K _) (ModuleCat.{1} K)))
  obtain ⟨u, hu⟩ := (hT' _).1 ((congr($(comp_aeval_eq
    (T.g.hom.isIntertwining' (.ofAdd 1, 1)) q) v)).trans congr($h' (T.g.hom v)))
  rw [map_mul]
  refine (congrArg (aeval (T.X₂.ρ (.ofAdd 1, 1)) p) hu).symm.trans ?_
  exact (congr($(comp_aeval_eq (T.f.hom.isIntertwining' (.ofAdd 1, 1)) p) u)).symm.trans
    ((congrArg T.f.hom congr($h u)).trans (map_zero _))

end WebsterWilliamson
