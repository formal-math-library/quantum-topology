import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RunDetLine
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Ranked

/-!
# Generators of relative determinants

Let the agreeing pairs of two lattices with bases have coordinates that differ by powers of one
coordinate, with exponents of sum zero.  Then both quotients at a stage have bases over the
parameters, so the relative determinant has a generator.

## Main results

* `SatakeTheory.exists_span_quotient_eq_top`: generators of the quotients.
* `SatakeTheory.exists_bijective_smul_relativeDetLine`: generators of relative determinants.
-/

noncomputable section

universe u

open LanglandsStatement LanglandsSpectral
open LanglandsStatement.RankedDet (IsStage Stage)
open LanglandsStatement.RelativeDet (CommonLattice bijective_toRanked)
open exteriorPower

namespace SatakeTheory

/-- **The quotient by powers of one element of the vectors of a basis** has as many generators over
the parameters as the sum of the exponents. -/
theorem exists_span_quotient_eq_top {R A N : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N] {d n : ℕ}
    (e : Module.Basis (Fin d) A N) {K : Submodule A N} {ϖ : A} (π : A →ₐ[R] R)
    (hπ : ∀ s, π s = 0 → ϖ ∣ s) {m : Fin d → ℕ} (hm : ∀ i, ϖ ^ m i • e i ∈ K)
    (hn : ∑ i, m i = n) : ∃ x : Fin n → N ⧸ K, Submodule.span R (Set.range x) = ⊤ := by
  subst hn
  let x (q : Σ i, Fin (m i)) : N ⧸ K := Submodule.Quotient.mk (ϖ ^ (q.2 : ℕ) • e q.1)
  refine ⟨x ∘ finSigmaFinEquiv.symm, ?_⟩
  rw [EquivLike.range_comp]
  have key (i : Fin d) (t : ℕ) : ∀ (s : A) (j : ℕ), m i ≤ j + t →
      (Submodule.Quotient.mk ((s * ϖ ^ j) • e i) : N ⧸ K) ∈ Submodule.span R (Set.range x) := by
    have h₀ (s : A) (j : ℕ) (hj : m i ≤ j) :
        (Submodule.Quotient.mk ((s * ϖ ^ j) • e i) : N ⧸ K) ∈ Submodule.span R (Set.range x) := by
      rw [(Submodule.Quotient.mk_eq_zero K).2 (by
        rw [← Nat.sub_add_cancel hj, pow_add, ← mul_assoc, mul_smul]
        exact K.smul_mem _ (hm i))]
      exact zero_mem _
    induction t with
    | zero => exact h₀
    | succ t ih =>
      intro s j hj
      by_cases hj' : m i ≤ j
      · exact h₀ s j hj'
      obtain ⟨t', ht'⟩ := hπ (s - algebraMap R A (π s)) (by simp)
      have e₁ : (s * ϖ ^ j) • e i = π s • (ϖ ^ j • e i) + (t' * ϖ ^ (j + 1)) • e i := by
        rw [← algebraMap_smul A (π s), smul_smul, ← add_smul]
        exact congrArg (· • e i) (by linear_combination ϖ ^ j * ht')
      rw [e₁, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, j, not_le.1 hj'⟩, rfl⟩))
        (ih t' (j + 1) (by omega))
  refine top_unique fun v _ => ?_
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective K v
  rw [← e.sum_repr v, ← Submodule.mkQ_apply, map_sum]
  refine sum_mem fun i _ => ?_
  have h := key i (m i) (e.repr v i) 0 (by omega)
  rwa [pow_zero, mul_one] at h

/-- **The top exterior power has a generator** if the module has as many generators as its rank. -/
theorem bijective_smul_ιMulti {R Q : Type u} [CommRing R] [AddCommGroup Q] [Module R Q]
    [Module.Finite R Q] [Module.Projective R Q] {n : ℕ}
    (hQ : ∀ p, Module.rankAtStalk (R := R) Q p = n) {x : Fin n → Q}
    (hx : Submodule.span R (Set.range x) = ⊤) :
    Function.Bijective fun r : R => r • ιMulti R n x := by
  have := invertible_topPower hQ
  refine Module.Invertible.bijective_of_surjective (f := LinearMap.toSpanSingleton R _ _) ?_
  rw [← LinearMap.range_eq_top, LinearMap.range_toSpanSingleton]
  refine top_unique ((ιMulti_span R n Q).ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨v, rfl⟩
  let L := Fintype.linearCombination R x
  have hL : Function.Surjective L :=
    LinearMap.range_eq_top.1 ((Fintype.range_linearCombination R x).trans hx)
  choose a ha using fun i => hL (v i)
  have h := congrArg (exteriorPower.map n L) (ιMulti_eq_det_smul (Pi.basisFun R (Fin n)) a)
  rw [map_smul, map_apply_ιMulti, map_apply_ιMulti, show L ∘ a = v from funext ha,
    show L ∘ Pi.basisFun R (Fin n) = x from funext fun i => by simp [L]] at h
  exact Submodule.mem_span_singleton.2 ⟨_, h.symm⟩

/-- The maps between two modules with generators have a generator. -/
theorem exists_bijective_smul_linearMap {R P Q : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] {x : P} (hx : Function.Bijective fun r : R => r • x) {y : Q}
    (hy : Function.Bijective fun r : R => r • y) :
    ∃ φ : P →ₗ[R] Q, Function.Bijective fun r : R => r • φ := by
  let e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton R P x) hx
  let E := (LinearMap.ringLmapEquivSelf R R Q).symm ≪≫ₗ e.congrLeft Q R
  have h (r : R) : r • E y = E (r • y) := (map_smul E r y).symm
  exact ⟨E y, funext h ▸ E.bijective.comp hy⟩

/-- A module with a bijection to one with a generator has a generator. -/
theorem exists_bijective_smul_of_bijective {R P Q : Type*} [CommRing R] [AddCommMonoid P]
    [Module R P] [AddCommMonoid Q] [Module R Q] {f : P →ₗ[R] Q} (hf : Function.Bijective f) {y : Q}
    (hy : Function.Bijective fun r : R => r • y) :
    ∃ x : P, Function.Bijective fun r : R => r • x := by
  obtain ⟨x, rfl⟩ := hf.2 y
  refine ⟨x, (Function.Bijective.of_comp_iff' hf _).1 ?_⟩
  rwa [show f ∘ (fun r : R => r • x) = fun r => r • f x from funext fun r => map_smul f r x]

section Lattices

variable {R A N₀ N₁ : Type u} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup N₀]
  [Module A N₀] [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁] [Module A N₁] [Module R N₁]
  [IsScalarTower R A N₁] {J : Ideal A} {Γ : Submodule A (N₀ × N₁)}
  (hΓ₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0) (hΓ₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0)
  (hdir : ∀ s t : Stage R J Γ, ∃ u : Stage R J Γ, u.1.1 ≤ s.1.1 ∧ u.1.1 ≤ t.1.1)
  {I : Ideal A} (hI : ∃ a, I ^ a ≤ J)
  (hcof : ∀ L : CommonLattice R I Γ, ∃ s : Stage R J Γ, s.1.1 ≤ L.pairs)
include hΓ₀ hΓ₁ hdir hI hcof

/-- **The relative determinant has a generator** if both quotients at a stage have as many
generators as their rank. -/
theorem exists_bijective_smul_relativeDetLine (s : Stage R J Γ)
    {x₀ : Fin s.1.2 → N₀ ⧸ s.1.1.map (LinearMap.fst A N₀ N₁)}
    (h₀ : Submodule.span R (Set.range x₀) = ⊤)
    {x₁ : Fin s.1.2 → N₁ ⧸ s.1.1.map (LinearMap.snd A N₀ N₁)}
    (h₁ : Submodule.span R (Set.range x₁) = ⊤) :
    ∃ ω : relativeDetLine R I Γ, Function.Bijective fun r : R => r • ω := by
  have h := s.2.2
  have := h.1.1
  have := h.1.2.1
  have := h.2.1.1
  have := h.2.1.2.1
  have h := exists_bijective_smul_linearMap (R := R)
    (P := ⋀[R]^s.1.2 (N₀ ⧸ s.1.1.map (LinearMap.fst A N₀ N₁)))
    (Q := ⋀[R]^s.1.2 (N₁ ⧸ s.1.1.map (LinearMap.snd A N₀ N₁)))
    (bijective_smul_ιMulti h.1.2.2 h₀) (bijective_smul_ιMulti h.2.1.2.2 h₁)
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ω, hω⟩ := exists_bijective_smul_of_bijective (P := rankedDetLine R J Γ)
    (bijective_atStage hΓ₀ hΓ₁ hdir s) hφ
  exact exists_bijective_smul_of_bijective (P := relativeDetLine R I Γ)
    (bijective_toRanked hI hΓ₀ hΓ₁ hdir hcof ⟨s⟩) hω

/-- **Two lattices whose coordinates differ by powers of a coordinate**, with exponents of sum zero:
their relative determinant has a generator. -/
theorem exists_bijective_smul_of_coordinates {A' : Type u} [CommRing A'] {d M : ℕ}
    (hK : IsStage R J Γ (powerStage J Γ M) (d * M)) (e₀ : Module.Basis (Fin d) A N₀)
    (e₁ : Module.Basis (Fin d) A N₁) {w : Fin d → ℤ} (hw : ∑ i, w i = 0) (hM : ∀ i, 0 ≤ M + w i)
    {ϖ : A} (hJ : J = Ideal.span {ϖ}) (π : A →ₐ[R] R) (hπ : ∀ s, π s = 0 → ϖ ∣ s) {ρ : A →+* A'}
    {z : A'ˣ} (hz : ρ ϖ = z) (hΓ : ∀ p, p ∈ Γ ↔ ∀ i,
      ρ (e₀.repr p.1 i) * (z ^ w i : A'ˣ) = ρ (e₁.repr p.2 i)) :
    ∃ ω : relativeDetLine R I Γ, Function.Bijective fun r : R => r • ω := by
  let m (i : Fin d) : ℕ := (M + w i).toNat
  have hm (i : Fin d) : (m i : ℤ) = M + w i := Int.toNat_of_nonneg (hM i)
  have hpair (i : Fin d) : (ϖ ^ M • e₀ i, ϖ ^ m i • e₁ i) ∈ powerStage J Γ M := by
    refine ⟨(hΓ _).2 fun j => ?_, ?_⟩
    · rw [map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, e₀.repr_self, e₁.repr_self]
      by_cases hj : i = j
      · subst hj
        rw [Finsupp.single_eq_same, smul_eq_mul, mul_one, smul_eq_mul, mul_one, map_pow, map_pow,
          hz, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
          ← Units.val_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add, hm]
      · rw [Finsupp.single_eq_of_ne (Ne.symm hj)]
        simp
    · rw [hJ, Ideal.span_singleton_pow]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial
  have hsum : ∑ i, m i = d * M := by
    have h : ((∑ i, m i : ℕ) : ℤ) = d * M := by
      rw [Nat.cast_sum, Finset.sum_congr rfl fun i _ => hm i, Finset.sum_add_distrib, hw]
      simp
    exact_mod_cast h
  let s : Stage R J Γ := ⟨(powerStage J Γ M, d * M), hK⟩
  have h₀ := exists_span_quotient_eq_top (n := s.1.2) e₀
    (K := s.1.1.map (LinearMap.fst A N₀ N₁)) π hπ (m := fun _ => M)
    (fun i => ⟨_, hpair i, rfl⟩) (by simp [s])
  have h₁ := exists_span_quotient_eq_top (n := s.1.2) e₁
    (K := s.1.1.map (LinearMap.snd A N₀ N₁)) π hπ (fun i => ⟨_, hpair i, rfl⟩) hsum
  exact exists_bijective_smul_relativeDetLine hΓ₀ hΓ₁ hdir hI hcof s h₀.choose_spec h₁.choose_spec

end Lattices

end SatakeTheory

end
