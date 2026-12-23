/-
Bases adapted to the kernels of the powers of a nilpotent endomorphism.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Lattice.Basic
import Mathlib.Algebra.Module.Lattice

/-!
# The kernels of the powers of a nilpotent endomorphism

Over a principal ideal domain the kernels of the powers of a nilpotent endomorphism of a finite free
module are spanned by members of one basis. So a lattice at a place that a nilpotent endomorphism
keeps has a basis of this kind.

## Main results

* `Module.End.exists_basis_ker_pow`
* `Module.End.exists_lattice_basis_ker_pow`
-/

open Module

/-- The kernels of the powers of a nilpotent endomorphism are spanned by members of one basis. -/
theorem Module.End.exists_basis_ker_pow {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {M : Type*} [AddCommGroup M] [Module R M] [Module.Free R M]
    [Module.Finite R M] {N : Module.End R M} (hN : IsNilpotent N) :
    ∃ (n : ℕ) (b : Basis (Fin n) R M), ∀ m v i, (N ^ m) v = 0 → (N ^ m) (b i) ≠ 0 →
      b.repr v i = 0 := by
  induction h : finrank R M using Nat.strong_induction_on generalizing M with
  | _ r ih =>
  subst h
  rcases subsingleton_or_nontrivial M with _ | _
  · exact ⟨0, Basis.empty M, fun _ _ i ↦ i.elim0⟩
  let W := LinearMap.ker N
  have hW : W ≤ W.comap N := fun v hv ↦ by
    rw [Submodule.mem_comap, LinearMap.mem_ker.1 hv]
    exact zero_mem _
  have hQ : Module.IsTorsionFree R (M ⧸ W) := .of_smul_eq_zero fun a v hv ↦ by
    obtain ⟨v, rfl⟩ := W.mkQ_surjective v
    rw [← map_smul] at hv
    have h₁ : a • N v = 0 := by
      rw [← map_smul]
      exact LinearMap.mem_ker.1 ((Submodule.Quotient.mk_eq_zero W).1 hv)
    exact (smul_eq_zero.1 h₁).imp_right fun h ↦
      (Submodule.Quotient.mk_eq_zero W).2 (LinearMap.mem_ker.2 h)
  have hpow (m : ℕ) (v : M) : ((W.mapQ W N hW) ^ m) (W.mkQ v) = W.mkQ ((N ^ m) v) := by
    induction m generalizing v with
    | zero => rfl
    | succ m hm =>
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ← hm]
      rfl
  have hW0 : W ≠ ⊥ := fun h ↦ by
    obtain ⟨m, hm⟩ := hN
    have hinj : Function.Injective (N ^ m) := by
      rw [Module.End.coe_pow]
      exact (LinearMap.ker_eq_bot.1 h).iterate m
    obtain ⟨v, hv⟩ := exists_ne (0 : M)
    exact hv (hinj (by rw [hm]; rfl))
  have hlt : finrank R (M ⧸ W) < finrank R M := by
    have h₁ := Submodule.finrank_quotient_add_finrank W
    have h₂ : 0 < finrank R W := by
      have : Nontrivial W := (Submodule.nontrivial_iff_ne_bot).2 hW0
      exact Module.finrank_pos
    omega
  obtain ⟨q, b, hb⟩ := ih _ hlt (N := W.mapQ W N hW) (by
    obtain ⟨m, hm⟩ := hN
    refine ⟨m, LinearMap.ext fun v ↦ ?_⟩
    obtain ⟨v, rfl⟩ := W.mkQ_surjective v
    rw [hpow, hm]
    rfl) rfl
  let c := (Module.finBasis R W).sumQuot b
  have hc (m v) (i : Fin (finrank R W) ⊕ Fin q) (hv : (N ^ m) v = 0) (hi : (N ^ m) (c i) ≠ 0) :
      c.repr v i = 0 := by
    cases m with
    | zero => rw [show v = 0 from hv, map_zero, Finsupp.zero_apply]
    | succ m =>
      rw [pow_succ', Module.End.mul_apply] at hv hi
      rcases i with i | j
      · refine (hi ?_).elim
        have h : N (c (Sum.inl i)) = 0 := by
          rw [Basis.sumQuot_inl]
          exact LinearMap.mem_ker.1 (Module.finBasis R W i).2
        rw [← Module.End.mul_apply, ← pow_succ', pow_succ, Module.End.mul_apply, h, map_zero]
      · rw [Basis.sumQuot_repr_inr]
        refine hb m _ j ?_ fun h ↦ hi ?_
        · exact (hpow m v).trans ((Submodule.Quotient.mk_eq_zero W).2 (LinearMap.mem_ker.2 hv))
        · have h' : W.mkQ (c (Sum.inr j)) = b j := Basis.sumQuot_inr _ _ _
          rw [← h', hpow] at h
          exact LinearMap.mem_ker.1 ((Submodule.Quotient.mk_eq_zero W).1 h)
  refine ⟨_, c.reindex finSumFinEquiv, fun m v i hv hi ↦ ?_⟩
  rw [Basis.repr_reindex_apply]
  exact hc m v _ hv (by rwa [Basis.reindex_apply] at hi)

/-- Over a principal ideal domain with fraction field `K` the lattice of a basis that a nilpotent
endomorphism keeps has a basis that spans the kernels of its powers. -/
theorem Module.End.exists_lattice_basis_ker_pow {K V R ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Algebra R K]
    [IsFractionRing R K] [Finite ι] (b : Basis ι K V) {N : Module.End K V} (hN : IsNilpotent N)
    (hNb : ∀ v, (∀ i, b.repr v i ∈ (algebraMap R K).range) →
      ∀ i, b.repr (N v) i ∈ (algebraMap R K).range) :
    ∃ (n : ℕ) (b' : Basis (Fin n) K V), (∀ v, (∀ i, b'.repr v i ∈ (algebraMap R K).range) ↔
        ∀ i, b.repr v i ∈ (algebraMap R K).range) ∧
      ∀ m v i, (N ^ m) v = 0 → (N ^ m) (b' i) ≠ 0 → b'.repr v i = 0 := by
  let _ := Module.compHom V (algebraMap R K)
  have _ : IsScalarTower R K V := .of_algebraMap_smul fun _ _ => rfl
  let M : Submodule R V := Submodule.span R (Set.range b)
  have hMb : ∀ v, v ∈ M ↔ ∀ i, b.repr v i ∈ (algebraMap R K).range := fun v =>
    b.mem_span_iff_repr_mem R v
  have hM : Submodule.IsLattice K M :=
    ⟨Submodule.fg_span (Set.finite_range b), by rw [Submodule.span_span_of_tower, b.span_eq]⟩
  have := Module.IsTorsionFree.trans_faithfulSMul R K V
  let N' : Module.End R M := (N.restrictScalars R).restrict fun v hv ↦
    (hMb _).2 (hNb v ((hMb v).1 hv))
  have hpow (m : ℕ) (v : M) : (((N' ^ m) v : M) : V) = (N ^ m) v := by
    induction m generalizing v with
    | zero => rfl
    | succ m hm =>
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, hm]
      rfl
  obtain ⟨n, b₀, h₀⟩ := Module.End.exists_basis_ker_pow (N := N') (by
    obtain ⟨m, hm⟩ := hN
    exact ⟨m, LinearMap.ext fun v ↦ Subtype.ext (by rw [hpow, hm]; rfl)⟩)
  have hb₀ : ∀ (v : M) i, (b₀.extendOfIsLattice K).repr (v : V) i =
      algebraMap R K (b₀.repr v i) := fun v i => by
    have h : (v : V) = ∑ i, algebraMap R K (b₀.repr v i) • b₀.extendOfIsLattice K i := by
      conv_lhs => rw [← b₀.sum_repr v, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Basis.extendOfIsLattice_apply]; rfl
    rw [h, Basis.repr_sum_self]
  refine ⟨n, b₀.extendOfIsLattice K, fun v ↦ ?_, fun m v i hv hi ↦ ?_⟩
  · rw [← hMb]
    refine ⟨fun h => ?_, fun h i => hb₀ ⟨v, h⟩ i ▸ ⟨_, rfl⟩⟩
    rw [← (b₀.extendOfIsLattice K).sum_repr v]
    refine M.sum_mem fun i _ => ?_
    obtain ⟨r, hr⟩ := h i
    rw [← hr, Basis.extendOfIsLattice_apply]
    exact M.smul_mem r (b₀ i).2
  · obtain ⟨a, ha⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
      fun i => b.repr v i
    have hav : algebraMap R K a • v ∈ M := (hMb _).2 fun i => by
      obtain ⟨r, hr⟩ := ha i
      exact ⟨r, by rw [hr, map_smul, Finsupp.smul_apply, algebraMap_smul]⟩
    have h1 := hb₀ ⟨_, hav⟩ i
    rw [h₀ m ⟨_, hav⟩ i (Subtype.ext (by rw [hpow, map_smul, hv, smul_zero]; rfl)) fun h ↦ hi (by
      rw [Basis.extendOfIsLattice_apply, ← hpow, h]; rfl), map_zero, map_smul,
      Finsupp.smul_apply, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left (by simp)
