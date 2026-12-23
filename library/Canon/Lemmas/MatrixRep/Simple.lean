/-
Irreducible matrix representations of simple Artinian algebras, of finite-dimensional prime
algebras and of finite-dimensional semisimple algebras; classes and kernels.
-/
import Canon.Lemmas.MatrixRep.Kernel
import Canon.Lemmas.MatrixRep.Module
import Canon.Lemmas.Unicity.PrimeSimple
import Canon.Lemmas.Unicity.SimpleFibre
import Canon.RingTheory.PrimeRing
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Central.Matrix
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Matrix

/-!
# Irreducible representations of simple Artinian algebras

A simple Artinian algebra has at most one class of irreducible matrix representations, because
its simple modules are all isomorphic.  For the algebra of `n × n` matrices over the field the
class is that of the identity representation.  Over an algebraically closed field, two irreducible
matrix representations have the same class exactly when they have the same kernel, and a prime
algebra of finite dimension has exactly one class of irreducible representations, the square of
whose dimension is the dimension of the algebra.  A semisimple algebra of finite dimension has
finitely many classes, one for each matrix factor of its Wedderburn-Artin decomposition, and the
squares of their dimensions add up to the dimension of the algebra.
-/

namespace MatrixRep

namespace Irrep

variable {k : Type*} [Field k]

/-- A simple Artinian algebra has at most one class of irreducible matrix representations. -/
theorem subsingleton_of_isSimpleRing {R : Type*} [Ring R] [Algebra k R] [IsSimpleRing R]
    [IsArtinianRing R] : Subsingleton (Irrep k R) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨n₁, ρ₁, h₁, rfl⟩ := exists_mk_eq x
  obtain ⟨n₂, ρ₂, h₂, rfl⟩ := exists_mk_eq y
  rw [mk_eq_mk_iff_nonempty_linearEquiv]
  have s₁ : IsSimpleModule R (asModule ρ₁) := (isIrreducible_iff_isSimpleModule ρ₁).mp h₁
  have s₂ : IsSimpleModule R (asModule ρ₂) := (isIrreducible_iff_isSimpleModule ρ₂).mp h₂
  let e₁ := LinearEquiv.ofInjective
    (LinearMap.inl R (asModule ρ₁) (asModule ρ₂)) LinearMap.inl_injective
  let e₂ := LinearEquiv.ofInjective
    (LinearMap.inr R (asModule ρ₁) (asModule ρ₂)) LinearMap.inr_injective
  have t₁ := IsSimpleModule.congr e₁.symm
  have t₂ := IsSimpleModule.congr e₂.symm
  obtain ⟨e⟩ := IsSimpleRing.isIsotypic R (asModule ρ₁ × asModule ρ₂)
    (LinearMap.range (LinearMap.inr R (asModule ρ₁) (asModule ρ₂)))
    (LinearMap.range (LinearMap.inl R (asModule ρ₁) (asModule ρ₂)))
  exact ⟨e₁.trans (e.trans e₂.symm)⟩

/-- The algebra of `n × n` matrices over a field has at most one class of irreducible matrix
representations. -/
theorem subsingleton_matrix {n : ℕ} : Subsingleton (Irrep k (Matrix (Fin n) (Fin n) k)) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨fun x _ => ?_⟩
    obtain ⟨n₁, ρ₁, h₁, rfl⟩ := exists_mk_eq x
    have : Nonempty (Fin n₁) := ⟨⟨0, h₁.1⟩⟩
    have h1 : ρ₁ 1 = ρ₁ 0 := congrArg ρ₁ (Subsingleton.elim 1 0)
    rw [map_one, map_zero] at h1
    exact absurd h1 one_ne_zero
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have : IsArtinianRing (Matrix (Fin n) (Fin n) k) := IsArtinianRing.of_finite k _
    exact subsingleton_of_isSimpleRing

/-- Every class of irreducible representations of the algebra of `n × n` matrices, `n > 0`, is
the class of the identity representation. -/
theorem eq_mk_id_of_matrix {n : ℕ} (hn : 0 < n) (x : Irrep k (Matrix (Fin n) (Fin n) k)) :
    x = mk (AlgHom.id k (Matrix (Fin n) (Fin n) k))
      (isIrreducible_of_surjective _ hn Function.surjective_id) :=
  subsingleton_matrix.elim _ _

section Kernel

variable {k : Type*} {R : Type*} [Field k] [Ring R] [Algebra k R]

/-- Over an algebraically closed field, two irreducible matrix representations, of any
dimensions, have the same class exactly when they have the same kernel. -/
theorem mk_eq_mk_iff_ker_eq [IsAlgClosed k] {n₁ n₂ : ℕ}
    {ρ₁ : R →ₐ[k] Matrix (Fin n₁) (Fin n₁) k} {ρ₂ : R →ₐ[k] Matrix (Fin n₂) (Fin n₂) k}
    (h₁ : IsIrreducible ρ₁) (h₂ : IsIrreducible ρ₂) :
    mk ρ₁ h₁ = mk ρ₂ h₂ ↔
      RingHom.ker (ρ₁ : R →+* Matrix (Fin n₁) (Fin n₁) k) =
        RingHom.ker (ρ₂ : R →+* Matrix (Fin n₂) (Fin n₂) k) := by
  constructor
  · intro h
    have hn : n₁ = n₂ := congrArg Sigma.fst h
    subst hn
    obtain ⟨x, hx⟩ := (mk_eq_mk_iff h₁ h₂).mp h
    ext a
    rw [RingHom.mem_ker, RingHom.mem_ker, AlgHom.coe_toRingHom, AlgHom.coe_toRingHom, hx a]
    constructor
    · intro h0
      have h1 := congrArg
        (fun M => ((x⁻¹ : GL (Fin n₁) k) : Matrix (Fin n₁) (Fin n₁) k) * M *
          (x : Matrix (Fin n₁) (Fin n₁) k)) h0
      simp only [mul_zero, zero_mul] at h1
      rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul,
        mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one] at h1
      exact h1
    · intro h0
      rw [h0, mul_zero, zero_mul]
  · intro hker
    rw [mk_eq_mk_iff_nonempty_linearEquiv]
    have hsurj : Function.Surjective (ρ₁ : R →+* Matrix (Fin n₁) (Fin n₁) k) :=
      ((isIrreducible_iff_surjective ρ₁).mp h₁).2
    have : Nonempty (Fin n₁) := ⟨⟨0, h₁.1⟩⟩
    let e := RingHom.quotientKerEquivOfSurjective hsurj
    have : IsSimpleRing (R ⧸ RingHom.ker (ρ₁ : R →+* Matrix (Fin n₁) (Fin n₁) k)) :=
      IsSimpleRing.of_ringEquiv e.symm inferInstance
    have : IsArtinianRing (Matrix (Fin n₁) (Fin n₁) k) := IsArtinianRing.of_finite k _
    have : IsArtinianRing (R ⧸ RingHom.ker (ρ₁ : R →+* Matrix (Fin n₁) (Fin n₁) k)) :=
      e.symm.isArtinianRing
    have s₁ : IsSimpleModule R (asModule ρ₁) := (isIrreducible_iff_isSimpleModule ρ₁).mp h₁
    have s₂ : IsSimpleModule R (asModule ρ₂) := (isIrreducible_iff_isSimpleModule ρ₂).mp h₂
    refine Unicity.nonempty_linearEquiv_of_isSimpleRing_quotient
      (RingHom.ker (ρ₁ : R →+* Matrix (Fin n₁) (Fin n₁) k)) (M := asModule ρ₁)
      (M' := asModule ρ₂) (fun a ha m => ?_) (fun a ha m => ?_)
    · rw [asModule.smul_def, show ρ₁ a = 0 from ha]
      exact Matrix.zero_mulVec _
    · rw [hker] at ha
      rw [asModule.smul_def, show ρ₂ a = 0 from ha]
      exact Matrix.zero_mulVec _

/-- A prime algebra of finite dimension over an algebraically closed field has exactly one class
of irreducible matrix representations, and the square of its dimension is the dimension of the
algebra (Wedderburn). -/
theorem existsUnique_of_isPrimeRing_of_finiteDimensional [IsAlgClosed k] [FiniteDimensional k R]
    (hR : IsPrimeRingB R) :
    ∃ x : Irrep k R, (∀ y : Irrep k R, y = x) ∧ x.dim ^ 2 = Module.finrank k R := by
  have := hR.1
  have hsimple : IsSimpleRing R := Unicity.isSimpleRing_of_prime_of_finiteDimensional k hR.2
  have : IsArtinianRing R := IsArtinianRing.of_finite k R
  obtain ⟨n, hn, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed k R
  refine ⟨mk (e : R →ₐ[k] Matrix (Fin n) (Fin n) k)
    (isIrreducible_of_surjective _ (Nat.pos_of_ne_zero hn.out) e.surjective),
    fun y => subsingleton_of_isSimpleRing.elim _ _, ?_⟩
  show n ^ 2 = Module.finrank k R
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_matrix, Module.finrank_self, Fintype.card_fin]
  ring

end Kernel

section Semisimple

variable (k : Type*) (R : Type*) [Field k] [IsAlgClosed k] [Ring R] [Algebra k R]

/-- Over an algebraically closed field, a semisimple algebra of finite dimension has finitely
many classes of irreducible matrix representations, and the squares of their dimensions add up
to the dimension of the algebra. -/
theorem exists_equiv_fin_sum_dim_sq [FiniteDimensional k R] [IsSemisimpleRing R] :
    ∃ (n : ℕ) (f : Fin n ≃ Irrep k R), ∑ i, (f i).dim ^ 2 = Module.finrank k R := by
  classical
  obtain ⟨n, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k R
  let π : ∀ i, R →ₐ[k] Matrix (Fin (d i)) (Fin (d i)) k := fun i =>
    (Pi.evalAlgHom k (fun i => Matrix (Fin (d i)) (Fin (d i)) k) i).comp
      (e : R →ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) k)
  have hπ_apply : ∀ i a, π i a = e a i := fun i a => rfl
  have hdpos : ∀ i, 0 < d i := fun i => Nat.pos_of_ne_zero (hd i).out
  have hπs : ∀ i, Function.Surjective (π i) := by
    intro i M
    refine ⟨e.symm (Pi.single i M), ?_⟩
    rw [hπ_apply, AlgEquiv.apply_symm_apply, Pi.single_eq_same]
  have hπ : ∀ i, IsIrreducible (π i) := fun i =>
    isIrreducible_of_surjective _ (hdpos i) (hπs i)
  have hinj : Function.Injective fun i => mk (π i) (hπ i) := by
    intro i j hij
    have hker := (mk_eq_mk_iff_ker_eq (hπ i) (hπ j)).mp hij
    by_contra hne
    have : Nonempty (Fin (d j)) := ⟨⟨0, hdpos j⟩⟩
    have h1 : e.symm (Pi.single j 1) ∈
        RingHom.ker (π i : R →+* Matrix (Fin (d i)) (Fin (d i)) k) := by
      rw [RingHom.mem_ker]
      change π i _ = 0
      rw [hπ_apply, AlgEquiv.apply_symm_apply, Pi.single_eq_of_ne hne]
    rw [hker, RingHom.mem_ker] at h1
    change π j _ = 0 at h1
    rw [hπ_apply, AlgEquiv.apply_symm_apply, Pi.single_eq_same] at h1
    exact one_ne_zero h1
  have hsurj : Function.Surjective fun i => mk (π i) (hπ i) := by
    intro x
    obtain ⟨m, ρ, hρ, rfl⟩ := exists_mk_eq x
    have hρs := ((isIrreducible_iff_surjective ρ).1 hρ).2
    have hm : 0 < m := hρ.1
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    -- the images of the central idempotents
    let p : Fin n → Matrix (Fin m) (Fin m) k := fun i => ρ (e.symm (Pi.single i 1))
    have hsum : ∑ i, p i = 1 := by
      have h1 : ∑ i, (Pi.single i 1 : Π i, Matrix (Fin (d i)) (Fin (d i)) k) = 1 :=
        Finset.univ_sum_single 1
      rw [← map_sum, ← map_sum, h1, map_one, map_one]
    obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
      by_contra hall
      rw [Finset.sum_congr rfl fun i _ => not_not.mp fun hi => hall ⟨i, hi⟩,
        Finset.sum_const_zero] at hsum
      exact zero_ne_one hsum
    have hcentral : p i ∈ Subalgebra.center k (Matrix (Fin m) (Fin m) k) := by
      rw [Subalgebra.mem_center_iff]
      intro M
      obtain ⟨a, rfl⟩ := hρs M
      change ρ a * ρ (e.symm (Pi.single i 1)) = ρ (e.symm (Pi.single i 1)) * ρ a
      rw [← map_mul, ← map_mul]
      congr 1
      apply e.injective
      rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
      ext j : 1
      by_cases hj : j = i
      · subst hj
        simp
      · simp [Pi.single_eq_of_ne hj]
    obtain ⟨c, hc⟩ := (Algebra.IsCentral.mem_center_iff k).mp hcentral
    have hidem : p i * p i = p i := by
      change ρ _ * ρ _ = ρ _
      rw [← map_mul, ← map_mul, ← Pi.single_mul, mul_one]
    have hp1 : p i = 1 := by
      rw [hc] at hidem hi
      rw [← map_mul] at hidem
      have hcc : c * c = c := (algebraMap k (Matrix (Fin m) (Fin m) k)).injective hidem
      have hc0 : c ≠ 0 := by
        rintro rfl
        exact hi (map_zero _)
      have hc1 : c = 1 := mul_left_cancel₀ hc0 (hcc.trans (mul_one c).symm)
      rw [hc, hc1, map_one]
    have hker : RingHom.ker (π i : R →+* Matrix (Fin (d i)) (Fin (d i)) k) ≤
        RingHom.ker (ρ : R →+* Matrix (Fin m) (Fin m) k) := by
      intro a ha
      rw [RingHom.mem_ker] at ha ⊢
      change π i a = 0 at ha
      change ρ a = 0
      rw [hπ_apply] at ha
      have h2 : e.symm (Pi.single i 1) * a = 0 := by
        apply e.injective
        rw [map_mul, AlgEquiv.apply_symm_apply, map_zero]
        ext j : 1
        by_cases hj : j = i
        · subst hj
          simp [ha]
        · simp [Pi.single_eq_of_ne hj]
      have h3 : p i * ρ a = 0 := by
        change ρ _ * ρ a = 0
        rw [← map_mul, h2, map_zero]
      rwa [hp1, one_mul] at h3
    refine ⟨i, ?_⟩
    exact (mk_eq_mk_iff_nonempty_linearEquiv (hπ i) hρ).2
      (nonempty_linearEquiv_of_surjective_of_ker_le (hdpos i) (hπs i) hρ hker)
  refine ⟨n, Equiv.ofBijective (fun i => mk (π i) (hπ i)) ⟨hinj, hsurj⟩, ?_⟩
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (mk (π i) (hπ i)).dim ^ 2 = _
  rw [dim_mk, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]

end Semisimple

end Irrep

end MatrixRep
