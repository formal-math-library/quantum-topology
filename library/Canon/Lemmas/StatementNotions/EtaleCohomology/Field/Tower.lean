/-
Étale cohomology of units: towers of cyclic extensions, and transfer.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.Field.Cyclic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.GroupTheory.Sylow

/-!
# Classes of the cohomology of units that die in a Galois extension

Let `M / L` be a finite Galois extension of fields with surjective norms. A Galois extension of
prime power degree is a tower of cyclic extensions, so a class of `L` that dies in `M` vanishes in
the fixed field of every Sylow subgroup; by transfer it is killed by numbers without a common prime
factor, and so it is `0`.

## Main results

* `EtaleCohomology.FlasqueComplex.exists_d_eq_finrank_nsmul`: transfer.
* `EtaleCohomology.UnitsResolution.exists_d_eq_of_isGalois`.
-/

universe u

open Function Module

namespace StatementNotions.EtaleCohomology

/-- Norms are surjective for all finite extensions of finite extensions of `L`. -/
def HasSurjectiveNorms (L : Type u) [Field L] : Prop :=
  ∀ (F M : Type u) [Field F] [Field M] [Algebra L F] [Algebra F M] [FiniteDimensional L F]
    [FiniteDimensional F M], Surjective (Algebra.norm F : M → F)

/-- Surjective norms pass to finite extensions. -/
theorem HasSurjectiveNorms.of_finiteDimensional {L : Type u} [Field L] (hL : HasSurjectiveNorms L)
    (F : Type u) [Field F] [Algebra L F] [FiniteDimensional L F] : HasSurjectiveNorms F := by
  intro F' M _ _ _ _ _ _
  let : Algebra L F' := ((algebraMap F F').comp (algebraMap L F)).toAlgebra
  have : IsScalarTower L F F' := .of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional L F' := .trans L F F'
  exact hL F' M

/-- **Transfer**: a class that dies in an extension is killed by its degree. -/
theorem FlasqueComplex.exists_d_eq_finrank_nsmul {k : Type u} [CommRing k] (J : FlasqueComplex k)
    {n : ℕ} {L F : Type u} (M : Type u) [Field L] [Field F] [Field M] [Algebra k L] [Algebra k F]
    [Algebra k M] [Algebra L F] [Algebra L M] [Algebra F M] [IsScalarTower k L F]
    [IsScalarTower k L M] [IsScalarTower L F M] [FiniteDimensional L M] [IsGalois L M]
    {x : J.obj (n + 1) L} {y : J.obj n F}
    (hy : J.d n F y = J.map (n + 1) (IsScalarTower.toAlgHom k L F) x) :
    ∃ y, J.d n L y = finrank L F • x := by
  have : FiniteDimensional L F := .left L F M
  have := Algebra.isSeparable_tower_bot_of_isSeparable L F M
  have := etale_of_isSeparable L M
  obtain ⟨z, hz⟩ := J.exists_map_eq_of_galoisAction (F := L) (M := M) n
    (x := ∑ τ : F →ₐ[L] M, J.map n (τ.restrictScalars k) y) fun σ => by
      rw [map_sum]
      exact Fintype.sum_bijective (fun τ => (σ : M →ₐ[L] M).comp τ)
        (Finite.injective_iff_bijective.1 fun τ τ' h =>
          AlgHom.ext fun a => σ.injective (DFunLike.congr_fun h a)) _ _ fun τ =>
        (J.map_comp n ((σ : M →ₐ[L] M).restrictScalars k) (τ.restrictScalars k) y).symm
  refine ⟨z, J.map_algebraMap_injective (n + 1) (S := M) ?_⟩
  have h : ∀ τ : F →ₐ[L] M, J.d n M (J.map n (τ.restrictScalars k) y) =
      J.map (n + 1) (IsScalarTower.toAlgHom k L M) x := fun τ => by
    rw [J.d_map, hy, ← J.map_comp]
    congr 2
    exact AlgHom.ext fun a => τ.commutes a
  rw [← J.d_map, hz, map_sum, Finset.sum_congr rfl fun τ _ => h τ, Finset.sum_const, map_nsmul,
    Finset.card_univ, AlgHom.card_of_splits]
  intro a
  rw [← minpoly.algebraMap_eq (algebraMap F M).injective]
  exact Normal.splits inferInstance _

namespace UnitsResolution

variable {k : Type u} [CommRing k] (J : UnitsResolution k) {n : ℕ}

/-- A class that dies in a Galois extension of prime power degree vanishes. -/
theorem exists_d_eq_of_finrank_eq_pow
    (hV : ∀ i < n, ∀ (M : Type u) [Field M] [Algebra k M], HasSurjectiveNorms M →
      ∀ x : J.obj (i + 1) M, J.d (i + 1) M x = 0 → ∃ y, J.d i M y = x)
    {L : Type u} [Field L] [Algebra k L] (hL : HasSurjectiveNorms L) {x : J.obj (n + 1) L}
    {p : ℕ} (hp : p.Prime) {m : ℕ} : ∀ (M : Type u) [Field M] [Algebra k M] [Algebra L M]
      [IsScalarTower k L M] [FiniteDimensional L M] [IsGalois L M], finrank L M = p ^ m →
      ∀ y : J.obj n M, J.d n M y = J.map (n + 1) (IsScalarTower.toAlgHom k L M) x →
      ∃ y, J.d n L y = x := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro M _ _ _ _ _ _ hM y hy
  rcases subsingleton_or_nontrivial Gal(M/L) with h | h
  · exact J.exists_d_eq_of_zpowers (g := (1 : Gal(M/L))) (fun σ => ⟨0, Subsingleton.elim _ _⟩)
      (hL L M) (fun i hi x => hV i hi M (hL.of_finiteDimensional M) x) hy
  have : Fact p.Prime := ⟨hp⟩
  have hG : IsPGroup p Gal(M/L) := .of_card ((IsGalois.card_aut_eq_finrank L M).trans hM)
  have := hG.center_nontrivial
  obtain ⟨⟨z, hz⟩, hz1⟩ := exists_ne (1 : Subgroup.center Gal(M/L))
  have : (Subgroup.zpowers z).Normal := ⟨fun a ha b => by
    rwa [Subgroup.mem_center_iff.1 (Subgroup.zpowers_le.2 hz ha) b, mul_inv_cancel_right]⟩
  let F := IntermediateField.fixedField (Subgroup.zpowers z)
  have : IsScalarTower k F M := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k L F := .of_algebraMap_eq fun c =>
    Subtype.ext (IsScalarTower.algebraMap_apply k L M c)
  let e := IntermediateField.subgroupEquivAlgEquiv (Subgroup.zpowers z)
  have hmul := finrank_mul_finrank L F M
  obtain ⟨l, hl, hlm⟩ := (Nat.dvd_prime_pow hp).1 ⟨_, (hmul.trans hM).symm⟩
  have hlt : l < m := hl.lt_of_ne fun h => hz1 <| by
    have h1 : finrank F M = 1 := by
      rw [hlm, h, hM] at hmul
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos m) (hmul.trans (mul_one _).symm)
    have := (Nat.card_eq_one_iff_unique.1 ((IsGalois.card_aut_eq_finrank F M).trans h1)).1
    have h2 := e.injective (Subsingleton.elim (e ⟨z, Subgroup.mem_zpowers z⟩) (e 1))
    have h3 : z = 1 := congrArg (Subgroup.zpowers z).subtype h2
    exact Subtype.ext h3
  have hg : ∀ σ, σ ∈ Subgroup.zpowers (e ⟨z, Subgroup.mem_zpowers z⟩) := fun σ => by
    obtain ⟨⟨τ, hτ⟩, rfl⟩ := e.surjective σ
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 hτ
    refine Subgroup.mem_zpowers_iff.2 ⟨i, ?_⟩
    rw [← map_zpow]
    exact congrArg e (Subtype.ext hi)
  obtain ⟨y, hy⟩ := J.exists_d_eq_of_zpowers (F := F) (M := M) hg (hL F M)
    (fun i hi x => hV i hi M (hL.of_finiteDimensional M) x) (y := y)
    (x := J.map (n + 1) (IsScalarTower.toAlgHom k L F) x) (by
      rw [hy, ← J.map_comp]
      rfl)
  exact ih l hlt F hlm y hy

/-- A class that dies in a finite Galois extension vanishes. -/
theorem exists_d_eq_of_isGalois
    (hV : ∀ i < n, ∀ (M : Type u) [Field M] [Algebra k M], HasSurjectiveNorms M →
      ∀ x : J.obj (i + 1) M, J.d (i + 1) M x = 0 → ∃ y, J.d i M y = x)
    {L : Type u} [Field L] [Algebra k L] (hL : HasSurjectiveNorms L) {x : J.obj (n + 1) L}
    (M : Type u) [Field M] [Algebra k M] [Algebra L M] [IsScalarTower k L M] [FiniteDimensional L M]
    [IsGalois L M] {y : J.obj n M}
    (hy : J.d n M y = J.map (n + 1) (IsScalarTower.toAlgHom k L M) x) : ∃ y, J.d n L y = x := by
  have h : ∀ p, p.Prime → ∃ m : ℕ, ¬ p ∣ m ∧ ∃ y, J.d n L y = m • x := fun p hp => by
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨P⟩ : Nonempty (Sylow p Gal(M/L)) := inferInstance
    let F := IntermediateField.fixedField (P : Subgroup Gal(M/L))
    have : IsScalarTower k F M := .of_algebraMap_eq fun _ => rfl
    have : IsScalarTower k L F := .of_algebraMap_eq fun c =>
      Subtype.ext (IsScalarTower.algebraMap_apply k L M c)
    have hF : finrank F M = Nat.card P := IntermediateField.finrank_fixedField_eq_card _
    obtain ⟨m, hm⟩ := P.isPGroup'.exists_card_eq
    obtain ⟨y, hy⟩ := J.exists_d_eq_of_finrank_eq_pow hV (hL.of_finiteDimensional F) hp M
      (hF.trans hm) y (x := J.map (n + 1) (IsScalarTower.toAlgHom k L F) x) (by
        rw [hy, ← J.map_comp]
        rfl)
    have hindex : finrank L F = (P : Subgroup Gal(M/L)).index := by
      have h := (P : Subgroup Gal(M/L)).card_mul_index
      rw [IsGalois.card_aut_eq_finrank, ← finrank_mul_finrank L F M, hF, mul_comm] at h
      exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos h).symm
    exact ⟨finrank L F, hindex ▸ P.not_dvd_index, J.exists_d_eq_finrank_nsmul M hy⟩
  let q := QuotientAddGroup.mk' (J.d n L).range
  by_cases h1 : addOrderOf (q x) = 1
  · rw [AddMonoid.addOrderOf_eq_one_iff] at h1
    exact (QuotientAddGroup.eq_zero_iff x).1 h1
  · obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨m, hpm, y, hy⟩ := h p hp
    refine (hpm (hpx.trans (addOrderOf_dvd_iff_nsmul_eq_zero.2 ?_))).elim
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨y, hy⟩

end UnitsResolution

end StatementNotions.EtaleCohomology
