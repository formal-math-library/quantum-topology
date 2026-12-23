import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Subsingleton
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.SetTheory.Cardinal.ENat

/-!
# Dimensions attached to a sum of cyclic modules

Let a module be a direct sum of quotients `R ⧸ I i` of its ring of scalars. After extending the
scalars to a field the summands killed by the map to the field give one dimension each and the
others nothing. Over a principal ideal domain with a prime `π` whose residue field is one
dimensional over a ground field `k`, the kernel of `π` has one dimension over `k` for each
torsion summand whose ideal lies in `(π)`.
-/

open Module
open scoped TensorProduct DirectSum

namespace Canon.CyclicSum

universe u v w

/-- The `ℕ∞`-valued rank is the same on isomorphic modules in any universes. -/
lemma toENat_rank_congr {R : Type*} [Semiring R] {M : Type v} {N : Type w} [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] (e : M ≃ₗ[R] N) :
    Cardinal.toENat (Module.rank R M) = Cardinal.toENat (Module.rank R N) := by
  simpa using congrArg Cardinal.toENat e.lift_rank_eq

/-- A sum of cardinals each `1` or `0` counts the indices with a `1`. -/
lemma toENat_sum_ite {ι : Type v} (p : ι → Prop) [DecidablePred p] (f : ι → Cardinal.{w})
    (hf : ∀ i, f i = if p i then 1 else 0) :
    Cardinal.toENat (Cardinal.sum f) = Cardinal.toENat (Cardinal.mk {i // p i}) := by
  have h : ∀ i, f i = Cardinal.mk (ULift.{w} (PLift (p i))) := fun i => by
    by_cases hi : p i
    · have : Unique (ULift.{w} (PLift (p i))) := ⟨⟨⟨⟨hi⟩⟩⟩, fun _ => rfl⟩
      simp [hf, hi]
    · have : IsEmpty (ULift.{w} (PLift (p i))) := ⟨fun x => hi x.down.down⟩
      simp [hf, hi]
  rw [funext h, ← Cardinal.mk_sigma]
  exact Cardinal.toENat_congr ((Equiv.sigmaCongrRight fun i => Equiv.ulift).trans
    (Equiv.sigmaPLiftEquivSubtype p))

variable {R : Type u} [CommRing R] {ι : Type v} {I : ι → Ideal R}
  {S : Type w} [AddCommGroup S] [Module R S]

/-- Extension of scalars of a cyclic module to a field is the field or zero. -/
lemma rank_tensor_quotient (K : Type*) [Field K] [Algebra R K] (J : Ideal R)
    [Decidable (J ≤ RingHom.ker (algebraMap R K))] :
    Module.rank K (K ⊗[R] (R ⧸ J)) = if J ≤ RingHom.ker (algebraMap R K) then 1 else 0 := by
  let e := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot K J).toLinearEquiv.symm
  split_ifs with hJ
  · have h := (e.trans (Submodule.quotEquivOfEqBot _
      ((Ideal.map_eq_bot_iff_le_ker _).2 hJ))).lift_rank_eq
    rw [rank_self, Cardinal.lift_one, Cardinal.lift_eq_one] at h
    exact h
  · have hmap : J.map (algebraMap R K) = ⊤ :=
      (Ideal.eq_bot_or_top _).resolve_left fun h => hJ ((Ideal.map_eq_bot_iff_le_ker _).1 h)
    have : Subsingleton (K ⊗[R] (R ⧸ J)) := by
      have : Subsingleton (K ⧸ J.map (algebraMap R K)) :=
        Submodule.Quotient.subsingleton_iff.2 hmap
      exact e.toEquiv.subsingleton
    exact rank_subsingleton' _ _

/-- The dimension of the scalar extension of a sum of cyclic modules to a field counts the
summands whose ideal is killed in the field. -/
lemma toENat_rank_tensor (K : Type*) [Field K] [Algebra R K]
    (e : S ≃ₗ[R] ⨁ i, R ⧸ I i) :
    Cardinal.toENat (Module.rank K (K ⊗[R] S)) =
      Cardinal.toENat (Cardinal.mk {i // I i ≤ RingHom.ker (algebraMap R K)}) := by
  classical
  rw [toENat_rank_congr (e.baseChange R K), toENat_rank_congr
    (TensorProduct.directSumRight R K K fun i => R ⧸ I i), rank_directSum]
  exact toENat_sum_ite _ _ fun i => rank_tensor_quotient K (I i)

/-- The indices whose ideal lies in an ideal split into those of the zero ideal and the others. -/
lemma toENat_mk_le_eq_add (P : Ideal R) :
    Cardinal.toENat (Cardinal.mk {i // I i ≤ P}) = Cardinal.toENat (Cardinal.mk {i // I i = ⊥}) +
      Cardinal.toENat (Cardinal.mk {i // I i ≠ ⊥ ∧ I i ≤ P}) := by
  classical
  rw [← map_add, Cardinal.add_def]
  exact Cardinal.toENat_congr
    { toFun i := if h : I i.1 = ⊥ then .inl ⟨i, h⟩ else .inr ⟨i, h, i.2⟩
      invFun := Sum.elim (fun i => ⟨i.1, i.2.le.trans bot_le⟩) fun i => ⟨i.1, i.2.2⟩
      left_inv i := by by_cases h : I i.1 = ⊥ <;> simp [h]
      right_inv := by
        rintro (⟨i, hi⟩ | ⟨i, hi, hi'⟩) <;> simp [hi] }

/-- Multiplication by `h` maps `R ⧸ (π)` isomorphically onto the kernel of `π` on `R ⧸ (πh)`. -/
lemma exists_linearEquiv_torsionBy [IsDomain R] {π h : R} (hπ0 : π ≠ 0) (hh : h ≠ 0) :
    ∃ e : (R ⧸ Ideal.span {π}) ≃ₗ[R] Submodule.torsionBy R (R ⧸ Ideal.span {π * h}) π,
      ∀ r : R, (e (Ideal.Quotient.mk _ r) : R ⧸ Ideal.span {π * h}) =
        Ideal.Quotient.mk _ (h * r) := by
  let f : (R ⧸ Ideal.span {π}) →ₗ[R] R ⧸ Ideal.span {π * h} :=
    Submodule.mapQ _ _ (LinearMap.mulLeft R h) fun x hx => by
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      refine Ideal.mem_span_singleton'.2 ⟨y, ?_⟩
      rw [LinearMap.mulLeft_apply]
      ring
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun x hx => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1
      ((Ideal.Quotient.eq_zero_iff_mem (I := Ideal.span {π * h})).1 hx)
    rw [LinearMap.mulLeft_apply] at hy
    exact Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.mem_span_singleton'.2 ⟨y, mul_left_cancel₀ hh (by rw [← hy]; ring)⟩)
  have hrange : LinearMap.range f = Submodule.torsionBy R (R ⧸ Ideal.span {π * h}) π := by
    ext x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Submodule.mem_torsionBy_iff, LinearMap.mem_range]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← hy, ← map_smul]
      convert map_zero f using 2
      exact Ideal.Quotient.eq_zero_iff_mem.2
        (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self π))
    · intro hx
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1
        ((Ideal.Quotient.eq_zero_iff_mem (I := Ideal.span {π * h})).1 hx)
      refine ⟨Ideal.Quotient.mk _ y, congrArg (Ideal.Quotient.mk _) ?_⟩
      rw [LinearMap.mulLeft_apply]
      simp only [smul_eq_mul] at hy
      exact mul_left_cancel₀ hπ0 (by rw [← hy]; ring)
  exact ⟨(LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ hrange), fun _ => rfl⟩

/-- A torsion summand whose ideal lies in `(π)` receives an injection of `R ⧸ (π)`, so there is
none if no injection of `R ⧸ (π)` into the module exists. -/
lemma isEmpty_torsion_index [IsDomain R] [IsPrincipalIdealRing R] (π : R)
    (e : S ≃ₗ[R] ⨁ i, R ⧸ I i)
    (hπ : ∀ f : (R ⧸ Ideal.span {π}) →ₗ[R] S, ¬ Function.Injective f) :
    IsEmpty {i // I i ≠ ⊥ ∧ I i ≤ Ideal.span {π}} := by
  classical
  refine ⟨fun ⟨i, hi, hle⟩ => ?_⟩
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (I i)).principal
  rw [← Ideal.span] at hg
  obtain ⟨h, rfl⟩ : π ∣ g := by
    rw [← Ideal.span_singleton_le_span_singleton, ← hg]; exact hle
  obtain ⟨t, -⟩ := exists_linearEquiv_torsionBy (π := π) (h := h)
    (fun h0 => hi (by simp [hg, h0])) fun h0 => hi (by simp [hg, h0])
  let q := (Submodule.quotEquivOfEq _ _ hg).symm.toLinearMap ∘ₗ
    (Submodule.torsionBy R (R ⧸ Ideal.span {π * h}) π).subtype ∘ₗ t.toLinearMap
  refine hπ (e.symm.toLinearMap ∘ₗ DirectSum.lof R ι _ i ∘ₗ q) ?_
  exact e.symm.injective.comp ((DFinsupp.single_injective (i := i)).comp
    ((Submodule.quotEquivOfEq _ _ hg).symm.injective.comp
      (Subtype.val_injective.comp t.injective)))

/-- The kernel of a prime with residue field of dimension one over `k` has one dimension over `k`
for each torsion summand whose ideal lies in the prime. -/
lemma toENat_rank_torsionBy [IsDomain R] [IsPrincipalIdealRing R] (k : Type*) [Field k]
    [Algebra k R] [Module k S] [IsScalarTower k R S] {π : R} (hπ : Prime π)
    (hk : Module.rank k (R ⧸ Ideal.span {π}) = 1) (e : S ≃ₗ[R] ⨁ i, R ⧸ I i) :
    Cardinal.toENat (Module.rank k (Submodule.torsionBy R S π)) =
      Cardinal.toENat (Cardinal.mk {i // I i ≠ ⊥ ∧ I i ≤ Ideal.span {π}}) := by
  classical
  let g : Submodule.torsionBy R S π ≃ₗ[R] Submodule.torsionBy R (⨁ i, R ⧸ I i) π :=
    e.ofSubmodules _ _ <| by
      ext x
      simp only [Submodule.mem_map_equiv, Submodule.mem_torsionBy_iff]
      rw [← map_smul, LinearEquiv.map_eq_zero_iff]
  let l := DirectSum.lmap fun i => (Submodule.torsionBy R (R ⧸ I i) π).subtype
  have hl : Function.Injective l := (DirectSum.lmap_injective _).2 fun i => Subtype.val_injective
  have hrange : LinearMap.range l = Submodule.torsionBy R (⨁ i, R ⧸ I i) π := by
    rw [DirectSum.range_lmap]
    ext x
    simp only [Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ, forall_true_left,
      Submodule.range_subtype, Submodule.mem_torsionBy_iff]
    exact (DFinsupp.ext_iff (f := π • x) (g := 0)).symm
  rw [toENat_rank_congr ((g.trans ((LinearEquiv.ofEq _ _ hrange.symm).trans
    (LinearEquiv.ofInjective l hl).symm)).restrictScalars k), rank_directSum]
  refine toENat_sum_ite (fun i => I i ≠ ⊥ ∧ I i ≤ Ideal.span {π}) _ fun i => ?_
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal (I i)).principal
  rw [← Ideal.span] at ha
  have hzero : (¬ π ∣ a ∨ a = 0) →
      Module.rank k (Submodule.torsionBy R (R ⧸ I i) π) = 0 := fun hcases => by
    suffices Submodule.torsionBy R (R ⧸ I i) π = ⊥ by
      rw [this]; exact rank_subsingleton' _ _
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hx' : π * x ∈ Ideal.span {a} := by
      rw [← ha]; exact Ideal.Quotient.eq_zero_iff_mem.1 hx
    refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
    rw [ha, Ideal.mem_span_singleton]
    rw [Ideal.mem_span_singleton] at hx'
    rcases hcases with h | rfl
    · exact ((hπ.irreducible.coprime_iff_not_dvd).2 h).symm.dvd_of_dvd_mul_left hx'
    · exact zero_dvd_iff.2 ((mul_eq_zero.1 (zero_dvd_iff.1 hx')).resolve_left hπ.ne_zero)
  split_ifs with hi
  · obtain ⟨h, rfl⟩ : π ∣ a := by
      rw [← Ideal.span_singleton_le_span_singleton, ← ha]; exact hi.2
    obtain ⟨t, -⟩ := exists_linearEquiv_torsionBy (h := h) hπ.ne_zero
      fun h0 => hi.1 (by simp [ha, h0])
    have := (t.restrictScalars k).lift_rank_eq
    rw [hk, Cardinal.lift_one] at this
    rw [ha]
    exact Cardinal.lift_eq_one.1 this.symm
  · refine hzero (or_iff_not_imp_right.2 fun h0 hdvd => hi ⟨?_, ?_⟩)
    · simpa [ha] using h0
    · rw [ha]; exact Ideal.span_singleton_le_span_singleton.2 hdvd

end Canon.CyclicSum
