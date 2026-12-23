/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.ObjectProperty.EpiMono
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Half exact functors over a noetherian ring of constants

Let `D` be an algebra over a noetherian ring `R` and `T` a half exact functor from `D`-modules to
`R`-modules.  On a class of noetherian modules that `T` sends to finite `R`-modules the functor
vanishes as soon as it vanishes on the modules over the residue fields of `R`.

## Main results

* `ModuleCat.isZero_obj_of_forall_isMaximal`
-/

universe v w u u'

open CategoryTheory Limits

namespace ModuleCat

variable {R : Type u} {D : Type u'} [CommRing R] [Ring D] [Algebra R D]

/-- The multiplication by a constant is linear. -/
def constantEnd (D : Type u') [Ring D] [Algebra R D] (r : R) (M : Type*) [AddCommGroup M]
    [Module D M] : M →ₗ[D] M where
  toFun x := algebraMap R D r • x
  map_add' := smul_add _
  map_smul' d x := by rw [smul_smul, smul_smul, Algebra.commutes, RingHom.id_apply]

@[simp]
theorem constantEnd_apply (r : R) {M : Type*} [AddCommGroup M] [Module D M] (x : M) :
    constantEnd D r M x = algebraMap R D r • x := rfl

variable {T : ModuleCat.{v} D ⥤ ModuleCat.{w} R} [T.PreservesZeroMorphisms]
  (hT : ∀ S : ShortComplex (ModuleCat.{v} D), S.ShortExact → (S.map T).Exact)

include hT

omit [Algebra R D] in
/-- A half exact functor vanishes on a module if it does on a submodule and on the quotient. -/
theorem isZero_obj_of_submodule {M : Type v} [AddCommGroup M] [Module D M] (N : Submodule D M)
    (h₁ : IsZero (T.obj (of D N))) (h₂ : IsZero (T.obj (of D (M ⧸ N)))) :
    IsZero (T.obj (of D M)) := by
  let S : ShortComplex (ModuleCat.{v} D) := .mk (ofHom N.subtype) (ofHom N.mkQ) (by
    ext x; simp)
  have hS : S.ShortExact :=
    { exact := ShortComplex.Exact.moduleCat_of_range_eq_ker _ _ (by simp)
      mono_f := (mono_iff_injective _).2 N.injective_subtype
      epi_g := (epi_iff_surjective _).2 N.mkQ_surjective }
  exact (hT S hS).isZero_of_both_isZero h₁ h₂

variable (hR : ∀ (M : ModuleCat.{v} D) (r : R) (x : T.obj M),
  T.map (ofHom (constantEnd D r M)) x = r • x)

include hR

/-- A constant that is injective on a module and whose cokernel is killed acts surjectively. -/
theorem exists_smul_eq_of_injective {M : Type v} [AddCommGroup M] [Module D M] {r : R}
    (hr : Function.Injective (constantEnd D r M))
    (h : IsZero (T.obj (of D (M ⧸ LinearMap.range (constantEnd D r M)))))
    (y : T.obj (of D M)) : ∃ x : T.obj (of D M), r • x = y := by
  let S : ShortComplex (ModuleCat.{v} D) := .mk (ofHom (constantEnd D r M))
    (ofHom (LinearMap.range (constantEnd D r M)).mkQ) (by
      ext x
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩)
  have hS : S.ShortExact :=
    { exact := ShortComplex.Exact.moduleCat_of_range_eq_ker _ _ (by simp)
      mono_f := (mono_iff_injective _).2 hr
      epi_g := (epi_iff_surjective _).2 (Submodule.mkQ_surjective _) }
  obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).1 (hT S hS) y
    ((isZero_iff_subsingleton.1 h).elim _ _)
  exact ⟨x, (hR _ r x).symm.trans hx⟩

variable [IsNoetherianRing R] {P : ObjectProperty (ModuleCat.{v} D)} [P.IsClosedUnderSubobjects]
  [P.IsClosedUnderQuotients] (hP : ∀ M : ModuleCat.{v} D, P M → IsNoetherian D M)
  (hfin : ∀ M : ModuleCat.{v} D, P M → Module.Finite R (T.obj M))

include hP hfin

/-- **Half exact functors vanish if they vanish over the residue fields.** -/
theorem isZero_obj_of_forall_isMaximal
    (h0 : ∀ M : ModuleCat.{v} D, P M → ∀ m : Ideal R, m.IsMaximal →
      (∀ r ∈ m, ∀ x : M, algebraMap R D r • x = 0) → IsZero (T.obj M))
    (M : ModuleCat.{v} D) (hM : P M) : IsZero (T.obj M) := by
  suffices h : ∀ I : Ideal R, ∀ M : ModuleCat.{v} D, P M →
      (∀ r ∈ I, ∀ x : M, algebraMap R D r • x = 0) → IsZero (T.obj M) from
    h ⊥ M hM fun r hr x => by rw [(Submodule.mem_bot R).1 hr, map_zero, zero_smul]
  intro I
  induction I using WellFoundedGT.induction with
  | ind I ih => ?_
  intro M hM hI
  have hsub {M : ModuleCat.{v} D} (hM : P M) (N : Submodule D M) : P (of D N) := by
    have : Mono (ofHom N.subtype) := (mono_iff_injective _).2 N.injective_subtype
    exact P.prop_of_mono (ofHom N.subtype) hM
  have hquot {M : ModuleCat.{v} D} (hM : P M) (N : Submodule D M) : P (of D (M ⧸ N)) := by
    have : Epi (ofHom N.mkQ) := (epi_iff_surjective _).2 N.mkQ_surjective
    exact P.prop_of_epi (ofHom N.mkQ) hM
  -- modules killed by one more constant
  have hmore {M : ModuleCat.{v} D} (hM : P M) (hI : ∀ r ∈ I, ∀ x : M, algebraMap R D r • x = 0)
      {a : R} (ha : a ∉ I) (h : ∀ x : M, algebraMap R D a • x = 0) : IsZero (T.obj M) := by
    refine ih (I ⊔ Ideal.span {a}) (lt_of_le_of_ne le_sup_left fun h => ha ?_) M hM
      fun r hr x => ?_
    · rw [h]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)
    · obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 hr
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hc
      rw [map_add, add_smul, hI b hb, map_mul, mul_smul, h, smul_zero, zero_add]
  by_cases hI1 : I = ⊤
  · have : Subsingleton M := ⟨fun x y => by
      have h := hI 1 (hI1 ▸ Submodule.mem_top)
      simp only [map_one, one_smul] at h
      rw [h x, h y]⟩
    exact T.map_isZero (isZero_of_subsingleton M)
  by_cases hprime : I.IsPrime
  swap
  · -- the multiples of `a` and the elements killed by `a`
    obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b, a * b ∈ I ∧ a ∉ I ∧ b ∉ I := by
      by_contra! h
      exact hprime (Ideal.isPrime_iff.2 ⟨hI1, fun {x y} hxy => or_iff_not_imp_left.2 (h x y hxy)⟩)
    refine isZero_obj_of_submodule hT (LinearMap.ker (constantEnd D a M))
      (hmore (hsub hM _) (fun r hr x => Subtype.ext (hI r hr x)) ha fun x => Subtype.ext x.2)
      (hmore (hquot hM _) (fun r hr x => ?_) hb fun x => ?_)
    · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
      exact congrArg (Submodule.mkQ _) (hI r hr x) |>.trans (map_zero _)
    · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
      refine (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_ker.2 ?_)
      rw [constantEnd_apply, ← mul_smul, ← map_mul, hI _ hab]
  by_cases hmax : I.IsMaximal
  · exact h0 M hM I hmax hI
  -- the torsion elements
  let N : Submodule D M :=
    { carrier := {x | ∃ r ∉ I, algebraMap R D r • x = 0}
      zero_mem' := ⟨1, (Ideal.ne_top_iff_one I).1 hI1, smul_zero _⟩
      add_mem' := by
        rintro x y ⟨r, hr, hx⟩ ⟨s, hs, hy⟩
        have h1 : algebraMap R D (r * s) • x = 0 := by
          rw [mul_comm, map_mul, mul_smul, hx, smul_zero]
        have h2 : algebraMap R D (r * s) • y = 0 := by rw [map_mul, mul_smul, hy, smul_zero]
        exact ⟨r * s, fun h => (hprime.mem_or_mem h).elim hr hs, by rw [smul_add, h1, h2, add_zero]⟩
      smul_mem' := by
        rintro d x ⟨r, hr, hx⟩
        exact ⟨r, hr, by rw [← mul_smul, Algebra.commutes, mul_smul, hx, smul_zero]⟩ }
  have hN : IsZero (T.obj (of D N)) := by
    have := hP M hM
    obtain ⟨s, hs⟩ := IsNoetherian.noetherian N
    have h1 : ∀ x ∈ s, ∃ r ∉ I, algebraMap R D r • x = 0 := fun x hx =>
      (hs ▸ Submodule.subset_span hx : x ∈ N)
    choose! r hr h1 using h1
    have h2 : ∏ x ∈ s, r x ∉ I := fun h => by
      obtain ⟨x, hx, h⟩ := hprime.prod_mem_iff.1 h
      exact hr x hx h
    refine hmore (hsub hM N) (fun r hr x => Subtype.ext (hI r hr x)) h2 fun x => Subtype.ext ?_
    suffices h : N ≤ LinearMap.ker (constantEnd D (∏ x ∈ s, r x) M) from h x.2
    rw [← hs, Submodule.span_le]
    intro x hx
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem r hx
    refine LinearMap.mem_ker.2 ?_
    rw [constantEnd_apply, hc, mul_comm, map_mul, mul_smul, h1 x hx, smul_zero]
  refine isZero_obj_of_submodule hT N hN ?_
  have hMN := hquot hM N
  have hIN : ∀ r ∈ I, ∀ x : M ⧸ N, algebraMap R D r • x = 0 := fun r hr x => by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    exact congrArg (Submodule.mkQ _) (hI r hr x) |>.trans (map_zero _)
  -- all other constants are surjective on the value
  have hdiv (r : R) (hr : r ∉ I) (y : T.obj (of D (M ⧸ N))) : ∃ x, r • x = y := by
    refine exists_smul_eq_of_injective hT hR ?_ (hmore (hquot hMN _) (fun r hr x => ?_) hr
      fun x => ?_) y
    · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨s, hs, h⟩ := (Submodule.Quotient.mk_eq_zero _).1 hx
      refine (Submodule.Quotient.mk_eq_zero _).2
        ⟨s * r, fun h => (hprime.mem_or_mem h).elim hs hr, ?_⟩
      rw [map_mul, mul_smul]
      exact h
    · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
      exact congrArg (Submodule.mkQ _) (hIN r hr x) |>.trans (map_zero _)
    · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI1
  obtain ⟨r, hrm, hrI⟩ : ∃ r ∈ m, r ∉ I := by
    by_contra! h
    exact hmax (le_antisymm hIm h ▸ hm)
  have := hfin _ hMN
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m
    (⊤ : Submodule R (T.obj (of D (M ⧸ N)))) Module.Finite.fg_top fun y _ => by
      obtain ⟨x, rfl⟩ := hdiv r hrI y
      exact Submodule.smul_mem_smul hrm Submodule.mem_top
  have hsI : s ∉ I := fun h => hm.ne_top ((Ideal.eq_top_iff_one m).2 (by
    simpa using sub_mem (hIm h) hs))
  refine isZero_iff_subsingleton.2 ⟨fun y z => ?_⟩
  obtain ⟨x, rfl⟩ := hdiv s hsI y
  obtain ⟨x', rfl⟩ := hdiv s hsI z
  rw [hs0 x Submodule.mem_top, hs0 x' Submodule.mem_top]

end ModuleCat
