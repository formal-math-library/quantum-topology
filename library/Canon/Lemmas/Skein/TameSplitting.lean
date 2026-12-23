/-
Tame modules as direct sums of cyclic modules.
-/
import Canon.Skein.Tame
import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Tame modules and cyclic modules

A module over `ℚ[A, A⁻¹]` is tame exactly when it is isomorphic to a direct sum of cyclic modules
and, for some odd `N`, the cyclic module `ℚ[A, A⁻¹] ⧸ (φ_{2N})` does not embed into it.

## Main results

* `Skein.isTame_iff_nonempty_cyclicSum`.
-/

open LaurentPolynomial Polynomial DirectSum Submodule

universe u

namespace Skein

open scoped Classical in
/-- An isomorphism with a direct sum of cyclic modules splits a module into the submodules that are
spanned by the generators of these cyclic modules. -/
theorem exists_isInternal_span_of_linearEquiv {R S ι : Type*} [CommRing R] [AddCommGroup S]
    [Module R S] {I : ι → Ideal R} (e : S ≃ₗ[R] ⨁ i, R ⧸ I i) :
    ∃ g : Set S, DirectSum.IsInternal fun x : g => span R {(x : S)} := by
  let x : ι → S := fun i => e.symm (lof R ι (fun i => R ⧸ I i) i 1)
  have hx : ∀ i r, e.symm (lof R ι (fun i => R ⧸ I i) i (Ideal.Quotient.mk (I i) r)) = r • x i :=
    fun i r => by
      rw [← map_smul, ← map_smul, Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq]
  have hind : iSupIndep fun i => span R {x i} := fun i => by
    refine disjoint_def.2 fun y hy hy' => ?_
    obtain ⟨r, rfl⟩ := mem_span_singleton.1 hy
    have h0 : ⨆ j, ⨆ (_ : j ≠ i), span R {x j} ≤
        LinearMap.ker (DirectSum.component R ι (fun i => R ⧸ I i) i ∘ₗ e.toLinearMap) :=
      iSup₂_le fun j hj => (span_singleton_le_iff_mem _ _).2 <| by
        simp [x, DirectSum.component.of, hj]
    have h1 : Ideal.Quotient.mk (I i) r = 0 := by
      simpa [← hx, DirectSum.component.lof_self] using h0 hy'
    rw [← hx, h1, map_zero, map_zero]
  have htop : ⨆ i, span R {x i} = ⊤ := by
    refine eq_top_iff.2 fun s _ => ?_
    rw [← e.symm_apply_apply s]
    induction e s using DirectSum.induction_on with
    | zero => simp
    | of i y =>
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact mem_iSup_of_mem i (mem_span_singleton.2 ⟨r, (hx i r).symm⟩)
    | add y z hy hz => exact (map_add e.symm y z).symm ▸ add_mem hy hz
  refine ⟨{y | y ≠ 0 ∧ ∃ i, x i = y}, (isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨?_, eq_top_iff.2 (htop.ge.trans (iSup_le fun i => ?_))⟩⟩
  · choose f hf using fun y : {y | y ≠ 0 ∧ ∃ i, x i = y} => y.2.2
    simpa only [Function.comp_def, hf] using hind.comp (f := f) fun y z h =>
      Subtype.ext ((hf y).symm.trans ((congrArg x h).trans (hf z)))
  · by_cases h : x i = 0
    · simp [h]
    · exact le_iSup (fun y : {y | y ≠ 0 ∧ ∃ i, x i = y} => span R {(y : S)}) ⟨x i, h, i, rfl⟩

/-- **Tame modules.**  A module over `ℚ[A, A⁻¹]` is tame exactly when it is isomorphic to a direct
sum of cyclic modules and, for some odd `N`, no map from `ℚ[A, A⁻¹] ⧸ (φ_{2N})` to it is
injective. -/
theorem isTame_iff_nonempty_cyclicSum {S : Type u} [AddCommGroup S] [Module ℚ[T;T⁻¹] S] :
    IsTame S ↔
      (∃ (ι : Type u) (I : ι → Ideal ℚ[T;T⁻¹]),
        Nonempty (S ≃ₗ[ℚ[T;T⁻¹]] ⨁ i, ℚ[T;T⁻¹] ⧸ I i)) ∧
      ∃ N : ℕ, Odd N ∧ ∀ f : (ℚ[T;T⁻¹] ⧸ Ideal.span {toLaurent (cyclotomic (2 * N) ℚ)}) →ₗ[ℚ[T;T⁻¹]]
        S, ¬ Function.Injective f := by
  classical
  refine and_congr ⟨fun ⟨g, hg⟩ => ⟨g, fun x => Ideal.torsionOf _ S x, ⟨?_⟩⟩,
    fun ⟨ι, I, ⟨e⟩⟩ => exists_isInternal_span_of_linearEquiv e⟩
    (exists_congr fun N => and_congr_right fun _ => ⟨fun h f hf => ?_, fun h p => ⟨fun e => ?_⟩⟩)
  · exact ((DFinsupp.mapRange.linearEquiv fun x : g =>
      Ideal.quotTorsionOfEquivSpanSingleton ℚ[T;T⁻¹] S (x : S)).trans
        (LinearEquiv.ofBijective (coeLinearMap _) hg)).symm
  · exact (h (LinearMap.range f)).false (LinearEquiv.ofInjective f hf).symm
  · exact h (p.subtype ∘ₗ e.symm.toLinearMap) (p.subtype_injective.comp e.symm.injective)

end Skein
