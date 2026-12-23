import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Decompositions of a module into cyclic submodules

A module `S` over a ring `R` is a direct sum of cyclic modules exactly when there is a set `g`
of elements of `S` such that the submodules `R ∙ x`, `x ∈ g`, are independent and span `S`
(that is, `S` is their internal direct sum, by
`DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top`).  This file collects the
closure properties of that condition which the tests of `Skein.IsTame` use: it may be checked
on any indexed family of generators, it is invariant under linear equivalences, and it holds
for free modules, for external direct sums of quotients `R ⧸ I` and for binary products.  It
fails for a nonzero module without zero divisors on which a non-unit of the ring acts
surjectively, such as a domain with a nonzero non-unit inverted.
-/

namespace Skein

open Submodule

variable {R : Type*} [CommRing R] {S S' : Type*} [AddCommGroup S] [Module R S]
  [AddCommGroup S'] [Module R S']

open scoped Classical in
/-- Being the internal direct sum of the cyclic submodules spanned by the members of a set
means that these submodules are independent and span the module. -/
theorem exists_isInternal_span_singleton_iff :
    (∃ g : Set S, DirectSum.IsInternal fun x : g => span R {(x : S)}) ↔
      ∃ g : Set S, iSupIndep (fun x : g => span R {(x : S)}) ∧ ⨆ x : g, span R {(x : S)} = ⊤ :=
  exists_congr fun _ => DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _

/-- If the cyclic submodules spanned by a family `v` are independent and span `S`, then so are
the cyclic submodules spanned by the members of a set, namely the nonzero values of `v`. -/
theorem exists_iSupIndep_span_singleton_of_family {ι : Type*} (v : ι → S)
    (hind : iSupIndep fun i => span R {v i}) (htop : ⨆ i, span R {v i} = ⊤) :
    ∃ g : Set S, iSupIndep (fun x : g => span R {(x : S)}) ∧ ⨆ x : g, span R {(x : S)} = ⊤ := by
  refine ⟨{x | x ≠ 0 ∧ ∃ i, v i = x}, ?_, ?_⟩
  · choose f hf using fun x : {x : S | x ≠ 0 ∧ ∃ i, v i = x} => x.2.2
    have hinj : Function.Injective f := fun x y hxy => Subtype.ext (by rw [← hf x, ← hf y, hxy])
    have := hind.comp hinj
    convert this using 2 with x
    simp [hf x]
  · refine eq_top_iff.2 (htop ▸ iSup_le fun i => ?_)
    by_cases h0 : v i = 0
    · simp [h0]
    · exact le_iSup (fun x : {x : S | x ≠ 0 ∧ ∃ i, v i = x} => span R {(x : S)}) ⟨v i, h0, i, rfl⟩

/-- A decomposition into cyclic submodules is carried along a linear equivalence. -/
theorem exists_iSupIndep_span_singleton_of_linearEquiv (e : S ≃ₗ[R] S')
    (h : ∃ g : Set S, iSupIndep (fun x : g => span R {(x : S)}) ∧
      ⨆ x : g, span R {(x : S)} = ⊤) :
    ∃ g : Set S', iSupIndep (fun x : g => span R {(x : S')}) ∧
      ⨆ x : g, span R {(x : S')} = ⊤ := by
  obtain ⟨g, hg⟩ := h
  refine exists_iSupIndep_span_singleton_of_family (fun x : g => e x) ?_ ?_
  · have := hg.1.map_orderIso (Submodule.orderIsoMapComap e)
    convert this using 2 with x
    simp [Submodule.orderIsoMapComap, Submodule.map_span]
  · have h2 : ⨆ x : g, span R {e (x : S)} =
        Submodule.map (e : S →ₗ[R] S') (⨆ x : g, span R {(x : S)}) := by
      rw [Submodule.map_iSup]
      simp [Submodule.map_span]
    rw [h2, hg.2, Submodule.map_top, LinearEquiv.range]

/-- A free module is spanned by independent cyclic submodules. -/
theorem exists_iSupIndep_span_singleton_of_free [Module.Free R S] :
    ∃ g : Set S, iSupIndep (fun x : g => span R {(x : S)}) ∧ ⨆ x : g, span R {(x : S)} = ⊤ := by
  have b := Module.Free.chooseBasis R S
  refine exists_iSupIndep_span_singleton_of_family (fun i => b i)
    b.linearIndependent.iSupIndep_span_singleton ?_
  rw [← Submodule.span_range_eq_iSup, b.span_eq]

open scoped Classical in
/-- An external direct sum of cyclic modules `R ⧸ I i` is spanned by independent cyclic
submodules. -/
theorem exists_iSupIndep_span_singleton_directSum {ι : Type*} (I : ι → Ideal R) :
    ∃ g : Set (DirectSum ι fun i => R ⧸ I i),
      iSupIndep (fun x : g => span R {(x : DirectSum ι fun i => R ⧸ I i)}) ∧
        ⨆ x : g, span R {(x : DirectSum ι fun i => R ⧸ I i)} = ⊤ := by
  refine exists_iSupIndep_span_singleton_of_family (R := R)
    (S := DirectSum ι fun i => R ⧸ I i)
    (fun i => DirectSum.lof R ι (fun i => R ⧸ I i) i 1) ?_ ?_
  · rw [iSupIndep_def]
    intro i
    rw [Submodule.disjoint_def]
    intro x hx hx'
    have hker : (⨆ (j) (_ : j ≠ i), span R {DirectSum.lof R ι (fun i => R ⧸ I i) j 1}) ≤
        LinearMap.ker (DirectSum.component R ι (fun i => R ⧸ I i) i) := by
      refine iSup₂_le fun j hj => ?_
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, DirectSum.component.of]
      simp [hj]
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have h0 := hker hx'
    rw [LinearMap.mem_ker, map_smul, DirectSum.component.lof_self] at h0
    rw [← map_smul, h0, map_zero]
  · rw [eq_top_iff']
    intro x
    induction x using DirectSum.induction_on with
    | zero => exact zero_mem _
    | of i y =>
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine Submodule.mem_iSup_of_mem i (Submodule.mem_span_singleton.2 ⟨r, ?_⟩)
      show r • DirectSum.lof R ι (fun i => R ⧸ I i) i 1 =
        DirectSum.lof R ι (fun i => R ⧸ I i) i (Ideal.Quotient.mk (I i) r)
      rw [← map_smul]
      congr 1
      rw [Algebra.smul_def, mul_one]
      rfl
    | add x y hx hy => exact add_mem hx hy

/-- A product of two modules that split into cyclic submodules splits into cyclic
submodules. -/
theorem exists_iSupIndep_span_singleton_prod
    (h : ∃ g : Set S, iSupIndep (fun x : g => span R {(x : S)}) ∧
      ⨆ x : g, span R {(x : S)} = ⊤)
    (h' : ∃ g : Set S', iSupIndep (fun x : g => span R {(x : S')}) ∧
      ⨆ x : g, span R {(x : S')} = ⊤) :
    ∃ g : Set (S × S'), iSupIndep (fun x : g => span R {(x : S × S')}) ∧
      ⨆ x : g, span R {(x : S × S')} = ⊤ := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := h'
  have hl : ∀ x : g, span R {((x : S), (0 : S'))} =
      Submodule.map (LinearMap.inl R S S') (span R {(x : S)}) := fun x => by
    simp [Submodule.map_span]
  have hr : ∀ y : g', span R {((0 : S), (y : S'))} =
      Submodule.map (LinearMap.inr R S S') (span R {(y : S')}) := fun y => by
    simp [Submodule.map_span]
  refine exists_iSupIndep_span_singleton_of_family (R := R) (S := S × S')
    (Sum.elim (fun x : g => ((x : S), (0 : S'))) fun y : g' => ((0 : S), (y : S'))) ?_ ?_
  · rw [iSupIndep_def]
    rintro (x | y)
    · rw [Submodule.disjoint_def]
      intro z hz hz'
      have hle : (⨆ (j) (_ : j ≠ Sum.inl x), span R
          {Sum.elim (fun x : g => ((x : S), (0 : S'))) (fun y : g' => ((0 : S), (y : S'))) j}) ≤
          Submodule.prod (⨆ (j) (_ : j ≠ x), span R {(j : S)}) ⊤ := by
        refine iSup₂_le ?_
        rintro (j | j) hj
        · simp only [Sum.elim_inl, Submodule.span_singleton_le_iff_mem, Submodule.mem_prod,
            Submodule.mem_top, and_true]
          have hj' : j ≠ x := fun h => hj (by rw [h])
          exact Submodule.mem_iSup_of_mem j
            (Submodule.mem_iSup_of_mem hj' (Submodule.mem_span_singleton_self _))
        · simp [Submodule.span_singleton_le_iff_mem, Submodule.mem_prod]
      simp only [Sum.elim_inl] at hz
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
      have h1 := (Submodule.mem_prod.1 (hle hz')).1
      have h2 : r • (x : S) = 0 := by
        have := (iSupIndep_def.1 hg.1 x)
        rw [Submodule.disjoint_def] at this
        exact this _ (Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _))
          (by simpa using h1)
      simp [Prod.ext_iff, h2]
    · rw [Submodule.disjoint_def]
      intro z hz hz'
      have hle : (⨆ (j) (_ : j ≠ Sum.inr y), span R
          {Sum.elim (fun x : g => ((x : S), (0 : S'))) (fun y : g' => ((0 : S), (y : S'))) j}) ≤
          Submodule.prod ⊤ (⨆ (j) (_ : j ≠ y), span R {(j : S')}) := by
        refine iSup₂_le ?_
        rintro (j | j) hj
        · simp [Submodule.span_singleton_le_iff_mem, Submodule.mem_prod]
        · simp only [Sum.elim_inr, Submodule.span_singleton_le_iff_mem, Submodule.mem_prod,
            Submodule.mem_top, true_and]
          have hj' : j ≠ y := fun h => hj (by rw [h])
          exact Submodule.mem_iSup_of_mem j
            (Submodule.mem_iSup_of_mem hj' (Submodule.mem_span_singleton_self _))
      simp only [Sum.elim_inr] at hz
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
      have h1 := (Submodule.mem_prod.1 (hle hz')).2
      have h2 : r • (y : S') = 0 := by
        have := (iSupIndep_def.1 hg'.1 y)
        rw [Submodule.disjoint_def] at this
        exact this _ (Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _))
          (by simpa using h1)
      simp [Prod.ext_iff, h2]
  · rw [iSup_sum]
    simp only [Sum.elim_inl, Sum.elim_inr, hl, hr]
    rw [← Submodule.map_iSup, ← Submodule.map_iSup, hg.2, hg'.2, Submodule.map_top,
      Submodule.map_top, LinearMap.sup_range_inl_inr]

omit [AddCommGroup S'] [Module R S'] in
/-- A nonzero module without zero divisors on which a non-unit `a` of the ring acts surjectively
is not a direct sum of cyclic submodules: the projection onto a nonzero cyclic summand `R ∙ x`
would send a solution `y` of `a • y = x` to a multiple `r • x` with `a * r = 1`. -/
theorem not_exists_iSupIndep_span_singleton_of_smul_surjective [Nontrivial S]
    (hS : ∀ (r : R) (x : S), r • x = 0 → r = 0 ∨ x = 0) {a : R} (ha : ¬IsUnit a)
    (hdiv : ∀ x : S, ∃ y : S, a • y = x) :
    ¬∃ g : Set S, iSupIndep (fun x : g => span R {(x : S)}) ∧
      ⨆ x : g, span R {(x : S)} = ⊤ := by
  classical
  rintro ⟨g, hind, htop⟩
  -- some generator is nonzero
  obtain ⟨x, hx0⟩ : ∃ x : g, (x : S) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hbot : ⨆ x : g, span R {(x : S)} = ⊥ := by
      simp [hall]
    rw [hbot] at htop
    exact bot_ne_top htop
  have hint : DirectSum.IsInternal fun x : g => span R {(x : S)} :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨hind, htop⟩
  -- the projection onto the summand spanned by `x`
  let π : S →ₗ[R] span R {(x : S)} :=
    (DirectSum.component R g (fun x => span R {(x : S)}) x).comp
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hint).symm.toLinearMap
  have hπx : (π (x : S) : S) = x := by
    have := hint.ofBijective_coeLinearMap_of_mem (mem_span_singleton_self (x : S))
    simp only [π, LinearMap.comp_apply, LinearEquiv.coe_coe, ← DirectSum.apply_eq_component, this]
  obtain ⟨y, hay⟩ := hdiv (x : S)
  obtain ⟨r, hr⟩ := mem_span_singleton.1 (π y).2
  have h1 : (a * r - 1) • (x : S) = 0 := by
    rw [sub_smul, mul_smul, hr, ← Submodule.coe_smul, ← map_smul, hay, hπx, one_smul, sub_self]
  rcases hS _ _ h1 with h2 | h2
  · exact ha (IsUnit.of_mul_eq_one _ (sub_eq_zero.1 h2))
  · exact hx0 h2

/-- A domain with a nonzero non-unit `a` inverted, the ring `R[1/a]`, is not a direct sum of
cyclic modules over `R`: it has no zero divisors, and `a` acts on it bijectively. -/
theorem not_exists_iSupIndep_span_singleton_localizationAway {R : Type*} [CommRing R]
    [IsDomain R] {a : R} (ha0 : a ≠ 0) (ha : ¬IsUnit a) :
    ¬∃ g : Set (Localization.Away a),
      iSupIndep (fun x : g => span R {(x : Localization.Away a)}) ∧
        ⨆ x : g, span R {(x : Localization.Away a)} = ⊤ := by
  have hle : Submonoid.powers a ≤ nonZeroDivisors R :=
    powers_le_nonZeroDivisors_of_noZeroDivisors ha0
  have hinj : Function.Injective (algebraMap R (Localization.Away a)) :=
    IsLocalization.injective _ hle
  have hdom : IsDomain (Localization.Away a) := IsLocalization.isDomain_localization hle
  have hnt : Nontrivial (Localization.Away a) := hinj.nontrivial
  refine not_exists_iSupIndep_span_singleton_of_smul_surjective (fun r x hrx => ?_) ha fun x => ?_
  · rw [Algebra.smul_def] at hrx
    rcases mul_eq_zero.1 hrx with h | h
    · exact Or.inl (hinj (by rw [h, map_zero]))
    · exact Or.inr h
  · refine ⟨IsLocalization.Away.invSelf a * x, ?_⟩
    rw [Algebra.smul_def, ← mul_assoc, IsLocalization.Away.mul_invSelf, one_mul]

end Skein
