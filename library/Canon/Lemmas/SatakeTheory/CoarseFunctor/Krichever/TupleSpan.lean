import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Pi

/-!
# Products of expansions

A section of an external product of bundles over a product of curves expands at a point into a
family of coefficients, one for each tuple of positions.  The families of products of sections span
a space of families, and this space can be built one factor at a time.

## Main definitions

* `SatakeTheory.CoarseFunctor.tupleSpan`: the families spanned by products.

## Main results

* `SatakeTheory.CoarseFunctor.map_consCoefficients`: products, one factor at a time.
* `SatakeTheory.CoarseFunctor.tupleSpan_iSup`: products of unions.
-/

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {R P M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

variable (M) in
/-- The families on tuples of positions spanned by the products of given families. -/
def tupleSpan {ι : Type*} [Fintype ι] (E : ι → Submodule R (P → R)) : Submodule R ((ι → P) → M) :=
  Submodule.span R {f | ∃ e : ι → P → R, (∀ i, e i ∈ E i) ∧
    ∃ m : M, f = fun p => (∏ i, e i (p i)) • m}

/-- Tuples without entries. -/
theorem tupleSpan_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (E : ι → Submodule R (P → R)) :
    tupleSpan M E = ⊤ := by
  refine eq_top_iff.2 fun f _ => Submodule.subset_span
    ⟨isEmptyElim, isEmptyElim, f isEmptyElim, funext fun p => ?_⟩
  rw [Finset.univ_eq_empty, Finset.prod_empty, one_smul, Subsingleton.elim p isEmptyElim]

variable {ι : Type*} [Fintype ι]

theorem tupleSpan_mono {E F : ι → Submodule R (P → R)} (h : ∀ i, E i ≤ F i) :
    tupleSpan M E ≤ tupleSpan M F :=
  Submodule.span_mono fun _ ⟨e, he, m, hf⟩ => ⟨e, fun i => h i (he i), m, hf⟩

/-- **Products of unions.** -/
theorem tupleSpan_iSup {E : ℕ → ι → Submodule R (P → R)} (hE : Monotone E) :
    tupleSpan M (fun i => ⨆ j, E j i) = ⨆ j, tupleSpan M (E j) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (iSup_le fun j => tupleSpan_mono fun i =>
    le_iSup (fun j => E j i) j)
  rintro _ ⟨e, he, m, rfl⟩
  have h i : ∃ j, e i ∈ E j i := (Submodule.mem_iSup_of_directed (fun j => E j i)
    (Monotone.directed_le fun _ _ h => hE h i)).1 (he i)
  choose j hj using h
  exact Submodule.mem_iSup_of_mem (Finset.univ.sup j) (Submodule.subset_span
    ⟨e, fun i => hE (Finset.le_sup (Finset.mem_univ i)) i (hj i), m, rfl⟩)

variable {G M' : Type*} [AddCommGroup G] [Module R G] [AddCommGroup M'] [Module R M'] {n : ℕ}

/-- The coefficients of the values of a family. -/
def consCoefficients (y : M' →ₗ[R] (Fin n → P) → M) : (P → M') →ₗ[R] (Fin (n + 1) → P) → M :=
  LinearMap.pi fun p => LinearMap.proj (Fin.tail p) ∘ₗ y ∘ₗ LinearMap.proj (p 0)

@[simp]
theorem consCoefficients_apply (y : M' →ₗ[R] (Fin n → P) → M) (f : P → M') (p : Fin (n + 1) → P) :
    consCoefficients y f p = y (f (p 0)) (Fin.tail p) :=
  rfl

theorem injective_consCoefficients {y : M' →ₗ[R] (Fin n → P) → M} (hy : Function.Injective y) :
    Function.Injective (consCoefficients y) := fun f f' h => funext fun a => hy (funext fun p => by
  simpa using congrFun h (Fin.cons a p))

/-- **Products, one factor at a time.** -/
theorem map_consCoefficients {E : Fin (n + 1) → Submodule R (P → R)}
    {y : M' →ₗ[R] (Fin n → P) → M} (hy : LinearMap.range y = tupleSpan M fun i => E i.succ) :
    (Submodule.span R {f | ∃ e ∈ E 0, ∃ m : M', f = fun p => e p • m}).map (consCoefficients y) =
      tupleSpan M E := by
  rw [Submodule.map_span]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨_, ⟨e, he, m, rfl⟩, rfl⟩
    have hm : y m ∈ tupleSpan M fun i => E i.succ := hy ▸ LinearMap.mem_range_self y m
    let Φ : ((Fin n → P) → M) →ₗ[R] (Fin (n + 1) → P) → M :=
      LinearMap.pi fun p => e (p 0) • LinearMap.proj (Fin.tail p)
    have h : consCoefficients y (fun p => e p • m) = Φ (y m) := funext fun p => by simp [Φ]
    rw [h]
    refine Submodule.span_induction (p := fun f _ => Φ f ∈ tupleSpan M E) ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨e', he', m', rfl⟩
      refine Submodule.subset_span ⟨Fin.cons e e', Fin.cases he he', m', funext fun p => ?_⟩
      simp [Φ, Fin.prod_univ_succ, smul_smul, Fin.tail]
    · rw [map_zero]
      exact zero_mem _
    · intro f g _ _ hf hg
      rw [map_add]
      exact add_mem hf hg
    · intro r f _ hf
      rw [map_smul]
      exact Submodule.smul_mem _ r hf
  · rintro _ ⟨e, he, m, rfl⟩
    obtain ⟨m', hm'⟩ : (fun p => (∏ i, e i.succ (p i)) • m) ∈ LinearMap.range y :=
      hy ▸ Submodule.subset_span ⟨fun i => e i.succ, fun i => he i.succ, m, rfl⟩
    refine Submodule.subset_span ⟨fun p => e 0 p • m', ⟨e 0, he 0, m', rfl⟩, funext fun p => ?_⟩
    rw [consCoefficients_apply, map_smul, hm']
    simp [Fin.prod_univ_succ, smul_smul, Fin.tail]

end SatakeTheory.CoarseFunctor
