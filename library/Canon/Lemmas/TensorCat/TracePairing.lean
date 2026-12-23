/-
Operators that are transposes of each other for a non-degenerate pairing have the same trace;
the trace pairing of the morphism spaces of a pivotal fusion category is non-degenerate.
-/
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.SplitSimple
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Trace

/-!
# Equal traces of transposed operators

* `LinearMap.trace_eq_of_pairing_eq`: let `B : M × N → k` be a bilinear pairing of
  finite-dimensional vector spaces that is non-degenerate on both sides. If operators `P` on `M`
  and `Q` on `N` satisfy `B (P m) n = B m (Q n)`, then `P` and `Q` have the same trace.
* `TensorCat.scalarDim_ne_zero_of_simple`: in a pivotal fusion category over an algebraically
  closed field the dimension of a simple object is not zero.
* `TensorCat.exists_scalarTrace_comp_ne_zero_left`,
  `TensorCat.exists_scalarTrace_comp_ne_zero_right`: in such a category the trace pairing
  `(f, g) ↦ tr (f ≫ g)` of `Hom(X, T)` with `Hom(T, X)` is non-degenerate on both sides: a
  non-zero `f` has a simple summand `i : x ⟶ X` and a simple quotient `p : T ⟶ x'` with
  `u = i ≫ f ≫ p` an isomorphism, and `g = p ≫ u⁻¹ ≫ i` gives `tr (f ≫ g) = dim x`.
* `TensorCat.trace_eq_of_scalarTrace_comp_eq`: operators on `Hom(X, T)` and on `Hom(T, X)` that
  are transposes of each other for the trace pairing have the same trace.

No sphericity and no hypothesis on the characteristic is used: the trace is the left trace of the
pivotal structure, which is cyclic.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple

universe w v u

/-- Two operators that are transposes of each other for a bilinear pairing which is
non-degenerate on both sides have the same trace. -/
theorem LinearMap.trace_eq_of_pairing_eq {k M N : Type*} [Field k] [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] [FiniteDimensional k M] [FiniteDimensional k N]
    (B : M →ₗ[k] N →ₗ[k] k) (hl : ∀ m, (∀ n, B m n = 0) → m = 0)
    (hr : ∀ n, (∀ m, B m n = 0) → n = 0) (P : Module.End k M) (Q : Module.End k N)
    (h : ∀ m n, B (P m) n = B m (Q n)) : LinearMap.trace k M P = LinearMap.trace k N Q := by
  have hinj1 : Function.Injective B.flip := by
    rw [injective_iff_map_eq_zero]
    intro n hn
    exact hr n fun m => by
      have := LinearMap.congr_fun hn m
      simpa using this
  have hinj2 : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro m hm
    exact hl m fun n => by
      have := LinearMap.congr_fun hm n
      simpa using this
  have h1 : Module.finrank k N ≤ Module.finrank k M := by
    have := LinearMap.finrank_le_finrank_of_injective hinj1
    rwa [Subspace.dual_finrank_eq] at this
  have h2 : Module.finrank k M ≤ Module.finrank k N := by
    have := LinearMap.finrank_le_finrank_of_injective hinj2
    rwa [Subspace.dual_finrank_eq] at this
  have hdim : Module.finrank k N = Module.finrank k (Module.Dual k M) := by
    rw [Subspace.dual_finrank_eq]
    exact le_antisymm h1 h2
  let e : N ≃ₗ[k] Module.Dual k M := B.flip.linearEquivOfInjective hinj1 hdim
  have hQ : e.conj Q = Module.Dual.transpose (R := k) P := by
    apply LinearMap.ext
    intro φ
    obtain ⟨n, rfl⟩ := e.surjective φ
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    apply LinearMap.ext
    intro m
    change B m (Q n) = B (P m) n
    exact (h m n).symm
  rw [← LinearMap.trace_conj' Q e, hQ, LinearMap.trace_transpose']

namespace TensorCat

section Pair

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]

/-- In a pivotal fusion category over an algebraically closed field, the dimension of a simple
object is not zero. -/
theorem scalarDim_ne_zero_of_simple (hC : IsFusion k C) (S : C) [Simple S] :
    PivotalCategoryB.scalarDim k S ≠ 0 := by
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := hC.unit_end
  have hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := fun X _ f =>
    exists_eq_smul_id_of_surjective_algebraMap (IsLocallyFinite.bijective_algebraMap_end k X).2 f
  let _ : ExactPairing (Sᘁ : C) S := PivotalCategoryB.leftDualPairing S
  have h1 := leftTrace_id_ne_zero_of_simple k hsplit S (Sᘁ : C)
  intro h0
  apply h1
  rw [← PivotalCategoryB.leftTrace_eq,
    ← endScalar_smul_id_eq hunit (PivotalCategoryB.leftTrace (𝟙 S))]
  have h2 : endScalar k (PivotalCategoryB.leftTrace (𝟙 S)) = 0 := h0
  rw [h2, zero_smul]

/-- The trace pairing of a fusion category is non-degenerate on the left: for every non-zero
`f : X ⟶ T` there is `g : T ⟶ X` with `tr (f ≫ g) ≠ 0`. -/
theorem exists_scalarTrace_comp_ne_zero_left (hC : IsFusion k C) {X T : C} (f : X ⟶ T)
    (hf : f ≠ 0) : ∃ g : T ⟶ X, PivotalCategoryB.scalarTrace k (f ≫ g) ≠ 0 := by
  have hker : HasKernels C := IsLocallyFinite.hasKernels k C
  obtain ⟨D⟩ := nonempty_decomposition_out k X
  obtain ⟨E⟩ := nonempty_decomposition_out k T
  obtain ⟨j, hj⟩ : ∃ j, D.ι j ≫ f ≠ 0 := by
    by_contra hcon
    apply hf
    rw [← D.total_comp f]
    exact Finset.sum_eq_zero fun j _ => by
      rw [not_not.mp fun hj => hcon ⟨j, hj⟩, comp_zero]
  obtain ⟨l, hl⟩ : ∃ l, (D.ι j ≫ f) ≫ E.π l ≠ 0 := by
    by_contra hcon
    apply hj
    rw [← E.comp_total (D.ι j ≫ f)]
    exact Finset.sum_eq_zero fun l _ => by
      rw [not_not.mp fun hl => hcon ⟨l, hl⟩, zero_comp]
  have hiso : IsIso ((D.ι j ≫ f) ≫ E.π l) := isIso_of_hom_simple hl
  refine ⟨E.π l ≫ inv ((D.ι j ≫ f) ≫ E.π l) ≫ D.ι j, ?_⟩
  have h1 : f ≫ E.π l ≫ inv ((D.ι j ≫ f) ≫ E.π l) ≫ D.ι j =
      (f ≫ E.π l ≫ inv ((D.ι j ≫ f) ≫ E.π l)) ≫ D.ι j := by
    simp only [Category.assoc]
  have h2 : D.ι j ≫ f ≫ E.π l ≫ inv ((D.ι j ≫ f) ≫ E.π l) = 𝟙 _ := by
    rw [← Category.assoc, ← Category.assoc]
    exact IsIso.hom_inv_id _
  rw [h1, PivotalCategoryB.scalarTrace_comp_comm, h2,
    ← PivotalCategoryB.scalarDim_eq_scalarTrace_id]
  exact scalarDim_ne_zero_of_simple k hC _

/-- The trace pairing of a fusion category is non-degenerate on the right: for every non-zero
`g : T ⟶ X` there is `f : X ⟶ T` with `tr (f ≫ g) ≠ 0`. -/
theorem exists_scalarTrace_comp_ne_zero_right (hC : IsFusion k C) {X T : C} (g : T ⟶ X)
    (hg : g ≠ 0) : ∃ f : X ⟶ T, PivotalCategoryB.scalarTrace k (f ≫ g) ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_scalarTrace_comp_ne_zero_left k hC g hg
  exact ⟨f, by rwa [PivotalCategoryB.scalarTrace_comp_comm]⟩

/-- In a pivotal fusion category over an algebraically closed field, operators `P` on
`Hom(X, T)` and `Q` on `Hom(T, X)` that are transposes of each other for the trace pairing
`(f, g) ↦ tr (f ≫ g)` have the same trace. -/
theorem trace_eq_of_scalarTrace_comp_eq [MonoidalPreadditive C] [MonoidalLinear k C]
    (hC : IsFusion k C) {X T : C} (P : Module.End k (X ⟶ T)) (Q : Module.End k (T ⟶ X))
    (h : ∀ (f : X ⟶ T) (g : T ⟶ X),
      PivotalCategoryB.scalarTrace k (P f ≫ g) = PivotalCategoryB.scalarTrace k (f ≫ Q g)) :
    LinearMap.trace k (X ⟶ T) P = LinearMap.trace k (T ⟶ X) Q := by
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := hC.unit_end
  have hXT : Module.Finite k (X ⟶ T) := IsLocallyFinite.finite_hom X T
  have hTX : Module.Finite k (T ⟶ X) := IsLocallyFinite.finite_hom T X
  let B : (X ⟶ T) →ₗ[k] (T ⟶ X) →ₗ[k] k :=
    LinearMap.mk₂ k (fun f g => PivotalCategoryB.scalarTrace k (f ≫ g))
      (fun f f' g => by
        rw [Preadditive.add_comp, PivotalCategoryB.scalarTrace_add k hunit])
      (fun c f g => by
        rw [Linear.smul_comp, PivotalCategoryB.scalarTrace_smul k hunit, smul_eq_mul])
      (fun f g g' => by
        rw [Preadditive.comp_add, PivotalCategoryB.scalarTrace_add k hunit])
      (fun c f g => by
        rw [Linear.comp_smul, PivotalCategoryB.scalarTrace_smul k hunit, smul_eq_mul])
  refine LinearMap.trace_eq_of_pairing_eq B (fun f hf => ?_) (fun g hg => ?_) P Q h
  · by_contra hne
    obtain ⟨g, hg⟩ := exists_scalarTrace_comp_ne_zero_left k hC f hne
    exact hg (hf g)
  · by_contra hne
    obtain ⟨f, hf⟩ := exists_scalarTrace_comp_ne_zero_right k hC g hne
    exact hf (hg f)

end Pair

end TensorCat
