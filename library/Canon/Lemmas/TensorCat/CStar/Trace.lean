import Canon.Lemmas.TensorCat.CStar.Decomposition
import Canon.Lemmas.TensorCat.CStar.HomTrace

/-!
# The weighted trace of a semisimple C*-category

Let `D` be a semisimple `ℂ`-linear category with a positive dagger and finitely many classes of
simple objects, and let `w` assign a real weight to each class. The weighted trace
`TensorCat.wTrace w Y` on the endomorphisms of `Y` is the sum over the classes `i` of `w i` times
the trace of the action on the morphisms from the chosen object of `i` to `Y`.

* `TensorCat.wTrace_comp_comm`: the trace is tracial across objects,
  `Tr_X (f ≫ g) = Tr_Y (g ≫ f)`.
* `TensorCat.wTrace_eq_sum_compress`, `TensorCat.wTrace_eq_sum`: the trace in an isometric
  decomposition of `Y`, as the sum of the traces of the compressions to the summands and as the
  weighted sum of the diagonal coefficients.
* `TensorCat.wTrace_of_simple`, `TensorCat.wTrace_id`: the trace on a simple object, and the
  trace of an identity.
* `TensorCat.wTrace_star`: the trace of the adjoint is the conjugate of the trace.
* `TensorCat.wTrace_comp_dagger_nonneg`, `TensorCat.wTrace_comp_dagger_eq_zero_iff`: for
  non-negative weights the trace is positive, and it is faithful on an object all of whose simple
  constituents have positive weight.
* `TensorCat.wTrace_conj`: the trace is invariant under conjugation by an isomorphism.
-/

universe v u

open CategoryTheory
open scoped ComplexOrder

namespace TensorCat

open DaggerCategory

attribute [local instance] DaggerCategory.starRingEnd DaggerCategory.starModuleEnd

section U3

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [IsLocallyFinite ℂ D]
  [IsSemisimple D] [DaggerCategory D] [IsCStarCat D] [Finite (SimpleClass D)]
  (w : SimpleClass D → ℝ)

omit [IsLocallyFinite ℂ D] [IsSemisimple D] [DaggerCategory D] [IsCStarCat D] in
/-- **U3a.** The weighted trace as a finite sum. -/
theorem wTrace_apply (Y : D) (x : End Y) :
    wTrace w Y x = ∑ᶠ i : SimpleClass D, (w i : ℂ) * homTrace i.out Y x := by
  have := Fintype.ofFinite (SimpleClass D)
  rw [wTrace, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.smul_apply, smul_eq_mul]

omit [IsSemisimple D] [DaggerCategory D] [IsCStarCat D] in
/-- **U3b.** The trace is tracial across objects. -/
theorem wTrace_comp_comm {X Y : D} (f : X ⟶ Y) (g : Y ⟶ X) :
    wTrace w X (f ≫ g) = wTrace w Y (g ≫ f) := by
  rw [wTrace_apply, wTrace_apply]
  exact finsum_congr fun i => by rw [homTrace_comp_comm]

omit [IsSemisimple D] [DaggerCategory D] [IsCStarCat D] in
/-- **U3e.** The trace of the identity. -/
theorem wTrace_id (Y : D) :
    wTrace w Y (𝟙 Y) = ∑ᶠ i : SimpleClass D, (w i : ℂ) * (Module.finrank ℂ (i.out ⟶ Y) : ℂ) := by
  rw [wTrace_apply]
  exact finsum_congr fun i => by rw [homTrace_id]

omit [IsSemisimple D] [DaggerCategory D] [IsCStarCat D] in
/-- **U3f.** The trace on a simple object. -/
theorem wTrace_of_simple (S : D) [Simple S] (x : End S) :
    wTrace w S x = (w (SimpleClass.mk S) : ℂ) * endScalar ℂ x := by
  rw [wTrace_apply, finsum_eq_single _ (SimpleClass.mk S), homTrace_out_of_simple, if_pos rfl]
  intro i hi
  rw [homTrace_out_of_simple, if_neg hi, mul_zero]

omit [IsSemisimple D] [DaggerCategory D] [IsCStarCat D] in
/-- **U3i.** The trace is invariant under conjugation by an isomorphism. -/
theorem wTrace_conj {X Y : D} (e : X ≅ Y) (x : End X) :
    wTrace w Y (e.inv ≫ x ≫ e.hom) = wTrace w X x := by
  rw [wTrace_comp_comm, Category.assoc, e.hom_inv_id, Category.comp_id]

omit [IsSemisimple D] [IsCStarCat D] in
/-- **U3j.** The trace is additive over an isometric decomposition: the trace of `x` is the sum
of the traces of its compressions to the summands. -/
theorem wTrace_eq_sum_compress {Y : D} (d : IsometricDecomposition Y) (x : End Y) :
    wTrace w Y x = ∑ a, wTrace w (d.cls a).out (d.v a ≫ x ≫ dagger (d.v a)) := by
  have h1 : ∑ a, (x ≫ dagger (d.v a)) ≫ d.v a = x := by
    calc ∑ a, (x ≫ dagger (d.v a)) ≫ d.v a = x ≫ ∑ a, dagger (d.v a) ≫ d.v a := by
          rw [Preadditive.comp_sum]
          exact Finset.sum_congr rfl fun a _ => Category.assoc _ _ _
      _ = x := by
          rw [d.sum_dagger_comp]
          exact Category.comp_id _
  conv_lhs => rw [← h1]
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => wTrace_comp_comm w (x ≫ dagger (d.v a)) (d.v a)

omit [IsSemisimple D] [IsCStarCat D] in
/-- **U3d.** The trace in an isometric decomposition. -/
theorem wTrace_eq_sum {Y : D} (d : IsometricDecomposition Y) (x : End Y) :
    wTrace w Y x = ∑ a, (w (d.cls a) : ℂ) * daggerInner (d.v a ≫ x) (d.v a) := by
  rw [wTrace_eq_sum_compress w d x]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [wTrace_of_simple, SimpleClass.mk_out, daggerInner, Category.assoc]

/-- **U3c.** The trace of the adjoint is the conjugate of the trace. -/
theorem wTrace_star (Y : D) (x : End Y) : wTrace w Y (star x) = starRingEnd ℂ (wTrace w Y x) := by
  obtain ⟨d⟩ := nonempty_isometricDecomposition Y
  rw [wTrace_eq_sum w d, wTrace_eq_sum w d, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, Complex.conj_ofReal, conj_daggerInner, star_end_eq, daggerInner_comp_left,
    dagger_dagger]

/-- **U3g.** Non-negative weights give a positive trace. -/
theorem wTrace_comp_dagger_nonneg (hw : ∀ i, 0 ≤ w i) {Y Z : D} (f : Y ⟶ Z) :
    0 ≤ wTrace w Y (f ≫ dagger f) := by
  obtain ⟨d⟩ := nonempty_isometricDecomposition Y
  rw [wTrace_eq_sum w d]
  refine Finset.sum_nonneg fun a _ => mul_nonneg (Complex.zero_le_real.mpr (hw _)) ?_
  rw [← Category.assoc, daggerInner_comp_left, dagger_dagger]
  exact daggerInner_self_nonneg _

/-- **U3h.** The trace is faithful on an object all of whose simple constituents have positive
weight. -/
theorem wTrace_comp_dagger_eq_zero_iff (hw : ∀ i, 0 ≤ w i) {Y Z : D}
    (hY : ∀ i : SimpleClass D, (∃ u : i.out ⟶ Y, u ≠ 0) → 0 < w i) (f : Y ⟶ Z) :
    wTrace w Y (f ≫ dagger f) = 0 ↔ f = 0 := by
  constructor
  · intro h
    obtain ⟨d⟩ := nonempty_isometricDecomposition Y
    have hterm : ∀ a, daggerInner (d.v a ≫ f ≫ dagger f) (d.v a)
        = daggerInner (d.v a ≫ f) (d.v a ≫ f) := fun a => by
      rw [← Category.assoc, daggerInner_comp_left, dagger_dagger]
    rw [wTrace_eq_sum w d, Finset.sum_eq_zero_iff_of_nonneg] at h
    · refine d.hom_ext fun a => ?_
      have ha := h a (Finset.mem_univ a)
      rw [hterm] at ha
      have hva : d.v a ≠ 0 := by
        intro h0
        have h1 := d.comp_dagger_self a
        rw [h0, Limits.zero_comp] at h1
        exact SimpleClass.id_out_ne_zero (d.cls a) h1.symm
      have hwa : (w (d.cls a) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (hY (d.cls a) ⟨d.v a, hva⟩).ne'
      rw [Limits.comp_zero]
      exact (daggerInner_self_eq_zero_iff _).mp ((mul_eq_zero.mp ha).resolve_left hwa)
    · intro a _
      rw [hterm]
      exact mul_nonneg (Complex.zero_le_real.mpr (hw _)) (daggerInner_self_nonneg _)
  · rintro rfl
    rw [Limits.zero_comp]
    exact map_zero _

end U3

end TensorCat
