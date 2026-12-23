/-
Spaces and Lie algebras of matrices over a larger field.
-/
import Canon.Lemmas.StatementNotions.SurfaceRelations.Basic
import Mathlib.Algebra.Lie.Killing
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Matrices over a larger field

A space `S` of matrices over `K` spans a space of matrices over a field `E` that contains `K`.  A
basis of `S` is a basis of it, and a matrix belongs to it exactly when every `K`-linear functional
of `E` takes it into `S`.  If `S` is a Killing Lie algebra, so is its span.

## Main results

* `StatementNotions.SurfaceRelations.mem_extendScalars_iff`: the span, by functionals.
* `StatementNotions.SurfaceRelations.finrank_extendScalars`: the dimension stays the same.
* `StatementNotions.SurfaceRelations.isKilling_extendLie`: the Killing form stays nondegenerate.
-/

open Module

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace StatementNotions.SurfaceRelations

variable {N : ℕ} {K : Type*} [Field K] (E : Type*) [Field E] [Algebra K E]

variable {E} in
/-- A matrix over the larger field is spanned by the matrices of `S` exactly when every functional
takes it into `S`. -/
theorem mem_extendScalars_iff {S : Submodule K (Matrix (Fin N) (Fin N) K)}
    {m : Matrix (Fin N) (Fin N) E} :
    m ∈ extendScalars E S ↔ ∀ φ : E →ₗ[K] K, m.map φ ∈ S := by
  classical
  refine ⟨fun h φ => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction generalizing φ with
    | mem x hx =>
      obtain ⟨s, hs, rfl⟩ := hx
      have e : (s.map (algebraMap K E)).map φ = φ 1 • s := by
        ext i j
        simp [Algebra.algebraMap_eq_smul_one, mul_comm]
      rw [e]
      exact S.smul_mem _ hs
    | zero =>
      rw [Matrix.map_zero _ (map_zero φ)]
      exact S.zero_mem
    | add x y _ _ hx hy =>
      rw [Matrix.map_add _ (map_add φ)]
      exact S.add_mem (hx φ) (hy φ)
    | smul c x _ hx => exact hx (φ ∘ₗ LinearMap.mulLeft K c)
  · let b := Basis.ofVectorSpace K E
    let s : Finset _ := Finset.univ.biUnion fun p : Fin N × Fin N => (b.repr (m p.1 p.2)).support
    have e : m = ∑ k ∈ s, b k • (m.map (b.coord k)).map (algebraMap K E) := by
      ext i j
      rw [Matrix.sum_apply]
      conv_lhs => rw [← b.linearCombination_repr (m i j), Finsupp.linearCombination_apply,
        Finsupp.sum_of_support_subset _ (s := s) (Finset.subset_biUnion_of_mem
          (fun p : Fin N × Fin N => (b.repr (m p.1 p.2)).support) (Finset.mem_univ (i, j))) _
          fun k _ => zero_smul K (b k)]
      exact Finset.sum_congr rfl fun k _ => by simp [Algebra.smul_def, mul_comm]
    rw [e]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, h _, rfl⟩)

/-- A basis of a space of matrices is a basis of its span over a larger field. -/
theorem exists_basis_extendScalars {ι : Type*} {S : Submodule K (Matrix (Fin N) (Fin N) K)}
    (c : Basis ι K S) : ∃ c' : Basis ι E (extendScalars E S), ∀ i,
      (c' i : Matrix (Fin N) (Fin N) E) =
        (c i : Matrix (Fin N) (Fin N) K).map (algebraMap K E) := by
  let v : ι → Matrix (Fin N) (Fin N) E := fun i => (c i : Matrix _ _ K).map (algebraMap K E)
  have hv : LinearIndependent E v := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    refine (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_
    have h1 : ∑ k ∈ s, φ (g k) • c k = 0 := by
      refine Subtype.ext ?_
      ext i j
      have := congrArg φ (congrFun (congrFun hg i) j)
      simpa [v, Matrix.sum_apply, mul_comm (g _), ← Algebra.smul_def, mul_comm (φ _)] using this
    exact linearIndependent_iff'.1 c.linearIndependent s _ h1 i hi
  have hspan : Submodule.span E (Set.range v) = extendScalars E S := by
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨i, rfl⟩
      exact ⟨c i, (c i).2, rfl⟩
    · rintro _ ⟨s, hs, rfl⟩
      have key : ∀ x ∈ Submodule.span K (Set.range c),
          (x : Matrix (Fin N) (Fin N) K).map (algebraMap K E) ∈
            Submodule.span E (Set.range v) := fun x hx => by
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨i, rfl⟩ := hx
          exact Submodule.subset_span ⟨i, rfl⟩
        | zero => simp
        | add x y _ _ hx hy =>
          rw [Submodule.coe_add, Matrix.map_add _ (map_add _)]
          exact add_mem hx hy
        | smul a x _ hx =>
          convert Submodule.smul_mem _ (algebraMap K E a) hx
          ext i j
          simp
      exact key ⟨s, hs⟩ (c.mem_span _)
  exact ⟨(Basis.span hv).map (LinearEquiv.ofEq _ _ hspan), fun i => by simp [v]⟩

/-- The span over a larger field has the same dimension. -/
theorem finrank_extendScalars (S : Submodule K (Matrix (Fin N) (Fin N) K)) :
    finrank E (extendScalars E S) = finrank K S := by
  let c := Module.finBasis K S
  obtain ⟨c', -⟩ := exists_basis_extendScalars E c
  rw [finrank_eq_card_basis c', Fintype.card_fin]

/-- A Lie algebra of matrices with nondegenerate Killing form spans a Lie algebra with nondegenerate
Killing form over a larger field. -/
theorem isKilling_extendLie (L : LieSubalgebra K (Matrix (Fin N) (Fin N) K))
    [LieAlgebra.IsKilling K L] : LieAlgebra.IsKilling E (extendLie E L) := by
  let c : Basis (Fin (finrank K L)) K L := Module.finBasis K L
  obtain ⟨c₀, hc₀⟩ := exists_basis_extendScalars E (S := L.toSubmodule) c
  let c' : Basis (Fin (finrank K L)) E (extendLie E L) := c₀
  let f : L → extendLie E L := fun x =>
    ⟨(x : Matrix (Fin N) (Fin N) K).map (algebraMap K E), Submodule.subset_span ⟨x, x.2, rfl⟩⟩
  have hc : ∀ i, c' i = f (c i) := fun i => Subtype.ext (hc₀ i)
  have hlie : ∀ x y, f ⁅x, y⁆ = ⁅f x, f y⁆ := fun x y => Subtype.ext (by
    show (x.1 * y.1 - y.1 * x.1).map (algebraMap K E) =
      x.1.map (algebraMap K E) * y.1.map (algebraMap K E) -
        y.1.map (algebraMap K E) * x.1.map (algebraMap K E)
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul])
  have hrepr : ∀ x i, c'.repr (f x) i = algebraMap K E (c.repr x i) := fun x i => by
    have h1 : f x = ∑ k, algebraMap K E (c.repr x k) • c' k := by
      refine Subtype.ext ?_
      have h2 := congrArg (L.incl : L →ₗ[K] Matrix (Fin N) (Fin N) K) (c.sum_repr x)
      rw [map_sum] at h2
      ext a b
      have h3 := congrArg (algebraMap K E) (congrFun (congrFun h2 a) b)
      simp only [LieHom.coe_toLinearMap, LieSubalgebra.coe_incl, Matrix.sum_apply, map_sum] at h3
      have h4 := congrArg (fun z : Matrix (Fin N) (Fin N) E => z a b)
        (map_sum ((extendLie E L).incl : extendLie E L →ₗ[E] Matrix (Fin N) (Fin N) E)
          (fun k => algebraMap K E (c.repr x k) • c' k) Finset.univ)
      refine h3.symm.trans (Eq.trans ?_ h4.symm)
      rw [Matrix.sum_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [hc]; exact map_mul _ _ _
    rw [h1, c'.repr_sum_self]
  have had : ∀ x, LinearMap.toMatrix c' c' (LieAlgebra.ad E _ (f x)) =
      (LinearMap.toMatrix c c (LieAlgebra.ad K _ x)).map (algebraMap K E) := fun x => by
    ext i j
    rw [LinearMap.toMatrix_apply, LieAlgebra.ad_apply, hc, ← hlie, hrepr, Matrix.map_apply,
      LinearMap.toMatrix_apply, LieAlgebra.ad_apply]
  have hform : ∀ x y, killingForm E (extendLie E L) (f x) (f y) =
      algebraMap K E (killingForm K L x y) := fun x y => by
    rw [killingForm_apply_apply, killingForm_apply_apply, LinearMap.trace_eq_matrix_trace E c',
      LinearMap.trace_eq_matrix_trace K c, LinearMap.toMatrix_comp c' c' c',
      LinearMap.toMatrix_comp c c c, had, had, ← Matrix.map_mul]
    exact (AddMonoidHom.map_trace (algebraMap K E) _).symm
  have hdet : (LinearMap.BilinForm.toMatrix c' (killingForm E (extendLie E L))).det ≠ 0 := by
    have e : LinearMap.BilinForm.toMatrix c' (killingForm E (extendLie E L)) =
        (LinearMap.BilinForm.toMatrix c (killingForm K L)).map (algebraMap K E) := by
      ext i j
      rw [LinearMap.BilinForm.toMatrix_apply, hc, hc, hform, Matrix.map_apply,
        LinearMap.BilinForm.toMatrix_apply]
    rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero _).2 ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero c).1
      (LieAlgebra.IsKilling.killingForm_nondegenerate K L))
  have hnd := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero c').2 hdet
  exact ⟨(LieSubmodule.eq_bot_iff _).2 fun x hx => hnd.2 x fun y =>
    (LieIdeal.mem_killingCompl E (extendLie E L) ⊤).1 hx y trivial⟩

end StatementNotions.SurfaceRelations
