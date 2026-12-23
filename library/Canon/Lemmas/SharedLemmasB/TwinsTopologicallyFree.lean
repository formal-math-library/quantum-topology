/-
Three notions of a topologically free module over the formal power series.
-/
import Canon.Hadic.Module
import Canon.Lemmas.FormalHom.Coordinates
import Canon.Lemmas.FormalHom.SeriesAdic
import Canon.Lemmas.Hadic.TensorBasis
import Canon.Lemmas.Hadic.TopologicalBasis
import Canon.Lemmas.RingTheory.HopfAlgebra.Topological.FiniteFree
import Mathlib.Algebra.Module.Shrink

/-!
# Topologically free modules

Let `k` be a field.  The library has three notions of a topologically free module over `k⟦X⟧`: a
module with a topological basis, `Hadic.IsTopologicallyFree`, a module isomorphic to the series over
some vector space, `Module.TopologicallyFree`, and the objects of the category
`Hadic.TopologicallyFreeModule`.  They agree, and so do the two notions of a topological basis.

## Main results

* `SharedLemmasB.TopologicallyFree.isTopologicalBasis_iff`: the topological bases agree.
* `SharedLemmasB.TopologicallyFree.topologicallyFree_iff`: the topologically free modules agree.
* `SharedLemmasB.TopologicallyFree.topologicallyFree_iff_exists_module`: a module with an action of an
  algebra is topologically free exactly when it comes from an object of the category.
-/

open PowerSeries FormalHom Hadic

universe u v w

noncomputable section

namespace SharedLemmasB.TopologicallyFree

variable {k : Type u} [Field k]

/-- The two modules of formal series over a vector space are the same, coefficient by
coefficient. -/
def seriesEquiv (A : Type v) [AddCommGroup A] [Module k A] :
    PowerSeriesModule k A ≃ₗ[k⟦X⟧] Series A where
  toFun x := Series.mk fun n => PowerSeriesModule.coeff (k := k) n x
  invFun y := PowerSeriesModule.ofCoeffs (Series.coeff y)
  left_inv _ := PowerSeriesModule.ext_coeff fun _ => rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c x := Series.ext (funext fun n => by
    rw [RingHom.id_apply, Series.coeff_smul_apply]
    exact PowerSeriesModule.coeff_smul n c x)

/-- Constant series correspond. -/
theorem seriesEquiv_const {A : Type v} [AddCommGroup A] [Module k A] (a : A) :
    seriesEquiv (k := k) A (PowerSeriesModule.const a) = Series.mk (Pi.single 0 a) :=
  Series.ext (funext fun n => (PowerSeriesModule.coeff_const (k := k) a n).trans
    (Pi.single_apply 0 a n).symm)

variable {V : Type v} [AddCommGroup V] [Module k⟦X⟧ V] {ι : Type w} {e : ι → V}

/-- The coordinates in a topological basis identify the module with the `0`-convergent families. -/
def coordEquiv (he : IsTopologicalBasis k e) : V ≃ₗ[k⟦X⟧] zeroConvergentSubmodule k ι k⟦X⟧ :=
  LinearEquiv.ofBijective (he.coord.codRestrict _ he.isZeroConvergent_coord)
    ⟨fun _ _ h => he.coord_injective (congrArg Subtype.val h), fun a => by
      have := he.isAdicComplete
      obtain ⟨x, hx⟩ := (IsZeroConvergent.smul_right k a.2 e).exists_hasSum k
      exact ⟨x, Subtype.ext (he.coord_eq a.2 hx)⟩⟩

/-- A linear isomorphism carries topological bases to topological bases. -/
theorem isTopologicalBasis_map {W : Type*} [AddCommGroup W] [Module k⟦X⟧ W]
    (he : IsTopologicalBasis k e) (f : V ≃ₗ[k⟦X⟧] W) : IsTopologicalBasis k fun i => f (e i) := by
  have := he.isAdicComplete
  refine ⟨isAdicComplete_of_linearEquiv (X : k⟦X⟧) f, fun x => ?_⟩
  obtain ⟨a, ⟨ha, hs⟩, hu⟩ := he.existsUnique_coord (f.symm x)
  refine ⟨a, ⟨ha, ?_⟩, fun b hb => hu b ⟨hb.1, ?_⟩⟩
  · simpa using hs.map k f.toLinearMap
  · simpa using hb.2.map k f.symm.toLinearMap

/-- The constant series at a basis of a vector space are a topological basis. -/
theorem isTopologicalBasis_const {A : Type*} [AddCommGroup A] [Module k A]
    (b : Module.Basis ι k A) :
    IsTopologicalBasis k fun i => (Series.mk (Pi.single 0 (b i)) : Series A) := by
  classical
  refine isTopologicalBasis_of_span_of_eq_zero _ inferInstance (fun x => ?_) fun a _ hs => ?_
  · obtain ⟨y, hy⟩ := (Series.exists_eq_X_smul_iff (k := k) (x - (b.repr (x.coeff 0)).sum
      fun i a => (C a : k⟦X⟧) • (Series.mk (Pi.single 0 (b i)) : Series A))).2 (by
        rw [Series.coeff_sub, Pi.sub_apply, Finsupp.sum, Series.coeff_sum, sub_eq_zero]
        conv_lhs => rw [← b.linearCombination_repr (x.coeff 0), Finsupp.linearCombination_apply]
        exact Finset.sum_congr rfl fun i _ => by simp [Series.coeff_zero_smul])
    exact ⟨_, y, by rw [← hy]; abel⟩
  · funext j
    have h1 := hs.map k (LinearMap.proj j ∘ₗ Series.coord b)
    have h2 := hasSum_of_eq_zero k (x := fun i => (LinearMap.proj j ∘ₗ Series.coord b)
      (a i • (Series.mk (Pi.single 0 (b i)) : Series A))) {j} fun i hi => by
        have hne : j ≠ i := fun h => hi (by simp [h])
        simp [Series.coord_single, hne]
    have h3 := h1.unique k h2
    simpa [Series.coord_single] using h3.symm

/-- A topological basis identifies the module with the series over any vector space with a basis
on the same index type. -/
theorem exists_linearEquiv_series (he : IsTopologicalBasis k e) {A : Type*} [AddCommGroup A]
    [Module k A] (b : Module.Basis ι k A) :
    ∃ g : Series A ≃ₗ[k⟦X⟧] V, ∀ i, g (Series.mk (Pi.single 0 (b i))) = e i := by
  classical
  refine ⟨(Series.equivZeroConvergent b).trans (coordEquiv he).symm, fun i => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
  exact Subtype.ext ((Series.coord_single b i).trans (he.coord_basis i).symm)

/-- **The two notions of a topological basis agree.** -/
theorem isTopologicalBasis_iff (e : ι → V) :
    Module.IsTopologicalBasis (k := k) e ↔ IsTopologicalBasis k e := by
  constructor
  · rintro ⟨A, _, _, b, f, hf⟩
    have h := isTopologicalBasis_map (isTopologicalBasis_const b)
      ((seriesEquiv (k := k) A).symm.trans f)
    convert h using 2 with i
    rw [← hf, LinearEquiv.trans_apply, ← seriesEquiv_const (k := k), LinearEquiv.symm_apply_apply]
  · intro he
    obtain ⟨g, -⟩ := exists_linearEquiv_series he Finsupp.basisSingleOne
    have : Small.{v} (ι →₀ k) := small_of_injective (f := fun x => g (Series.mk (Pi.single 0 x)))
      fun x y h => Pi.single_injective 0 (g.injective h)
    let b : Module.Basis ι k (Shrink.{v} (ι →₀ k)) :=
      Finsupp.basisSingleOne.map (Shrink.linearEquiv k (ι →₀ k)).symm
    obtain ⟨f, hf⟩ := exists_linearEquiv_series he b
    exact ⟨_, inferInstance, inferInstance, b, (seriesEquiv _).trans f, fun i => by
      rw [LinearEquiv.trans_apply, seriesEquiv_const, hf]⟩

/-- **The two notions of a topologically free module agree.** -/
theorem topologicallyFree_iff : Module.TopologicallyFree k V ↔ IsTopologicallyFree k V := by
  constructor
  · rintro ⟨A, _, _, ⟨f⟩⟩
    let b := Module.Basis.ofVectorSpace k A
    let e := fun i => f (PowerSeriesModule.const (b i))
    have he : Function.Injective e := fun i j h => b.injective (by
      have h' := congrArg (PowerSeriesModule.coeff 0) (f.injective h)
      rwa [PowerSeriesModule.coeff_const, PowerSeriesModule.coeff_const, if_pos rfl, if_pos rfl]
        at h')
    exact ⟨Set.range e, (isTopologicalBasis_iff _).1
      ⟨A, _, _, b.reindex (Equiv.ofInjective e he), f, fun i => by
        rw [Module.Basis.reindex_apply]
        exact Equiv.apply_ofInjective_symm he i⟩⟩
  · rintro ⟨s, hs⟩
    obtain ⟨A, _, _, -, f, -⟩ := (isTopologicalBasis_iff _).2 hs
    exact ⟨A, _, _, ⟨f⟩⟩

/-- **A topologically free module with an action of an algebra is an object of the category** of
topologically free modules over the algebra, up to isomorphism. -/
theorem topologicallyFree_iff_exists_module {A : Type w} [Ring A] [Algebra k⟦X⟧ A] {N : Type u}
    [AddCommGroup N] [Module k⟦X⟧ N] (Φ : A →ₐ[k⟦X⟧] Module.End k⟦X⟧ N) :
    Module.TopologicallyFree k N ↔
      ∃ (M : TopologicallyFreeModule k A) (f : Series M.V ≃ₗ[k⟦X⟧] N),
        ∀ a v, f (Series.endAlgEquiv (M.ρ a) v) = Φ a (f v) := by
  constructor
  · rintro ⟨V, _, _, ⟨f⟩⟩
    let g := (seriesEquiv (k := k) V).symm.trans f
    refine ⟨⟨V, (Series.endAlgEquiv (k := k) (V := V)).symm.toAlgHom.comp
      ((g.symm.conjAlgEquiv k⟦X⟧).toAlgHom.comp Φ)⟩, g, fun a v => ?_⟩
    have h := (Series.endAlgEquiv (k := k) (V := V)).apply_symm_apply
      (g.symm.conjAlgEquiv k⟦X⟧ (Φ a))
    exact (congrArg g (LinearMap.congr_fun h v)).trans (g.apply_symm_apply _)
  · rintro ⟨M, f, -⟩
    exact ⟨M.V, _, _, ⟨(seriesEquiv M.V).trans f⟩⟩

end SharedLemmasB.TopologicallyFree

end
