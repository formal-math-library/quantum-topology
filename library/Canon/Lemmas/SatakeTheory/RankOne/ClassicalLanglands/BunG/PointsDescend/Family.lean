import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.BunG.Family
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.BunG.Isom.Chart

/-!
# Families over subalgebras of the parameters

For a linearly reductive group each family of torsors on a two-chart curve over `R` comes from a
subalgebra of `R` of finite type.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)

universe u

namespace SatakeTheory.RankOne.ClassicalLanglands.BunG

open ClassicalLanglands.Picard (TwoChartCurve)

variable {k : Type u} [Field k] {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R']

/-- An injective map of parameters stays injective over a chart. -/
theorem map_id_injective (A : Type u) [CommRing A] [Algebra k A] (f : R' →ₐ[k] R)
    (hf : Function.Injective f) :
    Function.Injective (Algebra.TensorProduct.map f (AlgHom.id k A)) := by
  have h : ∀ x, Algebra.TensorProduct.map f (AlgHom.id k A) x = f.toLinearMap.rTensor A x :=
    fun x ↦ by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul r a => simp
      | add x y hx hy => simp only [map_add, hx, hy]
  intro x y hxy
  rw [h, h] at hxy
  exact Module.Flat.rTensor_preserves_injective_linearMap f.toLinearMap hf hxy

/-- Finitely many functions over a chart are defined over all large enough subalgebras. -/
theorem exists_fg_subset_range (A : Type u) [CommRing A] [Algebra k A]
    (s : Finset (R ⊗[k] A)) :
    ∃ S₀ : Subalgebra k R, S₀.FG ∧ ∀ S, S₀ ≤ S →
      (s : Set (R ⊗[k] A)) ⊆ Set.range (Algebra.TensorProduct.map S.val (AlgHom.id k A)) := by
  obtain ⟨V, hV, hs⟩ := TensorProduct.exists_finite_submodule_left_of_setFinite
    (s : Set (R ⊗[k] A)) s.finite_toSet
  obtain ⟨W, hW⟩ := (Module.Finite.iff_fg.mp hV : V.FG)
  refine ⟨Algebra.adjoin k (W : Set R), ⟨W, rfl⟩, fun S hS x hx ↦ ?_⟩
  have hVS : V ≤ Subalgebra.toSubmodule S := by
    rw [← hW]
    exact Submodule.span_le.mpr fun r hr ↦ hS (Algebra.subset_adjoin hr)
  obtain ⟨t, rfl⟩ := hs hx
  clear hx
  refine ⟨(Submodule.inclusion hVS).rTensor A t, ?_⟩
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v a => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

namespace TwoChartTorsor

/-- Changes of parameters compose over a chart. -/
theorem map_map_id {S A : Type u} [CommRing S] [Algebra k S] [CommRing A] [Algebra k A]
    {f : R' →ₐ[k] R} {g : S →ₐ[k] R'} {h : S →ₐ[k] R} (e : ∀ x, f (g x) = h x) (x : S ⊗[k] A) :
    Algebra.TensorProduct.map h (AlgHom.id k A) x = Algebra.TensorProduct.map f (AlgHom.id k A)
      (Algebra.TensorProduct.map g (AlgHom.id k A) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r a => simp [e]
  | add x y hx hy => simp only [map_add, hx, hy]

end TwoChartTorsor

end SatakeTheory.RankOne.ClassicalLanglands.BunG

end
