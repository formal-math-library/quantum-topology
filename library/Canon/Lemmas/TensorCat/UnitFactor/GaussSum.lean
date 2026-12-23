/-
The Gauss sums of a factor on representatives of the simple objects that it preserves.
-/
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.Lemmas.TensorCat.UnitFactor.Basic

/-!
# The Gauss sums of a factor of the unit object

* `TensorCat.UnitFactor.gaussSum_eq_sum_of_preserved`: the Gauss sums of a factor `s` on a maximal
  set of non-isomorphic simple objects preserved by `s`.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace TensorCat

/-- The Gauss sum of a factor `s` is `∑ θ_i^ε d_i²` over any maximal set of non-isomorphic simple
objects `S i` with `s ⊗ S i ≅ S i`, where `θ_i` is the scalar by which the twist acts on `S i`, and
`d_i` the one by which the trace of the identity of `S i` acts on `s`. -/
theorem UnitFactor.gaussSum_eq_sum_of_preserved (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    (θ : 𝟭 C ≅ 𝟭 C) (s : UnitFactor C) (ε : ℤˣ) {ι : Type*} [Fintype ι] (S : ι → C)
    [∀ i, Simple (S i)] (hS : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hs : ∀ X : C, Simple X →
      (Nonempty ((s.subobject : C) ⊗ X ≅ X) ↔ ∃ i, Nonempty (S i ≅ X)))
    (t d : ι → k) (ht : ∀ i, θ.hom.app (S i) = t i • 𝟙 (S i))
    (hd : ∀ i, s.subobject.arrow ≫ ribbonDim θ (S i) = d i • s.subobject.arrow) :
    s.gaussSum k θ ε = ∑ i, t i ^ (ε : ℤ) * d i ^ 2 := by
  have hr : s.simples = Set.range fun i => SimpleClass.mk (S i) := Set.ext fun a =>
    (hs a.out inferInstance).trans <| exists_congr fun i => by
      rw [← SimpleClass.mk_eq_mk_iff, SimpleClass.mk_out]
  have hinj : Function.Injective fun i => SimpleClass.mk (S i) := fun i j h =>
    hS i j ((SimpleClass.mk_eq_mk_iff _ _).1 h)
  rw [gaussSum, hr, finsum_mem_range hinj, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (S i)
  rw [twistScalar_eq_of_iso k θ e, ribbonDim_eq_of_iso θ e, s.scalar_eq k (hd i), twistScalar, ht i,
    endScalar_smul_id k (id_nonzero (S i))]

end TensorCat
