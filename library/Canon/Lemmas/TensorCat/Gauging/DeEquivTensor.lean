/-
The tensor product of a de-equivariantization is the one over the algebra of functions.
-/
import Canon.TensorCat.Gauging.DeEquivariantization

/-!
# The tensor product over the algebra of functions on the group

The monoidal structure `deEquivTensorCategory ι` on the `A`-modules is the tensor product over `A`,
and any other monoidal structure that is one has the same tensor products, by a unique isomorphism
under the projections `M ⊗ N → M ⊗_A N`.

## Main results

* `TensorCat.isTensorOver_deEquivTensorCategory`: it is the tensor product over `A`.
* `TensorCat.existsUnique_iso_deEquivTensorCategory`: the choice in it is harmless.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

universe v w u

variable {k : Type v} [Field k] {G : Type v} [Group G] [Finite G] {D : Type u} [Category.{w} D]
  [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D] [IsIdempotentComplete D]
  {ι : Rep.FinDim k G ⥤ D} [ι.Braided]

/-- The monoidal structure of a de-equivariantization is the tensor product over the algebra `A` of
functions on the group: `M ⊗_A N` is the coequalizer of the two actions on `M ⊗ N`. -/
theorem isTensorOver_deEquivTensorCategory (hι : IsTensorFunctor k ι) :
    IsTensorOver (deEquivAlgebra ι).X (deEquivTensorCategory ι) (deEquivProjection ι) :=
  (deEquivTensorCategory_spec ι hι).1

/-- Any tensor product over `A` has the same tensor products, by a unique isomorphism under the
projections. -/
theorem existsUnique_iso_deEquivTensorCategory (hι : IsTensorFunctor k ι)
    (M N : Mod D (deEquivAlgebra ι).X) {m : MonoidalCategory (Mod D (deEquivAlgebra ι).X)}
    {L : (Mod.forget (deEquivAlgebra ι).X : Mod D (deEquivAlgebra ι).X ⥤ D).LaxMonoidal}
    (h : IsTensorOver (deEquivAlgebra ι).X m L) :
    ∃! f : ((deEquivTensorCategory ι).tensorObj M N).X ≅ (m.tensorObj M N).X,
      (deEquivProjection ι).μ M N ≫ f.hom = L.μ M N := by
  obtain ⟨w, ⟨hc⟩⟩ := (isTensorOver_deEquivTensorCategory hι).2.2 M N
  obtain ⟨w', ⟨hc'⟩⟩ := h.2.2 M N
  have he := hc.comp_coconePointUniqueUpToIso_hom hc' WalkingParallelPair.one
  exact ⟨hc.coconePointUniqueUpToIso hc', he, fun f hf =>
    Iso.ext (Cofork.IsColimit.hom_ext hc (hf.trans he.symm))⟩

end TensorCat

end
