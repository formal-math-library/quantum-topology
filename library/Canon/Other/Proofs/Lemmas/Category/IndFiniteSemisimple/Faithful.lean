import Canon.Other.Proofs.Category.IndFiniteSemisimple
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Basic

/-!
# Faithful functors detect compact objects

In the ind-completion of a finite semisimple category an object is compact as soon as a faithful
cocontinuous additive functor sends it to a compact object, as it then has finitely many simple
summands.
-/

open CategoryTheory Limits

namespace Canon

universe w v u u'

variable {k : Type w} [Field k] {M : Type u} [Category.{v} M] [Abelian M] [Linear k M]
  [IsIndFiniteSemisimple k M] {N : Type u'} [Category.{v} N] [Preadditive N]
  [HasCoproducts.{v} N] [HasFiniteCoproducts N] [HasFilteredColimitsOfSize.{v, v} N]

include k in
/-- An object is compact if its image under a faithful cocontinuous additive functor is. -/
theorem IsIndFiniteSemisimple.isFinitelyPresentable_of_faithful (F : M ⥤ N) [F.Faithful]
    [F.Additive] [PreservesColimitsOfSize.{v, v} F] {X : M}
    (hX : IsFinitelyPresentable.{v} (F.obj X)) : IsFinitelyPresentable.{v} X := by
  have : Fact (Cardinal.aleph0.{v}).IsRegular := Cardinal.fact_isRegular_aleph0
  obtain ⟨ι, f, c, hf, ⟨hc⟩, ⟨a⟩⟩ := IsIndFiniteSemisimple.exists_simple_cofan (k := k) X
  let hc' := isColimitCofanMkObjOfIsColimit F f c.inj
    (IsColimit.ofIsoColimit hc (Cofan.ext (Iso.refl _)))
  have : IsFinitelyPresentable.{v} (F.obj X) := hX
  have : IsFinitelyPresentable.{v} (Cofan.mk (F.obj c.pt) fun i ↦ F.map (c.inj i)).pt :=
    isCardinalPresentable_of_iso (F.mapIso a).symm Cardinal.aleph0.{v}
  have : Finite ι := finite_of_isFinitelyPresentable_cofan hc' fun i h ↦ by
    have := hf i
    exact id_nonzero (f i) (F.map_injective (by rwa [F.map_id, F.map_zero]))
  exact (IsIndFiniteSemisimple.isFinitelyPresentable_iff_exists_cofan k X).2
    ⟨ι, this, f, c, hf, ⟨hc⟩, ⟨a⟩⟩

end Canon
