import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.MoritaSimplex
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.ReflectContext
import Canon.Lemmas.ShortProofs.HigherFusion.WittStrings

/-!
# Linear 3-categories that are equivalent to those in the Witt space

A linear 3-category over super vector spaces with duals and a weak equivalence to one in the Witt
space satisfies the conditions on the linear 3-categories in the Witt space.

## Main results

* `FurtherNotions.MugerFibre.IsMoritaSimplex.reindex`, `FurtherNotions.MugerFibre.isMoritaSimplex_of_pairs`:
  simplices of the Morita 4-category and their restrictions.
* `FurtherNotions.MugerFibre.isMoritaSimplex_of_isWeakEquivalence`: sources of weak equivalences.
-/

universe w u

open CategoryTheory HigherFusion TensorCat
open LinearGrayCat.Functor (IsWeakEquivalence)
open FurtherProofs.MultifusionClassification
open ShortProofs.HigherFusion (InvertibleContext)

namespace FurtherNotions.MugerFibre

section

variable {k : Type w} [Field k] {ι κ : Type} {D : LinearGrayCat.{w, u} k ι}

/-- Restrictions of a simplex are simplices. -/
theorem IsMoritaSimplex.reindex (h : IsMoritaSimplex D) (c : κ → ι) :
    IsMoritaSimplex (D.reindex c) where
  generates_unit i := h.generates_unit (c i)
  nonempty i j := h.nonempty (c i) (c j)
  isFiniteSemisimple := h.isFiniteSemisimple
  hasAdjoints := h.hasAdjoints
  hasDuals x := h.hasDuals x
  two_faithful := h.two_faithful
  two_dominant := h.two_dominant

/-- Being a simplex is a condition on the restrictions to two objects. -/
theorem isMoritaSimplex_of_pairs (h : ∀ i j, IsMoritaSimplex (D.reindex ![i, j])) :
    IsMoritaSimplex D where
  generates_unit i := (h i i).generates_unit 0
  nonempty i j := (h i j).nonempty 0 1
  isFiniteSemisimple {i j} := (h i j).isFiniteSemisimple (i := 0) (j := 1)
  hasAdjoints {i j _ _} := (h i j).hasAdjoints (i := 0) (j := 1)
  hasDuals {i j} x := (h i j).hasDuals (i := 0) (j := 1) x
  two_faithful {i j} := (h i j).two_faithful (i := 0) (j := 1)
  two_dominant {i j} := (h i j).two_dominant (i := 0) (j := 1)

end

variable {k : Type u} [Field k] {ι : Type}

/-- The source of a weak equivalence to a string of Witt equivalences over super vector spaces is
one if its objects have duals. -/
theorem isMoritaSimplex_of_isWeakEquivalence_fin {n : ℕ}
    {X Y : CentralCat.{u, u} k (Fin (n + 1)) (SuperVec k).1} (Φ : X ⟶ Y)
    (hΦ : IsWeakEquivalence Φ.functor) (hX : X.toGrayCat.HasDuals)
    (hY : IsMoritaSimplex Y.toGrayCat ∧ ∀ i, IsNondegenerateOver k (Y.central.fn i)) :
    IsMoritaSimplex X.toGrayCat ∧ ∀ i, IsNondegenerateOver k (X.central.fn i) := by
  obtain ⟨Y, rfl⟩ := (exists_contextOver_iff Y).2 hY
  refine (exists_contextOver_iff X).1 ⟨(InvertibleContext.of_isWeakEquivalence
    (WittContext.invertibleContext Y) Φ hΦ hX).toWittContext fun {i j} x h =>
      WittContext.not_isZero Y (Φ.functor.obj i j x) ?_, rfl⟩
  have := ((Φ.functor.fn i j).linear x x).1
  rw [← (Φ.functor.fn i j).map_id]
  exact CategoryTheory.Functor.map_isZero _ h

/-- **A linear 3-category with duals and a weak equivalence to one in the Witt space** satisfies the
conditions on these. -/
theorem isMoritaSimplex_of_isWeakEquivalence {X Y : CentralCat.{u, u} k ι (SuperVec k).1}
    (Φ : X ⟶ Y) (hΦ : IsWeakEquivalence Φ.functor) (hX : X.toGrayCat.HasDuals)
    (hY : IsMoritaSimplex Y.toGrayCat) (hY' : ∀ i, IsNondegenerateOver k (Y.central.fn i)) :
    IsMoritaSimplex X.toGrayCat ∧ ∀ i, IsNondegenerateOver k (X.central.fn i) := by
  have h (i j : ι) := isMoritaSimplex_of_isWeakEquivalence_fin (n := 1)
    (CentralCat.reindexHom ![i, j] Φ)
    ⟨fun a b => hΦ.isEquivalence (![i, j] a) (![i, j] b),
      fun a b => hΦ.generates (![i, j] a) (![i, j] b)⟩
    (fun x => hX x) ⟨hY.reindex _, fun a => hY' (![i, j] a)⟩
  exact ⟨isMoritaSimplex_of_pairs fun i j => (h i j).1, fun i => (h i i).2 0⟩

end FurtherNotions.MugerFibre
