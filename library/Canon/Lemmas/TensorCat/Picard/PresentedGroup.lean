/-
The group of a presentation of the Brauer–Picard categorical group.
-/
import Canon.Lemmas.TensorCat.Picard.BrauerPicardType
import Canon.Lemmas.TensorCat.Picard.PresentationUnique

/-!
# The Brauer–Picard group of a presentation

* `TensorCat.BrauerPicardPresentation.nonempty_skeleton_mulEquiv`: the classes of objects of a
  presented category are the invertible bimodule categories up to equivalence.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w

/-- **A presentation gives the Brauer–Picard group**: the isomorphism classes of objects of `P`,
with the tensor product, are the invertible bimodule categories over `C` up to equivalence, with
the relative tensor product. -/
theorem BrauerPicardPresentation.nonempty_skeleton_mulEquiv {k : Type w} [Field k]
    {C : FinTensorCat.{w, w, w + 1} k} {P : Type*} [Category P] [MonoidalCategory P]
    (S : BrauerPicardPresentation k C P) :
    letI := BrauerPicardClasses.group (k := k) (C := C)
    Nonempty (Skeleton P ≃* BrauerPicardClasses k C) := by
  let := BrauerPicardClasses.group (k := k) (C := C)
  obtain ⟨e, ⟨_⟩⟩ := exists_brauerPicard_monoidalEquivalence S (brauerPicardPresentation C)
  exact (nonempty_skeleton_mulEquiv_brauerPicardClasses C).map <| .trans
    ⟨e.skeletonEquiv, fun x y => skeleton_skeletal _ ⟨(Functor.Monoidal.μIso
      ((skeletonEquivalence P).functor ⋙ e.functor ⋙ (skeletonEquivalence _).inverse) x y).symm⟩⟩

end TensorCat
