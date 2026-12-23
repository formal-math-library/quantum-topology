/-
The hypercohomology of a piecewise constant complex.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Split.PiecewiseConstant
import Canon.Lemmas.TopologicalTheories.SkeinFloer.HypercohomologyTransport

/-!
# The hypercohomology of a piecewise constant complex

On finitely many disjoint open pieces covering a space, a piecewise constant complex whose pieces
have one-dimensional hypercohomology has, in that degree, hypercohomology of dimension the number
of pieces.

## Main results

* `FarTopology.SkeinFloer.rank_hypercohomology_eq_card_of_pieceGenerators`: the count.
-/

universe u

open CategoryTheory Limits TopologicalSpace Topology Opposite MicrolocalSheaf

noncomputable section

namespace FarTopology.SkeinFloer

variable {k : Type u} [Field k] {X : TopCat.{u}} {ι : Type*} [Finite ι] {Z : ι → TopCat.{u}}
  {e : ∀ i, Z i ⟶ X}

/-- **The count for a piecewise constant complex.** -/
theorem rank_hypercohomology_eq_card_of_pieceGenerators (he : ∀ i, IsOpenEmbedding (e i))
    (hd : Pairwise fun a b => Disjoint (Set.range (e a)) (Set.range (e b)))
    (hc : ∀ x, ∃ i, x ∈ Set.range (e i))
    (K : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} k) X)) (d : ι → ℤ)
    (s : ∀ j, (K.obj.homology j).presheaf.obj (op ⊤))
    (hs : ∀ j, IsPieceGenerator (degreePiece (fun i => pieceOpens (he i)) d j)
      (K.obj.homology j) (s j)) (n : ℤ)
    (hF : ∀ i, Nonempty ((ClassicalLanglands.hypercohomology k (Z i) n).obj
      (singlePlus (d i) (rankOneSheaf k (Z i))) ≃ₗ[k] k)) :
    Module.rank k ((ClassicalLanglands.hypercohomology k X n).obj K) =
      (Nat.card ι : Cardinal) := by
  have hS : Pairwise fun a b => Disjoint (pieceOpens (he a)) (pieceOpens (he b)) := fun a b hab =>
    disjoint_iff.2 (pieceOpens_inf_eq_bot he hd hab)
  have h := finite_finrank_hypercohomology_eq_card_of_iso_single he hd hc K d
    (fun i => rankOneSheaf k (Z i)) n (fun i => by
      let := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{u} k) X)
      let := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{u} k) (Z i))
      exact nonempty_derivedInverseImage_iso_single_of_pieceGenerators hS (e i)
        (fun z => ⟨z, trivial, rfl⟩) hs) hF
  have := h.1
  rw [← Module.finrank_eq_rank, h.2]

end FarTopology.SkeinFloer

end
