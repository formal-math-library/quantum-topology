import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.GeneratedProduct
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Slide
import Canon.Lemmas.StatementNotions.Supercohomology.WittObjectClasses
import Canon.Lemmas.StatementNotions.Supercohomology.WittProduct

/-!
# The super Witt classes of products

The super Witt classes of a relative tensor product over super vector spaces are the products of
those of the factors.

* `HigherFusion.WittObject.superClassAt_product`: the classes of a product.
-/

universe u

open CategoryTheory HigherFusion TensorCat
open FurtherProofs.RelativeProduct

namespace FurtherProofs.MultifusionClassification

variable {k : Type u} [Field k] [IsAlgClosed k] {ι : Type}

/-- The endomorphisms of a unit, if `sVect` is their Müger centre. -/
abbrev superEnd {X : CentralCat.{u, u} k ι (SuperVec k).1} {i : ι}
    (h : IsNondegenerateOver k (X.central.fn i)) : SVectNondegenerate k where
  carrier := X.toGrayCat.EndUnit i
  isFusion := by
    have : IsFusion k (SuperVec k).1 := VecG.isFusion
    obtain ⟨h₁, ⟨_, _⟩, ⟨_, _⟩, -⟩ := h
    exact isFusion_of_fullyFaithful k h₁ (X.central.fn i)
  embedding := X.central.fn i
  embedding_linear := ⟨h.linear.1, h.linear.2, h.fullyFaithful⟩
  essImage_embedding := h.essImage_eq

/-- The classes of a product over super vector spaces are the products of the classes. -/
theorem superClass_superEnd_over [CharZero k] {X V L : CentralCat.{u, u} k ι (SuperVec k).1}
    {Φ : MultifusionClassification.over X V ⟶ L} (hΦ : IsDenseEmbedding Φ.functor) (i : ι)
    (hX : IsNondegenerateOver k (X.central.fn i)) (hV : IsNondegenerateOver k (V.central.fn i))
    (hL : IsNondegenerateOver k (L.central.fn i)) :
    (superEnd hL).superClass = (superEnd hX).superClass * (superEnd hV).superClass := by
  let D := restricted (𝟭 (SuperVec k).1) V
  let Ψ : relativeProduct X D ⟶ L.toGrayCat := Φ.functor
  obtain ⟨_, _⟩ := hX.fullyFaithful
  obtain ⟨_, _⟩ := hV.fullyFaithful
  have : (D.central.fn i).Full := inferInstanceAs (𝟭 _ ⋙ V.central.fn i).Full
  have : (D.central.fn i).Faithful := inferInstanceAs (𝟭 _ ⋙ V.central.fn i).Faithful
  have : (Ψ.endMap i).Full := hΦ.full_endMap i
  have : (Ψ.endMap i).Faithful := hΦ.faithful_endMap i
  have := (superEnd hX).isFusion
  have := (superEnd hV).isFusion
  have := (superEnd hL).isFusion
  have hb : IsIso (balance X (restricted (𝟭 _) V) i (SuperVec.fermionLine k)) := inferInstance
  refine SVectNondegenerate.superClass_eq_mul_of_generation (A := superEnd hX) (B := superEnd hV)
    (M := superEnd hL) (firstCorner Ψ i) (secondCorner Ψ i) (centralize_corners Ψ i)
    ((Ψ.endMap i).mapIso (@asIso _ _ _ _ _ hb)) fun N _ => ?_
  obtain ⟨f, g, p, -, -, hp⟩ := exists_hom_corners (Φ := Ψ) i hΦ N
  exact ⟨f, g, p, hp⟩

end FurtherProofs.MultifusionClassification

namespace HigherFusion.WittObject

open FurtherProofs FurtherProofs.MultifusionClassification

variable {X Y : WittObject.{0, 0} ℂ} (i : X.index) (j : Y.index)

private theorem superClassAt_mk {L : CentralCat.{0, 0} ℂ (X.index × Y.index) (SuperVec ℂ).1}
    {Φ : MultifusionClassification.over (X.toCentralCat.reindex Prod.fst)
      (Y.toCentralCat.reindex Prod.snd) ⟶ L} (hΦ : IsDenseEmbedding Φ.functor) {h h₁ h₂} :
    superClassAt ⟨_, h, L, h₁, h₂⟩ (i, j) = X.superClassAt i * Y.superClassAt j :=
  superClass_superEnd_over hΦ (i, j) (X.isNondegenerateOver i) (Y.isNondegenerateOver j) (h₂ _)

/-- **The super Witt classes of a product** of linear 3-categories in the Witt space are the
products of the classes. -/
theorem superClassAt_product :
    (product.obj (X, Y)).superClassAt (i, j) = X.superClassAt i * Y.superClassAt j :=
  superClassAt_mk i j (isDenseEmbedding_arrowSummandsInclusion _)

end HigherFusion.WittObject
