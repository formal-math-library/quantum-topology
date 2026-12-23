import Canon.Lemmas.Supplements.CobordismAction.Proofs.AttachedBoxes

/-!
# Attached chains

A box with several intervals in a direction `d` is a chain.  It is attached along its faces with only
one vertex in a direction of `A` as soon as first the faces over the vertices of `d` are attached in
this way, and then the boxes over its intervals, along their faces with only one vertex in a
direction of `A` or in `d`.

## Main results

* `CobordismSingularities.AreAttached.chains`: the attached chains.
-/

open CategoryTheory HigherCat
open CobordismLow.Local

noncomputable section

namespace CobordismSingularities

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {S S' S'' : Diagram N} {J : Type}
  {r : S ⟶ S'} {r' : S' ⟶ S''} {A : Set (Fin N)} {c c' c'' : Fin N → SimplexCategory} {d : Fin N}

/-- **Chains.**  When the faces over the vertices of a direction `d` are attached to `S`, which gives
`S'`, and the boxes over the intervals of `d` are attached to `S'`, which gives `S''`, then the whole
boxes are attached to `S`, which gives `S''`. -/
theorem AreAttached.chains (hC : IsTarget C) [Mono r] [Mono r']
    (v : Fin ((c d).len + 1) → ∀ i, Fin ((c' i).len + 1) ↪o Fin ((c i).len + 1))
    (hv : ∀ x i, i ≠ d → Function.Surjective (v x i)) (hvd : ∀ x, Set.range (v x d) = {x})
    {q : Fin ((c d).len + 1) →
      (corep (Index.mk 1 c') ⟶ (part (loopedFaces (insert d A) c)).toDiagram)}
    (hq : ∀ x, q x ≫ (part (loopedFaces (insert d A) c)).ι = faceMap (v x) (.refl (Fin 1)))
    (w : Fin (c d).len → ∀ i, Fin ((c'' i).len + 1) ↪o Fin ((c i).len + 1))
    (hw : ∀ e i, i ≠ d → Function.Surjective (w e i))
    (hwd : ∀ e, Set.range (w e d) = {e.castSucc, e.succ})
    {a : J → (corep (Index.mk 1 c) ⟶ S'')}
    {t : J → ((part (loopedFaces (insert d A) c)).toDiagram ⟶ S')}
    (ht : ∀ j, t j ≫ r' = (part (loopedFaces (insert d A) c)).ι ≫ a j)
    {s : J → ((part (loopedFaces A c)).toDiagram ⟶ S)}
    (hs : ∀ j, s j ≫ r =
      Sub.homOfLE (part_mono (loopedFaces_mono (Set.subset_insert d A))) ≫ t j)
    (h : AreAttached C r (part (loopedFaces A c')).ι
      fun p : J × Fin ((c d).len + 1) => q p.2 ≫ t p.1)
    (h' : AreAttached C r' (part (loopedFaces (insert d A) c'')).ι
      fun p : J × Fin (c d).len => faceMap (w p.2) (.refl (Fin 1)) ≫ a p.1) :
    AreAttached C (r ≫ r') (part (loopedFaces A c)).ι a :=
  (((areAttached_iff_vertices hC v hv hvd hq hs).2 h).comp_iff ht).1
    ((areAttached_iff_intervals hC (Set.mem_insert d A) w hw hwd ht).2 h')

end CobordismSingularities

end
