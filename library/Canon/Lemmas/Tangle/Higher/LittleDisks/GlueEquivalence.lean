import Canon.Lemmas.Tangle.Higher.LittleDisks.BallEquivalence
import Canon.Lemmas.Tangle.Higher.LittleDisks.Comparison
import Canon.Lemmas.Tangle.Higher.LittleDisks.Filling

/-!
# Framed tangles are made of placements and tangles in the disk

The map from the bar construction of the placements of little disks and the tuples of tangles in the
disk to the framed tangles is a weak equivalence at every level.

## Main results

* `HigherTangle.isWeakEquivalence_gluePairing_desc`.
-/

open CategoryTheory Opposite Simplicial InfinityCat HigherBord HigherCat
open CobordismProgram.Bisimplicial (diag)
open SatakeTheory.AnimatedEquivalence

namespace HigherCat

universe u

variable {J : Type} [Category.{u} J] {P : Jᵒᵖ ⥤ SSet.{u}} {Φ Φ' : J ⥤ Type u}

/-- An isomorphism of the coefficients is one of the bar constructions. -/
theorem isIso_diag_coefficientBarMap (β : Φ ≅ Φ') :
    IsIso (diag.map (coefficientBarMap (P := P) (P' := P) (𝟭 J) (𝟙 P) β.hom)) := by
  refine ⟨diag.map (coefficientBarMap (P := P) (P' := P) (𝟭 J) (𝟙 P) β.inv), ?_, ?_⟩
  · refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨⟨c, g⟩, x⟩ => ?_
    exact barSimplex_ext (P := P) (ConcreteCategory.congr_hom (β.hom_inv_id_app (c.obj 0)) g) rfl
  · refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨⟨c, g⟩, x⟩ => ?_
    exact barSimplex_ext (P := P) (ConcreteCategory.congr_hom (β.inv_hom_id_app (c.obj 0)) g) rfl

end HigherCat

namespace HigherTangle

variable (m k : ℕ)

/-- The tuples of tangles at a fixed multi-index. -/
noncomputable def diskTuplesIso (Q : (Fin k → SimplexCategory)ᵒᵖ) :
    (currySecond (diskTuples m k)).obj Q ≅
      littleDisksTang m k ⋙ (evaluation _ _).obj ((zeroAddIndex k).op.obj Q) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    ext T
    exact DiskTuple.reindex_id _

/-- **Placements filled with tuples of tangles in the disk** give all framed tangles, up to weak
equivalence. -/
theorem isWeakEquivalence_gluePairing_desc (K : (Fin (m + k) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (gluePairing m k K).desc := by
  have e : (gluePairing m k K).desc = diag.map (coefficientBarMap
      (P := (placements m).flip.obj ((headIndex m k).op.obj K))
      (P' := (placements m).flip.obj ((headIndex m k).op.obj K)) (𝟭 _) (𝟙 _)
        (diskTuplesIso m k ((tailIndex m k).op.obj K)).hom) ≫
      (fillPairing m k ((headIndex m k).op.obj K)
        ((zeroAddIndex k).op.obj ((tailIndex m k).op.obj K))).desc ≫
        (walledIso K.unop).hom ≫ (ballTangι m k).app K := by
    refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun ⟨⟨c, T⟩, x⟩ => ?_
    exact congrArg (fun T => (gluePairing m k K).pair (j := c.obj (Fin.last _)) L T x)
      (NatTrans.naturality_apply (diskTuplesIso m k ((tailIndex m k).op.obj K)).hom
        (c.map (homOfLE (Fin.zero_le (Fin.last _)))) T)
  have h := @isWeakEquivalence_of_isIso _ _ _ (isIso_diag_coefficientBarMap
    (P := (placements m).flip.obj ((headIndex m k).op.obj K))
    (diskTuplesIso m k ((tailIndex m k).op.obj K)))
  have h' := isWeakEquivalence_of_isIso (walledIso K.unop).hom
  exact e ▸ h.comp ((isWeakEquivalence_fillPairing_desc m k _ _).comp
    (h'.comp (isWeakEquivalence_ballTangι K)))

end HigherTangle
