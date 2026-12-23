import Canon.Lemmas.FurtherTheory.SetCentres.KeepMember
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Models.FurtherTheory.SetCentres.PairMaps
import Canon.Models.FurtherTheory.SetCentres.PointEquivalences
import Canon.Models.FurtherTheory.SetCentres.UnderlyingSets

/-!
# Algebras in sets over the unions of points

An algebra over the little `0`-cubes in sets is a set with a base point.

## Main results

* `FurtherTheory.SetCentres.areNaturallyEquivalentOver_of_pointedSet`: algebras with isomorphic
  pointed sets are naturally equivalent.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  ChainFactorization FactorizationHomology

noncomputable section

namespace FurtherTheory.SetCentres

variable {β β' : nerve (RectFam.{1} 0) ⟶ nerve TypeProd}

/-- Every member of a value is detected. -/
theorem IsFamilyAlgebra.detects (h : IsFamilyAlgebra β) (t) (K : RectFam.{1} 0) (i) :
    Detects (snd Δ[0] (nerve (RectFam.{1} 0)) ≫ β) t K i := by
  refine exists_detects h.snd_over t K (fun a b => ?_) i
  obtain ⟨K', g, hK, hg, hgc⟩ := exists_keepMember K b
  refine ⟨t, Edge.id t, K', g, rfl, hK, fun a' => ?_, hg, h.coCartesian g hgc⟩
  exact iff_of_true ((congrArg (fun φ : Fin _ → Option (Fin _) => φ a' ≠ none)
    (indexMap_id moduleVertex t)).mpr (Option.some_ne_none _)) (Subsingleton.elim (α := Fin 1) _ _)

/-- Algebras over the unions of points with a bijection of the values at one point that preserves
the base points are naturally equivalent. -/
theorem areNaturallyEquivalentOver_of_pointedSet (h : IsFamilyAlgebra β) (h' : IsFamilyAlgebra β')
    (u : total.obj ((functorOfNerveMap β).obj onePoint) ≅
      total.obj ((functorOfNerveMap β').obj onePoint))
    (hb : ∀ (f : noPoint ⟶ onePoint) (x x'), u.hom (total.map ((functorOfNerveMap β).map f) x) =
      total.map ((functorOfNerveMap β').map f) x') :
    AreNaturallyEquivalentOver TypeProd.proj β β' := by
  have key := areNaturallyEquivalentOver_of_point h.snd_over h'.snd_over
    (fun _ _ _ f hf => h.coCartesian f hf) (fun _ _ _ f hf => h'.coCartesian f hf)
    h.detects h'.detects (fun _ => u) (fun {t t'} e => by
      obtain rfl : t = t' := stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
      obtain rfl : e = Edge.id t := Edge.ext (stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
      have hid : ∀ Φ : Δ[0] ⊗ nerve (RectFam.{1} 0) ⟶ nerve TypeProd,
          total.map ((sliceMap Φ (Edge.id t)).app onePoint) = 𝟙 _ := fun Φ =>
        (congrArg (fun φ => total.map (φ.app onePoint)) (sliceMap_id Φ t)).trans (total.map_id _)
      exact (congrArg (· ≫ u.hom) (hid _)).trans ((Category.id_comp _).trans
        ((Category.comp_id _).symm.trans (congrArg (u.hom ≫ ·) (hid _)).symm))) fun _ => hb
  have key' := CatTransfer.areNaturallyEquivalentOver_comp_left
    (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (nerve (RectFam.{1} 0)))) key
  rwa [lift_snd_assoc, lift_snd_assoc, Category.id_comp, Category.id_comp] at key'

end FurtherTheory.SetCentres

end
