import Canon.Lemmas.SatakeTheory.Tori.OneLabel.ClopenLifts

/-!
# Clopen lifts along the projection of a fibre product

Where the identifications of images of points under a morphism lift on clopen parts, they do so
along the projections of its fibre products.

## Main results

* `SatakeTheory.Tori.HasClopenLifts.fiberProductSnd`
* `SatakeTheory.Tori.injective_fiberProductSnd_map`
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.Tori

variable {k : Type u} [CommRing k] {X Y Z : ClassicalPrestack k}
  {F : X.toBasedCategory ⥤ᵇ Z.toBasedCategory} {G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory}

/-- The image of the first component of a morphism of a fibre product. -/
theorem map_fst_eq {y b : FiberProductPoint F G} (m : y ⟶ b) :
    F.map m.fst = y.iso.hom ≫ G.map m.snd ≫ b.iso.inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact m.w

/-- **Clopen lifts pass to fibre products.** -/
theorem HasClopenLifts.fiberProductSnd {y : (fiberProduct F G).obj}
    (h : HasClopenLifts F y.fst) : HasClopenLifts (fiberProductSnd F G) y :=
  fun w (m : y.snd ⟶ w.snd) hr => by
  obtain ⟨n, e, he, hl⟩ := h w.fst (y.iso.hom ≫ G.map m ≫ w.iso.inv) hr
  refine ⟨n, e, he, fun i b φ hb hφ => (hl i b.fst φ.fst hb hφ).imp (fun ⟨g, hg⟩ => ?_)
    fun hn b' ψ hb' hb'' g hg => hn b'.fst ψ.fst hb' hb'' g.fst ?_⟩
  · refine ⟨{ fst := g, snd := m ≫ φ.snd, w := ?_ }, rfl⟩
    rw [hg, map_fst_eq φ]
    simp
  · rw [map_fst_eq g, map_fst_eq φ, map_fst_eq ψ, show g.snd = m ≫ φ.snd ≫ ψ.snd from hg]
    simp

/-- Morphisms into a fibre product that agree in the second component agree where those of the
first do with their images. -/
theorem injective_fiberProductSnd_map {y b : (fiberProduct F G).obj}
    (h : Function.Injective (F.map : (y.fst ⟶ b.fst) → _)) :
    Function.Injective ((ClassicalPrestack.fiberProductSnd F G).map : (y ⟶ b) → _) :=
  fun g g' hg => FiberProductPoint.Hom.ext (h (by
    rw [map_fst_eq g, map_fst_eq g', show g.snd = g'.snd from hg])) hg

end SatakeTheory.Tori
