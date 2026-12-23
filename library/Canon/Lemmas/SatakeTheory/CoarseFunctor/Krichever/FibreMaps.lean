import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ColourMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.SectionCoefficients
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.TensorVectors

/-!
# Maps of fibres in equivalent categories

Sheaves on some spaces and their pullbacks may be replaced by equivalent monoidal categories.  The
maps of fibres of maps over a chart, and those given by vectors of a colour, are then the same.

## Main results

* `SatakeTheory.CoarseFunctor.map_fibreMapOn`: maps over a chart.
* `SatakeTheory.CoarseFunctor.comp_map_tensorVector`: vectors of a colour.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.Monoidal

noncomputable section

namespace SatakeTheory.CoarseFunctor

section

variable {T S D T' S' D' : Type*} [Category* T] [Category* S] [Category* D] [Category* T']
  [Category* S'] [Category* D'] {F : T ⥤ S} {G : S ⥤ D} {H : T ⥤ D} (φ : F ⋙ G ≅ H) {tT : T ⥤ T'}
  {tS : S ⥤ S'} {tD : D ⥤ D'} {F' : T' ⥤ S'} {G' : S' ⥤ D'} {H' : T' ⥤ D'} (φ' : F' ⋙ G' ≅ H')
  (ωF : F ⋙ tS ≅ tT ⋙ F') (ωG : G ⋙ tD ≅ tS ⋙ G') (ωH : H ⋙ tD ≅ tT ⋙ H')
  (hω : ∀ K, tD.map (φ.hom.app K) ≫ ωH.hom.app K =
    ωG.hom.app (F.obj K) ≫ G'.map (ωF.hom.app K) ≫ φ'.hom.app (tT.obj K))

include hω

/-- The map of fibres of a map over a member of a cover, in other categories. -/
theorem map_fibreMapOn {K L : T} (v : F.obj K ⟶ F.obj L) :
    ωH.inv.app K ≫ tD.map (fibreMapOn φ v) =
      fibreMapOn φ' (ωF.inv.app K ≫ tS.map v ≫ ωF.hom.app L) ≫ ωH.inv.app L := by
  have h₁ : tD.map (φ.hom.app L) = (ωG.hom.app (F.obj L) ≫ G'.map (ωF.hom.app L) ≫
      φ'.hom.app (tT.obj L)) ≫ ωH.inv.app L := by
    rw [← hω, Category.assoc, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  have h₂ : ωH.inv.app K ≫ tD.map (φ.inv.app K) = φ'.inv.app (tT.obj K) ≫ G'.map (ωF.inv.app K) ≫
      ωG.inv.app (F.obj K) := by
    rw [← cancel_mono (tD.map (φ.hom.app K)), Category.assoc, ← tD.map_comp, Iso.inv_hom_id_app,
      ← cancel_mono (ωH.hom.app K)]
    simp only [Category.assoc, hω, Iso.inv_hom_id_app_assoc]
    rw [← G'.map_comp_assoc, Iso.inv_hom_id_app]
    simp
  have h₃ : ωG.inv.app (F.obj K) ≫ tD.map (G.map v) = G'.map (tS.map v) ≫ ωG.inv.app (F.obj L) :=
    (ωG.inv.naturality v).symm
  rw [fibreMapOn, fibreMapOn, tD.map_comp, tD.map_comp, reassoc_of% h₂, reassoc_of% h₃, h₁]
  simp

end

section

variable {A C P D E : Type*} [Category* A] [Category* C] [Category* P] [Category* D]
  [MonoidalCategory D] [Category* E] [MonoidalCategory E] {p F : A ⥤ C} {y : C ⥤ P} {z : A ⥤ P}
  {tC : C ⥤ D} {tP : P ⥤ E} {G : D ⥤ E} [G.Monoidal] {V : D} (ζ : p ⋙ y ≅ z)
  (ω : y ⋙ tP ≅ tC ⋙ G) (θ : F ⋙ tC ≅ (p ⋙ tC) ⋙ tensorLeft V) [tP.Full] [tP.Faithful]

/-- The image of a vector under the map of a vector of the colour. -/
theorem comp_map_tensorVector (u : 𝟙_ E ⟶ G.obj V) {N : A} (x : 𝟙_ E ⟶ tP.obj (z.obj N)) :
    x ≫ tP.map ((tensorVector ζ ω θ u).app N) =
      (vectorMul G u (x ≫ tP.map (ζ.inv.app N) ≫ ω.hom.app (p.obj N)) ≫ G.map (θ.inv.app N)) ≫
        ω.inv.app (F.obj N) := by
  have h₁ : (tensorValue ζ ω θ).inv.app N = G.obj V ◁ (tP.map (ζ.inv.app N) ≫
      ω.hom.app (p.obj N)) ≫ μ G V _ ≫ G.map (θ.inv.app N) ≫ ω.inv.app (F.obj N) := by
    simp [tensorValue]
  have h₂ : tP.map ((tensorVector ζ ω θ u).app N) = coordAt u ((tensorValue ζ ω θ).inv.app N) :=
    (congrArg tP.map (Category.comp_id ((tensorVector ζ ω θ u).app N)).symm).trans
      ((map_tensorVector_comp ζ ω θ (N := N) u (𝟙 _)).trans (congrArg (coordAt u)
        ((congrArg (_ ≫ ·) (tP.map_id _)).trans (Category.comp_id _))))
  rw [h₂, h₁, ← comp_coordAt]
  refine (Category.assoc _ _ _).symm.trans ((comp_coordAt_mul (G := G) u _ _).trans ?_)
  exact (Category.assoc _ _ _).symm

end

end SatakeTheory.CoarseFunctor

end
