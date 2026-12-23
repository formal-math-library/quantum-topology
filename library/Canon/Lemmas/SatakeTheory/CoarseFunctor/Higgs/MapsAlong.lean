/-
Maps of torsors along a map of groups.
-/
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Induced
import Canon.Lemmas.LanglandsSpectral.LS.GroupRestriction

/-!
# Maps of torsors along a map of groups

A map of torsors along a map of groups commutes with translations, and maps of torsors extend along
it uniquely.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry SchemeTorsor
open LanglandsSpectral (TorsorMapAlong)
open scoped MonObj

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'}

variable {Y Y' : Over (Spec (CommRingCat.of k))} {f : Y' ⟶ Y}
  {Z : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) Y'}
  {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y'}
  {W : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) Y}
  {N : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}

/-- Translations commute with maps of torsors along a map of groups. -/
theorem act_lift_along (w : TorsorMapAlong π W N) {T : Over (Spec (CommRingCat.of k))}
    (p : T ⟶ W.tot) (g : T ⟶ (Spec (.of H')).asOver (Spec (.of k))) :
    (lift p g ≫ W.act) ≫ w.hom =
      lift (p ≫ w.hom) (g ≫ algHomEquivSpec (π : H →ₐ[k] H')) ≫ N.act := by
  rw [Category.assoc, w.act_hom, comp_lift_assoc]
  simp

/-- Maps of torsors extend along a map of groups. -/
theorem exists_mapOver_along (z : TorsorMapAlong π Z E) (w : TorsorMapAlong π W N)
    (m : MapOver f Z W) : ∃ n : MapOver f E N, z.hom ≫ n.hom = m.hom ≫ w.hom := by
  obtain ⟨θ, ⟨h₁, h₂, h₃⟩, -⟩ := existsUnique_induced_desc (algHomEquivSpec (π : H →ₐ[k] H')) z.hom
    z.hom_proj z.act_hom (q := f) (F := N) (m.hom ≫ w.hom)
    (by rw [Category.assoc, w.hom_proj, m.isPullback.w])
    (by
      rw [reassoc_of% m.act_hom, w.act_hom, comp_lift_assoc]
      simp)
  exact ⟨⟨θ, isPullback_of_equivariant θ h₂ h₃, h₃⟩, h₁⟩

/-- Such an extension is the only one. -/
theorem hom_eq_of_along (z : TorsorMapAlong π Z E) {n n' : MapOver f E N}
    (h : z.hom ≫ n.hom = z.hom ≫ n'.hom) : n.hom = n'.hom :=
  (existsUnique_induced_desc (algHomEquivSpec (π : H →ₐ[k] H')) z.hom z.hom_proj z.act_hom (q := f)
    (F := N) (z.hom ≫ n'.hom)
    (by rw [Category.assoc, n'.isPullback.w, ← Category.assoc, z.hom_proj])
    (by
      rw [reassoc_of% z.act_hom, n'.act_hom, comp_lift_assoc]
      simp)).unique ⟨h, n.isPullback.w, n.act_hom⟩ ⟨rfl, n'.isPullback.w, n'.act_hom⟩

end SatakeTheory.CoarseFunctor
