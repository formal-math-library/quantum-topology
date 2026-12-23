import Canon.Lemmas.ClassicalLanglands.BunBorel.InducedExists
import Canon.Lemmas.SatakeTheory.VacuumChart.TorusSection

/-!
# The bundle induced from a torus bundle

A bundle of the torus induces a bundle of the Borel subgroup, which has an equivariant section over
it.

## Main result

* `LanglandsStatement.BunUnipotentPoint.exists_isTorusSection`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open HopfAlgebra.BorelTorus

namespace LanglandsStatement.BunUnipotentPoint

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ]

/-- **The bundle induced from the torus bundle**: it has a section over this bundle. -/
theorem exists_isTorusSection (hG : IsReductive k H) (P : BorelTorus k H Λ)
    {X : Over (Spec (CommRingCat.of k))} (F : SchemeTorsor P.torusGroup X) :
    ∃ (E : SchemeTorsor P.borelGroup (X ⊗ (algSpec (CommRingCat.of k)).obj (.op (.of k k))))
      (u : E.tot ⟶ F.tot) (hu : InducesTorusTorsor (fst X _) E F u)
      (G : SchemeTorsor P.ambientGroup (X ⊗ (algSpec (CommRingCat.of k)).obj (.op (.of k k))))
      (w : E.tot ⟶ G.tot) (hw : InducesGroupTorsor (𝟙 _) E G w)
      (s : (ofField hu hw).torusTorsor.tot ⟶ E.tot), IsTorusSection (z := ofField hu hw) s := by
  classical
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨r, hr⟩ := P.exists_torusRetraction hinj hA
  have := flat_borelGroup_hom (P := P)
  have := locallyOfFinitePresentation_borelGroup_hom (P := P)
  have : IsAffineHom P.borelGroup.hom :=
    inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k (H ⧸ P.borel)))))
  let q := fst X ((algSpec (CommRingCat.of k)).obj (.op (.of k k)))
  obtain ⟨E, s, hs, hsa⟩ :=
    SchemeTorsor.exists_induced_of_monHom P.torusInclusion (F.pullback q)
  obtain ⟨⟨b, T, t, ht, G, w, hw⟩, rfl⟩ := exists_bunInduced_bundle_eq hinj hr ⟨_, E⟩
  have ht' := ((inducesTorusTorsor_iff hinj hr).1 ht).2
  obtain ⟨θ, ⟨hθ, hθp, hθa⟩, -⟩ := SchemeTorsor.existsUnique_induced_desc (𝟙 P.torusGroup)
    (s ≫ t) (by rw [Category.assoc, ht.comp_proj, Category.comp_id, hs]) (by
      rw [reassoc_of% hsa, ht', comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.assoc,
        Category.assoc, torusInclusion_borelProjection hr]) (q := q) (F.pullbackFst q)
    (F.pullbackFst_proj q) (by rw [F.act_pullbackFst, Category.comp_id])
  have hu : InducesTorusTorsor q E F (t ≫ θ) := (inducesTorusTorsor_iff hinj hr).2
    ⟨by rw [Category.assoc, hθp, reassoc_of% ht.comp_proj], by
      rw [reassoc_of% ht', hθa, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc]⟩
  exact ⟨E, _, hu, G, w, hw, s, ⟨(Category.assoc _ _ _).symm.trans hθ, hs, hsa⟩⟩

end LanglandsStatement.BunUnipotentPoint

end
