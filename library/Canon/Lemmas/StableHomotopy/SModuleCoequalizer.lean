import Canon.AlgebraicTopology.Spectrum.SModule.Basic

/-!
# Coequalizers of S-modules are S-modules

* `CoordinateFree.LSmashStructure.epi_smash_obj_map`: the functor `K ∧ −` preserves epimorphisms.
* `CoordinateFree.LSmashStructure.isSModule_of_isColimit_cofork`: a coequalizer, formed among
  `𝕃`-spectra, of two maps between S-modules is an S-module.
-/

universe u v

open CategoryTheory Limits

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}

namespace LSmashStructure

/-- The functor `K ∧ −` preserves epimorphisms: up to the symmetry it is `− ∧ K`, a left
adjoint. -/
theorem epi_smash_obj_map (K : 𝕃.Algebra) {X Y : 𝕃.Algebra} (p : X ⟶ Y) [Epi p] :
    Epi ((L.smash.obj K).map p) := by
  have := Functor.preservesEpimorphisms_of_adjunction (L.adj K)
  have : Epi ((L.smash.map p).app K) := (L.smash.flip.obj K).map_epi p
  have e : (L.smash.obj K).map p =
      (L.braid K X).hom ≫ (L.smash.map p).app K ≫ (L.braid K Y).inv := by
    rw [← Category.assoc, ← L.braid_naturality_right, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [e]
  infer_instance

/-- A coequalizer, formed among `𝕃`-spectra, of two maps between S-modules is an S-module: the
functor `S ∧ −` preserves epimorphisms and `λ` is natural. -/
theorem isSModule_of_isColimit_cofork {A B : 𝕃.Algebra} {f g : A ⟶ B} (c : Cofork f g)
    (hc : IsColimit c) (hA : L.IsSModule A) (hB : L.IsSModule B) : L.IsSModule c.pt := by
  have : IsIso (L.unitMap.app A) := hA
  have : IsIso (L.unitMap.app B) := hB
  have := epi_of_isColimit_cofork hc
  have := L.epi_smash_obj_map L.sphere c.π
  have hn : ∀ {X Y : 𝕃.Algebra} (k : X ⟶ Y) [IsIso (L.unitMap.app X)] [IsIso (L.unitMap.app Y)],
      k ≫ inv (L.unitMap.app Y) = inv (L.unitMap.app X) ≫ (L.smash.obj L.sphere).map k := by
    intro X Y k _ _
    rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
    exact (L.unitMap.naturality k).symm
  obtain ⟨d, hd⟩ := Cofork.IsColimit.desc' hc
    (inv (L.unitMap.app B) ≫ (L.smash.obj L.sphere).map c.π) (by
      rw [reassoc_of% (hn f), reassoc_of% (hn g), ← Functor.map_comp, ← Functor.map_comp,
        c.condition])
  have n := L.unitMap.naturality c.π
  dsimp only [Functor.id_obj, Functor.id_map] at n
  change IsIso (L.unitMap.app c.pt)
  refine ⟨d, ?_, ?_⟩
  · rw [← cancel_epi ((L.smash.obj L.sphere).map c.π), reassoc_of% n, hd,
      IsIso.hom_inv_id_assoc, Category.comp_id]
  · refine Cofork.IsColimit.hom_ext hc ?_
    rw [reassoc_of% hd, n, IsIso.inv_hom_id_assoc]
    exact (Category.comp_id _).symm

end LSmashStructure

end CoordinateFree
