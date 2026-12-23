import Canon.Lemmas.PrTensor.Proofs.LineCells.BimoduleHoms
import Canon.PrTensor.Presentation.Proofs.Model.SegalLift

/-!
# Transformations of diagrams that are written by bimodule functors

Let a functor on the morphisms between the level diagrams of two bimodule categories be
compatible with restriction to the ends.  Its values at the bimodule functors are, up to
isomorphisms that are identities over the ends, all those that are identities there, and the
morphisms between them that are identities over the ends are the values at the transformations.

## Main results

* `PrTensor.exists_obj_moritaHom_iso`
* `PrTensor.existsUnique_map_moritaHom`
-/

universe w v u v₀ u₀

noncomputable section

open CategoryTheory Simplicial BraidedDualizability.TensModel
open BraidedDualizability.TensModel.LevelCondition
open BraidedDualizability.TensModel.TensorCatBimodule
open ComparisonTheorems.TCPresentation (exists_iso_of_lift exists_map_eq_eqToHom heq_id_iff
  map_eq_eqToHom_of_exists)

namespace PrTensor

variable {k : Type w} [Field k] {C D : Canon.TensorCat.{w, w, w + 1} k}
  {M N : Canon.TensorCatBimodule C D}

/-- The restriction of the morphisms of level diagrams to an end. -/
abbrev endFunctor (L L' : LevelData k 1 (Fin ((⦋1⦌ : SimplexCategory).len + 1))) (i : Fin 2) :
    LevelHom L L' ⥤ LevelHom (L.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom)
      (L'.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom) :=
  LevelHom.pullbackFunctor (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom

/-- The morphisms of bimodule functors have the same restrictions to the ends. -/
theorem endFunctor_moritaHom (F F' : BimHom k C.carrier D.carrier M.carrier N.carrier)
    (i : Fin 2) : (endFunctor _ _ i).obj ((moritaHom M N).obj F) =
      (endFunctor _ _ i).obj ((moritaHom M N).obj F') := by
  fin_cases i
  · exact eq_of_heq ((heq_pullback_target F).trans (heq_pullback_target F').symm)
  · exact eq_of_heq ((heq_pullback_source F).trans (heq_pullback_source F').symm)

variable {𝒟 : Type u} [Category.{v} 𝒟] {𝒟₀ : Fin 2 → Type u₀} [∀ i, Category.{v₀} (𝒟₀ i)]
  {Φ : LevelHom (moritaLevel M).1 (moritaLevel N).1 ⥤ 𝒟}
  {Φ₀ : ∀ i : Fin 2, LevelHom
    ((moritaLevel M).1.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom)
    ((moritaLevel N).1.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom) ⥤ 𝒟₀ i}
  {r : ∀ i, 𝒟 ⥤ 𝒟₀ i} (hr : ∀ i, Φ ⋙ r i = endFunctor _ _ i ⋙ Φ₀ i)

include hr

/-- An object isomorphic to the value at a morphism of level diagrams is isomorphic to the value at
that of a bimodule functor, by an isomorphism that is an identity over the ends, if it is an
identity there. -/
theorem exists_obj_moritaHom_iso [∀ i, (Φ₀ i).Full] [∀ i, (Φ₀ i).Faithful] {σ : 𝒟}
    {G : LevelHom (moritaLevel M).1 (moritaLevel N).1} (α : Φ.obj G ≅ σ)
    {K : ∀ i, LevelHom
      ((moritaLevel M).1.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom)
      ((moritaLevel N).1.pullback (ColourMap.id 1) (SimplexCategory.δ i).toOrderHom)}
    (hK : ∀ i, (r i).obj σ = (Φ₀ i).obj (K i))
    (h₁ : K 1 ≍ LevelHom.id (LevelData.ofCollage (TensorCat.collage C)))
    (h₀ : K 0 ≍ LevelHom.id (LevelData.ofCollage (TensorCat.collage D))) :
    ∃ (F : BimHom k C.carrier D.carrier M.carrier N.carrier)
      (β : Φ.obj ((moritaHom M N).obj F) ≅ σ), ∀ i, ∃ h, (r i).map β.hom = eqToHom h := by
  obtain ⟨G', α', hα'⟩ := exists_iso_of_lift hr α K hK fun v _ ↦ LevelHom.exists_lift_points G
    (fun i : Fin 2 ↦ (SimplexCategory.δ i).toOrderHom) (fun i j h ↦ SimplexCategory.δ_injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q ↦ by
        rw [Subsingleton.elim (α := Fin 1) q 0]
        exact h)))) K v
  have h₁' := (heq_of_eq (hα' 1).1).trans h₁
  have h₀' := (heq_of_eq (hα' 0).1).trans h₀
  obtain ⟨F, u, hu⟩ := exists_moritaHom_iso (G := G') h₁' h₀'
  have hG (i : Fin 2) : (endFunctor _ _ i).obj G' =
      (endFunctor _ _ i).obj ((moritaHom M N).obj F) := by
    fin_cases i
    · exact eq_of_heq (h₀'.trans (heq_pullback_target F).symm)
    · exact eq_of_heq (h₁'.trans (heq_pullback_source F).symm)
  refine ⟨F, Φ.mapIso u.symm ≪≫ α', fun i ↦ ?_⟩
  obtain ⟨h, hα⟩ := (hα' i).2
  obtain ⟨h', hu'⟩ := exists_map_eq_eqToHom (hr i) (hG i) ((heq_id_iff (hG i)).1 (hu i))
  refine ⟨h'.symm.trans h, ?_⟩
  rw [← cancel_epi ((r i).map (Φ.map u.hom)), ← Functor.map_comp]
  simp [hα, hu']

/-- The morphisms between the values at bimodule functors that are identities over the ends are the
values at the transformations. -/
theorem existsUnique_map_moritaHom [Φ.Full] [Φ.Faithful] [∀ i, (Φ₀ i).Faithful]
    {F F' : BimHom k C.carrier D.carrier M.carrier N.carrier}
    {γ : Φ.obj ((moritaHom M N).obj F) ⟶ Φ.obj ((moritaHom M N).obj F')}
    (hγ : ∀ i, ∃ h, (r i).map γ = eqToHom h) :
    ∃! t : F ⟶ F', Φ.map ((moritaHom M N).map t) = γ := by
  obtain ⟨u, rfl⟩ := Φ.map_surjective γ
  obtain ⟨t, ht, ht'⟩ := existsUnique_moritaHom_map (u := u) fun i ↦
    (heq_id_iff (endFunctor_moritaHom F F' i)).2 (map_eq_eqToHom_of_exists (hr i) _ (hγ i))
  exact ⟨t, congrArg Φ.map ht, fun t' h ↦ ht' t' (Φ.map_injective h)⟩

end PrTensor
