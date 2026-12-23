/-
Turaev's modular functor has a rescaling with symmetric glueing.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.ExchangedHandles
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.TuraevLabels
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.TuraevUnique
import Canon.Lemmas.FurtherNotions.SymmetricGlueing.Criterion

/-!
# Symmetric glueing for Turaev's modular functor

A handle whose arc is read from its other end is a handle of the glueing with its two points
exchanged, and the isomorphism on its arc becomes a multiple of the one for the dual label.  So
the two orders of the points of a glueing differ by a scalar for each label, and a rescaling of the
glueing isomorphisms makes them agree.

## Main results

* `FarTopology.ConformalBlocks.IsTuraevModularFunctor.exists_hasExchangeScalars`: the scalars.
* `FarTopology.ConformalBlocks.IsTuraevModularFunctor.exists_hasSymmetricGlueing_rescale`: the
  rescaling.
* `FarTopology.ConformalBlocks.exists_turaevModularFunctor_unique`: the modular functor of a modular
  category.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface CategoryTheory DGGPR MonoidalCategory Set
open scoped Manifold ContDiff TensorProduct DirectSum

noncomputable section

namespace FarTopology.ConformalBlocks

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] [Linear ℂ C] {Λ : Type} [ModularFunctor.LabelSet Λ] [Finite Λ]
  {θ : 𝟭 C ≅ 𝟭 C} {D : ℂ} {col : Λ → C} {V : BordismB.ModularFunctor Λ}

/-- **Turaev's modular functor exchanges the two points of a glueing** by a scalar for each
label. -/
theorem IsTuraevModularFunctor.exists_hasExchangeScalars (hV : IsTuraevModularFunctor θ D col V) :
    ∃ r : Λ → ℂ, FurtherNotions.HasExchangeScalars V r := by
  classical
  have hcol := hV.isSimpleObject_colour
  obtain ⟨obj, map, m, η, hZ, δ, e, φ, hmor, -, hglue⟩ := hV
  obtain ⟨hθ, hD⟩ := (⟨obj, map, m, η, hZ⟩ : DefectTQFT.RTTheory ℂ θ D).isModular_and_sq_eq
  obtain ⟨rigid⟩ := hθ.1.1.rigid
  obtain ⟨_, rfl⟩ := hθ.1.1.abelian
  have := hθ.1.1.monoidalPreadditiveB
  have : MonoidalLinear ℂ C := hθ.1.1.monoidalLinear
  let : RigidCategory C :=
    { toRightRigidCategory := ‹RightRigidCategory C›
      toLeftRigidCategory := rigid.toLeftRigidCategory }
  obtain ⟨_, -⟩ := hθ.2
  have := Fintype.ofFinite (TensorCat.SimpleClass C)
  choose f hf using fun μ => exists_exchanged_coupon hθ hD hZ (a := col μ)
    (b := col (ModularFunctor.LabelSet.dual μ)) ((φ (ModularFunctor.LabelSet.dual μ)).hom ≫
      eqToHom (congrArg (fun x => ((col x)ᘁ : C)) (ModularFunctor.LabelSet.dual_dual μ)))
  have hs : ∀ μ, ∃ s : ℂ, f μ = s • (φ μ).hom := fun μ => by
    obtain ⟨s, hs⟩ := (hcol μ).2 (f μ ≫ (φ μ).inv)
    rw [Algebra.algebraMap_eq_smul_one, End.one_def] at hs
    have h1 := congrArg (fun g : col μ ⟶ col μ => g ≫ (φ μ).hom) hs
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h1
    exact ⟨s, h1.symm.trans ((Linear.smul_comp _ _ _ s (𝟙 (col μ)) (φ μ).hom).trans
      (congrArg (s • ·) (Category.id_comp _)))⟩
  choose s hs using hs
  have key : ∀ {S S' : MarkedSurface} {p q : S.points}
      {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
      {c' : Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier))}
      {G : S.Glueing p q c S'} {G' : S.Glueing q p c' S'}, FurtherNotions.IsExchangedGlueing G G' →
      ∀ (l : S'.points → Λ) (μ : Λ) (ι : Labeled.mk S (G.label l μ) ⟶
        Labeled.mk S (G'.label l (ModularFunctor.LabelSet.dual μ))), ι.toMorphism = Morphism.id S →
        ∀ y, (V.glueIso G' l).symm (DirectSum.lof ℂ Λ (fun ν => V.obj (Labeled.mk S
          (G'.label l ν))) (ModularFunctor.LabelSet.dual μ) (V.map ι y)) =
          s μ • (V.glueIso G l).symm (DirectSum.lof ℂ Λ (fun ν => V.obj (Labeled.mk S
            (G.label l ν))) μ y) := by
    intro S S' p q c c' G G' hG l μ ι hι y
    obtain ⟨M, hM, hMe⟩ := hglue G l μ
    obtain ⟨M', hM', hMe'⟩ := hglue G' l (ModularFunctor.LabelSet.dual μ)
    refine (e _).injective ((hMe' _).trans (Eq.trans ?_ (((e _).map_smul _ _).trans
      (congrArg (s μ • ·) (hMe _))).symm))
    have aux : ∀ (k : S.points → Λ) (hq : k q = ModularFunctor.LabelSet.dual μ)
        (hp : k p = ModularFunctor.LabelSet.dual (ModularFunctor.LabelSet.dual μ))
        (_ : k = G.label l μ) (ι : Labeled.mk S (G.label l μ) ⟶ Labeled.mk S k)
        (_ : ι.toMorphism = Morphism.id S) (M' : DecoratedCobordism
          (decorationOf δ col (Labeled.mk S k)) (decorationOf δ col (Labeled.mk S' l))),
        IsHandleCobordism G' (δ := δ S) (δ' := δ S') (col := fun x => col (k x))
          (col' := fun y => col (l y)) (eqToHom (congrArg col hq) ≫
            (φ (ModularFunctor.LabelSet.dual μ)).hom ≫
              eqToHom (congrArg (fun a => ((col a)ᘁ : C)) hp.symm)) M' →
        (map M').hom (e _ (V.map ι y)) = s μ • (map M).hom (e _ y) := by
      rintro _ hq hp rfl ι hι M' hM'
      rw [show ι = 𝟙 _ from Labeled.Hom.ext hι, CategoryTheory.Functor.map_id]
      obtain ⟨M₂, hM₂, hs₂⟩ := hM.exists_smul ⟨obj, map, m, η, hZ⟩ (s μ)
      rw [← Linear.comp_smul, ← Linear.smul_comp, ← hs] at hM₂
      have h := hf μ hG (δ := δ S) (δ' := δ S') (col := fun x => col (G.label l μ x))
        (col' := fun y => col (l y))
        (fun y => congrArg col (G.label_collapse l μ y (G.keep y) rfl))
        (congrArg col (G.label_left l μ)) (congrArg col (G.label_right l μ)) hM₂
        (M' := M') (by simpa using hM')
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (h.trans hs₂)) (e _ y)
    exact aux _ (G'.label_left l _) (G'.label_right l _) (hG.label_eq l μ) ι hι M' hM'
  refine ⟨s, fun S S' p q c c' G G' hG l μ ι hι x => ?_⟩
  obtain ⟨d, rfl⟩ := (V.glueIso G' l).symm.surjective x
  rw [LinearEquiv.apply_symm_apply]
  induction d using DirectSum.induction_on with
  | zero => simp
  | add v w hv hw => simp only [map_add, DirectSum.add_apply, smul_add, hv, hw]
  | of κ z =>
    obtain ⟨ν, rfl⟩ := ModularFunctor.LabelSet.dual_dual κ ▸ (⟨_, rfl⟩ :
      ∃ ν, ModularFunctor.LabelSet.dual ν =
        ModularFunctor.LabelSet.dual (ModularFunctor.LabelSet.dual κ))
    obtain ⟨ι', _, hι'⟩ : ∃ ι' : Labeled.mk S (G.label l ν) ⟶
        Labeled.mk S (G'.label l (ModularFunctor.LabelSet.dual ν)),
        IsIso ι' ∧ ι'.toMorphism = Morphism.id S := by
      rw [hG.label_eq]
      exact ⟨𝟙 _, inferInstance, rfl⟩
    obtain ⟨y, rfl⟩ : ∃ y, V.map ι' y = z := ⟨V.map (inv ι') z, by simp⟩
    have h1 := key hG l ν ι' hι' y
    rw [DirectSum.lof_eq_of] at h1
    rw [h1, map_smul, LinearEquiv.apply_symm_apply, DirectSum.lof_eq_of]
    by_cases hν : ν = μ
    · subst hν
      rw [show ι = ι' from Labeled.Hom.ext (hι.trans hι'.symm), DirectSum.smul_apply,
        DirectSum.of_eq_same, DirectSum.of_eq_same]
      exact (V.map ι').hom.hom.map_smul _ _
    · rw [DirectSum.smul_apply, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hν), DirectSum.of_eq_of_ne,
        smul_zero, smul_zero, map_zero]
      exact fun h => hν (by rw [← ModularFunctor.LabelSet.dual_dual ν, ← h,
        ModularFunctor.LabelSet.dual_dual])

/-- **Turaev's construction gives a modular functor with symmetric glueing**, by a rescaling of the
glueing isomorphisms of any of its modular functors. -/
theorem IsTuraevModularFunctor.exists_hasSymmetricGlueing_rescale
    (hV : IsTuraevModularFunctor θ D col V) :
    ∃ a : Λ → ℂˣ, IsTuraevModularFunctor θ D col (ConformalBlocks.rescale a V) ∧
      FurtherNotions.HasSymmetricGlueing (ConformalBlocks.rescale a V) := by
  obtain ⟨r, hr⟩ := hV.exists_hasExchangeScalars
  obtain ⟨a, ha⟩ := hr.exists_hasSymmetricGlueing_rescale hr.mul_dual
  exact ⟨a, hV.rescale hV.isModular_and_sq_eq.1 a, ha⟩

/-- **The modular functor of a modular category after Turaev.**  Let the colours of the labels be
the simple objects, each one once, with the unit for the label `0` and dual objects for dual
labels.  Then Turaev's construction gives a modular functor with symmetric glueing, which is unique
up to isomorphism, and all others differ from it by one scalar for each label in the glueings. -/
theorem exists_turaevModularFunctor_unique (hθ : TensorCat.IsModular ℂ θ)
    (hD : D ^ 2 = TensorCat.premodularDim ℂ θ) (hs : ∀ a, Simple (col a))
    (hcol : ∀ X : C, Simple X → ∃! a, Nonempty (X ≅ col a))
    (hone : Nonempty (col ModularFunctor.LabelSet.one ≅ 𝟙_ C))
    (hdual : ∀ a, Nonempty (col a ≅ (col (ModularFunctor.LabelSet.dual a))ᘁ)) :
    ∃ V : BordismB.ModularFunctor Λ, IsTuraevModularFunctor θ D col V ∧
      FurtherNotions.HasSymmetricGlueing V ∧ ∀ W, IsTuraevModularFunctor θ D col W →
        (FurtherNotions.HasSymmetricGlueing W → Nonempty (BordismB.ModularFunctor.Isomorphism V W)) ∧
        ∃ a : Λ → ℂˣ, Nonempty (BordismB.ModularFunctor.Isomorphism V (rescale a W)) := by
  obtain ⟨V, hV⟩ := exists_isTuraevModularFunctor_iff.2 ⟨hθ, hD, hs, hcol, hone, hdual⟩
  obtain ⟨a, ha, ha'⟩ := hV.exists_hasSymmetricGlueing_rescale
  exact ⟨_, ha, ha', fun W hW => ⟨fun hW' =>
    nonempty_isomorphism_of_isTuraevModularFunctor ha hW ha' hW', ha.exists_isomorphism_rescale hW⟩⟩

end FarTopology.ConformalBlocks

end
