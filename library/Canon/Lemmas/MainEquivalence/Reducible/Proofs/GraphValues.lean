import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.FramedCouniversal
import Canon.Lemmas.TensorCat.KongZheng.Invariance.ProductIso
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ExteriorValues
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.TwistedLabels
import Canon.PrTensor.Central

/-!
# Exterior products of values on a graph

Let `b : B ⟶ B₂` be a map, and `c` a functor that takes the values of `V₂` after pullback along `b`
to values of `V`.  On the graph of `b`, the exterior product of the values at `U` and `U₂` is the
value at `U ⊗ c U₂`.

## Main definition and results

* `SatakeTheory.MainEquivalence.valuesProductIso`: products of values, in two steps.
* `SatakeTheory.MainEquivalence.exists_exteriorValues_iso`: exterior products on a graph.
* `SatakeTheory.MainEquivalence.exists_sectionValues_iso`: values on a section.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral MonoidalCategory
  SatakeTheory.CoarseFunctor Functor.LaxMonoidal Functor.OplaxMonoidal _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

attribute [local instance] PrTensor.sectLMonoidal

section Products

variable {𝒲 𝒮 𝒬 𝒱 : Type*} [Category* 𝒲] [MonoidalCategory 𝒲] [Category* 𝒮] [MonoidalCategory 𝒮]
  [Category* 𝒱] [MonoidalCategory 𝒱] [BraidedCategory 𝒱] (E : 𝒲 ⥤ 𝒱) [E.Monoidal] (c : 𝒮 ⥤ 𝒱)
  [c.Monoidal]

/-- Products of values, in two steps. -/
def valuesProductIso : E.prod (𝟭 𝒮) ⋙ (𝟭 𝒱).prod c ⋙ tensor 𝒱 ≅ E.prod c ⋙ tensor 𝒱 := Iso.refl _

instance : NatTrans.IsMonoidal (valuesProductIso E c).hom where
  unit := by
    change (((λ_ _).inv ≫ (𝟙 _ ⊗ₘ ε c)) ≫ (ε E ⊗ₘ c.map (𝟙 _))) ≫ 𝟙 _ = (λ_ _).inv ≫ (ε E ⊗ₘ ε c)
    rw [Category.comp_id, Category.assoc, tensorHom_comp_tensorHom, c.map_id, Category.comp_id,
      Category.id_comp]
  tensor p q := by
    change ((tensorμ _ _ _ _ ≫ (𝟙 _ ⊗ₘ μ c _ _)) ≫ (μ E _ _ ⊗ₘ c.map (𝟙 _))) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ tensorμ _ _ _ _ ≫ (μ E _ _ ⊗ₘ μ c _ _)
    rw [Category.comp_id, Category.assoc, tensorHom_comp_tensorHom, c.map_id, Category.comp_id,
      Category.id_comp, MonoidalCategory.id_tensorHom_id, Category.id_comp]

instance : IsIso (unitProduct (𝟭 𝒱) c) := by
  have (U : 𝒱) : IsIso ((unitProduct (𝟭 𝒱) c).app U) := by
    change IsIso ((ρ_ U).inv ≫ U ◁ ε c)
    infer_instance
  exact NatIso.isIso_of_isIso_app _

instance : NatTrans.IsMonoidal (unitProduct (𝟭 𝒱) c) where
  unit := by
    change 𝟙 _ ≫ (ρ_ (𝟙_ 𝒱)).inv ≫ 𝟙_ 𝒱 ◁ ε c =
      ((λ_ _).inv ≫ (𝟙 _ ⊗ₘ ε c)) ≫ (𝟙 _ ⊗ₘ c.map (𝟙 _))
    rw [Category.id_comp, c.map_id, MonoidalCategory.id_tensorHom_id, Category.comp_id,
      MonoidalCategory.id_tensorHom, unitors_inv_equal]
  tensor A B := by
    change 𝟙 _ ≫ (ρ_ (A ⊗ B)).inv ≫ (A ⊗ B) ◁ ε c = ((ρ_ A).inv ≫ A ◁ ε c ⊗ₘ (ρ_ B).inv ≫ B ◁ ε c) ≫
      (tensorμ _ _ _ _ ≫ (𝟙 _ ⊗ₘ μ c _ _)) ≫ (𝟙 _ ⊗ₘ c.map (λ_ _).hom)
    have h₁ : (ε c ⊗ₘ ε c) ≫ μ c _ _ ≫ c.map (λ_ _).hom = (λ_ _).hom ≫ ε c := by
      rw [tensorHom_def', Category.assoc, ← Functor.LaxMonoidal.left_unitality,
        leftUnitor_naturality]
    have h₂ : ((ρ_ A).inv ⊗ₘ (ρ_ B).inv) ≫ tensorμ A (𝟙_ 𝒱) B (𝟙_ 𝒱) ≫ (A ⊗ B) ◁ (λ_ (𝟙_ 𝒱)).hom =
        (ρ_ (A ⊗ B)).inv := by
      rw [← cancel_mono (ρ_ (A ⊗ B)).hom, Category.assoc, Category.assoc, ← rightUnitor_monoidal,
        tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id, Iso.inv_hom_id,
        MonoidalCategory.id_tensorHom_id]
    rw [Category.id_comp, ← tensorHom_comp_tensorHom, Category.assoc, Category.assoc, ← h₂]
    simp only [← MonoidalCategory.id_tensorHom]
    rw [tensorμ_natural_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h₁,
      Category.assoc, Category.assoc, tensorHom_comp_tensorHom, MonoidalCategory.id_tensorHom_id]
    simp only [Category.id_comp]

end Products

section Sections

variable {𝒱 𝒜 𝒬 𝒬' 𝒞 𝒞' : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] [Category* 𝒜]
  [MonoidalCategory 𝒜] [Category* 𝒬] [MonoidalCategory 𝒬] [Category* 𝒬'] [MonoidalCategory 𝒬']
  [Category* 𝒞] [MonoidalCategory 𝒞] [Category* 𝒞'] [MonoidalCategory 𝒞'] {K : 𝒱 ⥤ 𝒜} [K.Monoidal]
  {T : 𝒜 ⥤ 𝒱} [T.Monoidal] {V : 𝒱 ⥤ 𝒬} [V.Monoidal] {V' : 𝒜 ⥤ 𝒬'} [V'.Monoidal] {P : 𝒬 ⥤ 𝒞}
  [P.Monoidal] {P' : 𝒬' ⥤ 𝒞'} [P'.Monoidal] {D : 𝒬' ⥤ 𝒬} [D.Monoidal] {G : 𝒞' ⥤ 𝒞} [G.Monoidal]

/-- Values on a section. -/
theorem exists_sectionValues_iso (s : P' ⋙ G ≅ D ⋙ P) [NatTrans.IsMonoidal s.hom]
    (e : V' ⋙ D ≅ T ⋙ V) [NatTrans.IsMonoidal e.hom] (u : 𝟭 𝒱 ≅ K ⋙ T) [NatTrans.IsMonoidal u.hom] :
    ∃ ψ : K ⋙ (V' ⋙ P') ⋙ G ≅ V ⋙ P, NatTrans.IsMonoidal ψ.hom ∧
      ∀ U, ψ.hom.app U ≫ P.map (V.map (u.hom.app U)) =
        s.hom.app (V'.obj (K.obj U)) ≫ P.map (e.hom.app (K.obj U)) := by
  let a : (V' ⋙ P') ⋙ G ≅ T ⋙ V ⋙ P := Functor.associator V' P' G ≪≫
    Functor.isoWhiskerLeft V' s ≪≫ (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e P ≪≫
      Functor.associator _ _ _
  have : NatTrans.IsMonoidal a.hom := by
    dsimp only [a, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom]
    infer_instance
  let b : K ⋙ T ⋙ V ⋙ P ≅ V ⋙ P := (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight u.symm (V ⋙ P) ≪≫ Functor.leftUnitor _
  have : NatTrans.IsMonoidal b.hom := by
    dsimp only [b, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom]
    infer_instance
  refine ⟨Functor.isoWhiskerLeft K a ≪≫ b, ?_, fun U => ?_⟩
  · dsimp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom]
    infer_instance
  · have ha : a.hom.app (K.obj U) = s.hom.app _ ≫ P.map (e.hom.app _) := by simp [a]
    have hb : b.hom.app U ≫ P.map (V.map (u.hom.app U)) = 𝟙 _ := by
      have h : b.hom.app U = P.map (V.map (u.inv.app U)) := by simp [b]
      have h' : u.inv.app U ≫ u.hom.app U = 𝟙 _ := u.inv_hom_id_app U
      rw [h, ← P.map_comp, ← V.map_comp, h', V.map_id, P.map_id]
      rfl
    exact (Category.assoc _ _ _).trans ((congrArg _ hb).trans ((Category.comp_id _).trans ha))

end Sections

variable {k : Type u} [Field k] [CharZero k] {B B₂ : Prestack k} {𝒱 𝒱₂ : Type*} [Category* 𝒱]
  [MonoidalCategory 𝒱] [BraidedCategory 𝒱] [Category* 𝒱₂] [MonoidalCategory 𝒱₂]
  (V : 𝒱 ⥤ sheafColours B) [V.Braided] (V₂ : 𝒱₂ ⥤ sheafColours B₂) [V₂.Monoidal]
  {c : 𝒱₂ ⥤ 𝒱} [c.Monoidal]

/-- **Exterior products of values on a graph.** -/
theorem exists_exteriorValues_iso {d : B ⟶ prod B B₂} (hd : d ≫ prod.fst B B₂ = 𝟙 B) {b : B ⟶ B₂}
    (hb : d ≫ prod.snd B B₂ = b) (ρ : V₂ ⋙ LanglandsSpectral.colourPullback b ≅ c ⋙ V)
    [NatTrans.IsMonoidal ρ.hom] :
    ∃ e : exteriorValues V V₂ ⋙ LanglandsSpectral.colourPullback d ≅
      ((𝟭 𝒱).prod c ⋙ MonoidalCategory.tensor 𝒱) ⋙ V, NatTrans.IsMonoidal e.hom := by
  subst hb
  obtain ⟨i, _, -⟩ := exists_colourPullback_id hd
  obtain ⟨j, _, -⟩ := exists_colourPullback_comp d (prod.snd B B₂)
  let eL : (V ⋙ LanglandsSpectral.colourPullback (prod.fst B B₂)) ⋙
      LanglandsSpectral.colourPullback d ≅ V :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft V i ≪≫ Functor.rightUnitor V
  let eR : (V₂ ⋙ LanglandsSpectral.colourPullback (prod.snd B B₂)) ⋙
      LanglandsSpectral.colourPullback d ≅ c ⋙ V :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft V₂ j ≪≫ ρ
  have : NatTrans.IsMonoidal eL.hom := by
    dsimp only [eL, Iso.trans_hom, Functor.isoWhiskerLeft_hom]
    infer_instance
  have : NatTrans.IsMonoidal eR.hom := by
    dsimp only [eR, Iso.trans_hom, Functor.isoWhiskerLeft_hom]
    infer_instance
  have := TensorCat.isMonoidal_prodCompTensorIso (LanglandsSpectral.colourPullback d) eL eR
  let l : 𝟭 𝒱 ⋙ V ≅ V := Functor.leftUnitor V
  let r : c ⋙ V ≅ c ⋙ V := Iso.refl _
  have : NatTrans.IsMonoidal l.hom := by
    dsimp only [l]
    infer_instance
  have : NatTrans.IsMonoidal r.hom := by
    dsimp only [r, Iso.refl_hom]
    infer_instance
  have := TensorCat.isMonoidal_prodCompTensorIso V l r
  refine ⟨TensorCat.prodCompTensorIso (LanglandsSpectral.colourPullback d) eL eR ≪≫
    (TensorCat.prodCompTensorIso V l r).symm, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom]
  infer_instance

end SatakeTheory.MainEquivalence

end
