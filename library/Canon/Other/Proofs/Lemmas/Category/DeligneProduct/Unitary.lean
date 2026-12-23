import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.Existence
import Canon.Other.Proofs.Lemmas.Category.LinearTensor.Unitary
import Canon.Other.Proofs.Lemmas.Category.Unitary.Comap
import Canon.Other.Proofs.Lemmas.Category.Unitary.GradedLines

/-!
# Unitary Deligne products

Two unitary ribbon fusion categories have a ribbon Deligne product which is unitary: the
componentwise adjoint makes the formal direct sums of pairs unitary, and they are unitarily
equivalent to the small model, to which the unitary structure pulls back.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace Canon

universe u v v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFusionCategory ℂ C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RigidCategory D] [BraidedCategory D]
  [RibbonCategory D] [IsFusionCategory ℂ D]

attribute [local instance] Mat_.linear Mat_.monoidal Mat_.braided

/-- Two unitary ribbon fusion categories have a ribbon Deligne product in any universes which is
a unitary ribbon fusion category. -/
theorem exists_isRibbonDeligneProduct_isUnitary (hC : IsUnitary C) (hD : IsUnitary D) :
    ∃ (Q : Type u) (_ : Category.{v} Q) (_ : Abelian Q) (_ : Linear ℂ Q) (_ : MonoidalCategory Q)
      (_ : MonoidalPreadditive Q) (_ : MonoidalLinear ℂ Q) (_ : RigidCategory Q)
      (_ : IsFusionCategory ℂ Q) (_ : BraidedCategory Q) (_ : RibbonCategory Q)
      (G : C × D ⥤ Q) (_ : G.Monoidal), IsRibbonDeligneProduct ℂ G ∧ IsUnitary Q := by
  classical
  obtain ⟨UC, hUC, -⟩ := hC.exists_isPositiveDefinite
  obtain ⟨UD, hUD, -⟩ := hD.exists_isPositiveDefinite
  let W : UnitaryStructure (LinearTensor ℂ C D) :=
    { LinearTensor.unitaryStructure hUC hUD with
      dagger_braiding := fun X Y => (LinearTensor.dagger_homMk _ _ _ _).trans
        (congrArg₂ LinearTensor.homMk (UC.dagger_braiding ..) (UD.dagger_braiding ..)) }
  let V : UnitaryStructure (Mat_ (LinearTensor ℂ C D)) :=
    W.mat (LinearTensor.unitaryStructure_isSumPositive hUC hUD)
  obtain ⟨m, s, i₀, hs, ⟨ei⟩⟩ := IsFusionCategory.exists_fin_splittingFamily ℂ C
  obtain ⟨n, t, j₀, ht, ⟨ej⟩⟩ := IsFusionCategory.exists_fin_splittingFamily ℂ D
  let Φ : GradedVect ℂ (Fin m × Fin n) ⥤ Mat_ (LinearTensor ℂ C D) :=
    gradedLines fun l : Fin m × Fin n => ⟨s l.1, t l.2⟩
  have : Φ.IsEquivalence := gradedLines_isEquivalence (LinearTensor.isSplittingFamily hs ht)
  let T := GradedVect.SmallModel.toGradedVect.{u, 0, v} ℂ (Fin m × Fin n) ⋙ Φ
  -- every formal sum is unitarily the image of a dimension vector
  have hex : ∀ M, ∃ (a : GradedVect.SmallModel.{u} ℂ (Fin m × Fin n)) (w : T.obj a ≅ M),
      W.toMonoidalUnitaryStructure.conjTranspose w.hom = w.inv := fun M =>
    W.toMonoidalUnitaryStructure.exists_unitary_gradedLines_iso.{u}
      (s := fun l : Fin m × Fin n => (LinearTensor.mk (s l.1) (t l.2) : LinearTensor ℂ C D))
      (LinearTensor.exists_isometric_total hUC hUD hs ht) M
  choose φ w hw using hex
  let R : Mat_ (LinearTensor ℂ C D) ⥤ GradedVect.SmallModel.{u} ℂ (Fin m × Fin n) :=
    { obj := φ
      map := fun {M N} f => T.preimage ((w M).hom ≫ f ≫ (w N).inv)
      map_id := fun M => T.map_injective (by simp)
      map_comp := fun f g => T.map_injective (by simp) }
  let ε' : R ⋙ T ≅ 𝟭 _ := NatIso.ofComponents w fun {M N} f => by
    show T.map (T.preimage _) ≫ (w N).hom = _
    simp
  let η' : 𝟭 _ ≅ T ⋙ R := NatIso.ofComponents (fun X => T.preimageIso (w (T.obj X)).symm)
    fun {X Y} f => T.map_injective (by
      show T.map (f ≫ T.preimage _) = T.map (T.preimage _ ≫ T.preimage _)
      simp)
  let e := (CategoryTheory.Equivalence.mk T R η' ε').symm
  have : e.inverse.Additive := inferInstanceAs T.Additive
  have : e.inverse.Linear ℂ := inferInstanceAs (T.Linear ℂ)
  obtain ⟨Q, _, _, _, _, _, _, _, _, _, _, G, iG, F, _, _, _, _, _, hG, hP⟩ :=
    exists_isRibbonDeligneProduct_of_equivalence.{u, v} hs ht ei ej e
  refine ⟨Q, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, G, iG, hG, ?_⟩
  obtain ⟨hμ, hε⟩ := hP (fun i => V.dagger i.hom = i.inv) fun Z =>
    V.toMonoidalUnitaryStructure.dagger_eq_symm (hw Z)
  exact ⟨V.comap F hμ hε⟩

end Canon

end
