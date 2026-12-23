/-
The comparison with linear values from values in morphisms out of the unit.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Classification.Assembly
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.Bending
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.GeneratorComparison
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.SimpleColours

/-!
# The comparison from tree values

Let `C` be the category of anomaly-free data, `z i` its simple objects and `W i` their duals.
Let the pieces of the four generators have as values morphisms from the unit to the products of
`z` over the outgoing and `W` over the incoming letters, and let glued pieces have the contracted
values, on which the associator, the braiding and the twist act as those of `C`.  Then the pieces
are compared with the values of the data in linear categories, for colours `W` read through an
equivalence of `C` with the category of the data, so that the comparison commutes with the
three cells.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.exists_wordIso_of_treeValues`: the comparison.
-/

open CategoryTheory Bicategory MonoidalCategory BordismPresentation
open CategoryTheory.FinSemisimpleLinCat CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
open scoped CategoryTheory.Prod

universe w v v' u' u

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

variable {k : Type w} [Field k] [IsAlgClosed k] {V : DeligneSymMonBicat.{w, v, u'} k}
  {D : ModularObjectData V.toSymMonBicat} {C : Type u'} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {I : Type u}

/-- **The comparison from tree values.** -/
theorem exists_wordIso_of_treeValues (hfus : TensorCat.IsFusion k C) (hD : D.IsAnomalyFree)
    (hC : Classification.CellsMake V C θ D.obj D.mul D.unit D.assoc D.leftUnit D.rightUnit D.braid
      D.twist)
    (σ : I ≃ TensorCat.SimpleClass C) :
    let z : I → C := fun i => (σ i).out
    let W : I → C := fun i => (HasRightDual.rightDual (σ i).out : C)
    ∃ (E : C ≌ dataCat V D) (_ : E.functor.Additive) (_ : E.functor.Linear k)
      (hc : ∀ g : PUnit.{u + 1}, IsSimpleFamily k (dataColour V D E W g)),
      ∀ (S : PieceSystem.{v'} I k CylinderCell.{u}), S.IsSpanned →
        (∀ {a b : FreeMonoidalCategory PUnit.{u + 1}}
          (x : BinaryWord₁.Symbol PUnit.{u + 1} a b) (X : WordColour I a), S.symVec x X ≠ 0) →
        (∀ {a b : FreeMonoidalCategory PUnit.{u + 1}}
          (x : BinaryWord₁.Symbol PUnit.{u + 1} a b) (Y : WordColour I b), S.symInvVec x Y ≠ 0) →
        ∀ (Φ : ∀ i j y : I, S.space RibbonGen₁.m (i, j) y ≃ₗ[k] (𝟙_ C ⟶ z y ⊗ (W i ⊗ W j)))
          (_ΦΔ : ∀ i j y : I, S.space RibbonGen₁.Δ y (i, j) ≃ₗ[k] (𝟙_ C ⟶ z i ⊗ (z j ⊗ W y)))
          (_Φu : ∀ (x : WordColour I (.unit : FreeMonoidalCategory PUnit.{u + 1})) (y : I),
            S.space RibbonGen₁.u x y ≃ₗ[k] (𝟙_ C ⟶ z y))
          (_Φe : ∀ (x : WordColour I (.unit : FreeMonoidalCategory PUnit.{u + 1})) (y : I),
            S.space RibbonGen₁.e y x ≃ₗ[k] (𝟙_ C ⟶ W y))
          (R : ∀ i j l y : I, S.space ((RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor
              RibbonGen₁.m)).comp RibbonGen₁.a) ((i, j), l) y →ₗ[k]
            (𝟙_ C ⟶ z y ⊗ (W i ⊗ (W j ⊗ W l))))
          (R' : ∀ i j y : I, S.space (RibbonGen₁.m.comp RibbonGen₁.σ) (i, j) y →ₗ[k]
            (𝟙_ C ⟶ z y ⊗ (W j ⊗ W i))),
        (∀ (i j l x y : I) (v : S.space RibbonGen₁.m (j, l) x)
          (w : S.space RibbonGen₁.m (i, x) y),
          R i j l y (S.glue (RibbonGen₁.m.comp ((RibbonGen₁.one RibbonGen₁.A).tensor
                RibbonGen₁.m)) RibbonGen₁.a ((i, j), l) (i, (j, l)) y
              (S.symVec (.assoc RibbonGen₁.A RibbonGen₁.A RibbonGen₁.A) ((i, j), l))
              (S.glue RibbonGen₁.m ((RibbonGen₁.one RibbonGen₁.A).tensor RibbonGen₁.m) (i, (j, l))
                (i, x) y
                (S.union (RibbonGen₁.one RibbonGen₁.A) RibbonGen₁.m i i (j, l) x
                  (S.symVec (.id RibbonGen₁.A) i) v) w)) =
            Φ i x y w ≫ z y ◁ (W i ◁ bendEquiv k (z x) (W j ⊗ W l) (Φ j l x v))) →
        (∀ (i j l x y : I) (v : S.space RibbonGen₁.m (i, j) x)
          (w : S.space RibbonGen₁.m (x, l) y),
          R i j l y (S.act (Paragraph.ofGen (G₂ := CylinderCell.{u}) ⟨.alpha, .alpha⟩) ((i, j), l) y
              (S.glue RibbonGen₁.m (RibbonGen₁.m.tensor (RibbonGen₁.one RibbonGen₁.A)) ((i, j), l)
                (x, l) y
                (S.union RibbonGen₁.m (RibbonGen₁.one RibbonGen₁.A) (i, j) x l l v
                  (S.symVec (.id RibbonGen₁.A) l)) w)) =
            Φ x l y w ≫ z y ◁ (bendEquiv k (z x) (W i ⊗ W j) (Φ i j x v) ▷ W l ≫
              (α_ (W i) (W j) (W l)).hom)) →
        (∀ (i j y : I) (v : S.space RibbonGen₁.m (j, i) y),
          R' i j y (S.glue RibbonGen₁.m RibbonGen₁.σ (i, j) (j, i) y
            (S.symVec (.braid RibbonGen₁.A RibbonGen₁.A) (i, j)) v) = Φ j i y v) →
        (∀ (i j y : I) (v : S.space RibbonGen₁.m (i, j) y),
          R' i j y (S.act (Paragraph.ofGen (G₂ := CylinderCell.{u}) ⟨.beta, .beta⟩) (i, j) y v) =
            Φ i j y v ≫ z y ◁ (β_ (W i) (W j)).hom) →
        (∀ (i : I) (t : k), θ.hom.app (W i) = t • 𝟙 (W i) →
          S.act (Paragraph.ofGen (G₂ := CylinderCell.{u}) ⟨.theta, .theta⟩) i i
            (S.symVec (.id RibbonGen₁.A) i) = t • S.symVec (.id RibbonGen₁.A) i) →
        ∃ φ : WordIso S (linearSystem V (fun _ => dataCat V D) (dataHom.{_, _, _, u} D)
            (dataColour V D E W) (fun c : CylinderCell _ _ => dataHom₂ D c.1) hc),
          φ.Commutes (Paragraph.ofGen (G₂ := CylinderCell.{u}) ⟨.alpha, .alpha⟩) ∧
          φ.Commutes (Paragraph.ofGen (G₂ := CylinderCell.{u}) ⟨.beta, .beta⟩) ∧
          φ.Commutes (Paragraph.ofGen (G₂ := CylinderCell.{u}) ⟨.theta, .theta⟩) := by
  intro z W
  obtain ⟨E, hadd, hlin, ⟨_, _, μ, ι, hμ, hα, -, -, hβ⟩, hθ⟩ := hC
  have hW : IsSimpleFamily k W :=
    (isSimpleFamily_rightDual (TensorCat.isSplitSemisimple_out k hfus)
      TensorCat.SimpleClass.id_out_ne_zero).comp_equiv σ
  refine ⟨E, hadd, hlin, fun _ => hW.map _,
    fun S hS hS₀ hS₀' Φ ΦΔ Φu Φe R R' hR hRα hR' hR'β hRθ => ?_⟩
  choose t ht using fun i => hW.exists_eq_smul (θ.hom.app (W i))
  refine exists_wordIso_commutes _ hD.1.1.2.2.2.2.2.2.2.2.1 hμ hα hβ hθ ι hS hS₀ hS₀'
    (fun i j y => Φ i j y ≪≫ₗ bendEquiv k (z y) (W i ⊗ W j))
    (fun i j y => ΦΔ i j y ≪≫ₗ bendEquiv k (z i) (z j ⊗ W y) ≪≫ₗ
      (Semisimple.tensorLeftHomLinearEquiv (k := k) (W i) (z j) (W j) (W y)).symm ≪≫ₗ
        Linear.homCongr k (β_ (W j) (W i)) (Iso.refl (W y)))
    (fun x y => Φu x y ≪≫ₗ Linear.homCongr k (Iso.refl _) (ρ_ (z y)).symm ≪≫ₗ
      bendEquiv k (z y) (𝟙_ C))
    Φe
    (fun i j l y => (bendEquiv k (z y) (W i ⊗ (W j ⊗ W l))).toLinearMap ∘ₗ R i j l y)
    (fun i j l x y v w => ?_) (fun i j l x y v w => ?_)
    (fun i j y => (bendEquiv k (z y) (W j ⊗ W i)).toLinearMap ∘ₗ R' i j y)
    (fun i j y v => congrArg (bendEquiv k (z y) (W j ⊗ W i)) (hR' i j y v))
    (fun i j y v => ?_) t ht fun i => hRθ i (t i) (ht i)
  · refine ((congrArg (bendEquiv k (z y) _) (hR i j l x y v w)).trans
      (bendEquiv_comp_whiskerLeft _ _)).trans ?_
    exact congrArg (_ ≫ ·) (id_tensorHom _ _).symm
  · refine ((congrArg (bendEquiv k (z y) _) (hRα i j l x y v w)).trans
      (bendEquiv_comp_whiskerLeft _ _)).trans ?_
    exact congrArg (fun f => _ ≫ f ≫ _) (tensorHom_id _ _).symm
  · exact (congrArg (bendEquiv k (z y) _) (hR'β i j y v)).trans (bendEquiv_comp_whiskerLeft _ _)

end ShortProofs.TuraevViroExtended.Pieces

end
