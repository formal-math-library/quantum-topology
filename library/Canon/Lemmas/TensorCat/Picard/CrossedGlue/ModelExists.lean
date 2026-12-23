/-
Gluing data for braided crossed extensions have models.
-/
import Canon.Lemmas.TensorCat.GradedExtension.Classify.FromData
import Canon.Lemmas.TensorCat.GradedExtension.Reindex
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.Data
import Canon.Lemmas.TensorCat.Picard.Presentation

/-!
# Models of gluing data

The gluing data of a finite group are glued to an extension after the group is replaced by an
isomorphic one of the universe of `C`.  The module category of degree one is then `C`, being an
invertible idempotent.

* `TensorCat.ModuleGluingData.nonempty_regular_equivalence`: an idempotent invertible module
  category is equivalent to `C` as a bimodule category.
* `TensorCat.ModuleGluingData.nonempty_model`: gluing data of a finite group have models.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w t

namespace ModuleGluingData

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  [IsSemisimple C.carrier]

/-- An invertible module category that is its own square is equivalent to `C`, as a bimodule
category. -/
theorem nonempty_regular_equivalence {M : SemisimpleModuleCat k C}
    (hM : @SemisimpleModuleCat.IsInvertible k _ C (reverseBraiding C.carrier) _ M)
    (c : FinBimodCat.Composite M.revBimod M.revBimod M.revBimod) :
    ∃ F : FinBimodCat.regular C ⟶ M.revBimod, F.toFunctor.IsEquivalence := by
  obtain ⟨N, ⟨c', -⟩⟩ := hM
  let X : EquivClassCat C C := ⟨M.revBimod⟩
  let Y : EquivClassCat C C := ⟨N.revBimod⟩
  let Z : EquivClassCat C C := ⟨(SemisimpleModuleCat.self C).revBimod⟩
  let S : Z.as ⟶ (𝟙_ (EquivClassCat C C)).as :=
    @SemisimpleModuleCat.selfToRegular k _ C (reverseBraiding C.carrier) _
  have hS : S.toFunctor.IsEquivalence := inferInstanceAs (𝟭 C.carrier).IsEquivalence
  obtain ⟨e⟩ := EquivClassCat.nonempty_iso_of_composite (M := X) (N := X) (L := X) c
  obtain ⟨e'⟩ := EquivClassCat.nonempty_iso_of_composite (M := X) (N := Y) (L := Z) c'
  let g : Z ≅ 𝟙_ (EquivClassCat C C) := asIso (EquivClassCat.homMk (M := Z) S hS)
  let i : X ≅ 𝟙_ (EquivClassCat C C) :=
    (ρ_ X).symm ≪≫ whiskerLeftIso X (e' ≪≫ g).symm ≪≫ (α_ X X Y).symm ≪≫
      whiskerRightIso e Y ≪≫ e' ≪≫ g
  exact ⟨EquivClassCat.rep i.inv, EquivClassCat.Class.rep_isEquivalence i.inv⟩

variable {G : Type t} [Group G] (D : ModuleGluingData C G) {H : Type w} [Group H] (e : H ≃* G)

/-- The data through an isomorphism of groups, as gluing data of bimodule categories. -/
def toGluingData : GluingData fun i : H => (D.module (e i)).revBimod where
  prod p := D.product ((map_mul e _ _).symm.trans (congrArg e p))
  assoc p q p' q' := D.assoc ((map_mul e _ _).symm.trans (congrArg e p))
    ((map_mul e _ _).symm.trans (congrArg e q)) ((map_mul e _ _).symm.trans (congrArg e p'))
    ((map_mul e _ _).symm.trans (congrArg e q'))
  pentagon _ _ _ _ _ _ _ _ _ _ a b c d := D.pentagon _ _ _ _ _ _ _ _ _ _ a b c d
  unit := (nonempty_regular_equivalence (D.isInvertible (e 1))
    (D.product ((map_mul e 1 1).symm.trans (congrArg e (one_mul 1))))).choose
  unit_isEquivalence := (nonempty_regular_equivalence (D.isInvertible (e 1))
    (D.product ((map_mul e 1 1).symm.trans (congrArg e (one_mul 1))))).choose_spec

variable [Finite H] (hC : IsFusion k C.carrier)

/-- The extension glued from the data. -/
def gluedExtension : GradedExtension C G :=
  ((D.toGluingData e).extension hC).reindex e

/-- The inclusion of the module category of `g = e i`. -/
def gluedComp {g : G} (i : H) (hi : e i = g) :
    (D.module g).revBimod ⟶ (D.gluedExtension e hC).toBimod := by
  subst hi
  exact (D.toGluingData e).singleBimod hC i

theorem gluedComp_full {g : G} (i : H) (hi : e i = g) :
    (GradedExtension.intoTotal (D.gluedComp e hC i hi)).Full := by
  subst hi
  exact inferInstanceAs ((D.toGluingData e).single i).Full

theorem gluedComp_faithful {g : G} (i : H) (hi : e i = g) :
    (GradedExtension.intoTotal (D.gluedComp e hC i hi)).Faithful := by
  subst hi
  exact inferInstanceAs ((D.toGluingData e).single i).Faithful

theorem gluedComp_essImage {g : G} (i : H) (hi : e i = g)
    (x : (D.gluedExtension e hC).total.carrier) :
    (D.gluedExtension e hC).grading.component g x ↔
      (GradedExtension.intoTotal (D.gluedComp e hC i hi)).essImage x := by
  subst hi
  change (D.toGluingData e).grading.component (e.symm (e i)) x ↔ _
  rw [e.symm_apply_apply]
  exact GluingData.grading_component_iff i x

/-- The product of the data is the tensor product. -/
def gluedComparison {g h f : G} (i j l : H) (hi : e i = g) (hj : e j = h) (hl : e l = f)
    (p : g * h = f) :
    GradedExtension.Comparison (D.product p) (D.gluedComp e hC i hi) (D.gluedComp e hC j hj)
      (D.gluedComp e hC l hl) := by
  subst hi hj hl
  exact ((D.toGluingData e).singleComparison hC
    (e.injective ((map_mul e i j).trans p))).reindex e

theorem assocMap_gluedComparison {g h l gh hl m : G} (i₁ i₂ i₃ i₁₂ i₂₃ j : H)
    (h₁ : e i₁ = g) (h₂ : e i₂ = h) (h₃ : e i₃ = l) (h₁₂ : e i₁₂ = gh) (h₂₃ : e i₂₃ = hl)
    (hj : e j = m) (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m) (q' : g * hl = m)
    (a : (D.module g).revBimod.carrier) (b : (D.module h).revBimod.carrier)
    (c : (D.module l).revBimod.carrier) :
    haveI := D.gluedComp_full e hC j hj
    haveI := D.gluedComp_faithful e hC j hj
    (GradedExtension.Comparison.assocMap (D.gluedComparison e hC i₁ i₂ i₁₂ h₁ h₂ h₁₂ p)
      (D.gluedComparison e hC i₁₂ i₃ j h₁₂ h₃ hj p')
      (D.gluedComparison e hC i₂ i₃ i₂₃ h₂ h₃ h₂₃ q)
      (D.gluedComparison e hC i₁ i₂₃ j h₁ h₂₃ hj q') a b c).hom =
        ((D.assoc p q p' q').iso a b c).hom := by
  subst h₁ h₂ h₃ h₁₂ h₂₃ hj
  exact congrArg (fun A => (BimodClass.AssocIso.iso A a b c).hom)
    (GluingData.assocIso_singleComparison (D.toGluingData e) hC _ _ _ _)

/-- The glued extension is a model of the data. -/
def gluedModel : D.Model where
  extension := D.gluedExtension e hC
  comp g := D.gluedComp e hC (e.symm g) (e.apply_symm_apply g)
  comp_full _ := D.gluedComp_full e hC _ _
  comp_faithful _ := D.gluedComp_faithful e hC _ _
  comp_essImage _ := D.gluedComp_essImage e hC _ _
  comparison p := D.gluedComparison e hC _ _ _ _ _ _ p
  assocMap_eq p q p' q' a b c :=
    D.assocMap_gluedComparison e hC _ _ _ _ _ _ _ _ _ _ _ _ p q p' q' a b c

include hC in
omit e in
/-- **Gluing data of a finite group have models.** -/
theorem nonempty_model [Finite G] (D : ModuleGluingData C G) : Nonempty D.Model := by
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin G
  let H := ULift.{w} (Fin n)
  let f' : H ≃ G := Equiv.ulift.trans f.symm
  let : Group H := f'.group
  exact ⟨D.gluedModel f'.mulEquiv hC⟩

end ModuleGluingData

end TensorCat

end
