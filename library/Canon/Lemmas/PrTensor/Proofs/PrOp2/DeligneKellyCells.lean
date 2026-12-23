import Canon.Lemmas.BraidedDualizability.MopDual.MopProduct
import Canon.Lemmas.FurtherNotions.KellyProduct.Absolute
import Canon.Lemmas.PrTensor.PrOp2.Universal
import Canon.Lemmas.PrTensor.Proofs.PrOp2.SymmetricMonoidal
import Canon.Lemmas.PrTensor.Proofs.PrOp2.TotalDiagrams
import Canon.PrTensor.Presentation.Proofs.GridPoints.UniversalVariables

/-!
# The tensor product of locally presentable linear categories

The locally presentable linear categories are a symmetric monoidal bicategory: over the pointed
finite sets lie their finite families. A functor of two variables is a coCartesian 1-cell of this
bicategory exactly when it exhibits its target as a Deligne–Kelly product. So the tensor product of
the symmetric monoidal bicategory is the Deligne–Kelly product.

## Main results

* `ComparisonTheorems.TCPresentation.IsCoCartesianCell.exists_equivalence`: coCartesian 1-cells over
  isomorphic arrows are equivalent.
* `PrTensor.PrOp2.isCoCartesianCell_ofBifunctor_iff`
-/

universe v w w'

open ComparisonTheorems.TCPresentation CategoryTheory CategoryTheory.Limits InfinityCat Bicategory
  FactorizationHomology.Bridge

noncomputable section

namespace ComparisonTheorems.TCPresentation

variable {B : Type v} [Bicategory.{w, w'} B] {D : Type (max v w w')} [Category.{0} D] {π₀ : B → D}
  {π : ∀ {x y : B}, (x ⟶ y) → (π₀ x ⟶ π₀ y)} {x y y' : B} {e : x ⟶ y} {e' : x ⟶ y'}

/-- **CoCartesian 1-cells over isomorphic arrows are equivalent.** -/
theorem IsCoCartesianCell.exists_equivalence (he : IsCoCartesianCell π e)
    (he' : IsCoCartesianCell π e') (hid : ∀ x : B, π (𝟙 x) = 𝟙 _)
    (hcomp : ∀ {x y z : B} (f : x ⟶ y) (g : y ⟶ z), π (f ≫ g) = π f ≫ π g)
    (b : π₀ y ≅ π₀ y') (hb : π e ≫ b.hom = π e') : ∃ (g : y ⟶ y') (g' : y' ⟶ y),
      π g = b.hom ∧ π g' = b.inv ∧ Nonempty (e ≫ g ≅ e') ∧ Nonempty (g ≫ g' ≅ 𝟙 y) ∧
        Nonempty (g' ≫ g ≅ 𝟙 y') := by
  obtain ⟨g, hg, ⟨a⟩⟩ := he.exists_comp_iso e' b.hom hb
  obtain ⟨g', hg', ⟨a'⟩⟩ := he'.exists_comp_iso e b.inv ((Iso.comp_inv_eq b).2 hb.symm)
  obtain ⟨u, -⟩ := (he.bijective (g ≫ g') (𝟙 y) (by rw [hcomp, hid, hg, hg', b.hom_inv_id])).2
    ((α_ e g g').symm ≪≫ whiskerRightIso a g' ≪≫ a' ≪≫ (ρ_ e).symm)
  obtain ⟨u', -⟩ := (he'.bijective (g' ≫ g) (𝟙 y') (by rw [hcomp, hid, hg, hg', b.inv_hom_id])).2
    ((α_ e' g' g).symm ≪≫ whiskerRightIso a' g ≪≫ a ≪≫ (ρ_ e').symm)
  exact ⟨g, g', hg, hg', ⟨a⟩, ⟨u⟩, ⟨u'⟩⟩

end ComparisonTheorems.TCPresentation

namespace PrTensor.PrOp2

variable {k : Type w} [Field k] {A B P : Pr.{w, w, w + 1} k}

/-- The universal functor of a Deligne–Kelly product is a 1-cell with universal coordinates. -/
theorem isUniversalHom_ofBifunctor {T : A ⥤ B ⥤ P} (hT : IsDeligneKellyProduct k T) :
    IsUniversalHom (Hom.ofBifunctor T hT.isCocontinuousBilinear) := by
  intro j
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
  obtain ⟨G, hG, h⟩ := IsUniversalOf.prod (I := Fin 2) (C := (pair A B).cat)
    (A := fun i => some (0 : Fin 1) = some 0) (by simp [Fin.forall_fin_two]) (by simp)
    (isUniversalOf_eval (0 : Fin 2)) (isUniversalOf_eval (1 : Fin 2))
    (BraidedDualizability.isDeligneKellyProduct_iff.1 hT)
  exact ⟨G, hG, h⟩

/-- **The tensor product of the symmetric monoidal bicategory is the Deligne–Kelly product**: a
functor of two variables, cocontinuous and linear in each, is coCartesian over the pointed finite
sets exactly when it exhibits its target as a Deligne–Kelly product. -/
theorem isCoCartesianCell_ofBifunctor_iff {T : A ⥤ B ⥤ P} {hT : IsCocontinuousBilinear k T} :
    IsCoCartesianCell (baseMap (proj k)) (Hom.ofBifunctor T hT) ↔ IsDeligneKellyProduct k T := by
  refine ⟨fun he => ?_, fun h => (isUniversalHom_ofBifunctor h).isUniversalCell.isCoCartesianCell⟩
  obtain ⟨Q, _, _, _, T', hT'⟩ := FurtherNotions.KellyProduct.exists_isDeligneKellyProduct k A B
  have := hT'.isLocallyPresentable
  obtain ⟨g, g', hg, hg', ⟨a⟩, ⟨u⟩, ⟨u'⟩⟩ :=
    (isUniversalHom_ofBifunctor (P := ⟨Q⟩) hT').isUniversalCell.isCoCartesianCell.exists_equivalence
      he (fun _ => rfl) (fun _ _ => rfl) (Iso.refl _) rfl
  have hofFunctor {C D : Pr.{w, w, w + 1} k} {g : one C ⟶ one D}
      (hg : g.index (0 : Fin 1) = some 0) : ∃ (F : C ⥤ D) (hF : IsCocontinuousLinear k F),
        Hom.ofFunctor F hF = g := ⟨_, _, Hom.ofFunctor_toFunctor g hg⟩
  obtain ⟨F, hF, rfl⟩ := hofFunctor (congrFun hg (0 : Fin 1))
  obtain ⟨F', hF', rfl⟩ := hofFunctor (congrFun hg' (0 : Fin 1))
  let ev (D : Pr.{w, w, w + 1} k) := Pi.eval (fun _ : Fin 1 => (D : Type (w + 1))) 0
  let E : Q ≌ P.carrier := CategoryTheory.Equivalence.mk F F'
    (Functor.isoWhiskerLeft (Functor.pi' fun _ : Fin 1 => 𝟭 Q)
      (Functor.isoWhiskerRight (natIso u.symm) (ev ⟨Q⟩)))
    (Functor.isoWhiskerLeft (Functor.pi' fun _ : Fin 1 => 𝟭 P.carrier)
      (Functor.isoWhiskerRight (natIso u') (ev P)))
  let W := (Functor.whiskeringRight B Q P.carrier).obj F
  let i : T' ⋙ W ≅ T := Functor.isoWhiskerRight
      (Hom.toBifunctorOfBifunctorIso (D := ⟨Q⟩) T' hT'.isCocontinuousBilinear).symm W ≪≫
    Functor.curry.mapIso (Functor.isoWhiskerLeft (Hom.pairFunctor A B)
      (Functor.isoWhiskerRight (natIso a) (ev P))) ≪≫ Hom.toBifunctorOfBifunctorIso T hT
  exact IsDeligneKellyProduct.of_iso i
    (BraidedDualizability.TensDual.isDeligneKellyProduct_target hT' E hF hF' P.isLocallyPresentable)

end PrTensor.PrOp2
