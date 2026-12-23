/-
Comparisons and charts carried along isomorphisms of bimodule functors.
-/
import Canon.Lemmas.TensorCat.GradedExtension.Classify.Chart
import Canon.Lemmas.TensorCat.GradedExtension.ComparisonInduced
import Canon.Lemmas.TensorCat.Picard.UnitAutomorphisms

/-!
# Transport of comparisons

Comparisons are carried along isomorphisms of the bimodule functors into the extension, and the
associativity isomorphisms they give are unchanged; so charts are carried along such isomorphisms.

* `TensorCat.GradedExtension.Comparison.transport`: the comparison carried along isomorphisms.
* `TensorCat.GradedExtension.Comparison.assocIso_transport`: the associativity isomorphism is
  unchanged.
* `TensorCat.GradedExtension.Chart.transport`: the chart carried along isomorphisms.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w t v' u'

namespace GradedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  {E : GradedExtension C G}

/-- The isomorphism of the functors into the extension underlying a 2-isomorphism. -/
abbrev intoTotalIso {Q : FinBimodCat k C C} {q q' : Q ⟶ E.toBimod} (e : q ≅ q') :
    intoTotal q ≅ intoTotal q' :=
  FinBimodCat.toFunctorIso e

theorem leftLineator_eq_of_iso {Q : FinBimodCat k C C} {q q' : Q ⟶ E.toBimod} (e : q ≅ q')
    (c : C.carrier) (y : Q.carrier) :
    leftLineator q' c y = (intoTotalIso e).inv.app (c ⊙ₗ y) ≫ leftLineator q c y ≫
      (E.ι.obj c).obj ◁ (intoTotalIso e).hom.app y := by
  rw [← cancel_epi ((intoTotalIso e).hom.app (c ⊙ₗ y)), Iso.hom_inv_id_app_assoc]
  exact (e.hom.2.1 c y).symm

theorem rightLineator_eq_of_iso {Q : FinBimodCat k C C} {q q' : Q ⟶ E.toBimod} (e : q ≅ q')
    (y : Q.carrier) (c : C.carrier) :
    rightLineator q' y c = (intoTotalIso e).inv.app (y ⊙ᵣ c) ≫ rightLineator q y c ≫
      (intoTotalIso e).hom.app y ▷ (E.ι.obj c).obj := by
  rw [← cancel_epi ((intoTotalIso e).hom.app (y ⊙ᵣ c)), Iso.hom_inv_id_app_assoc]
  exact (e.hom.2.2 y c).symm

namespace Comparison

variable {M N Q : FinBimodCat k C C} {c : FinBimodCat.Composite M N Q}
  {a a' : M ⟶ E.toBimod} {b b' : N ⟶ E.toBimod} {q q' : Q ⟶ E.toBimod}

/-- A comparison carried along isomorphisms of the three functors into the extension. -/
def transport (κ : Comparison c a b q) (ea : a ≅ a') (eb : b ≅ b') (eq : q ≅ q') :
    Comparison c a' b' q' where
  iso u v := (intoTotalIso eq).symm.app _ ≪≫ κ.iso u v ≪≫
    ((intoTotalIso ea).app u ⊗ᵢ (intoTotalIso eb).app v)
  naturality_left f v := by
    simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, tensorIso_hom, Category.assoc]
    rw [reassoc_of% (intoTotalIso eq).inv.naturality, reassoc_of% κ.naturality_left,
      MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]
    simp only [Category.assoc, whisker_exchange, ← comp_whiskerRight_assoc,
      (intoTotalIso ea).hom.naturality]
  naturality_right u {_ _} f := by
    simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, tensorIso_hom, Category.assoc]
    rw [reassoc_of% (intoTotalIso eq).inv.naturality, reassoc_of% κ.naturality_right,
      MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]
    simp only [Category.assoc, whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp,
      (intoTotalIso eb).hom.naturality]
  balancing u β v := by
    rw [leftLineator_eq_of_iso eb, rightLineator_eq_of_iso ea]
    simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, tensorIso_hom, Category.assoc]
    rw [reassoc_of% (intoTotalIso eq).inv.naturality]
    simp only [MonoidalCategory.tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      Iso.hom_inv_id_app_assoc]
    rw [← whisker_exchange, ← whisker_exchange_assoc]
    simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [reassoc_of% κ.balancing]
    simp [whisker_exchange_assoc]
  left d u v := by
    rw [leftLineator_eq_of_iso eq, leftLineator_eq_of_iso ea]
    simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, tensorIso_hom, Category.assoc]
    erw [reassoc_of% (intoTotalIso eq).inv.naturality]
    simp only [← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id_app_assoc]
    rw [MonoidalCategory.whiskerLeft_comp]
    erw [reassoc_of% κ.left]
    simp [MonoidalCategory.tensorHom_def, comp_whiskerRight, whisker_exchange_assoc,
      ← MonoidalCategory.whiskerLeft_comp, whisker_exchange]
  right u v d := by
    rw [rightLineator_eq_of_iso eq, rightLineator_eq_of_iso eb]
    simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, tensorIso_hom, Category.assoc]
    erw [reassoc_of% (intoTotalIso eq).inv.naturality]
    simp only [← comp_whiskerRight, Iso.hom_inv_id_app_assoc]
    rw [comp_whiskerRight]
    erw [reassoc_of% κ.right]
    simp [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp]
    rw [← whisker_exchange_assoc]
    simp

variable {M₁ M₂ M₃ M₁₂ M₂₃ X : FinBimodCat k C C}
  {cP : FinBimodCat.Composite M₁ M₂ M₁₂} {cX : FinBimodCat.Composite M₁₂ M₃ X}
  {cQ : FinBimodCat.Composite M₂ M₃ M₂₃} {cY : FinBimodCat.Composite M₁ M₂₃ X}
  {a₁ a₁' : M₁ ⟶ E.toBimod} {a₂ a₂' : M₂ ⟶ E.toBimod} {a₃ a₃' : M₃ ⟶ E.toBimod}
  {aP aP' : M₁₂ ⟶ E.toBimod} {aQ aQ' : M₂₃ ⟶ E.toBimod} {aX aX' : X ⟶ E.toBimod}
  (kP : Comparison cP a₁ a₂ aP) (kX : Comparison cX aP a₃ aX)
  (kQ : Comparison cQ a₂ a₃ aQ) (kY : Comparison cY a₁ aQ aX)
  (e₁ : a₁ ≅ a₁') (e₂ : a₂ ≅ a₂') (e₃ : a₃ ≅ a₃') (eP : aP ≅ aP') (eQ : aQ ≅ aQ')
  (eX : aX ≅ aX')
  [(intoTotal aX).Full] [(intoTotal aX).Faithful] [(intoTotal aX').Full]
  [(intoTotal aX').Faithful]

/-- Carried comparisons give the same associativity isomorphism. -/
theorem assocIso_transport :
    assocIso (kP.transport e₁ e₂ eP) (kX.transport eP e₃ eX) (kQ.transport e₂ e₃ eQ)
      (kY.transport e₁ eQ eX) = assocIso kP kX kQ kY :=
  BimodClass.AssocIso.ext' fun u v x => by
    apply (intoTotal aX').map_injective
    rw [← cancel_mono (((kY.transport e₁ eQ eX).iso u _).hom ≫
      (intoTotal a₁').obj u ◁ ((kQ.transport e₂ e₃ eQ).iso v x).hom)]
    refine (map_assocMap _ _ _ _ u v x).trans ?_
    change _ = (intoTotal aX').map (assocMap kP kX kQ kY u v x).hom ≫ _
    simp only [transport, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, tensorIso_hom,
      MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
      MonoidalCategory.tensorHom_def]
    rw [reassoc_of% (intoTotalIso eX).inv.naturality]
    simp [whisker_exchange_assoc]
    rw [← whisker_exchange_assoc, reassoc_of% map_assocMap kP kX kQ kY u v x]
    simp
    conv_rhs =>
      rw [← MonoidalCategory.whiskerLeft_comp, ← whisker_exchange,
        MonoidalCategory.whiskerLeft_comp, ← associator_naturality_right_assoc,
        ← whisker_exchange_assoc]
    simp

end Comparison

namespace Chart

variable {J : Type u'} [Category.{v'} J] {deg : ∀ {a b : J}, (a ⟶ b) → G}
  {D : (brauerPicardClass k C).NerveData J}

/-- A chart carried along isomorphisms of its identifications. -/
def transport (K : E.Chart deg D)
    (map' : ∀ {a b : J} (f : a ⟶ b), (brauerPicardClass k C).toBimod (D.obj f) ⟶ E.toBimod)
    (η : ∀ {a b : J} (f : a ⟶ b), K.map f ≅ map' f) : E.Chart deg D where
  map f := map' f
  full f := Functor.Full.of_iso (intoTotalIso (η f))
  faithful f := Functor.Faithful.of_iso (intoTotalIso (η f))
  essImage f x := by
    rw [K.essImage f x, Functor.essImage_eq_of_natIso (intoTotalIso (η f))]
  cmp p := (K.cmp p).transport (η _) (η _) (η _)
  assoc_eq {_ _ _ _ _ _ _ _ _ m} p q p' q' := by
    have := Functor.Full.of_iso (intoTotalIso (η m))
    have := Functor.Faithful.of_iso (intoTotalIso (η m))
    exact (Comparison.assocIso_transport _ _ _ _ _ _ _ _ _ _).trans (K.assoc_eq p q p' q')

end Chart

end GradedExtension

end TensorCat

end
