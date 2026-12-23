import Canon.Other.Proofs.Lemmas.Category.Action.Transport

/-!
# Comparisons of two transported actions

Let two commuting actions be transported along a dense functor `Φ : T ⥤ P`. A natural comparison
of the translations of `T` by `p` and by `q` gives one of their extensions to `P`, and it keeps
naturality in the pair `(p, q)`, compatibility with crossings in either acting category and
multiplicativity.
-/

open CategoryTheory MonoidalCategory
open MonoidalLeftAction

namespace Canon

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {T : Type u₁} [Category.{v₁} T] {P : Type u₂} [Category.{v₂} P]
  {Φ : T ⥤ P} {S : ObjectProperty (P ⥤ P)} (h : RestrictsUniquely Φ S)
  {A : Type u₃} [Category.{v₃} A] [MonoidalCategory A] [MonoidalLeftAction A T]
  {B : Type u₄} [Category.{v₄} B] [MonoidalCategory B] [MonoidalLeftAction B T]
  (L : ActionExtension Φ S A) (R : ActionExtension Φ S B)

namespace ActionExtension

variable {p p' p'' : A} {q q' q'' : B} (χ : ∀ y : T, p ⊙ₗ y ≅ q ⊙ₗ y)
  (hχ : ∀ ⦃y z : T⦄ (f : y ⟶ z), p ⊴ₗ f ≫ (χ z).hom = (χ y).hom ≫ q ⊴ₗ f)

/-- A comparison of two translations, extended. -/
noncomputable def centering : L.functor p ≅ R.functor q :=
  h.liftIso (L.mem p) (R.mem q) (fun y ↦ L.iso p y ≪≫ Φ.mapIso (χ y) ≪≫ (R.iso q y).symm)
    fun y z f ↦ by
      simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
      rw [L.iso_naturality_assoc, ← Φ.map_comp_assoc, hχ, Φ.map_comp, Category.assoc,
        R.inv_naturality]

@[simp]
theorem centering_hom_app (y : T) :
    (centering h L R χ hχ).hom.app (Φ.obj y) =
      (L.iso p y).hom ≫ Φ.map (χ y).hom ≫ (R.iso q y).inv := by
  simp [centering]

theorem centering_naturality (φ : p ⟶ p') (ψ : q ⟶ q') (χ' : ∀ y : T, p' ⊙ₗ y ≅ q' ⊙ₗ y)
    (hχ' : ∀ ⦃y z : T⦄ (f : y ⟶ z), p' ⊴ₗ f ≫ (χ' z).hom = (χ' y).hom ≫ q' ⊴ₗ f)
    (e : ∀ y : T, φ ⊵ₗ y ≫ (χ' y).hom = (χ y).hom ≫ ψ ⊵ₗ y) :
    L.actMap h φ ≫ (centering h L R χ' hχ').hom =
      (centering h L R χ hχ).hom ≫ R.actMap h ψ :=
  h.ext (L.mem _) (R.mem _) fun y ↦ by
    simp only [NatTrans.comp_app, centering_hom_app, actMap_app, Category.assoc,
      Iso.inv_hom_id_assoc]
    rw [← Φ.map_comp_assoc, e, Φ.map_comp, Category.assoc]

variable (μ : ∀ (a : A) (b : B) (y : T), b ⊙ₗ a ⊙ₗ y ≅ a ⊙ₗ b ⊙ₗ y)
  (hμ : ∀ (a : A) (b : B) ⦃y z : T⦄ (f : y ⟶ z),
    b ⊴ₗ a ⊴ₗ f ≫ (μ a b z).hom = (μ a b y).hom ≫ a ⊴ₗ b ⊴ₗ f)

theorem commIso_inv_app (a : A) (b : B) (y : T) :
    (L.commIso h R μ hμ a b).inv.app (Φ.obj y) = (L.functor a).map (R.iso b y).hom ≫
      (L.iso a (b ⊙ₗ y)).hom ≫ Φ.map (μ a b y).inv ≫ (R.iso b (a ⊙ₗ y)).inv ≫
        (R.functor b).map (L.iso a y).inv := by
  simp [commIso]

theorem centering_left_crossing (a : A) (β : p ⊗ a ⟶ a ⊗ p)
    (e : ∀ y : T, (χ (a ⊙ₗ y)).hom =
      (αₗ p a y).inv ≫ β ⊵ₗ y ≫ (αₗ a p y).hom ≫ a ⊴ₗ (χ y).hom ≫ (μ a q y).inv) :
    Functor.whiskerLeft (L.functor a) (centering h L R χ hχ).hom =
      (L.actAssoc h p a).inv ≫ L.actMap h β ≫ (L.actAssoc h a p).hom ≫
        Functor.whiskerRight (centering h L R χ hχ).hom (L.functor a) ≫
          (L.commIso h R μ hμ a q).inv :=
  h.ext (h.comp_mem (L.mem a) (L.mem p)) (h.comp_mem (L.mem a) (R.mem q)) fun y ↦ by
    have hn := (centering h L R χ hχ).hom.naturality (L.iso a y).hom
    rw [centering_hom_app, e y] at hn
    rw [Functor.whiskerLeft_app, ← cancel_mono ((R.functor q).map (L.iso a y).hom)]
    refine hn.symm.trans ?_
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, centering_hom_app, actMap_app,
      actAssoc_hom_app, actAssoc_inv_app, commIso_inv_app, Category.assoc, Functor.map_comp,
      Iso.inv_hom_id_assoc]
    erw [Iso.map_inv_hom_id_assoc, L.inv_naturality_assoc, Iso.map_inv_hom_id_assoc,
      Iso.inv_hom_id_assoc, Iso.map_inv_hom_id, Category.comp_id]

theorem centering_right_crossing (b : B) (β : b ⊗ q ⟶ q ⊗ b)
    (e : ∀ y : T, (χ (b ⊙ₗ y)).hom =
      (μ p b y).inv ≫ b ⊴ₗ (χ y).hom ≫ (αₗ b q y).inv ≫ β ⊵ₗ y ≫ (αₗ q b y).hom) :
    Functor.whiskerLeft (R.functor b) (centering h L R χ hχ).hom =
      (L.commIso h R μ hμ p b).inv ≫
        Functor.whiskerRight (centering h L R χ hχ).hom (R.functor b) ≫
          (R.actAssoc h b q).inv ≫ R.actMap h β ≫ (R.actAssoc h q b).hom :=
  h.ext (h.comp_mem (R.mem b) (L.mem p)) (h.comp_mem (R.mem b) (R.mem q)) fun y ↦ by
    have hn := (centering h L R χ hχ).hom.naturality (R.iso b y).hom
    rw [centering_hom_app, e y] at hn
    rw [Functor.whiskerLeft_app, ← cancel_mono ((R.functor q).map (R.iso b y).hom)]
    refine hn.symm.trans ?_
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, centering_hom_app, actMap_app,
      actAssoc_hom_app, actAssoc_inv_app, commIso_inv_app, Category.assoc, Functor.map_comp,
      Iso.inv_hom_id_assoc]
    erw [Iso.map_inv_hom_id_assoc, R.inv_naturality_assoc, Iso.map_inv_hom_id_assoc,
      Iso.inv_hom_id_assoc, Iso.map_inv_hom_id, Category.comp_id]

theorem centering_tensor (χ' : ∀ y : T, p' ⊙ₗ y ≅ q' ⊙ₗ y)
    (hχ' : ∀ ⦃y z : T⦄ (f : y ⟶ z), p' ⊴ₗ f ≫ (χ' z).hom = (χ' y).hom ≫ q' ⊴ₗ f)
    (χ'' : ∀ y : T, p'' ⊙ₗ y ≅ q'' ⊙ₗ y)
    (hχ'' : ∀ ⦃y z : T⦄ (f : y ⟶ z), p'' ⊴ₗ f ≫ (χ'' z).hom = (χ'' y).hom ≫ q'' ⊴ₗ f)
    (δ : p'' ⟶ p ⊗ p') (π : q' ⊗ q ⟶ q'')
    (e : ∀ y : T, (χ'' y).hom = δ ⊵ₗ y ≫ (αₗ p p' y).hom ≫ p ⊴ₗ (χ' y).hom ≫
      (μ p q' y).inv ≫ q' ⊴ₗ (χ y).hom ≫ (αₗ q' q y).inv ≫ π ⊵ₗ y) :
    (centering h L R χ'' hχ'').hom =
      L.actMap h δ ≫ (L.actAssoc h p p').hom ≫
        Functor.whiskerRight (centering h L R χ' hχ').hom (L.functor p) ≫
          (L.commIso h R μ hμ p q').inv ≫
            Functor.whiskerRight (centering h L R χ hχ).hom (R.functor q') ≫
              (R.actAssoc h q' q).inv ≫ R.actMap h π :=
  h.ext (L.mem _) (R.mem _) fun y ↦ by
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, centering_hom_app, actMap_app,
      actAssoc_hom_app, actAssoc_inv_app, commIso_inv_app, Category.assoc, Functor.map_comp,
      Iso.inv_hom_id_assoc, e y]
    erw [Iso.map_inv_hom_id_assoc, L.inv_naturality_assoc, Iso.map_inv_hom_id_assoc,
      Iso.inv_hom_id_assoc, Iso.map_inv_hom_id_assoc, R.inv_naturality_assoc,
      Iso.map_inv_hom_id_assoc, Iso.inv_hom_id_assoc]

end ActionExtension

end Canon
