import Canon.Other.Proofs.Category.Center.QuantumDouble
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Centered
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.Crossing

/-!
# Bimodules from comparisons along central functors

A left action of a braided category `A` and a right action of `P` on `M`, compared through a
central functor `A ⥤ Z(P)`, make `M` a bimodule category centred for that functor and for any
second one compared compatibly. This is how a module category over a tensor category with a
central structure becomes a bimodule out of the identity central algebra.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 3.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe w v₁ v₂ v₃ u₁ u₂ u₃

variable {k : Type w} [CommRing k]
  {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {P : Type u₂} [Category.{v₂} P] [MonoidalCategory P]
  (F : A ⥤ DrinfeldCenter P) [F.Monoidal]
  (M : Type u₃) [Category.{v₃} M] [MonoidalLeftAction A M] [MonoidalRightAction P M]

/-- A comparison of a left action with a right action through a functor to the centre, natural in
both variables and multiplicative up to the half-braidings of the images. -/
structure CentralComparison where
  /-- The comparison of the two actions of an object. -/
  iso (a : A) (m : M) : a ⊙ₗ m ≅ m ⊙ᵣ (F.obj a).1
  naturality_left {a a' : A} (f : a ⟶ a') (m : M) :
    f ⊵ₗ m ≫ (iso a' m).hom = (iso a m).hom ≫ m ⊴ᵣ (F.map f).f
  naturality_right (a : A) {m m' : M} (g : m ⟶ m') :
    a ⊴ₗ g ≫ (iso a m').hom = (iso a m).hom ≫ g ⊵ᵣ (F.obj a).1
  iso_unit (m : M) :
    (iso (𝟙_ A) m).hom ≫ m ⊴ᵣ (η F).f ≫ (ρᵣ m).hom = (λₗ m).hom
  iso_tensor (a b : A) (m : M) :
    (iso (a ⊗ b) m).hom ≫ m ⊴ᵣ (δ F a b).f ≫ (αᵣ m (F.obj a).1 (F.obj b).1).hom =
      (αₗ a b m).hom ≫ a ⊴ₗ (iso b m).hom ≫ (iso a (m ⊙ᵣ (F.obj b).1)).hom ≫
        (centralRightCross F m a (F.obj b).1).inv

omit [MonoidalCategory A] [F.Monoidal] [MonoidalLeftAction A M] in
/-- Two central objects acting from the right cross an acting object in either order. -/
theorem centralRightCross_cross (m : M) (a b : A) (p : P) :
    (centralRightCross F (m ⊙ᵣ (F.obj b).1) a p).hom ≫
        (centralRightCross F m b p).hom ⊵ᵣ (F.obj a).1 ≫
          (centralRightCross F (m ⊙ᵣ p) a (F.obj b).1).inv =
      (centralRightCross F m a (F.obj b).1).inv ⊵ᵣ p ≫
        (centralRightCross F (m ⊙ᵣ (F.obj a).1) b p).hom ≫
          (centralRightCross F m a p).hom ⊵ᵣ (F.obj b).1 := by
  rw [← cancel_epi ((centralRightCross F m a (F.obj b).1).hom ⊵ᵣ p),
    MonoidalRightAction.hom_inv_actionHomLeft_assoc, ← Category.assoc, ← Category.assoc,
    Iso.comp_inv_eq, ← cancel_epi (αᵣ (m ⊙ᵣ (F.obj a).1) (F.obj b).1 p).hom]
  simp only [Category.assoc]
  rw [← reassoc_of% (centralRightCross_tensor F m a (F.obj b).1 p)]
  have h₁ := centralRightCross_naturality_right F m a ((F.obj b).2.β p).hom
  have h₂ := centralRightCross_tensor F m a p (F.obj b).1
  simp only [centralRightCross_hom F m b p, centralRightCross_hom F (m ⊙ᵣ (F.obj a).1) b p,
    Category.assoc, Iso.hom_inv_id_assoc, ← h₂, reassoc_of% h₁]
  simp

namespace CentralComparison

variable {F M} (κ : CentralComparison F M)

/-- The commutation of the two actions: move to the right, past the object, and back. -/
@[simps]
noncomputable def middle (a : A) (m : M) (p : P) : (a ⊙ₗ m) ⊙ᵣ p ≅ a ⊙ₗ (m ⊙ᵣ p) where
  hom := (κ.iso a m).hom ⊵ᵣ p ≫ (centralRightCross F m a p).hom ≫ (κ.iso a (m ⊙ᵣ p)).inv
  inv := (κ.iso a (m ⊙ᵣ p)).hom ≫ (centralRightCross F m a p).inv ≫ (κ.iso a m).inv ⊵ᵣ p
  hom_inv_id := by simp [-centralRightCross_hom]
  inv_hom_id := by simp [-centralRightCross_hom]

/-- The commutation followed by the comparison. -/
@[reassoc]
theorem middle_iso (a : A) (m : M) (p : P) :
    (κ.middle a m p).hom ≫ (κ.iso a (m ⊙ᵣ p)).hom =
      (κ.iso a m).hom ⊵ᵣ p ≫ (centralRightCross F m a p).hom := by
  simp [-centralRightCross_hom]

/-- The commutation is natural in the object of `A`. -/
theorem middle_naturality_left {a a' : A} (f : a ⟶ a') (m : M) (p : P) :
    (f ⊵ₗ m) ⊵ᵣ p ≫ (κ.middle a' m p).hom = (κ.middle a m p).hom ≫ f ⊵ₗ (m ⊙ᵣ p) := by
  rw [← cancel_mono (κ.iso a' (m ⊙ᵣ p)).hom, Category.assoc, Category.assoc, middle_iso,
    κ.naturality_left, middle_iso_assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc,
    κ.naturality_left, MonoidalRightAction.comp_actionHomLeft_assoc,
    centralRightCross_naturality_middle]

/-- The commutation is natural in the object of `M`. -/
theorem middle_naturality (a : A) {m m' : M} (g : m ⟶ m') (p : P) :
    (a ⊴ₗ g) ⊵ᵣ p ≫ (κ.middle a m' p).hom = (κ.middle a m p).hom ≫ a ⊴ₗ (g ⊵ᵣ p) := by
  rw [← cancel_mono (κ.iso a (m' ⊙ᵣ p)).hom, Category.assoc, Category.assoc, middle_iso,
    κ.naturality_right, middle_iso_assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc,
    κ.naturality_right, MonoidalRightAction.comp_actionHomLeft_assoc,
    centralRightCross_naturality_left]

/-- The commutation is natural in the object of `P`. -/
theorem middle_naturality_right (a : A) (m : M) {p p' : P} (h : p ⟶ p') :
    (a ⊙ₗ m) ⊴ᵣ h ≫ (κ.middle a m p').hom = (κ.middle a m p).hom ≫ a ⊴ₗ (m ⊴ᵣ h) := by
  rw [← cancel_mono (κ.iso a (m ⊙ᵣ p')).hom, Category.assoc, Category.assoc, middle_iso,
    κ.naturality_right, middle_iso_assoc, MonoidalRightAction.action_exchange_assoc,
    centralRightCross_naturality_right]

/-- The pentagon with two objects of `A`. -/
theorem pentagon_left (a b : A) (m : M) (p : P) :
    (κ.middle (a ⊗ b) m p).hom ≫ (αₗ a b (m ⊙ᵣ p)).hom =
      (αₗ a b m).hom ⊵ᵣ p ≫ (κ.middle a (b ⊙ₗ m) p).hom ≫ a ⊴ₗ (κ.middle b m p).hom := by
  rw [← cancel_mono (a ⊴ₗ (κ.iso b (m ⊙ᵣ p)).hom ≫ (κ.iso a _).hom ≫
    (centralRightCross F (m ⊙ᵣ p) a (F.obj b).1).inv)]
  simp only [Category.assoc]
  rw [← κ.iso_tensor a b (m ⊙ᵣ p), middle_iso_assoc, centralRightCross_tensorObj,
    ← MonoidalRightAction.comp_actionHomLeft_assoc, κ.iso_tensor a b m,
    ← MonoidalLeftAction.actionHomRight_comp_assoc, middle_iso, reassoc_of% κ.naturality_right,
    reassoc_of% κ.naturality_right, middle_iso_assoc]
  simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
  rw [← reassoc_of% (centralRightCross_naturality_left F (κ.iso b m).hom a p),
    centralRightCross_cross]

/-- The pentagon with two objects of `P`. -/
theorem pentagon_right (a : A) (m : M) (p q : P) :
    (κ.middle a m (p ⊗ q)).hom ≫ a ⊴ₗ (αᵣ m p q).hom =
      (αᵣ (a ⊙ₗ m) p q).hom ≫ (κ.middle a m p).hom ⊵ᵣ q ≫ (κ.middle a (m ⊙ᵣ p) q).hom := by
  rw [← cancel_mono (κ.iso a ((m ⊙ᵣ p) ⊙ᵣ q)).hom]
  simp only [Category.assoc]
  rw [κ.naturality_right, middle_iso_assoc, middle_iso,
    ← MonoidalRightAction.comp_actionHomLeft_assoc, middle_iso, centralRightCross_tensor,
    MonoidalRightAction.comp_actionHomLeft_assoc, MonoidalRightAction.actionHomLeft_tensor]
  simp [-centralRightCross_hom]

/-- The triangle for the unit of `A`. -/
theorem triangle_left (m : M) (p : P) :
    (κ.middle (𝟙_ A) m p).hom ≫ (λₗ (m ⊙ᵣ p)).hom = (λₗ m).hom ⊵ᵣ p := by
  rw [← κ.iso_unit, middle_iso_assoc, centralRightCross_unitObj,
    ← MonoidalRightAction.comp_actionHomLeft, κ.iso_unit]

/-- The triangle for the unit of `P`. -/
theorem triangle_right (a : A) (m : M) :
    (κ.middle a m (𝟙_ P)).hom ≫ a ⊴ₗ (ρᵣ m).hom = (ρᵣ (a ⊙ₗ m)).hom := by
  rw [← cancel_mono (κ.iso a m).hom]
  simp only [Category.assoc]
  rw [κ.naturality_right, middle_iso_assoc, centralRightCross_unit,
    MonoidalRightAction.actionUnitIso_hom_naturality]

/-- The comparison at the value of the left action crosses it by any morphism that the functor
carries to the half-braiding. -/
theorem iso_crossing (a c : A) (m : M) (s : a ⊗ c ⟶ c ⊗ a)
    (hs : μ F a c ≫ F.map s = (β_ (F.obj a) (F.obj c)).hom ≫ μ F c a) :
    (κ.iso a (c ⊙ₗ m)).hom =
      (αₗ a c m).inv ≫ s ⊵ₗ m ≫ (αₗ c a m).hom ≫ c ⊴ₗ (κ.iso a m).hom ≫
        (κ.middle c m (F.obj a).1).inv := by
  have hδ : F.map s ≫ δ F c a = δ F a c ≫ (β_ (F.obj a) (F.obj c)).hom := by
    have h := congrArg (fun f ↦ δ F a c ≫ f ≫ δ F c a) hs
    simpa using h
  have h := congrArg ((fun f ↦ m ⊴ᵣ Center.Hom.f f)) hδ
  change m ⊴ᵣ ((F.map s).f ≫ (δ F c a).f) =
    m ⊴ᵣ ((δ F a c).f ≫ ((F.obj a).2.β (F.obj c).1).hom) at h
  simp only [MonoidalRightAction.actionHomRight_comp] at h
  rw [← cancel_mono ((κ.iso c m).hom ⊵ᵣ (F.obj a).1), ← κ.naturality_right]
  simp only [middle_inv, Category.assoc, MonoidalRightAction.inv_hom_actionHomLeft,
    Category.comp_id]
  rw [← κ.iso_tensor c a m, reassoc_of% κ.naturality_left]
  have hc : m ⊴ᵣ ((F.obj a).2.β (F.obj c).1).hom ≫ (αᵣ m (F.obj c).1 (F.obj a).1).hom =
      (αᵣ m (F.obj a).1 (F.obj c).1).hom ≫ (centralRightCross F m a (F.obj c).1).hom := by simp
  have ht := κ.iso_tensor a c m =≫ (centralRightCross F m a (F.obj c).1).hom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at ht
  erw [reassoc_of% h, MonoidalRightAction.actionHomRight_comp, Category.assoc, hc]
  exact (Iso.eq_inv_comp _).2 ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ht).symm

/-- The comparison at a tensor product, through the commutation. -/
theorem iso_tensor_middle (a b : A) (m : M) :
    (κ.iso (a ⊗ b) m).hom = (αₗ a b m).hom ≫ a ⊴ₗ (κ.iso b m).hom ≫
      (κ.middle a m (F.obj b).1).inv ≫ (κ.iso a m).hom ⊵ᵣ (F.obj b).1 ≫
        (αᵣ m (F.obj a).1 (F.obj b).1).inv ≫ m ⊴ᵣ (μ F a b).f := by
  have hf : (δ F a b).f ≫ (μ F a b).f = 𝟙 _ :=
    congrArg Center.Hom.f (Functor.Monoidal.δ_μ F a b)
  simp only [middle_inv, Category.assoc, MonoidalRightAction.inv_hom_actionHomLeft_assoc]
  rw [← reassoc_of% κ.iso_tensor a b m]
  refine (((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _))).symm
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans ?_)
  exact (MonoidalRightAction.actionHomRight_comp _ _ _).symm.trans
    ((congrArg (m ⊴ᵣ ·) hf).trans (MonoidalRightAction.actionHomRight_id _ _))

section Linear

variable [Preadditive A] [Linear k A] [Preadditive P] [Linear k P] [Preadditive M] [Linear k M]
  (h₁ : ∀ a : A, IsRightExactLinear k (MonoidalLeftAction.actionLeft M a))
  (h₂ : ∀ m : M, IsRightExactLinear k (MonoidalLeftAction.actionRight A m))
  (h₃ : ∀ p : P, IsRightExactLinear k (MonoidalRightAction.actionRight M p))
  (h₄ : ∀ m : M, IsRightExactLinear k (MonoidalRightAction.actionLeft P m))

/-- Two actions compared through a functor to the centre commute. -/
@[instance_reducible]
noncomputable def bimoduleCategory : BimoduleCategory k A P M where
  left_actionLeft := h₁
  left_actionRight := h₂
  right_actionRight := h₃
  right_actionLeft := h₄
  middle := κ.middle
  middle_naturality_left := κ.middle_naturality_left
  middle_naturality := κ.middle_naturality
  middle_naturality_right := κ.middle_naturality_right
  pentagon_left := κ.pentagon_left
  pentagon_right := κ.pentagon_right
  triangle_left := κ.triangle_left
  triangle_right := κ.triangle_right

variable [BraidedCategory A]

/-- The comparison as a centred structure for `A` acting on itself by the braiding. -/
noncomputable def centeredLeft (hF : ∀ a b, μ F a b ≫ F.map (β_ a b).hom =
      (β_ (F.obj a) (F.obj b)).hom ≫ μ F b a) :
    letI := κ.bimoduleCategory h₁ h₂ h₃ h₄
    CenteredStructure k (DrinfeldCenter.ofBraided A) F M :=
  letI := κ.bimoduleCategory h₁ h₂ h₃ h₄
  { iso := κ.iso
    naturality_left := κ.naturality_left
    naturality_right := κ.naturality_right
    iso_left_action := fun a c m ↦ κ.iso_crossing a c m (β_ a c).hom (hF a c)
    iso_right_action := fun a m d ↦ by
      change _ = (κ.middle a m d).inv ≫ _
      simp [-centralRightCross_hom, ← centralRightCross_hom]
    iso_tensor := fun a b m ↦ by
      change _ = 𝟙 (a ⊗ b) ⊵ₗ m ≫ (αₗ a b m).hom ≫ _ ≫ (κ.middle a m _).inv ≫ _
      rw [κ.iso_tensor_middle, MonoidalLeftAction.id_actionHomLeft, Category.id_comp]
      rfl }

variable {G : A ⥤ DrinfeldCenter P} [G.Monoidal]

/-- A second comparison with the same commutation, as a centred structure for `A` acting on
itself by the inverse braiding. -/
noncomputable def centeredRight (κ' : CentralComparison G M)
    (hκ : ∀ a m p, κ'.middle a m p = κ.middle a m p)
    (hG : ∀ a b, μ G a b ≫ G.map (β_ b a).inv = (β_ (G.obj a) (G.obj b)).hom ≫ μ G b a) :
    letI := κ.bimoduleCategory h₁ h₂ h₃ h₄
    CenteredStructure k (DrinfeldCenter.ofBraidedInv A) G M :=
  letI := κ.bimoduleCategory h₁ h₂ h₃ h₄
  { iso := κ'.iso
    naturality_left := κ'.naturality_left
    naturality_right := κ'.naturality_right
    iso_left_action := fun a c m ↦ by
      refine (κ'.iso_crossing a c m (β_ c a).inv (hG a c)).trans ?_
      rw [hκ]
      rfl
    iso_right_action := fun a m d ↦ by
      change _ = (κ.middle a m d).inv ≫ _
      simp [-centralRightCross_hom, ← centralRightCross_hom, ← hκ]
    iso_tensor := fun a b m ↦ by
      change _ = 𝟙 (a ⊗ b) ⊵ₗ m ≫ (αₗ a b m).hom ≫ _ ≫ (κ.middle a m _).inv ≫ _
      rw [κ'.iso_tensor_middle, hκ, MonoidalLeftAction.id_actionHomLeft, Category.id_comp]
      rfl }

end Linear

end CentralComparison

end Canon
