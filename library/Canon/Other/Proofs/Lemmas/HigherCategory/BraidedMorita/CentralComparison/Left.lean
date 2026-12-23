import Canon.Other.Proofs.Category.Center.QuantumDouble
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Centered
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Horizontal.Crossing

/-!
# Bimodules from comparisons along central functors, acting from the left

A left action of `P` and a right action of a braided category `A` on `M`, compared through a
central functor `A ⥤ Z(P)`, make `M` a bimodule category centred for that functor and for any
second one compared compatibly. This is how a category with a left action of a central algebra
becomes a bimodule into the identity central algebra.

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
  (M : Type u₃) [Category.{v₃} M] [MonoidalLeftAction P M] [MonoidalRightAction A M]

/-- A comparison of a left action through a functor to the centre with a right action, natural in
both variables and multiplicative up to the half-braidings of the images. -/
structure LeftCentralComparison where
  /-- The comparison of the two actions of an object. -/
  iso (a : A) (m : M) : (F.obj a).1 ⊙ₗ m ≅ m ⊙ᵣ a
  naturality_left {a a' : A} (f : a ⟶ a') (m : M) :
    (F.map f).f ⊵ₗ m ≫ (iso a' m).hom = (iso a m).hom ≫ m ⊴ᵣ f
  naturality_right (a : A) {m m' : M} (g : m ⟶ m') :
    (F.obj a).1 ⊴ₗ g ≫ (iso a m').hom = (iso a m).hom ≫ g ⊵ᵣ a
  iso_unit (m : M) :
    (iso (𝟙_ A) m).hom ≫ (ρᵣ m).hom = (η F).f ⊵ₗ m ≫ (λₗ m).hom
  iso_tensor (a b : A) (m : M) :
    (iso (a ⊗ b) m).hom ≫ (αᵣ m a b).hom =
      ((δ F a b).f ⊵ₗ m ≫ (αₗ (F.obj a).1 (F.obj b).1 m).hom) ≫
        (centralLeftCross F b (F.obj a).1 m).inv ≫ (iso b ((F.obj a).1 ⊙ₗ m)).hom ≫
          (iso a m).hom ⊵ᵣ b

variable {M}

omit [MonoidalCategory A] [F.Monoidal] [MonoidalRightAction A M] in
/-- Two central objects acting from the left cross an acting object in either order. -/
theorem centralLeftCross_cross (a b : A) (c : P) (m : M) :
    (F.obj a).1 ⊴ₗ (centralLeftCross F b c m).hom ≫
        (centralLeftCross F a c ((F.obj b).1 ⊙ₗ m)).hom ≫
          c ⊴ₗ (centralLeftCross F b (F.obj a).1 m).inv =
      (centralLeftCross F b (F.obj a).1 (c ⊙ₗ m)).inv ≫
        (F.obj b).1 ⊴ₗ (centralLeftCross F a c m).hom ≫
          (centralLeftCross F b c ((F.obj a).1 ⊙ₗ m)).hom := by
  have h₁ := centralLeftCross_naturality_middle F b ((F.obj a).2.β c).hom m
  have h₂ := centralLeftCross_tensor F b c (F.obj a).1 m
  have h₃ := centralLeftCross_tensor F b (F.obj a).1 c m
  rw [← cancel_epi (centralLeftCross F b (F.obj a).1 (c ⊙ₗ m)).hom, ← cancel_mono
    (c ⊴ₗ (centralLeftCross F b (F.obj a).1 m).hom)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, MonoidalLeftAction.actionHomRight_inv_hom,
    Category.comp_id]
  rw [← cancel_epi ((F.obj b).1 ⊴ₗ (αₗ (F.obj a).1 c m).hom)]
  simp only [centralLeftCross_hom F a c, MonoidalLeftAction.actionHomRight_comp, Category.assoc,
    MonoidalLeftAction.actionHomRight_hom_inv_assoc]
  rw [← reassoc_of% h₃, ← h₂, Iso.hom_inv_id_assoc, reassoc_of% h₁]

/-- Two squares around a crossing give the crossing. -/
theorem crossing_square {E : Type*} [Category E] {X X' U U' W W' R T T' Q : E} {e : X ⟶ R}
    {r : R ≅ T} {d : X ⟶ U} {α : U ≅ W} {x : W ⟶ Q} {Q' : E} {y : Q ⟶ Q'} {z : Q' ⟶ T}
    {R' : E} {e' : X' ⟶ R'} {r' : R' ⟶ T'} {d' : X' ⟶ U'} {α' : U' ≅ W'} {c : W ≅ W'}
    {t : W ⟶ T'} {f : X ⟶ X'} {g : R ⟶ R'} {b : U ⟶ U'}
    (h₁ : e ≫ r.hom = (d ≫ α.hom) ≫ x ≫ y ≫ z) (h₂ : e' ≫ r' = (d' ≫ α'.hom) ≫ c.inv ≫ t)
    (h₃ : f ≫ e' = e ≫ g) (h₄ : f ≫ d' = d ≫ b) (hb : α.inv ≫ b ≫ α'.hom = c.hom) :
    d ≫ α.hom ≫ t = d ≫ α.hom ≫ x ≫ y ≫ z ≫ r.inv ≫ g ≫ r' := by
  simp only [Category.assoc] at h₁ h₂
  rw [← reassoc_of% h₁, Iso.hom_inv_id_assoc, ← reassoc_of% h₃, h₂, reassoc_of% h₄,
    reassoc_of% ((Iso.inv_comp_eq α).1 hb), Iso.hom_inv_id_assoc]

namespace LeftCentralComparison

variable {F} (κ : LeftCentralComparison F M)

/-- The commutation of the two actions: move to the left, past the object, and back. -/
@[simps]
noncomputable def middle (c : P) (m : M) (a : A) : (c ⊙ₗ m) ⊙ᵣ a ≅ c ⊙ₗ (m ⊙ᵣ a) where
  hom := (κ.iso a (c ⊙ₗ m)).inv ≫ (centralLeftCross F a c m).hom ≫ c ⊴ₗ (κ.iso a m).hom
  inv := c ⊴ₗ (κ.iso a m).inv ≫ (centralLeftCross F a c m).inv ≫ (κ.iso a (c ⊙ₗ m)).hom
  hom_inv_id := by simp [-centralLeftCross_hom]
  inv_hom_id := by simp [-centralLeftCross_hom]

/-- The comparison followed by the commutation. -/
@[reassoc]
theorem iso_middle (c : P) (m : M) (a : A) :
    (κ.iso a (c ⊙ₗ m)).hom ≫ (κ.middle c m a).hom =
      (centralLeftCross F a c m).hom ≫ c ⊴ₗ (κ.iso a m).hom := by
  simp [-centralLeftCross_hom]

/-- The commutation is natural in the object of `P`. -/
theorem middle_naturality_left {c c' : P} (f : c ⟶ c') (m : M) (a : A) :
    (f ⊵ₗ m) ⊵ᵣ a ≫ (κ.middle c' m a).hom = (κ.middle c m a).hom ≫ f ⊵ₗ (m ⊙ᵣ a) := by
  rw [← cancel_epi (κ.iso a (c ⊙ₗ m)).hom, ← reassoc_of% κ.naturality_right, iso_middle,
    iso_middle_assoc, reassoc_of% (centralLeftCross_naturality_middle F a f m),
    MonoidalLeftAction.action_exchange]

/-- The commutation is natural in the object of `M`. -/
theorem middle_naturality (c : P) {m m' : M} (g : m ⟶ m') (a : A) :
    (c ⊴ₗ g) ⊵ᵣ a ≫ (κ.middle c m' a).hom = (κ.middle c m a).hom ≫ c ⊴ₗ (g ⊵ᵣ a) := by
  rw [← cancel_epi (κ.iso a (c ⊙ₗ m)).hom, ← reassoc_of% κ.naturality_right, iso_middle,
    iso_middle_assoc, ← MonoidalLeftAction.actionHomRight_comp,
    reassoc_of% (centralLeftCross_naturality_right F a c g), ← κ.naturality_right,
    MonoidalLeftAction.actionHomRight_comp]

/-- The commutation is natural in the object of `A`. -/
theorem middle_naturality_right (c : P) (m : M) {a a' : A} (f : a ⟶ a') :
    (c ⊙ₗ m) ⊴ᵣ f ≫ (κ.middle c m a').hom = (κ.middle c m a).hom ≫ c ⊴ₗ (m ⊴ᵣ f) := by
  rw [← cancel_epi (κ.iso a (c ⊙ₗ m)).hom, ← reassoc_of% κ.naturality_left, iso_middle,
    iso_middle_assoc, reassoc_of% (centralLeftCross_naturality_left F f c m),
    ← MonoidalLeftAction.actionHomRight_comp, κ.naturality_left,
    MonoidalLeftAction.actionHomRight_comp]

/-- The pentagon with two objects of `P`. -/
theorem pentagon_left (c c' : P) (m : M) (a : A) :
    (κ.middle (c ⊗ c') m a).hom ≫ (αₗ c c' (m ⊙ᵣ a)).hom =
      (αₗ c c' m).hom ⊵ᵣ a ≫ (κ.middle c (c' ⊙ₗ m) a).hom ≫ c ⊴ₗ (κ.middle c' m a).hom := by
  rw [← cancel_epi (κ.iso a ((c ⊗ c') ⊙ₗ m)).hom, iso_middle_assoc,
    ← reassoc_of% κ.naturality_right, iso_middle_assoc,
    ← MonoidalLeftAction.actionHomRight_comp, iso_middle, MonoidalLeftAction.actionHomRight_comp,
    ← reassoc_of% (centralLeftCross_tensor F a c c' m)]
  simp [-centralLeftCross_hom]

/-- The pentagon with two objects of `A`. -/
theorem pentagon_right (c : P) (m : M) (a b : A) :
    (κ.middle c m (a ⊗ b)).hom ≫ c ⊴ₗ (αᵣ m a b).hom =
      (αᵣ (c ⊙ₗ m) a b).hom ≫ (κ.middle c m a).hom ⊵ᵣ b ≫ (κ.middle c (m ⊙ᵣ a) b).hom := by
  rw [← cancel_epi (κ.iso (a ⊗ b) (c ⊙ₗ m)).hom, iso_middle_assoc,
    ← MonoidalLeftAction.actionHomRight_comp, κ.iso_tensor a b m]
  simp only [MonoidalLeftAction.actionHomRight_comp]
  rw [reassoc_of% (centralLeftCross_tensorObj F a b c m), reassoc_of% (κ.iso_tensor a b (c ⊙ₗ m)),
    ← MonoidalRightAction.comp_actionHomLeft_assoc, iso_middle,
    MonoidalRightAction.comp_actionHomLeft_assoc, ← reassoc_of% (κ.naturality_right b),
    κ.middle_naturality c, iso_middle_assoc,
    reassoc_of% (centralLeftCross_cross F a b c m)]

/-- The triangle for the unit of `P`. -/
theorem triangle_left (m : M) (a : A) :
    (κ.middle (𝟙_ P) m a).hom ≫ (λₗ (m ⊙ᵣ a)).hom = (λₗ m).hom ⊵ᵣ a := by
  rw [← cancel_epi (κ.iso a (𝟙_ P ⊙ₗ m)).hom, iso_middle_assoc, ← κ.naturality_right,
    ← MonoidalLeftAction.actionUnitIso_hom_naturality, reassoc_of% (centralLeftCross_unit F a m)]

/-- The triangle for the unit of `A`. -/
theorem triangle_right (c : P) (m : M) :
    (κ.middle c m (𝟙_ A)).hom ≫ c ⊴ₗ (ρᵣ m).hom = (ρᵣ (c ⊙ₗ m)).hom := by
  rw [← cancel_epi (κ.iso (𝟙_ A) (c ⊙ₗ m)).hom, iso_middle_assoc,
    ← MonoidalLeftAction.actionHomRight_comp, κ.iso_unit, κ.iso_unit, centralLeftCross_unitObj]

/-- The comparison at a tensor product, through the commutation. -/
theorem iso_tensor_middle (a b : A) (m : M) :
    (κ.iso (a ⊗ b) m).hom = (δ F a b).f ⊵ₗ m ≫ (αₗ (F.obj a).1 (F.obj b).1 m).hom ≫
      (F.obj a).1 ⊴ₗ (κ.iso b m).hom ≫ (κ.middle (F.obj a).1 m b).inv ≫
        (κ.iso a m).hom ⊵ᵣ b ≫ (αᵣ m a b).inv := by
  rw [← cancel_mono (αᵣ m a b).hom, κ.iso_tensor a b m]
  simp [-centralLeftCross_hom]

/-- The comparison at the value of the right action crosses it by any morphism that the functor
carries to the half-braiding. -/
theorem iso_crossing (a d : A) (m : M) (s : a ⊗ d ⟶ d ⊗ a)
    (hs : μ F a d ≫ F.map s = (β_ (F.obj a) (F.obj d)).hom ≫ μ F d a) :
    (κ.iso a (m ⊙ᵣ d)).hom =
      (κ.middle (F.obj a).1 m d).inv ≫ (κ.iso a m).hom ⊵ᵣ d ≫
        (αᵣ m a d).inv ≫ m ⊴ᵣ s ≫ (αᵣ m d a).hom := by
  have hδ : F.map s ≫ δ F d a = δ F a d ≫ (β_ (F.obj a) (F.obj d)).hom := by
    have h := congrArg (fun f ↦ δ F a d ≫ f ≫ δ F d a) hs
    simpa using h
  have h := congrArg (fun f ↦ Center.Hom.f f ⊵ₗ m) hδ
  change ((F.map s).f ≫ (δ F d a).f) ⊵ₗ m =
    ((δ F a d).f ≫ ((F.obj a).2.β (F.obj d).1).hom) ⊵ₗ m at h
  simp only [MonoidalLeftAction.comp_actionHomLeft] at h
  rw [← cancel_epi ((F.obj a).1 ⊴ₗ (κ.iso d m).hom), κ.naturality_right]
  simp only [middle_inv, Category.assoc, MonoidalLeftAction.actionHomRight_hom_inv_assoc]
  have : IsIso (δ F a d).f := ⟨(μ F a d).f,
    congrArg Center.Hom.f (Functor.Monoidal.δ_μ F a d),
    congrArg Center.Hom.f (Functor.Monoidal.μ_δ F a d)⟩
  rw [← cancel_epi (αₗ (F.obj a).1 (F.obj d).1 m).hom]
  refine (cancel_epi ((δ F a d).f ⊵ₗ m)).1 ?_
  exact crossing_square (κ.iso_tensor a d m) (κ.iso_tensor d a m) (κ.naturality_left s m)
    (h.trans (MonoidalLeftAction.comp_actionHomLeft _ _ _))
    (centralLeftCross_hom F a (F.obj d).1 m).symm

section Linear

variable [Preadditive A] [Linear k A] [Preadditive P] [Linear k P] [Preadditive M] [Linear k M]
  (h₁ : ∀ c : P, IsRightExactLinear k (MonoidalLeftAction.actionLeft M c))
  (h₂ : ∀ m : M, IsRightExactLinear k (MonoidalLeftAction.actionRight P m))
  (h₃ : ∀ a : A, IsRightExactLinear k (MonoidalRightAction.actionRight M a))
  (h₄ : ∀ m : M, IsRightExactLinear k (MonoidalRightAction.actionLeft A m))

/-- Two actions compared through a functor to the centre commute. -/
@[instance_reducible]
noncomputable def bimoduleCategory : BimoduleCategory k P A M where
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
    CenteredStructure k F (DrinfeldCenter.ofBraided A) M :=
  letI := κ.bimoduleCategory h₁ h₂ h₃ h₄
  { iso := κ.iso
    naturality_left := κ.naturality_left
    naturality_right := κ.naturality_right
    iso_left_action := fun a c m ↦ by
      change _ = _ ≫ _ ≫ _ ≫ _ ≫ (κ.middle c m a).inv
      simp only [middle_inv]
      erw [MonoidalLeftAction.actionHomRight_hom_inv_assoc]
      exact ((centralLeftCross F a c m).hom_inv_id_assoc _).symm.trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))
    iso_right_action := fun a m d ↦ κ.iso_crossing a d m (β_ a d).hom (hF a d)
    iso_tensor := fun a b m ↦ by
      change _ = _ ≫ _ ≫ _ ≫ (κ.middle _ m _).inv ≫ _ ≫ _ ≫ m ⊴ᵣ 𝟙 (a ⊗ b)
      rw [κ.iso_tensor_middle, MonoidalRightAction.actionHomRight_id]
      erw [Category.comp_id]
      rfl }

variable {G : A ⥤ DrinfeldCenter P} [G.Monoidal]

/-- A second comparison with the same commutation, as a centred structure for `A` acting on
itself by the inverse braiding. -/
noncomputable def centeredRight (κ' : LeftCentralComparison G M)
    (hκ : ∀ c m a, κ'.middle c m a = κ.middle c m a)
    (hG : ∀ a b, μ G a b ≫ G.map (β_ b a).inv = (β_ (G.obj a) (G.obj b)).hom ≫ μ G b a) :
    letI := κ.bimoduleCategory h₁ h₂ h₃ h₄
    CenteredStructure k G (DrinfeldCenter.ofBraidedInv A) M :=
  letI := κ.bimoduleCategory h₁ h₂ h₃ h₄
  { iso := κ'.iso
    naturality_left := κ'.naturality_left
    naturality_right := κ'.naturality_right
    iso_left_action := fun a c m ↦ by
      change _ = _ ≫ _ ≫ _ ≫ _ ≫ (κ.middle c m a).inv
      simp only [← hκ, middle_inv]
      erw [MonoidalLeftAction.actionHomRight_hom_inv_assoc]
      exact ((centralLeftCross G a c m).hom_inv_id_assoc _).symm.trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))
    iso_right_action := fun a m d ↦ by
      refine (κ'.iso_crossing a d m (β_ d a).inv (hG a d)).trans ?_
      rw [hκ]
      rfl
    iso_tensor := fun a b m ↦ by
      change _ = _ ≫ _ ≫ _ ≫ (κ.middle _ m _).inv ≫ _ ≫ _ ≫ m ⊴ᵣ 𝟙 (a ⊗ b)
      rw [κ'.iso_tensor_middle, hκ, MonoidalRightAction.actionHomRight_id]
      erw [Category.comp_id]
      rfl }

end Linear

end LeftCentralComparison

end Canon
