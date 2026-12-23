import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.Braided
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.Represented
import Canon.Other.Proofs.Lemmas.Category.Rigidity.MonoidalFunctorPairing

/-!
# Free modules over a representing algebra

For the algebra `L` representing the functionals of `H` along `J`, every morphism `H x ⟶ H y` is
that of exactly one module map `J x ⊗ L ⟶ J y ⊗ L`. This is functorial and, when crossings go to
natural crossings, compatible with tensor products, so functors with isomorphic composites with
`H` have monoidally isomorphic composites with `J` and the free module functor.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)

namespace Canon

universe w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

section Functor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D]

/-- The image of inserting a pair of duals behind an object. -/
theorem map_insert_coevaluation (F : C ⥤ D) [F.Monoidal] (z x y y' : C) [ExactPairing y y'] :
    letI := mapExactPairing F y y'
    μ F z x ≫ F.map (z ◁ ((λ_ x).inv ≫ η_ y y' ▷ x ≫ (α_ y y' x).hom) ≫ (α_ z y (y' ⊗ x)).inv) =
      F.obj z ◁ ((λ_ (F.obj x)).inv ≫ η_ (F.obj y) (F.obj y') ▷ F.obj x ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (μ F z y ⊗ₘ μ F y' x) ≫ μ F (z ⊗ y) (y' ⊗ x) := by
  change _ = F.obj z ◁ (_ ≫ (ε F ≫ F.map (η_ y y') ≫ δ F y y') ▷ _ ≫ _) ≫ _
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_leftUnitor_inv, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, tensorHom_def']
  simp

/-- Inserting a pair of duals, moving a morphism along and evaluating is whiskering. -/
theorem insert_coevaluation_comp (Z : D) {X Y : D} (Y' : D) [ExactPairing Y Y'] (u : X ⟶ Y)
    (v : Z ⊗ Y ⟶ 𝟙_ D) :
    Z ◁ ((λ_ X).inv ≫ η_ Y Y' ▷ X ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
      (v ⊗ₘ (Y' ◁ u ≫ ε_ Y Y')) ≫ (λ_ (𝟙_ D)).hom = Z ◁ u ≫ v := by
  calc _ = 𝟙 _ ⊗≫ Z ◁ (η_ Y Y' ▷ X ≫ (Y ⊗ Y') ◁ u) ⊗≫ Z ◁ Y ◁ ε_ Y Y' ⊗≫ v := by
        rw [tensorHom_def']; monoidal
    _ = Z ◁ u ⊗≫ Z ◁ (η_ Y Y' ▷ Y ⊗≫ Y ◁ ε_ Y Y') ⊗≫ v := by
        rw [← whisker_exchange]; monoidal
    _ = Z ◁ u ≫ v := by
        rw [ExactPairing.evaluation_coevaluation'']; monoidal

end Functor

namespace HomRepresentation

open CentralAlgebra FreeModule

variable {k : Type w} [CommSemiring k] {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E]
  {Q : Type u₂} [Category.{v₂} Q] [Preadditive Q] [Linear k Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear k Q] [BraidedCategory Q]
  {T : Type u₃} [Category.{v₃} T] [Preadditive T] [Linear k T] [MonoidalCategory T]
  [MonoidalPreadditive T] [MonoidalLinear k T]
  {J : E ⥤ Q} [J.Monoidal] {H : E ⥤ T} [H.Monoidal] {L : Q} (R : HomRepresentation k J H L)

/-- Whiskering on the left, between values of a monoidal functor. -/
abbrev conjLeft (H : E ⥤ T) [H.Monoidal] (z : E) {x y : E} (u : H.obj x ⟶ H.obj y) :
    H.obj (z ⊗ x) ⟶ H.obj (z ⊗ y) :=
  δ H z x ≫ H.obj z ◁ u ≫ μ H z y

/-- Whiskering on the right, between values of a monoidal functor. -/
abbrev conjRight (H : E ⥤ T) [H.Monoidal] {x y : E} (u : H.obj x ⟶ H.obj y) (z : E) :
    H.obj (x ⊗ z) ⟶ H.obj (y ⊗ z) :=
  δ H x z ≫ u ▷ H.obj z ≫ μ H y z

variable [MonObj L]

/-- A module map between free modules on values of `J` acts as a morphism of values of `H` when it
does so against all functionals. -/
def Acts {x y : E} (f : (⟨J.obj x⟩ : FreeModule (centralOf L)) ⟶ ⟨J.obj y⟩)
    (u : H.obj x ⟶ H.obj y) : Prop :=
  ∀ z (v : H.obj (z ⊗ y) ⟶ 𝟙_ T),
    J.obj z ◁ f.map ≫ (α_ _ _ _).inv ≫ (μ J z y ≫ R.ι _ v) ▷ L ≫ MonObj.mul (X := L) =
      (α_ _ _ _).inv ≫ (μ J z x ≫ R.ι _ (conjLeft H z u ≫ v)) ▷ L ≫ MonObj.mul (X := L)

omit [MonoidalPreadditive Q] [MonoidalLinear k Q] [MonoidalPreadditive T] [MonoidalLinear k T] in
/-- Identities act as identities. -/
theorem acts_id (x : E) : R.Acts (𝟙 (⟨J.obj x⟩ : FreeModule (centralOf L))) (𝟙 (H.obj x)) :=
  fun z v => by
    change J.obj z ◁ 𝟙 _ ≫ _ = _
    simp [conjLeft]

omit [MonoidalPreadditive Q] [MonoidalLinear k Q] [MonoidalPreadditive T] [MonoidalLinear k T] in
/-- The action is functorial. -/
theorem Acts.comp {x y z : E} {f : (⟨J.obj x⟩ : FreeModule (centralOf L)) ⟶ ⟨J.obj y⟩}
    {g : (⟨J.obj y⟩ : FreeModule (centralOf L)) ⟶ ⟨J.obj z⟩} {u : H.obj x ⟶ H.obj y}
    {v : H.obj y ⟶ H.obj z} (hf : R.Acts f u) (hg : R.Acts g v) : R.Acts (f ≫ g) (u ≫ v) :=
  fun a t => by
    change J.obj a ◁ (f.map ≫ g.map) ≫ _ = _
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hg, hf]
    simp [conjLeft]

omit [MonoidalPreadditive Q] [MonoidalLinear k Q] [MonoidalPreadditive T] [MonoidalLinear k T] in
/-- Images act as images. -/
theorem acts_map {x y : E} (h : x ⟶ y) :
    R.Acts ((free (centralOf L)).map (J.map h)) (H.map h) := fun z v => by
  have e : J.obj z ◁ J.map h ≫ μ J z y ≫ R.ι _ v = μ J z x ≫ R.ι _ (conjLeft H z (H.map h) ≫ v) :=
      by
    rw [Functor.LaxMonoidal.μ_natural_right_assoc, R.natural, conjLeft,
      Functor.Monoidal.map_whiskerLeft]
  change J.obj z ◁ (J.map h ▷ L) ≫ _ = _
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, e]

omit [MonoidalPreadditive Q] [MonoidalLinear k Q] [MonoidalPreadditive T] [MonoidalLinear k T] in
/-- The action of a module map is that of its restriction. -/
theorem acts_extend {x y : E} (g : J.obj x ⟶ J.obj y ⊗ L) (u : H.obj x ⟶ H.obj y)
    (h : ∀ z (v : H.obj (z ⊗ y) ⟶ 𝟙_ T),
      J.obj z ◁ g ≫ (α_ _ _ _).inv ≫ (μ J z y ≫ R.ι _ v) ▷ L ≫ MonObj.mul (X := L) =
        μ J z x ≫ R.ι _ (conjLeft H z u ≫ v)) :
    R.Acts (extend (X := (⟨J.obj x⟩ : FreeModule (centralOf L))) (Y := ⟨J.obj y⟩) g) u :=
  fun z v => by
    change J.obj z ◁ (g ▷ L ≫ (α_ _ _ _).hom ≫ J.obj y ◁ MonObj.mul (X := L)) ≫ _ = _
    rw [← h z v]
    set w := μ J z y ≫ R.ι _ v
    calc _ = 𝟙 _ ⊗≫ J.obj z ◁ g ▷ L ⊗≫
          ((J.obj z ⊗ J.obj y) ◁ MonObj.mul (X := L) ≫ w ▷ L) ⊗≫ MonObj.mul (X := L) := by monoidal
      _ = 𝟙 _ ⊗≫ J.obj z ◁ g ▷ L ⊗≫ w ▷ L ▷ L ⊗≫
          ((α_ L L L).hom ≫ L ◁ MonObj.mul (X := L) ≫ MonObj.mul (X := L)) := by
          rw [whisker_exchange]; monoidal
      _ = _ := by rw [← MonObj.mul_assoc]; monoidal

variable (hμ : MonObj.mul (X := L) = R.mul) (hη : MonObj.one (X := L) = R.one)
    (dual : ∀ x : E, ∃ y, Nonempty (ExactPairing x y))

include hμ in
/-- Every morphism of values of `H` is acted by a module map. -/
theorem exists_acts {x y : E} (u : H.obj x ⟶ H.obj y) (y' : E) [ExactPairing y y'] :
    ∃ f : (⟨J.obj x⟩ : FreeModule (centralOf L)) ⟶ ⟨J.obj y⟩, R.Acts f u := by
  let := mapExactPairing J y y'
  let := mapExactPairing H y y'
  let w₀ : H.obj (y' ⊗ x) ⟶ 𝟙_ T := conjLeft H y' u ≫ H.map (ε_ y y') ≫ η H
  let g : J.obj x ⟶ J.obj y ⊗ L := (λ_ _).inv ≫ η_ (J.obj y) (J.obj y') ▷ J.obj x ≫
    (α_ _ _ _).hom ≫ J.obj y ◁ (μ J y' x ≫ R.ι _ w₀)
  refine ⟨_, R.acts_extend g u fun z v => ?_⟩
  have hv : H.map (z ◁ ((λ_ x).inv ≫ η_ y y' ▷ x ≫ (α_ y y' x).hom) ≫ (α_ z y (y' ⊗ x)).inv) ≫
      pair v w₀ = conjLeft H z u ≫ v := by
    rw [← cancel_epi (μ H z x), reassoc_of% map_insert_coevaluation H z x y y']
    simp only [conjLeft, Category.assoc, Functor.Monoidal.μ_δ_assoc, pair]
    rw [← insert_coevaluation_comp (H.obj z) (H.obj y') u (μ H z y ≫ v)]
    simp only [Category.assoc, w₀, tensorHom_comp_tensorHom_assoc,
      Functor.Monoidal.μ_δ_assoc]
    rfl
  calc _ = J.obj z ◁ ((λ_ (J.obj x)).inv ≫ η_ (J.obj y) (J.obj y') ▷ J.obj x ≫
        (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
          ((μ J z y ≫ R.ι _ v) ⊗ₘ (μ J y' x ≫ R.ι _ w₀)) ≫ MonObj.mul (X := L) := by
        simp only [g, tensorHom_def', Category.assoc, MonoidalCategory.whiskerLeft_comp,
          associator_inv_naturality_right_assoc]
    _ = μ J z x ≫
        J.map (z ◁ ((λ_ x).inv ≫ η_ y y' ▷ x ≫ (α_ y y' x).hom) ≫ (α_ z y (y' ⊗ x)).inv) ≫
          R.ι _ (pair v w₀) := by
        rw [hμ, ← tensorHom_comp_tensorHom_assoc, R.ι_tensor_mul,
          reassoc_of% map_insert_coevaluation J z x y y']
    _ = _ := by rw [R.natural, hv]

omit [MonoidalPreadditive Q] [MonoidalLinear k Q] [MonoidalPreadditive T] [MonoidalLinear k T] in
include hη dual in
/-- A module map is determined by its action. -/
theorem Acts.unique {x y : E} {f f' : (⟨J.obj x⟩ : FreeModule (centralOf L)) ⟶ ⟨J.obj y⟩}
    {u : H.obj x ⟶ H.obj y} (h : R.Acts f u) (h' : R.Acts f' u) : f = f' := by
  obtain ⟨y', ⟨_⟩⟩ := dual y
  let := mapExactPairing J y y'
  have e : (μ J y' y ≫ R.ι _ (H.map (ε_ y y') ≫ η H)) = ε_ (J.obj y) (J.obj y') ≫ MonObj.one
      (X := L) := by
    change _ = (μ J y' y ≫ J.map (ε_ y y') ≫ η J) ≫ _
    rw [← R.natural, hη, one]
    simp
  have hf : ∀ g : (⟨J.obj x⟩ : FreeModule (centralOf L)) ⟶ ⟨J.obj y⟩,
      (tensorLeftHomEquiv (J.obj x ⊗ L) (J.obj y) (J.obj y') L).symm g.map =
        J.obj y' ◁ g.map ≫ (α_ _ _ _).inv ≫
          (μ J y' y ≫ R.ι _ (H.map (ε_ y y') ≫ η H)) ▷ L ≫ MonObj.mul (X := L) := fun g => by
    rw [e, comp_whiskerRight, Category.assoc, MonObj.one_mul]
    rfl
  refine FreeModule.hom_ext
    ((tensorLeftHomEquiv (J.obj x ⊗ L) (J.obj y) (J.obj y') L).symm.injective ?_)
  rw [hf, hf, h, h']

include hμ hη dual in
/-- Every morphism of values of `H` is acted by exactly one module map. -/
theorem existsUnique_acts {x y : E} (u : H.obj x ⟶ H.obj y) :
    ∃! f : (⟨J.obj x⟩ : FreeModule (centralOf L)) ⟶ ⟨J.obj y⟩, R.Acts f u := by
  obtain ⟨y', ⟨_⟩⟩ := dual y
  obtain ⟨f, hf⟩ := R.exists_acts hμ u y'
  exact ⟨f, hf, fun g hg => Acts.unique R hη dual hg hf⟩

omit [MonoidalPreadditive Q] [MonoidalLinear k Q] [MonoidalPreadditive T] [MonoidalLinear k T] in
/-- Whiskering on the left is compatible with the action. -/
theorem Acts.whiskerLeft [IsCommMonObj L] (a : E) {x y : E}
    {f : (⟨J.obj x⟩ : FreeModule (centralOf L)) ⟶ ⟨J.obj y⟩} {u : H.obj x ⟶ H.obj y}
    (h : R.Acts f u) :
    R.Acts ((free (centralOf L)).map (δ J a x) ≫ (⟨J.obj a⟩ : FreeModule (centralOf L)) ◁ f ≫
      (free (centralOf L)).map (μ J a y)) (conjLeft H a u) := fun z v => by
  have hu : H.map (α_ z a x).inv ≫ conjLeft H (z ⊗ a) u ≫ H.map (α_ z a y).hom =
      conjLeft H z (conjLeft H a u) := by
    simp only [conjLeft, Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, Functor.Monoidal.μ_δ_assoc]
    calc _ = δ H z (a ⊗ x) ≫ H.obj z ◁ δ H a x ≫ (α_ _ _ _).inv ≫
          (μ H z a ≫ δ H z a) ▷ H.obj x ≫ (H.obj z ⊗ H.obj a) ◁ u ≫ (α_ _ _ _).hom ≫
            H.obj z ◁ μ H a y ≫ μ H z (a ⊗ y) := by
          simp only [comp_whiskerRight, Category.assoc, whisker_exchange_assoc]
      _ = _ := by
          rw [Functor.Monoidal.μ_δ, id_whiskerRight, Category.id_comp,
            associator_naturality_right_assoc, Iso.inv_hom_id_assoc]
  have hy : J.obj z ◁ μ J a y ≫ μ J z (a ⊗ y) ≫ R.ι _ v =
      (α_ _ _ _).inv ≫ μ J z a ▷ J.obj y ≫ μ J (z ⊗ a) y ≫ R.ι _ (H.map (α_ z a y).hom ≫ v) := by
    rw [← R.natural, Functor.LaxMonoidal.associativity_assoc, Iso.inv_hom_id_assoc]
  change J.obj z ◁ (δ J a x ▷ L ≫ ((α_ _ _ _).hom ≫ J.obj a ◁ f.map ≫ (α_ _ _ _).inv) ≫
    μ J a y ▷ L) ≫ _ = _
  calc _ = 𝟙 _ ⊗≫ J.obj z ◁ δ J a x ▷ L ⊗≫ (J.obj z ⊗ J.obj a) ◁ f.map ⊗≫
        (J.obj z ◁ μ J a y ≫ μ J z (a ⊗ y) ≫ R.ι _ v) ▷ L ⊗≫ MonObj.mul (X := L) := by monoidal
    _ = 𝟙 _ ⊗≫ J.obj z ◁ δ J a x ▷ L ⊗≫ ((J.obj z ⊗ J.obj a) ◁ f.map ≫
        μ J z a ▷ (J.obj y ⊗ L)) ⊗≫
        (μ J (z ⊗ a) y ≫ R.ι _ (H.map (α_ z a y).hom ≫ v)) ▷ L ⊗≫ MonObj.mul (X := L) := by
        rw [hy]; monoidal
    _ = 𝟙 _ ⊗≫ J.obj z ◁ δ J a x ▷ L ⊗≫ μ J z a ▷ (J.obj x ⊗ L) ⊗≫
        (J.obj (z ⊗ a) ◁ f.map ≫ (α_ _ _ _).inv ≫
          (μ J (z ⊗ a) y ≫ R.ι _ (H.map (α_ z a y).hom ≫ v)) ▷ L ≫ MonObj.mul (X := L)) := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (J.obj z ◁ δ J a x ≫ (α_ _ _ _).inv ≫ μ J z a ▷ J.obj x ≫ μ J (z ⊗ a) x ≫
        R.ι _ (conjLeft H (z ⊗ a) u ≫ H.map (α_ z a y).hom ≫ v)) ▷ L ⊗≫ MonObj.mul (X := L) := by
        rw [h]; monoidal
    _ = _ := by
        rw [← hu]
        simp only [Category.assoc]
        rw [← R.natural, Functor.Monoidal.map_associator_inv]
        simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
        monoidal

variable [IsCommMonObj L] (b : ∀ x y : E, x ⊗ y ⟶ y ⊗ x) (σ : ∀ x Z, H.obj x ⊗ Z ⟶ Z ⊗ H.obj x)
  (hJ : ∀ x y, μ J x y ≫ J.map (b x y) = (β_ (J.obj x) (J.obj y)).hom ≫ μ J y x)
  (hσ : ∀ x {Z Z'} (f : Z ⟶ Z'), H.obj x ◁ f ≫ σ x Z' = σ x Z ≫ f ▷ H.obj x)
  (hH : ∀ x y, H.map (b x y) ≫ δ H y x = δ H x y ≫ σ x (H.obj y))

include hμ hη dual hJ hσ hH in
/-- Whiskering on the right is compatible with the action. -/
theorem Acts.whiskerRight {x y : E} {f : (⟨J.obj x⟩ : FreeModule (centralOf L)) ⟶ ⟨J.obj y⟩}
    {u : H.obj x ⟶ H.obj y} (h : R.Acts f u) (a : E) :
    R.Acts ((free (centralOf L)).map (δ J x a) ≫ f ▷ (⟨J.obj a⟩ : FreeModule (centralOf L)) ≫
      (free (centralOf L)).map (μ J y a)) (conjRight H u a) := by
  obtain ⟨g, hg, -⟩ := R.existsUnique_acts hμ hη dual (conjRight H u a)
  suffices g = (free (centralOf L)).map (δ J x a) ≫
      f ▷ (⟨J.obj a⟩ : FreeModule (centralOf L)) ≫ (free (centralOf L)).map (μ J y a) from this ▸ hg
  have hb : ∀ z, J.map (b a z) = δ J a z ≫ (β_ (J.obj a) (J.obj z)).hom ≫ μ J z a := fun z => by
    rw [← hJ, Functor.Monoidal.δ_μ_assoc]
  have hHb : H.map (b a x) ≫ conjRight H u a = conjLeft H a u ≫ H.map (b a y) := by
    have hHb' : ∀ z, H.map (b a z) = δ H a z ≫ σ a (H.obj z) ≫ μ H z a := fun z => by
      rw [← reassoc_of% hH, Functor.Monoidal.δ_μ, Category.comp_id]
    simp [hHb', conjLeft, conjRight, reassoc_of% hσ]
  have : IsIso (J.map (b a x)) := by rw [hb]; infer_instance
  refine (cancel_epi ((free (centralOf L)).map (J.map (b a x)))).1 ?_
  refine Acts.unique R hη dual (u := conjLeft H a u ≫ H.map (b a y)) ?_ ?_
  · exact hHb ▸ Acts.comp R (R.acts_map _) hg
  · have e : (free (centralOf L)).map (J.map (b a x)) ≫ (free (centralOf L)).map (δ J x a) ≫
        f ▷ (⟨J.obj a⟩ : FreeModule (centralOf L)) ≫ (free (centralOf L)).map (μ J y a) =
        ((free (centralOf L)).map (δ J a x) ≫ (⟨J.obj a⟩ : FreeModule (centralOf L)) ◁ f ≫
          (free (centralOf L)).map (μ J a y)) ≫ (free (centralOf L)).map (J.map (b a y)) := by
      have n := congrArg FreeModule.Hom.map
        (braid_naturality_right (⟨J.obj a⟩ : FreeModule (centralOf L)) f)
      simp only [FreeModule.comp_map, braid_hom_map] at n
      refine FreeModule.hom_ext ?_
      change J.map (b a x) ▷ L ≫ δ J x a ▷ L ≫
          (f ▷ (⟨J.obj a⟩ : FreeModule (centralOf L))).map ≫ μ J y a ▷ L =
        (δ J a x ▷ L ≫ ((⟨J.obj a⟩ : FreeModule (centralOf L)) ◁ f).map ≫ μ J a y ▷ L) ≫
          J.map (b a y) ▷ L
      calc _ = δ J a x ▷ L ≫ ((β_ (J.obj a) (J.obj x)).hom ▷ L ≫
            (f ▷ (⟨J.obj a⟩ : FreeModule (centralOf L))).map) ≫ μ J y a ▷ L := by
            rw [hb, comp_whiskerRight, comp_whiskerRight]
            simp only [Category.assoc]
            rw [← comp_whiskerRight_assoc (μ J x a), Functor.Monoidal.μ_δ, id_whiskerRight,
              Category.id_comp]
        _ = δ J a x ▷ L ≫ (((⟨J.obj a⟩ : FreeModule (centralOf L)) ◁ f).map ≫
            (β_ (J.obj a) (J.obj y)).hom ▷ L) ≫ μ J y a ▷ L :=
            congrArg (fun t => δ J a x ▷ L ≫ t ≫ μ J y a ▷ L) n.symm
        _ = _ := by
            rw [hb, comp_whiskerRight, comp_whiskerRight]
            simp only [Category.assoc]
            rw [← comp_whiskerRight_assoc (μ J a y), Functor.Monoidal.μ_δ, id_whiskerRight,
              Category.id_comp]
    exact e.symm ▸ Acts.comp R (Acts.whiskerLeft R a h) (R.acts_map (b a y))

variable {B : Type u₄} [Category.{v₄} B] [MonoidalCategory B] {K₁ K₂ : B ⥤ E} [K₁.Monoidal]
  [K₂.Monoidal]

include hμ hη dual hJ hσ hH in
/-- Functors with monoidally isomorphic composites with `H` have monoidally isomorphic composites
with `J` and the free module functor. -/
theorem exists_monoidal_natIso (i : K₁ ⋙ H ≅ K₂ ⋙ H) [NatTrans.IsMonoidal i.hom] :
    ∃ θ : K₁ ⋙ J ⋙ free (centralOf L) ≅ K₂ ⋙ J ⋙ free (centralOf L),
      NatTrans.IsMonoidal θ.hom := by
  choose Ψ hΨ hu using fun (a : B) => R.existsUnique_acts hμ hη dual (i.hom.app a)
  choose Φ hΦ hv using fun (a : B) => R.existsUnique_acts hμ hη dual (i.inv.app a)
  have map : ∀ {a c : E} (h : a ⟶ c),
      R.Acts ((J ⋙ free (centralOf L)).map h) (H.map h) := fun h => R.acts_map h
  let θ : K₁ ⋙ J ⋙ free (centralOf L) ≅ K₂ ⋙ J ⋙ free (centralOf L) :=
    NatIso.ofComponents
      (fun a => ⟨Ψ a, Φ a,
        Acts.unique R hη dual ((i.hom_inv_id_app a) ▸ Acts.comp R (hΨ a) (hΦ a)) (R.acts_id _),
        Acts.unique R hη dual ((i.inv_hom_id_app a) ▸ Acts.comp R (hΦ a) (hΨ a)) (R.acts_id _)⟩)
      fun {a c} h => Acts.unique R hη dual
        ((i.hom.naturality h) ▸ Acts.comp R (map (K₁.map h)) (hΨ c))
        (Acts.comp R (hΨ a) (map (K₂.map h)))
  refine ⟨θ, ⟨?_, fun a c => ?_⟩⟩
  · have hi := NatTrans.IsMonoidal.unit (τ := i.hom)
    simp only [Functor.LaxMonoidal.comp_ε, Category.assoc, cancel_epi] at hi
    have key : (free (centralOf L)).map (J.map (ε K₁)) ≫ Ψ (𝟙_ B) =
        (free (centralOf L)).map (J.map (ε K₂)) :=
      Acts.unique R hη dual (hi ▸ Acts.comp R (map (ε K₁)) (hΨ _)) (map (ε K₂))
    simp only [Functor.LaxMonoidal.comp_ε, Functor.comp_map, Category.assoc]
    exact congrArg (ε (free (centralOf L)) ≫ _ ≫ ·) key
  · have hi := NatTrans.IsMonoidal.tensor (τ := i.hom) a c
    have hi' : H.map (μ K₁ a c) ≫ i.hom.app (a ⊗ c) =
        (conjRight H (i.hom.app a) (K₁.obj c) ≫ conjLeft H (K₂.obj a) (i.hom.app c)) ≫
          H.map (μ K₂ a c) := by
      simp only [Functor.LaxMonoidal.comp_μ, Category.assoc] at hi
      rw [← cancel_epi (μ H (K₁.obj a) (K₁.obj c)), hi]
      simp [conjRight, conjLeft, tensorHom_def]
    have key : (free (centralOf L)).map (J.map (μ K₁ a c)) ≫ Ψ (a ⊗ c) = _ :=
      Acts.unique R hη dual (hi' ▸ Acts.comp R (map (μ K₁ a c)) (hΨ (a ⊗ c)))
        (Acts.comp R (Acts.comp R (Acts.whiskerRight R hμ hη dual b σ hJ hσ hH (hΨ a) (K₁.obj c))
          (Acts.whiskerLeft R (K₂.obj a) (hΨ c))) (map (μ K₂ a c)))
    simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_map, Category.assoc]
    refine (congrArg (μ (free (centralOf L)) (J.obj (K₁.obj a)) (J.obj (K₁.obj c)) ≫ _ ≫ ·)
      key).trans ?_
    refine FreeModule.hom_ext ?_
    change 𝟙 _ ≫ μ J _ _ ▷ L ≫ ((δ J _ _ ▷ L ≫ _ ≫ μ J _ _ ▷ L) ≫
      (δ J _ _ ▷ L ≫ _ ≫ μ J _ _ ▷ L)) ≫ _ =
        ((Ψ a ▷ (⟨J.obj (K₁.obj c)⟩ : FreeModule (centralOf L))).map ≫
          ((⟨J.obj (K₂.obj a)⟩ : FreeModule (centralOf L)) ◁ Ψ c).map) ≫ 𝟙 _ ≫ _ ≫ _
    simp only [Category.assoc]
    rw [← comp_whiskerRight_assoc (μ J (K₁.obj a) (K₁.obj c)), Functor.Monoidal.μ_δ,
      id_whiskerRight, Category.id_comp, Category.id_comp,
      ← comp_whiskerRight_assoc (μ J (K₂.obj a) (K₁.obj c)), Functor.Monoidal.μ_δ,
      id_whiskerRight, Category.id_comp]
    simp
    rfl

end HomRepresentation

end Canon
