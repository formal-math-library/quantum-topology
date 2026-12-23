import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.Existence
import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.Inherit
import Canon.Other.Proofs.Lemmas.Category.Fusion.Embedding
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.TensorAlgebra

/-!
# Gluing two categories along a common subcategory

For fully faithful braided functors `K₁ : B ⥤ C₁` and `K₂ : B ⥤ C₂` of categories with positive
dimensions, the two factors of `C₁ ⊠ C₂ʳᵉᵛ` and its algebra representing the functionals on pairs
from `B` have the properties collected in `Canon.IsGluing`: the multiplicities and Hopf links of
the algebra, and the identification of the two copies of `B` over it.

## Main statements

* `Canon.exists_isGluing`
* `Canon.MinimalModularExtension.exists_isGluing`
-/

open CategoryTheory MonoidalCategory Limits ExactPairing
open Functor.LaxMonoidal (ε μ)

namespace Canon

universe v v₁ v₂ v₃ u u₁ u₂ u₃

open CentralAlgebra (centralOf)

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B] [BraidedCategory B]
  [IsFusionCategory ℂ B]
  {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear ℂ C₁] [MonoidalCategory C₁]
  [MonoidalPreadditive C₁] [MonoidalLinear ℂ C₁] [RigidCategory C₁] [BraidedCategory C₁]
  [RibbonCategory C₁] [IsFusionCategory ℂ C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear ℂ C₂] [MonoidalCategory C₂]
  [MonoidalPreadditive C₂] [MonoidalLinear ℂ C₂] [RigidCategory C₂] [BraidedCategory C₂]
  [RibbonCategory C₂] [IsFusionCategory ℂ C₂]
  {Q : Type u₃} [Category.{v₃} Q] [Abelian Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [RigidCategory Q] [BraidedCategory Q]
  [RibbonCategory Q] [IsFusionCategory ℂ Q]

open scoped MonObj in
/-- The properties of the two factors `J₁`, `J₂` of `C₁ ⊠ C₂ʳᵉᵛ` and of the algebra `L` gluing
the images of `B` under `K₁` and `K₂`, with `e` the bijection of pairs of simple classes with the
simple classes of the product and `t` the counit of `L`. -/
structure IsGluing (K₁ : B ⥤ C₁) [K₁.Braided] (K₂ : B ⥤ C₂) [K₂.Braided] (J₁ : C₁ ⥤ Q)
    [J₁.Monoidal] (J₂ : C₂ ⥤ Q) [J₂.Monoidal]
    (e : SimpleClass C₁ × SimpleClass C₂ ≃ SimpleClass Q) (L : Q) [MonObj L] [IsCommMonObj L]
    [ExactPairing L L] (t : L ⟶ 𝟙_ Q) : Prop where
  /-- The dimensions of the product are positive. -/
  pos : HasPositiveDimensions Q
  /-- The second functor reverses the braiding. -/
  map_braiding_inv : ∀ x y : C₂,
    Functor.LaxMonoidal.μ J₂ x y ≫ J₂.map (β_ y x).inv =
      (β_ (J₂.obj x) (J₂.obj y)).hom ≫ Functor.LaxMonoidal.μ J₂ y x
  /-- The images of the two functors centralize each other. -/
  centralizes : ∀ (x : C₁) (y : C₂), Centralizes (J₁.obj x) (J₂.obj y)
  /-- The simple objects of the product are the products of simple objects. -/
  rep_iso : ∀ p, Nonempty ((e p).rep ≅ J₁.obj p.1.rep ⊗ J₂.obj p.2.rep)
  /-- The twists are the ratios of the twists. -/
  twist_eq : ∀ p, twistScalar ℂ (e p).rep = twistScalar ℂ p.1.rep * (twistScalar ℂ p.2.rep)⁻¹
  /-- The algebra is connected. -/
  finrank_hom_unit : Module.finrank ℂ (𝟙_ Q ⟶ L) = 1
  /-- The counit splits the unit. -/
  one_comp : η[L] ≫ t = 𝟙 (𝟙_ Q)
  /-- The algebra is self-dual by the counit of its product. -/
  evaluation_eq : ε_ L L = μ[L] ≫ t
  /-- The twist of the algebra is trivial. -/
  twist_algebra : (RibbonCategory.twist L).hom = 𝟙 L
  /-- The algebra is separable. -/
  separable : IsSeparableAlgebraObject L
  /-- The first factor meets the algebra in the unit alone. -/
  iso_unit_left : ∀ (x : C₁), Simple x → ∀ g : J₁.obj x ⟶ L, g ≠ 0 → Nonempty (x ≅ 𝟙_ C₁)
  /-- The second factor meets the algebra in the unit alone. -/
  iso_unit_right : ∀ (y : C₂), Simple y → ∀ g : J₂.obj y ⟶ L, g ≠ 0 → Nonempty (y ≅ 𝟙_ C₂)
  /-- The constituents of the algebra are products of objects from `B`. -/
  essImage_of_multiplicity_ne_zero : ∀ p, multiplicity ℂ L (e p) ≠ 0 →
    K₁.essImage p.1.rep ∧ K₂.essImage p.2.rep
  /-- The Hopf links with the algebra pair the rows of the two S-matrices along `B`. -/
  hopfLink_eq : ∀ [Fintype (SimpleClass B)], ∀ p, hopfLinkScalar ℂ (e p).rep L =
    ∑ b : SimpleClass B, hopfLinkScalar ℂ p.1.rep (K₁.obj b.rep) *
      starRingEnd ℂ (hopfLinkScalar ℂ p.2.rep (K₂.obj (GrothendieckRing.dualClass ℂ b).rep))
  /-- Over the algebra the two copies of `B` agree monoidally. -/
  exists_free_natIso : ∃ θ : K₁ ⋙ J₁ ⋙ FreeModule.free (centralOf L) ≅
    K₂ ⋙ J₂ ⋙ FreeModule.free (centralOf L), NatTrans.IsMonoidal θ.hom

/-- Over the gluing algebra the images of an object of `B` give isomorphic free modules. -/
theorem IsGluing.nonempty_free_iso {K₁ : B ⥤ C₁} [K₁.Braided] {K₂ : B ⥤ C₂} [K₂.Braided]
    {J₁ : C₁ ⥤ Q} [J₁.Monoidal] {J₂ : C₂ ⥤ Q} [J₂.Monoidal]
    {e : SimpleClass C₁ × SimpleClass C₂ ≃ SimpleClass Q} {L : Q} [MonObj L] [IsCommMonObj L]
    [ExactPairing L L] {t : L ⟶ 𝟙_ Q} (h : IsGluing K₁ K₂ J₁ J₂ e L t) (b : B) :
    Nonempty ((⟨J₁.obj (K₁.obj b)⟩ : FreeModule (centralOf L)) ≅ ⟨J₂.obj (K₂.obj b)⟩) :=
  let ⟨θ, _⟩ := h.exists_free_natIso
  ⟨θ.app b⟩

namespace GluingData

omit [BraidedCategory B] in
/-- A simple object with a nonzero morphism to an image is the image of a simple class. -/
theorem exists_iso_obj_rep {D : Type*} [Category D] [Abelian D] [Linear ℂ D]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RigidCategory D]
    [IsFusionCategory ℂ D] (K : B ⥤ D) [K.Additive] [K.Linear ℂ] [K.Full] [K.Faithful] {z : D}
    [Simple z] {b : B} (h : z ⟶ K.obj b) (hh : h ≠ 0) :
    ∃ a : SimpleClass B, Nonempty (z ≅ K.obj a.rep) := by
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := D)
  have hm : multiplicity ℂ (K.obj b) (SimpleClass.mk z) ≠ 0 := by
    rw [multiplicity_eq_finrank_hom, ← pos_iff_ne_zero, Module.finrank_pos_iff_exists_ne_zero]
    obtain ⟨i⟩ := SimpleClass.rep_mk z
    exact ⟨i.hom ≫ h, fun h0 => hh (by simpa using congrArg (i.inv ≫ ·) h0)⟩
  obtain ⟨a, ha, -⟩ := exists_eq_simpleImage (k := ℂ) K hm
  exact ⟨a, ⟨(SimpleClass.rep_mk z).some.symm ≪≫ eqToIso (congrArg SimpleClass.rep ha) ≪≫
    (nonempty_simpleImage_rep_iso (k := ℂ) K a).some⟩⟩

variable (G : C₁ × Reversed C₂ ⥤ Q) [G.Monoidal]

/-- The first factor `x ↦ x ⊠ 𝟙`. -/
abbrev leftImage : C₁ ⥤ Q :=
  firstFactor C₁ (Reversed C₂) ⋙ G

/-- The second factor `y ↦ 𝟙 ⊠ y`, on `C₂` with its own braiding. -/
abbrev rightImage : C₂ ⥤ Q :=
  (Reversed.lift (𝟭 C₂) ⋙ secondFactor C₁ (Reversed C₂)) ⋙ G

variable {G} (hG : IsRibbonDeligneProduct ℂ G)

include hG

omit [IsFusionCategory ℂ C₁] [IsFusionCategory ℂ C₂] [IsFusionCategory ℂ Q] in
/-- The factors are linear. -/
theorem linear_images : ((leftImage G).Additive ∧ (leftImage G).Linear ℂ) ∧
    (rightImage G).Additive ∧ (rightImage G).Linear ℂ := by
  obtain ⟨ha, hl, -⟩ :=
    hG.isDeligneProduct.isRightExactBilinear.rightExactLinear_right (𝟙_ (Reversed C₂))
  obtain ⟨ha', hl', -⟩ :=
    hG.isDeligneProduct.isRightExactBilinear.rightExactLinear_left (𝟙_ C₁)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact ⟨fun {x y f g} => ha.map_add (f := f) (g := g)⟩
  · exact ⟨fun {x y} f c => hl.map_smul f c⟩
  · exact ⟨fun {x y f g} => ha'.map_add (X := (x : Reversed C₂)) (Y := (y : Reversed C₂))
      (f := f) (g := g)⟩
  · exact ⟨fun {x y} f c => hl'.map_smul (X := (x : Reversed C₂)) (Y := (y : Reversed C₂)) f c⟩

omit [IsFusionCategory ℂ C₁] [IsFusionCategory ℂ C₂] [IsFusionCategory ℂ Q] in
/-- A functor to pairs that respects a crossing gives one to the product that does. -/
theorem comp_map_braiding {A : Type*} [Category A] [MonoidalCategory A]
    (F : A ⥤ C₁ × Reversed C₂) [F.Monoidal] {X Y : A} (f : X ⊗ Y ⟶ Y ⊗ X)
    (h : μ F X Y ≫ F.map f =
      Prod.mkHom (β_ (F.obj X).1 (F.obj Y).1).hom (β_ (F.obj X).2 (F.obj Y).2).hom ≫ μ F Y X) :
    μ (F ⋙ G) X Y ≫ (F ⋙ G).map f =
      (β_ (G.obj (F.obj X)) (G.obj (F.obj Y))).hom ≫ μ (F ⋙ G) Y X := by
  simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_map, Category.assoc, ← G.map_comp]
  rw [h, G.map_comp, ← Category.assoc (μ G _ _), ← Category.assoc (β_ _ _).hom]
  exact congrArg (· ≫ _) (hG.map_braiding _ _)

omit [IsFusionCategory ℂ C₁] [IsFusionCategory ℂ C₂] [IsFusionCategory ℂ Q] in
/-- The first factor respects the braiding. -/
theorem map_braiding_left (x y : C₁) :
    μ (leftImage G) x y ≫ (leftImage G).map (β_ x y).hom =
      (β_ ((leftImage G).obj x) ((leftImage G).obj y)).hom ≫ μ (leftImage G) y x := by
  refine comp_map_braiding hG _ _ (Prod.ext ?_ ?_)
  · change 𝟙 _ ≫ (β_ x y).hom = (β_ x y).hom ≫ 𝟙 _
    simp
  · change (λ_ (𝟙_ (Reversed C₂))).hom ≫ 𝟙 _ =
      (β_ (𝟙_ (Reversed C₂)) (𝟙_ (Reversed C₂))).hom ≫ (λ_ (𝟙_ (Reversed C₂))).hom
    simp [unitors_equal, unitors_inv_equal]

omit [IsFusionCategory ℂ C₁] [IsFusionCategory ℂ C₂] [IsFusionCategory ℂ Q] in
/-- The second factor reverses the braiding. -/
theorem map_braiding_right (x y : C₂) :
    μ (rightImage G) x y ≫ (rightImage G).map (β_ y x).inv =
      (β_ ((rightImage G).obj x) ((rightImage G).obj y)).hom ≫ μ (rightImage G) y x := by
  refine comp_map_braiding hG (Reversed.lift (𝟭 C₂) ⋙ secondFactor C₁ (Reversed C₂)) _
    (Prod.ext ?_ ?_)
  · change ((λ_ (𝟙_ C₁)).hom ≫ 𝟙 _) ≫ 𝟙 _ =
      (β_ (𝟙_ C₁) (𝟙_ C₁)).hom ≫ (λ_ (𝟙_ C₁)).hom ≫ 𝟙 _
    simp [unitors_equal, unitors_inv_equal]
  · change (𝟙 _ ≫ 𝟙 (x ⊗ y)) ≫ (β_ y x).inv = (β_ y x).inv ≫ 𝟙 _ ≫ 𝟙 (y ⊗ x)
    simp

omit [IsFusionCategory ℂ C₁] [IsFusionCategory ℂ C₂] [IsFusionCategory ℂ Q] in
/-- The two factors centralize each other. -/
theorem centralizes_images (x : C₁) (y : C₂) :
    Centralizes ((leftImage G).obj x) ((rightImage G).obj y) := by
  let X : C₁ × Reversed C₂ := (x, 𝟙_ (Reversed C₂))
  let Y : C₁ × Reversed C₂ := (𝟙_ C₁, y)
  change (β_ (G.obj X) (G.obj Y)).hom ≫ (β_ (G.obj Y) (G.obj X)).hom = 𝟙 _
  refine (cancel_mono (μ G X Y)).1 ?_
  rw [Category.assoc, ← hG.map_braiding, ← Category.assoc, ← hG.map_braiding, Category.assoc,
    ← G.map_comp, Category.id_comp]
  refine Eq.trans ?_ (Category.comp_id _)
  refine congrArg _ (Eq.trans (congrArg G.map (Prod.ext ?_ ?_)) (G.map_id _))
  · change (β_ x (𝟙_ C₁)).hom ≫ (β_ (𝟙_ C₁) x).hom = 𝟙 _
    simp
  · let y' : Reversed C₂ := y
    change (β_ (𝟙_ (Reversed C₂)) y').hom ≫ (β_ y' (𝟙_ (Reversed C₂))).hom = 𝟙 _
    simp

/-- Tensoring with a fixed nonzero identity in the other variable is bijective on morphisms. -/
theorem map_bijective_left (x x' : C₁) (y : Reversed C₂) [HasScalarEnd_o ℂ y] [Simple y] :
    Function.Bijective fun f : x ⟶ x' => G.map (Prod.mkHom f (𝟙 y) : (x, y) ⟶ (x', y)) := by
  have hb := pairTensorHom_bijective hG.isDeligneProduct (x, y) (x', y)
  let u : TensorProduct ℂ (x ⟶ x') (y ⟶ y) →ₗ[ℂ] (x ⟶ x') :=
    TensorProduct.lift (LinearMap.mk₂ ℂ (fun f g => endScalar ℂ g • f)
      (fun f f' g => by simp) (fun c f g => by rw [smul_comm])
      (fun f g g' => by
        rw [← add_smul]
        congr 1
        exact endScalar_eq_iff.2 (by rw [add_smul, endScalar_smul_id, endScalar_smul_id]))
      (fun c f g => by
        rw [smul_smul]
        congr 1
        exact endScalar_eq_iff.2 (by rw [mul_smul, endScalar_smul_id])))
  have hu : ∀ s, TensorProduct.tmul ℂ (u s) (𝟙 y) = s := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul f g =>
      simp only [u, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
      rw [TensorProduct.smul_tmul, endScalar_smul_id]
    | add a b ha hb => rw [map_add, TensorProduct.add_tmul, ha, hb]
  refine ⟨fun f f' h => ?_, fun g => ?_⟩
  · have := congrArg u (hb.1 (a₁ := f ⊗ₜ[ℂ] 𝟙 y) (a₂ := f' ⊗ₜ[ℂ] 𝟙 y) h)
    simpa [u, endScalar_id] using this
  · obtain ⟨s, rfl⟩ := hb.2 g
    exact ⟨u s, congrArg (pairTensorHom hG.isDeligneProduct.isRightExactBilinear (x, y) (x', y))
      (hu s)⟩

/-- Tensoring with a fixed nonzero identity in the first variable is bijective on morphisms. -/
theorem map_bijective_right (x : C₁) (y y' : Reversed C₂) [HasScalarEnd_o ℂ x] [Simple x] :
    Function.Bijective fun g : y ⟶ y' => G.map (Prod.mkHom (𝟙 x) g : (x, y) ⟶ (x, y')) := by
  have hb := pairTensorHom_bijective hG.isDeligneProduct (x, y) (x, y')
  let u : TensorProduct ℂ (x ⟶ x) (y ⟶ y') →ₗ[ℂ] (y ⟶ y') :=
    TensorProduct.lift (LinearMap.mk₂ ℂ (fun f g => endScalar ℂ f • g)
      (fun f f' g => by
        rw [← add_smul]
        congr 1
        exact endScalar_eq_iff.2 (by rw [add_smul, endScalar_smul_id, endScalar_smul_id]))
      (fun c f g => by
        rw [smul_smul]
        congr 1
        exact endScalar_eq_iff.2 (by rw [mul_smul, endScalar_smul_id]))
      (fun f g g' => by simp) (fun c f g => by rw [smul_comm]))
  have hu : ∀ s, TensorProduct.tmul ℂ (𝟙 x) (u s) = s := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul f g =>
      simp only [u, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
      rw [← TensorProduct.smul_tmul, endScalar_smul_id]
    | add a b ha hb => rw [map_add, TensorProduct.tmul_add, ha, hb]
  refine ⟨fun g g' h => ?_, fun f => ?_⟩
  · have := congrArg u (hb.1 (a₁ := 𝟙 x ⊗ₜ[ℂ] g) (a₂ := 𝟙 x ⊗ₜ[ℂ] g') h)
    simpa [u, endScalar_id] using this
  · obtain ⟨s, rfl⟩ := hb.2 f
    exact ⟨u s, congrArg (pairTensorHom hG.isDeligneProduct.isRightExactBilinear (x, y) (x, y'))
      (hu s)⟩

variable {K₁ : B ⥤ C₁} [K₁.Braided] [K₁.Additive] [K₁.Linear ℂ] [K₁.Full] [K₁.Faithful]
  {K₂ : B ⥤ C₂} [K₂.Braided] [K₂.Additive] [K₂.Linear ℂ] [K₂.Full] [K₂.Faithful]
  {L : Q} (R : HomRepresentation ℂ (TensorAlgebra.pairs K₁ K₂ G) (centralTensor B) L)

include R

omit [BraidedCategory B] [K₁.Braided] [K₂.Braided] in
/-- A simple pair with a nonzero morphism to the algebra comes from simple classes of `B`. -/
theorem exists_simpleImage {x : C₁} [Simple x] {y : Reversed C₂} [Simple (C := C₂) y]
    {g : G.obj (x, y) ⟶ L} (hg : g ≠ 0) :
    (∃ a : SimpleClass B, Nonempty (x ≅ K₁.obj a.rep)) ∧
      ∃ c : SimpleClass B, Nonempty ((y : C₂) ≅ K₂.obj c.rep) := by
  constructor
  · by_contra hn
    exact hg (TensorAlgebra.hom_eq_zero hG R (Or.inl fun b h => by
      by_contra hh
      exact hn (exists_iso_obj_rep K₁ h hh)) g)
  · by_contra hn
    exact hg (TensorAlgebra.hom_eq_zero hG R (Or.inr fun b h => by
      by_contra hh
      exact hn (exists_iso_obj_rep K₂ (z := (y : C₂)) h hh)) g)

omit hG [BraidedCategory B] [Abelian C₁] [Linear ℂ C₁] [MonoidalCategory C₁]
  [MonoidalPreadditive C₁] [MonoidalLinear ℂ C₁] [RigidCategory C₁] [BraidedCategory C₁]
  [RibbonCategory C₁] [IsFusionCategory ℂ C₁] [Abelian C₂] [Linear ℂ C₂] [MonoidalCategory C₂]
  [MonoidalPreadditive C₂] [MonoidalLinear ℂ C₂] [RigidCategory C₂] [BraidedCategory C₂]
  [RibbonCategory C₂] [IsFusionCategory ℂ C₂] [MonoidalCategory Q] [MonoidalPreadditive Q]
  [MonoidalLinear ℂ Q] [RigidCategory Q] [BraidedCategory Q] [RibbonCategory Q]
  [IsFusionCategory ℂ Q] [G.Monoidal] [K₁.Braided] [K₁.Additive] [K₁.Linear ℂ] [K₁.Full]
  [K₁.Faithful] [K₂.Braided] [K₂.Additive] [K₂.Linear ℂ] [K₂.Full] [K₂.Faithful] in
/-- On images of simple classes the morphisms to the algebra pair dual classes. -/
theorem finrank_hom_rep (a c : SimpleClass B) [Decidable (GrothendieckRing.dualClass ℂ a = c)] :
    Module.finrank ℂ (G.obj (K₁.obj a.rep, (Reversed.lift K₂).obj c.rep) ⟶ L) =
      if GrothendieckRing.dualClass ℂ a = c then 1 else 0 := by
  classical
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := B)
  refine ((R.ι (a.rep, c.rep)).finrank_eq.symm.trans
    ((GrothendieckRing.finrank_hom_comm (k := ℂ) (a.rep ⊗ c.rep) (𝟙_ B)).trans ?_))
  rw [GrothendieckRing.finrank_hom_unit_rep_tensor_rep]
  congr 1

variable (K₁ K₂) in
omit hG R [K₁.Additive] [K₂.Additive] in
/-- The pair of the images of a class and of its dual. -/
noncomputable abbrev pairClass (b : SimpleClass B) : SimpleClass C₁ × SimpleClass C₂ :=
  (simpleImage ℂ K₁ b, simpleImage ℂ K₂ (GrothendieckRing.dualClass ℂ b))

variable {e : SimpleClass C₁ × SimpleClass C₂ ≃ SimpleClass Q}
  (he : ∀ p, Nonempty ((e p).rep ≅ G.obj (p.1.rep, (Reversed.lift (𝟭 C₂)).obj p.2.rep)))

include he

omit [BraidedCategory B] [K₁.Braided] [K₂.Braided] in
/-- The algebra has each pair of an image and the image of the dual once and nothing else. -/
theorem multiplicity_eq (p : SimpleClass C₁ × SimpleClass C₂)
    [Decidable (∃ b, pairClass K₁ K₂ b = p)] :
    multiplicity ℂ L (e p) = if ∃ b, pairClass K₁ K₂ b = p then 1 else 0 := by
  classical
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := Q)
  rw [multiplicity_eq_finrank_hom, HomFinrank.finrank_hom_congr (he p).some (Iso.refl L)]
  have rank : ∀ a c : SimpleClass B, ∀ q : SimpleClass C₁ × SimpleClass C₂,
      Nonempty (q.1.rep ≅ K₁.obj a.rep) → Nonempty (q.2.rep ≅ K₂.obj c.rep) →
      Module.finrank ℂ (G.obj (q.1.rep, (Reversed.lift (𝟭 C₂)).obj q.2.rep) ⟶ L) =
        if GrothendieckRing.dualClass ℂ a = c then 1 else 0 := by
    rintro a c q ⟨i⟩ ⟨j⟩
    rw [← finrank_hom_rep R a c]
    exact HomFinrank.finrank_hom_congr
      (G.mapIso (Iso.prod i ((Reversed.lift (𝟭 C₂)).mapIso j))) (Iso.refl L)
  split_ifs with h
  · obtain ⟨b, rfl⟩ := h
    rw [rank b _ _ (nonempty_simpleImage_rep_iso (k := ℂ) K₁ b)
        (nonempty_simpleImage_rep_iso (k := ℂ) K₂ _),
      if_pos rfl]
  · have : Simple (C := C₂) ((Reversed.lift (𝟭 C₂)).obj p.2.rep) :=
      inferInstanceAs (Simple p.2.rep)
    by_contra hne
    obtain ⟨g, hg⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (pos_iff_ne_zero.2 hne)
    obtain ⟨⟨a, i⟩, c, j⟩ := exists_simpleImage hG R (K₁ := K₁) (K₂ := K₂) hg
    rw [rank a c p i j] at hne
    obtain rfl : GrothendieckRing.dualClass ℂ a = c := by_contra fun hac => hne (if_neg hac)
    exact h ⟨a, Prod.ext
      (SimpleClass.eq_of_iso ((nonempty_simpleImage_rep_iso (k := ℂ) K₁ a).some ≪≫ i.some.symm))
      (SimpleClass.eq_of_iso ((nonempty_simpleImage_rep_iso (k := ℂ) K₂ _).some ≪≫ j.some.symm))⟩

omit [BraidedCategory B] [K₁.Braided] [K₂.Braided] in
/-- The constituents of the algebra come from `B`. -/
theorem essImage_of_multiplicity_ne_zero (p : SimpleClass C₁ × SimpleClass C₂)
    (h : multiplicity ℂ L (e p) ≠ 0) : K₁.essImage p.1.rep ∧ K₂.essImage p.2.rep := by
  classical
  rw [multiplicity_eq hG R he] at h
  obtain ⟨b, rfl⟩ : ∃ b, pairClass K₁ K₂ b = p := by_contra fun hp => h (if_neg hp)
  exact ⟨⟨_, ⟨(nonempty_simpleImage_rep_iso (k := ℂ) K₁ b).some.symm⟩⟩,
    ⟨_, ⟨(nonempty_simpleImage_rep_iso (k := ℂ) K₂ _).some.symm⟩⟩⟩

omit [BraidedCategory B] [K₁.Braided] [K₂.Braided] in
/-- The Hopf link with the algebra. -/
theorem hopfLinkScalar_algebra (h₂ : HasPositiveDimensions C₂) [Fintype (SimpleClass B)]
    (p : SimpleClass C₁ × SimpleClass C₂) :
    hopfLinkScalar ℂ (e p).rep L = ∑ b : SimpleClass B,
      hopfLinkScalar ℂ p.1.rep (K₁.obj b.rep) *
        starRingEnd ℂ (hopfLinkScalar ℂ p.2.rep
          (K₂.obj (GrothendieckRing.dualClass ℂ b).rep)) := by
  classical
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := Q)
  have : Finite (SimpleClass C₁) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  have : Finite (SimpleClass C₂) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  let := Fintype.ofFinite (SimpleClass C₁)
  let := Fintype.ofFinite (SimpleClass C₂)
  have : Finite (SimpleClass Q) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  let := Fintype.ofFinite (SimpleClass Q)
  rw [hopfLinkScalar_eq_sum_multiplicity, ← e.sum_comp]
  symm
  refine Fintype.sum_of_injective (pairClass K₁ K₂)
    (fun a b h => simpleImage_injective (k := ℂ) K₁ (congrArg Prod.fst h)) _ _
    (fun q hq => ?_) fun b => ?_
  · rw [multiplicity_eq hG R he, if_neg fun ⟨b, hb⟩ => hq ⟨b, hb⟩, Nat.cast_zero, zero_mul]
  · have := simple_obj_of_fullyFaithful (k := ℂ) K₂ (GrothendieckRing.dualClass ℂ b).rep
    rw [multiplicity_eq hG R he, if_pos ⟨b, rfl⟩, Nat.cast_one, one_mul,
      hopfLinkScalar_congr (he p).some
        ((he (pairClass K₁ K₂ b)).some ≪≫ G.mapIso (Iso.prod
          (nonempty_simpleImage_rep_iso (k := ℂ) K₁ b).some
          ((Reversed.lift (𝟭 C₂)).mapIso (nonempty_simpleImage_rep_iso (k := ℂ) K₂ _).some))),
      hopfLinkScalar_map_pair hG]
    exact congrArg _ (Reversed.hopfLinkScalar_eq C₂ h₂ p.2.rep _).symm

omit he

/-- A simple object of the first factor with a nonzero morphism to the algebra is the unit. -/
theorem iso_unit_of_hom_left (x : C₁) [Simple x] (g : (leftImage G).obj x ⟶ L) (hg : g ≠ 0) :
    Nonempty (x ≅ 𝟙_ C₁) := by
  have := simple_unit ℂ (C := B)
  have : Simple (C := C₂) (𝟙_ C₂) := simple_unit ℂ (C := C₂)
  have : Simple (C := C₂) (𝟙_ (Reversed C₂)) := ‹Simple (C := C₂) (𝟙_ C₂)›
  obtain ⟨⟨a, ⟨i⟩⟩, -⟩ := exists_simpleImage hG R (x := x) (y := 𝟙_ (Reversed C₂))
    (K₁ := K₁) (K₂ := K₂) hg
  let j : G.obj (x, 𝟙_ (Reversed C₂)) ≅ (TensorAlgebra.pairs K₁ K₂ G).obj (a.rep, 𝟙_ B) :=
    G.mapIso (Iso.prod i (Functor.Monoidal.εIso (Reversed.lift K₂)))
  obtain ⟨u, hu⟩ := (R.ι (a.rep, 𝟙_ B)).surjective (j.inv ≫ g)
  have hu0 : (ρ_ a.rep).inv ≫ u ≠ 0 := fun h0 => hg (by
    have hu' : u = 0 := (cancel_epi (ρ_ a.rep).inv).1 (h0.trans comp_zero.symm)
    rw [hu', map_zero] at hu
    exact (cancel_epi j.inv).1 (hu.symm.trans comp_zero.symm))
  have := isIso_of_hom_simple hu0
  exact ⟨i ≪≫ K₁.mapIso (asIso ((ρ_ a.rep).inv ≫ u)) ≪≫ (Functor.Monoidal.εIso K₁).symm⟩

/-- A simple object of the second factor with a nonzero morphism to the algebra is the unit. -/
theorem iso_unit_of_hom_right (y : C₂) [Simple y] (g : (rightImage G).obj y ⟶ L) (hg : g ≠ 0) :
    Nonempty (y ≅ 𝟙_ C₂) := by
  have := simple_unit ℂ (C := B)
  have := simple_unit ℂ (C := C₁)
  have : Simple (C := C₂) ((Reversed.lift (𝟭 C₂)).obj y) := ‹Simple y›
  obtain ⟨-, c, ⟨i⟩⟩ := exists_simpleImage hG R (x := 𝟙_ C₁)
    (y := (Reversed.lift (𝟭 C₂)).obj y) (K₁ := K₁) (K₂ := K₂) hg
  let j : G.obj (𝟙_ C₁, (Reversed.lift (𝟭 C₂)).obj y) ≅
      (TensorAlgebra.pairs K₁ K₂ G).obj (𝟙_ B, c.rep) :=
    G.mapIso (Iso.prod (Functor.Monoidal.εIso K₁) ((Reversed.lift (𝟭 C₂)).mapIso i))
  obtain ⟨u, hu⟩ := (R.ι (𝟙_ B, c.rep)).surjective (j.inv ≫ g)
  have hu0 : (λ_ c.rep).inv ≫ u ≠ 0 := fun h0 => hg (by
    have hu' : u = 0 := (cancel_epi (λ_ c.rep).inv).1 (h0.trans comp_zero.symm)
    rw [hu', map_zero] at hu
    exact (cancel_epi j.inv).1 (hu.symm.trans comp_zero.symm))
  have := isIso_of_hom_simple hu0
  exact ⟨i ≪≫ K₂.mapIso (asIso ((λ_ c.rep).inv ≫ u)) ≪≫ (Functor.Monoidal.εIso K₂).symm⟩

omit [IsFusionCategory ℂ B] [IsFusionCategory ℂ C₁] [IsFusionCategory ℂ C₂]
  [IsFusionCategory ℂ Q] [K₁.Additive] [K₁.Linear ℂ] [K₁.Full] [K₁.Faithful] [K₂.Additive]
  [K₂.Linear ℂ] [K₂.Full] [K₂.Faithful] in
/-- The two copies of `B` agree monoidally over the algebra. -/
theorem exists_images_free_natIso [RibbonCategory B] :
    letI := R.monObj
    letI := TensorAlgebra.isCommMonObj hG R
    ∃ θ : K₁ ⋙ leftImage G ⋙ FreeModule.free (centralOf L) ≅
        K₂ ⋙ rightImage G ⋙ FreeModule.free (centralOf L),
      NatTrans.IsMonoidal θ.hom := by
  let := R.monObj
  have := TensorAlgebra.isCommMonObj hG R
  obtain ⟨θ, hθ⟩ := TensorAlgebra.exists_free_natIso hG R
  let i : Reversed.lift K₂ ≅ K₂ ⋙ Reversed.lift (𝟭 C₂) :=
    NatIso.ofComponents (fun b => Iso.refl ((Reversed.lift K₂).obj b))
      fun f => (Category.comp_id _).trans (Category.id_comp _).symm
  have : NatTrans.IsMonoidal i.hom := by
    refine ⟨?_, fun a c => ?_⟩
    · change ε K₂ ≫ 𝟙 _ = 𝟙 _ ≫ ε K₂
      simp
    · change μ K₂ a c ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ μ K₂ a c
      simp
  let F := FreeModule.free (centralOf L)
  refine ⟨Functor.isoWhiskerLeft K₁ (Functor.associator _ _ _) ≪≫ θ ≪≫
    Functor.isoWhiskerRight i (secondFactor C₁ (Reversed C₂) ⋙ G ⋙ F) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft K₂ ((Functor.associator _ _ _).symm ≪≫
      (Functor.associator _ _ _).symm), ?_⟩
  simp only [F, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom]
  repeat' refine @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
  all_goals infer_instance

end GluingData

variable [RibbonCategory B] (K₁ : B ⥤ C₁) [K₁.Braided] [K₁.Additive] [K₁.Linear ℂ] [K₁.Full]
  [K₁.Faithful] (K₂ : B ⥤ C₂) [K₂.Braided] [K₂.Additive] [K₂.Linear ℂ] [K₂.Full] [K₂.Faithful]

/-- In positive dimensions two categories are glued along a common braided subcategory in the
Deligne product of the first with the reverse of the second. -/
theorem exists_isGluing (hB : HasPositiveDimensions B) (h₁ : HasPositiveDimensions C₁)
    (h₂ : HasPositiveDimensions C₂) :
    ∃ (Q : Type u) (_ : Category.{v} Q) (_ : Abelian Q) (_ : Linear ℂ Q) (_ : MonoidalCategory Q)
      (_ : MonoidalPreadditive Q) (_ : MonoidalLinear ℂ Q) (_ : RigidCategory Q)
      (_ : IsFusionCategory ℂ Q) (_ : BraidedCategory Q) (_ : RibbonCategory Q)
      (J₁ : C₁ ⥤ Q) (_ : J₁.Braided) (_ : J₁.Additive) (_ : J₁.Linear ℂ) (_ : J₁.Full)
      (_ : J₁.Faithful) (J₂ : C₂ ⥤ Q) (_ : J₂.Monoidal) (_ : J₂.Additive) (_ : J₂.Linear ℂ)
      (_ : J₂.Full) (_ : J₂.Faithful) (e : SimpleClass C₁ × SimpleClass C₂ ≃ SimpleClass Q)
      (L : Q) (_ : MonObj L) (_ : IsCommMonObj L) (_ : ExactPairing L L) (t : L ⟶ 𝟙_ Q),
      IsGluing K₁ K₂ J₁ J₂ e L t := by
  obtain ⟨Q, iC, iA, iL, iM, iP, iML, iR, iF, iB, iRib, G, _, hG⟩ :=
    exists_isRibbonDeligneProduct.{u, v} (k := ℂ) (C := C₁) (D := Reversed C₂)
  obtain ⟨L, R, hR⟩ := TensorAlgebra.exists_representation K₁ K₂ hG
  let := R.monObj
  have hQ := hasPositiveDimensions_deligneProduct hG h₁ (Reversed.hasPositiveDimensions C₂ h₂)
  obtain ⟨_, hrank, htw, hsep, t, p, hone, hp⟩ :=
    TensorAlgebra.isCommMonObj_and_separable hG R hB h₁ h₂ hQ hR
  obtain ⟨⟨_, _⟩, _, _⟩ := GluingData.linear_images hG
  let : (GluingData.leftImage G).Braided :=
    { braided := fun x y => GluingData.map_braiding_left hG x y }
  have := simple_unit ℂ (C := C₁)
  have : Simple (C := Reversed C₂) (𝟙_ (Reversed C₂)) :=
    simple_unit ℂ (C := Reversed C₂)
  have : (GluingData.leftImage G).Full :=
    ⟨fun {x y} => (GluingData.map_bijective_left hG x y (𝟙_ (Reversed C₂))).2⟩
  have : (GluingData.leftImage G).Faithful :=
    ⟨fun {x y} => (GluingData.map_bijective_left hG x y (𝟙_ (Reversed C₂))).1⟩
  have : (GluingData.rightImage G).Full :=
    ⟨fun {x y} => (GluingData.map_bijective_right hG (𝟙_ C₁) x y).2⟩
  have : (GluingData.rightImage G).Faithful :=
    ⟨fun {x y} => (GluingData.map_bijective_right hG (𝟙_ C₁) x y).1⟩
  obtain ⟨e₀, he₀⟩ := exists_equiv_simpleClass hG.isDeligneProduct
  let e : SimpleClass C₁ × SimpleClass C₂ ≃ SimpleClass Q := e₀
  have he : ∀ q, Nonempty ((e q).rep ≅ G.obj (q.1.rep, (Reversed.lift (𝟭 C₂)).obj q.2.rep)) :=
    fun q => he₀ q
  refine ⟨Q, iC, iA, iL, iM, iP, iML, iR, iF, iB, iRib, GluingData.leftImage G, inferInstance,
    inferInstance,
    inferInstance, inferInstance, inferInstance, GluingData.rightImage G, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, e, L, inferInstance, inferInstance,
    p, t, ?_⟩
  exact
    { pos := hQ
      map_braiding_inv := GluingData.map_braiding_right hG
      centralizes := GluingData.centralizes_images hG
      rep_iso := fun q => ⟨(he q).some ≪≫ G.mapIso (Iso.prod (ρ_ q.1.rep).symm
        (λ_ ((Reversed.lift (𝟭 C₂)).obj q.2.rep)).symm) ≪≫
          (Functor.Monoidal.μIso G (q.1.rep, 𝟙_ (Reversed C₂))
            (𝟙_ C₁, (Reversed.lift (𝟭 C₂)).obj q.2.rep)).symm⟩
      twist_eq := fun q => by
        have := hasScalarEnd_pairObj hG.isDeligneProduct q
        have : HasScalarEnd_o ℂ (C := Reversed C₂) (SimpleClass.rep (C := C₂) q.2) :=
          inferInstanceAs (HasScalarEnd_o ℂ (SimpleClass.rep (C := C₂) q.2))
        exact (twistScalar_congr (k := ℂ) (he₀ q).some).trans
          ((twistScalar_pairObj hG q).trans
            (congrArg _ (Reversed.twistScalar_eq C₂ q.2.rep)))
      finrank_hom_unit := hrank
      one_comp := hone
      evaluation_eq := hp
      twist_algebra := htw
      separable := hsep
      iso_unit_left := fun x _ g hg => GluingData.iso_unit_of_hom_left hG R x g hg
      iso_unit_right := fun y _ g hg => GluingData.iso_unit_of_hom_right hG R y g hg
      essImage_of_multiplicity_ne_zero := GluingData.essImage_of_multiplicity_ne_zero hG R he
      hopfLink_eq := fun q => GluingData.hopfLinkScalar_algebra hG R he h₂ q
      exists_free_natIso := GluingData.exists_images_free_natIso hG R }

/-- Two minimal modular extensions with positive dimensions are glued along `B`. -/
theorem MinimalModularExtension.exists_isGluing (M' M : MinimalModularExtension B)
    (hB : HasPositiveDimensions B) (hM' : letI := M'.ribbon; HasPositiveDimensions M'.carrier)
    (hM : letI := M.ribbon; HasPositiveDimensions M.carrier) :
    letI := M'.ribbon; letI := M.ribbon
    ∃ (Q : Type u) (_ : Category.{v} Q) (_ : Abelian Q) (_ : Linear ℂ Q) (_ : MonoidalCategory Q)
      (_ : MonoidalPreadditive Q) (_ : MonoidalLinear ℂ Q) (_ : RigidCategory Q)
      (_ : IsFusionCategory ℂ Q) (_ : BraidedCategory Q) (_ : RibbonCategory Q)
      (J' : M'.carrier ⥤ Q) (_ : J'.Braided) (_ : J'.Additive) (_ : J'.Linear ℂ) (_ : J'.Full)
      (_ : J'.Faithful) (J : M.carrier ⥤ Q) (_ : J.Monoidal) (_ : J.Additive) (_ : J.Linear ℂ)
      (_ : J.Full) (_ : J.Faithful)
      (e : SimpleClass M'.carrier × SimpleClass M.carrier ≃ SimpleClass Q)
      (L : Q) (_ : MonObj L) (_ : IsCommMonObj L) (_ : ExactPairing L L) (t : L ⟶ 𝟙_ Q),
      IsGluing M'.incl M.incl J' J e L t :=
  letI := M'.ribbon
  letI := M.ribbon
  Canon.exists_isGluing M'.incl M.incl hB hM' hM

end Canon
