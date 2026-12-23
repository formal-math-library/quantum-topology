/-
External products of finite bimodule categories are invariant under bimodule equivalences
of the two factors.
-/
import Canon.Lemmas.TensorCat.Finite.DeligneExistence
import Canon.TensorCat.TC.Bicategory
import Canon.TensorCat.TC.Product

/-!
# External products and equivalences of the factors

Let `E` present the finite bimodule category `P` as the external product of `M` and `N`.
For bimodule functors `F : M' ⟶ M` and `G : N' ⟶ N` whose underlying functors are
equivalences, the functor `(m, n) ↦ F m ⊠ G n` presents `P` as the external product of `M'`
and `N'` (`FinBimodCat.ExternalProduct.precomp`): the comparison isomorphisms are those of
`E` preceded by the lineators of `F` and `G`, and each law of an external product follows
from the same law for `E` and the corresponding law of the lineators.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

section Bimap

variable {M N P : Type*} [Category M] [Category N] [Category P]

/-- The value of a functor of two variables on a pair of morphisms. -/
def bimap (T : M ⥤ N ⥤ P) {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n') :
    (T.obj m).obj n ⟶ (T.obj m').obj n' :=
  (T.map f).app n ≫ (T.obj m').map g

/-- The value of a functor of two variables on a pair of morphisms, unfolded. -/
@[reassoc]
theorem bimap_def (T : M ⥤ N ⥤ P) {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n') :
    (T.map f).app n ≫ (T.obj m').map g = bimap T f g :=
  rfl

/-- A functor of two variables preserves composition of pairs of morphisms. -/
@[reassoc]
theorem bimap_comp (T : M ⥤ N ⥤ P) {m m' m'' : M} {n n' n'' : N} (f : m ⟶ m')
    (f' : m' ⟶ m'') (g : n ⟶ n') (g' : n' ⟶ n'') :
    bimap T (f ≫ f') (g ≫ g') = bimap T f g ≫ bimap T f' g' := by
  simp only [bimap, Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [← (T.map f').naturality_assoc g]

/-- The value of a functor of two variables on a pair of isomorphisms. -/
def bimapIso (T : M ⥤ N ⥤ P) {m m' : M} {n n' : N} (e : m ≅ m') (e' : n ≅ n') :
    (T.obj m).obj n ≅ (T.obj m').obj n' :=
  (T.mapIso e).app n ≪≫ (T.obj m').mapIso e'

/-- The morphism of `bimapIso` is the value on the two morphisms. -/
@[simp]
theorem bimapIso_hom (T : M ⥤ N ⥤ P) {m m' : M} {n n' : N} (e : m ≅ m') (e' : n ≅ n') :
    (bimapIso T e e').hom = bimap T e.hom e'.hom :=
  rfl

end Bimap

section Lineator

variable {C : Type*} [Category C] [MonoidalCategory C] {D D' : Type*} [Category D]
  [Category D']

/-- The left lineator of a functor is natural in both variables at once. -/
@[reassoc]
theorem δₗ_naturality [MonoidalLeftAction C D] [MonoidalLeftAction C D'] (F : D ⥤ D')
    [F.OplaxLeftLinear C] {c c' : C} {d d' : D} (f : c ⟶ c') (g : d ⟶ d') :
    F.map (f ⊙ₗₘ g) ≫ δₗ F c' d' = δₗ F c d ≫ (f ⊙ₗₘ F.map g) := by
  rw [MonoidalLeftAction.actionHom_def, MonoidalLeftAction.actionHom_def, F.map_comp,
    Category.assoc, δₗ_naturality_right, δₗ_naturality_left_assoc]

/-- The right lineator of a functor is natural in both variables at once. -/
@[reassoc]
theorem δᵣ_naturality [MonoidalRightAction C D] [MonoidalRightAction C D'] (F : D ⥤ D')
    [F.OplaxRightLinear C] {c c' : C} {d d' : D} (g : d ⟶ d') (f : c ⟶ c') :
    F.map (g ⊙ᵣₘ f) ≫ δᵣ F d' c' = δᵣ F d c ≫ (F.map g ⊙ᵣₘ f) := by
  rw [MonoidalRightAction.actionHom_def, MonoidalRightAction.actionHom_def, F.map_comp,
    Category.assoc, δᵣ_naturality_right, δᵣ_naturality_left_assoc]

end Lineator

namespace FinBimodCat.ExternalProduct

variable {k : Type w} [Field k] {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, v, u} k}
  {M M' : FinBimodCat k A₁ B₁} {N N' : FinBimodCat k A₂ B₂}
  {TA : FinTensorCat.Product A₁ A₂ A} {TB : FinTensorCat.Product B₁ B₂ B}
  {P : FinBimodCat k A B}

/-- The left naturality law of an external product, for pairs of morphisms. -/
theorem bimap_leftIso (E : ExternalProduct M N TA TB P) {a₁ a₁' : A₁.carrier}
    {a₂ a₂' : A₂.carrier} {m m' : M.carrier} {n n' : N.carrier} (f₁ : a₁ ⟶ a₁')
    (f₂ : a₂ ⟶ a₂') (g : m ⟶ m') (h : n ⟶ n') :
    bimap E.functor (f₁ ⊙ₗₘ g) (f₂ ⊙ₗₘ h) ≫ (E.leftIso a₁' a₂' m' n').hom =
      (E.leftIso a₁ a₂ m n).hom ≫
        (TA.functor.map (Prod.mkHom f₁ f₂) ⊙ₗₘ bimap E.functor g h) := by
  have := E.leftIso_naturality f₁ f₂ g h
  simpa only [bimap, Category.assoc] using this

/-- The right naturality law of an external product, for pairs of morphisms. -/
theorem bimap_rightIso (E : ExternalProduct M N TA TB P) {m m' : M.carrier}
    {n n' : N.carrier} {b₁ b₁' : B₁.carrier} {b₂ b₂' : B₂.carrier} (g : m ⟶ m')
    (h : n ⟶ n') (f₁ : b₁ ⟶ b₁') (f₂ : b₂ ⟶ b₂') :
    bimap E.functor (g ⊙ᵣₘ f₁) (h ⊙ᵣₘ f₂) ≫ (E.rightIso m' n' b₁' b₂').hom =
      (E.rightIso m n b₁ b₂).hom ≫
        (bimap E.functor g h ⊙ᵣₘ TB.functor.map (Prod.mkHom f₁ f₂)) := by
  have := E.rightIso_naturality g h f₁ f₂
  simpa only [bimap, Category.assoc] using this

/-- The left naturality law of an external product in the two bimodule categories only. -/
@[reassoc]
theorem bimap_leftIso_id (E : ExternalProduct M N TA TB P) (a₁ : A₁.carrier) (a₂ : A₂.carrier)
    {m m' : M.carrier} {n n' : N.carrier} (g : m ⟶ m') (h : n ⟶ n') :
    bimap E.functor (a₁ ⊴ₗ g) (a₂ ⊴ₗ h) ≫ (E.leftIso a₁ a₂ m' n').hom =
      (E.leftIso a₁ a₂ m n).hom ≫ (TA.functor.obj (a₁, a₂) ⊴ₗ bimap E.functor g h) := by
  have := E.bimap_leftIso (𝟙 a₁) (𝟙 a₂) g h
  rwa [MonoidalLeftAction.id_actionHom, MonoidalLeftAction.id_actionHom,
    show Prod.mkHom (𝟙 a₁) (𝟙 a₂) = 𝟙 (a₁, a₂) from rfl, TA.functor.map_id,
    MonoidalLeftAction.id_actionHom] at this

/-- The right naturality law of an external product in the two bimodule categories only. -/
@[reassoc]
theorem bimap_rightIso_id (E : ExternalProduct M N TA TB P) {m m' : M.carrier}
    {n n' : N.carrier} (g : m ⟶ m') (h : n ⟶ n') (b₁ : B₁.carrier) (b₂ : B₂.carrier) :
    bimap E.functor (g ⊵ᵣ b₁) (h ⊵ᵣ b₂) ≫ (E.rightIso m' n' b₁ b₂).hom =
      (E.rightIso m n b₁ b₂).hom ≫ (bimap E.functor g h ⊵ᵣ TB.functor.obj (b₁, b₂)) := by
  have := E.bimap_rightIso g h (𝟙 b₁) (𝟙 b₂)
  rwa [MonoidalRightAction.actionHom_id, MonoidalRightAction.actionHom_id,
    show Prod.mkHom (𝟙 b₁) (𝟙 b₂) = 𝟙 (b₁, b₂) from rfl, TB.functor.map_id,
    MonoidalRightAction.actionHom_id] at this

/-- An external product precomposed with bimodule equivalences of its two factors: if `E`
presents `P` as the external product of `M` and `N`, and `F : M' ⟶ M` and `G : N' ⟶ N` are
bimodule functors whose underlying functors are equivalences, then `(m, n) ↦ F m ⊠ G n`
presents `P` as the external product of `M'` and `N'`. The comparison isomorphisms are
those of `E` preceded by the lineators of `F` and `G`. -/
noncomputable def precomp (E : ExternalProduct M N TA TB P) (F : M' ⟶ M) (G : N' ⟶ N)
    [F.toFunctor.IsEquivalence] [G.toFunctor.IsEquivalence] :
    ExternalProduct M' N' TA TB P where
  functor := F.toFunctor ⋙ E.functor ⋙ (Functor.whiskeringLeft _ _ _).obj G.toFunctor
  isDeligneTensorProduct :=
    E.isDeligneTensorProduct.precomp_of_isEquivalence F.toFunctor F.isRightExactLinear
      G.toFunctor G.isRightExactLinear
  leftIso a₁ a₂ m n :=
    bimapIso E.functor (Functor.LeftLinear.μₗIso F.toFunctor a₁ m).symm
      (Functor.LeftLinear.μₗIso G.toFunctor a₂ n).symm ≪≫
        E.leftIso a₁ a₂ (F.toFunctor.obj m) (G.toFunctor.obj n)
  rightIso m n b₁ b₂ :=
    bimapIso E.functor (Functor.RightLinear.μᵣIso F.toFunctor m b₁).symm
      (Functor.RightLinear.μᵣIso G.toFunctor n b₂).symm ≪≫
        E.rightIso (F.toFunctor.obj m) (G.toFunctor.obj n) b₁ b₂
  leftIso_naturality {a₁ a₁' a₂ a₂' m m' n n'} f₁ f₂ g h := by
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.whiskeringLeft_obj_obj,
      Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app, Iso.trans_hom, bimapIso_hom,
      Iso.symm_hom]
    rw [bimap_def_assoc, ← bimap_comp_assoc, δₗ_naturality, δₗ_naturality, bimap_comp_assoc,
      bimap_leftIso, bimap_def, Category.assoc]
  rightIso_naturality g h f₁ f₂ := by
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.whiskeringLeft_obj_obj,
      Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app, Iso.trans_hom, bimapIso_hom,
      Iso.symm_hom]
    rw [bimap_def_assoc, ← bimap_comp_assoc, δᵣ_naturality, δᵣ_naturality, bimap_comp_assoc,
      bimap_rightIso, bimap_def, Category.assoc]
  leftIso_associativity a₁ a₁' a₂ a₂' m n := by
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.whiskeringLeft_obj_obj,
      Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app, Iso.trans_hom, bimapIso_hom,
      Iso.symm_hom]
    have h := E.leftIso_associativity a₁ a₁' a₂ a₂' (F.toFunctor.obj m) (G.toFunctor.obj n)
    rw [bimap_def_assoc] at h
    rw [bimap_def_assoc, MonoidalLeftAction.actionHomRight_comp, Category.assoc,
      ← bimap_leftIso_id_assoc, ← bimap_comp_assoc, ← bimap_comp_assoc, Category.assoc,
      Category.assoc, ← δₗ_associativity, ← δₗ_associativity, bimap_comp_assoc, h,
      Category.assoc]
  leftIso_unitality m n := by
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.whiskeringLeft_obj_obj,
      Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app, Iso.trans_hom, bimapIso_hom,
      Iso.symm_hom]
    have h := E.leftIso_unitality (F.toFunctor.obj m) (G.toFunctor.obj n)
    rw [bimap_def] at h
    rw [bimap_def, Category.assoc, h, ← bimap_comp, δₗ_unitality_hom, δₗ_unitality_hom]
  rightIso_associativity m n b₁ b₁' b₂ b₂' := by
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.whiskeringLeft_obj_obj,
      Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app, Iso.trans_hom, bimapIso_hom,
      Iso.symm_hom]
    have h := E.rightIso_associativity (F.toFunctor.obj m) (G.toFunctor.obj n) b₁ b₁' b₂ b₂'
    rw [bimap_def_assoc] at h
    rw [bimap_def_assoc, MonoidalRightAction.comp_actionHomLeft, Category.assoc,
      ← bimap_rightIso_id_assoc, ← bimap_comp_assoc, ← bimap_comp_assoc, Category.assoc,
      Category.assoc, ← δᵣ_associativity, ← δᵣ_associativity, bimap_comp_assoc, h,
      Category.assoc]
  rightIso_unitality m n := by
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.whiskeringLeft_obj_obj,
      Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app, Iso.trans_hom, bimapIso_hom,
      Iso.symm_hom]
    have h := E.rightIso_unitality (F.toFunctor.obj m) (G.toFunctor.obj n)
    rw [bimap_def] at h
    rw [bimap_def, Category.assoc, h, ← bimap_comp, δᵣ_unitality_hom, δᵣ_unitality_hom]
  middle a₁ a₂ m n b₁ b₂ := by
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.whiskeringLeft_obj_obj,
      Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app, Iso.trans_hom, bimapIso_hom,
      Iso.symm_hom]
    have h := E.middle a₁ a₂ (F.toFunctor.obj m) (G.toFunctor.obj n) b₁ b₂
    rw [bimap_def_assoc] at h
    rw [bimap_def_assoc, MonoidalLeftAction.actionHomRight_comp, Category.assoc,
      ← bimap_leftIso_id_assoc, ← bimap_comp_assoc, ← bimap_comp_assoc, Category.assoc,
      Category.assoc, F.middle, G.middle, bimap_comp_assoc, bimap_comp_assoc, h,
      MonoidalRightAction.comp_actionHomLeft, Category.assoc, Category.assoc,
      bimap_rightIso_id_assoc]

/-- The underlying functor of the identity bimodule functor is an equivalence. -/
instance isEquivalence_id (M : FinBimodCat k A₁ B₁) :
    (𝟙 M : M ⟶ M).toFunctor.IsEquivalence :=
  inferInstanceAs (𝟭 M.carrier).IsEquivalence

/-- The functor of an external product precomposed with bimodule equivalences. -/
theorem precomp_functor_obj_obj (E : ExternalProduct M N TA TB P) (F : M' ⟶ M) (G : N' ⟶ N)
    [F.toFunctor.IsEquivalence] [G.toFunctor.IsEquivalence] (m : M'.carrier) (n : N'.carrier) :
    ((E.precomp F G).functor.obj m).obj n =
      (E.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n) :=
  rfl

end FinBimodCat.ExternalProduct

end TensorCat
