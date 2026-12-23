/-
Bimodule category structures from two action functors given with their values on generators.
-/
import Canon.Lemmas.TensorCat.Dual.DenseActionFunctor
import Canon.Lemmas.TensorCat.Dual.DenseBimodule
import Canon.Lemmas.TensorCat.Dual.DenseRightActionFunctor

/-!
# Bimodule categories from action functors on generators

Let `Y` be a bimodule category over monoidal categories `X₁` and `X₂`, let `U₁ : X₁ ⥤ A`
and `U₂ : X₂ ⥤ B` be monoidal functors and `V : Y ⥤ P` a functor, and let a left action
functor of `A` on `P` and a right action functor of `B` on `P` be given with their
comparison isomorphisms on the images of `U₁`, `U₂` and `V`
(`DenseLeftActionFunctor U₁ V`, `DenseRightActionFunctor U₂ V`).

* `DenseLeftActionFunctor.middleIso`: the middle associator of `Y` gives isomorphisms
  `(U₁ x ⊙ₗ V y) ⊙ᵣ U₂ z ≅ U₁ x ⊙ₗ (V y ⊙ᵣ U₂ z)`, natural in the three variables.
* `DenseLeftActionFunctor.exists_middle`: when `U₁`, `U₂` and `V` are dense for right exact
  functors and the two action functors are right exact linear in each variable, these
  extend to a natural isomorphism `(a ⊙ₗ p) ⊙ᵣ b ≅ a ⊙ₗ (p ⊙ᵣ b)` on all objects.
* `DenseLeftActionData.denseBimoduleData`: such an extension is the data of a bimodule
  category structure on `P` for the left and right actions determined on generators.
* `DenseLeftActionFunctor.denseBimoduleData`: hence two action functors on dense generators
  make `P` a bimodule category over `A` and `B`, for which `V` is a bimodule functor.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal

universe w v₁ u₁ v u

section Naturality

variable {C D M : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [BimoduleCategory C D M]

/-- The middle associator of a bimodule category is natural in the object acting on the
left. -/
theorem middleAssoc_naturality₁ {c c' : C} (f : c ⟶ c') (m : M) (d : D) :
    (f ⊵ₗ m) ⊵ᵣ d ≫ (BimoduleCategory.middleAssocIso c' m d).hom =
      (BimoduleCategory.middleAssocIso c m d).hom ≫ f ⊵ₗ (m ⊙ᵣ d) := by
  have h := BimoduleCategory.middleAssocIso_hom_naturality f (𝟙 m) (𝟙 d)
  rwa [MonoidalLeftAction.actionHom_id, MonoidalRightAction.actionHom_id,
    MonoidalRightAction.actionHom_id, MonoidalRightAction.id_actionHomLeft,
    MonoidalLeftAction.actionHom_id] at h

/-- The middle associator of a bimodule category is natural in the object acted on. -/
theorem middleAssoc_naturality₂ (c : C) {m m' : M} (g : m ⟶ m') (d : D) :
    (c ⊴ₗ g) ⊵ᵣ d ≫ (BimoduleCategory.middleAssocIso c m' d).hom =
      (BimoduleCategory.middleAssocIso c m d).hom ≫ c ⊴ₗ (g ⊵ᵣ d) := by
  have h := BimoduleCategory.middleAssocIso_hom_naturality (𝟙 c) g (𝟙 d)
  rwa [MonoidalLeftAction.id_actionHom, MonoidalRightAction.actionHom_id,
    MonoidalRightAction.actionHom_id, MonoidalLeftAction.id_actionHom] at h

/-- The middle associator of a bimodule category is natural in the object acting on the
right. -/
theorem middleAssoc_naturality₃ (c : C) (m : M) {d d' : D} (h : d ⟶ d') :
    (c ⊙ₗ m) ⊴ᵣ h ≫ (BimoduleCategory.middleAssocIso c m d').hom =
      (BimoduleCategory.middleAssocIso c m d).hom ≫ c ⊴ₗ (m ⊴ᵣ h) := by
  have h' := BimoduleCategory.middleAssocIso_hom_naturality (𝟙 c) (𝟙 m) h
  rwa [MonoidalLeftAction.id_actionHom, MonoidalLeftAction.actionHomRight_id,
    MonoidalRightAction.id_actionHom, MonoidalRightAction.id_actionHom,
    MonoidalLeftAction.id_actionHom] at h'

end Naturality

variable {X₁ X₂ Y : Type u₁} [Category.{v₁} X₁] [MonoidalCategory X₁] [Category.{v₁} X₂]
  [MonoidalCategory X₂] [Category.{v₁} Y] [MonoidalLeftAction X₁ Y] [MonoidalRightAction X₂ Y]
  [BimoduleCategory X₁ X₂ Y]
variable {A B P : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} P]
variable {U₁ : X₁ ⥤ A} {U₂ : X₂ ⥤ B} {V : Y ⥤ P}

namespace DenseLeftActionFunctor

variable (tL : DenseLeftActionFunctor U₁ V) (tR : DenseRightActionFunctor U₂ V)

/-- The middle associator on the objects `U₁ x`, `V y`, `U₂ z`: the image under `V` of the
middle associator of `Y`, conjugated by the comparison isomorphisms of the two action
functors. -/
def middleIso (x : X₁) (z : X₂) (y : Y) :
    (tR.act.obj (U₂.obj z)).obj ((tL.act.obj (U₁.obj x)).obj (V.obj y)) ≅
      (tL.act.obj (U₁.obj x)).obj ((tR.act.obj (U₂.obj z)).obj (V.obj y)) :=
  (tR.act.obj (U₂.obj z)).mapIso (tL.φ x y) ≪≫ tR.φ (x ⊙ₗ y) z ≪≫
    V.mapIso (BimoduleCategory.middleAssocIso x y z) ≪≫ (tL.φ x (y ⊙ᵣ z)).symm ≪≫
      (tL.act.obj (U₁.obj x)).mapIso (tR.φ y z).symm

/-- The middle associator on the images of `U₁`, `U₂` and `V` is natural in the object
acting on the left. -/
theorem middleIso_natural₁ {x x' : X₁} (f : x ⟶ x') (z : X₂) (y : Y) :
    (tR.act.obj (U₂.obj z)).map ((tL.act.map (U₁.map f)).app (V.obj y)) ≫
        (tL.middleIso tR x' z y).hom =
      (tL.middleIso tR x z y).hom ≫
        (tL.act.map (U₁.map f)).app ((tR.act.obj (U₂.obj z)).obj (V.obj y)) := by
  dsimp only [middleIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← Functor.map_comp_assoc, tL.φ_natural_left, Functor.map_comp_assoc,
    tR.φ_natural_left_assoc, ← Functor.map_comp_assoc, middleAssoc_naturality₁,
    Functor.map_comp_assoc, ← tL.φ_inv_natural_left_assoc]
  simp only [Category.assoc]
  rw [NatTrans.naturality]

/-- The middle associator on the images of `U₁`, `U₂` and `V` is natural in the object
acting on the right. -/
theorem middleIso_natural₂ (x : X₁) {z z' : X₂} (h : z ⟶ z') (y : Y) :
    (tR.act.map (U₂.map h)).app ((tL.act.obj (U₁.obj x)).obj (V.obj y)) ≫
        (tL.middleIso tR x z' y).hom =
      (tL.middleIso tR x z y).hom ≫
        (tL.act.obj (U₁.obj x)).map ((tR.act.map (U₂.map h)).app (V.obj y)) := by
  dsimp only [middleIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← NatTrans.naturality_assoc, tR.φ_natural_right_assoc, ← Functor.map_comp_assoc,
    middleAssoc_naturality₃, Functor.map_comp_assoc, ← tL.φ_inv_natural_right_assoc]
  simp only [Category.assoc]
  rw [← Functor.map_comp, ← Functor.map_comp, tR.φ_inv_natural_right]

/-- The middle associator on the images of `U₁`, `U₂` and `V` is natural in the object
acted on. -/
theorem middleIso_natural₃ (x : X₁) (z : X₂) {y y' : Y} (g : y ⟶ y') :
    (tR.act.obj (U₂.obj z)).map ((tL.act.obj (U₁.obj x)).map (V.map g)) ≫
        (tL.middleIso tR x z y').hom =
      (tL.middleIso tR x z y).hom ≫
        (tL.act.obj (U₁.obj x)).map ((tR.act.obj (U₂.obj z)).map (V.map g)) := by
  dsimp only [middleIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← Functor.map_comp_assoc, tL.φ_natural_right, Functor.map_comp_assoc,
    tR.φ_natural_left_assoc, ← Functor.map_comp_assoc, middleAssoc_naturality₂,
    Functor.map_comp_assoc, ← tL.φ_inv_natural_right_assoc]
  simp only [Category.assoc]
  rw [← Functor.map_comp, ← Functor.map_comp, tR.φ_inv_natural_left]

section Extension

variable {k : Type w} [Field k] [Preadditive A] [Linear k A] [Preadditive B] [Linear k B]
  [Preadditive P] [Linear k P]

/-- The middle associators on the images of three dense functors extend to a natural
isomorphism of functors of three variables. -/
theorem exists_middle (hU₁ : IsRexDense k U₁) (hU₂ : IsRexDense k U₂) (hV : IsRexDense k V)
    (hP : ∃ a : Abelian P, a.toPreadditive = ‹Preadditive P›)
    (htL : IsRightExactBilinear k tL.act) (htR : IsRightExactBilinear k tR.act) :
    ∃ γ : (bifunctorComp₂₃ tR.act tL.act).flip ≅ bifunctorComp₂₃ tL.act tR.act, ∀ x z y,
      ((γ.hom.app (U₁.obj x)).app (U₂.obj z)).app (V.obj y) = (tL.middleIso tR x z y).hom :=
  hU₁.exists_natIso₃ hU₂ hV hP (htR.bifunctorComp₂₃ htL).flip (htL.bifunctorComp₂₃ htR)
    (tL.middleIso tR) (fun f z y => tL.middleIso_natural₁ tR f z y)
    (fun x _ _ h y => tL.middleIso_natural₂ tR x h y)
    (fun x z _ _ g => tL.middleIso_natural₃ tR x z g)

end Extension

end DenseLeftActionFunctor

namespace DenseLeftActionData

variable [MonoidalCategory A] [MonoidalCategory B] [U₁.Monoidal] [U₂.Monoidal]
  (dL : DenseLeftActionData U₁ V) (dR : DenseRightActionData U₂ V)

/-- A natural isomorphism `(a ⊙ₗ p) ⊙ᵣ b ≅ a ⊙ₗ (p ⊙ᵣ b)` between the iterated values of a
left and a right action functor determined on generators, whose components at the objects
`U₁ x`, `V y`, `U₂ z` are the images under `V` of the middle associator of `Y`, is the
data of a bimodule category structure for the two actions. -/
def denseBimoduleData
    (γ : (bifunctorComp₂₃ dR.act dL.act).flip ≅ bifunctorComp₂₃ dL.act dR.act)
    (hγ : ∀ x z y, ((γ.hom.app (U₁.obj x)).app (U₂.obj z)).app (V.obj y) =
      (dR.act.obj (U₂.obj z)).map (dL.φ x y).hom ≫ (dR.φ (x ⊙ₗ y) z).hom ≫
        V.map (BimoduleCategory.middleAssocIso x y z).hom ≫ (dL.φ x (y ⊙ᵣ z)).inv ≫
          (dL.act.obj (U₁.obj x)).map (dR.φ y z).inv) :
    letI := dL.monoidalLeftAction
    letI := dR.monoidalRightAction
    DenseBimoduleData U₁ U₂ V :=
  letI := dL.monoidalLeftAction
  letI := dR.monoidalRightAction
  { φₗ := dL.φ
    φₗ_natural_right := dL.φ_natural_right
    φₗ_assoc := dL.actionAssocIso_hom_app_comp
    φₗ_unit := dL.actionUnitIso_hom_app
    φᵣ := dR.φ
    φᵣ_natural_left := dR.φ_natural_left
    φᵣ_assoc := dR.actionAssocIso_hom_app_comp
    φᵣ_unit := dR.actionUnitIso_hom_app
    middle := fun a p b => ((γ.app a).app b).app p
    middle_naturality₁ := fun f p b => congrArg (fun t => (t.app b).app p) (γ.hom.naturality f)
    middle_naturality₂ := fun a _ _ g b => ((γ.hom.app a).app b).naturality g
    middle_naturality₃ := fun a p _ _ h =>
      congrArg (fun t => t.app p) ((γ.hom.app a).naturality h)
    middle_app := fun x y z => by
      have key : ((dR.act.obj (U₂.obj z)).map (dL.φ x y).hom ≫ (dR.φ (x ⊙ₗ y) z).hom ≫
          V.map (BimoduleCategory.middleAssocIso x y z).hom ≫ (dL.φ x (y ⊙ᵣ z)).inv ≫
            (dL.act.obj (U₁.obj x)).map (dR.φ y z).inv) ≫
          (dL.act.obj (U₁.obj x)).map (dR.φ y z).hom ≫ (dL.φ x (y ⊙ᵣ z)).hom =
        (dR.act.obj (U₂.obj z)).map (dL.φ x y).hom ≫ (dR.φ (x ⊙ₗ y) z).hom ≫
          V.map (BimoduleCategory.middleAssocIso x y z).hom := by
        simp only [Category.assoc]
        rw [← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id,
          CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
      exact (congrArg (fun t => t ≫ (dL.act.obj (U₁.obj x)).map (dR.φ y z).hom ≫
        (dL.φ x (y ⊙ᵣ z)).hom) (hγ x z y)).trans key
    exists_epi_left := dL.exists_epi_left
    exists_epi_right := dR.exists_epi_left
    exists_epi_middle := dL.exists_epi_right
    epi_whiskerRight_left := dL.epi_whiskerRight
    epi_whiskerLeft_left := dL.epi_whiskerLeft
    epi_whiskerRight_right := dR.epi_whiskerRight
    epi_whiskerLeft_right := dR.epi_whiskerLeft
    epi_leftActionHomLeft := dL.epi_app
    epi_leftActionHomRight := dL.epi_map
    epi_rightActionHomLeft := fun g hg b => dR.epi_map b g hg
    epi_rightActionHomRight := fun p _ _ f hf => dR.epi_app f hf p }

end DenseLeftActionData

namespace DenseLeftActionFunctor

variable [MonoidalCategory A] [MonoidalCategory B] [U₁.Monoidal] [U₂.Monoidal]
  (tL : DenseLeftActionFunctor U₁ V) (tR : DenseRightActionFunctor U₂ V)
variable {k : Type w} [Field k] [Preadditive A] [Linear k A] [Preadditive B] [Linear k B]
  [Preadditive P] [Linear k P]

/-- The data of a bimodule category structure on `P` over `A` and `B` extending a left and a
right action functor given with their comparison isomorphisms on the images of dense
functors `U₁`, `U₂` and `V`, when the tensor products of `A` and `B` and the two action
functors are right exact linear in each variable: the actions are those of
`DenseLeftActionFunctor.denseLeftActionData` and
`DenseRightActionFunctor.denseRightActionData`, and the middle associator is the extension
of the image of the middle associator of `Y`. -/
noncomputable def denseBimoduleData (hU₁ : IsRexDense k U₁) (hU₂ : IsRexDense k U₂)
    (hV : IsRexDense k V) (hP : ∃ a : Abelian P, a.toPreadditive = ‹Preadditive P›)
    (hA : IsRightExactBilinear k (curriedTensor A))
    (hB : IsRightExactBilinear k (curriedTensor B))
    (htL : IsRightExactBilinear k tL.act) (htR : IsRightExactBilinear k tR.act) :
    letI := (tL.denseLeftActionData hU₁ hV hP hA htL).monoidalLeftAction
    letI := (tR.denseRightActionData hU₂ hV hP hB htR).monoidalRightAction
    DenseBimoduleData U₁ U₂ V :=
  (tL.denseLeftActionData hU₁ hV hP hA htL).denseBimoduleData
    (tR.denseRightActionData hU₂ hV hP hB htR)
    (tL.exists_middle tR hU₁ hU₂ hV hP htL htR).choose
    (tL.exists_middle tR hU₁ hU₂ hV hP htL htR).choose_spec

end DenseLeftActionFunctor

end TensorCat
