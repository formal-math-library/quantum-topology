/-
Module retracts of a linear module category from module retracts of its generators.
-/
import Canon.Lemmas.TensorCat.Dual.DenseLeftLinear
import Canon.Lemmas.TensorCat.Dual.LinearOverNatIso
import Canon.Lemmas.TensorCat.Dual.ModuleRetract

/-!
# Module retracts determined on generators

Let a linear monoidal category `A` act on a linear category `P`, right exactly and linearly
in each variable, and let `U : X ⥤ A` be a monoidal functor and `V : Y ⥤ P` a functor that
commutes with the actions of `X` on `Y` and of `A` on `P` through `U`, both dense for right
exact functors. If the module category `Y` is a retract of `X`
(`TensorCat.LeftModuleRetract`) by a functor `G : Y ⥤ X`, and `Φ : P ⥤ A` is a right exact
linear functor with `Φ ∘ V ≅ U ∘ G`, then `P` is a retract of `A` by the functor `Φ`
(`LeftModuleRetract.exists_of_isRexDense`): the lineators of `Φ`, the inclusion
`p ⟶ Φ p ⊙ₗ V y₀` and the retraction are the extensions of those prescribed on the objects
`U x` and `V y`, and their laws hold on all objects because they hold on these.

* `LeftModuleRetract.linearOver`: the linear structure of `V ⋙ Φ` over `U`.
* `LeftModuleRetract.generatorIncl`, `LeftModuleRetract.generatorRetr`: the inclusion and
  the retraction on the objects `V y`, with their naturality and linearity.
* `LeftModuleRetract.exists_of_isRexDense`: the module retract of `P`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear Functor.OplaxLeftLinear

universe w v v₁ u₁ v₂ u₂ v₃ u₃ u

namespace LeftModuleRetract

section Generators

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
variable {Y : Type u₂} [Category.{v₂} Y] [MonoidalLeftAction X Y]
variable {A : Type u} [Category.{v} A] [MonoidalCategory A]
variable {P : Type u₃} [Category.{v₃} P]
variable {U : X ⥤ A} [U.Monoidal] {V : Y ⥤ P} {Φ : P ⥤ A}
variable (R : LeftModuleRetract X Y)

/-- For a module retract `R` of `Y` onto the acting category `X`, a monoidal functor
`U : X ⥤ A` and a functor `Φ` with `V ⋙ Φ ≅ R.functor ⋙ U`, the functor `V ⋙ Φ` commutes
with the actions through `U`: `Φ (V (x ⊙ₗ y)) ≅ U (R (x ⊙ₗ y)) ≅ U x ⊗ U (R y) ≅ U x ⊗ Φ (V y)`. -/
def linearOver (ι : V ⋙ Φ ≅ R.functor ⋙ U) : LeftLinearOver U (V ⋙ Φ) :=
  (LeftLinearOver.ofLeftLinear U R.functor).ofNatIso ι

/-- The comparison isomorphisms of `V ⋙ Φ` over `U`, in terms of the lineators of the
functor of the module retract and the comultiplication of `U`. -/
theorem linearOver_iso_hom (ι : V ⋙ Φ ≅ R.functor ⋙ U) (x : X) (y : Y) :
    ((R.linearOver ι).iso x y).hom =
      ι.hom.app (x ⊙ₗ y) ≫ U.map (δₗ R.functor x y) ≫ δ U x (R.functor.obj y) ≫
        U.obj x ◁ ι.inv.app y :=
  (Category.assoc _ _ _).symm.trans (by
    change (ι.hom.app (x ⊙ₗ y) ≫ U.map (δₗ R.functor x y) ≫ δ U x (R.functor.obj y)) ≫
      U.obj x ◁ ι.inv.app y = _
    simp only [Category.assoc])

variable [MonoidalLeftAction A P] (l : LeftLinearOver U V) (ι : V ⋙ Φ ≅ R.functor ⋙ U)

/-- The inclusion `V y ⟶ Φ (V y) ⊙ₗ V y₀` on the objects `V y`: the image of the inclusion of
the module retract `R` with point `y₀`. -/
def generatorIncl (y : Y) : V.obj y ⟶ Φ.obj (V.obj y) ⊙ₗ V.obj R.point :=
  V.map (R.incl y) ≫ (l.iso (R.functor.obj y) R.point).hom ≫ ι.inv.app y ⊵ₗ V.obj R.point

/-- The retraction `Φ (V y) ⊙ₗ V y₀ ⟶ V y` on the objects `V y`: the image of the retraction
of the module retract `R` with point `y₀`. -/
def generatorRetr (y : Y) : Φ.obj (V.obj y) ⊙ₗ V.obj R.point ⟶ V.obj y :=
  ι.hom.app y ⊵ₗ V.obj R.point ≫ (l.iso (R.functor.obj y) R.point).inv ≫ V.map (R.retr y)

/-- The inclusion on the objects `V y` is natural in `y`. -/
theorem generatorIncl_naturality {y y' : Y} (f : y ⟶ y') :
    V.map f ≫ R.generatorIncl l ι y' =
      R.generatorIncl l ι y ≫ Φ.map (V.map f) ⊵ₗ V.obj R.point := by
  have h₁ : U.map (R.functor.map f) ≫ ι.inv.app y' = ι.inv.app y ≫ Φ.map (V.map f) :=
    ι.inv.naturality f
  simp only [generatorIncl, Category.assoc]
  rw [← V.map_comp_assoc, R.incl_naturality, V.map_comp_assoc,
    reassoc_of% (l.naturality_left (R.functor.map f) R.point),
    ← MonoidalLeftAction.comp_actionHomLeft, ← MonoidalLeftAction.comp_actionHomLeft, h₁]

/-- The retraction on the objects `V y` is natural in `y`. -/
theorem generatorRetr_naturality {y y' : Y} (f : y ⟶ y') :
    Φ.map (V.map f) ⊵ₗ V.obj R.point ≫ R.generatorRetr l ι y' =
      R.generatorRetr l ι y ≫ V.map f := by
  have h₁ : Φ.map (V.map f) ≫ ι.hom.app y' = ι.hom.app y ≫ U.map (R.functor.map f) :=
    ι.hom.naturality f
  have h₂ : U.map (R.functor.map f) ⊵ₗ V.obj R.point ≫ (l.iso (R.functor.obj y') R.point).inv =
      (l.iso (R.functor.obj y) R.point).inv ≫ V.map (R.functor.map f ⊵ₗ R.point) := by
    rw [Iso.comp_inv_eq, Category.assoc, l.naturality_left, Iso.inv_hom_id_assoc]
  simp only [generatorRetr, Category.assoc]
  rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, h₁,
    MonoidalLeftAction.comp_actionHomLeft_assoc, reassoc_of% h₂, ← V.map_comp,
    R.retr_naturality, V.map_comp]

/-- On the objects `V y` the inclusion followed by the retraction is the identity. -/
theorem generatorIncl_comp_generatorRetr (y : Y) :
    R.generatorIncl l ι y ≫ R.generatorRetr l ι y = 𝟙 (V.obj y) := by
  simp only [generatorIncl, generatorRetr, Category.assoc]
  rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, Iso.inv_hom_id_app,
    MonoidalLeftAction.id_actionHomLeft, Category.id_comp, Iso.hom_inv_id_assoc, ← V.map_comp,
    R.incl_retr, V.map_id]

/-- The inclusion on the objects `V y` commutes with the actions, through the linear
structures of `V` and of `V ⋙ Φ` over `U`. -/
theorem generatorIncl_linear (x : X) (y : Y) :
    R.generatorIncl l ι (x ⊙ₗ y) ≫ ((R.linearOver ι).iso x y).hom ⊵ₗ V.obj R.point ≫
        (αₗ (U.obj x) (Φ.obj (V.obj y)) (V.obj R.point)).hom =
      (l.iso x y).hom ≫ U.obj x ⊴ₗ R.generatorIncl l ι y := by
  have h₁ : (U.obj x ◁ ι.inv.app y) ⊵ₗ V.obj R.point ≫
      (αₗ (U.obj x) (Φ.obj (V.obj y)) (V.obj R.point)).hom =
      (αₗ (U.obj x) (U.obj (R.functor.obj y)) (V.obj R.point)).hom ≫
        U.obj x ⊴ₗ (ι.inv.app y ⊵ₗ V.obj R.point) :=
    leftActionAssoc_naturality₂ (U.obj x) (ι.inv.app y) (V.obj R.point)
  have h₂ : (l.iso (R.functor.obj (x ⊙ₗ y)) R.point).hom ≫
      U.map (δₗ R.functor x y) ⊵ₗ V.obj R.point =
      V.map (δₗ R.functor x y ⊵ₗ R.point) ≫ (l.iso (x ⊗ R.functor.obj y) R.point).hom :=
    (l.naturality_left (δₗ R.functor x y) R.point).symm
  have h₃ : (l.iso (x ⊗ R.functor.obj y) R.point).hom ≫
      δ U x (R.functor.obj y) ⊵ₗ V.obj R.point ≫
        (αₗ (U.obj x) (U.obj (R.functor.obj y)) (V.obj R.point)).hom =
      V.map (αₗ x (R.functor.obj y) R.point).hom ≫
        (l.iso x (R.functor.obj y ⊙ₗ R.point)).hom ≫
          U.obj x ⊴ₗ (l.iso (R.functor.obj y) R.point).hom :=
    l.associativity x (R.functor.obj y) R.point
  have h₄ : V.map (R.incl (x ⊙ₗ y)) ≫ V.map (δₗ R.functor x y ⊵ₗ R.point) ≫
      V.map (αₗ x (R.functor.obj y) R.point).hom = V.map (x ⊴ₗ R.incl y) := by
    rw [← V.map_comp, ← V.map_comp, R.incl_linear]
  have h₅ : V.map (x ⊴ₗ R.incl y) ≫ (l.iso x (R.functor.obj y ⊙ₗ R.point)).hom =
      (l.iso x y).hom ≫ U.obj x ⊴ₗ V.map (R.incl y) := l.naturality_right x (R.incl y)
  rw [linearOver_iso_hom]
  simp only [generatorIncl, Category.assoc, MonoidalLeftAction.comp_actionHomLeft,
    MonoidalLeftAction.actionHomRight_comp]
  rw [← MonoidalLeftAction.comp_actionHomLeft_assoc (ι.inv.app (x ⊙ₗ y)) (ι.hom.app (x ⊙ₗ y)),
    Iso.inv_hom_id_app, MonoidalLeftAction.id_actionHomLeft, Category.id_comp, h₁,
    reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₄, reassoc_of% h₅]

/-- The retraction on the objects `V y` commutes with the actions, through the linear
structures of `V` and of `V ⋙ Φ` over `U`. -/
theorem generatorRetr_linear (x : X) (y : Y) :
    ((R.linearOver ι).iso x y).hom ⊵ₗ V.obj R.point ≫
        (αₗ (U.obj x) (Φ.obj (V.obj y)) (V.obj R.point)).hom ≫
          U.obj x ⊴ₗ R.generatorRetr l ι y =
      R.generatorRetr l ι (x ⊙ₗ y) ≫ (l.iso x y).hom := by
  have h₁ : (U.obj x ◁ ι.inv.app y) ⊵ₗ V.obj R.point ≫
      (αₗ (U.obj x) (Φ.obj (V.obj y)) (V.obj R.point)).hom =
      (αₗ (U.obj x) (U.obj (R.functor.obj y)) (V.obj R.point)).hom ≫
        U.obj x ⊴ₗ (ι.inv.app y ⊵ₗ V.obj R.point) :=
    leftActionAssoc_naturality₂ (U.obj x) (ι.inv.app y) (V.obj R.point)
  have h₂ : U.map (δₗ R.functor x y) ⊵ₗ V.obj R.point ≫
      (l.iso (x ⊗ R.functor.obj y) R.point).inv =
      (l.iso (R.functor.obj (x ⊙ₗ y)) R.point).inv ≫ V.map (δₗ R.functor x y ⊵ₗ R.point) := by
    rw [Iso.comp_inv_eq, Category.assoc]
    exact ((Iso.eq_inv_comp _).2 (l.naturality_left (δₗ R.functor x y) R.point).symm)
  have h₃ : δ U x (R.functor.obj y) ⊵ₗ V.obj R.point ≫
      (αₗ (U.obj x) (U.obj (R.functor.obj y)) (V.obj R.point)).hom ≫
        U.obj x ⊴ₗ (l.iso (R.functor.obj y) R.point).inv =
      (l.iso (x ⊗ R.functor.obj y) R.point).inv ≫
        V.map (αₗ x (R.functor.obj y) R.point).hom ≫
          (l.iso x (R.functor.obj y ⊙ₗ R.point)).hom := by
    rw [Iso.eq_inv_comp, reassoc_of% (l.associativity x (R.functor.obj y) R.point),
      MonoidalLeftAction.actionHomRight_hom_inv, Category.comp_id]
  have h₄ : V.map (δₗ R.functor x y ⊵ₗ R.point) ≫
      V.map (αₗ x (R.functor.obj y) R.point).hom ≫ V.map (x ⊴ₗ R.retr y) =
      V.map (R.retr (x ⊙ₗ y)) := by
    rw [← V.map_comp, ← V.map_comp, R.retr_linear]
  have h₅ : (l.iso x (R.functor.obj y ⊙ₗ R.point)).hom ≫ U.obj x ⊴ₗ V.map (R.retr y) =
      V.map (x ⊴ₗ R.retr y) ≫ (l.iso x y).hom := (l.naturality_right x (R.retr y)).symm
  rw [linearOver_iso_hom]
  simp only [generatorRetr, Category.assoc, MonoidalLeftAction.comp_actionHomLeft,
    MonoidalLeftAction.actionHomRight_comp]
  rw [reassoc_of% h₁,
    ← MonoidalLeftAction.actionHomRight_comp_assoc (U.obj x) (ι.inv.app y ⊵ₗ V.obj R.point),
    ← MonoidalLeftAction.comp_actionHomLeft, Iso.inv_hom_id_app,
    MonoidalLeftAction.id_actionHomLeft, MonoidalLeftAction.actionHomRight_id,
    Category.id_comp, reassoc_of% h₃, reassoc_of% h₂, h₅, reassoc_of% h₄]

end Generators

section Existence

variable {k : Type w} [Field k]
variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
variable {Y : Type u₂} [Category.{v₂} Y] [MonoidalLeftAction X Y]
variable {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalLeftAction A P]
variable {U : X ⥤ A} [U.Monoidal] {V : Y ⥤ P} {Φ : P ⥤ A}

/-- Let the linear monoidal category `A` act on the linear abelian category `P`, the tensor
product of `A` and the action being right exact linear in each variable, and let
`U : X ⥤ A` be a monoidal functor and `V : Y ⥤ P` a functor that commutes with the actions
through `U`, both dense for right exact functors. If the module category `Y` is a retract
of `X` by a functor `G`, and `Φ : P ⥤ A` is a right exact linear functor with
`V ⋙ Φ ≅ G ⋙ U`, then `P` is a retract of `A` by the functor `Φ`, with point the image
under `V` of the point of `Y`. -/
theorem exists_of_isRexDense (R : LeftModuleRetract X Y) (hU : IsRexDense k U)
    (hV : IsRexDense k V) (hA : ∃ a : Abelian A, a.toPreadditive = ‹Preadditive A›)
    (hPa : ∃ a : Abelian P, a.toPreadditive = ‹Preadditive P›)
    (hAt : IsRightExactBilinear k (curriedTensor A))
    (hP : IsRightExactBilinear k (MonoidalLeftAction.curriedAction A P))
    (hΦ : IsRightExactLinear k Φ) (l : LeftLinearOver U V) (ι : V ⋙ Φ ≅ R.functor ⋙ U) :
    ∃ R' : LeftModuleRetract A P, R'.functor = Φ ∧ R'.point = V.obj R.point := by
  obtain ⟨hΦl, hδ⟩ := hU.exists_leftLinear hV hA hP hAt hΦ l (R.linearOver ι)
  let p₀ : P := V.obj R.point
  let H : P ⥤ P := Φ ⋙ (MonoidalLeftAction.curriedAction A P).flip.obj p₀
  have hH : IsRightExactLinear k H := hΦ.comp (hP.2 p₀)
  have hid : (𝟭 P).PreservesEpimorphisms := (isRightExactLinear_id (k := k)).preservesEpimorphisms
  obtain ⟨incl, hincl⟩ := hV.exists_natTrans hPa (isRightExactLinear_id (k := k)) hH
    (R.generatorIncl l ι) (fun f => R.generatorIncl_naturality l ι f)
  obtain ⟨retr, hretr⟩ := hV.exists_natTrans hPa hH (isRightExactLinear_id (k := k))
    (R.generatorRetr l ι) (fun f => R.generatorRetr_naturality l ι f)
  have hir : incl ≫ retr = 𝟙 (𝟭 P) := hV.natTrans_ext fun y => by
    rw [NatTrans.comp_app, hincl, hretr]
    exact R.generatorIncl_comp_generatorRetr l ι y
  let i : ∀ p : P, p ⟶ Φ.obj p ⊙ₗ p₀ := fun p => incl.app p
  let r : ∀ p : P, Φ.obj p ⊙ₗ p₀ ⟶ p := fun p => retr.app p
  have hi : ∀ y, i (V.obj y) = R.generatorIncl l ι y := hincl
  have hr : ∀ y, r (V.obj y) = R.generatorRetr l ι y := hretr
  have hinclnat : ∀ {p p' : P} (f : p ⟶ p'), f ≫ i p' = i p ≫ Φ.map f ⊵ₗ p₀ :=
    fun f => incl.naturality f
  have hretrnat : ∀ {p p' : P} (f : p ⟶ p'), Φ.map f ⊵ₗ p₀ ≫ r p' = r p ≫ f :=
    fun f => retr.naturality f
  have hδl : ∀ {a a' : A} (f : a ⟶ a') (p : P),
      Φ.map (f ⊵ₗ p) ≫ δₗ Φ a' p = δₗ Φ a p ≫ f ▷ Φ.obj p := fun f p =>
    δₗ_naturality_left Φ f p
  have hδr : ∀ (a : A) {p p' : P} (f : p ⟶ p'),
      Φ.map (a ⊴ₗ f) ≫ δₗ Φ a p' = δₗ Φ a p ≫ a ◁ Φ.map f := fun a _ _ f =>
    δₗ_naturality_right Φ a f
  -- the two sides of the linearity of the inclusion, as natural transformations
  let F₁ : A ⥤ P ⥤ P := MonoidalLeftAction.curriedAction A P
  let F₂ : A ⥤ P ⥤ P :=
    MonoidalLeftAction.curriedAction A P ⋙ (Functor.whiskeringLeft P P P).obj H
  let γ₁ : F₁ ⟶ F₂ :=
    { app := fun a =>
        { app := fun p => i (a ⊙ₗ p) ≫ δₗ Φ a p ⊵ₗ p₀ ≫ (αₗ a (Φ.obj p) p₀).hom
          naturality := fun p p' f => by
            change a ⊴ₗ f ≫ i (a ⊙ₗ p') ≫ δₗ Φ a p' ⊵ₗ p₀ ≫ (αₗ a (Φ.obj p') p₀).hom =
              (i (a ⊙ₗ p) ≫ δₗ Φ a p ⊵ₗ p₀ ≫ (αₗ a (Φ.obj p) p₀).hom) ≫
                a ⊴ₗ (Φ.map f ⊵ₗ p₀)
            rw [reassoc_of% (hinclnat (a ⊴ₗ f)), ← MonoidalLeftAction.comp_actionHomLeft_assoc,
              hδr, MonoidalLeftAction.comp_actionHomLeft_assoc, leftActionAssoc_naturality₂,
              Category.assoc, Category.assoc] }
      naturality := fun a a' f => by
        ext p
        change f ⊵ₗ p ≫ i (a' ⊙ₗ p) ≫ δₗ Φ a' p ⊵ₗ p₀ ≫ (αₗ a' (Φ.obj p) p₀).hom =
          (i (a ⊙ₗ p) ≫ δₗ Φ a p ⊵ₗ p₀ ≫ (αₗ a (Φ.obj p) p₀).hom) ≫
            f ⊵ₗ (Φ.obj p ⊙ₗ p₀)
        rw [reassoc_of% (hinclnat (f ⊵ₗ p)), ← MonoidalLeftAction.comp_actionHomLeft_assoc,
          hδl, MonoidalLeftAction.comp_actionHomLeft_assoc, leftActionAssoc_naturality₁,
          Category.assoc, Category.assoc] }
  let γ₂ : F₁ ⟶ F₂ :=
    { app := fun a =>
        { app := fun p => a ⊴ₗ i p
          naturality := fun p p' f => by
            change a ⊴ₗ f ≫ a ⊴ₗ i p' = a ⊴ₗ i p ≫ a ⊴ₗ (Φ.map f ⊵ₗ p₀)
            rw [← MonoidalLeftAction.actionHomRight_comp,
              ← MonoidalLeftAction.actionHomRight_comp, hinclnat] }
      naturality := fun a a' f => by
        ext p
        exact (MonoidalLeftAction.action_exchange f (i p)).symm }
  have hγ : γ₁ = γ₂ := hU.natTrans_ext₂ hV hP fun x y => by
    change i (U.obj x ⊙ₗ V.obj y) ≫ δₗ Φ (U.obj x) (V.obj y) ⊵ₗ p₀ ≫
      (αₗ (U.obj x) (Φ.obj (V.obj y)) p₀).hom = U.obj x ⊴ₗ i (V.obj y)
    rw [← cancel_epi (l.iso x y).hom, reassoc_of% (hinclnat (l.iso x y).hom),
      ← MonoidalLeftAction.comp_actionHomLeft_assoc, hδ, hi, hi]
    exact R.generatorIncl_linear l ι x y
  -- the two sides of the linearity of the retraction, as natural transformations
  let F₃ : A ⥤ P ⥤ P :=
    MonoidalLeftAction.curriedAction A P ⋙ (Functor.whiskeringRight P P P).obj H
  have hF₃ : IsRightExactBilinear k F₃ := hP.postcomp hH
  let γ₃ : F₃ ⟶ F₁ :=
    { app := fun a =>
        { app := fun p => δₗ Φ a p ⊵ₗ p₀ ≫ (αₗ a (Φ.obj p) p₀).hom ≫ a ⊴ₗ r p
          naturality := fun p p' f => by
            change Φ.map (a ⊴ₗ f) ⊵ₗ p₀ ≫ δₗ Φ a p' ⊵ₗ p₀ ≫ (αₗ a (Φ.obj p') p₀).hom ≫
                a ⊴ₗ r p' =
              (δₗ Φ a p ⊵ₗ p₀ ≫ (αₗ a (Φ.obj p) p₀).hom ≫ a ⊴ₗ r p) ≫ a ⊴ₗ f
            rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, hδr,
              MonoidalLeftAction.comp_actionHomLeft_assoc, leftActionAssoc_naturality₂_assoc,
              ← MonoidalLeftAction.actionHomRight_comp, hretrnat,
              MonoidalLeftAction.actionHomRight_comp, Category.assoc, Category.assoc] }
      naturality := fun a a' f => by
        ext p
        change Φ.map (f ⊵ₗ p) ⊵ₗ p₀ ≫ δₗ Φ a' p ⊵ₗ p₀ ≫ (αₗ a' (Φ.obj p) p₀).hom ≫
            a' ⊴ₗ r p =
          (δₗ Φ a p ⊵ₗ p₀ ≫ (αₗ a (Φ.obj p) p₀).hom ≫ a ⊴ₗ r p) ≫ f ⊵ₗ p
        rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, hδl,
          MonoidalLeftAction.comp_actionHomLeft_assoc, leftActionAssoc_naturality₁_assoc,
          ← MonoidalLeftAction.action_exchange, Category.assoc, Category.assoc] }
  let γ₄ : F₃ ⟶ F₁ :=
    { app := fun a =>
        { app := fun p => r (a ⊙ₗ p)
          naturality := fun p p' f => hretrnat (a ⊴ₗ f) }
      naturality := fun a a' f => by
        ext p
        exact hretrnat (f ⊵ₗ p) }
  have hγ' : γ₃ = γ₄ := hU.natTrans_ext₂ hV hF₃ fun x y => by
    change δₗ Φ (U.obj x) (V.obj y) ⊵ₗ p₀ ≫ (αₗ (U.obj x) (Φ.obj (V.obj y)) p₀).hom ≫
      U.obj x ⊴ₗ r (V.obj y) = r (U.obj x ⊙ₗ V.obj y)
    rw [← cancel_epi (Φ.map (l.iso x y).hom ⊵ₗ p₀),
      ← MonoidalLeftAction.comp_actionHomLeft_assoc, hδ, hretrnat, hr, hr]
    exact R.generatorRetr_linear l ι x y
  exact ⟨{ functor := Φ
           leftLinear := hΦl
           point := p₀
           incl := i
           retr := r
           incl_naturality := fun f => hinclnat f
           retr_naturality := fun f => hretrnat f
           incl_retr := fun p => congrArg (fun t => t.app p) hir
           incl_linear := fun a p => congrArg (fun t => (t.app a).app p) hγ
           retr_linear := fun a p => congrArg (fun t => (t.app a).app p) hγ' }, rfl, rfl⟩

end Existence

end LeftModuleRetract

end TensorCat
