/-
Natural derivations of the identity functor of a finite tensor category whose evaluation is a
retract of the acting category are inner.
-/
import Canon.Lemmas.TensorCat.CentralUnitEnd
import Canon.Lemmas.TensorCat.Dual.ModuleRetractAdjunction
import Canon.Lemmas.TensorCat.Dual.ZigzagProjective
import Canon.Lemmas.TensorCat.Dual.ZigzagSemisimple

/-!
# Derivations of the identity and dualizability

A derivation of the identity functor of a linear monoidal category is a natural endomorphism
`d` with `d (x ⊗ y) = d x ▷ y + x ◁ d y`; an endomorphism `r` of the unit object gives the
inner one, the difference of its actions from the left and from the right. Derivations are
infinitesimal monoidal automorphisms of the identity and, up to the inner ones, they are the
self-extensions of the unit object of the Drinfeld centre.

Let `C` have a dual `D` with evaluation `ev` and coevaluation `coev`, and let `ev` be a
retract of `C ⊠ D` as a module category, as happens when `ev` has a left adjoint whose unit
is part of a chain of adjunctions.

* `TensorCat.FinTensorCat.Product.exists_leftDerivation`: a derivation `d` of `C` gives the
  derivation `d ⊠ 1` of `C ⊠ D`.
* `TensorCat.LeftModuleRetract.exists_derivationOver`: a derivation of the acting category
  extends to every retract of it.
* `TensorCat.FinTensorCat.exists_unitEnd_eq_derivation_of_zigzag`: every derivation of `C` is
  inner. Indeed `d` extends to `C ⊠ coev` and to `ev ⊠ C`, the sum of the two extensions
  descends to the composite, which is equivalent to `C`, and its value at the unit object is
  an endomorphism `r` whose two actions differ by `d`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

section Deligne

variable {k : Type w} [Field k]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- A natural family `d` of endomorphisms of the objects of the first factor of a Deligne
tensor product gives one on the product, with component `d m ⊠ 1` at `m ⊠ n`. -/
theorem IsDeligneTensorProduct.exists_natural_map_fst {T : M ⥤ N ⥤ P}
    (hT : IsDeligneTensorProduct k T) (d : ∀ m : M, m ⟶ m)
    (hnat : ∀ {m m' : M} (f : m ⟶ m'), f ≫ d m' = d m ≫ f) :
    ∃ δ : ∀ p : P, p ⟶ p, (∀ {p p' : P} (f : p ⟶ p'), f ≫ δ p' = δ p ≫ f) ∧
      ∀ (m : M) (n : N), δ ((T.obj m).obj n) = (T.map (d m)).app n := by
  obtain ⟨ab, hab⟩ := hT.abelian
  subst hab
  have hE := hT.isEquivalence P
  let X : (rightExactLinear k P P).FullSubcategory := ⟨𝟭 P, isRightExactLinear_id⟩
  let τ : T ⟶ T :=
    { app := fun m => T.map (d m)
      naturality := fun m m' f => by rw [← T.map_comp, ← T.map_comp, hnat f] }
  let a : (postcompBilinear k P T hT.isRightExactBilinear).obj X ⟶
      (postcompBilinear k P T hT.isRightExactBilinear).obj X :=
    ObjectProperty.homMk (Functor.whiskerRight τ ((Functor.whiskeringRight N P P).obj (𝟭 P)))
  let t : 𝟭 P ⟶ 𝟭 P := ((postcompBilinear k P T hT.isRightExactBilinear).preimage a).hom
  refine ⟨fun p => t.app p, fun f => t.naturality f, fun m n => ?_⟩
  have h := (postcompBilinear k P T hT.isRightExactBilinear).map_preimage a
  exact congrArg (fun t : (postcompBilinear k P T hT.isRightExactBilinear).obj X ⟶
    (postcompBilinear k P T hT.isRightExactBilinear).obj X => (t.hom.app m).app n) h

end Deligne

section Additive

variable {k : Type w} [Field k] {A B : FinTensorCat.{w, v, u} k} (M : FinBimodCat k A B)

/-- The left action of a finite bimodule category is additive in the acting morphism. -/
theorem FinBimodCat.leftAction_add_acting {a a' : A.carrier} (f g : a ⟶ a') (m : M.carrier) :
    (f + g) ⊵ₗ m = f ⊵ₗ m + g ⊵ₗ m :=
  (M.leftAction_bilinear.2 m).1.map_add

/-- The left action of a finite bimodule category is additive in the morphism acted on. -/
theorem FinBimodCat.leftAction_add_actedOn (a : A.carrier) {m m' : M.carrier} (f g : m ⟶ m') :
    a ⊴ₗ (f + g) = a ⊴ₗ f + a ⊴ₗ g :=
  (M.leftAction_bilinear.1 a).1.map_add

/-- The right action of a finite bimodule category is additive in the morphism acted on. -/
theorem FinBimodCat.rightAction_add_actedOn {m m' : M.carrier} (f g : m ⟶ m') (b : B.carrier) :
    (f + g) ⊵ᵣ b = f ⊵ᵣ b + g ⊵ᵣ b :=
  (M.rightAction_bilinear.1 b).1.map_add

end Additive

namespace FinTensorCat

variable {k : Type w} [Field k] {C D E : FinTensorCat.{w, v, u} k}

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- A derivation `d` of the identity of `C` gives a derivation of the identity of a product
`E = C ⊠ D`, with component `d c ⊠ 1` at `c ⊠ x`. -/
theorem Product.exists_leftDerivation (P : Product C D E) (d : ∀ c : C.carrier, c ⟶ c)
    (hnat : ∀ {c c' : C.carrier} (f : c ⟶ c'), f ≫ d c' = d c ≫ f)
    (hd : ∀ x y : C.carrier, d (x ⊗ y) = d x ▷ y + x ◁ d y) :
    ∃ δ : ∀ e : E.carrier, e ⟶ e, (∀ {e e' : E.carrier} (f : e ⟶ e'), f ≫ δ e' = δ e ≫ f) ∧
      (∀ (c : C.carrier) (x : D.carrier), δ (P.functor.obj (c, x)) =
        P.functor.map (Prod.mkHom (d c) (𝟙 x))) ∧
      ∀ x y : E.carrier, δ (x ⊗ y) = δ x ▷ y + x ◁ δ y := by
  obtain ⟨δ, hn, hδ⟩ := P.isDeligneTensorProduct.exists_natural_map_fst d hnat
  have hδ' : ∀ (c : C.carrier) (x : D.carrier), δ (P.functor.obj (c, x)) =
      P.functor.map (Prod.mkHom (d c) (𝟙 x)) := fun c x => hδ c x
  refine ⟨δ, hn, hδ', ?_⟩
  have hgen : ∀ (a b : C.carrier × D.carrier),
      δ (P.functor.obj a ⊗ P.functor.obj b) =
        δ (P.functor.obj a) ▷ P.functor.obj b + P.functor.obj a ◁ δ (P.functor.obj b) := by
    intro a b
    rw [← cancel_mono (μ P.functor a b), ← hn (μ P.functor a b), Preadditive.add_comp]
    erw [hδ' (a.1 ⊗ b.1) (a.2 ⊗ b.2), hδ' a.1 a.2, hδ' b.1 b.2, hd,
      μ_natural_left (F := P.functor) (Prod.mkHom (d a.1) (𝟙 a.2)) b,
      μ_natural_right (F := P.functor) a (Prod.mkHom (d b.1) (𝟙 b.2))]
    rw [← Preadditive.comp_add]
    congr 1
    have hA := (P.isDeligneTensorProduct.isRightExactBilinear.2 (a.2 ⊗ b.2)).1
    refine (((Functor.curry.obj P.functor).flip.obj (a.2 ⊗ b.2)).map_add).trans ?_
    congr 1 <;> exact congrArg P.functor.map (Prod.ext rfl (by simp))
  intro x y
  let γ : ∀ y : E.carrier, (curriedTensor E.carrier).flip.obj y ⟶
      (curriedTensor E.carrier).flip.obj y := fun y =>
    { app := fun x => δ (x ⊗ y)
      naturality := fun _ _ f => hn (f ▷ y) }
  let γ' : ∀ y : E.carrier, (curriedTensor E.carrier).flip.obj y ⟶
      (curriedTensor E.carrier).flip.obj y := fun y =>
    { app := fun x => δ x ▷ y + x ◁ δ y
      naturality := fun x x' f => by
        change f ▷ y ≫ (δ x' ▷ y + x' ◁ δ y) = (δ x ▷ y + x ◁ δ y) ≫ f ▷ y
        rw [Preadditive.comp_add, Preadditive.add_comp, ← comp_whiskerRight, hn f,
          comp_whiskerRight, whisker_exchange] }
  have hy : ∀ (b : C.carrier × D.carrier) (x : E.carrier),
      δ (x ⊗ P.functor.obj b) = δ x ▷ P.functor.obj b + x ◁ δ (P.functor.obj b) := by
    intro b x
    have h : γ (P.functor.obj b) = γ' (P.functor.obj b) :=
      P.isDeligneTensorProduct.natTrans_ext E.isFiniteAbelian.abelian
        (E.tensor_bilinear.2 (P.functor.obj b)) (E.tensor_bilinear.2 (P.functor.obj b))
        (fun c z => hgen (c, z) b)
    exact congrArg (fun t => t.app x) h
  let ν : (curriedTensor E.carrier).obj x ⟶ (curriedTensor E.carrier).obj x :=
    { app := fun y => δ (x ⊗ y)
      naturality := fun _ _ f => hn (x ◁ f) }
  let ν' : (curriedTensor E.carrier).obj x ⟶ (curriedTensor E.carrier).obj x :=
    { app := fun y => δ x ▷ y + x ◁ δ y
      naturality := fun y y' f => by
        change x ◁ f ≫ (δ x ▷ y' + x ◁ δ y') = (δ x ▷ y + x ◁ δ y) ≫ x ◁ f
        rw [Preadditive.comp_add, Preadditive.add_comp, ← MonoidalCategory.whiskerLeft_comp,
          hn f, MonoidalCategory.whiskerLeft_comp, whisker_exchange] }
  have h : ν = ν' :=
    P.isDeligneTensorProduct.natTrans_ext E.isFiniteAbelian.abelian
      (E.tensor_bilinear.1 x) (E.tensor_bilinear.1 x) (fun c z => hy (c, z) x)
  exact congrArg (fun t => t.app y) h

end FinTensorCat

section Retract

variable {k : Type w} [Field k] {A B : FinTensorCat.{w, v, u} k} {M : FinBimodCat k A B}

/-- A derivation of the identity of `A` extends to a module category that is a retract of
`A`: there is a natural endomorphism `η` with `η (x ⊙ₗ m) = δ x ⊵ₗ m + x ⊴ₗ η m`. -/
theorem LeftModuleRetract.exists_derivationOver (R : LeftModuleRetract A.carrier M.carrier)
    (δ : ∀ a : A.carrier, a ⟶ a)
    (hn : ∀ {a a' : A.carrier} (f : a ⟶ a'), f ≫ δ a' = δ a ≫ f)
    (hδ : ∀ x y : A.carrier, δ (x ⊗ y) = δ x ▷ y + x ◁ δ y) :
    ∃ η : ∀ m : M.carrier, m ⟶ m, (∀ {m m' : M.carrier} (f : m ⟶ m'), f ≫ η m' = η m ≫ f) ∧
      ∀ (x : A.carrier) (m : M.carrier), η (x ⊙ₗ m) = δ x ⊵ₗ m + x ⊴ₗ η m := by
  refine ⟨fun m => R.incl m ≫ δ (R.functor.obj m) ⊵ₗ R.point ≫ R.retr m,
    fun {m m'} f => ?_, fun x m => ?_⟩
  · simp only [Category.assoc]
    rw [reassoc_of% R.incl_naturality, ← R.retr_naturality,
      ← MonoidalLeftAction.comp_actionHomLeft_assoc,
      ← MonoidalLeftAction.comp_actionHomLeft_assoc, hn (R.functor.map f)]
  · dsimp only
    rw [← R.retr_linear, ← MonoidalLeftAction.comp_actionHomLeft_assoc,
      ← hn (δₗ R.functor x m)]
    erw [hδ x (R.functor.obj m)]
    simp only [MonoidalLeftAction.comp_actionHomLeft_assoc, M.leftAction_add_acting,
      Preadditive.comp_add, Preadditive.add_comp, MonoidalLeftAction.whiskerRight_actionHomLeft,
      MonoidalLeftAction.whiskerLeft_actionHomLeft, Category.assoc, Iso.inv_hom_id_assoc]
    congr 1
    · rw [reassoc_of% (R.incl_linear x m), MonoidalLeftAction.action_exchange_assoc,
        ← MonoidalLeftAction.actionHomRight_comp]
      simp [R.incl_retr]
    · rw [reassoc_of% (R.incl_linear x m), ← MonoidalLeftAction.actionHomRight_comp,
        ← MonoidalLeftAction.actionHomRight_comp]

end Retract

section Generators

/-! ### Derivations over a bimodule category are determined on generators -/

variable {k : Type w} [Field k] {A B : FinTensorCat.{w, v, u} k} (M : FinBimodCat k A B)
  {dA : ∀ a : A.carrier, a ⟶ a} {dB : ∀ b : B.carrier, b ⟶ b} {η : ∀ m : M.carrier, m ⟶ m}
  {M₁ : Type u} [Category.{v} M₁] [Preadditive M₁] [Linear k M₁]
  {M₂ : Type u} [Category.{v} M₂] [Preadditive M₂] [Linear k M₂]

/-- Natural endomorphisms satisfy `η (a ⊙ₗ m) = dA a ⊵ₗ m + a ⊴ₗ η m` for every `m` as soon as
they do at the objects `m₁ ⊠ m₂` of a Deligne presentation of the bimodule category. -/
theorem FinBimodCat.leftDerivation_of_generators {T : M₁ ⥤ M₂ ⥤ M.carrier}
    (hT : IsDeligneTensorProduct k T)
    (hη : ∀ {m m' : M.carrier} (f : m ⟶ m'), f ≫ η m' = η m ≫ f) {a : A.carrier}
    (h : ∀ (x : M₁) (y : M₂), η (a ⊙ₗ (T.obj x).obj y) =
      dA a ⊵ₗ (T.obj x).obj y + a ⊴ₗ η ((T.obj x).obj y)) (m : M.carrier) :
    η (a ⊙ₗ m) = dA a ⊵ₗ m + a ⊴ₗ η m := by
  let γ : (MonoidalLeftAction.curriedAction A.carrier M.carrier).obj a ⟶
      (MonoidalLeftAction.curriedAction A.carrier M.carrier).obj a :=
    { app := fun m => η (a ⊙ₗ m)
      naturality := fun _ _ f => hη (a ⊴ₗ f) }
  let γ' : (MonoidalLeftAction.curriedAction A.carrier M.carrier).obj a ⟶
      (MonoidalLeftAction.curriedAction A.carrier M.carrier).obj a :=
    { app := fun m => dA a ⊵ₗ m + a ⊴ₗ η m
      naturality := fun m m' f => by
        change a ⊴ₗ f ≫ (dA a ⊵ₗ m' + a ⊴ₗ η m') = (dA a ⊵ₗ m + a ⊴ₗ η m) ≫ a ⊴ₗ f
        rw [Preadditive.comp_add, Preadditive.add_comp,
          ← MonoidalLeftAction.actionHomRight_comp, hη f, MonoidalLeftAction.actionHomRight_comp,
          MonoidalLeftAction.action_exchange] }
  have e : γ = γ' := hT.natTrans_ext M.isFiniteAbelian.abelian
    (M.leftAction_bilinear.1 a) (M.leftAction_bilinear.1 a) h
  exact congrArg (fun t => t.app m) e

/-- Natural endomorphisms satisfy `η (a ⊙ₗ m) = dA a ⊵ₗ m + a ⊴ₗ η m` for every `a` as soon as
they do at the objects `a₁ ⊠ a₂` of a Deligne presentation of the acting category. -/
theorem FinBimodCat.leftDerivation_of_acting_generators {T : M₁ ⥤ M₂ ⥤ A.carrier}
    (hT : IsDeligneTensorProduct k T)
    (hdA : ∀ {a a' : A.carrier} (f : a ⟶ a'), f ≫ dA a' = dA a ≫ f)
    (hη : ∀ {m m' : M.carrier} (f : m ⟶ m'), f ≫ η m' = η m ≫ f) {m : M.carrier}
    (h : ∀ (x : M₁) (y : M₂), η ((T.obj x).obj y ⊙ₗ m) =
      dA ((T.obj x).obj y) ⊵ₗ m + (T.obj x).obj y ⊴ₗ η m) (a : A.carrier) :
    η (a ⊙ₗ m) = dA a ⊵ₗ m + a ⊴ₗ η m := by
  let γ : (MonoidalLeftAction.curriedAction A.carrier M.carrier).flip.obj m ⟶
      (MonoidalLeftAction.curriedAction A.carrier M.carrier).flip.obj m :=
    { app := fun a => η (a ⊙ₗ m)
      naturality := fun _ _ f => hη (f ⊵ₗ m) }
  let γ' : (MonoidalLeftAction.curriedAction A.carrier M.carrier).flip.obj m ⟶
      (MonoidalLeftAction.curriedAction A.carrier M.carrier).flip.obj m :=
    { app := fun a => dA a ⊵ₗ m + a ⊴ₗ η m
      naturality := fun a a' f => by
        change f ⊵ₗ m ≫ (dA a' ⊵ₗ m + a' ⊴ₗ η m) = (dA a ⊵ₗ m + a ⊴ₗ η m) ≫ f ⊵ₗ m
        rw [Preadditive.comp_add, Preadditive.add_comp,
          ← MonoidalLeftAction.comp_actionHomLeft, hdA f, MonoidalLeftAction.comp_actionHomLeft,
          MonoidalLeftAction.action_exchange] }
  have e : γ = γ' := hT.natTrans_ext M.isFiniteAbelian.abelian
    (M.leftAction_bilinear.2 m) (M.leftAction_bilinear.2 m) h
  exact congrArg (fun t => t.app a) e

/-- Natural endomorphisms satisfy `η (m ⊙ᵣ b) = η m ⊵ᵣ b + m ⊴ᵣ dB b` for every `m` as soon as
they do at the objects `m₁ ⊠ m₂` of a Deligne presentation of the bimodule category. -/
theorem FinBimodCat.rightDerivation_of_generators {T : M₁ ⥤ M₂ ⥤ M.carrier}
    (hT : IsDeligneTensorProduct k T)
    (hη : ∀ {m m' : M.carrier} (f : m ⟶ m'), f ≫ η m' = η m ≫ f) {b : B.carrier}
    (h : ∀ (x : M₁) (y : M₂), η ((T.obj x).obj y ⊙ᵣ b) =
      η ((T.obj x).obj y) ⊵ᵣ b + (T.obj x).obj y ⊴ᵣ dB b) (m : M.carrier) :
    η (m ⊙ᵣ b) = η m ⊵ᵣ b + m ⊴ᵣ dB b := by
  let γ : (MonoidalRightAction.curriedAction B.carrier M.carrier).obj b ⟶
      (MonoidalRightAction.curriedAction B.carrier M.carrier).obj b :=
    { app := fun m => η (m ⊙ᵣ b)
      naturality := fun _ _ f => hη (f ⊵ᵣ b) }
  let γ' : (MonoidalRightAction.curriedAction B.carrier M.carrier).obj b ⟶
      (MonoidalRightAction.curriedAction B.carrier M.carrier).obj b :=
    { app := fun m => η m ⊵ᵣ b + m ⊴ᵣ dB b
      naturality := fun m m' f => by
        change f ⊵ᵣ b ≫ (η m' ⊵ᵣ b + m' ⊴ᵣ dB b) = (η m ⊵ᵣ b + m ⊴ᵣ dB b) ≫ f ⊵ᵣ b
        rw [Preadditive.comp_add, Preadditive.add_comp,
          ← MonoidalRightAction.comp_actionHomLeft, hη f, MonoidalRightAction.comp_actionHomLeft,
          MonoidalRightAction.action_exchange] }
  have e : γ = γ' := hT.natTrans_ext M.isFiniteAbelian.abelian
    (M.rightAction_bilinear.1 b) (M.rightAction_bilinear.1 b) h
  exact congrArg (fun t => t.app m) e

/-- Natural endomorphisms satisfy `η (m ⊙ᵣ b) = η m ⊵ᵣ b + m ⊴ᵣ dB b` for every `b` as soon as
they do at the objects `b₁ ⊠ b₂` of a Deligne presentation of the acting category. -/
theorem FinBimodCat.rightDerivation_of_acting_generators {T : M₁ ⥤ M₂ ⥤ B.carrier}
    (hT : IsDeligneTensorProduct k T)
    (hdB : ∀ {b b' : B.carrier} (f : b ⟶ b'), f ≫ dB b' = dB b ≫ f)
    (hη : ∀ {m m' : M.carrier} (f : m ⟶ m'), f ≫ η m' = η m ≫ f) {m : M.carrier}
    (h : ∀ (x : M₁) (y : M₂), η (m ⊙ᵣ (T.obj x).obj y) =
      η m ⊵ᵣ (T.obj x).obj y + m ⊴ᵣ dB ((T.obj x).obj y)) (b : B.carrier) :
    η (m ⊙ᵣ b) = η m ⊵ᵣ b + m ⊴ᵣ dB b := by
  let γ : (MonoidalRightAction.curriedAction B.carrier M.carrier).flip.obj m ⟶
      (MonoidalRightAction.curriedAction B.carrier M.carrier).flip.obj m :=
    { app := fun b => η (m ⊙ᵣ b)
      naturality := fun _ _ f => hη (m ⊴ᵣ f) }
  let γ' : (MonoidalRightAction.curriedAction B.carrier M.carrier).flip.obj m ⟶
      (MonoidalRightAction.curriedAction B.carrier M.carrier).flip.obj m :=
    { app := fun b => η m ⊵ᵣ b + m ⊴ᵣ dB b
      naturality := fun b b' f => by
        change m ⊴ᵣ f ≫ (η m ⊵ᵣ b' + m ⊴ᵣ dB b') = (η m ⊵ᵣ b + m ⊴ᵣ dB b) ≫ m ⊴ᵣ f
        rw [Preadditive.comp_add, Preadditive.add_comp,
          ← MonoidalRightAction.actionHomRight_comp, hdB f,
          MonoidalRightAction.actionHomRight_comp, MonoidalRightAction.action_exchange] }
  have e : γ = γ' := hT.natTrans_ext M.isFiniteAbelian.abelian
    (M.rightAction_bilinear.2 m) (M.rightAction_bilinear.2 m) h
  exact congrArg (fun t => t.app b) e

/-- The formula `η (a ⊙ₗ m) = dA a ⊵ₗ m + a ⊴ₗ η m` passes from an acting object to an
isomorphic one. -/
theorem FinBimodCat.leftDerivation_of_iso
    (hdA : ∀ {a a' : A.carrier} (f : a ⟶ a'), f ≫ dA a' = dA a ≫ f)
    (hη : ∀ {m m' : M.carrier} (f : m ⟶ m'), f ≫ η m' = η m ≫ f) {a a' : A.carrier}
    (e : a ≅ a') (m : M.carrier) (h : η (a ⊙ₗ m) = dA a ⊵ₗ m + a ⊴ₗ η m) :
    η (a' ⊙ₗ m) = dA a' ⊵ₗ m + a' ⊴ₗ η m := by
  rw [← cancel_epi (e.hom ⊵ₗ m), hη, h, Preadditive.add_comp, Preadditive.comp_add,
    ← MonoidalLeftAction.comp_actionHomLeft, ← hdA, MonoidalLeftAction.comp_actionHomLeft,
    MonoidalLeftAction.action_exchange]

/-- The formula `η (m ⊙ᵣ b) = η m ⊵ᵣ b + m ⊴ᵣ dB b` passes from an acting object to an
isomorphic one. -/
theorem FinBimodCat.rightDerivation_of_iso
    (hdB : ∀ {b b' : B.carrier} (f : b ⟶ b'), f ≫ dB b' = dB b ≫ f)
    (hη : ∀ {m m' : M.carrier} (f : m ⟶ m'), f ≫ η m' = η m ≫ f) {b b' : B.carrier}
    (e : b ≅ b') (m : M.carrier) (h : η (m ⊙ᵣ b) = η m ⊵ᵣ b + m ⊴ᵣ dB b) :
    η (m ⊙ᵣ b') = η m ⊵ᵣ b' + m ⊴ᵣ dB b' := by
  rw [← cancel_epi (m ⊴ᵣ e.hom), hη, h, Preadditive.add_comp, Preadditive.comp_add,
    ← MonoidalRightAction.actionHomRight_comp, ← hdB, MonoidalRightAction.actionHomRight_comp,
    MonoidalRightAction.action_exchange]

end Generators

section ExternalProduct

/-! ### Derivations over an external product -/

variable {k : Type w} [Field k] {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, v, u} k}
  {M : FinBimodCat k A₁ B₁} {N : FinBimodCat k A₂ B₂} {TA : FinTensorCat.Product A₁ A₂ A}
  {TB : FinTensorCat.Product B₁ B₂ B} {P : FinBimodCat k A B}

/-- Over an external product, `δ = η ⊠ 1` is a derivation over `dA ⊠ 1` at the generators when
`η` is a derivation over `dA`. -/
theorem FinBimodCat.ExternalProduct.leftDerivation (e : ExternalProduct M N TA TB P)
    {η : ∀ m : M.carrier, m ⟶ m} {δ : ∀ p : P.carrier, p ⟶ p}
    (hnat : ∀ {p p' : P.carrier} (f : p ⟶ p'), f ≫ δ p' = δ p ≫ f)
    (hδ : ∀ (m : M.carrier) (n : N.carrier),
      δ ((e.functor.obj m).obj n) = (e.functor.map (η m)).app n)
    {a₁ : A₁.carrier} {a₂ : A₂.carrier} {d₁ : a₁ ⟶ a₁}
    {D : TA.functor.obj (a₁, a₂) ⟶ TA.functor.obj (a₁, a₂)}
    (hD : D = TA.functor.map (Prod.mkHom d₁ (𝟙 a₂))) {m : M.carrier}
    (hm : η (a₁ ⊙ₗ m) = d₁ ⊵ₗ m + a₁ ⊴ₗ η m) (n : N.carrier) :
    δ (TA.functor.obj (a₁, a₂) ⊙ₗ (e.functor.obj m).obj n) =
      D ⊵ₗ (e.functor.obj m).obj n +
        TA.functor.obj (a₁, a₂) ⊴ₗ δ ((e.functor.obj m).obj n) := by
  have hA := (e.isDeligneTensorProduct.isRightExactBilinear.2 (a₂ ⊙ₗ n)).1
  have hadd : (e.functor.map (d₁ ⊵ₗ m + a₁ ⊴ₗ η m)).app (a₂ ⊙ₗ n) =
      (e.functor.map (d₁ ⊵ₗ m)).app (a₂ ⊙ₗ n) + (e.functor.map (a₁ ⊴ₗ η m)).app (a₂ ⊙ₗ n) :=
    (e.functor.flip.obj (a₂ ⊙ₗ n)).map_add
  rw [← cancel_epi (e.leftIso a₁ a₂ m n).hom, hnat, hδ, hm, hadd, Preadditive.add_comp,
    Preadditive.comp_add, hδ, hD]
  congr 1
  · have h := e.leftIso_naturality d₁ (𝟙 a₂) (𝟙 m) (𝟙 n)
    simp only [MonoidalLeftAction.actionHom_id, MonoidalLeftAction.id_actionHomLeft, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp, Category.comp_id] at h
    exact h
  · have h := e.leftIso_naturality (𝟙 a₁) (𝟙 a₂) (η m) (𝟙 n)
    have h' : TA.functor.map (Prod.mkHom (𝟙 a₁) (𝟙 a₂)) = 𝟙 _ := TA.functor.map_id (a₁, a₂)
    rw [h'] at h
    simp only [MonoidalLeftAction.id_actionHom, MonoidalLeftAction.actionHomRight_id,
      CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] at h
    exact h

/-- Over an external product, `δ = η ⊠ 1` is a derivation over `dB ⊠ 1` at the generators when
`η` is a derivation over `dB`. -/
theorem FinBimodCat.ExternalProduct.rightDerivation (e : ExternalProduct M N TA TB P)
    {η : ∀ m : M.carrier, m ⟶ m} {δ : ∀ p : P.carrier, p ⟶ p}
    (hnat : ∀ {p p' : P.carrier} (f : p ⟶ p'), f ≫ δ p' = δ p ≫ f)
    (hδ : ∀ (m : M.carrier) (n : N.carrier),
      δ ((e.functor.obj m).obj n) = (e.functor.map (η m)).app n)
    {b₁ : B₁.carrier} {b₂ : B₂.carrier} {d₁ : b₁ ⟶ b₁}
    {D : TB.functor.obj (b₁, b₂) ⟶ TB.functor.obj (b₁, b₂)}
    (hD : D = TB.functor.map (Prod.mkHom d₁ (𝟙 b₂))) {m : M.carrier}
    (hm : η (m ⊙ᵣ b₁) = η m ⊵ᵣ b₁ + m ⊴ᵣ d₁) (n : N.carrier) :
    δ ((e.functor.obj m).obj n ⊙ᵣ TB.functor.obj (b₁, b₂)) =
      δ ((e.functor.obj m).obj n) ⊵ᵣ TB.functor.obj (b₁, b₂) +
        (e.functor.obj m).obj n ⊴ᵣ D := by
  have hA := (e.isDeligneTensorProduct.isRightExactBilinear.2 (n ⊙ᵣ b₂)).1
  have hadd : (e.functor.map (η m ⊵ᵣ b₁ + m ⊴ᵣ d₁)).app (n ⊙ᵣ b₂) =
      (e.functor.map (η m ⊵ᵣ b₁)).app (n ⊙ᵣ b₂) + (e.functor.map (m ⊴ᵣ d₁)).app (n ⊙ᵣ b₂) :=
    (e.functor.flip.obj (n ⊙ᵣ b₂)).map_add
  rw [← cancel_epi (e.rightIso m n b₁ b₂).hom, hnat, hδ, hm, hadd, Preadditive.add_comp,
    Preadditive.comp_add, hδ, hD]
  congr 1
  · have h := e.rightIso_naturality (η m) (𝟙 n) (𝟙 b₁) (𝟙 b₂)
    have h' : TB.functor.map (Prod.mkHom (𝟙 b₁) (𝟙 b₂)) = 𝟙 _ := TB.functor.map_id (b₁, b₂)
    rw [h'] at h
    simp only [MonoidalRightAction.actionHom_id, MonoidalRightAction.id_actionHomLeft,
      CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] at h
    exact h
  · have h := e.rightIso_naturality (𝟙 m) (𝟙 n) d₁ (𝟙 b₂)
    simp only [MonoidalRightAction.id_actionHom, MonoidalRightAction.actionHomRight_id,
      CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Category.comp_id] at h
    exact h

end ExternalProduct

section UnitEnd

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]

/-- Let `X` be isomorphic to the unit object, with an endomorphism `t`. If the exchange
`c ⊗ X ≅ c ≅ X ⊗ c` takes `f ⊗ 1 + 1 ⊗ t` to `t ⊗ 1`, then `f` is the difference of the left
and right actions of the endomorphism of the unit object that `t` gives. -/
theorem eq_unitLeftMul_sub_unitRightMul {X c : C} (ι : X ≅ 𝟙_ C) (t : X ⟶ X) {f : c ⟶ c}
    (h : (whiskerLeftIso c ι ≪≫ ρ_ c ≪≫ (λ_ c).symm ≪≫ whiskerRightIso ι.symm c).hom ≫
        t ▷ c =
      (f ▷ X + c ◁ t) ≫
        (whiskerLeftIso c ι ≪≫ ρ_ c ≪≫ (λ_ c).symm ≪≫ whiskerRightIso ι.symm c).hom) :
    f = unitLeftMul (ι.inv ≫ t ≫ ι.hom) c - unitRightMul (ι.inv ≫ t ≫ ι.hom) c := by
  rw [eq_sub_iff_add_eq]
  have e := congrArg (fun q => (ρ_ c).inv ≫ c ◁ ι.inv ≫ q ≫ ι.hom ▷ c ≫ (λ_ c).hom) h
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    Category.assoc, Preadditive.add_comp, Preadditive.comp_add, whisker_exchange_assoc,
    inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id_assoc] at e
  simp only [unitLeftMul, unitRightMul, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
    Category.assoc]
  simpa using e.symm

end UnitEnd

section Descent

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- A natural endomorphism of the functor of two variables of a relative Deligne tensor
product that commutes with the balancing comes from a natural endomorphism of the identity of
the product. -/
theorem IsRelativeDeligneProduct.exists_natural_of_comm {b : BalancedFunctor k C M N P}
    (hb : IsRelativeDeligneProduct k b) (s : b.functor ⟶ b.functor)
    (hs : ∀ (m : M) (c : C) (n : N), (b.balancing m c n).hom ≫ (s.app m).app (c ⊙ₗ n) =
      (s.app (m ⊙ᵣ c)).app n ≫ (b.balancing m c n).hom) :
    ∃ τ : ∀ p : P, p ⟶ p, (∀ {p p' : P} (f : p ⟶ p'), f ≫ τ p' = τ p ≫ f) ∧
      ∀ (m : M) (n : N), τ ((b.functor.obj m).obj n) = (s.app m).app n := by
  obtain ⟨ab, hab⟩ := hb.abelian
  subst hab
  have := hb.isEquivalence P
  let X : (rightExactLinear k P P).FullSubcategory := ⟨𝟭 P, isRightExactLinear_id⟩
  let a : (b.postcompFunctor P).obj X ⟶ (b.postcompFunctor P).obj X :=
    { natTrans := Functor.whiskerRight s ((Functor.whiskeringRight N P P).obj (𝟭 P))
      comm := hs }
  let t : 𝟭 P ⟶ 𝟭 P := ((b.postcompFunctor P).preimage a).hom
  refine ⟨fun p => t.app p, fun f => t.naturality f, fun m n => ?_⟩
  have h := (b.postcompFunctor P).map_preimage a
  exact congrArg (fun t : (b.postcompFunctor P).obj X ⟶ (b.postcompFunctor P).obj X =>
    (t.natTrans.app m).app n) h

end Descent

namespace FinTensorCat

variable {k : Type w} [Field k]

open FinBimodCat

/-- **Derivations are inner.** Let `C` have a dual `D` with evaluation `ev` and coevaluation
`coev`, related by the first zigzag equation, and let `ev` be a retract of `E = C ⊠ D` as a
left module category. Then every derivation `d` of the identity functor of `C` is inner: some
endomorphism `r` of the unit object has `d c = r ▷ c - c ◁ r` through the unitors. -/
theorem exists_unitEnd_eq_derivation_of_zigzag {C D E E' W : FinTensorCat.{w, w, w + 1} k}
    {P : Product C D E} {P' : Product D C E'} {T : Product C E' W} {T' : Product E C W}
    (hT : Product.IsAssociative P P' T T') {U : Product C (vect k) C} (hU : U.IsRightUnit)
    {U' : Product (vect k) C C} (hU' : U'.IsLeftUnit) {ev : FinBimodCat k E (vect k)}
    {coev : FinBimodCat k (vect k) E'} {I : FinBimodCat k C W} {J : FinBimodCat k W C}
    {Z : FinBimodCat k C C} (eI : ExternalProduct (regular C) coev U T I)
    (eJ : ExternalProduct ev (regular C) T' U' J) (cZ : Composite I J Z)
    (Φ : Bicategory.Equivalence Z (regular C)) (R : LeftModuleRetract E.carrier ev.carrier)
    (d : ∀ c : C.carrier, c ⟶ c)
    (hnat : ∀ {c c' : C.carrier} (f : c ⟶ c'), f ≫ d c' = d c ≫ f)
    (hd : ∀ x y : C.carrier, d (x ⊗ y) = d x ▷ y + x ◁ d y) :
    ∃ r : 𝟙_ C.carrier ⟶ 𝟙_ C.carrier,
      ∀ c : C.carrier, d c = unitLeftMul r c - unitRightMul r c := by
  obtain ⟨φ, hφ, -, -⟩ := hT
  obtain ⟨ψ, hψ, -, -⟩ := hU
  obtain ⟨ψ', -, -, -⟩ := hU'
  -- the derivations of `E`, of `W` and of the module categories
  obtain ⟨δE, hnE, hδE, hdE⟩ := P.exists_leftDerivation d hnat hd
  obtain ⟨η, hnη, hη⟩ := R.exists_derivationOver δE hnE hdE
  obtain ⟨δW, hnW, hδW, -⟩ := T'.exists_leftDerivation δE hnE hdE
  obtain ⟨δI, hnI, hδI⟩ := eI.isDeligneTensorProduct.exists_natural_map_fst d hnat
  obtain ⟨δJ, hnJ, hδJ⟩ := eJ.isDeligneTensorProduct.exists_natural_map_fst η hnη
  -- on `c ⊠ e` the derivation of `W` is `d c ⊠ 1`
  have hWT : ∀ (c : C.carrier) (e : E'.carrier),
      δW (T.functor.obj (c, e)) = T.functor.map (Prod.mkHom (d c) (𝟙 e)) := by
    intro c e
    let F : E'.carrier ⥤ W.carrier := (Functor.curry.obj T.functor).obj c
    let γ : F ⟶ F :=
      { app := fun e => δW (T.functor.obj (c, e))
        naturality := fun _ _ f => hnW (F.map f) }
    let γ' : F ⟶ F :=
      { app := fun e => T.functor.map (Prod.mkHom (d c) (𝟙 e))
        naturality := fun e e' f => by
          change T.functor.map (Prod.mkHom (𝟙 c) f) ≫ T.functor.map (Prod.mkHom (d c) (𝟙 e')) =
            T.functor.map (Prod.mkHom (d c) (𝟙 e)) ≫ T.functor.map (Prod.mkHom (𝟙 c) f)
          rw [← T.functor.map_comp, ← T.functor.map_comp]
          exact congrArg T.functor.map (Prod.ext (by simp) (by simp)) }
    have h : γ = γ' := P'.isDeligneTensorProduct.natTrans_ext W.isFiniteAbelian.abelian
      (T.isDeligneTensorProduct.isRightExactBilinear.1 c)
      (T.isDeligneTensorProduct.isRightExactBilinear.1 c) (fun a b => by
        change δW (T.functor.obj (c, P'.functor.obj (a, b))) =
          T.functor.map (Prod.mkHom (d c) (𝟙 (P'.functor.obj (a, b))))
        rw [← cancel_mono (φ c a b).hom, ← hnW, hδW, hδE, ← hφ]
        exact congrArg (fun t => T.functor.map (Prod.mkHom (d c) t) ≫ _)
          (P'.functor.map_id _))
    exact congrArg (fun t => t.app e) h
  -- the derivation of `C` on `c ⊠ k`
  have hdU : ∀ c : C.carrier, d (U.functor.obj (c, 𝟙_ (vect k).carrier)) =
      U.functor.map (Prod.mkHom (d c) (𝟙 (𝟙_ (vect k).carrier))) := by
    intro c
    rw [← cancel_mono (ψ c).hom, ← hnat, hψ]
  -- `δI` commutes with the left action of `C` up to `d`, with the right action of `W` up to
  -- `δW`
  have hIl : ∀ (c : C.carrier) (i : I.carrier),
      δI (c ⊙ₗ i) = d c ⊵ₗ i + c ⊴ₗ δI i := by
    intro c i
    refine I.leftDerivation_of_iso hnat hnI (ψ c) i ?_
    exact I.leftDerivation_of_generators eI.isDeligneTensorProduct hnI
      (fun a u => eI.leftDerivation hnI hδI (hdU c) (m := a) (hd c a) u) i
  have hIr : ∀ (i : I.carrier) (x : W.carrier),
      δI (i ⊙ᵣ x) = δI i ⊵ᵣ x + i ⊴ᵣ δW x := by
    intro i x
    exact I.rightDerivation_of_acting_generators T.isDeligneTensorProduct hnW hnI
      (fun c e => I.rightDerivation_of_generators eI.isDeligneTensorProduct hnI
        (fun a u => eI.rightDerivation hnI hδI (hWT c e) (m := a) (hd a c) u) i) x
  -- `δJ` commutes with the left action of `W` up to `δW`, and with the right action of `C`
  have hJl : ∀ (x : W.carrier) (j : J.carrier),
      δJ (x ⊙ₗ j) = δW x ⊵ₗ j + x ⊴ₗ δJ j := by
    intro x j
    exact J.leftDerivation_of_acting_generators T'.isDeligneTensorProduct hnW hnJ
      (fun e c => J.leftDerivation_of_generators eJ.isDeligneTensorProduct hnJ
        (fun m a => eJ.leftDerivation hnJ hδJ (hδW e c) (m := m) (hη e m) a) j) x
  have hJr : ∀ (j : J.carrier) (c : C.carrier), δJ (j ⊙ᵣ c) = δJ j ⊵ᵣ c := by
    intro j c
    have hzJ : ∀ (j : J.carrier) (b : C.carrier), j ⊴ᵣ (0 : b ⟶ b) = 0 := fun j b => by
      have hA := (J.rightAction_bilinear.2 j).1
      exact ((MonoidalRightAction.curriedAction C.carrier J.carrier).flip.obj j).map_zero b b
    have hev : ∀ m : ev.carrier, η (m ⊙ᵣ 𝟙_ (vect k).carrier) =
        η m ⊵ᵣ 𝟙_ (vect k).carrier + m ⊴ᵣ (0 : 𝟙_ (vect k).carrier ⟶ 𝟙_ (vect k).carrier) := by
      intro m
      have hA := (ev.rightAction_bilinear.2 m).1
      have hz : m ⊴ᵣ (0 : 𝟙_ (vect k).carrier ⟶ 𝟙_ (vect k).carrier) = 0 :=
        ((MonoidalRightAction.curriedAction (vect k).carrier ev.carrier).flip.obj m).map_zero _ _
      rw [hz, add_zero, ← cancel_mono (ρᵣ m).hom, ← hnη,
        MonoidalRightAction.actionUnitIso_hom_naturality]
    have hgen : ∀ j : J.carrier,
        δJ (j ⊙ᵣ U'.functor.obj (𝟙_ (vect k).carrier, c)) =
          δJ j ⊵ᵣ U'.functor.obj (𝟙_ (vect k).carrier, c) +
            j ⊴ᵣ (0 : U'.functor.obj (𝟙_ (vect k).carrier, c) ⟶ _) := by
      have h0 : (0 : U'.functor.obj (𝟙_ (vect k).carrier, c) ⟶
          U'.functor.obj (𝟙_ (vect k).carrier, c)) =
          U'.functor.map (Prod.mkHom 0 (𝟙 c)) := by
        have hA := (U'.isDeligneTensorProduct.isRightExactBilinear.2 c).1
        exact (((Functor.curry.obj U'.functor).flip.obj c).map_zero _ _).symm
      exact J.rightDerivation_of_generators (dB := fun _ => 0) eJ.isDeligneTensorProduct hnJ
        (fun m a => eJ.rightDerivation hnJ hδJ h0 (m := m) (hev m) a)
    have h := J.rightDerivation_of_iso (dB := fun _ => 0)
      (fun f => by simp) hnJ (ψ' c) j (hgen j)
    rwa [hzJ, add_zero] at h
  -- the sum of the two descends to the composite
  let b := cZ.functor
  have hZ := cZ.isRelativeDeligneProduct
  obtain ⟨τ, hnτ, hτ⟩ : ∃ τ : ∀ z : Z.carrier, z ⟶ z,
      (∀ {z z' : Z.carrier} (f : z ⟶ z'), f ≫ τ z' = τ z ≫ f) ∧
        ∀ (i : I.carrier) (j : J.carrier), τ ((b.functor.obj i).obj j) =
          (b.functor.map (δI i)).app j + (b.functor.obj i).map (δJ j) := by
    let s : b.functor ⟶ b.functor :=
      { app := fun i =>
          { app := fun j => (b.functor.map (δI i)).app j + (b.functor.obj i).map (δJ j)
            naturality := fun j j' g => by
              have hA := (b.isRightExactBilinear.1 i).1
              rw [Preadditive.comp_add, Preadditive.add_comp, (b.functor.map (δI i)).naturality,
                ← Functor.map_comp, hnJ g, Functor.map_comp] }
        naturality := fun i i' f => by
          ext j
          simp only [NatTrans.comp_app, Preadditive.comp_add, Preadditive.add_comp]
          rw [← NatTrans.comp_app, ← Functor.map_comp, hnI f, Functor.map_comp,
            NatTrans.comp_app, ← (b.functor.map f).naturality] }
    refine hZ.exists_natural_of_comm s fun i x j => ?_
    have hAi := (b.isRightExactBilinear.1 i).1
    change (b.balancing i x j).hom ≫
        ((b.functor.map (δI i)).app (x ⊙ₗ j) + (b.functor.obj i).map (δJ (x ⊙ₗ j))) =
      ((b.functor.map (δI (i ⊙ᵣ x))).app j + (b.functor.obj (i ⊙ᵣ x)).map (δJ j)) ≫
        (b.balancing i x j).hom
    have e1 : (b.functor.map (δI i ⊵ᵣ x + i ⊴ᵣ δW x)).app j =
        (b.functor.map (δI i ⊵ᵣ x)).app j + (b.functor.map (i ⊴ᵣ δW x)).app j := by
      have hAj := (b.isRightExactBilinear.2 j).1
      exact (b.functor.flip.obj j).map_add
    have n1 := b.balancing_naturality (δI i) (𝟙 x) (𝟙 j)
    have n2 := b.balancing_naturality (𝟙 i) (δW x) (𝟙 j)
    have n3 := b.balancing_naturality (𝟙 i) (𝟙 x) (δJ j)
    simp only [MonoidalRightAction.id_actionHom, MonoidalRightAction.actionHom_id,
      MonoidalRightAction.id_actionHomLeft, MonoidalLeftAction.id_actionHom,
      MonoidalLeftAction.actionHom_id, MonoidalLeftAction.id_actionHomLeft,
      CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
      Category.comp_id] at n1 n2 n3
    rw [hIr, hJl, e1, Functor.map_add, Preadditive.comp_add, Preadditive.comp_add,
      Preadditive.add_comp, Preadditive.add_comp, n1, n2, n3, add_assoc]
  -- the left action of `C` moves `τ` by `d`, the right action does not move it
  have hZl : ∀ (c : C.carrier) (z : Z.carrier), τ (c ⊙ₗ z) = d c ⊵ₗ z + c ⊴ₗ τ z := by
    intro c z
    let F := (MonoidalLeftAction.curriedAction C.carrier Z.carrier).obj c
    let γ : F ⟶ F :=
      { app := fun z => τ (c ⊙ₗ z)
        naturality := fun _ _ f => hnτ (c ⊴ₗ f) }
    let γ' : F ⟶ F :=
      { app := fun z => d c ⊵ₗ z + c ⊴ₗ τ z
        naturality := fun z z' f => by
          change c ⊴ₗ f ≫ (d c ⊵ₗ z' + c ⊴ₗ τ z') = (d c ⊵ₗ z + c ⊴ₗ τ z) ≫ c ⊴ₗ f
          rw [Preadditive.comp_add, Preadditive.add_comp,
            ← MonoidalLeftAction.actionHomRight_comp, hnτ f,
            MonoidalLeftAction.actionHomRight_comp, MonoidalLeftAction.action_exchange] }
    have e : γ = γ' := hZ.natTrans_ext Z.isFiniteAbelian.abelian
      (Z.leftAction_bilinear.1 c) (Z.leftAction_bilinear.1 c) (fun i j => by
        change τ (c ⊙ₗ (b.functor.obj i).obj j) =
          d c ⊵ₗ (b.functor.obj i).obj j + c ⊴ₗ τ ((b.functor.obj i).obj j)
        have hAj := (b.isRightExactBilinear.2 j).1
        have e1 : (b.functor.map (d c ⊵ₗ i + c ⊴ₗ δI i)).app j =
            (b.functor.map (d c ⊵ₗ i)).app j + (b.functor.map (c ⊴ₗ δI i)).app j :=
          (b.functor.flip.obj j).map_add
        rw [← cancel_epi (δₗ (b.functor.flip.obj j) c i)]
        erw [hnτ, hτ (c ⊙ₗ i) j]
        rw [hIl, e1, hτ, Z.leftAction_add_actedOn, Preadditive.add_comp, Preadditive.add_comp,
          Preadditive.comp_add, Preadditive.comp_add, add_assoc]
        refine congrArg₂ (· + ·) (δₗ_naturality_left (b.functor.flip.obj j) (d c) i)
          (congrArg₂ (· + ·) (δₗ_naturality_right (b.functor.flip.obj j) c (δI i)) ?_)
        exact cZ.isBimoduleBalanced.1 c i (δJ j))
    exact congrArg (fun t => t.app z) e
  have hZr : ∀ (z : Z.carrier) (c : C.carrier), τ (z ⊙ᵣ c) = τ z ⊵ᵣ c := by
    intro z c
    let F := (MonoidalRightAction.curriedAction C.carrier Z.carrier).obj c
    let γ : F ⟶ F :=
      { app := fun z => τ (z ⊙ᵣ c)
        naturality := fun _ _ f => hnτ (f ⊵ᵣ c) }
    let γ' : F ⟶ F :=
      { app := fun z => τ z ⊵ᵣ c
        naturality := fun z z' f => by
          change f ⊵ᵣ c ≫ τ z' ⊵ᵣ c = τ z ⊵ᵣ c ≫ f ⊵ᵣ c
          rw [← MonoidalRightAction.comp_actionHomLeft, hnτ f,
            MonoidalRightAction.comp_actionHomLeft] }
    have e : γ = γ' := hZ.natTrans_ext Z.isFiniteAbelian.abelian
      (Z.rightAction_bilinear.1 c) (Z.rightAction_bilinear.1 c) (fun i j => by
        change τ ((b.functor.obj i).obj j ⊙ᵣ c) = τ ((b.functor.obj i).obj j) ⊵ᵣ c
        rw [← cancel_epi (δᵣ (b.functor.obj i) j c), hnτ, hτ, hτ, hJr,
          Z.rightAction_add_actedOn, Preadditive.add_comp, Preadditive.comp_add]
        exact congrArg₂ (· + ·) (cZ.isBimoduleBalanced.2.1 (δI i) j c)
          (δᵣ_naturality_left (b.functor.obj i) (δJ j) c))
    exact congrArg (fun t => t.app z) e
  -- evaluate at an object that the equivalence takes to the unit object
  let G : BimoduleFunctor k C.carrier C.carrier Z.carrier (regular C).carrier := Φ.hom
  let F : Z.carrier ⥤ C.carrier := G.toFunctor
  have hF : F.IsEquivalence := isEquivalence_of_equivalence Φ
  have hFA : F.Additive := Φ.hom.isRightExactLinear.1
  obtain ⟨z₀, ⟨ι⟩⟩ : ∃ z₀ : Z.carrier, Nonempty (F.obj z₀ ≅ 𝟙_ C.carrier) :=
    ⟨F.objPreimage _, ⟨F.objObjPreimageIso _⟩⟩
  refine ⟨ι.inv ≫ F.map (τ z₀) ≫ ι.hom, fun c => ?_⟩
  let l : F.obj (c ⊙ₗ z₀) ≅ c ⊗ F.obj z₀ := (Functor.LeftLinear.μₗIso G.toFunctor c z₀).symm
  let m : F.obj (z₀ ⊙ᵣ c) ≅ F.obj z₀ ⊗ c := (Functor.RightLinear.μᵣIso G.toFunctor z₀ c).symm
  let σ : c ⊗ F.obj z₀ ≅ F.obj z₀ ⊗ c :=
    whiskerLeftIso c ι ≪≫ ρ_ c ≪≫ (λ_ c).symm ≪≫ whiskerRightIso ι.symm c
  have hl : F.map (τ (c ⊙ₗ z₀)) ≫ l.hom =
      l.hom ≫ (d c ▷ F.obj z₀ + c ◁ F.map (τ z₀)) := by
    rw [hZl, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
    exact congrArg₂ (· + ·) (δₗ_naturality_left G.toFunctor (d c) z₀)
      (δₗ_naturality_right G.toFunctor c (τ z₀))
  have hm : F.map (τ (z₀ ⊙ᵣ c)) ≫ m.hom = m.hom ≫ F.map (τ z₀) ▷ c := by
    rw [hZr]
    exact δᵣ_naturality_left G.toFunctor (τ z₀) c
  refine eq_unitLeftMul_sub_unitRightMul ι (F.map (τ z₀)) ?_
  obtain ⟨g, hg⟩ := F.map_surjective (l.hom ≫ σ.hom ≫ m.inv)
  have h1 : F.map g ≫ F.map (τ (z₀ ⊙ᵣ c)) = F.map (τ (c ⊙ₗ z₀)) ≫ F.map g := by
    rw [← F.map_comp, ← F.map_comp, hnτ]
  rw [hg] at h1
  have h2 := congrArg (· ≫ m.hom) h1
  simp only [Category.assoc, hm, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc] at h2
  rw [reassoc_of% hl, cancel_epi] at h2
  exact h2

end FinTensorCat

end TensorCat
