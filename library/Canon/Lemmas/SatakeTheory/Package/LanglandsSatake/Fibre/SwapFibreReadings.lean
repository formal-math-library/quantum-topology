import Canon.Lemmas.LanglandsSatake.Fibre.FamilyTransport
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapExchangeStep
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapMovedClasses

/-!
# The exchange of readings from the fibres of the two families

When the bottom classes and the generic readings of two pairs are the restrictions to two fibres
of classes of families, and every map of the fibres at the generic point comes with a map of the
central fibres that exchanges classes of the families, some morphism `A ⊗ B ⟶ B ⊗ A` exchanges the
readings of the transports.

## Main results

* `LanglandsSatake.FactorFibre.comp_cls_eq`: the restriction solves the equation of the fibre.
* `LanglandsSatake.exists_exchanged_readings_of_fibres`
-/

noncomputable section

universe t w' v v₀ v₁ u u₀ u₁

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory

open scoped TensorProduct

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

variable {k : Type t} [Field k] {T : Type u} [Category.{v} T] [Abelian T] [Linear k T]
  [HasExt.{t} T] {D₀ : Type u₀} [Category.{v₀} D₀] [Abelian D₀] [Linear k D₀] [HasExt.{t} D₀]
  {D₁ : Type u₁} [Category.{v₁} D₁] [Abelian D₁] [Linear k D₁] [HasExt.{t} D₁]

/-- **The restriction solves the equation of the fibre**, in each degree. -/
theorem FactorFibre.comp_cls_eq {X X' : T} {X₀ X₀' : D₀}
    (F : FactorFibre.{t, t} k X X' X₀ X₀') (x : ∀ n, Ext.{t} X X' n) (n : ℕ) :
    (x n).comp F.cls (rfl : n + 1 = n + 1) =
      F.γ.comp ((F.restrict x n).mapExactFunctor F.push) (add_comm 1 n) := by
  have h := gysinClass_fibreRestrict k F.push F.gysin_bijective F.cls x n
  suffices ∀ (l : ℕ) (hl : 1 + n = l), gysinClass F.push F.γ hl (F.restrict x n) =
      (x n).comp F.cls (by omega) from (this _ (add_comm 1 n)).symm
  rintro _ rfl
  exact h

variable (ψ : D₀ ⥤ D₀) [ψ.Additive] [PreservesFiniteLimits ψ] [PreservesFiniteColimits ψ]
  (S : D₁ ⥤ D₁) [S.Additive] [S.Linear k] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
  {OL L L' : T} {O₀ N N' : D₀} {O₁ X X' : D₁}
  (L₀ : FactorFibre.{t, t} k OL L O₀ N) (L₁ : FactorFibre.{t, t} k OL L O₁ X)
  (L₀' : FactorFibre.{t, t} k OL L' O₀ N') (L₁' : FactorFibre.{t, t} k OL L' O₁ X')
  (v₀ : O₀ ⟶ ψ.obj O₀) (v₁ : O₁ ⟶ S.obj O₁)
  (hS : ∀ M n, Function.Bijective fun y : Ext.{t} O₁ M n =>
    (Ext.mk₀ v₁).comp (y.mapExactFunctor S) (zero_add n))
  (hexchange : ∀ w : X ⟶ S.obj X', ∃ φ₀ : N ⟶ ψ.obj N', ∀ n (x : Ext.{t} OL L n),
    ∃ x' : Ext.{t} OL L' n,
    (∀ (y : Ext.{t} O₀ N n) (y' : Ext.{t} O₀ N' n),
      x.comp L₀.cls rfl = L₀.γ.comp (y.mapExactFunctor L₀.push) (add_comm 1 n) →
        x'.comp L₀'.cls rfl = L₀'.γ.comp (y'.mapExactFunctor L₀'.push) (add_comm 1 n) →
          y.comp (Ext.mk₀ φ₀) (add_zero n) =
            (Ext.mk₀ v₀).comp (y'.mapExactFunctor ψ) (zero_add n)) ∧
    ∀ (y : Ext.{t} O₁ X n) (y' : Ext.{t} O₁ X' n),
      x.comp L₁.cls rfl = L₁.γ.comp (y.mapExactFunctor L₁.push) (add_comm 1 n) →
        x'.comp L₁'.cls rfl = L₁'.γ.comp (y'.mapExactFunctor L₁'.push) (add_comm 1 n) →
          y.comp (Ext.mk₀ w) (add_zero n) =
            (Ext.mk₀ v₁).comp (y'.mapExactFunctor S) (zero_add n))
  {C : Type*} [Category C] [MonoidalCategory C] (F : C ⥤ ModuleCat.{t} k) {A B : C}
  (e : F.obj (A ⊗ B) ≃ₗ[k] ∀ n, Ext.{t} OL L n) (e' : F.obj (B ⊗ A) ≃ₗ[k] ∀ n, Ext.{t} OL L' n)
  (bottom : F.obj (A ⊗ B) → ∀ n, Ext.{t} O₀ N n) (bottom' : F.obj (B ⊗ A) → ∀ n, Ext.{t} O₀ N' n)
  (hbottom' : Function.Injective bottom')
  (he : ∀ v, L₀.restrict (e v) = bottom v) (he' : ∀ v, L₀'.restrict (e' v) = bottom' v)
  (hmor : ∀ φ₀ : N ⟶ ψ.obj N', ∃ f : A ⊗ B ⟶ B ⊗ A, ∀ v y',
    gradedPost (bottom v) φ₀ = gradedPre v₀ (gradedMap ψ y') → bottom' ((F.map f).hom v) = y')
  {Q Q' P P' : Type*} [AddCommGroup Q] [Module k Q] [AddCommGroup Q'] [Module k Q']
  [AddCommGroup P] [Module k P] [AddCommGroup P'] [Module k P']
  {TA : FactorTransport.{t, w'} k (F.obj A) Q} {TB : FactorTransport.{t, w'} k (F.obj B) Q'}
  {box : Q ⊗[k] (F.obj B : Type t) →ₗ[k] P} {box' : Q' ⊗[k] (F.obj A : Type t) →ₗ[k] P'}
  {j : F.obj (A ⊗ B) →ₗ[k] P} {j' : F.obj (B ⊗ A) →ₗ[k] P'}
  (S₁ : PairTransport TA box j) (S₂ : PairTransport TB box' j')
  [Module.Finite k ((classesFunctor k O₁).obj X')]
  (u : X ⟶ X) (u' : X' ⟶ X') (hu' : Function.Bijective ((classesFunctor k O₁).map u').hom)
  (φ : (∀ n, Ext.{t} O₁ X n) → (F.obj A : Type t) ⊗[k] (F.obj B : Type t))
  (φ' : (∀ n, Ext.{t} O₁ X' n) → (F.obj B : Type t) ⊗[k] (F.obj A : Type t))
  (hgen : ∀ v, S₁.res₁ (S₁.family v) =
    S₁.box₁ (TA.source.rTensor (F.obj B) (φ (gradedPost (L₁.restrict (e v)) u))))
  (hgen' : ∀ v, S₂.res₁ (S₂.family v) =
    S₂.box₁ (TB.source.rTensor (F.obj A) (φ' (gradedPost (L₁'.restrict (e' v)) u'))))
  (w₀ : X ⟶ S.obj X')
  (hw₀ : ∀ z, φ' (((movedBack k S v₁ hS).app X').hom (gradedPost z w₀)) =
    TensorProduct.comm k _ _ (φ z))

include hexchange hbottom' he he' hmor hu' hgen hgen' hw₀ in
/-- **The exchange of the readings from the fibres of the families.** -/
theorem exists_exchanged_readings_of_fibres :
    ∃ f : A ⊗ B ⟶ B ⊗ A, ∀ v, ∃ t,
      S₁.res₁ (S₁.family v) = S₁.box₁ (TA.source.rTensor (F.obj B) t) ∧
      S₂.res₁ (S₂.family ((F.map f).hom v)) =
        S₂.box₁ (TB.source.rTensor (F.obj A) (TensorProduct.comm k _ _ t)) :=
  exists_exchanged_readings (classesFunctor k O₁) (classesFunctor k O₁) S (movedBack k S v₁ hS) F
    S₁ S₂ (fun v => L₁.restrict (e v)) (fun v => L₁'.restrict (e' v)) φ φ' u u' hu' hgen hgen'
    (exists_morphism_of_fibre_map k S v₁ hS F ψ v₀
      (fun n (x : Ext.{t} OL L n) y =>
        x.comp L₀.cls rfl = L₀.γ.comp (y.mapExactFunctor L₀.push) (add_comm 1 n))
      (fun n (x : Ext.{t} OL L' n) y =>
        x.comp L₀'.cls rfl = L₀'.γ.comp (y.mapExactFunctor L₀'.push) (add_comm 1 n))
      (fun n (x : Ext.{t} OL L n) y =>
        x.comp L₁.cls rfl = L₁.γ.comp (y.mapExactFunctor L₁.push) (add_comm 1 n))
      (fun n (x : Ext.{t} OL L' n) y =>
        x.comp L₁'.cls rfl = L₁'.γ.comp (y.mapExactFunctor L₁'.push) (add_comm 1 n))
      hexchange e e' e'.surjective bottom bottom' hbottom'
      (fun v n => he v ▸ L₀.comp_cls_eq (e v) n) (fun v n => he' v ▸ L₀'.comp_cls_eq (e' v) n)
      _ _ (fun v n => L₁.comp_cls_eq (e v) n) (fun v n => L₁'.comp_cls_eq (e' v) n) hmor)
    w₀ hw₀

end SatakePackage.LanglandsSatake

end
