/-
The comparison of the central functors is monoidal.
-/
import Canon.Lemmas.TensorCat.KongZheng.Identity.Exchange

/-!
# The endofunctors of the regular bimodule category form the identity bimodule

Evaluation at the unit object is an equivalence of monoidal bimodules over the Drinfeld centre.

* `TensorCat.CentralBimodule.isMonoidal_of_ε_μ`: monoidality of a comparison of central
  functors, checked on the unit constraints and the tensorators.
* `TensorCat.FinBimodCat.isEquivalent_endBimodule_regular`: `Fun_{C|C}(C, C)` is `Z(C)`.
-/

noncomputable section

namespace TensorCat.CentralBimodule

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u v₁ u₁ v₂ u₂

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [BraidedCategory A] {B : Type u₂} [Category.{v₂} B] [Preadditive B]
  [Linear k B] [MonoidalCategory B] [BraidedCategory B] (P Q : CentralBimodule.{w, v, u} k A B)

/-- The comparison of the central functors is monoidal if its underlying morphisms commute with
the unit constraints and the tensorators. -/
theorem isMonoidal_of_ε_μ (F : P.carrier ⥤ Q.carrier) [F.Monoidal]
    (e : P.functor ⋙ DrinfeldCenter.forget P.carrier ⋙ F ≅
      Q.functor ⋙ DrinfeldCenter.forget Q.carrier)
    (h₀ : (ε F ≫ F.map (ε (DrinfeldCenter.forget P.carrier))) ≫
        F.map ((DrinfeldCenter.forget P.carrier).map (ε P.functor)) ≫ e.hom.app (𝟙_ (A × B)) =
      ε (DrinfeldCenter.forget Q.carrier) ≫ (DrinfeldCenter.forget Q.carrier).map (ε Q.functor))
    (h₁ : ∀ x y : A × B,
      (μ F _ _ ≫ F.map (μ (DrinfeldCenter.forget P.carrier) (P.functor.obj x) (P.functor.obj y))) ≫
        F.map ((DrinfeldCenter.forget P.carrier).map (μ P.functor x y)) ≫ e.hom.app (x ⊗ y) =
      (e.hom.app x ⊗ₘ e.hom.app y) ≫
        μ (DrinfeldCenter.forget Q.carrier) (Q.functor.obj x) (Q.functor.obj y) ≫
          (DrinfeldCenter.forget Q.carrier).map (μ Q.functor x y)) :
    NatTrans.IsMonoidal e.hom :=
  ⟨by simpa using h₀, fun x y => by simpa using h₁ x y⟩

end TensorCat.CentralBimodule

namespace TensorCat.RegularEnd

open CategoryTheory MonoidalCategory

/-- The two unit constraints at the unit object. -/
theorem unit_exchange_one {C : Type*} [Category* C] [MonoidalCategory C] :
    (𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C)) ≫ ((λ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C ⊗ 𝟙_ C)).inv) ≫
      (ρ_ (𝟙_ C)).hom ▷ 𝟙_ C = (λ_ (𝟙_ C)).inv := by
  monoidal

/-- The underlying morphism of the exchange of middle factors in the centre. -/
theorem forget_map_tensorμ {C : Type*} [Category* C] [MonoidalCategory C]
    (a b a' b' : DrinfeldCenter C) :
    (DrinfeldCenter.forget C).map (tensorμ a b a' b') =
      (α_ _ _ _).hom ≫ (DrinfeldCenter.forget C).obj a ◁ ((α_ _ _ _).inv ≫
        (DrinfeldCenter.halfBraiding b ((DrinfeldCenter.forget C).obj a')).hom ▷
            (DrinfeldCenter.forget C).obj b' ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv := by
  simp only [tensorμ, Functor.map_comp, DrinfeldCenter.forget_map_associator_hom,
    DrinfeldCenter.forget_map_associator_inv, DrinfeldCenter.forget_map_whiskerLeft,
    DrinfeldCenter.forget_map_whiskerRight, DrinfeldCenter.forget_map_braiding_hom,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rfl

/-- A square from a composite starting at an isomorphism, with identities inserted. -/
theorem eq_of_exchange {C : Type*} [Category* C] [MonoidalCategory C] {P Q R S U V : C}
    (r : P ≅ Q) {q : Q ⟶ R} {s : R ⟶ U ⊗ V} {X : P ⟶ S} {p : S ⟶ U ⊗ V}
    (h : r.hom ≫ q ≫ s = X ≫ p) :
    (r.inv ≫ 𝟙 P) ≫ X ≫ p = q ≫ 𝟙 R ≫ s ≫ (𝟙 U ⊗ₘ 𝟙 V) := by
  rw [Category.comp_id, Category.id_comp, MonoidalCategory.id_tensorHom_id, Category.comp_id,
    ← h, Iso.inv_hom_id_assoc]

end TensorCat.RegularEnd

namespace TensorCat.FinBimodCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

open DrinfeldCenter (linearMonoidalCat)

universe w v

variable {k : Type w} [Field k] (C : FinTensorCat.{w, v, v} k)

/-- The endofunctors of the regular bimodule category form the identity bimodule. -/
theorem isEquivalent_endBimodule_regular :
    (regular C).endBimodule.IsEquivalent
      (CentralBimodule.identity (linearMonoidalCat k C.carrier)) := by
  have hε : ((endCat.toHom (regular C)).map ((DrinfeldCenter.forget _).map
        (ε (regular C).endBimodule.functor))).1.app (𝟙_ C.carrier) =
      (λ_ (𝟙_ C.carrier)).inv ≫ (ρ_ (𝟙_ C.carrier ⊗ 𝟙_ C.carrier)).inv :=
    ε_endCentreFunctor_app (regular C) (𝟙_ C.carrier)
  have hμ : ∀ a a' b b' : DrinfeldCenter C.carrier,
      ((endCat.toHom (regular C)).map ((DrinfeldCenter.forget _).map
        (μ (regular C).endBimodule.functor (a, b) (a', b')))).1.app (𝟙_ C.carrier) =
      (α_ ((DrinfeldCenter.forget C.carrier).obj a)
          ((DrinfeldCenter.forget C.carrier).obj a' ⊗ 𝟙_ C.carrier)
          ((DrinfeldCenter.forget C.carrier).obj b')).inv ▷
          (DrinfeldCenter.forget C.carrier).obj b ≫
        ((α_ ((DrinfeldCenter.forget C.carrier).obj a) ((DrinfeldCenter.forget C.carrier).obj a')
            (𝟙_ C.carrier)).inv ▷ (DrinfeldCenter.forget C.carrier).obj b') ▷
          (DrinfeldCenter.forget C.carrier).obj b ≫
        (α_ (((DrinfeldCenter.forget C.carrier).obj a ⊗
            (DrinfeldCenter.forget C.carrier).obj a') ⊗ 𝟙_ C.carrier)
          ((DrinfeldCenter.forget C.carrier).obj b')
          ((DrinfeldCenter.forget C.carrier).obj b)).hom ≫
        (((DrinfeldCenter.forget C.carrier).obj a ⊗
            (DrinfeldCenter.forget C.carrier).obj a') ⊗ 𝟙_ C.carrier) ◁
          (DrinfeldCenter.halfBraiding b ((DrinfeldCenter.forget C.carrier).obj b')).inv := fun a a' b b' =>
    μ_endCentreFunctor_app (regular C) a a' b b' (𝟙_ C.carrier)
  refine ⟨regularEval C, regularEvalMonoidal C, isTensorFunctor_regularEval C,
    inferInstanceAs (regularEval C).IsEquivalence, regularCentralIso C, ?_,
    regularCentralIso_comm C⟩
  refine @CentralBimodule.isMonoidal_of_ε_μ k _ _ _ _ _ _ _ _ _ _ _ _ _ (regular C).endBimodule
    (CentralBimodule.identity (linearMonoidalCat k C.carrier)) (regularEval C)
    (regularEvalMonoidal C) (regularCentralIso C) ?_ ?_
  · apply DrinfeldCenter.hom_ext
    change (𝟙 _ ≫ 𝟙 _) ≫ ((endCat.toHom (regular C)).map ((DrinfeldCenter.forget _).map
        (ε (regular C).endBimodule.functor))).1.app (𝟙_ C.carrier) ≫
          (ρ_ (𝟙_ C.carrier)).hom ▷ 𝟙_ C.carrier =
      (DrinfeldCenter.forget C.carrier).map (𝟙 _ ≫
        (DrinfeldCenter.forget (linearMonoidalCat k C.carrier)).map
          ((λ_ (𝟙_ _)).inv ≫ (ε (DrinfeldCenter.ofReverseBraided (linearMonoidalCat k C.carrier).carrier) ⊗ₘ
            ε (DrinfeldCenter.ofBraided (linearMonoidalCat k C.carrier).carrier))))
    rw [hε]
    refine Eq.trans ?_ (?_ : (λ_ (𝟙_ C.carrier)).inv = _)
    · exact RegularEnd.unit_exchange_one (C := C.carrier)
    · have hl : (DrinfeldCenter.forget C.carrier).map
          ((DrinfeldCenter.forget (DrinfeldCenter C.carrier)).map
            (λ_ (𝟙_ (DrinfeldCenter (DrinfeldCenter C.carrier)))).inv) =
          (λ_ (𝟙_ C.carrier)).inv :=
        (congrArg (DrinfeldCenter.forget C.carrier).map
          (DrinfeldCenter.forget_map_leftUnitor_inv _)).trans
          (DrinfeldCenter.forget_map_leftUnitor_inv (𝟙_ (DrinfeldCenter C.carrier)))
      change _ = 𝟙 (𝟙_ C.carrier) ≫ (DrinfeldCenter.forget C.carrier).map
          ((DrinfeldCenter.forget (DrinfeldCenter C.carrier)).map
            (λ_ (𝟙_ (DrinfeldCenter (DrinfeldCenter C.carrier)))).inv) ≫
        (𝟙 (𝟙_ C.carrier) ⊗ₘ 𝟙 (𝟙_ C.carrier))
      rw [hl, Category.id_comp]
      exact ((congrArg (_ ≫ ·) (MonoidalCategory.id_tensorHom_id _ _)).trans
        (Category.comp_id _)).symm
  · rintro ⟨a, b⟩ ⟨a', b'⟩
    apply DrinfeldCenter.hom_ext
    let A : C.carrier := (DrinfeldCenter.forget C.carrier).obj a
    let A' : C.carrier := (DrinfeldCenter.forget C.carrier).obj a'
    let B : C.carrier := (DrinfeldCenter.forget C.carrier).obj b
    let B' : C.carrier := (DrinfeldCenter.forget C.carrier).obj b'
    have hZ : (DrinfeldCenter.forget (DrinfeldCenter C.carrier)).map
        (tensorμ ((DrinfeldCenter.ofReverseBraided (DrinfeldCenter C.carrier)).obj a)
          ((DrinfeldCenter.ofBraided (DrinfeldCenter C.carrier)).obj b)
          ((DrinfeldCenter.ofReverseBraided (DrinfeldCenter C.carrier)).obj a')
          ((DrinfeldCenter.ofBraided (DrinfeldCenter C.carrier)).obj b')) =
        @tensorμ (DrinfeldCenter C.carrier) _ _ _ a b a' b' := by
      refine (RegularEnd.forget_map_tensorμ _ _ _ _).trans ?_
      delta tensorμ
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rfl
    change ((RegularEnd.rightIso (regularCentralFun C (a, b)) ((A' ⊗ 𝟙_ C.carrier) ⊗ B')).inv ≫
        𝟙 _) ≫ ((endCat.toHom (regular C)).map ((DrinfeldCenter.forget _).map
          (μ (regular C).endBimodule.functor (a, b) (a', b')))).1.app (𝟙_ C.carrier) ≫
          (ρ_ (A ⊗ A')).hom ▷ (B ⊗ B') =
      ((ρ_ A).hom ▷ B ⊗ₘ (ρ_ A').hom ▷ B') ≫ 𝟙 _ ≫ (DrinfeldCenter.forget C.carrier).map
        ((DrinfeldCenter.forget (DrinfeldCenter C.carrier)).map
          (tensorμ ((DrinfeldCenter.ofReverseBraided (DrinfeldCenter C.carrier)).obj a)
            ((DrinfeldCenter.ofBraided (DrinfeldCenter C.carrier)).obj b)
            ((DrinfeldCenter.ofReverseBraided (DrinfeldCenter C.carrier)).obj a')
            ((DrinfeldCenter.ofBraided (DrinfeldCenter C.carrier)).obj b'))) ≫
        (𝟙 (A ⊗ A') ⊗ₘ 𝟙 (B ⊗ B'))
    refine (congrArg (fun t => _ ≫ t ≫ _) (hμ a a' b b')).trans ?_
    refine Eq.trans ?_ (congrArg (fun t => _ ≫ 𝟙 _ ≫ t ≫ _)
      ((congrArg (DrinfeldCenter.forget C.carrier).map hZ).trans
        (RegularEnd.forget_map_tensorμ a b a' b'))).symm
    exact RegularEnd.eq_of_exchange
      (RegularEnd.rightIso (regularCentralFun C (a, b)) ((A' ⊗ 𝟙_ C.carrier) ⊗ B'))
      (RegularEnd.tensorator_exchange b A A' B')

end TensorCat.FinBimodCat
