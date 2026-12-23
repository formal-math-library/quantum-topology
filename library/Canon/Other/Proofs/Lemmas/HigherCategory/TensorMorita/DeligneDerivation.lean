import Canon.Other.Proofs.Category.DeligneProduct
import Canon.Other.Proofs.HigherCategory.TensorMorita.Bundled
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Derivations of a Deligne product

A natural endomorphism `δ` of the identity of a finite tensor category with
`δ (X ⊗ Y) = δ X ⊗ 1 + 1 ⊗ δ Y` extends to one of a Deligne product, acting on the first factor.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w

variable {k : Type w} [Field k] {C D P : FiniteTensorCat.{w, w, w + 1} k}

/-- The component at `X` of an endomorphism of the identity, as an endomorphism of `X`. -/
abbrev endApp {A : Type*} [Category A] (δ : 𝟭 A ⟶ 𝟭 A) (X : A) : X ⟶ X :=
  δ.app X

/-- A natural endomorphism of the identity with the Leibniz rule. -/
def IsDerivation {A : Type*} [Category A] [MonoidalCategory A] [Preadditive A]
    (δ : 𝟭 A ⟶ 𝟭 A) : Prop :=
  ∀ X Y : A, endApp δ (X ⊗ Y) = endApp δ X ▷ Y + X ◁ endApp δ Y

variable (box : C.carrier × D.carrierᴹᵒᵖ ⥤ P.carrier) [box.Monoidal]

omit [box.Monoidal] in
theorem natTrans_ext_of_isDeligneProduct
    (h : IsDeligneProduct k (Functor.curry.obj ((𝟭 C.carrier).prod (mopFunctor D.carrier) ⋙ box)))
    {A : Type (w + 1)} [Category.{w} A] [Abelian A] [Linear k A] {G G' : P.carrier ⥤ A}
    (hG : IsRightExactLinear k G) (hG' : IsRightExactLinear k G') {α β : G ⟶ G'}
    (hαβ : ∀ c d, α.app (box.obj (c, MonoidalOpposite.mop d)) =
      β.app (box.obj (c, MonoidalOpposite.mop d))) : α = β :=
  (h.map_bijective A G G' hG hG').1 (NatTrans.ext (funext fun c => NatTrans.ext (funext fun d =>
    hαβ c d)))

theorem exists_derivation_of_isDeligneProduct
    (h : IsDeligneProduct k (Functor.curry.obj ((𝟭 C.carrier).prod (mopFunctor D.carrier) ⋙ box)))
    (δ : 𝟭 C.carrier ⟶ 𝟭 C.carrier) (hδ : IsDerivation δ) :
    ∃ e : 𝟭 P.carrier ⟶ 𝟭 P.carrier,
      (∀ c d, endApp e (box.obj (c, MonoidalOpposite.mop d)) =
        box.map ((endApp δ c, 𝟙 (MonoidalOpposite.mop d)) :
          (c, MonoidalOpposite.mop d) ⟶ (c, MonoidalOpposite.mop d))) ∧ IsDerivation e := by
  let B := Functor.curry.obj ((𝟭 C.carrier).prod (mopFunctor D.carrier) ⋙ box)
  have hI : IsRightExactLinear k (𝟭 P.carrier) := ⟨inferInstance, inferInstance, inferInstance⟩
  let θ : B ⋙ (Functor.whiskeringRight _ _ _).obj (𝟭 P.carrier) ⟶
      B ⋙ (Functor.whiskeringRight _ _ _).obj (𝟭 P.carrier) :=
    { app := fun c =>
        { app := fun d => (B.map (δ.app c)).app d
          naturality := fun d d' g => (B.map (δ.app c)).naturality g }
      naturality := fun c c' f => by
        ext d
        change (B.map f).app d ≫ (B.map (δ.app c')).app d = (B.map (δ.app c)).app d ≫
          (B.map f).app d
        rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp]
        exact congrArg (fun g => (B.map g).app d) (δ.naturality f) }
  obtain ⟨e, he⟩ := (h.map_bijective P.carrier _ _ hI hI).2 θ
  have heq : ∀ c d, endApp e (box.obj (c, MonoidalOpposite.mop d)) =
      box.map ((endApp δ c, 𝟙 (MonoidalOpposite.mop d)) :
        (c, MonoidalOpposite.mop d) ⟶ (c, MonoidalOpposite.mop d)) := fun c d => by
    exact congr_app (congr_app he c) d
  refine ⟨e, heq, fun X Y => ?_⟩
  have hR : ∀ Z : P.carrier, IsRightExactLinear k (tensorRight Z) := fun Z =>
    ⟨inferInstanceAs (tensorRight Z).Additive, inferInstanceAs ((tensorRight Z).Linear k),
      inferInstanceAs (PreservesFiniteColimits (tensorRight Z))⟩
  have hL : ∀ Z : P.carrier, IsRightExactLinear k (tensorLeft Z) := fun Z =>
    ⟨inferInstanceAs (tensorLeft Z).Additive, inferInstanceAs ((tensorLeft Z).Linear k),
      inferInstanceAs (PreservesFiniteColimits (tensorLeft Z))⟩
  let lhsR : ∀ Z, tensorRight Z ⟶ tensorRight Z := fun Z => Functor.whiskerLeft (tensorRight Z) e
  let rhsR : ∀ Z, tensorRight Z ⟶ tensorRight Z := fun Z =>
    (show tensorRight Z ⟶ tensorRight Z from Functor.whiskerRight e (tensorRight Z)) +
      (curriedTensor P.carrier).flip.map (endApp e Z)
  let lhsL : ∀ Z, tensorLeft Z ⟶ tensorLeft Z := fun Z => Functor.whiskerLeft (tensorLeft Z) e
  let rhsL : ∀ Z, tensorLeft Z ⟶ tensorLeft Z := fun Z =>
    (curriedTensor P.carrier).map (endApp e Z) +
      (show tensorLeft Z ⟶ tensorLeft Z from Functor.whiskerRight e (tensorLeft Z))
  have key : ∀ c d c' d', endApp e (box.obj (c, MonoidalOpposite.mop d) ⊗
      box.obj (c', MonoidalOpposite.mop d')) =
      endApp e (box.obj (c, MonoidalOpposite.mop d)) ▷ box.obj (c', MonoidalOpposite.mop d') +
        box.obj (c, MonoidalOpposite.mop d) ◁
          endApp e (box.obj (c', MonoidalOpposite.mop d')) := by
    intro c d c' d'
    let x : C.carrier × D.carrierᴹᵒᵖ := (c, MonoidalOpposite.mop d)
    let y : C.carrier × D.carrierᴹᵒᵖ := (c', MonoidalOpposite.mop d')
    rw [← cancel_mono (Functor.LaxMonoidal.μ box x y), Preadditive.add_comp, heq, heq]
    change e.app _ ≫ _ = _
    refine (e.naturality (Functor.LaxMonoidal.μ box x y)).symm.trans ?_
    rw [Functor.id_map,
      Functor.LaxMonoidal.μ_natural_left box ((endApp δ c, 𝟙 _) : x ⟶ x) y,
      Functor.LaxMonoidal.μ_natural_right box x ((endApp δ c', 𝟙 _) : y ⟶ y),
        ← Preadditive.comp_add]
    congr 1
    have h₀ : e.app (box.obj (x ⊗ y)) = _ := heq (c ⊗ c') (d' ⊗ d)
    obtain ⟨_, -, -⟩ := h.isRightExactBilinear.rightExactLinear_right (d' ⊗ d)
    refine h₀.trans ?_
    have hadd : ∀ f g : c ⊗ c' ⟶ c ⊗ c',
        box.map ((f + g, 𝟙 _) : x ⊗ y ⟶ x ⊗ y) =
          box.map ((f, 𝟙 _) : x ⊗ y ⟶ x ⊗ y) + box.map ((g, 𝟙 _) : x ⊗ y ⟶ x ⊗ y) :=
      fun f g => (B.flip.obj (d' ⊗ d)).map_add
    rw [hδ]
    refine (hadd _ _).trans (congrArg₂ (· + ·) (congrArg box.map ?_) (congrArg box.map ?_))
    · exact Prod.ext rfl (id_whiskerRight _ _).symm
    · exact Prod.ext rfl (MonoidalCategory.whiskerLeft_id _ _).symm
  have h₁ : ∀ Z c' d', lhsR (box.obj (c', MonoidalOpposite.mop d')) =
      rhsR (box.obj (c', MonoidalOpposite.mop d')) →
        (lhsL Z).app (box.obj (c', MonoidalOpposite.mop d')) =
          (rhsL Z).app (box.obj (c', MonoidalOpposite.mop d')) :=
    fun Z c' d' hZ => (congr_app hZ Z :)
  have h₂ : lhsL X = rhsL X :=
    natTrans_ext_of_isDeligneProduct box h (hL X) (hL X) fun c' d' =>
      h₁ X c' d' (natTrans_ext_of_isDeligneProduct box h (hR _) (hR _) fun c d => key c d c' d')
  exact congr_app h₂ Y

end Canon
