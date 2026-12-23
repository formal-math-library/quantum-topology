/-
Basic facts on the relation between a pair of bimodule functors and a functor that they
induce, with respect to two balanced functors.
-/
import Canon.Lemmas.TensorCat.InducedFunctor
import Canon.Lemmas.TensorCat.PointedSkelBimodule
import Canon.TensorCat.BimoduleBalancedAction

/-!
# Basic facts on induced functors

* The identity functor is induced by the pair of identity functors.
* For a bimodule functor `F : M → M'`, the functor `F` itself is induced by the pair
  `(𝟭 A, F)` with respect to the left action functors `A × M → M` and `A × M' → M'`, through
  the lineator of `F`; likewise by the pair `(F, 𝟭 B)` with respect to the right action
  functors. These are the naturality of the unit laws `A ⊠ M ≃ M` and `M ⊠ B ≃ M`.
* On the pointed category of a group, the identity functor with left lineator twisted by a
  character is induced by the pair of identity functors only if the character is trivial;
  for the sign character of the group with two elements it is not.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

section Identity

variable {k : Type w} [Field k]
variable {A B C : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [BimoduleCategory B C N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [BimoduleCategory A C P]

/-- The identity functor of `P` is induced by the identity functors of `M` and `N`, with
respect to any balanced functor `M × N → P` whose functors of one variable are linear for
the outer actions, taken twice. -/
theorem isInducedFunctor_id (b : BalancedFunctor k B M N P)
    [∀ n : N, Functor.LeftLinear (b.functor.flip.obj n) A]
    [∀ m : M, Functor.RightLinear (b.functor.obj m) C] :
    IsInducedFunctor b b (BimoduleFunctor.id k A B M) (BimoduleFunctor.id k B C N)
      (BimoduleFunctor.id k A C P) := by
  refine ⟨fun m n => Iso.refl _, ?_, ?_, ?_, ?_⟩
  · intro m m' n n' f g
    simp
  · intro m β n
    simp
  · intro a m n
    simp
    rfl
  · intro m n c
    simp
    rfl

end Identity

section Actions

variable {k : Type w} [Field k]
variable {A B : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]
variable {M' : Type u} [Category.{v} M'] [Preadditive M'] [Linear k M']
  [MonoidalLeftAction A M'] [MonoidalRightAction B M'] [BimoduleCategory A B M']

/-- The left lineator of a bimodule functor `F : M → M'` exhibits `F` as induced by the pair
`(𝟭 A, F)`, with respect to the left action functors `A × M → M` and `A × M' → M'`. The four
conditions are the naturality and the associativity of that lineator and its compatibility
with the right lineator. -/
theorem isInducedFunctorIso_ofLeftAction [Preadditive A] [Linear k A]
    (h : IsRightExactBilinear k (MonoidalLeftAction.curriedAction A M))
    (h' : IsRightExactBilinear k (MonoidalLeftAction.curriedAction A M'))
    (F : BimoduleFunctor k A B M M') :
    IsInducedFunctorIso (BalancedFunctor.ofLeftAction k A M h)
      (BalancedFunctor.ofLeftAction k A M' h') (BimoduleFunctor.id k A A A) F F
      (fun a m => (Functor.LeftLinear.μₗIso F.toFunctor a m).symm) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a a' m m' f g
    change F.toFunctor.map (f ⊵ₗ m ≫ a' ⊴ₗ g) ≫ δₗ F.toFunctor a' m' =
      δₗ F.toFunctor a m ≫ f ⊵ₗ F.toFunctor.obj m ≫ a' ⊴ₗ F.toFunctor.map g
    simp [δₗ_naturality_left_assoc, δₗ_naturality_right]
  · intro a β m
    change F.toFunctor.map (αₗ a β m).hom ≫ δₗ F.toFunctor a (β ⊙ₗ m) ≫
        a ⊴ₗ δₗ F.toFunctor β m =
      δₗ F.toFunctor (a ⊗ β) m ≫ 𝟙 _ ⊵ₗ F.toFunctor.obj m ≫ (αₗ a β (F.toFunctor.obj m)).hom
    simp [δₗ_associativity]
  · intro a a' m
    change F.toFunctor.map (αₗ a a' m).hom ≫ δₗ F.toFunctor a (a' ⊙ₗ m) ≫
        a ⊴ₗ δₗ F.toFunctor a' m =
      δₗ F.toFunctor (a ⊗ a') m ≫ 𝟙 _ ⊵ₗ F.toFunctor.obj m ≫ (αₗ a a' (F.toFunctor.obj m)).hom
    simp [δₗ_associativity]
  · intro a m β
    change F.toFunctor.map (BimoduleCategory.middleAssocIso a m β).inv ≫
        δᵣ F.toFunctor (a ⊙ₗ m) β ≫ δₗ F.toFunctor a m ⊵ᵣ β =
      δₗ F.toFunctor a (m ⊙ᵣ β) ≫ a ⊴ₗ δᵣ F.toFunctor m β ≫
        (BimoduleCategory.middleAssocIso a (F.toFunctor.obj m) β).inv
    have := F.middle a m β
    rw [← Functor.mapIso_inv, Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc,
      Iso.eq_comp_inv]
    simp only [Category.assoc, Functor.mapIso_hom]
    exact this.symm

/-- A bimodule functor `F : M → M'` is induced by the pair `(𝟭 A, F)`, with respect to the
left action functors `A × M → M` and `A × M' → M'`: the isomorphisms
`F (a ⊙ₗ m) ≅ a ⊙ₗ F m` are the left lineator of `F`. -/
theorem isInducedFunctor_ofLeftAction [Preadditive A] [Linear k A]
    (h : IsRightExactBilinear k (MonoidalLeftAction.curriedAction A M))
    (h' : IsRightExactBilinear k (MonoidalLeftAction.curriedAction A M'))
    (F : BimoduleFunctor k A B M M') :
    IsInducedFunctor (BalancedFunctor.ofLeftAction k A M h)
      (BalancedFunctor.ofLeftAction k A M' h') (BimoduleFunctor.id k A A A) F F :=
  ⟨_, isInducedFunctorIso_ofLeftAction h h' F⟩

/-- A bimodule functor `F : M → M'` is induced by the pair `(F, 𝟭 B)`, with respect to the
right action functors `M × B → M` and `M' × B → M'`: the isomorphisms
`F (m ⊙ᵣ b) ≅ F m ⊙ᵣ b` are the right lineator of `F`. -/
theorem isInducedFunctor_ofRightAction [Preadditive B] [Linear k B]
    (h : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M))
    (h' : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M'))
    (F : BimoduleFunctor k A B M M') :
    IsInducedFunctor (BalancedFunctor.ofRightAction k B M h)
      (BalancedFunctor.ofRightAction k B M' h') F (BimoduleFunctor.id k B B B) F := by
  refine ⟨fun m β => (Functor.RightLinear.μᵣIso F.toFunctor m β).symm, ?_, ?_, ?_, ?_⟩
  · intro m m' β β' f g
    change F.toFunctor.map (f ⊵ᵣ β ≫ m' ⊴ᵣ g) ≫ δᵣ F.toFunctor m' β' =
      δᵣ F.toFunctor m β ≫ F.toFunctor.map f ⊵ᵣ β ≫ F.toFunctor.obj m' ⊴ᵣ g
    simp [δᵣ_naturality_left_assoc, δᵣ_naturality_right]
  · intro m β β'
    change F.toFunctor.map (αᵣ m β β').inv ≫ δᵣ F.toFunctor m (β ⊗ β') ≫
        F.toFunctor.obj m ⊴ᵣ 𝟙 _ =
      δᵣ F.toFunctor (m ⊙ᵣ β) β' ≫ δᵣ F.toFunctor m β ⊵ᵣ β' ≫
        (αᵣ (F.toFunctor.obj m) β β').inv
    have := δᵣ_associativity F.toFunctor m β β'
    rw [← Functor.mapIso_inv, Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc,
      Iso.eq_comp_inv]
    simp only [Category.assoc, Functor.mapIso_hom, MonoidalRightAction.actionHomRight_id,
      Category.comp_id]
    exact this
  · intro a m β
    change F.toFunctor.map (BimoduleCategory.middleAssocIso a m β).hom ≫
        δₗ F.toFunctor a (m ⊙ᵣ β) ≫ a ⊴ₗ δᵣ F.toFunctor m β =
      δᵣ F.toFunctor (a ⊙ₗ m) β ≫ δₗ F.toFunctor a m ⊵ᵣ β ≫
        (BimoduleCategory.middleAssocIso a (F.toFunctor.obj m) β).hom
    exact F.middle a m β
  · intro m β β'
    change F.toFunctor.map (αᵣ m β β').hom ≫ δᵣ F.toFunctor (m ⊙ᵣ β) β' ≫
        δᵣ F.toFunctor m β ⊵ᵣ β' =
      δᵣ F.toFunctor m (β ⊗ β') ≫ F.toFunctor.obj m ⊴ᵣ 𝟙 _ ≫
        (αᵣ (F.toFunctor.obj m) β β').hom
    simp [δᵣ_associativity]

end Actions

section Twist

/-- On the pointed category of a group `G`, regarded as a bimodule category over itself, the
identity functor with left lineator twisted by a character `χ` is induced by the pair of
identity functors, with respect to the tensor product taken twice, only if `χ` is trivial:
the isomorphisms `e` would have to absorb the scalars `χ a` while being constant along the
balancing and the right lineator. -/
theorem isInducedFunctor_twistedId_iff (k : Type) [Field k] (G : Type) [Group G]
    (χ : G →* kˣ) :
    IsInducedFunctor
        (BalancedFunctor.ofLeftAction k (PointedSkel k G) (PointedSkel k G)
          (PointedSkel.isRightExactBilinear_leftAction k G))
        (BalancedFunctor.ofLeftAction k (PointedSkel k G) (PointedSkel k G)
          (PointedSkel.isRightExactBilinear_leftAction k G))
        (BimoduleFunctor.id k (PointedSkel k G) (PointedSkel k G) (PointedSkel k G))
        (BimoduleFunctor.id k (PointedSkel k G) (PointedSkel k G) (PointedSkel k G))
        (PointedSkel.twistedId χ) ↔ χ = 1 := by
  constructor
  · rintro ⟨e, -, hbal, hleft, hright⟩
    have h2 : ∀ x b y : G, (e ⟨x⟩ ⟨b * y⟩).hom.1 = (e ⟨x * b⟩ ⟨y⟩).hom.1 := by
      intro x b y
      have h : (1 : k) * ((e ⟨x⟩ ⟨b * y⟩).hom.1 * 1) = (e ⟨x * b⟩ ⟨y⟩).hom.1 * (1 * 1) :=
        congrArg Subtype.val (hbal ⟨x⟩ ⟨b⟩ ⟨y⟩)
      simpa using h
    have h3 : ∀ a x y : G, (χ a : k) * (e ⟨x⟩ ⟨y⟩).hom.1 = (e ⟨a * x⟩ ⟨y⟩).hom.1 := by
      intro a x y
      have h : (1 : k) * ((χ a : k) * (e ⟨x⟩ ⟨y⟩).hom.1) = (e ⟨a * x⟩ ⟨y⟩).hom.1 * (1 * 1) :=
        congrArg Subtype.val (hleft ⟨a⟩ ⟨x⟩ ⟨y⟩)
      simpa using h
    have h4 : ∀ x y z : G, (e ⟨x⟩ ⟨y⟩).hom.1 = (e ⟨x⟩ ⟨y * z⟩).hom.1 := by
      intro x y z
      have h : ((1⁻¹ : kˣ) : k) * (1 * (e ⟨x⟩ ⟨y⟩).hom.1) =
          (e ⟨x⟩ ⟨y * z⟩).hom.1 * (1 * ((1⁻¹ : kˣ) : k)) :=
        congrArg Subtype.val (hright ⟨x⟩ ⟨y⟩ ⟨z⟩)
      simpa using h
    ext g
    have h0 : (e (⟨1⟩ : PointedSkel k G) ⟨1⟩).hom.1 ≠ 0 := PointedSkel.iso_hom_val_ne_zero _
    have ha := h3 g 1 1
    have hb := h2 1 g 1
    have hc := h4 1 1 g
    rw [mul_one] at ha hb
    rw [one_mul] at hb hc
    rw [← hb, ← hc] at ha
    simpa using mul_right_cancel₀ h0 (ha.trans (one_mul _).symm)
  · rintro rfl
    refine ⟨fun m n => Iso.refl _, ?_, ?_, ?_, ?_⟩
    · intro m m' n n' f g
      exact PointedSkel.hom_ext (by
        change (f.1 * g.1) * 1 = 1 * (f.1 * g.1)
        ring)
    · intro m β n
      exact PointedSkel.hom_ext (by
        change (1 : k) * (1 * 1) = 1 * (1 * 1)
        ring)
    · intro a m n
      exact PointedSkel.hom_ext (by
        change (1 : k) * (((1 : kˣ) : k) * 1) = 1 * (1 * 1)
        simp)
    · intro m n c
      exact PointedSkel.hom_ext (by
        change ((1⁻¹ : kˣ) : k) * (1 * 1) = 1 * (1 * ((1⁻¹ : kˣ) : k))
        ring)

/-- Over `ℚ`, on the pointed category of the group `{1, -1}`, the identity functor with left
lineator twisted by the sign character is not induced by the pair of identity functors. -/
theorem not_isInducedFunctor_twistedId_signChar :
    ¬ IsInducedFunctor
        (BalancedFunctor.ofLeftAction ℚ (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ)
          (PointedSkel.isRightExactBilinear_leftAction ℚ ℤˣ))
        (BalancedFunctor.ofLeftAction ℚ (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ)
          (PointedSkel.isRightExactBilinear_leftAction ℚ ℤˣ))
        (BimoduleFunctor.id ℚ (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ))
        (BimoduleFunctor.id ℚ (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ))
        (PointedSkel.twistedId PointedSkel.signChar) := fun h =>
  PointedSkel.signChar_ne_one ((isInducedFunctor_twistedId_iff ℚ ℤˣ PointedSkel.signChar).1 h)

end Twist

end TensorCat
