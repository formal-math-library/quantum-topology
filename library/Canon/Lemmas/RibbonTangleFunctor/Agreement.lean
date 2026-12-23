import Canon.CategoryTheory.Monoidal.Functor.Strong
import Canon.TensorCat.StrictMonoidal
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Morphisms at which two strict monoidal functors agree

Two strict monoidal functors on a strict braided category that agree at the objects agree at a
class of morphisms that is closed under composites, inverses and tensor products. If they agree at
the evaluation and coevaluation of a dual pair `(a, a')` and at the braidings of `a`, then they
agree at the braidings of `a'`.

## Main definition

* `Agree G F f`: the functors `G` and `F` have the same value at `f`, as arrows.
-/

open CategoryTheory MonoidalCategory

universe v₁ u₁ v u

namespace ComparisonTheorems.RibbonTangleFunctor

section Dual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The braiding of a dual object `a'` with `b` is the mate of the inverse braiding of `a` with
`b`. -/
theorem braiding_dual_left (a a' b : C) [ExactPairing a a'] :
    (β_ a' b).hom = tensorRightHomEquiv (a' ⊗ b) a a' b ((α_ a' b a).hom ≫ a' ◁ (β_ a b).inv ≫
      (α_ a' a b).inv ≫ ε_ a a' ▷ b ≫ (λ_ b).hom) := by
  rw [← Equiv.symm_apply_eq]
  have h := BraidedCategory.braiding_naturality_left (ε_ a a') b
  rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at h
  replace h := congrArg (fun f => (α_ a' b a).hom ≫ a' ◁ (β_ a b).inv ≫ (α_ a' a b).inv ≫ f ≫
    (ρ_ b).hom) h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
  simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk, h]
  simp

/-- The inverse of the braiding of `b` with a dual object `a'` is the mate of the braiding of `b`
with `a`. -/
theorem braiding_dual_right (a a' b : C) [ExactPairing a a'] :
    (β_ b a').inv = tensorRightHomEquiv (a' ⊗ b) a a' b ((α_ a' b a).hom ≫ a' ◁ (β_ b a).hom ≫
      (α_ a' a b).inv ≫ ε_ a a' ▷ b ≫ (λ_ b).hom) := by
  rw [← Equiv.symm_apply_eq]
  have h := BraidedCategory.braiding_naturality_right b (ε_ a a')
  rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at h
  replace h := congrArg (fun f => (β_ b a').inv ▷ a ≫ (α_ b a' a).hom ≫ f ≫ (λ_ b).hom) h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
  simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk, h]
  simp

end Dual

variable {T : Type u₁} [Category.{v₁} T] {C : Type u} [Category.{v} C]

/-- Two functors have the same value at the morphism `f`. -/
def Agree (G F : T ⥤ C) {x y : T} (f : x ⟶ y) : Prop :=
  Arrow.mk (G.map f) = Arrow.mk (F.map f)

namespace Agree

variable {G F : T ⥤ C} {x y z : T}

/-- Functors that agree at two morphisms agree at the composite. -/
theorem comp {f : x ⟶ y} {g : y ⟶ z} (hf : Agree G F f) (hg : Agree G F g) :
    Agree G F (f ≫ g) := by
  have key : ∀ {a b c a' b' c' : C} {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'},
      Arrow.mk f = Arrow.mk f' → Arrow.mk g = Arrow.mk g' →
        Arrow.mk (f ≫ g) = Arrow.mk (f' ≫ g') := by
    rintro a b c a' b' c' f g f' g' ⟨⟩ ⟨⟩
    rfl
  rw [Agree, G.map_comp, F.map_comp]
  exact key hf hg

/-- Functors that agree at an isomorphism agree at the inverse. -/
theorem inv {f : x ≅ y} (hf : Agree G F f.hom) : Agree G F f.inv := by
  have key : ∀ {a b a' b' : C} {f : a ≅ b} {f' : a' ≅ b'},
      Arrow.mk f.hom = Arrow.mk f'.hom → Arrow.mk f.inv = Arrow.mk f'.inv := by
    rintro a b a' b' f f' h
    obtain rfl : a = a' := congrArg Arrow.leftFunc.obj h
    obtain rfl : b = b' := congrArg Arrow.rightFunc.obj h
    rw [Iso.ext (Arrow.mk_injective _ _ h)]
  exact key (f := G.mapIso f) (f' := F.mapIso f) hf

/-- Functors that agree at an object agree at its identity. -/
theorem id (hx : G.obj x = F.obj x) : Agree G F (𝟙 x) := by
  rw [Agree, G.map_id, F.map_id, hx]

/-- Functors that agree at an object agree at every identification with this object. -/
theorem eqToHom (hx : G.obj x = F.obj x) (h : x = y) : Agree G F (eqToHom h) := by
  subst h
  exact id hx

variable [MonoidalCategory T]

section Strict

variable [TensorCat.IsStrictMonoidal T] (hobj : ∀ x, G.obj x = F.obj x)

include hobj

/-- Functors that agree at the objects agree at the associators of a strict category. -/
theorem associator (x y z : T) : Agree G F (α_ x y z).hom := by
  rw [TensorCat.IsStrictMonoidal.associator_eq]
  exact eqToHom (hobj _) _

/-- Functors that agree at the objects agree at the left unitors of a strict category. -/
theorem leftUnitor (x : T) : Agree G F (λ_ x).hom := by
  rw [TensorCat.IsStrictMonoidal.unitor_unit_tensor_eq]
  exact eqToHom (hobj _) _

/-- Functors that agree at the objects agree at the right unitors of a strict category. -/
theorem rightUnitor (x : T) : Agree G F (ρ_ x).hom := by
  rw [TensorCat.IsStrictMonoidal.unitor_tensor_unit_eq]
  exact eqToHom (hobj _) _

/-- Functors that agree at the objects agree at the braidings with the unit object. -/
theorem braiding_unit [BraidedCategory T] (a : T) :
    Agree G F (β_ a (𝟙_ T)).hom ∧ Agree G F (β_ (𝟙_ T) a).hom := by
  rw [braiding_tensorUnit_right, braiding_tensorUnit_left]
  exact ⟨(rightUnitor hobj a).comp (inv (leftUnitor hobj a)),
    (leftUnitor hobj a).comp (inv (rightUnitor hobj a))⟩

end Strict

variable [MonoidalCategory C]

/-- A strict monoidal functor preserves the tensor product of two morphisms. -/
theorem arrow_map_tensorHom (hG : ∃ _ : G.Monoidal, Functor.Monoidal.IsStrict G) {x y x' y' : T}
    (f : x ⟶ y) (f' : x' ⟶ y') :
    Arrow.mk (G.map (f ⊗ₘ f')) = Arrow.mk (G.map f ⊗ₘ G.map f') := by
  obtain ⟨_, -, h⟩ := hG
  obtain ⟨e, he⟩ := h x x'
  obtain ⟨e', he'⟩ := h y y'
  refine (Arrow.mk_eq_mk_iff _ _).2 ⟨e.symm, e'.symm, ?_⟩
  rw [← cancel_epi (Functor.LaxMonoidal.μ G x x'), ← Functor.LaxMonoidal.μ_natural, he, he']
  simp

variable (hG : ∃ _ : G.Monoidal, Functor.Monoidal.IsStrict G)
  (hF : ∃ _ : F.Monoidal, Functor.Monoidal.IsStrict F)

include hG hF

/-- Strict monoidal functors that agree at two morphisms agree at the tensor product. -/
theorem tensor {x y x' y' : T} {f : x ⟶ y} {f' : x' ⟶ y'} (hf : Agree G F f)
    (hf' : Agree G F f') : Agree G F (f ⊗ₘ f') := by
  have key : ∀ {a b c d a' b' c' d' : C} {f : a ⟶ b} {g : c ⟶ d} {f' : a' ⟶ b'} {g' : c' ⟶ d'},
      Arrow.mk f = Arrow.mk f' → Arrow.mk g = Arrow.mk g' →
        Arrow.mk (f ⊗ₘ g) = Arrow.mk (f' ⊗ₘ g') := by
    rintro a b c d a' b' c' d' f g f' g' ⟨⟩ ⟨⟩
    rfl
  exact (arrow_map_tensorHom hG f f').trans ((key hf hf').trans (arrow_map_tensorHom hF f f').symm)

variable (hobj : ∀ x, G.obj x = F.obj x)

include hobj

/-- Strict monoidal functors that agree at a morphism agree at its tensor product with an object on
the right. -/
theorem whiskerRight {f : x ⟶ y} (hf : Agree G F f) (z : T) : Agree G F (f ▷ z) := by
  rw [← tensorHom_id]
  exact tensor hG hF hf (id (hobj z))

/-- Strict monoidal functors that agree at a morphism agree at its tensor product with an object on
the left. -/
theorem whiskerLeft {f : x ⟶ y} (hf : Agree G F f) (z : T) : Agree G F (z ◁ f) := by
  rw [← id_tensorHom]
  exact tensor hG hF (id (hobj z)) hf

variable [TensorCat.IsStrictMonoidal T]

/-- Strict monoidal functors that agree at a morphism and at a coevaluation agree at the mate of the
morphism. -/
theorem tensorRightHomEquiv {a a' : T} [ExactPairing a a'] (hη : Agree G F (η_ a a'))
    {f : x ⊗ a ⟶ y} (hf : Agree G F f) : Agree G F (tensorRightHomEquiv x a a' y f) :=
  (inv (rightUnitor hobj x)).comp ((whiskerLeft hG hF hobj hη x).comp
    ((inv (associator hobj x a a')).comp (whiskerRight hG hF hobj hf a')))

variable [BraidedCategory T]

/-- Strict monoidal functors that agree at a dual pair `(a, a')` and at the braiding of `a` with `b`
agree at the braiding of `a'` with `b`. -/
theorem braiding_dual_left {a a' b : T} [ExactPairing a a'] (hη : Agree G F (η_ a a'))
    (hε : Agree G F (ε_ a a')) (h : Agree G F (β_ a b).hom) : Agree G F (β_ a' b).hom := by
  rw [RibbonTangleFunctor.braiding_dual_left a a' b]
  exact tensorRightHomEquiv hG hF hobj hη ((associator hobj _ _ _).comp
    ((whiskerLeft hG hF hobj (inv h) a').comp ((inv (associator hobj _ _ _)).comp
      ((whiskerRight hG hF hobj hε b).comp (leftUnitor hobj b)))))

/-- Strict monoidal functors that agree at a dual pair `(a, a')` and at the braiding of `b` with `a`
agree at the braiding of `b` with `a'`. -/
theorem braiding_dual_right {a a' b : T} [ExactPairing a a'] (hη : Agree G F (η_ a a'))
    (hε : Agree G F (ε_ a a')) (h : Agree G F (β_ b a).hom) : Agree G F (β_ b a').hom := by
  refine inv (f := (β_ b a').symm) ?_
  rw [Iso.symm_hom, RibbonTangleFunctor.braiding_dual_right a a' b]
  exact tensorRightHomEquiv hG hF hobj hη ((associator hobj _ _ _).comp
    ((whiskerLeft hG hF hobj h a').comp ((inv (associator hobj _ _ _)).comp
      ((whiskerRight hG hF hobj hε b).comp (leftUnitor hobj b)))))

/-- Strict monoidal functors that agree at the braidings of two objects with a third one agree at
the braiding of the tensor product. -/
theorem braiding_tensor_left {a b c : T} (ha : Agree G F (β_ a c).hom)
    (hb : Agree G F (β_ b c).hom) : Agree G F (β_ (a ⊗ b) c).hom := by
  rw [BraidedCategory.braiding_tensor_left_hom]
  exact (associator hobj _ _ _).comp ((whiskerLeft hG hF hobj hb a).comp
    ((inv (associator hobj _ _ _)).comp ((whiskerRight hG hF hobj ha b).comp
      (associator hobj _ _ _))))

/-- Strict monoidal functors that agree at the braidings of an object with two others agree at the
braiding with the tensor product. -/
theorem braiding_tensor_right {a b c : T} (hb : Agree G F (β_ a b).hom)
    (hc : Agree G F (β_ a c).hom) : Agree G F (β_ a (b ⊗ c)).hom := by
  rw [BraidedCategory.braiding_tensor_right_hom]
  exact (inv (associator hobj _ _ _)).comp ((whiskerRight hG hF hobj hb c).comp
    ((associator hobj _ _ _).comp ((whiskerLeft hG hF hobj hc b).comp
      (inv (associator hobj _ _ _)))))

end Agree

end ComparisonTheorems.RibbonTangleFunctor
