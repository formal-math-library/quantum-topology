/-
Tensoring on the left with an object of a braided tensor category as an endomorphism of the
identity centered bimodule category of its regular central algebra.
-/
import Canon.Lemmas.PrTensor.RegularCentral
import Canon.PrTensor.Centered

/-!
# Tensoring on the left with an object of the Müger centre is a centered bimodule functor

Let `A` be a braided tensor category in the presentable setting. Tensoring on the left with an
object `w` is a bimodule functor from the regular bimodule category of `A` to itself,
`PrTensor.BimodCatB.tensorLeftHom A w`: its left lineator braids `w` past the acting object.
With respect to the centered structure of the identity centered bimodule category of the
regular central algebra of `A`, whose central functor is `(a, b) ↦ (a, β_{a,-}) ⊗
(b, β_{-,b}⁻¹)`, this functor is centered exactly when `w` is in the Müger centre of `A`: its
double braiding with every object is the identity. The mirror image, tensoring on the right, is
`PrTensor.CenteredBimod.exists_hom_toHom_eq_tensorRightHom_iff`.

## Main results

* `PrTensor.BimodCatB.tensorLeftHom A w`: tensoring on the left with `w`.
* `PrTensorLemmas.whiskerLeft_halfBraiding_eq_iff`,
  `PrTensorLemmas.braiding_comp_tensor_halfBraiding`: the two steps of the calculation, in a
  braided category.
* `PrTensor.CenteredBimod.exists_hom_toHom_eq_tensorLeftHom_iff`: tensoring on the left with `w`
  is a morphism of centered bimodule categories if and only if `w` is in the Müger centre.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory

universe v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

/-- For an object `X` of the Drinfeld centre of a braided category and objects `w`, `m`, moving
`X` past `m` inside `w ⊗ (X ⊗ m)` is braiding `w` past `X` and then moving `X` past `w ⊗ m`
exactly when, after tensoring with `m`, the braiding of `w` with `X` followed by the half-braiding
of `X` with `w` is the identity. -/
theorem whiskerLeft_halfBraiding_eq_iff (X : Center C) (w m : C) :
    (w ◁ (X.2.β m).hom) ≫ (α_ w m X.1).inv =
        ((α_ w X.1 m).inv ≫ ((β_ w X.1).hom ▷ m) ≫ (α_ X.1 w m).hom) ≫ (X.2.β (w ⊗ m)).hom ↔
      ((β_ w X.1).hom ≫ (X.2.β w).hom) ▷ m = 𝟙 ((w ⊗ X.1) ⊗ m) := by
  rw [X.2.monoidal w m]
  constructor
  · intro h
    have h1 := congrArg (fun t => (α_ w X.1 m).hom ≫ t ≫ (α_ w m X.1).hom ≫
      (w ◁ (X.2.β m).inv) ≫ (α_ w X.1 m).inv) h
    simpa using h1.symm
  · intro h
    have h1 : ((β_ w X.1).hom ▷ m) ≫ ((X.2.β w).hom ▷ m) = 𝟙 ((w ⊗ X.1) ⊗ m) := by
      rw [← MonoidalCategory.comp_whiskerRight, h]
    simp [reassoc_of% h1]

/-- In a braided category, the braiding of `w` with `a ⊗ b` followed by the composite that braids
`b` past `w` by the inverse of the braiding of `w` with `b` and `a` past `w` by the braiding is
the double braiding of `w` with `a`, tensored with `b`. -/
theorem braiding_comp_tensor_halfBraiding (a b w : C) :
    (β_ w (a ⊗ b)).hom ≫ (α_ a b w).hom ≫ (a ◁ (β_ w b).inv) ≫ (α_ a w b).inv ≫
        ((β_ a w).hom ▷ b) ≫ (α_ w a b).hom =
      (α_ w a b).inv ≫ (((β_ w a).hom ≫ (β_ a w).hom) ▷ b) ≫ (α_ w a b).hom := by
  rw [BraidedCategory.braiding_tensor_right_hom]
  simp

end PrTensorLemmas

namespace PrTensor

open CategoryTheory MonoidalCategory PrTensorLemmas TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] (A : BrTensCat k) (w : A.carrier)

/-- The left lineators of tensoring on the left with `w`: the isomorphisms
`w ⊗ (c ⊗ m) ≅ c ⊗ (w ⊗ m)` that braid `w` past the acting object `c`. -/
@[reducible]
def BrTensCat.tensorLeftLeftLinear : (tensorLeft w).LeftLinear A.carrier :=
  leftLinearOfLineator (tensorLeft w)
    (fun c m => (α_ w c m).symm ≪≫ whiskerRightIso (β_ w c) m ≪≫ α_ c w m)
    (fun f m => by
      change (w ◁ (f ▷ m)) ≫ (α_ w _ m).inv ≫ ((β_ w _).hom ▷ m) ≫ (α_ _ w m).hom =
        ((α_ w _ m).inv ≫ ((β_ w _).hom ▷ m) ≫ (α_ _ w m).hom) ≫ f ▷ (w ⊗ m)
      rw [associator_inv_naturality_middle_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
        BraidedCategory.braiding_naturality_right, MonoidalCategory.comp_whiskerRight_assoc,
        associator_naturality_left]
      simp only [Category.assoc])
    (fun c _ _ f => by
      change (w ◁ (c ◁ f)) ≫ (α_ w c _).inv ≫ ((β_ w c).hom ▷ _) ≫ (α_ c w _).hom =
        ((α_ w c _).inv ≫ ((β_ w c).hom ▷ _) ≫ (α_ c w _).hom) ≫ c ◁ (w ◁ f)
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
        associator_naturality_right]
      simp only [Category.assoc])
    (fun c c' m => by
      change ((α_ w (c ⊗ c') m).inv ≫ ((β_ w (c ⊗ c')).hom ▷ m) ≫ (α_ (c ⊗ c') w m).hom) ≫
          (α_ c c' (w ⊗ m)).hom =
        (w ◁ (α_ c c' m).hom) ≫
          ((α_ w c (c' ⊗ m)).inv ≫ ((β_ w c).hom ▷ (c' ⊗ m)) ≫ (α_ c w (c' ⊗ m)).hom) ≫
            c ◁ ((α_ w c' m).inv ≫ ((β_ w c').hom ▷ m) ≫ (α_ c' w m).hom)
      rw [BraidedCategory.braiding_tensor_right_hom]
      monoidal)
    (fun m => by
      change ((α_ w (𝟙_ A.carrier) m).inv ≫ ((β_ w (𝟙_ A.carrier)).hom ▷ m) ≫
          (α_ (𝟙_ A.carrier) w m).hom) ≫ (λ_ (w ⊗ m)).hom = w ◁ (λ_ m).hom
      rw [braiding_tensorUnit_right]
      monoidal)

/-- The right lineators of tensoring on the left with `w`: the associators
`w ⊗ (m ⊗ d) ≅ (w ⊗ m) ⊗ d`. -/
@[reducible]
def BrTensCat.tensorLeftRightLinear : (tensorLeft w).RightLinear A.carrier :=
  rightLinearOfLineator (tensorLeft w) (fun m d => (α_ w m d).symm)
    (fun m _ _ f => by
      change (w ◁ (m ◁ f)) ≫ (α_ w m _).inv = (α_ w m _).inv ≫ (w ⊗ m) ◁ f
      monoidal)
    (fun f d => by
      change (w ◁ (f ▷ d)) ≫ (α_ w _ d).inv = (α_ w _ d).inv ≫ (w ◁ f) ▷ d
      monoidal)
    (fun m d d' => by
      change (α_ w m (d ⊗ d')).inv ≫ (α_ (w ⊗ m) d d').inv =
        (w ◁ (α_ m d d').inv) ≫ (α_ w (m ⊗ d) d').inv ≫ ((α_ w m d).inv ▷ d')
      monoidal)
    (fun m => by
      change (α_ w m (𝟙_ A.carrier)).inv ≫ (ρ_ (w ⊗ m)).hom = w ◁ (ρ_ m).hom
      monoidal)

/-- Tensoring on the left with an object `w` of a braided tensor category in the presentable
setting, as a bimodule functor from the regular bimodule category to itself: the left lineator
braids `w` past the acting object and the right lineator is the associator. -/
noncomputable def BrTensCat.tensorLeftBimoduleFunctor :
    BimoduleFunctor k A.carrier A.carrier A.carrier A.carrier :=
  letI := BrTensCat.tensorLeftLeftLinear A w
  letI := BrTensCat.tensorLeftRightLinear A w
  { toFunctor := tensorLeft w
    isRightExactLinear :=
      (A.isPrTensor.isCocontinuousBilinear_curriedTensor.1 w).isRightExactLinear
    middle := fun c m d => by
      change (w ◁ (α_ c m d).hom) ≫
          ((α_ w c (m ⊗ d)).inv ≫ ((β_ w c).hom ▷ (m ⊗ d)) ≫ (α_ c w (m ⊗ d)).hom) ≫
            c ◁ (α_ w m d).inv =
        (α_ w (c ⊗ m) d).inv ≫
          (((α_ w c m).inv ≫ ((β_ w c).hom ▷ m) ≫ (α_ c w m).hom) ▷ d) ≫ (α_ c (w ⊗ m) d).hom
      monoidal }

/-- Tensoring on the left with an object `w` of a braided tensor category, as a morphism from
the regular bimodule category to itself. -/
noncomputable def BimodCatB.tensorLeftHom :
    BimodCatB.regular A.toTensCat ⟶ BimodCatB.regular A.toTensCat :=
  ⟨BrTensCat.tensorLeftBimoduleFunctor A w,
    (A.isPrTensor.isCocontinuousBilinear_curriedTensor.1 w).2.2⟩

/-- Tensoring on the left with an object `w` of a braided tensor category `A` is a morphism of
centered bimodules, from the identity centered bimodule of the regular central algebra of `A`
to itself, exactly when `w` is in the Müger centre of `A`: its double braiding with every object
of `A` is the identity. -/
theorem CenteredBimod.exists_hom_toHom_eq_tensorLeftHom_iff :
    (∃ F : regular (regularCentralAlg A) ⟶ regular (regularCentralAlg A),
        F.toHom = BimodCatB.tensorLeftHom A w) ↔
      ∀ a : A.carrier, (β_ w a).hom ≫ (β_ a w).hom = 𝟙 (w ⊗ a) := by
  have key : ∀ a b : A.carrier,
      (β_ w ((regularFunctor A.carrier).obj (a, b)).1).hom ≫
          (((regularFunctor A.carrier).obj (a, b)).2.β w).hom =
        (α_ w a b).inv ≫ (((β_ w a).hom ≫ (β_ a w).hom) ▷ b) ≫ (α_ w a b).hom :=
    fun a b => braiding_comp_tensor_halfBraiding a b w
  constructor
  · rintro ⟨⟨T, hT⟩, rfl⟩ a
    have h := hT ((a, 𝟙_ A.carrier) : A.carrier × A.bop.carrier) (𝟙_ A.carrier)
    have h1 := (whiskerLeft_halfBraiding_eq_iff (C := A.carrier)
      ((regularFunctor A.carrier).obj (a, 𝟙_ A.carrier)) w (𝟙_ A.carrier)).1 h
    rw [key] at h1
    have h2 : (α_ w a (𝟙_ A.carrier)).inv ≫
        (((β_ w a).hom ≫ (β_ a w).hom) ▷ 𝟙_ A.carrier) ≫ (α_ w a (𝟙_ A.carrier)).hom =
          𝟙 (w ⊗ a ⊗ 𝟙_ A.carrier) :=
      (MonoidalCategory.whiskerRight_iff _ _).1 (h1.trans (id_whiskerRight _ _).symm)
    refine (MonoidalCategory.whiskerRight_iff _ _).1 ?_
    rw [id_whiskerRight, ← cancel_epi (α_ w a (𝟙_ A.carrier)).inv,
      ← cancel_mono (α_ w a (𝟙_ A.carrier)).hom, Category.assoc, h2, Category.comp_id,
      Iso.inv_hom_id]
  · intro h
    refine ⟨⟨BimodCatB.tensorLeftHom A w, fun p m => ?_⟩, rfl⟩
    refine (whiskerLeft_halfBraiding_eq_iff (C := A.carrier)
      ((regularFunctor A.carrier).obj (p.1, p.2)) w m).2 ?_
    rw [key, h, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
    exact id_whiskerRight _ _

end PrTensor
