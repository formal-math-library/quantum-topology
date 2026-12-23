/-
A line over the wall of the pairs of bits.
-/
import Canon.Lemmas.DefectTQFT.Walls.CharacterLabels
import Canon.Lemmas.TensorCat.UnitBimoduleWalls
import Canon.DefectTQFT.Walls.WallBicategory

/-!
# A line over the wall of the pairs of bits

In vector spaces over the field with two elements:

* `Supplements.BitPairs.label`: the pairs of bits label a wall.
* `Supplements.BitPairs.line`: the bits as a line on this wall, through the first coordinate.
* `Supplements.BitPairs.invertible`: whether a linear map is invertible.
-/

noncomputable section

namespace Supplements.BitPairs

open CategoryTheory ComonObj DefectTQFT Frobenius MonObj MonoidalCategory TensorCat

/-- The pairs of bits. -/
abbrev pairs : FGModuleCat.{0} (ZMod 2) := .of (ZMod 2) (Fin 2 → ZMod 2)

/-- The pivotal structure of the trivial twist. -/
@[instance_reducible]
def pivotal : PivotalCategoryB (FGModuleCat.{0} (ZMod 2)) :=
  twistPivotal (Iso.refl _) isRibbon_refl_of_symmetric.1

/-- The pairs of bits with counit one on each coordinate. -/
@[instance_reducible]
def pairsFrobenius : FrobeniusObj pairs :=
  FGModuleCat.weightedFrobenius (ZMod 2) fun _ => 1

attribute [local instance] pivotal pairsFrobenius

/-- The pairs of bits are Δ-separable symmetric. -/
theorem isDeltaSeparableSymmetric_pairs : IsDeltaSeparableSymmetric pairs := by
  refine (CharacterLabels.isDeltaSeparableSymmetric_iff isRibbon_refl_of_symmetric _).2 ⟨?_, ?_⟩
  · let _ := weightedCoalgebra (ZMod 2) fun _ : Fin 2 => (1 : (ZMod 2)ˣ)
    have : FrobeniusAlgebra (ZMod 2) (Fin 2 → ZMod 2) :=
      FrobeniusAlgebra.of_copairing _ _ _ _ _ _
    have h : LinearMap.mul' (ZMod 2) (Fin 2 → ZMod 2)
        ((weightedCoalgebra (ZMod 2) fun _ : Fin 2 => (1 : (ZMod 2)ˣ)).comul 1) = 1 := by
      refine (mul'_copairingComul_one ..).trans ?_
      ext i
      fin_cases i <;> simp [Fin.sum_univ_two]
    refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun a => ?_))
    exact (FrobeniusAlgebra.mul'_comul_eq_mul_left a).trans ((congrArg (a * ·) h).trans (mul_one a))
  · rw [SymmetricFrobeniusModels.isSymmetricAlgebra_iff_pairing]
    simp only [Iso.refl_hom, NatTrans.id_app, id_whiskerRight]
    refine FGModuleCat.hom_ext (TensorProduct.ext' fun a b => ?_)
    exact congrArg (fun c : Fin 2 → ZMod 2 => ε[pairs].hom.hom c) (mul_comm b a)

/-- The pairs of bits label a wall between two phases of the field. -/
def label : WallLabel (𝟙_ (FGModuleCat.{0} (ZMod 2))) (𝟙_ (FGModuleCat.{0} (ZMod 2))) where
  algebra := UnitBimoduleWalls.over pairs
  isDeltaSeparableSymmetric := isDeltaSeparableSymmetric_pairs

/-- The first coordinate. -/
def first : pairs ⟶ 𝟙_ (FGModuleCat.{0} (ZMod 2)) :=
  FGModuleCat.ofHom (LinearMap.proj 0)

/-- The bits as a line on the wall of the pairs: pairs act from both sides by their first
coordinate. -/
def line : Bimod (.mk label.algebra.obj) (.mk label.algebra.obj) where
  X := 𝟙_ (FGModuleCat.{0} (ZMod 2))
  actLeft := (first ⊗ₘ 𝟙 _) ≫ (λ_ _).hom
  actRight := (𝟙 _ ⊗ₘ first) ≫ (λ_ _).hom
  one_actLeft := FGModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  left_assoc :=
    FGModuleCat.hom_ext (TensorProduct.ext_threefold fun a b c => mul_assoc (a 0) (b 0) c)
  actRight_one := FGModuleCat.hom_ext
    (TensorProduct.ext' (show ∀ a b : ZMod 2, a * b = b * a by decide))
  right_assoc := FGModuleCat.hom_ext
    (TensorProduct.ext_threefold' fun a b c =>
      (show ∀ a b c : ZMod 2, a * (b * c) = a * b * c by decide) a (b 0) (c 0))
  middle_assoc :=
    FGModuleCat.hom_ext (TensorProduct.ext_threefold fun a b c => mul_assoc (a 0) b (c 0))

open Classical in
/-- The number `1` for an invertible map, else `0`. -/
def invertible (a : Arrow (FGModuleCat.{0} (ZMod 2))) : ZMod 2 :=
  if IsIso a.hom then 1 else 0

/-- Isomorphic maps have the same number. -/
theorem invertible_congr (a b : Arrow (FGModuleCat.{0} (ZMod 2))) (h : Nonempty (a ≅ b)) :
    invertible a = invertible b := by
  classical
  obtain ⟨e⟩ := h
  exact if_congr (Arrow.isIso_hom_iff_isIso_hom_of_isIso e.hom) rfl rfl

/-- The two endomorphisms of the line have the two numbers. -/
theorem bijective_invertible : Function.Bijective fun f : line.X ⟶ line.X =>
    invertible (Arrow.mk f) := by
  have h0 : invertible (Arrow.mk (0 : line.X ⟶ line.X)) = 0 := by
    refine if_neg fun h => ?_
    have h' : IsIso (0 : line.X ⟶ line.X) := h
    have h2 : (0 : line.X ⟶ line.X) ≫ inv (0 : line.X ⟶ line.X) = 𝟙 _ := IsIso.hom_inv_id _
    rw [Limits.zero_comp] at h2
    exact zero_ne_one (α := ZMod 2)
      (congrArg (fun f : line.X ⟶ line.X => f.hom.hom (1 : ZMod 2)) h2)
  have h1 : invertible (Arrow.mk (𝟙 line.X)) = 1 := if_pos (inferInstanceAs (IsIso (𝟙 line.X)))
  have h (f : line.X ⟶ line.X) : f = 0 ∨ f = 𝟙 _ :=
    ((show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide) (f.hom.hom (1 : ZMod 2))).imp
      (fun h => FGModuleCat.hom_ext (LinearMap.ext_ring h))
      fun h => FGModuleCat.hom_ext (LinearMap.ext_ring h)
  refine ⟨fun f g e => ?_, fun b => ?_⟩
  · obtain rfl | rfl := h f <;> obtain rfl | rfl := h g
    · rfl
    · exact (zero_ne_one (h0.symm.trans (e.trans h1))).elim
    · exact (one_ne_zero (h1.symm.trans (e.trans h0))).elim
    · rfl
  · obtain rfl | rfl := (show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide) b
    exacts [⟨0, h0⟩, ⟨𝟙 _, h1⟩]

/-- The action of the pairs is not invertible. -/
theorem invertible_actRight : invertible (Arrow.mk line.actRight) = 0 := by
  refine if_neg fun h => ?_
  have h1 := (FGModuleCat.isoToLinearEquiv (@asIso _ _ _ _ line.actRight h)).finrank_eq
  have h2 : Module.finrank (ZMod 2) (TensorProduct (ZMod 2) (ZMod 2) (Fin 2 → ZMod 2)) =
    Module.finrank (ZMod 2) (ZMod 2) := h1
  simp at h2

end Supplements.BitPairs

end
