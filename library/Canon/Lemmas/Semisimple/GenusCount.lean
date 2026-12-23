import Canon.Lemmas.Semisimple.TensorClass
import Canon.Lemmas.ModularData.Genus

/-!
# The unit multiplicity in tensor powers of the handle object

Let `C` be a monoidal linear category over a field `k` with a finite family `V : I → C`
satisfying the morphism formula of `Canon.Lemmas.Semisimple.TensorClass`.  The structure
constants are `fusionRank k V a b c = finrank k (V c ⟶ V a ⊗ V b)`.  For the object
`H = ⨁ i, V i ⊗ W i`, where `W i ≅ V (dual i)`, and a sequence of objects `P g` with
`P 0 ≅ 𝟙_ C` and `P (g + 1) ≅ H ⊗ P g`, the multiplicity functions of the `P g` are the powers
`ModularData.classPowLeft` of the handle class of `Canon.Lemmas.ModularData.Genus`.  Together
with the numerical formula proved there this gives

`finrank k (𝟙_ C ⟶ P g) = ∑ j, (D / d j) ^ (2 * g - 2)`

in `k` (`natCast_finrank_unit_hom_pow_left`), under hypotheses on a matrix `S` and a function
`d` that are stated in terms of the structure constants alone.
-/

open CategoryTheory CategoryTheory.Limits Module MonoidalCategory

universe w v u

namespace CategoryTheory.Semisimple

variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
variable {I : Type w} [Fintype I] (V : I → C)

/-- The structure constants of a family `V` of objects of a monoidal linear category:
`fusionRank k V a b c` is the dimension of the space of morphisms `V c ⟶ V a ⊗ V b`. -/
noncomputable def fusionRank (a b c : I) : ℕ :=
  finrank k (V c ⟶ V a ⊗ V b)

variable {k V}

/-- The multiplicity function of a tensor product is the product of the multiplicity
functions. -/
theorem finrank_hom_tensor_eq_classMul
    (hH : ∀ A B : C, finrank k (A ⟶ B) = ∑ i, finrank k (A ⟶ V i) * finrank k (V i ⟶ B))
    (X Y : C) [HasRightDual X] [∀ b, HasLeftDual (V b)] :
    (fun j => finrank k (V j ⟶ X ⊗ Y))
      = ModularData.classMul (fusionRank k V) (fun j => finrank k (V j ⟶ X))
          (fun j => finrank k (V j ⟶ Y)) :=
  funext fun j => finrank_hom_tensor_eq_sum V hH X Y j

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The multiplicity function of `⨁ i, V i ⊗ W i`, where `W i ≅ V (dual i)`, is the handle
class. -/
theorem finrank_hom_handle_eq_handleClass [∀ X Y : C, Module.Finite k (X ⟶ Y)]
    {dual : I → I} {W : I → C} (eW : ∀ i, W i ≅ V (dual i))
    [HasBiproduct fun i => V i ⊗ W i] :
    (fun j => finrank k (V j ⟶ ⨁ fun i => V i ⊗ W i))
      = ModularData.handleClass (fusionRank k V) dual := by
  funext j
  rw [finrank_hom_biproduct_eq_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (Linear.homCongr k (Iso.refl (V j)) (whiskerLeftIso (V i) (eW i))).finrank_eq

section Power

variable [DecidableEq I] [RightRigidCategory C] [∀ b, HasLeftDual (V b)]

/-- The multiplicity functions of a sequence of objects `P g` with `P 0 ≅ 𝟙_ C` and
`P (g + 1) ≅ H ⊗ P g` are the powers of the multiplicity function of `H`. -/
theorem finrank_hom_pow_eq_classPowLeft
    (hH : ∀ A B : C, finrank k (A ⟶ B) = ∑ i, finrank k (A ⟶ V i) * finrank k (V i ⟶ B))
    (hV : ∀ i j, finrank k (V i ⟶ V j) = if i = j then 1 else 0)
    {one : I} (e1 : 𝟙_ C ≅ V one) {H : C} {P : ℕ → C} (e0 : P 0 ≅ 𝟙_ C)
    (es : ∀ g, P (g + 1) ≅ H ⊗ P g) (g : ℕ) :
    (fun j => finrank k (V j ⟶ P g))
      = ModularData.classPowLeft (fusionRank k V) one (fun j => finrank k (V j ⟶ H)) g := by
  induction g with
  | zero =>
    funext j
    exact finrank_hom_of_iso_self V hV (e0 ≪≫ e1) j
  | succ g ih =>
    rw [ModularData.classPowLeft, ← ih, ← finrank_hom_tensor_eq_classMul hH]
    funext j
    exact (Linear.homCongr k (Iso.refl (V j)) (es g)).finrank_eq

variable [∀ X Y : C, Module.Finite k (X ⟶ Y)]
variable {dual : I → I} {one : I} {S : Matrix I I k} {d : I → k}

/-- **The genus `g` count.** Let `V` be a family of objects satisfying the morphism formula,
with `𝟙_ C ≅ V one` and `W i ≅ V (dual i)`, and put `H = ⨁ i, V i ⊗ W i`.  Let `S` be an
invertible matrix and `d` a function satisfying, for the structure constants
`fusionRank k V`, the hypotheses of `ModularData.classPowLeft_handleClass_apply_one`, and let
`D ^ 2 = ∑ x, d x ^ 2`.  If `P 0 ≅ 𝟙_ C` and `P (g + 1) ≅ H ⊗ P g` for all `g`, then the
dimension of `𝟙_ C ⟶ P g` is `∑ j, (D / d j) ^ (2 * g - 2)` in `k`. -/
theorem natCast_finrank_unit_hom_pow_left
    (hH : ∀ A B : C, finrank k (A ⟶ B) = ∑ i, finrank k (A ⟶ V i) * finrank k (V i ⟶ B))
    (hV : ∀ i j, finrank k (V i ⟶ V j) = if i = j then 1 else 0)
    (e1 : 𝟙_ C ≅ V one) {W : I → C} (eW : ∀ i, W i ≅ V (dual i))
    [HasBiproduct fun i => V i ⊗ W i] {P : ℕ → C} (e0 : P 0 ≅ 𝟙_ C)
    (es : ∀ g, P (g + 1) ≅ (⨁ fun i => V i ⊗ W i) ⊗ P g)
    (hdet : IsUnit S.det) (hdual : Function.Involutive dual)
    (hN1 : ∀ y, fusionRank k V y (dual y) one = 1)
    (hfrob : ∀ x y z, fusionRank k V x y z = fusionRank k V z (dual y) x)
    (hcomm : ∀ x y z, fusionRank k V x y z = fusionRank k V y x z)
    (hS : ∀ x y z, S x y * S x z = d x * ∑ w, (fusionRank k V y z w : k) * S x w)
    (hsymm : ∀ x y, S x y = S y x) (hone : ∀ x, S x one = d x)
    (hSdual : ∀ x y, S (dual x) (dual y) = S x y)
    (hd : ∀ x, d x ≠ 0) (hddual : ∀ x, d (dual x) = d x) (hd1 : d one = 1)
    {D : k} (hD : D ^ 2 = ∑ x, d x ^ 2) (g : ℕ) :
    (finrank k (𝟙_ C ⟶ P g) : k) = ∑ j, (D / d j) ^ (2 * (g : ℤ) - 2) := by
  have h1 : finrank k (𝟙_ C ⟶ P g) = finrank k (V one ⟶ P g) :=
    (Linear.homCongr k e1 (Iso.refl (P g))).finrank_eq
  have h2 := congrFun (finrank_hom_pow_eq_classPowLeft hH hV e1 e0 es g) one
  rw [finrank_hom_handle_eq_handleClass eW] at h2
  rw [h1, h2]
  exact ModularData.classPowLeft_handleClass_apply_one hdet hdual hN1 hfrob hcomm hS hsymm hone
    hSdual hd hddual hd1 hD g

end Power

end CategoryTheory.Semisimple
