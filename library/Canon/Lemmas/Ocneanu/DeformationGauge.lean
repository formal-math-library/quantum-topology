/-
Gauge transformations of formal deformations of a monoidal category, and the triviality of all
formal deformations when the third cohomology with units vanishes.
-/
import Canon.TensorCat.Deformation
import Canon.Lemmas.TensorCat.FormalExt
import Canon.Lemmas.Ocneanu.KeyLemma

/-!
# Gauge transformations of formal deformations

Let `C` be a preadditive monoidal category.  A *gauge* is a family of automorphisms `μ X Y` of
`X ⊗ Y` in the formal extension, natural in `X` and `Y`, together with an automorphism `ε` of the
unit, all with identities as constant terms.  A gauge carries a formal deformation to another
one, and the two are equivalent.

The main result is `TensorCat.FormalDeformation.isEquivalent_trivial_of_key`: if every
infinitesimal deformation of the constraints of `C` (a natural family `(a, l, r)` satisfying the
linearised pentagon and triangle identities) is the coboundary of a natural family `m` and an
endomorphism `e` of the unit, then every formal deformation of `C` is equivalent to the trivial
one.  The proof removes the terms of the deformation order by order by gauges of the form
`1 + m xⁿ`, and composes these infinitely many gauges.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe v u

namespace FormalExt

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-! ### Series that agree up to a given order -/

/-- Two morphisms of the formal extension agree up to order `n`: their coefficients of
`x⁰, …, xⁿ` are equal. -/
def EqUpTo (n : ℕ) {X Y : FormalExt C} (f g : X ⟶ Y) : Prop := ∀ i ≤ n, f i = g i

/-- A series agrees with itself up to every order. -/
theorem EqUpTo.refl (n : ℕ) {X Y : FormalExt C} (f : X ⟶ Y) : EqUpTo n f f := fun _ _ => rfl

/-- Agreement up to order `n` is symmetric. -/
theorem EqUpTo.symm {n : ℕ} {X Y : FormalExt C} {f g : X ⟶ Y} (h : EqUpTo n f g) :
    EqUpTo n g f := fun i hi => (h i hi).symm

/-- Agreement up to order `n` is transitive. -/
theorem EqUpTo.trans {n : ℕ} {X Y : FormalExt C} {f g k : X ⟶ Y} (h : EqUpTo n f g)
    (h' : EqUpTo n g k) : EqUpTo n f k := fun i hi => (h i hi).trans (h' i hi)

/-- Composition respects agreement up to order `n`. -/
theorem EqUpTo.comp {n : ℕ} {X Y Z : FormalExt C} {f f' : X ⟶ Y} {g g' : Y ⟶ Z}
    (hf : EqUpTo n f f') (hg : EqUpTo n g g') : EqUpTo n (f ≫ g) (f' ≫ g') := by
  intro i hi
  rw [comp_apply, comp_apply]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mem_antidiagonal] at hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

/-- Two series that agree up to every order are equal. -/
theorem eq_of_forall_eqUpTo {X Y : FormalExt C} {f g : X ⟶ Y} (h : ∀ n, EqUpTo n f g) :
    f = g :=
  hom_ext fun n => h n n le_rfl

/-- The coefficient of `xⁿ⁺¹` of a composite of two series that are constant up to order
`n`. -/
theorem comp_apply_succ_of_eqUpTo {n : ℕ} {X Y Z : C} {f : of X ⟶ of Y} {g : of Y ⟶ of Z}
    {f₀ : X ⟶ Y} {g₀ : Y ⟶ Z} (hf : EqUpTo n f (const f₀)) (hg : EqUpTo n g (const g₀)) :
    (f ≫ g) (n + 1) = f (n + 1) ≫ g₀ + f₀ ≫ g (n + 1) := by
  rw [comp_apply, Finset.sum_eq_add_of_mem (n + 1, 0) (0, n + 1) (by simp) (by simp) (by simp)]
  · have h1 := hg 0 (Nat.zero_le n)
    have h2 := hf 0 (Nat.zero_le n)
    rw [const_apply_zero] at h1 h2
    simp only [h1, h2]
  · rintro ⟨i, j⟩ hc ⟨h1, h2⟩
    rw [Finset.mem_antidiagonal] at hc
    have hi0 : i ≠ 0 := fun h => h2 (by simp only [Prod.mk.injEq]; omega)
    have hin : i ≤ n := by
      by_contra hcon
      exact h1 (by simp only [Prod.mk.injEq]; omega)
    have := hf i hin
    rw [const_apply, if_neg hi0] at this
    simp only [this, Limits.zero_comp]

/-- The composite of two series that are constant up to order `n` is constant up to order
`n`. -/
theorem EqUpTo.comp_const {n : ℕ} {X Y Z : C} {f : of X ⟶ of Y} {g : of Y ⟶ of Z}
    {f₀ : X ⟶ Y} {g₀ : Y ⟶ Z} (hf : EqUpTo n f (const f₀)) (hg : EqUpTo n g (const g₀)) :
    EqUpTo n (f ≫ g) (const (f₀ ≫ g₀)) := by
  rw [const_comp]
  exact hf.comp hg

/-! ### Series with an identity as constant term are isomorphisms -/

/-- The right inverse of a series with constant term `𝟙`, defined by recursion on the order. -/
def rightInv {X : C} (f : ℕ → (X ⟶ X)) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | n + 1 => -∑ k ∈ Finset.range (n + 1), f (k + 1) ≫ rightInv f (n - k)
decreasing_by omega

/-- The constant term of `rightInv f` is the identity. -/
theorem rightInv_zero {X : C} (f : ℕ → (X ⟶ X)) : rightInv f 0 = 𝟙 X := by
  rw [rightInv]

/-- The recursion for the coefficients of `rightInv f` of positive order. -/
theorem rightInv_succ {X : C} (f : ℕ → (X ⟶ X)) (n : ℕ) :
    rightInv f (n + 1) = -∑ k ∈ Finset.range (n + 1), f (k + 1) ≫ rightInv f (n - k) := by
  rw [rightInv]

/-- `rightInv f` is a right inverse of a series `f` with constant term `𝟙`. -/
theorem comp_rightInv {X : C} (f : of X ⟶ of X) (h : f 0 = 𝟙 X) :
    f ≫ (rightInv f : of X ⟶ of X) = 𝟙 (of X) := by
  apply hom_ext
  intro n
  rw [comp_apply, id_apply]
  cases n with
  | zero =>
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, if_true]
    rw [h, rightInv_zero]
    exact Category.comp_id _
  | succ n =>
    rw [if_neg (Nat.succ_ne_zero n), Finset.Nat.sum_antidiagonal_succ]
    simp only
    rw [h, Category.id_comp, rightInv_succ,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp

/-- A series with constant term `𝟙` is an automorphism of the formal extension. -/
def isoOfApplyZero {X : C} (f : of X ⟶ of X) (h : f 0 = 𝟙 X) : of X ≅ of X where
  hom := f
  inv := (rightInv f : of X ⟶ of X)
  hom_inv_id := comp_rightInv f h
  inv_hom_id := by
    have h1 := comp_rightInv f h
    have h2 := comp_rightInv (rightInv f : of X ⟶ of X) (rightInv_zero f)
    have h3 : f = (rightInv (rightInv f) : of X ⟶ of X) := by
      calc f = f ≫ 𝟙 (of X) := (Category.comp_id f).symm
        _ = f ≫ ((rightInv f : of X ⟶ of X) ≫ (rightInv (rightInv f) : of X ⟶ of X)) := by
            rw [h2]
        _ = (f ≫ (rightInv f : of X ⟶ of X)) ≫ (rightInv (rightInv f) : of X ⟶ of X) :=
            (Category.assoc _ _ _).symm
        _ = _ := by rw [h1, Category.id_comp]
    calc (rightInv f : of X ⟶ of X) ≫ f
        = (rightInv f : of X ⟶ of X) ≫ (rightInv (rightInv f) : of X ⟶ of X) :=
          congrArg (fun t : of X ⟶ of X => (rightInv f : of X ⟶ of X) ≫ t) h3
      _ = 𝟙 (of X) := h2

/-- The inverse of an isomorphism that is the identity up to order `n` is the identity up to
order `n`. -/
theorem EqUpTo.inv {n : ℕ} {X : C} (e : of X ≅ of X) (h : EqUpTo n e.hom (𝟙 (of X))) :
    EqUpTo n e.inv (𝟙 (of X)) := by
  have h1 : EqUpTo n (e.hom ≫ e.inv) (𝟙 (of X) ≫ e.inv) := h.comp (EqUpTo.refl n e.inv)
  rw [e.hom_inv_id, Category.id_comp] at h1
  exact h1.symm

/-! ### Whiskerings of series -/

section Whisker

variable [MonoidalCategory C] [MonoidalPreadditive C]

omit [MonoidalPreadditive C] in
/-- Left whiskering respects agreement up to order `n`. -/
theorem EqUpTo.whiskerLeft {n : ℕ} (X : C) {Y Z : C} {f g : of Y ⟶ of Z} (h : EqUpTo n f g) :
    EqUpTo n (FormalExt.whiskerLeft X f) (FormalExt.whiskerLeft X g) := fun i hi => by
  change X ◁ f i = X ◁ g i
  rw [h i hi]

omit [MonoidalPreadditive C] in
/-- Right whiskering respects agreement up to order `n`. -/
theorem EqUpTo.whiskerRight {n : ℕ} {X Y : C} {f g : of X ⟶ of Y} (h : EqUpTo n f g) (Z : C) :
    EqUpTo n (FormalExt.whiskerRight f Z) (FormalExt.whiskerRight g Z) := fun i hi => by
  change f i ▷ Z = g i ▷ Z
  rw [h i hi]

/-- The constant series of a tensor product of morphisms, by whiskerings of constant series. -/
theorem const_tensorHom {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    const (f ⊗ₘ g) =
      FormalExt.whiskerRight (const f) X₂ ≫ FormalExt.whiskerLeft Y₁ (const g) := by
  rw [whiskerRight_const, whiskerLeft_const, ← const_comp, ← MonoidalCategory.tensorHom_def]

end Whisker

end FormalExt

open FormalExt

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-! ### Gauges -/

/-- A formal gauge of the preadditive monoidal category `C`: automorphisms `μ X Y` of `X ⊗ Y`
in the formal extension, natural in `X` and `Y`, and an automorphism `ε` of the unit object, all
with identities as constant terms. -/
structure FormalGauge (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C] where
  /-- The automorphisms of the tensor products. -/
  μ (X Y : C) : of (X ⊗ Y) ≅ of (X ⊗ Y)
  /-- The automorphism of the unit object. -/
  ε : of (𝟙_ C) ≅ of (𝟙_ C)
  μ_zero : ∀ X Y : C, (μ X Y).hom 0 = 𝟙 (X ⊗ Y)
  ε_zero : ε.hom 0 = 𝟙 (𝟙_ C)
  μ_naturality : ∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
    const (f ⊗ₘ g) ≫ (μ Y₁ Y₂).hom = (μ X₁ X₂).hom ≫ const (f ⊗ₘ g)

namespace FormalGauge

variable (G : FormalGauge C)

omit [MonoidalPreadditive C] in
/-- The automorphisms of a gauge commute with right whiskerings of series. -/
@[reassoc]
theorem natR {X Y : C} (f : of X ⟶ of Y) (Z : C) :
    FormalExt.whiskerRight f Z ≫ (G.μ Y Z).hom = (G.μ X Z).hom ≫ FormalExt.whiskerRight f Z :=
  natural_whiskerRight (fun X Y => (G.μ X Y).hom) G.μ_naturality f Z

omit [MonoidalPreadditive C] in
/-- The automorphisms of a gauge commute with left whiskerings of series. -/
@[reassoc]
theorem natL (X : C) {Y Z : C} (f : of Y ⟶ of Z) :
    FormalExt.whiskerLeft X f ≫ (G.μ X Z).hom = (G.μ X Y).hom ≫ FormalExt.whiskerLeft X f :=
  natural_whiskerLeft (fun X Y => (G.μ X Y).hom) G.μ_naturality X f

/-- The automorphism `μ X Y ▷ Z ≫ μ (X ⊗ Y) Z` of `(X ⊗ Y) ⊗ Z` of a gauge. -/
def left (X Y Z : C) : of ((X ⊗ Y) ⊗ Z) ≅ of ((X ⊗ Y) ⊗ Z) :=
  whiskerRightIso (G.μ X Y) Z ≪≫ G.μ (X ⊗ Y) Z

/-- The automorphism `X ◁ μ Y Z ≫ μ X (Y ⊗ Z)` of `X ⊗ (Y ⊗ Z)` of a gauge. -/
def right (X Y Z : C) : of (X ⊗ (Y ⊗ Z)) ≅ of (X ⊗ (Y ⊗ Z)) :=
  whiskerLeftIso X (G.μ Y Z) ≪≫ G.μ X (Y ⊗ Z)

/-- The automorphism `left` of a gauge, written out. -/
theorem left_hom (X Y Z : C) :
    (G.left X Y Z).hom = FormalExt.whiskerRight (G.μ X Y).hom Z ≫ (G.μ (X ⊗ Y) Z).hom := rfl

/-- The automorphism `right` of a gauge, written out. -/
theorem right_hom (X Y Z : C) :
    (G.right X Y Z).hom = FormalExt.whiskerLeft X (G.μ Y Z).hom ≫ (G.μ X (Y ⊗ Z)).hom := rfl

/-- The automorphisms `left` of a gauge are natural in the first object, against series. -/
@[reassoc]
theorem left_natural_left {X X' : C} (f : of X ⟶ of X') (Y Z : C) :
    FormalExt.whiskerRight (FormalExt.whiskerRight f Y) Z ≫ (G.left X' Y Z).hom =
        (G.left X Y Z).hom ≫ FormalExt.whiskerRight (FormalExt.whiskerRight f Y) Z := by
  rw [left_hom, left_hom, ← Category.assoc, ← FormalExt.whiskerRight_comp, G.natR f Y,
    FormalExt.whiskerRight_comp, Category.assoc, G.natR (FormalExt.whiskerRight f Y) Z,
        Category.assoc]

/-- The automorphisms `left` of a gauge are natural in the second object, against series. -/
@[reassoc]
theorem left_natural_middle (X : C) {Y Y' : C} (f : of Y ⟶ of Y') (Z : C) :
    FormalExt.whiskerRight (FormalExt.whiskerLeft X f) Z ≫ (G.left X Y' Z).hom =
        (G.left X Y Z).hom ≫ FormalExt.whiskerRight (FormalExt.whiskerLeft X f) Z := by
  rw [left_hom, left_hom, ← Category.assoc, ← FormalExt.whiskerRight_comp, G.natL X f,
    FormalExt.whiskerRight_comp, Category.assoc, G.natR (FormalExt.whiskerLeft X f) Z,
        Category.assoc]

/-- The automorphisms `left` of a gauge are natural in the third object, against series. -/
@[reassoc]
theorem left_natural_right (X Y : C) {Z Z' : C} (f : of Z ⟶ of Z') :
    FormalExt.whiskerLeft (X ⊗ Y) f ≫ (G.left X Y Z').hom = (G.left X Y Z).hom ≫
        FormalExt.whiskerLeft (X ⊗ Y) f := by
  rw [left_hom, left_hom, ← Category.assoc, FormalExt.whisker_exchange, Category.assoc, G.natL,
    Category.assoc]

/-- The automorphisms `right` of a gauge are natural in the first object, against series. -/
theorem right_natural_left {X X' : C} (f : of X ⟶ of X') (Y Z : C) :
    FormalExt.whiskerRight f (Y ⊗ Z) ≫ (G.right X' Y Z).hom = (G.right X Y Z).hom ≫
        FormalExt.whiskerRight f (Y ⊗ Z) := by
  rw [right_hom, right_hom, ← Category.assoc, ← FormalExt.whisker_exchange, Category.assoc,
    G.natR, Category.assoc]

/-- The automorphisms `right` of a gauge are natural in the second object, against series. -/
theorem right_natural_middle (X : C) {Y Y' : C} (f : of Y ⟶ of Y') (Z : C) :
    FormalExt.whiskerLeft X (FormalExt.whiskerRight f Z) ≫ (G.right X Y' Z).hom =
        (G.right X Y Z).hom ≫ FormalExt.whiskerLeft X (FormalExt.whiskerRight f Z) := by
  rw [right_hom, right_hom, ← Category.assoc, ← FormalExt.whiskerLeft_comp, G.natR f Z,
    FormalExt.whiskerLeft_comp, Category.assoc, G.natL X (FormalExt.whiskerRight f Z),
        Category.assoc]

/-- The automorphisms `right` of a gauge are natural in the third object, against series. -/
theorem right_natural_right (X Y : C) {Z Z' : C} (f : of Z ⟶ of Z') :
    FormalExt.whiskerLeft X (FormalExt.whiskerLeft Y f) ≫ (G.right X Y Z').hom =
        (G.right X Y Z).hom ≫ FormalExt.whiskerLeft X (FormalExt.whiskerLeft Y f) := by
  rw [right_hom, right_hom, ← Category.assoc, ← FormalExt.whiskerLeft_comp, G.natL Y f,
    FormalExt.whiskerLeft_comp, Category.assoc, G.natL X (FormalExt.whiskerLeft Y f),
        Category.assoc]

/-- The gauge `G` carries the formal deformation `D` to `D'`: the identity functor of the
formal extension, with the structure `(μ, ε)`, is monoidal from `D` to `D'`. -/
structure Carries (D D' : FormalDeformation C) : Prop where
  assoc : ∀ X Y Z : C, (G.left X Y Z).hom ≫ (D.assoc X Y Z).hom =
    (D'.assoc X Y Z).hom ≫ (G.right X Y Z).hom
  leftUnitor : ∀ X : C, (D'.leftUnitor X).hom =
    FormalExt.whiskerRight G.ε.hom X ≫ (G.μ (𝟙_ C) X).hom ≫ (D.leftUnitor X).hom
  rightUnitor : ∀ X : C, (D'.rightUnitor X).hom =
    FormalExt.whiskerLeft X G.ε.hom ≫ (G.μ X (𝟙_ C)).hom ≫ (D.rightUnitor X).hom

/-- A gauge that carries `D` to `D'` is an equivalence of the two deformations. -/
theorem Carries.isEquivalent {G : FormalGauge C} {D D' : FormalDeformation C} (h : G.Carries D D') :
    D.IsEquivalent D' :=
  ⟨G.μ, G.ε, G.μ_zero, G.ε_zero, G.μ_naturality, fun X Y Z => by
    have := h.assoc X Y Z
    rw [left_hom, right_hom, Category.assoc] at this
    exact this, h.leftUnitor, h.rightUnitor⟩

end FormalGauge

namespace FormalDeformation

variable (D : FormalDeformation C)

/-! ### Naturality of the constraints of a deformation against series -/

/-- The associator of a deformation is natural in the first object, against series. -/
theorem assoc_natural_left {X X' : C} (f : of X ⟶ of X') (Y Z : C) :
    FormalExt.whiskerRight (FormalExt.whiskerRight f Y) Z ≫ (D.assoc X' Y Z).hom =
        (D.assoc X Y Z).hom ≫ FormalExt.whiskerRight f (Y ⊗ Z) := by
  apply series_naturality
  intro i
  have := D.assoc_naturality (f i) (𝟙 Y) (𝟙 Z)
  simpa [FormalExt.whiskerRight] using this

/-- The associator of a deformation is natural in the second object, against series. -/
theorem assoc_natural_middle (X : C) {Y Y' : C} (f : of Y ⟶ of Y') (Z : C) :
    FormalExt.whiskerRight (FormalExt.whiskerLeft X f) Z ≫ (D.assoc X Y' Z).hom =
        (D.assoc X Y Z).hom ≫ FormalExt.whiskerLeft X (FormalExt.whiskerRight f Z) := by
  apply series_naturality
  intro i
  have := D.assoc_naturality (𝟙 X) (f i) (𝟙 Z)
  simpa [FormalExt.whiskerRight, FormalExt.whiskerLeft] using this

/-- The associator of a deformation is natural in the third object, against series. -/
theorem assoc_natural_right (X Y : C) {Z Z' : C} (f : of Z ⟶ of Z') :
    FormalExt.whiskerLeft (X ⊗ Y) f ≫ (D.assoc X Y Z').hom = (D.assoc X Y Z).hom ≫
        FormalExt.whiskerLeft X (FormalExt.whiskerLeft Y f) := by
  apply series_naturality
  intro i
  have := D.assoc_naturality (𝟙 X) (𝟙 Y) (f i)
  simpa [FormalExt.whiskerLeft] using this

/-- The left unitor of a deformation is natural against series. -/
theorem leftUnitor_natural {X Y : C} (f : of X ⟶ of Y) :
    FormalExt.whiskerLeft (𝟙_ C) f ≫ (D.leftUnitor Y).hom = (D.leftUnitor X).hom ≫ f :=
  series_naturality (D.leftUnitor X).hom (D.leftUnitor Y).hom (FormalExt.whiskerLeft (𝟙_ C) f) f
    fun i => D.leftUnitor_naturality (f i)

/-- The right unitor of a deformation is natural against series. -/
theorem rightUnitor_natural {X Y : C} (f : of X ⟶ of Y) :
    FormalExt.whiskerRight f (𝟙_ C) ≫ (D.rightUnitor Y).hom = (D.rightUnitor X).hom ≫ f :=
  series_naturality (D.rightUnitor X).hom (D.rightUnitor Y).hom (FormalExt.whiskerRight f (𝟙_ C)) f
    fun i => D.rightUnitor_naturality (f i)

/-! ### The gauge transform of a deformation -/

section Transport

variable (G : FormalGauge C) {a' : ∀ X Y Z : C, of ((X ⊗ Y) ⊗ Z) ⟶ of (X ⊗ (Y ⊗ Z))}
  (h : ∀ X Y Z : C, (G.left X Y Z).hom ≫ (D.assoc X Y Z).hom = a' X Y Z ≫ (G.right X Y Z).hom)

include h

/-- A family `a'` related to the associator of `D` by the gauge `G` is natural in its first
variable against series. -/
theorem gauge_natural_left {X X' : C} (f : of X ⟶ of X') (Y Z : C) :
    FormalExt.whiskerRight (FormalExt.whiskerRight f Y) Z ≫ a' X' Y Z = a' X Y Z ≫
        FormalExt.whiskerRight f (Y ⊗ Z) := by
  rw [← cancel_mono (G.right X' Y Z).hom, Category.assoc, ← h, G.left_natural_left_assoc,
    D.assoc_natural_left, ← Category.assoc, h, Category.assoc, Category.assoc,
    G.right_natural_left]

/-- A family `a'` related to the associator of `D` by the gauge `G` is natural in its second
variable against series. -/
theorem gauge_natural_middle (X : C) {Y Y' : C} (f : of Y ⟶ of Y') (Z : C) :
    FormalExt.whiskerRight (FormalExt.whiskerLeft X f) Z ≫ a' X Y' Z = a' X Y Z ≫
        FormalExt.whiskerLeft X (FormalExt.whiskerRight f Z) := by
  rw [← cancel_mono (G.right X Y' Z).hom, Category.assoc, ← h, G.left_natural_middle_assoc,
    D.assoc_natural_middle, ← Category.assoc, h, Category.assoc, Category.assoc,
    G.right_natural_middle]

/-- A family `a'` related to the associator of `D` by the gauge `G` is natural in its third
variable against series. -/
theorem gauge_natural_right (X Y : C) {Z Z' : C} (f : of Z ⟶ of Z') :
    FormalExt.whiskerLeft (X ⊗ Y) f ≫ a' X Y Z' = a' X Y Z ≫
        FormalExt.whiskerLeft X (FormalExt.whiskerLeft Y f) := by
  rw [← cancel_mono (G.right X Y Z').hom, Category.assoc, ← h, G.left_natural_right_assoc,
    D.assoc_natural_right, ← Category.assoc, h, Category.assoc, Category.assoc,
    G.right_natural_right]

/-- A family `a'` related to the associator of `D` by the gauge `G` is natural against constant
series. -/
theorem gauge_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    const ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ a' Y₁ Y₂ Y₃ = a' X₁ X₂ X₃ ≫ const (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) := by
  rw [const_tensorHom, const_tensorHom, const_tensorHom f₁, const_tensorHom f₂,
    FormalExt.whiskerRight_comp, FormalExt.whiskerLeft_comp]
  calc ((FormalExt.whiskerRight (FormalExt.whiskerRight (const f₁) X₂) X₃ ≫
      FormalExt.whiskerRight (FormalExt.whiskerLeft Y₁ (const f₂)) X₃) ≫
      FormalExt.whiskerLeft (Y₁ ⊗ Y₂) (const f₃)) ≫ a' Y₁ Y₂ Y₃
      = FormalExt.whiskerRight (FormalExt.whiskerRight (const f₁) X₂) X₃ ≫
          FormalExt.whiskerRight (FormalExt.whiskerLeft Y₁ (const f₂)) X₃ ≫
          (FormalExt.whiskerLeft (Y₁ ⊗ Y₂) (const f₃) ≫
              a' Y₁ Y₂ Y₃) := by simp only [Category.assoc]
    _ = FormalExt.whiskerRight (FormalExt.whiskerRight (const f₁) X₂) X₃ ≫
        (FormalExt.whiskerRight (FormalExt.whiskerLeft Y₁ (const f₂)) X₃ ≫ a' Y₁ Y₂ X₃) ≫
          FormalExt.whiskerLeft Y₁ (FormalExt.whiskerLeft Y₂ (const f₃)) := by
        rw [gauge_natural_right D G h]
        simp only [Category.assoc]
    _ = (FormalExt.whiskerRight (FormalExt.whiskerRight (const f₁) X₂) X₃ ≫ a' Y₁ X₂ X₃) ≫
        FormalExt.whiskerLeft Y₁ (FormalExt.whiskerRight (const f₂) X₃) ≫
          FormalExt.whiskerLeft Y₁ (FormalExt.whiskerLeft Y₂ (const f₃)) := by
        rw [gauge_natural_middle D G h]
        simp only [Category.assoc]
    _ = a' X₁ X₂ X₃ ≫ FormalExt.whiskerRight (const f₁) (X₂ ⊗ X₃) ≫
        FormalExt.whiskerLeft Y₁ (FormalExt.whiskerRight (const f₂) X₃) ≫
          FormalExt.whiskerLeft Y₁ (FormalExt.whiskerLeft Y₂ (const f₃)) := by
        rw [gauge_natural_left D G h]
        simp only [Category.assoc]

/-- First half of the transport of the pentagon identity along a gauge. -/
theorem gauge_pentagon_aux₁ (W X Y Z : C) :
    FormalExt.whiskerRight (FormalExt.whiskerRight (G.μ W X).hom Y) Z ≫ (G.left (W ⊗ X) Y Z).hom ≫
        (D.assoc (W ⊗ X) Y Z).hom ≫
        (D.assoc W X (Y ⊗ Z)).hom =
      (a' (W ⊗ X) Y Z ≫ a' W X (Y ⊗ Z)) ≫
          FormalExt.whiskerLeft W (FormalExt.whiskerLeft X (G.μ Y Z).hom) ≫
        (G.right W X (Y ⊗ Z)).hom := by
  calc FormalExt.whiskerRight (FormalExt.whiskerRight (G.μ W X).hom Y) Z ≫
      (G.left (W ⊗ X) Y Z).hom ≫ (D.assoc (W ⊗ X) Y Z).hom ≫
        (D.assoc W X (Y ⊗ Z)).hom
      = (FormalExt.whiskerRight (FormalExt.whiskerRight (G.μ W X).hom Y) Z ≫ a' (W ⊗ X) Y Z) ≫
          (G.right (W ⊗ X) Y Z).hom ≫
          (D.assoc W X (Y ⊗ Z)).hom := by
        rw [← Category.assoc (G.left (W ⊗ X) Y Z).hom, h]
        simp only [Category.assoc]
    _ = a' (W ⊗ X) Y Z ≫
        (FormalExt.whiskerRight (G.μ W X).hom (Y ⊗ Z) ≫
        FormalExt.whiskerLeft (W ⊗ X) (G.μ Y Z).hom) ≫
          (G.μ (W ⊗ X) (Y ⊗ Z)).hom ≫ (D.assoc W X (Y ⊗ Z)).hom := by
        rw [gauge_natural_left D G h, G.right_hom]
        simp only [Category.assoc]
    _ = a' (W ⊗ X) Y Z ≫ FormalExt.whiskerLeft (W ⊗ X) (G.μ Y Z).hom ≫
          (G.left W X (Y ⊗ Z)).hom ≫ (D.assoc W X (Y ⊗ Z)).hom := by
        rw [← FormalExt.whisker_exchange, G.left_hom]
        simp only [Category.assoc]
    _ = a' (W ⊗ X) Y Z ≫ (FormalExt.whiskerLeft (W ⊗ X) (G.μ Y Z).hom ≫ a' W X (Y ⊗ Z)) ≫
          (G.right W X (Y ⊗ Z)).hom := by
        rw [h]
        simp only [Category.assoc]
    _ = _ := by
        rw [gauge_natural_right D G h]
        simp only [Category.assoc]

/-- Second half of the transport of the pentagon identity along a gauge. -/
theorem gauge_pentagon_aux₂ (W X Y Z : C) :
    FormalExt.whiskerRight (FormalExt.whiskerRight (G.μ W X).hom Y) Z ≫ (G.left (W ⊗ X) Y Z).hom ≫
        FormalExt.whiskerRight (D.assoc W X Y).hom Z ≫
        (D.assoc W (X ⊗ Y) Z).hom ≫ FormalExt.whiskerLeft W (D.assoc X Y Z).hom =
      (FormalExt.whiskerRight (a' W X Y) Z ≫ a' W (X ⊗ Y) Z ≫ FormalExt.whiskerLeft W (a' X Y Z)) ≫
          FormalExt.whiskerLeft W (FormalExt.whiskerLeft X (G.μ Y Z).hom) ≫
        (G.right W X (Y ⊗ Z)).hom := by
  calc FormalExt.whiskerRight (FormalExt.whiskerRight (G.μ W X).hom Y) Z ≫
      (G.left (W ⊗ X) Y Z).hom ≫ FormalExt.whiskerRight (D.assoc W X Y).hom Z ≫
        (D.assoc W (X ⊗ Y) Z).hom ≫ FormalExt.whiskerLeft W (D.assoc X Y Z).hom
      = FormalExt.whiskerRight (G.left W X Y).hom Z ≫
          ((G.μ ((W ⊗ X) ⊗ Y) Z).hom ≫ FormalExt.whiskerRight (D.assoc W X Y).hom Z) ≫
          (D.assoc W (X ⊗ Y) Z).hom ≫ FormalExt.whiskerLeft W (D.assoc X Y Z).hom := by
        rw [G.left_hom, G.left_hom, FormalExt.whiskerRight_comp]
        simp only [Category.assoc]
    _ = FormalExt.whiskerRight ((G.left W X Y).hom ≫ (D.assoc W X Y).hom) Z ≫
        (G.μ (W ⊗ (X ⊗ Y)) Z).hom ≫
          (D.assoc W (X ⊗ Y) Z).hom ≫ FormalExt.whiskerLeft W (D.assoc X Y Z).hom := by
        rw [← G.natR, FormalExt.whiskerRight_comp]
        simp only [Category.assoc]
    _ = FormalExt.whiskerRight (a' W X Y) Z ≫
        FormalExt.whiskerRight (FormalExt.whiskerLeft W (G.μ X Y).hom) Z ≫
        ((G.left W (X ⊗ Y) Z).hom ≫
          (D.assoc W (X ⊗ Y) Z).hom) ≫ FormalExt.whiskerLeft W (D.assoc X Y Z).hom := by
        rw [h, G.right_hom, G.left_hom, FormalExt.whiskerRight_comp, FormalExt.whiskerRight_comp]
        simp only [Category.assoc]
    _ = FormalExt.whiskerRight (a' W X Y) Z ≫
        (FormalExt.whiskerRight (FormalExt.whiskerLeft W (G.μ X Y).hom) Z ≫ a' W (X ⊗ Y) Z) ≫
          (G.right W (X ⊗ Y) Z).hom ≫ FormalExt.whiskerLeft W (D.assoc X Y Z).hom := by
        rw [h]
        simp only [Category.assoc]
    _ = FormalExt.whiskerRight (a' W X Y) Z ≫ a' W (X ⊗ Y) Z ≫
        FormalExt.whiskerLeft W (G.left X Y Z).hom ≫
          (G.μ W ((X ⊗ Y) ⊗ Z)).hom ≫ FormalExt.whiskerLeft W (D.assoc X Y Z).hom := by
        rw [gauge_natural_middle D G h, G.right_hom, G.left_hom, FormalExt.whiskerLeft_comp]
        simp only [Category.assoc]
    _ = FormalExt.whiskerRight (a' W X Y) Z ≫ a' W (X ⊗ Y) Z ≫
        FormalExt.whiskerLeft W ((G.left X Y Z).hom ≫ (D.assoc X Y Z).hom) ≫
          (G.μ W (X ⊗ (Y ⊗ Z))).hom := by
        rw [← G.natL, FormalExt.whiskerLeft_comp]
        simp only [Category.assoc]
    _ = _ := by
        rw [h, G.right_hom, G.right_hom, FormalExt.whiskerLeft_comp, FormalExt.whiskerLeft_comp]
        simp only [Category.assoc]

/-- A family `a'` related to the associator of `D` by the gauge `G` satisfies the pentagon
identity. -/
theorem gauge_pentagon (W X Y Z : C) :
    FormalExt.whiskerRight (a' W X Y) Z ≫ a' W (X ⊗ Y) Z ≫ FormalExt.whiskerLeft W (a' X Y Z) =
        a' (W ⊗ X) Y Z ≫ a' W X (Y ⊗ Z) := by
  have h₁ := gauge_pentagon_aux₁ D G h W X Y Z
  have h₂ := gauge_pentagon_aux₂ D G h W X Y Z
  rw [D.pentagon, h₁] at h₂
  have hmono : Mono (FormalExt.whiskerLeft W (FormalExt.whiskerLeft X (G.μ Y Z).hom) ≫
      (G.right W X (Y ⊗ Z)).hom) := by
    have : IsIso (FormalExt.whiskerLeft W (FormalExt.whiskerLeft X (G.μ Y Z).hom)) :=
      (whiskerLeftIso W (whiskerLeftIso X (G.μ Y Z))).isIso_hom
    infer_instance
  exact ((cancel_mono _).mp h₂).symm

/-- The triangle identity for a family `a'` related to the associator of `D` by the gauge `G`,
and the unitors of `D` twisted by `G`. -/
theorem gauge_triangle (X Y : C) :
    a' X (𝟙_ C) Y ≫
        FormalExt.whiskerLeft X (FormalExt.whiskerRight G.ε.hom Y ≫ (G.μ (𝟙_ C) Y).hom ≫
        (D.leftUnitor Y).hom) =
      FormalExt.whiskerRight (FormalExt.whiskerLeft X G.ε.hom ≫ (G.μ X (𝟙_ C)).hom ≫
          (D.rightUnitor X).hom) Y := by
  rw [← cancel_mono (G.μ X Y).hom]
  calc (a' X (𝟙_ C) Y ≫
      FormalExt.whiskerLeft X (FormalExt.whiskerRight G.ε.hom Y ≫ (G.μ (𝟙_ C) Y).hom ≫
      (D.leftUnitor Y).hom)) ≫
        (G.μ X Y).hom
      = a' X (𝟙_ C) Y ≫ FormalExt.whiskerLeft X (FormalExt.whiskerRight G.ε.hom Y) ≫
          FormalExt.whiskerLeft X (G.μ (𝟙_ C) Y).hom ≫
          (FormalExt.whiskerLeft X (D.leftUnitor Y).hom ≫ (G.μ X Y).hom) := by
        rw [FormalExt.whiskerLeft_comp, FormalExt.whiskerLeft_comp]
        simp only [Category.assoc]
    _ = (a' X (𝟙_ C) Y ≫ FormalExt.whiskerLeft X (FormalExt.whiskerRight G.ε.hom Y)) ≫
        (G.right X (𝟙_ C) Y).hom ≫
          FormalExt.whiskerLeft X (D.leftUnitor Y).hom := by
        rw [G.natL, G.right_hom]
        simp only [Category.assoc]
    _ = FormalExt.whiskerRight (FormalExt.whiskerLeft X G.ε.hom) Y ≫
        ((G.left X (𝟙_ C) Y).hom ≫ (D.assoc X (𝟙_ C) Y).hom) ≫
          FormalExt.whiskerLeft X (D.leftUnitor Y).hom := by
        rw [← gauge_natural_middle D G h, h]
        simp only [Category.assoc]
    _ = FormalExt.whiskerRight (FormalExt.whiskerLeft X G.ε.hom) Y ≫
        FormalExt.whiskerRight (G.μ X (𝟙_ C)).hom Y ≫ ((G.μ (X ⊗ 𝟙_ C) Y).hom ≫
          FormalExt.whiskerRight (D.rightUnitor X).hom Y) := by
        rw [G.left_hom]
        simp only [Category.assoc]
        rw [D.triangle]
    _ = _ := by
        rw [← G.natR, FormalExt.whiskerRight_comp, FormalExt.whiskerRight_comp]
        simp only [Category.assoc]

end Transport

/-- The associator of the gauge transform of a deformation. -/
def gaugeAssoc (G : FormalGauge C) (X Y Z : C) : of ((X ⊗ Y) ⊗ Z) ≅ of (X ⊗ (Y ⊗ Z)) :=
  (G.left X Y Z ≪≫ D.assoc X Y Z) ≪≫ (G.right X Y Z).symm

/-- The associator of the gauge transform is related to the associator of the deformation by the
automorphisms `left` and `right` of the gauge. -/
theorem gaugeAssoc_rel (G : FormalGauge C) (X Y Z : C) :
    (G.left X Y Z).hom ≫ (D.assoc X Y Z).hom =
      (D.gaugeAssoc G X Y Z).hom ≫ (G.right X Y Z).hom := by
  simp [gaugeAssoc]

/-- The gauge transform of a formal deformation `D` by a gauge `G`: the deformation with
associator `(μ ▷ Z ≫ μ) ≫ a ≫ (X ◁ μ ≫ μ)⁻¹` and unitors `ε ▷ X ≫ μ ≫ l`, `X ◁ ε ≫ μ ≫ r`. -/
def gauge (G : FormalGauge C) : FormalDeformation C where
  assoc := D.gaugeAssoc G
  assoc_zero X Y Z := by
    have h1 : (G.left X Y Z).hom 0 = 𝟙 _ := by
      rw [G.left_hom, comp_apply_zero, G.μ_zero]
      change (G.μ X Y).hom 0 ▷ Z ≫ 𝟙 _ = 𝟙 _
      rw [G.μ_zero]
      simp
    have h2 : (G.right X Y Z).hom 0 = 𝟙 _ := by
      rw [G.right_hom, comp_apply_zero, G.μ_zero]
      change X ◁ (G.μ Y Z).hom 0 ≫ 𝟙 _ = 𝟙 _
      rw [G.μ_zero]
      simp
    have h3 := iso_inv_zero_of_hom_zero (G.right X Y Z) h2
    change (((G.left X Y Z).hom ≫ (D.assoc X Y Z).hom) ≫ (G.right X Y Z).inv) 0 = _
    rw [comp_apply_zero, comp_apply_zero, h1, h3, D.assoc_zero]
    simp
  assoc_naturality := gauge_naturality D G (D.gaugeAssoc_rel G)
  leftUnitor X := whiskerRightIso G.ε X ≪≫ G.μ (𝟙_ C) X ≪≫ D.leftUnitor X
  leftUnitor_zero X := by
    change (FormalExt.whiskerRight G.ε.hom X ≫ (G.μ (𝟙_ C) X).hom ≫ (D.leftUnitor X).hom) 0 = _
    rw [comp_apply_zero, comp_apply_zero, G.μ_zero, D.leftUnitor_zero]
    change G.ε.hom 0 ▷ X ≫ 𝟙 _ ≫ _ = _
    rw [G.ε_zero]
    simp
  leftUnitor_naturality {X Y} f := by
    change const (𝟙_ C ◁ f) ≫ FormalExt.whiskerRight G.ε.hom Y ≫ (G.μ (𝟙_ C) Y).hom ≫
        (D.leftUnitor Y).hom =
      (FormalExt.whiskerRight G.ε.hom X ≫ (G.μ (𝟙_ C) X).hom ≫ (D.leftUnitor X).hom) ≫ const f
    rw [← whiskerLeft_const, ← Category.assoc, FormalExt.whisker_exchange, Category.assoc,
      ← Category.assoc (FormalExt.whiskerLeft (𝟙_ C) (const f)), G.natL, Category.assoc,
          D.leftUnitor_natural]
    simp only [Category.assoc]
  rightUnitor X := whiskerLeftIso X G.ε ≪≫ G.μ X (𝟙_ C) ≪≫ D.rightUnitor X
  rightUnitor_zero X := by
    change (FormalExt.whiskerLeft X G.ε.hom ≫ (G.μ X (𝟙_ C)).hom ≫ (D.rightUnitor X).hom) 0 = _
    rw [comp_apply_zero, comp_apply_zero, G.μ_zero, D.rightUnitor_zero]
    change X ◁ G.ε.hom 0 ≫ 𝟙 _ ≫ _ = _
    rw [G.ε_zero]
    simp
  rightUnitor_naturality {X Y} f := by
    change const (f ▷ 𝟙_ C) ≫ FormalExt.whiskerLeft Y G.ε.hom ≫ (G.μ Y (𝟙_ C)).hom ≫
        (D.rightUnitor Y).hom =
      (FormalExt.whiskerLeft X G.ε.hom ≫ (G.μ X (𝟙_ C)).hom ≫ (D.rightUnitor X).hom) ≫ const f
    rw [← whiskerRight_const, ← Category.assoc, ← FormalExt.whisker_exchange, Category.assoc,
      ← Category.assoc (FormalExt.whiskerRight (const f) (𝟙_ C)), G.natR, Category.assoc,
          D.rightUnitor_natural]
    simp only [Category.assoc]
  pentagon := gauge_pentagon D G (D.gaugeAssoc_rel G)
  triangle := gauge_triangle D G (D.gaugeAssoc_rel G)

/-- A gauge carries a deformation to its gauge transform. -/
theorem carries_gauge (G : FormalGauge C) : G.Carries D (D.gauge G) :=
  ⟨D.gaugeAssoc_rel G, fun _ => rfl, fun _ => rfl⟩

end FormalDeformation

namespace FormalGauge

/-! ### The identity gauge and the composition of gauges -/

/-- The identity gauge. -/
def refl (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C] : FormalGauge C where
  μ X Y := Iso.refl _
  ε := Iso.refl _
  μ_zero X Y := rfl
  ε_zero := rfl
  μ_naturality f g := by
    change const (f ⊗ₘ g) ≫ 𝟙 _ = 𝟙 _ ≫ const (f ⊗ₘ g)
    rw [Category.comp_id, Category.id_comp]

/-- The identity gauge carries every deformation to itself. -/
theorem carries_refl (D : FormalDeformation C) : (refl C).Carries D D where
  assoc X Y Z := by
    have h1 : ((refl C).left X Y Z).hom = 𝟙 _ := by
      change FormalExt.whiskerRight (𝟙 (of (X ⊗ Y))) Z ≫ 𝟙 _ = 𝟙 _
      rw [FormalExt.whiskerRight_id, Category.comp_id]
    have h2 : ((refl C).right X Y Z).hom = 𝟙 _ := by
      change FormalExt.whiskerLeft X (𝟙 (of (Y ⊗ Z))) ≫ 𝟙 _ = 𝟙 _
      rw [FormalExt.whiskerLeft_id, Category.comp_id]
    rw [h1, h2, Category.id_comp, Category.comp_id]
  leftUnitor X := by
    change _ = FormalExt.whiskerRight (𝟙 (of (𝟙_ C))) X ≫ 𝟙 _ ≫ _
    rw [FormalExt.whiskerRight_id, Category.id_comp, Category.id_comp]
  rightUnitor X := by
    change _ = FormalExt.whiskerLeft X (𝟙 (of (𝟙_ C))) ≫ 𝟙 _ ≫ _
    rw [FormalExt.whiskerLeft_id, Category.id_comp, Category.id_comp]

/-- The composite of two gauges: `G` followed by `G'`. -/
def trans (G G' : FormalGauge C) : FormalGauge C where
  μ X Y := G'.μ X Y ≪≫ G.μ X Y
  ε := G'.ε ≪≫ G.ε
  μ_zero X Y := by
    rw [Iso.trans_hom, comp_apply_zero, G.μ_zero, G'.μ_zero]
    exact Category.comp_id _
  ε_zero := by
    rw [Iso.trans_hom, comp_apply_zero, G.ε_zero, G'.ε_zero]
    exact Category.comp_id _
  μ_naturality f g := by
    rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, G'.μ_naturality, Category.assoc,
      G.μ_naturality, Category.assoc]

/-- The automorphism `left` of a composite of two gauges is the composite of their automorphisms
`left`. -/
theorem trans_left_hom (G G' : FormalGauge C) (X Y Z : C) :
    ((G.trans G').left X Y Z).hom = (G'.left X Y Z).hom ≫ (G.left X Y Z).hom := by
  change FormalExt.whiskerRight ((G'.μ X Y).hom ≫ (G.μ X Y).hom) Z ≫ (G'.μ (X ⊗ Y) Z).hom ≫
      (G.μ (X ⊗ Y) Z).hom = _
  rw [left_hom, left_hom, FormalExt.whiskerRight_comp, Category.assoc, Category.assoc,
    ← Category.assoc (FormalExt.whiskerRight (G.μ X Y).hom Z), G'.natR, Category.assoc]

/-- The automorphism `right` of a composite of two gauges is the composite of their automorphisms
`right`. -/
theorem trans_right_hom (G G' : FormalGauge C) (X Y Z : C) :
    ((G.trans G').right X Y Z).hom = (G'.right X Y Z).hom ≫ (G.right X Y Z).hom := by
  change FormalExt.whiskerLeft X ((G'.μ Y Z).hom ≫ (G.μ Y Z).hom) ≫ (G'.μ X (Y ⊗ Z)).hom ≫
      (G.μ X (Y ⊗ Z)).hom = _
  rw [right_hom, right_hom, FormalExt.whiskerLeft_comp, Category.assoc, Category.assoc,
    ← Category.assoc (FormalExt.whiskerLeft X (G.μ Y Z).hom), G'.natL, Category.assoc]

/-- If `G` carries `D` to `D'` and `G'` carries `D'` to `D''`, then the composite gauge carries
`D` to `D''`. -/
theorem Carries.trans {G G' : FormalGauge C} {D D' D'' : FormalDeformation C}
    (h : G.Carries D D') (h' : G'.Carries D' D'') : (G.trans G').Carries D D'' where
  assoc X Y Z := by
    rw [trans_left_hom, trans_right_hom, Category.assoc, h.assoc, ← Category.assoc, h'.assoc,
      Category.assoc]
  leftUnitor X := by
    rw [h'.leftUnitor, h.leftUnitor]
    change _ = FormalExt.whiskerRight (G'.ε.hom ≫ G.ε.hom) X ≫
        ((G'.μ (𝟙_ C) X).hom ≫ (G.μ (𝟙_ C) X).hom) ≫ _
    rw [FormalExt.whiskerRight_comp, Category.assoc, Category.assoc, G'.natR_assoc G.ε.hom X]
  rightUnitor X := by
    rw [h'.rightUnitor, h.rightUnitor]
    change _ = FormalExt.whiskerLeft X (G'.ε.hom ≫ G.ε.hom) ≫
        ((G'.μ X (𝟙_ C)).hom ≫ (G.μ X (𝟙_ C)).hom) ≫ _
    rw [FormalExt.whiskerLeft_comp, Category.assoc, Category.assoc, G'.natL_assoc X G.ε.hom]

/-! ### Gauges that agree up to a given order, and limits of gauges -/

/-- Two gauges agree up to order `n`. -/
structure EqUpTo (n : ℕ) (G G' : FormalGauge C) : Prop where
  μ : ∀ X Y : C, FormalExt.EqUpTo n (G.μ X Y).hom (G'.μ X Y).hom
  ε : FormalExt.EqUpTo n G.ε.hom G'.ε.hom

/-- The automorphisms `left` of two gauges that agree up to order `n` agree up to order `n`. -/
theorem EqUpTo.left {n : ℕ} {G G' : FormalGauge C} (h : G.EqUpTo n G') (X Y Z : C) :
    FormalExt.EqUpTo n (G.left X Y Z).hom (G'.left X Y Z).hom :=
  ((h.μ X Y).whiskerRight Z).comp (h.μ (X ⊗ Y) Z)

/-- The automorphisms `right` of two gauges that agree up to order `n` agree up to order `n`. -/
theorem EqUpTo.right {n : ℕ} {G G' : FormalGauge C} (h : G.EqUpTo n G') (X Y Z : C) :
    FormalExt.EqUpTo n (G.right X Y Z).hom (G'.right X Y Z).hom :=
  ((h.μ Y Z).whiskerLeft X).comp (h.μ X (Y ⊗ Z))

omit [MonoidalPreadditive C] in
/-- Composing a gauge with one that is the identity up to order `n` does not change it up to
order `n`. -/
theorem trans_eqUpTo {n : ℕ} (G : FormalGauge C) {G' : FormalGauge C}
    (h : G'.EqUpTo n (refl C)) : (G.trans G').EqUpTo n G where
  μ X Y := by
    have := (h.μ X Y).comp (FormalExt.EqUpTo.refl n (G.μ X Y).hom)
    rwa [show ((refl C).μ X Y).hom ≫ (G.μ X Y).hom = (G.μ X Y).hom from Category.id_comp _]
      at this
  ε := by
    have := h.ε.comp (FormalExt.EqUpTo.refl n G.ε.hom)
    rwa [show (refl C).ε.hom ≫ G.ε.hom = G.ε.hom from Category.id_comp _] at this

/-- The limit of a sequence of gauges: its coefficients of `xⁿ` are those of the `n`-th
gauge. -/
def limit (Γ : ℕ → FormalGauge C) : FormalGauge C where
  μ X Y := isoOfApplyZero (fun i => ((Γ i).μ X Y).hom i) ((Γ 0).μ_zero X Y)
  ε := isoOfApplyZero (fun i => (Γ i).ε.hom i) (Γ 0).ε_zero
  μ_zero X Y := (Γ 0).μ_zero X Y
  ε_zero := (Γ 0).ε_zero
  μ_naturality f g := by
    apply hom_ext
    intro i
    rw [const_comp_apply, comp_const_apply]
    have := congrFun ((Γ i).μ_naturality f g) i
    rwa [const_comp_apply, comp_const_apply] at this

omit [MonoidalPreadditive C] in
/-- The limit of a sequence of gauges, each agreeing with the next one up to its index, agrees
with the `n`-th gauge up to order `n`. -/
theorem limit_eqUpTo (Γ : ℕ → FormalGauge C) (h : ∀ n, (Γ (n + 1)).EqUpTo n (Γ n)) (n : ℕ) :
    (limit Γ).EqUpTo n (Γ n) := by
  have key : ∀ i j, i ≤ j → (∀ X Y : C, ((Γ j).μ X Y).hom i = ((Γ i).μ X Y).hom i) ∧
      (Γ j).ε.hom i = (Γ i).ε.hom i := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact ⟨fun _ _ => rfl, rfl⟩
    | succ j hij ih =>
      exact ⟨fun X Y => ((h j).μ X Y i hij).trans (ih.1 X Y), ((h j).ε i hij).trans ih.2⟩
  exact ⟨fun X Y i hi => ((key i n hi).1 X Y).symm, fun i hi => (key i n hi).2.symm⟩

end FormalGauge

/-! ### Removing the terms of a deformation order by order -/

namespace FormalExt

/-- The series `𝟙 + m xⁿ⁺¹`. -/
def oneAdd (n : ℕ) {X : C} (m : X ⟶ X) : of X ⟶ of X :=
  fun i => if i = 0 then 𝟙 X else if i = n + 1 then m else 0

omit [MonoidalCategory C] [MonoidalPreadditive C] in
/-- The constant term of the series `𝟙 + m xⁿ⁺¹` is the identity. -/
theorem oneAdd_apply_zero (n : ℕ) {X : C} (m : X ⟶ X) : oneAdd n m 0 = 𝟙 X :=
  if_pos rfl

omit [MonoidalCategory C] [MonoidalPreadditive C] in
/-- The coefficient of `xⁿ⁺¹` of the series `𝟙 + m xⁿ⁺¹` is `m`. -/
theorem oneAdd_apply_succ (n : ℕ) {X : C} (m : X ⟶ X) : oneAdd n m (n + 1) = m := by
  simp [oneAdd]

omit [MonoidalCategory C] [MonoidalPreadditive C] in
/-- The series `𝟙 + m xⁿ⁺¹` is the identity up to order `n`. -/
theorem oneAdd_eqUpTo (n : ℕ) {X : C} (m : X ⟶ X) : EqUpTo n (oneAdd n m) (const (𝟙 X)) := by
  intro i hi
  rw [const_apply]
  unfold oneAdd
  by_cases h : i = 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, if_neg (by omega)]

end FormalExt

/-- The gauge `𝟙 + g xⁿ⁺¹` of a first-order gauge `g`. -/
def FormalGauge.ofFirstOrder (n : ℕ) (g : Ocneanu.Gauge C) : FormalGauge C where
  μ X Y := isoOfApplyZero (oneAdd n (g.m X Y)) (oneAdd_apply_zero n _)
  ε := isoOfApplyZero (oneAdd n g.e) (oneAdd_apply_zero n _)
  μ_zero X Y := oneAdd_apply_zero n (g.m X Y)
  ε_zero := oneAdd_apply_zero n g.e
  μ_naturality f f' := by
    apply hom_ext
    intro i
    rw [const_comp_apply, comp_const_apply]
    change (f ⊗ₘ f') ≫ oneAdd n (g.m _ _) i = oneAdd n (g.m _ _) i ≫ (f ⊗ₘ f')
    unfold oneAdd
    split_ifs
    · simp
    · exact g.m_naturality f f'
    · simp

namespace FormalDeformation

variable (D : FormalDeformation C)

/-- The deformation agrees with the trivial one up to order `n`. -/
structure AgreesUpTo (n : ℕ) : Prop where
  assoc : ∀ X Y Z : C, EqUpTo n (D.assoc X Y Z).hom (const (α_ X Y Z).hom)
  leftUnitor : ∀ X : C, EqUpTo n (D.leftUnitor X).hom (const (λ_ X).hom)
  rightUnitor : ∀ X : C, EqUpTo n (D.rightUnitor X).hom (const (ρ_ X).hom)

/-- Every deformation agrees with the trivial one up to order `0`. -/
theorem agreesUpTo_zero : D.AgreesUpTo 0 where
  assoc X Y Z i hi := by
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    rw [D.assoc_zero, const_apply_zero]
  leftUnitor X i hi := by
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    rw [D.leftUnitor_zero, const_apply_zero]
  rightUnitor X i hi := by
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    rw [D.rightUnitor_zero, const_apply_zero]

/-- The coefficients of `xⁿ` of the constraints of a deformation. -/
def change (n : ℕ) : Ocneanu.Change C where
  a X Y Z := (D.assoc X Y Z).hom n
  l X := (D.leftUnitor X).hom n
  r X := (D.rightUnitor X).hom n
  a_naturality f₁ f₂ f₃ := by
    have := congrFun (D.assoc_naturality f₁ f₂ f₃) n
    rwa [const_comp_apply, comp_const_apply] at this
  l_naturality f := by
    have := congrFun (D.leftUnitor_naturality f) n
    rwa [const_comp_apply, comp_const_apply] at this
  r_naturality f := by
    have := congrFun (D.rightUnitor_naturality f) n
    rwa [const_comp_apply, comp_const_apply] at this

variable {D}

/-- The first coefficients of a deformation that differ from those of the trivial one satisfy
the linearised pentagon and triangle identities. -/
theorem change_isCocycle {n : ℕ} (h : D.AgreesUpTo n) : (D.change (n + 1)).IsCocycle where
  pentagon W X Y Z := by
    have hp := congrFun (D.pentagon W X Y Z) (n + 1)
    have h1 : EqUpTo n (FormalExt.whiskerRight (D.assoc W X Y).hom Z)
        (const ((α_ W X Y).hom ▷ Z)) := by
      rw [← whiskerRight_const]
      exact (h.assoc W X Y).whiskerRight Z
    have h2 : EqUpTo n (FormalExt.whiskerLeft W (D.assoc X Y Z).hom)
        (const (W ◁ (α_ X Y Z).hom)) := by
      rw [← whiskerLeft_const]
      exact (h.assoc X Y Z).whiskerLeft W
    rw [comp_apply_succ_of_eqUpTo h1 ((h.assoc W (X ⊗ Y) Z).comp_const h2),
      comp_apply_succ_of_eqUpTo (h.assoc W (X ⊗ Y) Z) h2,
      comp_apply_succ_of_eqUpTo (h.assoc (W ⊗ X) Y Z) (h.assoc W X (Y ⊗ Z))] at hp
    change _ = (D.assoc (W ⊗ X) Y Z).hom (n + 1) ≫ _ + _ ≫ (D.assoc W X (Y ⊗ Z)).hom (n + 1)
    rw [← hp, Preadditive.comp_add, ← add_assoc]
    rfl
  triangle X Y := by
    have ht := congrFun (D.triangle X Y) (n + 1)
    have h2 : EqUpTo n (FormalExt.whiskerLeft X (D.leftUnitor Y).hom) (const (X ◁ (λ_ Y).hom)) := by
      rw [← whiskerLeft_const]
      exact (h.leftUnitor Y).whiskerLeft X
    rw [comp_apply_succ_of_eqUpTo (h.assoc X (𝟙_ C) Y) h2] at ht
    exact ht

/-- If first-order changes of the constraints that satisfy the linearised identities are
coboundaries, a deformation that agrees with the trivial one up to order `n` is carried, by a
gauge that is the identity up to order `n`, to one that agrees with the trivial one up to order
`n + 1`. -/
theorem exists_gauge_agreesUpTo_succ
    (key : ∀ c : Ocneanu.Change C, c.IsCocycle → ∃ g : Ocneanu.Gauge C, c.IsCoboundaryOf g)
    {n : ℕ} (h : D.AgreesUpTo n) :
    ∃ G : FormalGauge C, G.EqUpTo n (FormalGauge.refl C) ∧ (D.gauge G).AgreesUpTo (n + 1) := by
  obtain ⟨g, hg⟩ := key (D.change (n + 1)) (change_isCocycle h)
  have hμ : ∀ X Y : C, EqUpTo n ((FormalGauge.ofFirstOrder n g).μ X Y).hom (const (𝟙 (X ⊗ Y))) :=
    fun X Y => oneAdd_eqUpTo n (g.m X Y)
  have hε : EqUpTo n (FormalGauge.ofFirstOrder n g).ε.hom (const (𝟙 (𝟙_ C))) :=
    oneAdd_eqUpTo n g.e
  have hμ1 : ∀ X Y : C, ((FormalGauge.ofFirstOrder n g).μ X Y).hom (n + 1) = g.m X Y :=
    fun X Y => oneAdd_apply_succ n (g.m X Y)
  have hε1 : (FormalGauge.ofFirstOrder n g).ε.hom (n + 1) = g.e := oneAdd_apply_succ n g.e
  refine ⟨FormalGauge.ofFirstOrder n g, ⟨hμ, hε⟩, ?_⟩
  generalize FormalGauge.ofFirstOrder n g = G at hμ hε hμ1 hε1
  have hμR : ∀ X Y Z : C,
      EqUpTo n (FormalExt.whiskerRight (G.μ X Y).hom Z) (const (𝟙 ((X ⊗ Y) ⊗ Z))) := by
    intro X Y Z
    have := (hμ X Y).whiskerRight Z
    rwa [whiskerRight_const, MonoidalCategory.id_whiskerRight] at this
  have hμL : ∀ X Y Z : C,
      EqUpTo n (FormalExt.whiskerLeft X (G.μ Y Z).hom) (const (𝟙 (X ⊗ (Y ⊗ Z)))) := by
    intro X Y Z
    have := (hμ Y Z).whiskerLeft X
    rwa [whiskerLeft_const, MonoidalCategory.whiskerLeft_id] at this
  have hL : ∀ X Y Z : C, EqUpTo n (G.left X Y Z).hom (const (𝟙 ((X ⊗ Y) ⊗ Z))) := by
    intro X Y Z
    have := (hμR X Y Z).comp_const (hμ (X ⊗ Y) Z)
    rwa [Category.comp_id] at this
  have hR : ∀ X Y Z : C, EqUpTo n (G.right X Y Z).hom (const (𝟙 (X ⊗ (Y ⊗ Z)))) := by
    intro X Y Z
    have := (hμL X Y Z).comp_const (hμ X (Y ⊗ Z))
    rwa [Category.comp_id] at this
  have hL1 : ∀ X Y Z : C, (G.left X Y Z).hom (n + 1) = g.m X Y ▷ Z + g.m (X ⊗ Y) Z := by
    intro X Y Z
    rw [G.left_hom, comp_apply_succ_of_eqUpTo (hμR X Y Z) (hμ (X ⊗ Y) Z), hμ1, Category.comp_id,
      Category.id_comp]
    change (G.μ X Y).hom (n + 1) ▷ Z + _ = _
    rw [hμ1]
  have hR1 : ∀ X Y Z : C, (G.right X Y Z).hom (n + 1) = X ◁ g.m Y Z + g.m X (Y ⊗ Z) := by
    intro X Y Z
    rw [G.right_hom, comp_apply_succ_of_eqUpTo (hμL X Y Z) (hμ X (Y ⊗ Z)), hμ1, Category.comp_id,
      Category.id_comp]
    change X ◁ (G.μ Y Z).hom (n + 1) + _ = _
    rw [hμ1]
  have ha : ∀ X Y Z : C, EqUpTo n (D.gaugeAssoc G X Y Z).hom (const (α_ X Y Z).hom) := by
    intro X Y Z
    have := ((hL X Y Z).comp_const (h.assoc X Y Z)).comp_const
      (EqUpTo.inv (G.right X Y Z) (hR X Y Z))
    rwa [Category.id_comp, Category.comp_id] at this
  refine ⟨fun X Y Z i hi => ?_, fun X i hi => ?_, fun X i hi => ?_⟩
  · rcases Nat.lt_or_ge i (n + 1) with hlt | hge
    · exact ha X Y Z i (by omega)
    · obtain rfl : i = n + 1 := by omega
      have hrel := congrFun (D.gaugeAssoc_rel G X Y Z) (n + 1)
      rw [comp_apply_succ_of_eqUpTo (hL X Y Z) (h.assoc X Y Z),
        comp_apply_succ_of_eqUpTo (ha X Y Z) (hR X Y Z), hL1, hR1, Category.comp_id,
        Category.id_comp, Preadditive.add_comp, Preadditive.comp_add] at hrel
      have heq := hg.a_eq X Y Z
      change _ + (D.assoc X Y Z).hom (n + 1) = _ at heq
      rw [heq] at hrel
      rw [const_apply, if_neg (Nat.succ_ne_zero n)]
      exact (add_eq_right.mp hrel.symm)
  · have hεR : EqUpTo n (FormalExt.whiskerRight G.ε.hom X) (const (𝟙 (𝟙_ C ⊗ X))) := by
      have := hε.whiskerRight X
      rwa [whiskerRight_const, MonoidalCategory.id_whiskerRight] at this
    change (FormalExt.whiskerRight G.ε.hom X ≫ (G.μ (𝟙_ C) X).hom ≫ (D.leftUnitor X).hom) i = _
    rcases Nat.lt_or_ge i (n + 1) with hlt | hge
    · have := hεR.comp_const ((hμ (𝟙_ C) X).comp_const (h.leftUnitor X))
      rw [Category.id_comp, Category.id_comp] at this
      exact this i (by omega)
    · obtain rfl : i = n + 1 := by omega
      rw [comp_apply_succ_of_eqUpTo hεR ((hμ (𝟙_ C) X).comp_const (h.leftUnitor X)),
        comp_apply_succ_of_eqUpTo (hμ (𝟙_ C) X) (h.leftUnitor X), hμ1, Category.id_comp,
        Category.id_comp, Category.id_comp, const_apply, if_neg (Nat.succ_ne_zero n),
        ← add_assoc]
      change G.ε.hom (n + 1) ▷ X ≫ _ + _ + _ = 0
      rw [hε1]
      exact hg.l_eq X
  · have hεL : EqUpTo n (FormalExt.whiskerLeft X G.ε.hom) (const (𝟙 (X ⊗ 𝟙_ C))) := by
      have := hε.whiskerLeft X
      rwa [whiskerLeft_const, MonoidalCategory.whiskerLeft_id] at this
    change (FormalExt.whiskerLeft X G.ε.hom ≫ (G.μ X (𝟙_ C)).hom ≫ (D.rightUnitor X).hom) i = _
    rcases Nat.lt_or_ge i (n + 1) with hlt | hge
    · have := hεL.comp_const ((hμ X (𝟙_ C)).comp_const (h.rightUnitor X))
      rw [Category.id_comp, Category.id_comp] at this
      exact this i (by omega)
    · obtain rfl : i = n + 1 := by omega
      rw [comp_apply_succ_of_eqUpTo hεL ((hμ X (𝟙_ C)).comp_const (h.rightUnitor X)),
        comp_apply_succ_of_eqUpTo (hμ X (𝟙_ C)) (h.rightUnitor X), hμ1, Category.id_comp,
        Category.id_comp, Category.id_comp, const_apply, if_neg (Nat.succ_ne_zero n),
        ← add_assoc]
      change X ◁ G.ε.hom (n + 1) ≫ _ + _ + _ = 0
      rw [hε1]
      exact hg.r_eq X

/-- **Order-by-order trivialisation.**  If every first-order change of the constraints of `C`
that satisfies the linearised pentagon and triangle identities is the coboundary of a
first-order gauge, then every formal deformation of `C` is equivalent to the trivial one. -/
theorem isEquivalent_trivial_of_key
    (key : ∀ c : Ocneanu.Change C, c.IsCocycle → ∃ g : Ocneanu.Gauge C, c.IsCoboundaryOf g)
    (D : FormalDeformation C) : D.IsEquivalent (trivial C) := by
  -- the gauges that carry `D` to a deformation agreeing with the trivial one up to order `n`
  let P : ℕ → FormalGauge C → Prop := fun n Γ => ∃ D', Γ.Carries D D' ∧ D'.AgreesUpTo n
  have step : ∀ (n : ℕ) (Γ : {Γ // P n Γ}), ∃ Γ' : {Γ // P (n + 1) Γ}, Γ'.1.EqUpTo n Γ.1 := by
    rintro n ⟨Γ, D', hΓ, hD'⟩
    obtain ⟨G, hG, hG'⟩ := exists_gauge_agreesUpTo_succ key hD'
    exact ⟨⟨Γ.trans G, D'.gauge G, hΓ.trans (D'.carries_gauge G), hG'⟩, Γ.trans_eqUpTo hG⟩
  let s : ∀ n, {Γ // P n Γ} := fun n =>
    Nat.rec ⟨FormalGauge.refl C, D, FormalGauge.carries_refl D, D.agreesUpTo_zero⟩
      (fun n Γ => Classical.choose (step n Γ)) n
  have hs : ∀ n, (s (n + 1)).1.EqUpTo n (s n).1 := fun n => Classical.choose_spec (step n (s n))
  have hlim := FormalGauge.limit_eqUpTo (fun n => (s n).1) hs
  refine FormalGauge.Carries.isEquivalent (G := FormalGauge.limit fun n => (s n).1) ⟨?_, ?_, ?_⟩
  · intro X Y Z
    apply eq_of_forall_eqUpTo
    intro n
    obtain ⟨D', hΓ, hD'⟩ := (s n).2
    have h1 := ((hlim n).left X Y Z).comp (EqUpTo.refl n (D.assoc X Y Z).hom)
    have h2 := (hD'.assoc X Y Z).comp ((hlim n).right X Y Z).symm
    rw [hΓ.assoc] at h1
    exact h1.trans h2
  · intro X
    apply eq_of_forall_eqUpTo
    intro n
    obtain ⟨D', hΓ, hD'⟩ := (s n).2
    have h1 := (((hlim n).ε.whiskerRight X).comp (((hlim n).μ (𝟙_ C) X).comp
      (EqUpTo.refl n (D.leftUnitor X).hom))).symm
    rw [← hΓ.leftUnitor] at h1
    exact (hD'.leftUnitor X).symm.trans h1
  · intro X
    apply eq_of_forall_eqUpTo
    intro n
    obtain ⟨D', hΓ, hD'⟩ := (s n).2
    have h1 := (((hlim n).ε.whiskerLeft X).comp (((hlim n).μ X (𝟙_ C)).comp
      (EqUpTo.refl n (D.rightUnitor X).hom))).symm
    rw [← hΓ.rightUnitor] at h1
    exact (hD'.rightUnitor X).symm.trans h1

end FormalDeformation

end TensorCat
