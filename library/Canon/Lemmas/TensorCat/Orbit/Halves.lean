import Canon.Lemmas.TensorCat.Orbit.Monoidal
import Canon.Lemmas.CategoryTheory.KaroubiMonoidal
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Splitting a fixed object of an orbit category into two invertible objects

Let `B` be a central involution, with object `Z`, of a linear monoidal category over a field `k`
in which `2` is invertible, and let `Y` be an object with a morphism `φ : Y ⟶ Y ⊗ Z` whose
contracted square is the identity. In the orbit category `TensorCat.Orbit B` the morphism `φ` is
an involution `t` of the image of `Y` (`TensorCat.Orbit.twisted`), so that `(1 + t) / 2` and
`(1 - t) / 2` are complementary idempotents (`TensorCat.Orbit.halfIdem`).

## Main results

* `TensorCat.Orbit.exists_split_halves`: if the unit object is a retract of `Y ⊗ Y`, spans the
  morphisms `𝟙 ⟶ Y ⊗ Y`, admits no nonzero morphism to `Z`, and the morphisms of the orbit
  category from `Y ⊗ Y` to itself have dimension at most six, then there is a sign `μ` such that,
  for each sign `a`, the tensor product of the idempotents `(1 + a t) / 2` and `(1 + a μ t) / 2`
  factors through the unit object as a retraction followed by its section.
* `TensorCat.Orbit.exists_invertible_halves`: hence, in the idempotent completion of the orbit
  category, the image of `Y` is a direct sum of two objects each of which has a two-sided tensor
  inverse.

## Method

Morphisms of the orbit category have an untwisted and a twisted part; call a morphism even or odd
when the twisted, respectively the untwisted, part vanishes. The involutions `t ⊗ 1` and `1 ⊗ t`
of `Y ⊗ Y` are odd and commute, and the even morphism `η ≫ (t ⊗ t)` is a multiple `μ • η` of the
inclusion `η` of the unit object, with `μ * μ = 1`. The four products of half idempotents are
orthogonal idempotents `Q`, `Q'`, `R`, `R'` of `Y ⊗ Y`: the unit object is a retract of `Q` and
of `Q'` (odd endomorphisms of the unit object vanish), and `R`, `R'` are nonzero
(`TensorCat.Orbit.eq_zero_of_whiskerLeft_eq_smul`). If the retraction through `Q` did not
exhaust `Q`, there would be seven linearly independent endomorphisms of `Y ⊗ Y`
(`CategoryTheory.Linear.linearIndependent_of_blocks`).
-/

open CategoryTheory MonoidalCategory

universe w v u

attribute [local instance] CategoryTheory.Idempotents.Karoubi.monoidalCategoryStruct
  CategoryTheory.Idempotents.Karoubi.monoidalCategory

namespace CategoryTheory

namespace Linear

variable {k : Type w} [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]

/-- Let `Q`, `Q'`, `R`, `R'` be pairwise orthogonal endomorphisms of an object `P` of a linear
category, with `R` and `R'` nonzero idempotents, and let an object `I` with nonzero identity be
a retract of `P` through `Q` (by `g`, `f`) and through `Q'` (by `g'`, `f'`). If `f ≫ g` is not
`Q`, then `f ≫ g`, `f ≫ g'`, `f' ≫ g`, `f' ≫ g'`, `R`, `R'` and `Q` are linearly independent. -/
theorem linearIndependent_of_blocks
    {P I : D} (Q Q' R R' : P ⟶ P) (g g' : I ⟶ P) (f f' : P ⟶ I)
    (hI : 𝟙 I ≠ 0) (hgf : g ≫ f = 𝟙 I) (hgf' : g' ≫ f' = 𝟙 I)
    (hgQ : g ≫ Q = g) (hQf : Q ≫ f = f) (hgQ' : g' ≫ Q' = g') (hQf' : Q' ≫ f' = f')
    (hQQ' : Q ≫ Q' = 0) (hQ'Q : Q' ≫ Q = 0) (hQR : Q ≫ R = 0) (hRQ : R ≫ Q = 0)
    (hQR' : Q ≫ R' = 0) (hR'Q : R' ≫ Q = 0) (hQ'R : Q' ≫ R = 0) (hRQ' : R ≫ Q' = 0)
    (hQ'R' : Q' ≫ R' = 0) (hR'Q' : R' ≫ Q' = 0) (hRR' : R ≫ R' = 0) (hR'R : R' ≫ R = 0)
    (hRR : R ≫ R = R) (hR'R' : R' ≫ R' = R') (hR : R ≠ 0) (hR' : R' ≠ 0) (hne : f ≫ g ≠ Q) :
    LinearIndependent k ![f ≫ g, f ≫ g', f' ≫ g, f' ≫ g', R, R', Q] := by
  have gf' : g ≫ f' = 0 := by
    rw [← hgQ, ← hQf', Category.assoc, reassoc_of% hQQ', Limits.zero_comp, Limits.comp_zero]
  have g'f : g' ≫ f = 0 := by
    rw [← hgQ', ← hQf, Category.assoc, reassoc_of% hQ'Q, Limits.zero_comp, Limits.comp_zero]
  have gR : g ≫ R = 0 := by rw [← hgQ, Category.assoc, hQR, Limits.comp_zero]
  have gR' : g ≫ R' = 0 := by rw [← hgQ, Category.assoc, hQR', Limits.comp_zero]
  have g'R : g' ≫ R = 0 := by rw [← hgQ', Category.assoc, hQ'R, Limits.comp_zero]
  have g'R' : g' ≫ R' = 0 := by rw [← hgQ', Category.assoc, hQ'R', Limits.comp_zero]
  have g'Q : g' ≫ Q = 0 := by rw [← hgQ', Category.assoc, hQ'Q, Limits.comp_zero]
  have Rf : R ≫ f = 0 := by rw [← hQf, reassoc_of% hRQ, Limits.zero_comp]
  have R'f : R' ≫ f = 0 := by rw [← hQf, reassoc_of% hR'Q, Limits.zero_comp]
  have Rf' : R ≫ f' = 0 := by rw [← hQf', reassoc_of% hRQ', Limits.zero_comp]
  have R'f' : R' ≫ f' = 0 := by rw [← hQf', reassoc_of% hR'Q', Limits.zero_comp]
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_seven] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
  have smul_id : ∀ a : k, a • 𝟙 I = 0 → a = 0 := fun a ha =>
    (smul_eq_zero.1 ha).resolve_right hI
  have h1 : c 1 = 0 := by
    have h := congrArg (fun x => g ≫ x ≫ f') hc
    simp only [Preadditive.comp_add, Preadditive.add_comp, Linear.comp_smul, Linear.smul_comp,
      Category.assoc, reassoc_of% hgf, hgf', gf', reassoc_of% gf', reassoc_of% gR,
      reassoc_of% gR', reassoc_of% hgQ, Limits.zero_comp, Limits.comp_zero, smul_zero, add_zero,
      zero_add] at h
    exact smul_id _ h
  have h2 : c 2 = 0 := by
    have h := congrArg (fun x => g' ≫ x ≫ f) hc
    simp only [Preadditive.comp_add, Preadditive.add_comp, Linear.comp_smul, Linear.smul_comp,
      Category.assoc, reassoc_of% hgf', hgf, g'f, reassoc_of% g'f, reassoc_of% g'R,
      reassoc_of% g'R', reassoc_of% g'Q, Limits.zero_comp, Limits.comp_zero, smul_zero, add_zero,
      zero_add] at h
    exact smul_id _ h
  have h3 : c 3 = 0 := by
    have h := congrArg (fun x => g' ≫ x ≫ f') hc
    simp only [Preadditive.comp_add, Preadditive.add_comp, Linear.comp_smul, Linear.smul_comp,
      Category.assoc, reassoc_of% hgf', hgf', gf', reassoc_of% g'f, reassoc_of% g'R,
      reassoc_of% g'R', reassoc_of% g'Q, Limits.zero_comp, Limits.comp_zero, smul_zero, add_zero,
      zero_add] at h
    exact smul_id _ h
  have h4 : c 4 = 0 := by
    have h := congrArg (fun x => R ≫ x ≫ R) hc
    simp only [Preadditive.comp_add, Preadditive.add_comp, Linear.comp_smul, Linear.smul_comp,
      Category.assoc, reassoc_of% Rf, reassoc_of% Rf', hRR, reassoc_of% hRR',
      reassoc_of% hRQ, Limits.zero_comp, Limits.comp_zero, smul_zero, add_zero, zero_add] at h
    exact (smul_eq_zero.1 h).resolve_right hR
  have h5 : c 5 = 0 := by
    have h := congrArg (fun x => R' ≫ x ≫ R') hc
    simp only [Preadditive.comp_add, Preadditive.add_comp, Linear.comp_smul, Linear.smul_comp,
      Category.assoc, reassoc_of% R'f, reassoc_of% R'f', hR'R', reassoc_of% hR'R,
      reassoc_of% hR'Q, Limits.zero_comp, Limits.comp_zero, smul_zero, add_zero, zero_add] at h
    exact (smul_eq_zero.1 h).resolve_right hR'
  have h06 : c 0 + c 6 = 0 := by
    have h := congrArg (fun x => g ≫ x ≫ f) hc
    simp only [Preadditive.comp_add, Preadditive.add_comp, Linear.comp_smul, Linear.smul_comp,
      Category.assoc, reassoc_of% hgf, hgf, g'f, reassoc_of% gf', reassoc_of% gR,
      reassoc_of% gR', reassoc_of% hgQ, Limits.zero_comp, Limits.comp_zero, smul_zero, add_zero,
      ← add_smul] at h
    exact smul_id _ h
  have h0 : c 0 = 0 := by
    rw [h1, h2, h3, h4, h5, eq_neg_of_add_eq_zero_right h06] at hc
    simp only [zero_smul, add_zero, neg_smul] at hc
    by_contra h0
    apply hne
    have h7 : c 0 • (f ≫ g - Q) = 0 := by
      rw [smul_sub, sub_eq_add_neg]
      exact hc
    exact sub_eq_zero.1 ((smul_eq_zero.1 h7).resolve_left h0)
  have h6 : c 6 = 0 := by
    rw [h0, zero_add] at h06
    exact h06
  intro i
  fin_cases i <;> assumption

end Linear

namespace Idempotents.Karoubi

/-- An object of the idempotent completion whose idempotent factors through an object `X` as a
retraction followed by its section is isomorphic to the image of `X`. -/
def isoOfSplit {D : Type*} [Category D] (P : Karoubi D) (X : D) (f : P.X ⟶ X) (g : X ⟶ P.X)
    (hfg : f ≫ g = P.p) (hgf : g ≫ f = 𝟙 X) : P ≅ (toKaroubi D).obj X where
  hom := ⟨f, by
    change P.p ≫ f ≫ 𝟙 X = f
    rw [← hfg, Category.comp_id, Category.assoc, hgf, Category.comp_id]⟩
  inv := ⟨g, by
    change 𝟙 X ≫ g ≫ P.p = g
    rw [← hfg, Category.id_comp, reassoc_of% hgf]⟩
  hom_inv_id := Karoubi.hom_ext _ _ hfg
  inv_hom_id := Karoubi.hom_ext _ _ hgf

end Idempotents.Karoubi

end CategoryTheory

namespace TensorCat.Orbit

/-! ### Even and odd morphisms -/

section Parity

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [MonoidalPreadditive C] {B : CentralInvolution C}

/-- A morphism of the orbit category is even when its twisted part vanishes. -/
def IsEven {V W : Orbit B} (f : V ⟶ W) : Prop := f.f₁ = 0

/-- A morphism of the orbit category is odd when its untwisted part vanishes. -/
def IsOdd {V W : Orbit B} (f : V ⟶ W) : Prop := f.f₀ = 0

omit [MonoidalPreadditive C] in
/-- The composite of two even morphisms is even. -/
theorem IsEven.comp {V W U : Orbit B} {f : V ⟶ W} {g : W ⟶ U} (hf : IsEven f) (hg : IsEven g) :
    IsEven (f ≫ g) := by
  unfold IsEven at *
  rw [comp_f₁, hf, hg]
  simp

/-- The composite of two odd morphisms is even. -/
theorem IsOdd.comp {V W U : Orbit B} {f : V ⟶ W} {g : W ⟶ U} (hf : IsOdd f) (hg : IsOdd g) :
    IsEven (f ≫ g) := by
  unfold IsOdd at *
  unfold IsEven
  rw [comp_f₁, hf, hg]
  simp

omit [MonoidalPreadditive C] in
/-- An even morphism followed by an odd one is odd. -/
theorem IsEven.comp_isOdd {V W U : Orbit B} {f : V ⟶ W} {g : W ⟶ U} (hf : IsEven f)
    (hg : IsOdd g) : IsOdd (f ≫ g) := by
  unfold IsOdd at *
  unfold IsEven at *
  rw [comp_f₀, hf, hg]
  simp

/-- An odd morphism followed by an even one is odd. -/
theorem IsOdd.comp_isEven {V W U : Orbit B} {f : V ⟶ W} {g : W ⟶ U} (hf : IsOdd f)
    (hg : IsEven g) : IsOdd (f ≫ g) := by
  unfold IsOdd at *
  unfold IsEven at *
  rw [comp_f₀, hf, hg]
  simp

omit [MonoidalPreadditive C] in
/-- The image of a morphism of `C` in the orbit category is even. -/
theorem isEven_inc {V W : C} (f : V ⟶ W) : IsEven (inc f : (of V : Orbit B) ⟶ of W) := rfl

/-- Whiskering an odd morphism on the right gives an odd morphism. -/
theorem IsOdd.whiskerRight {V V' : Orbit B} {f : V ⟶ V'} (hf : IsOdd f) (W : Orbit B) :
    IsOdd (f ▷ W) := by
  unfold IsOdd at *
  rw [whiskerRight_f₀, hf]
  simp

/-- Whiskering an odd morphism on the left gives an odd morphism. -/
theorem IsOdd.whiskerLeft (V : Orbit B) {W W' : Orbit B} {g : W ⟶ W'} (hg : IsOdd g) :
    IsOdd (V ◁ g) := by
  unfold IsOdd at *
  rw [whiskerLeft_f₀, hg]
  simp

/-- An odd morphism vanishes when there is no nonzero twisted morphism between its ends. -/
theorem eq_zero_of_isOdd {V W : Orbit B} {f : V ⟶ W} (hf : IsOdd f)
    (h : ∀ g : V.obj ⟶ W.obj ⊗ B.Z.1, g = 0) : f = 0 := by
  ext
  · exact hf
  · exact h _

/-- The endomorphism of the image of `Y` in the orbit category with twisted part `t` and no
untwisted part. -/
def twisted {Y : C} (t : Y ⟶ Y ⊗ B.Z.1) : (of Y : Orbit B) ⟶ of Y := ⟨0, t⟩

omit [MonoidalPreadditive C] in
/-- The endomorphism with twisted part `t` and no untwisted part is odd. -/
theorem isOdd_twisted {Y : C} (t : Y ⟶ Y ⊗ B.Z.1) : IsOdd (twisted t) := rfl

/-- If the contracted square of `t : Y ⟶ Y ⊗ Z` is the identity, then the endomorphism of the
orbit category with twisted part `t` is an involution. -/
theorem twisted_comp_twisted {Y : C} (t : Y ⟶ Y ⊗ B.Z.1)
    (ht : t ≫ t ▷ B.Z.1 ≫ contract B Y = 𝟙 Y) :
    twisted t ≫ twisted t = 𝟙 (of Y : Orbit B) := by
  ext
  · rw [comp_f₀]
    simp [twisted, ht]
  · rw [comp_f₁]
    simp [twisted]

end Parity

variable {k : Type w} [Field k] {𝒜 : Type u} [Category.{v} 𝒜] [MonoidalCategory 𝒜]
  [Preadditive 𝒜] [Linear k 𝒜] [MonoidalPreadditive 𝒜] [MonoidalLinear k 𝒜]

/-! ### The two twists of a tensor square are not proportional -/

section PartialTrace

variable {B : CentralInvolution 𝒜}

/-- If the unit object is a retract of `Y ⊗ Y` and there is no nonzero morphism from the unit
object to `Z`, then a morphism `t : Y ⟶ Y ⊗ Z` vanishes as soon as `t` on the second factor of
`Y ⊗ Y` is a multiple of `t` on the first factor with `Z` moved to the right. -/
theorem eq_zero_of_whiskerLeft_eq_smul {Y : 𝒜} (t : Y ⟶ Y ⊗ B.Z.1)
    (u : 𝟙_ 𝒜 ⟶ Y ⊗ Y) (v : Y ⊗ Y ⟶ 𝟙_ 𝒜) (huv : u ≫ v = 𝟙 _)
    (h1Z : ∀ f : 𝟙_ 𝒜 ⟶ B.Z.1, f = 0) (σ : k)
    (h : Y ◁ t ≫ (α_ Y Y B.Z.1).inv = σ • (t ▷ Y ≫ slide B Y Y)) : t = 0 := by
  have hτ : u ≫ Y ◁ t ≫ (α_ Y Y B.Z.1).inv ≫ v ▷ B.Z.1 = 0 := by
    have h0 := h1Z ((u ≫ Y ◁ t ≫ (α_ Y Y B.Z.1).inv ≫ v ▷ B.Z.1) ≫ (λ_ B.Z.1).hom)
    exact (cancel_mono (λ_ B.Z.1).hom).1 (by rw [h0, Limits.zero_comp])
  have hA : (λ_ Y).inv ≫ u ▷ Y ≫ (α_ Y Y Y).hom ≫
      Y ◁ ((Y ◁ t ≫ (α_ Y Y B.Z.1).inv) ≫ (α_ Y Y B.Z.1).hom) ≫
        (α_ Y Y (Y ⊗ B.Z.1)).inv ≫ v ▷ (Y ⊗ B.Z.1) ≫ (λ_ (Y ⊗ B.Z.1)).hom = t := by
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, associator_inv_naturality_right_assoc,
      Iso.hom_inv_id_assoc, ← whisker_exchange_assoc, ← comp_whiskerRight_assoc, huv,
      id_whiskerRight, Category.id_comp, leftUnitor_naturality, Iso.inv_hom_id_assoc]
  have hB : (λ_ Y).inv ≫ u ▷ Y ≫ (α_ Y Y Y).hom ≫
      Y ◁ ((t ▷ Y ≫ slide B Y Y) ≫ (α_ Y Y B.Z.1).hom) ≫
        (α_ Y Y (Y ⊗ B.Z.1)).inv ≫ v ▷ (Y ⊗ B.Z.1) ≫ (λ_ (Y ⊗ B.Z.1)).hom = 0 := by
    have e1 : Y ◁ Y ◁ (B.Z.2.β Y).hom ≫ (α_ Y Y (Y ⊗ B.Z.1)).inv ≫ v ▷ (Y ⊗ B.Z.1) =
        (α_ Y Y (B.Z.1 ⊗ Y)).inv ≫ v ▷ (B.Z.1 ⊗ Y) ≫ 𝟙_ 𝒜 ◁ (B.Z.2.β Y).hom := by
      rw [← whisker_exchange, associator_inv_naturality_right_assoc]
    have e2 : u ▷ Y ≫ (α_ Y Y Y).hom ≫ Y ◁ (t ▷ Y) ≫ Y ◁ (α_ Y B.Z.1 Y).hom ≫
        (α_ Y Y (B.Z.1 ⊗ Y)).inv ≫ v ▷ (B.Z.1 ⊗ Y) =
          (u ≫ Y ◁ t ≫ (α_ Y Y B.Z.1).inv ≫ v ▷ B.Z.1) ▷ Y ≫ (α_ (𝟙_ 𝒜) B.Z.1 Y).hom := by
      monoidal
    rw [slide]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, whiskerLeft_comp]
    rw [reassoc_of% e1, reassoc_of% e2, hτ]
    simp
  rw [← hA, h]
  simp only [Linear.smul_comp, Linear.comp_smul, MonoidalLinear.whiskerLeft_smul] at hB ⊢
  rw [hB, smul_zero]

end PartialTrace

/-! ### The half idempotents -/

section Halves

variable {B : CentralInvolution 𝒜}

/-- The endomorphism `(1 + a t) / 2` of the image of `Y` in the orbit category, where `t` is the
endomorphism with twisted part `φ`. -/
def halfIdem {Y : 𝒜} (φ : Y ⟶ Y ⊗ B.Z.1) (a : k) : (of Y : Orbit B) ⟶ of Y :=
  (2⁻¹ : k) • (𝟙 (of Y) + a • twisted φ)

/-- For a sign `a` and an involution `t`, the endomorphism `(1 + a t) / 2` is idempotent. -/
theorem halfIdem_comp_self {Y : 𝒜} (h2 : (2 : k) ≠ 0) (φ : Y ⟶ Y ⊗ B.Z.1)
    (hφ : φ ≫ φ ▷ B.Z.1 ≫ contract B Y = 𝟙 Y) {a : k} (ha : a * a = 1) :
    halfIdem φ a ≫ halfIdem φ a = halfIdem φ a := by
  have hT := twisted_comp_twisted φ hφ
  rcases mul_self_eq_one_iff.1 ha with rfl | rfl <;>
    simp only [halfIdem, Preadditive.comp_add, Preadditive.add_comp, Linear.comp_smul,
      Linear.smul_comp, Category.comp_id, Category.id_comp, hT, smul_add, smul_smul] <;>
    match_scalars <;> field_simp <;> ring

/-- For a sign `a` and an involution `t`, the endomorphisms `(1 + a t) / 2` and `(1 - a t) / 2`
are orthogonal. -/
theorem halfIdem_comp_neg {Y : 𝒜} (φ : Y ⟶ Y ⊗ B.Z.1)
    (hφ : φ ≫ φ ▷ B.Z.1 ≫ contract B Y = 𝟙 Y) {a : k} (ha : a * a = 1) :
    halfIdem φ a ≫ halfIdem φ (-a) = 0 := by
  have hT := twisted_comp_twisted φ hφ
  rcases mul_self_eq_one_iff.1 ha with rfl | rfl <;>
    simp only [halfIdem, Preadditive.comp_add, Preadditive.add_comp, Linear.comp_smul,
      Linear.smul_comp, Category.comp_id, Category.id_comp, hT, smul_add, smul_smul] <;>
    match_scalars <;> ring

omit [MonoidalPreadditive 𝒜] [MonoidalLinear k 𝒜] in
/-- The endomorphisms `(1 + a t) / 2` and `(1 - a t) / 2` add up to the identity. -/
theorem halfIdem_add_neg {Y : 𝒜} (h2 : (2 : k) ≠ 0) (φ : Y ⟶ Y ⊗ B.Z.1) (a : k) :
    halfIdem φ a + halfIdem φ (-a) = 𝟙 (of Y : Orbit B) := by
  simp only [halfIdem]
  match_scalars <;> field_simp <;> ring

/-- Let `B` be a central involution, with object `Z`, of a linear monoidal category in which the
unit object admits no nonzero morphism to `Z`, and let `φ : Y ⟶ Y ⊗ Z` have contracted square
the identity. Suppose that the unit object is a retract of `Y ⊗ Y`, that every morphism
`𝟙 ⟶ Y ⊗ Y` is a multiple of the inclusion `η`, and that the morphisms `Y ⊗ Y ⟶ Y ⊗ Y` and
`Y ⊗ Y ⟶ (Y ⊗ Y) ⊗ Z` together span a space of dimension at most `6`. Then there is a sign `μ`
such that, for every sign `a`, the tensor product of the half idempotents of `a` and of `a * μ`
factors through the unit object of the orbit category as a retraction followed by its section. -/
theorem exists_split_halves (B : CentralInvolution 𝒜) (h2 : (2 : k) ≠ 0) (h1 : 𝟙 (𝟙_ 𝒜) ≠ 0)
    (hZ : ∀ f : 𝟙_ 𝒜 ⟶ B.Z.1, f = 0)
    (Y : 𝒜) (φ : Y ⟶ Y ⊗ B.Z.1) (hφ : φ ≫ φ ▷ B.Z.1 ≫ contract B Y = 𝟙 Y)
    (η : 𝟙_ 𝒜 ⟶ Y ⊗ Y) (ε : Y ⊗ Y ⟶ 𝟙_ 𝒜) (hηε : η ≫ ε = 𝟙 (𝟙_ 𝒜))
    (hη : ∀ f : 𝟙_ 𝒜 ⟶ Y ⊗ Y, ∃ c : k, f = c • η)
    (hdim : ∀ v : Fin 7 → (Y ⊗ Y ⟶ Y ⊗ Y) × (Y ⊗ Y ⟶ (Y ⊗ Y) ⊗ B.Z.1),
      ¬ LinearIndependent k v) :
    ∃ μ : k, μ * μ = 1 ∧ ∀ a : k, a * a = 1 →
      ∃ (f : (of Y ⊗ of Y : Orbit B) ⟶ 𝟙_ (Orbit B)) (g : 𝟙_ (Orbit B) ⟶ of Y ⊗ of Y),
        f ≫ g = halfIdem φ a ⊗ₘ halfIdem φ (a * μ) ∧ g ≫ f = 𝟙 _ := by
  have hT : twisted φ ≫ twisted φ = 𝟙 (of Y : Orbit B) := twisted_comp_twisted φ hφ
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : (of Y ⊗ of Y : Orbit B) ⟶ of Y ⊗ of Y, T₁ = twisted φ ▷ of Y :=
    ⟨_, rfl⟩
  obtain ⟨T₂, hT₂⟩ : ∃ T₂ : (of Y ⊗ of Y : Orbit B) ⟶ of Y ⊗ of Y, T₂ = of Y ◁ twisted φ :=
    ⟨_, rfl⟩
  have h₁ : T₁ ≫ T₁ = 𝟙 _ := by rw [hT₁, ← comp_whiskerRight, hT, id_whiskerRight]
  have h₂ : T₂ ≫ T₂ = 𝟙 _ := by rw [hT₂, ← whiskerLeft_comp, hT, whiskerLeft_id]
  have hc : T₁ ≫ T₂ = T₂ ≫ T₁ := by rw [hT₁, hT₂, whisker_exchange]
  have o₁ : IsOdd T₁ := hT₁ ▸ (isOdd_twisted φ).whiskerRight _
  have o₂ : IsOdd T₂ := hT₂ ▸ (isOdd_twisted φ).whiskerLeft _
  obtain ⟨U, hU⟩ : ∃ U : 𝟙_ (Orbit B) ⟶ of Y ⊗ of Y, U = inc η := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : (of Y ⊗ of Y : Orbit B) ⟶ 𝟙_ (Orbit B), V = inc ε := ⟨_, rfl⟩
  have eU : IsEven U := hU ▸ isEven_inc η
  have eV : IsEven V := hV ▸ isEven_inc ε
  have hUV : U ≫ V = 𝟙 _ := by
    rw [hU, hV, ← inc_comp, hηε]
    exact inc_id _
  have hone : (𝟙 (𝟙_ (Orbit B)) : 𝟙_ (Orbit B) ⟶ 𝟙_ (Orbit B)) ≠ 0 := fun h =>
    h1 (by simpa using congrArg Hom.f₀ h)
  have odd11 : ∀ X : 𝟙_ (Orbit B) ⟶ 𝟙_ (Orbit B), IsOdd X → X = 0 := fun X hX =>
    eq_zero_of_isOdd hX fun g => (cancel_mono (λ_ B.Z.1).hom).1 (by
      rw [hZ (g ≫ (λ_ B.Z.1).hom), Limits.zero_comp])
  have hUT₁V : U ≫ T₁ ≫ V = 0 := odd11 _ (eU.comp_isOdd (o₁.comp_isEven eV))
  have hUT₂V : U ≫ T₂ ≫ V = 0 := odd11 _ (eU.comp_isOdd (o₂.comp_isEven eV))
  -- the two involutions are not proportional
  have hprop : ∀ σ : k, T₂ ≠ σ • T₁ := by
    intro σ h
    have ht0 : φ = 0 := by
      refine eq_zero_of_whiskerLeft_eq_smul φ η ε hηε hZ σ ?_
      have h3 := congrArg Hom.f₁ h
      rw [hT₁, hT₂, smul_f₁, whiskerLeft_f₁, whiskerRight_f₁] at h3
      exact h3
    have hY : 𝟙 Y = 0 := by rw [← hφ, ht0, Limits.zero_comp]
    apply h1
    calc 𝟙 (𝟙_ 𝒜) = η ≫ (𝟙 Y ⊗ₘ 𝟙 Y) ≫ ε := by simp [hηε]
      _ = 0 := by
        rw [hY]
        simp
  have hE : ∀ a b : k, halfIdem φ a ⊗ₘ halfIdem φ b =
      ((2⁻¹ : k) • (𝟙 _ + a • T₁)) ≫ ((2⁻¹ : k) • (𝟙 _ + b • T₂)) := by
    intro a b
    rw [tensorHom_def, hT₁, hT₂, halfIdem, halfIdem]
    simp only [MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
      MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, id_whiskerRight,
      whiskerLeft_id]
  -- every product of two half idempotents is nonzero
  have hEne : ∀ a b : k, b ≠ 0 → halfIdem φ a ⊗ₘ halfIdem φ b ≠ 0 := by
    intro a b hb h
    rw [hE, Linear.smul_comp, Linear.comp_smul, smul_smul] at h
    have h4 : ((2⁻¹ : k) * 2⁻¹) ≠ 0 := mul_ne_zero (inv_ne_zero h2) (inv_ne_zero h2)
    have h5 := (smul_eq_zero.1 h).resolve_left h4
    simp only [Preadditive.comp_add, Preadditive.add_comp, Linear.comp_smul, Linear.smul_comp,
      Category.comp_id, Category.id_comp] at h5
    have h6 := congrArg Hom.f₁ h5
    have hev : (T₁ ≫ T₂).f₁ = 0 := o₁.comp o₂
    simp only [add_f₁, smul_f₁, id_f₁, zero_f₁, hev, smul_zero, add_zero, zero_add] at h6
    apply hprop (-(b⁻¹ * a))
    ext
    · rw [smul_f₀]
      have e1 : T₁.f₀ = 0 := o₁
      have e2 : T₂.f₀ = 0 := o₂
      rw [e1, e2, smul_zero]
    · rw [smul_f₁]
      have h7 : b • T₂.f₁ = -(a • T₁.f₁) := eq_neg_of_add_eq_zero_right h6
      calc T₂.f₁ = b⁻¹ • b • T₂.f₁ := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
        _ = -(b⁻¹ * a) • T₁.f₁ := by rw [h7, smul_neg, smul_smul, neg_smul]
  -- the scalar `μ`
  obtain ⟨μ, hμX⟩ : ∃ μ : k, U ≫ T₁ ≫ T₂ = μ • U := by
    have hev : IsEven (U ≫ T₁ ≫ T₂) := eU.comp (o₁.comp o₂)
    obtain ⟨μ, hμ⟩ := hη (U ≫ T₁ ≫ T₂).f₀
    refine ⟨μ, ?_⟩
    have e0 : U.f₀ = η := by rw [hU, inc_f₀]
    have e1 : U.f₁ = 0 := eU
    ext
    · rw [hμ, smul_f₀, e0]
    · rw [smul_f₁, e1, smul_zero]
      exact hev
  have hU0 : U ≠ 0 := fun h => hone (by rw [← hUV, h, Limits.zero_comp])
  have hμ : μ * μ = 1 := by
    have hUT : U ≫ T₁ = μ • (U ≫ T₂) := by
      calc U ≫ T₁ = (U ≫ T₁ ≫ T₂) ≫ T₂ := by simp only [Category.assoc, h₂, Category.comp_id]
        _ = μ • (U ≫ T₂) := by rw [hμX, Linear.smul_comp]
    have h3 : U = (μ * μ) • U := by
      calc U = (U ≫ T₁) ≫ T₁ := by rw [Category.assoc, h₁, Category.comp_id]
        _ = μ • (U ≫ T₂ ≫ T₁) := by rw [hUT, Linear.smul_comp, Category.assoc]
        _ = μ • (U ≫ T₁ ≫ T₂) := by rw [hc]
        _ = (μ * μ) • U := by rw [hμX, smul_smul]
    by_contra hne
    have h4 : (1 - μ * μ) • U = 0 := by
      rw [sub_smul, one_smul, ← h3, sub_self]
    rcases smul_eq_zero.1 h4 with h | h
    · exact hne (sub_eq_zero.1 h).symm
    · exact hU0 h
  refine ⟨μ, hμ, ?_⟩
  -- the unit object is a retract of the block of `a` and `a μ`
  have hret : ∀ a : k, a * a = 1 →
      U ≫ (halfIdem φ a ⊗ₘ halfIdem φ (a * μ)) ≫ V = (2⁻¹ : k) • 𝟙 _ := by
    intro a ha
    rw [hE]
    simp only [Preadditive.comp_add, Preadditive.add_comp, Linear.comp_smul, Linear.smul_comp,
      Category.comp_id, Category.id_comp, Category.assoc]
    rw [hUV, hUT₂V, hUT₁V, reassoc_of% hμX, Linear.smul_comp, hUV]
    rcases mul_self_eq_one_iff.1 ha with rfl | rfl <;>
      rcases mul_self_eq_one_iff.1 hμ with rfl | rfl <;>
      match_scalars <;> field_simp <;> ring
  intro a ha
  have ha' : (-a) * (-a) = 1 := by rw [neg_mul_neg, ha]
  have hb : (a * μ) * (a * μ) = 1 := by rw [mul_mul_mul_comm, ha, hμ, mul_one]
  have hb' : (-(a * μ)) * (-(a * μ)) = 1 := by rw [neg_mul_neg, hb]
  have hb0 : a * μ ≠ 0 := by
    intro h
    rw [h, mul_zero] at hb
    exact zero_ne_one hb
  have ia := halfIdem_comp_self h2 φ hφ ha
  have ia' := halfIdem_comp_self h2 φ hφ ha'
  have ib := halfIdem_comp_self h2 φ hφ hb
  have ib' := halfIdem_comp_self h2 φ hφ hb'
  have oa : halfIdem φ a ≫ halfIdem φ (-a) = 0 := halfIdem_comp_neg φ hφ ha
  have oa' : halfIdem φ (-a) ≫ halfIdem φ a = 0 := by
    have h := halfIdem_comp_neg φ hφ ha'
    rwa [neg_neg] at h
  have ob : halfIdem φ (a * μ) ≫ halfIdem φ (-(a * μ)) = 0 := halfIdem_comp_neg φ hφ hb
  have ob' : halfIdem φ (-(a * μ)) ≫ halfIdem φ (a * μ) = 0 := by
    have h := halfIdem_comp_neg φ hφ hb'
    rwa [neg_neg] at h
  -- the four blocks
  obtain ⟨Q, hQ⟩ : ∃ Q : (of Y ⊗ of Y : Orbit B) ⟶ of Y ⊗ of Y,
      Q = halfIdem φ a ⊗ₘ halfIdem φ (a * μ) := ⟨_, rfl⟩
  obtain ⟨Q', hQ'⟩ : ∃ Q' : (of Y ⊗ of Y : Orbit B) ⟶ of Y ⊗ of Y,
      Q' = halfIdem φ (-a) ⊗ₘ halfIdem φ (-(a * μ)) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : (of Y ⊗ of Y : Orbit B) ⟶ of Y ⊗ of Y,
      R = halfIdem φ a ⊗ₘ halfIdem φ (-(a * μ)) := ⟨_, rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R' : (of Y ⊗ of Y : Orbit B) ⟶ of Y ⊗ of Y,
      R' = halfIdem φ (-a) ⊗ₘ halfIdem φ (a * μ) := ⟨_, rfl⟩
  have hQQ : Q ≫ Q = Q := by rw [hQ, tensorHom_comp_tensorHom, ia, ib]
  have hQ'Q'' : Q' ≫ Q' = Q' := by rw [hQ', tensorHom_comp_tensorHom, ia', ib']
  have hRR : R ≫ R = R := by rw [hR, tensorHom_comp_tensorHom, ia, ib']
  have hR'R'' : R' ≫ R' = R' := by rw [hR', tensorHom_comp_tensorHom, ia', ib]
  have hQQ' : Q ≫ Q' = 0 := by
    rw [hQ, hQ', tensorHom_comp_tensorHom, oa, MonoidalPreadditive.zero_tensor]
  have hQ'Q : Q' ≫ Q = 0 := by
    rw [hQ, hQ', tensorHom_comp_tensorHom, oa', MonoidalPreadditive.zero_tensor]
  have hQR : Q ≫ R = 0 := by
    rw [hQ, hR, tensorHom_comp_tensorHom, ob, MonoidalPreadditive.tensor_zero]
  have hRQ : R ≫ Q = 0 := by
    rw [hQ, hR, tensorHom_comp_tensorHom, ob', MonoidalPreadditive.tensor_zero]
  have hQR' : Q ≫ R' = 0 := by
    rw [hQ, hR', tensorHom_comp_tensorHom, oa, MonoidalPreadditive.zero_tensor]
  have hR'Q : R' ≫ Q = 0 := by
    rw [hQ, hR', tensorHom_comp_tensorHom, oa', MonoidalPreadditive.zero_tensor]
  have hQ'R : Q' ≫ R = 0 := by
    rw [hQ', hR, tensorHom_comp_tensorHom, oa', MonoidalPreadditive.zero_tensor]
  have hRQ' : R ≫ Q' = 0 := by
    rw [hQ', hR, tensorHom_comp_tensorHom, oa, MonoidalPreadditive.zero_tensor]
  have hQ'R' : Q' ≫ R' = 0 := by
    rw [hQ', hR', tensorHom_comp_tensorHom, ob', MonoidalPreadditive.tensor_zero]
  have hR'Q' : R' ≫ Q' = 0 := by
    rw [hQ', hR', tensorHom_comp_tensorHom, ob, MonoidalPreadditive.tensor_zero]
  have hRR' : R ≫ R' = 0 := by
    rw [hR, hR', tensorHom_comp_tensorHom, oa, MonoidalPreadditive.zero_tensor]
  have hR'R : R' ≫ R = 0 := by
    rw [hR, hR', tensorHom_comp_tensorHom, oa', MonoidalPreadditive.zero_tensor]
  have hRne : R ≠ 0 := hR ▸ hEne a (-(a * μ)) (neg_ne_zero.2 hb0)
  have hR'ne : R' ≠ 0 := hR' ▸ hEne (-a) (a * μ) hb0
  have hUQV : U ≫ Q ≫ V = (2⁻¹ : k) • 𝟙 _ := hQ ▸ hret a ha
  have hUQ'V : U ≫ Q' ≫ V = (2⁻¹ : k) • 𝟙 _ := by
    have h := hret (-a) ha'
    rw [neg_mul] at h
    rw [hQ']
    exact h
  have h22 : (2 : k) • (2⁻¹ : k) • 𝟙 (𝟙_ (Orbit B)) = 𝟙 _ := by
    rw [smul_smul, mul_inv_cancel₀ h2, one_smul]
  have hgf : (U ≫ Q) ≫ ((2 : k) • (Q ≫ V)) = 𝟙 _ := by
    rw [Linear.comp_smul, Category.assoc, reassoc_of% hQQ, hUQV, h22]
  have hgf' : (U ≫ Q') ≫ ((2 : k) • (Q' ≫ V)) = 𝟙 _ := by
    rw [Linear.comp_smul, Category.assoc, reassoc_of% hQ'Q'', hUQ'V, h22]
  refine ⟨(2 : k) • (Q ≫ V), U ≫ Q, ?_, hgf⟩
  rw [← hQ]
  -- otherwise there are seven independent endomorphisms
  by_contra hne
  have hli := Linear.linearIndependent_of_blocks (k := k) Q Q' R R' (U ≫ Q) (U ≫ Q')
    ((2 : k) • (Q ≫ V)) ((2 : k) • (Q' ≫ V)) hone hgf hgf'
    (by rw [Category.assoc, hQQ]) (by rw [Linear.comp_smul, reassoc_of% hQQ])
    (by rw [Category.assoc, hQ'Q'']) (by rw [Linear.comp_smul, reassoc_of% hQ'Q''])
    hQQ' hQ'Q hQR hRQ hQR' hR'Q hQ'R hRQ' hQ'R' hR'Q' hRR' hR'R hRR hR'R'' hRne hR'ne hne
  let L : ((of Y ⊗ of Y : Orbit B) ⟶ of Y ⊗ of Y) →ₗ[k]
      (Y ⊗ Y ⟶ Y ⊗ Y) × (Y ⊗ Y ⟶ (Y ⊗ Y) ⊗ B.Z.1) :=
    { toFun := fun x => (x.f₀, x.f₁)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : LinearMap.ker L = ⊥ :=
    LinearMap.ker_eq_bot.2 fun x y h => hom_ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact hdim _ (hli.map' L hL)

open CategoryTheory.Idempotents in
/-- Let `B` be a central involution, with object `Z`, of a linear monoidal category whose unit
object is not zero and admits no nonzero morphism to `Z`.
Let `Y` be an object with a morphism `φ : Y ⟶ Y ⊗ Z` whose square, contracted, is the identity,
such that the unit object is a retract of `Y ⊗ Y`, every morphism `𝟙 ⟶ Y ⊗ Y` is a multiple of
the inclusion `η`, and the morphisms `Y ⊗ Y ⟶ Y ⊗ Y` and `Y ⊗ Y ⟶ (Y ⊗ Y) ⊗ Z` together span a
space of dimension at most `6`.  Then, in the idempotent completion of the orbit category, the
image of `Y` is a direct sum of two objects each of which has a two-sided tensor inverse. -/
theorem exists_invertible_halves (B : CentralInvolution 𝒜) (h2 : (2 : k) ≠ 0)
    (h1 : 𝟙 (𝟙_ 𝒜) ≠ 0) (hZ : ∀ f : 𝟙_ 𝒜 ⟶ B.Z.1, f = 0)
    (Y : 𝒜) (φ : Y ⟶ Y ⊗ B.Z.1) (hφ : φ ≫ φ ▷ B.Z.1 ≫ contract B Y = 𝟙 Y)
    (η : 𝟙_ 𝒜 ⟶ Y ⊗ Y) (ε : Y ⊗ Y ⟶ 𝟙_ 𝒜) (hηε : η ≫ ε = 𝟙 (𝟙_ 𝒜))
    (hη : ∀ f : 𝟙_ 𝒜 ⟶ Y ⊗ Y, ∃ c : k, f = c • η)
    (hdim : ∀ v : Fin 7 → (Y ⊗ Y ⟶ Y ⊗ Y) × (Y ⊗ Y ⟶ (Y ⊗ Y) ⊗ B.Z.1),
      ¬ LinearIndependent k v) :
    ∃ (P₁ P₂ : Karoubi (Orbit B)) (r₁ : (toKaroubi (Orbit B)).obj (of Y) ⟶ P₁)
      (p₁ : P₁ ⟶ (toKaroubi (Orbit B)).obj (of Y))
      (r₂ : (toKaroubi (Orbit B)).obj (of Y) ⟶ P₂) (p₂ : P₂ ⟶ (toKaroubi (Orbit B)).obj (of Y)),
      p₁ ≫ r₁ = 𝟙 P₁ ∧ p₂ ≫ r₂ = 𝟙 P₂ ∧ r₁ ≫ p₁ + r₂ ≫ p₂ = 𝟙 _ ∧
        (∃ S' : Karoubi (Orbit B), Nonempty (P₁ ⊗ S' ≅ 𝟙_ _) ∧ Nonempty (S' ⊗ P₁ ≅ 𝟙_ _)) ∧
        ∃ S' : Karoubi (Orbit B), Nonempty (P₂ ⊗ S' ≅ 𝟙_ _) ∧ Nonempty (S' ⊗ P₂ ≅ 𝟙_ _) := by
  obtain ⟨μ, hμ, hsplit⟩ := exists_split_halves B h2 h1 hZ Y φ hφ η ε hηε hη hdim
  -- the two halves, and the half of `a * μ` as the inverse of the half of `a`
  have idem : ∀ a : k, a * a = 1 → halfIdem (B := B) φ a ≫ halfIdem φ a = halfIdem φ a :=
    fun a ha => halfIdem_comp_self h2 φ hφ ha
  let half : ∀ a : k, a * a = 1 → Karoubi (Orbit B) := fun a ha => ⟨of Y, halfIdem φ a, idem a ha⟩
  have hinv : ∀ (a : k) (ha : a * a = 1), ∃ S' : Karoubi (Orbit B),
      Nonempty (half a ha ⊗ S' ≅ 𝟙_ _) ∧ Nonempty (S' ⊗ half a ha ≅ 𝟙_ _) := by
    intro a ha
    have hb : (a * μ) * (a * μ) = 1 := by rw [mul_mul_mul_comm, ha, hμ, mul_one]
    refine ⟨half (a * μ) hb, ?_, ?_⟩
    · obtain ⟨f, g, hfg, hgf⟩ := hsplit a ha
      exact ⟨Karoubi.isoOfSplit (half a ha ⊗ half (a * μ) hb) (𝟙_ (Orbit B)) f g hfg hgf⟩
    · obtain ⟨f, g, hfg, hgf⟩ := hsplit (a * μ) hb
      rw [mul_assoc, hμ, mul_one] at hfg
      exact ⟨Karoubi.isoOfSplit (half (a * μ) hb ⊗ half a ha) (𝟙_ (Orbit B)) f g hfg hgf⟩
  have hmk : ∀ (a : k) (ha : a * a = 1),
      ∃ (r : (toKaroubi (Orbit B)).obj (of Y) ⟶ half a ha)
        (p : half a ha ⟶ (toKaroubi (Orbit B)).obj (of Y)),
        r.f = halfIdem φ a ∧ p.f = halfIdem φ a := by
    intro a ha
    refine ⟨⟨halfIdem φ a, ?_⟩, ⟨halfIdem φ a, ?_⟩, rfl, rfl⟩
    · change 𝟙 _ ≫ halfIdem φ a ≫ halfIdem φ a = halfIdem φ a
      rw [Category.id_comp, idem a ha]
    · change halfIdem φ a ≫ halfIdem φ a ≫ 𝟙 _ = halfIdem φ a
      rw [Category.comp_id, idem a ha]
  have h11 : (1 : k) * 1 = 1 := one_mul 1
  have hnn : (-1 : k) * (-1) = 1 := by rw [neg_mul_neg, one_mul]
  obtain ⟨r₁, p₁, hr₁, hp₁⟩ := hmk 1 h11
  obtain ⟨r₂, p₂, hr₂, hp₂⟩ := hmk (-1) hnn
  refine ⟨half 1 h11, half (-1) hnn, r₁, p₁, r₂, p₂, ?_, ?_, ?_, hinv 1 h11, hinv (-1) hnn⟩
  · refine Karoubi.hom_ext _ _ ?_
    rw [Karoubi.comp_f, hr₁, hp₁]
    exact idem 1 h11
  · refine Karoubi.hom_ext _ _ ?_
    rw [Karoubi.comp_f, hr₂, hp₂]
    exact idem (-1) hnn
  · refine Karoubi.hom_ext _ _ ?_
    change r₁.f ≫ p₁.f + r₂.f ≫ p₂.f = 𝟙 _
    rw [hr₁, hp₁, hr₂, hp₂, idem 1 h11, idem (-1) hnn]
    exact halfIdem_add_neg h2 φ 1

end Halves

end TensorCat.Orbit
