/-
The Altschüler–Bruguières sliding ("Haar") lemma for a finite family of split simple objects
with two-sided duals.
-/
import Canon.Lemmas.Pivotal.Rotation
import Canon.Lemmas.Pivotal.Linear
import Canon.Lemmas.Pivotal.Braided
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The sliding lemma

Let `C` be a monoidal `k`-linear category and `s : ι → C` a finite family of objects with
two-sided duals `s' i` (`ExactPairing (s i) (s' i)` and `ExactPairing (s' i) (s i)`, with no
compatibility assumed between the two pairings). The hypotheses used below, all spelled out
in the statements, are those satisfied by representatives of the simple objects of a fusion
category whose simple objects have scalar endomorphisms:

* `hend`, `horth`: every endomorphism of `s i` is a scalar, and there are no non-zero morphisms
  between distinct members; the same for the duals (`hend'`, `horth'`);
* `hd`, `hd0`: the left dimension `Pivotal.leftTrace (s i) (s' i) (𝟙 _)` is `d i • 𝟙` with
  `d i ≠ 0`;
* `inc`, `prj`, `htot`: for every `j` the object `U ⊗ s j` is decomposed over the family, with
  inclusions `inc j i a : s i ⟶ U ⊗ s j` and projections `prj j i a` summing to the identity;
  `inc'`, `prj'`, `htot'`: likewise `s' i ⊗ U` is a sum of copies of the `s' j`.

## Main results

* `Pivotal.sum_rotateIn_comp_rotateOut`: the rotated inclusions and projections, weighted by
  `d j / d i`, resolve the identity of `s' i ⊗ U`.
* `Pivotal.sum_rightPartialTrace_natural`: the sliding lemma (Lemma 8.20.3 of
  Etingof–Gelaki–Nikshych–Ostrik, *Tensor Categories*, in the mirror-image convention; due to
  Altschüler and Bruguières): for `β W : V ⊗ W ⟶ V' ⊗ W` natural in `W`,
  `∑ j, d j • tr_{s j} (β (U ⊗ s j)) = (∑ i, d i • tr_{s i} (β (s i))) ▷ U`.
* `Pivotal.rightPartialTrace_monodromy_tensor`: in a braided category, the partial trace over
  `Y` of the double braiding of `V` with `U ⊗ Y` is the loop coloured `Y` around `V` followed by
  the double braiding of `V` with `U`.  With the sliding lemma it gives the identity by which
  the weighted sum of the loops absorbs the double braiding (EGNO (8.77); identity (7.2) of
  Müger, *From subfactors to categories and topology II*), proved in
  `Canon.Lemmas.Pivotal.HaarDecomposition`.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace Pivotal

section rotateLinear

variable {k : Type*} [Semiring k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
variable {X X' Y Y' U : C} [ExactPairing X' X] [ExactPairing Y' Y]

/-- `rotateOut` commutes with finite linear combinations. -/
theorem rotateOut_sum_smul {J : Type*} (t : Finset J) (c : J → k) (f : J → (X ⟶ U ⊗ Y)) :
    rotateOut X X' Y Y' U (∑ a ∈ t, c a • f a) = ∑ a ∈ t, c a • rotateOut X X' Y Y' U (f a) := by
  simp [rotateOut, tensorLeftHomEquiv, tensorRightHomEquiv, Preadditive.sum_comp,
    Preadditive.comp_sum, sum_whiskerRight, whiskerLeft_sum]

end rotateLinear

section haar

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
variable {ι : Type*} (s s' : ι → C) [∀ i, ExactPairing (s i) (s' i)]
  [∀ i, ExactPairing (s' i) (s i)]

/-- If `f ≫ p` is the scalar `lam` on `s i` and the rotated composite is the scalar `c` on
`s' j`, then `c * d j = lam * d i`, where `d` are the left dimensions. -/
theorem rotate_scalar_mul_dim (hunit : (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C) ≠ 0) (d : ι → k)
    (hd : ∀ i, leftTrace (s i) (s' i) (𝟙 _) = d i • 𝟙 _) {i j : ι} {U : C}
    (f : s i ⟶ U ⊗ s j) (p : U ⊗ s j ⟶ s i) (lam c : k) (hfp : f ≫ p = lam • 𝟙 _)
    (hc : rotateOut (s i) (s' i) (s j) (s' j) U f ≫ rotateIn (s i) (s' i) (s j) (s' j) U p =
      c • 𝟙 _) :
    c * d j = lam * d i := by
  have h := leftTrace_comp_eq_rightTrace_rotate (X' := s' i) (Y' := s' j) f p
  rw [hfp, hc, leftTrace_smul, rightTrace_smul, hd i] at h
  have h2 : rightTrace (s' j) (s j) (𝟙 _) = leftTrace (s j) (s' j) (𝟙 _) := by
    simp [rightTrace, leftTrace]
  rw [h2, hd j, smul_smul, smul_smul] at h
  by_contra hne
  have hz : (lam * d i - c * d j) • (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C) = 0 := by
    rw [sub_smul, h, sub_self]
  have hne' : lam * d i - c * d j ≠ 0 := fun h0 => hne (sub_eq_zero.mp h0).symm
  apply hunit
  rw [← inv_smul_smul₀ hne' (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C), hz, smul_zero]

variable [Fintype ι]

/-- Completeness of the rotated decompositions: if each `U ⊗ s j` is decomposed over the split
simple family `s` (inclusions `inc j i a`, projections `prj j i a`) and `s' i ⊗ U` is a sum of
copies of the `s' j`, then the rotated inclusions and projections, weighted by the ratios of
left dimensions, resolve the identity of `s' i ⊗ U`. -/
theorem sum_rotateIn_comp_rotateOut (hunit : (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C) ≠ 0) (d : ι → k)
    (hd : ∀ i, leftTrace (s i) (s' i) (𝟙 _) = d i • 𝟙 _) (hd0 : ∀ i, d i ≠ 0)
    (hend : ∀ i (f : s i ⟶ s i), ∃ c : k, f = c • 𝟙 _)
    (horth : ∀ i j, i ≠ j → ∀ f : s i ⟶ s j, f = 0)
    (hend' : ∀ i (f : s' i ⟶ s' i), ∃ c : k, f = c • 𝟙 _)
    (horth' : ∀ i j, i ≠ j → ∀ f : s' i ⟶ s' j, f = 0)
    (U : C) {A : ι → ι → Type*} [∀ j i, Fintype (A j i)]
    (inc : ∀ j i, A j i → (s i ⟶ U ⊗ s j)) (prj : ∀ j i, A j i → (U ⊗ s j ⟶ s i))
    (htot : ∀ j, ∑ i, ∑ a, prj j i a ≫ inc j i a = 𝟙 _)
    {B : ι → ι → Type*} [∀ i j, Fintype (B i j)]
    (inc' : ∀ i j, B i j → (s' j ⟶ s' i ⊗ U)) (prj' : ∀ i j, B i j → (s' i ⊗ U ⟶ s' j))
    (htot' : ∀ i, ∑ j, ∑ b, prj' i j b ≫ inc' i j b = 𝟙 _) (i : ι) :
    ∑ j, ∑ a : A j i, (d j / d i) •
        (rotateIn (s i) (s' i) (s j) (s' j) U (prj j i a) ≫
          rotateOut (s i) (s' i) (s j) (s' j) U (inc j i a)) = 𝟙 (s' i ⊗ U) := by
  set P : s' i ⊗ U ⟶ s' i ⊗ U := ∑ j, ∑ a : A j i, (d j / d i) •
        (rotateIn (s i) (s' i) (s j) (s' j) U (prj j i a) ≫
          rotateOut (s i) (s' i) (s j) (s' j) U (inc j i a)) with hP
  have key : ∀ (j₀ : ι) (f : s' j₀ ⟶ s' i ⊗ U), f ≫ P = f := by
    intro j₀ f
    obtain ⟨f₀, rfl⟩ := (rotateOut (s i) (s' i) (s j₀) (s' j₀) U).surjective f
    choose lam hlam using fun a : A j₀ i => hend i (f₀ ≫ prj j₀ i a)
    have hf₀ : f₀ = ∑ a, lam a • inc j₀ i a := by
      calc f₀ = f₀ ≫ ∑ i', ∑ a, prj j₀ i' a ≫ inc j₀ i' a := by rw [htot, Category.comp_id]
        _ = ∑ i', ∑ a, (f₀ ≫ prj j₀ i' a) ≫ inc j₀ i' a := by
          simp [Preadditive.comp_sum]
        _ = ∑ a : A j₀ i, (f₀ ≫ prj j₀ i a) ≫ inc j₀ i a := by
          refine Finset.sum_eq_single i (fun i' _ hne => ?_) (fun h => absurd (Finset.mem_univ _) h)
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [horth i i' (Ne.symm hne) (f₀ ≫ prj j₀ i' a), Limits.zero_comp]
        _ = _ := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hlam a, Linear.smul_comp, Category.id_comp]
    calc rotateOut (s i) (s' i) (s j₀) (s' j₀) U f₀ ≫ P
        = ∑ j, ∑ a : A j i, (d j / d i) •
            ((rotateOut (s i) (s' i) (s j₀) (s' j₀) U f₀ ≫
              rotateIn (s i) (s' i) (s j) (s' j) U (prj j i a)) ≫
              rotateOut (s i) (s' i) (s j) (s' j) U (inc j i a)) := by
          simp [hP, Preadditive.comp_sum]
      _ = ∑ a : A j₀ i, (d j₀ / d i) •
            ((rotateOut (s i) (s' i) (s j₀) (s' j₀) U f₀ ≫
              rotateIn (s i) (s' i) (s j₀) (s' j₀) U (prj j₀ i a)) ≫
              rotateOut (s i) (s' i) (s j₀) (s' j₀) U (inc j₀ i a)) := by
          refine Finset.sum_eq_single j₀ (fun j _ hne => ?_) (fun h => absurd (Finset.mem_univ _) h)
          refine Finset.sum_eq_zero fun a _ => ?_
          rw [horth' j₀ j (Ne.symm hne) (_ ≫ _), Limits.zero_comp, smul_zero]
      _ = ∑ a : A j₀ i, lam a • rotateOut (s i) (s' i) (s j₀) (s' j₀) U (inc j₀ i a) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          obtain ⟨c, hc⟩ := hend' j₀ (rotateOut (s i) (s' i) (s j₀) (s' j₀) U f₀ ≫
              rotateIn (s i) (s' i) (s j₀) (s' j₀) U (prj j₀ i a))
          have hcd := rotate_scalar_mul_dim s s' hunit d hd f₀ (prj j₀ i a) (lam a) c (hlam a) hc
          rw [hc, Linear.smul_comp, Category.id_comp, smul_smul]
          congr 1
          have hi := hd0 i
          have hj := hd0 j₀
          field_simp
          linear_combination hcd
      _ = rotateOut (s i) (s' i) (s j₀) (s' j₀) U f₀ := by
          rw [← rotateOut_sum_smul, ← hf₀]
  calc P = (∑ j, ∑ b, prj' i j b ≫ inc' i j b) ≫ P := by rw [htot' i, Category.id_comp]
    _ = ∑ j, ∑ b, prj' i j b ≫ inc' i j b ≫ P := by
      simp [Preadditive.sum_comp]
    _ = ∑ j, ∑ b, prj' i j b ≫ inc' i j b := by
      simp only [key]
    _ = 𝟙 _ := htot' i

/-- The sliding ("Haar") lemma. Let `s` be a finite family of objects with two-sided duals
`s'`, with scalar endomorphisms and no morphisms between distinct members (and likewise for
`s'`), with invertible left dimensions `d i`, such that each `U ⊗ s j` is decomposed over `s`
and each `s' i ⊗ U` is a sum of copies of the `s' j`. Then for every family
`β W : V ⊗ W ⟶ V' ⊗ W` natural in `W`, the sum over the family of the partial traces of
`β (U ⊗ s j)`, weighted by the dimensions, is the weighted sum of the partial traces of the
`β (s i)`, tensored with `U`. -/
theorem sum_rightPartialTrace_natural (hunit : (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C) ≠ 0) (d : ι → k)
    (hd : ∀ i, leftTrace (s i) (s' i) (𝟙 _) = d i • 𝟙 _) (hd0 : ∀ i, d i ≠ 0)
    (hend : ∀ i (f : s i ⟶ s i), ∃ c : k, f = c • 𝟙 _)
    (horth : ∀ i j, i ≠ j → ∀ f : s i ⟶ s j, f = 0)
    (hend' : ∀ i (f : s' i ⟶ s' i), ∃ c : k, f = c • 𝟙 _)
    (horth' : ∀ i j, i ≠ j → ∀ f : s' i ⟶ s' j, f = 0)
    (U : C) {A : ι → ι → Type*} [∀ j i, Fintype (A j i)]
    (inc : ∀ j i, A j i → (s i ⟶ U ⊗ s j)) (prj : ∀ j i, A j i → (U ⊗ s j ⟶ s i))
    (htot : ∀ j, ∑ i, ∑ a, prj j i a ≫ inc j i a = 𝟙 _)
    {B : ι → ι → Type*} [∀ i j, Fintype (B i j)]
    (inc' : ∀ i j, B i j → (s' j ⟶ s' i ⊗ U)) (prj' : ∀ i j, B i j → (s' i ⊗ U ⟶ s' j))
    (htot' : ∀ i, ∑ j, ∑ b, prj' i j b ≫ inc' i j b = 𝟙 _)
    (V : C) {V' : C} (β : ∀ W : C, V ⊗ W ⟶ V' ⊗ W)
    (hβ : ∀ {W W' : C} (f : W ⟶ W'), V ◁ f ≫ β W' = β W ≫ V' ◁ f) :
    ∑ j, d j • rightPartialTrace (s j) (s' j)
        ((α_ V U (s j)).hom ≫ β (U ⊗ s j) ≫ (α_ V' U (s j)).inv) =
      (∑ i, d i • rightPartialTrace (s i) (s' i) (β (s i))) ▷ U := by
  -- the `X`-strand of `β (s i)` closed around an endomorphism of `s' i ⊗ U`
  let Φ : ∀ i, (s' i ⊗ U ⟶ s' i ⊗ U) →ₗ[k] (V ⊗ U ⟶ V' ⊗ U) := fun i =>
    { toFun := fun φ => 𝟙 _ ⊗≫ V ◁ η_ (s i) (s' i) ▷ U ⊗≫ β (s i) ▷ (s' i ⊗ U) ⊗≫
        (V' ⊗ s i) ◁ φ ⊗≫ V' ◁ ε_ (s' i) (s i) ▷ U ⊗≫ 𝟙 _
      map_add' := fun φ ψ => by simp [monoidalComp]
      map_smul' := fun c φ => by simp [monoidalComp] }
  have hΦone : ∀ i, Φ i (𝟙 _) = rightPartialTrace (s i) (s' i) (β (s i)) ▷ U := by
    intro i
    dsimp only [Φ, rightPartialTrace, LinearMap.coe_mk, AddHom.coe_mk]
    monoidal
  have h1 : ∀ j, rightPartialTrace (s j) (s' j)
      ((α_ V U (s j)).hom ≫ β (U ⊗ s j) ≫ (α_ V' U (s j)).inv) =
      ∑ i, ∑ a : A j i, Φ i (rotateIn (s i) (s' i) (s j) (s' j) U (prj j i a) ≫
        rotateOut (s i) (s' i) (s j) (s' j) U (inc j i a)) := by
    intro j
    have hβ' : β (U ⊗ s j) = ∑ i, ∑ a : A j i, V ◁ prj j i a ≫ β (s i) ≫ V' ◁ inc j i a := by
      calc β (U ⊗ s j) = V ◁ (∑ i, ∑ a : A j i, prj j i a ≫ inc j i a) ≫ β (U ⊗ s j) := by
            rw [htot j, MonoidalCategory.whiskerLeft_id, Category.id_comp]
        _ = ∑ i, ∑ a : A j i, V ◁ prj j i a ≫ V ◁ inc j i a ≫ β (U ⊗ s j) := by
            simp [whiskerLeft_sum, Preadditive.sum_comp]
        _ = _ := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
            rw [hβ]
    rw [hβ']
    simp only [Preadditive.comp_sum, Preadditive.sum_comp, rightPartialTrace_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    have h := rightPartialTrace_conj (X' := s' i) (Y' := s' j) (inc j i a) (prj j i a) (β (s i))
    simpa [Φ] using h
  have hcomp := sum_rotateIn_comp_rotateOut s s' hunit d hd hd0 hend horth hend' horth' U inc prj
    htot inc' prj' htot'
  calc ∑ j, d j • rightPartialTrace (s j) (s' j)
        ((α_ V U (s j)).hom ≫ β (U ⊗ s j) ≫ (α_ V' U (s j)).inv)
      = ∑ j, ∑ i, ∑ a : A j i, d j • Φ i (rotateIn (s i) (s' i) (s j) (s' j) U (prj j i a) ≫
          rotateOut (s i) (s' i) (s j) (s' j) U (inc j i a)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [h1 j, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.smul_sum]
    _ = ∑ i, ∑ j, ∑ a : A j i, d j • Φ i (rotateIn (s i) (s' i) (s j) (s' j) U (prj j i a) ≫
          rotateOut (s i) (s' i) (s j) (s' j) U (inc j i a)) := Finset.sum_comm
    _ = ∑ i, d i • Φ i (∑ j, ∑ a : A j i, (d j / d i) •
          (rotateIn (s i) (s' i) (s j) (s' j) U (prj j i a) ≫
            rotateOut (s i) (s' i) (s j) (s' j) U (inc j i a))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_smul, smul_smul, mul_div_cancel₀ _ (hd0 i)]
    _ = ∑ i, d i • rightPartialTrace (s i) (s' i) (β (s i)) ▷ U := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hcomp i, hΦone i]
    _ = _ := by
        simp [sum_whiskerRight]

section braided

variable [BraidedCategory C]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The partial trace over `Y` of the double braiding of `V` with `U ⊗ Y` is the loop coloured
`Y` around `V`, followed by the double braiding of `V` with `U`. -/
theorem rightPartialTrace_monodromy_tensor (Y Y' : C) [ExactPairing Y Y'] [ExactPairing Y' Y]
    (V U : C) :
    rightPartialTrace Y Y' ((α_ V U Y).hom ≫ monodromy V (U ⊗ Y) ≫ (α_ V U Y).inv) =
      encircle Y Y' V ▷ U ≫ monodromy V U := by
  have h1 : rightPartialTrace Y Y' ((α_ V U Y).hom ≫ monodromy V (U ⊗ Y) ≫ (α_ V U Y).inv) =
      (β_ V U).hom ≫ U ◁ encircle Y Y' V ≫ (β_ U V).hom := by
    rw [monodromy_tensor, rightPartialTrace_comp_left, rightPartialTrace_comp_right,
      rightPartialTrace_whiskerLeft]
    rfl
  rw [h1]
  simp [monodromy]

end braided

end haar

end Pivotal
