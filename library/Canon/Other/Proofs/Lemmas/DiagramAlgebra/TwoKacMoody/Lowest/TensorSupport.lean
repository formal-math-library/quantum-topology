import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Injectivity.Support
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Mixing.Sum
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Subcategory
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Tensor.Basic
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Lowest.Comparison

/-!
# Weights in a tensor product of two lowest representations

A family of modules over cyclotomic quotients vanishes at a colour content if the idempotent of
that content acts on it by zero. Induction of colour `i` raises the contents by `i` and restriction
lowers them. So in the sum of the two actions on linear presheaves a sequence carries a presheaf
supported at the two empty contents only to the pairs of contents that it reaches.

## Main definitions

* `Canon.KLR.Cyclotomic.VanishesAt`: vanishing at a content.
* `Canon.KLR.Cyclotomic.PairVanishesAt`: vanishing at a pair of contents, for presheaves.

## Main statements

* `Canon.KLR.Cyclotomic.pairVanishesAt_pathObj`: a sequence that does not reach a pair of contents
  leaves nothing there.
-/

noncomputable section

open CategoryTheory Limits Opposite
open scoped ModuleCat.Algebra

namespace Canon.KLR

universe u v

open SizeAlgebra InductionPart SignedIndex

variable {I : Type u} [Fintype I] {D : CartanDatum I} {k : Type v} [Field k]
  {P : KLRParameters D k} {a a' : I → Polynomial k}

namespace Cyclotomic

open scoped Classical

/-- The idempotents of the content `μ` act on the family by zero. -/
def VanishesAt (μ : I →₀ ℕ) (M : Modules P a) : Prop :=
  ∀ (n : ℕ) (w : SizeWeight I n), w.1 = μ →
    ∀ m : M n, weightQuot (P := P) (a := a) w • m = 0

variable {μ : I →₀ ℕ} {M : Modules P a}

/-- A family that vanishes at every content is zero. -/
lemma subsingleton_of_vanishesAt (h : ∀ μ, VanishesAt μ M) (n : ℕ) : Subsingleton (M n) := by
  let := Fintype.ofFinite (SizeWeight I n)
  suffices h0 : ∀ m : M n, m = 0 from ⟨fun x y => (h0 x).trans (h0 y).symm⟩
  intro m
  rw [← one_smul (CyclotomicAlgebra P n a) m, ← sum_weightQuot, Finset.sum_smul]
  exact Finset.sum_eq_zero fun w _ => h w.1 n w rfl m

/-- If the identity is a sum of maps through families that vanish at a content, so does the
family. -/
lemma VanishesAt.of_id_eq_add {M₁ M₂ : Modules P a} (h₁ : VanishesAt μ M₁) (h₂ : VanishesAt μ M₂)
    {p₁ : M ⟶ M₁} {j₁ : M₁ ⟶ M} {p₂ : M ⟶ M₂} {j₂ : M₂ ⟶ M}
    (h : p₁ ≫ j₁ + p₂ ≫ j₂ = 𝟙 M) : VanishesAt μ M := by
  intro n w hw m
  have hm : m = (j₁ n).hom ((p₁ n).hom m) + (j₂ n).hom ((p₂ n).hom m) :=
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (congrFun h n)) m).symm
  rw [hm, smul_add, ← LinearMap.map_smul (j₁ n).hom, ← LinearMap.map_smul (j₂ n).hom, h₁ n w hw,
    h₂ n w hw, map_zero, map_zero, add_zero]

/-- A family on which the identity is zero vanishes at every content. -/
lemma vanishesAt_of_id_eq_zero (h : 𝟙 M = 0) : VanishesAt μ M := fun n w _ m => by
  have h0 : ∀ x : M n, x = 0 :=
    fun x => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (congrFun h n)) x
  rw [h0 m, smul_zero]

variable (i : I)

/-- Induction raises the contents by its colour. -/
theorem vanishesAt_induce (h : 0 < μ i → VanishesAt (μ - Finsupp.single i 1) M) :
    VanishesAt μ ((induce i).obj M) := by
  intro n w hw z
  cases n with
  | zero => exact Subsingleton.elim (α := induceObj i M 0) _ _
  | succ n =>
    have hlow : ∀ m : M n, lowerIdem (P := P) (a := a) i w • m = 0 := by
      intro m
      rw [lowerIdem, Finset.sum_smul]
      refine Finset.sum_eq_zero fun ν _ => ?_
      split_ifs with hν
      · have e : μ = ν.1 + Finsupp.single i 1 := by rw [← hw, ← hν]; rfl
        exact h (by simp [e]) n ν (by simp [e]) m
      · exact zero_smul _ _
    have key : ∀ r : induced (addStrandQuot P n a) (M n),
        weightQuot (P := P) (a := a) w • mulRight _ (lastColour n i) (commute_lastColour n i) r =
          0 := by
      intro r
      induction r using induced_induction with
      | zero => rw [map_zero, smul_zero]
      | pure u m =>
        rw [mulRight_tmul, smul_tmul, ← mul_assoc, (commute_cyclotomicMk_weightIdem _ u).eq,
          mul_assoc, ← addStrandQuot_lowerIdem_mul, (commute_lastColour n i _).eq, ← mul_assoc,
          tmul_mul, hlow, map_zero]
      | add s t hs ht => rw [map_add, smul_add, hs, ht, add_zero]
    refine Subtype.ext ?_
    have h1 := key z.1
    rwa [(mem_inducedPart _).1 z.2] at h1

/-- Restriction lowers the contents by its colour. -/
theorem vanishesAt_restrict (h : VanishesAt (μ + Finsupp.single i 1) M) :
    VanishesAt μ ((restrict i).obj M) := by
  intro n w hw z
  refine Subtype.ext ?_
  suffices key : ∀ y : M (n + 1), lastColour (P := P) (a := a) n i • y = y →
      addStrandQuot P n a (weightQuot w) • y = 0 from key z.1 z.2
  intro y hy
  conv_lhs => rw [← hy, smul_smul, addStrandQuot_mk, lastColour, ← map_mul,
    ← weightIdem_addWeight_mul_colour, map_mul, mul_smul, ← lastColour, hy]
  exact h (n + 1) (addWeight w i) (by rw [← hw]; rfl) y

section tensor

variable {Pr₁ : ObjectProperty (Modules P a)} {Pr₂ : ObjectProperty (Modules P a')}

/-- At every argument supported at the content `μ'` the value vanishes at `μ`. -/
def PairVanishesAt (μ μ' : I →₀ ℕ)
    (F : LinearPresheaf k Pr₂.FullSubcategory Pr₁.FullSubcategory) : Prop :=
  ∀ Y : Pr₂.FullSubcategory, (∀ ξ, ξ ≠ μ' → VanishesAt ξ Y.obj) →
    VanishesAt μ (F.obj.obj (op Y)).obj

variable [HasBinaryBiproducts Pr₁.FullSubcategory]
  {h₁ : ∀ s M, Pr₁ M → Pr₁ (((lowestAction P a).G s).obj M)}
  {h₂ : ∀ s M, Pr₂ M → Pr₂ (((lowestAction P a').G s).obj M)}

/-- A sum of two presheaves vanishes where both do. -/
lemma vanishesAt_biprod {F G : LinearPresheaf k Pr₂.FullSubcategory Pr₁.FullSubcategory}
    (Y : Pr₂.FullSubcategory) (hF : VanishesAt μ (F.obj.obj (op Y)).obj)
    (hG : VanishesAt μ (G.obj.obj (op Y)).obj) : VanishesAt μ ((F ⊞ G).obj.obj (op Y)).obj :=
  hF.of_id_eq_add hG (p₁ := ((biprod.fst : F ⊞ G ⟶ F).hom.app (op Y)).hom)
    (j₁ := ((biprod.inl : F ⟶ F ⊞ G).hom.app (op Y)).hom)
    (p₂ := ((biprod.snd : F ⊞ G ⟶ G).hom.app (op Y)).hom)
    (j₂ := ((biprod.inr : G ⟶ F ⊞ G).hom.app (op Y)).hom)
    (congrArg (fun f : F ⊞ G ⟶ F ⊞ G => (f.hom.app (op Y)).hom) biprod.total)

/-- In the sum of the two actions, a sequence that does not reach a pair of contents leaves
nothing there of a presheaf supported at the two empty contents. -/
theorem pairVanishesAt_pathObj
    (X : TwoKacMoody.Action.MixedCrossings
      (TwoKacMoody.Action.postAction Pr₂.FullSubcategory
        ((lowestAction P a).onSubcategory Pr₁ h₁))
      (TwoKacMoody.Action.preAction Pr₁.FullSubcategory
        ((lowestAction P a').onSubcategory Pr₂ h₂)))
    {F : LinearPresheaf k Pr₂.FullSubcategory Pr₁.FullSubcategory}
    (hF : ∀ μ μ', ¬(μ = 0 ∧ μ' = 0) → PairVanishesAt μ μ' F) (z : SignedSequence I)
    {μ μ' : I →₀ ℕ} (hz : ¬CategorifiedQuantumGroup.Reaches z μ μ') :
    PairVanishesAt μ μ' ((TwoKacMoody.Action.sum X).pathObj z F) := by
  refine CategorifiedQuantumGroup.vanishes_of_not_reaches (TwoKacMoody.Action.sum X)
    PairVanishesAt hF (fun i ν ν' G hpost hpre Y hY => vanishesAt_biprod Y ?_ ?_)
    (fun i ν ν' G hpost hpre Y hY => vanishesAt_biprod Y ?_ ?_) z μ μ' hz
  · exact vanishesAt_induce i fun hi => hpost hi Y hY
  · refine hpre ⟨(induce i).obj Y.obj, h₂ (pos i) _ Y.property⟩ fun ξ hξ =>
      vanishesAt_induce i fun hi => hY _ fun e => hξ ?_
    rw [← e, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hi)]
  · exact vanishesAt_restrict i (hpost Y hY)
  · rcases Nat.eq_zero_or_pos (ν' i) with hi | hi
    · have hzero : ∀ ξ, VanishesAt ξ ((restrict i).obj Y.obj) := fun ξ =>
        vanishesAt_restrict i (hY _ fun e => by simp [← e] at hi)
      let Y' : Pr₂.FullSubcategory := ⟨(restrict i).obj Y.obj, h₂ (neg i) _ Y.property⟩
      have hid : 𝟙 Y' = 0 := InducedCategory.hom_ext (funext fun n => by
        have : Subsingleton (Y'.obj n) := subsingleton_of_vanishesAt hzero n
        exact ModuleCat.hom_ext (LinearMap.ext fun x => Subsingleton.elim _ _))
      show VanishesAt ν (G.obj.obj (op Y')).obj
      refine vanishesAt_of_id_eq_zero ?_
      have e := congrArg (fun f => (G.obj.map (Quiver.Hom.op f)).hom) hid
      simp only [op_id, CategoryTheory.Functor.map_id, op_zero, Functor.map_zero] at e
      exact e
    · refine hpre hi ⟨(restrict i).obj Y.obj, h₂ (neg i) _ Y.property⟩ fun ξ hξ =>
        vanishesAt_restrict i (hY _ fun e => hξ ?_)
      rw [← e, add_tsub_cancel_right]

/-- A lower sequence leaves nothing on the layer of a presheaf supported at the two empty
contents. -/
theorem pairVanishesAt_of_isLower
    (X : TwoKacMoody.Action.MixedCrossings
      (TwoKacMoody.Action.postAction Pr₂.FullSubcategory
        ((lowestAction P a).onSubcategory Pr₁ h₁))
      (TwoKacMoody.Action.preAction Pr₁.FullSubcategory
        ((lowestAction P a').onSubcategory Pr₂ h₂)))
    {F : LinearPresheaf k Pr₂.FullSubcategory Pr₁.FullSubcategory}
    (hF : ∀ μ μ', ¬(μ = 0 ∧ μ' = 0) → PairVanishesAt μ μ' F) {z : SignedSequence I}
    {ν ν' : I →₀ ℕ} (hz : CategorifiedQuantumGroup.IsLower ν ν' z) :
    PairVanishesAt ν ν' ((TwoKacMoody.Action.sum X).pathObj z F) :=
  pairVanishesAt_pathObj X hF z hz.not_reaches

end tensor

end Cyclotomic

end Canon.KLR

end
