import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Exchange.ConvolvedValues
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Exchange.JoinedClasses
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Exchange.SeparatedValues

/-!
# The exchange of two steps on classes

Let the convolutions of a pair in both orders be compared by a map through a common join over two
labels.  Then this map fixes the convolution of classes of one degree at the steps of a sign
diagram, if the degree has the parity of the sign.

## Main results

* `SatakeTheory.SignDiagram.exchange`: the comparison fixes the convolution of the classes.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite ClassicalLanglands InfinityCat
  DerivedGeometry DerivedGeometry.Koszul LanglandsStatement LanglandsStatement.FactorisationOperad
  LanglandsTheory LanglandsSpectral
open LanglandsTheory.UnitAssociative (steps)
open SSet (Quasicategory)

namespace SatakeTheory.SignDiagram

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {d : ℤ}
  (D : SignDiagram k H X d) {W : SSet.{u + 1}} {ω : W ⟶ nerve FactorisationOperation.{u + 1}}
  {β : W ⟶ DGAlgebra k}
  {G : nerve (OperationTest (ReducedTest.operation (RootedChainPoint.toBase k H X))) ⟶ W}
  {hG : G ≫ ω = smallNerveMap (Comma.snd _ _)}
  [Quasicategory (correspondenceFamily ω β (moduleFamilyProj k))]
  (hα : G ≫ β = nerveMap (Comma.fst (ReducedTest.operation (RootedChainPoint.toBase k H X)) (𝟭 _)) ≫
    ReducedTest.algebras (RootedChainPoint.toBase k H X))
  {A J J' E : SheafHo ω β} {a : Fin 2 → (A ⟶ J)} {ρ : J ⟶ J'} {δ : J ⟶ E} {m : A ⟶ E} {s : A ⟶ A}
  {c : E ⟶ E}
  [∀ i, (indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift
    (SatakeTheory.join i) (a i)]
  [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift
    (separateLabels 1) ρ]
  [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift (mergeLabels 1) δ]
  [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift
    (convolveSteps 1) m]
  [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift swapSteps s]
  [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift (𝟙 (steps 1)) c]
  (hρ : a 0 ≫ ρ = a 1 ≫ ρ) (hm : a 0 ≫ δ = m) (hs : a 1 ≫ δ ≫ c = s ≫ m)

include hα hρ hm hs

/-- **The comparison fixes the convolution of the classes.** -/
theorem exchange {ξ : Fin 2 → ClassTuple k} {y : ClassTuple k} {n : ℤ}
    (hn : ∀ b q, ((ξ b).cls q).1 = n) (hd : Even (n + d)) (hξ : D.IsExchanging hG s ξ)
    (hy : D.ConvolvedValue hG 0 (𝟙 _) m ξ y)
    (h₁ : ∀ {η η' θ : ClassTuple k}, D.SeparatedValue hG ρ η θ → D.SeparatedValue hG ρ η' θ →
      η = η')
    (h₂ : ∀ {η η' θ : ClassTuple k}, (∀ q, (η.cls q).1 = n + n) → (∀ q, (η'.cls q).1 = n + n) →
      ReducedTest.Moves hG J D.restrictHom.two (D.onDisc.obj_two 0) (D.offPoint.obj_two 0) η θ →
      ReducedTest.Moves hG J D.restrictHom.two (D.onDisc.obj_two 0) (D.offPoint.obj_two 0) η' θ →
        η = η')
    (h₃ : ∀ {η : ClassTuple k}, IsClassAt hG J' (ReducedTest.mark D.obj_output) η →
      ReducedTest.Moves hG J' D.sign D.obj_output D.obj_output η (η.smul d.negOnePow)) :
    ArrowValue hG (𝟙 (steps 1)) c (0 : Fin 1) (ReducedTest.mark (D.obj_one 0)) (fun _ => y) y := by
  have h₀ {l : Fin 1 → Option (Fin 1)} (hl : l 0 = some 0) (b : Fin 1) : l b = some 0 ↔ b = 0 := by
    obtain rfl := Subsingleton.elim 0 b
    exact iff_of_true hl rfl
  -- the classes at the steps
  have hξ₀ (b : Fin 2) : IsClassAt hG A (ReducedTest.mark (D.atPoint.obj_step b)) (ξ b) := by
    obtain ⟨_, _, _, h⟩ := hξ b
    exact h.target
  choose ξ₁ hξ₁ using fun b => ReducedTest.exists_moves (hξ₀ b) (D.isMapOver_liftStep b)
    (D.onDisc.obj_step b)
  choose ξ₂ hξ₂ using fun b => ReducedTest.exists_moves (hξ₁ b).target
    (D.restrictHom.isMapOver_step b) (D.offPoint.obj_step b)
  have hn₁ b := (hξ₁ b).degree_iff.2 (hn b)
  have hn₂ b := (hξ₂ b).degree_iff.2 (hn₁ b)
  -- the values of the joins
  choose y₁ hy₁ using fun i => D.onDisc.exists_value (i := i) (a := a i) hα fun b => (hξ₁ b).target
  choose y₀ hy₀ using fun i => ReducedTest.exists_moves (hy₁ i).isClassAt D.evalHom.isMapOver_two
    (D.atPoint.obj_two 0)
  choose y₂ hy₂ using fun i => ReducedTest.exists_moves (hy₁ i).isClassAt
    D.restrictHom.isMapOver_two (D.offPoint.obj_two 0)
  have hv₀ i := (hy₁ i).map D.evalHom (fun b => (hξ₁ b).of_comp (.id (hξ₀ b)) (D.liftStep_eval b)
    (D.evalHom.isMapOver_step b)) (hy₀ i)
  have hv₂ i := (hy₁ i).map D.restrictHom hξ₂ (hy₂ i)
  -- they differ by the sign of the output
  choose z hz using fun i => D.exists_separatedValue (ρ := ρ) hα (hy₂ i).target
  have hz₁ := D.eq_of_separated hα hρ hv₂ hz hn₂
    (fun b => (D.isJoinedToId_turn b).moves hα (hξ₂ b).target) (h₃ (hz 0).isClassAt)
  have e₂ : y₂ 1 = (y₂ 0).smul d.negOnePow :=
    h₁ (hz 1) (hz₁ ▸ SpanValue.smul (hz 0) (h₀ rfl) d)
  have e₁ : y₁ 1 = (y₁ 0).smul d.negOnePow :=
    h₂ ((hy₁ 1).degree hn₁) ((hy₁ 0).degree hn₁) (hy₂ 1) (e₂ ▸ (hy₂ 0).smul d)
  have e₀ : y₀ 1 = (y₀ 0).smul d.negOnePow := (hy₀ 1).unique (e₁ ▸ (hy₀ 0).smul d)
  -- the labels together
  choose w hw using fun i => D.exists_mergedValue (δ := δ) hα (hy₀ i).target
  have hw₁ : w 1 = (w 0).smul d.negOnePow := by
    refine SpanValue.unique hα (fun _ _ => ?_) (hw 1) ?_
    · exact ReducedTest.keepsAlgebra_map D.isMapOver_mergedToTwo
    · exact e₀ ▸ SpanValue.smul (hw 0) (h₀ rfl) d
  have hy₃ : y = w 0 := by
    refine SpanValue.unique hα (fun b _ => ?_) hy (hm ▸ D.convolvedValue_of_value hα (hv₀ 0)
      (hw 0) hn ((Category.id_comp _).symm.trans (reorder_join_mergeLabels 0)) rfl rfl)
    exact ReducedTest.keepsAlgebra_map (ReducedTest.isHomLift_comp (D.isMapOver_convolvedToJoin 0)
      (D.atPoint.isMapOver_toStep 0 b))
  -- the comparison
  let g : partAt (convolveSteps 1) (0 : Fin 1) ⟶ partAt (swapSteps ≫ convolveSteps 1) (0 : Fin 1) :=
    ⟨reorder 1, 𝟙 _, by
      rw [Category.comp_id, ← Category.assoc]
      exact (congrArg (· ≫ convolveSteps 1) swapSteps_swapSteps).trans (Category.id_comp _), rfl⟩
  obtain ⟨x, hx⟩ := exists_arrowValue (hG := hG) (f := 𝟙 (steps 1)) (φ := c) (b := (0 : Fin 1))
    (g := ReducedTest.mark (D.obj_one 0)) (ξ := fun _ => w 1) hα fun b hb => by
      obtain rfl := Subsingleton.elim (α := Fin 1) 0 b
      exact (Category.comp_id (ReducedTest.mark (D.obj_one 0))).symm ▸ (hw 1).isClassAt
  have h₅ := (D.convolvedValue_of_value hα (hv₀ 1) (hw 1) hn joinSteps_swap_mergeLabels (g := g) rfl
    rfl)
  have : (indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift
      (swapSteps ≫ convolveSteps 1) (a 1 ≫ δ) := by
    rw [← joinSteps_swap_mergeLabels]
    exact inferInstanceAs (Functor.IsHomLift _ (SatakeTheory.join 1 ≫ mergeLabels 1) _)
  have h₆ := SpanValue.comp_right hα h₅ hx fun b _ => hn b
  have h₇ := D.convolvedValue_swap hα hξ hy hn rfl (g := g) rfl rfl
  have hx₁ : x = y.smul (n * n).negOnePow := by
    refine SpanValue.unique hα (fun b _ => ?_) h₆ ((Category.assoc (a 1) δ c).trans hs ▸ h₇)
    exact ReducedTest.keepsAlgebra_map (ReducedTest.isHomLift_comp (D.isMapOver_convolvedToJoin 1)
      (D.atPoint.isMapOver_toStep 1 b))
  have key := hx.smul (h₀ rfl) d
  rwa [hx₁, hw₁, ← hy₃, ClassTuple.smul_smul, ClassTuple.smul_smul, Int.units_mul_self,
    ClassTuple.smul_one, ← Int.negOnePow_add, Int.negOnePow_even _ (by
      simpa [Int.even_add, Int.even_mul, iff_comm] using hd), ClassTuple.smul_one] at key

end SatakeTheory.SignDiagram
