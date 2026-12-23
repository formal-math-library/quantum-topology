import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiltrationConvergence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiltrationExamples
import Canon.Lemmas.StatementNotions.WebsterWilliamson.LateTerms
import Mathlib.Order.Bounds.OrderIso

/-!
# The limit of the spectral sequence of a finite filtration

## Main results

* `WebsterWilliamson.SpectralObject.convergesTo_spectralSequence`,
  `WebsterWilliamson.SpectralObject.convergesTo_mapHomologicalFunctor`: the spectral sequence of a
  finite filtration converges to the cohomology of the whole object.
-/

open CategoryTheory Limits ComposableArrows Abelian Abelian.SpectralObject

namespace WebsterWilliamson.SpectralObject

/-- The limit of a spectral sequence may be replaced by isomorphic objects. -/
theorem _root_.WebsterWilliamson.ConvergesTo.of_iso {A : Type*} [Category* A] [Abelian A] {r₀ : ℤ}
    {E : CohomologicalSpectralSequence A r₀} {X Y : ℤ → A} (h : ConvergesTo E X)
    (e : ∀ n, Nonempty (X n ≅ Y n)) : ConvergesTo E Y := by
  intro n
  obtain ⟨F, hF, h₁, h₂, h⟩ := h n
  obtain ⟨e⟩ := e n
  let φ := Subobject.mapIsoToOrderIso e
  have hφ (i : ℤ) : φ (F i) = .mk ((F i).arrow ≫ e.hom) := by
    conv_lhs => rw [← Subobject.mk_arrow (F i)]
    exact Subobject.map_mk _ _
  have hr : Set.range (φ ∘ F) = φ '' Set.range F := Set.range_comp _ _
  refine ⟨φ ∘ F, φ.monotone.comp_antitone hF, ?_, ?_, fun p ↦ ?_⟩
  · rw [hr, ← φ.map_top]
    exact φ.isLUB_image'.2 h₁
  · rw [hr, ← φ.map_bot]
    exact φ.isGLB_image'.2 h₂
  · obtain ⟨s, hs, h, _, ⟨i⟩⟩ := h p
    exact ⟨s, hs, h, ‹_›, (nonempty_iso_cokernel_ofLE (B := Y n) ⟨ShortComplex.exact_cokernel _⟩
      (by simp) (hφ (p + 1)) (hφ p) _).map i.trans⟩

section Abelian

variable {A : Type*} [Category* A] [Abelian A] (X : SpectralObject A EInt) {a b : ℤ}
  (ha : ∀ m, ∀ i ≤ a, IsZero ((X.H m).obj (mk₁ (homOfLE (bot_le : ⊥ ≤ (i : EInt))))))
  (hb : ∀ m, ∀ i ≥ b, IsZero ((X.H m).obj (mk₁ (homOfLE (le_top : (i : EInt) ≤ ⊤)))))

include ha hb

/-- Only finitely many columns of the spectral sequence of a finite filtration are not zero. -/
theorem isZero_page_one (i : ℤ × ℤ) (hi : i.1 < -b ∨ -a ≤ i.1) :
    IsZero (((X.spectralSequence coreE₁).page 1).X i) := by
  refine X.isZero_spectralSequence_page_X_of_isZero_H' coreE₁ 1 le_rfl i ?_
  obtain hi | hi := hi
  · exact (X.exact₁ (homOfLE (coreE₁.le₁₂ i)) (homOfLE le_top) (homOfLE le_top) rfl _
      (coreE₁.deg i) (sub_add_cancel _ 1)).isZero_of_both_zeros ((hb _ _ (by lia)).eq_of_src _ _)
        ((hb _ _ (by lia)).eq_of_tgt _ _)
  · exact (X.exact₃ (homOfLE bot_le) (homOfLE (coreE₁.le₁₂ i)) (homOfLE bot_le) rfl
      (coreE₁.deg i) _ rfl).isZero_of_both_zeros ((ha _ _ (by lia)).eq_of_src _ _)
        ((ha _ _ (by lia)).eq_of_tgt _ _)

/-- **The spectral sequence of a finite filtration converges** to the cohomology of the whole
object. -/
theorem convergesTo_spectralSequence : ConvergesTo (X.spectralSequence coreE₁)
    fun n ↦ (X.H n).obj (mk₁ (homOfLE (bot_le : ⊥ ≤ (⊤ : EInt)))) := by
  refine Supplements.WebsterWilliamson.convergesTo_of_finite fun n ↦ ?_
  have hF : Antitone fun p : ℤ ↦ filtration X n (-p : ℤ) := fun p q h ↦
    filtration_mono X n (WithBotTop.coe_le_coe.2 (neg_le_neg h))
  have hs : 1 ≤ max 1 (b - a + 1) := le_max_left _ _
  refine ⟨_, hF, max 1 (b - a + 1), hs, ⟨-b, -a, filtration_eq_top X n (hb n _ (by lia)),
    filtration_eq_bot X n (ha n _ (by lia))⟩, fun p ↦ ⟨fun r hr i ↦ ?_, ?_⟩⟩
  · have hd := SpectralSequence.d_eq_zero (X.spectralSequence coreE₁) (p := -b) (m := b - a)
      (fun i hi ↦ isZero_page_one X ha hb i (by lia)) (hs.trans hr) (by lia)
    exact ⟨hd _ _, hd _ _⟩
  · obtain ⟨e⟩ := nonempty_page_iso_cokernel X ha hb hs (by lia) n p
    have h' {U V W : Subobject ((X.H n).obj (mk₁ (homOfLE (bot_le : ⊥ ≤ (⊤ : EInt)))))} (h : U = V)
        (hU : U ≤ W) (hV : V ≤ W) : Nonempty (cokernel (U.ofLE W hU) ≅ cokernel (V.ofLE W hV)) := by
      subst h
      exact ⟨Iso.refl _⟩
    exact (h' (by rw [neg_add']) _ _).map e.trans

end Abelian

section Triangulated

variable {C A : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Category* A] [Abelian A]
  (W : Triangulated.SpectralObject C EInt) (H : C ⥤ A) [H.IsHomological]

/-- **The spectral sequence of a finitely filtered object converges** to the values of the
homological functor on this object. -/
theorem convergesTo_mapHomologicalFunctor
    (hW : ∃ a b : ℤ, (∀ i ≤ a, IsZero (W.quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
      ∀ i ≥ b, IsZero (W.quotient (le_top : (i : EInt) ≤ ⊤))) :
    letI := Functor.ShiftSequence.tautological H ℤ
    ConvergesTo ((W.mapHomologicalFunctor H).spectralSequence coreE₁)
      fun n ↦ H.obj ((W.quotient (bot_le : ⊥ ≤ ⊤))⟦n⟧) := by
  obtain ⟨a, b, ha, hb⟩ := hW
  let := Functor.ShiftSequence.tautological H ℤ
  exact convergesTo_spectralSequence (W.mapHomologicalFunctor H)
    (fun m i hi ↦ (H.shift m).map_isZero (ha i hi)) fun m i hi ↦ (H.shift m).map_isZero (hb i hi)

/-- A new numbering of the steps does not change the limit. -/
theorem convergesTo_precomp {f : EInt → EInt} (hf : Monotone f) (h₁ : f ⊥ = ⊥) (h₂ : f ⊤ = ⊤)
    (hW : ∃ a b : ℤ, (∀ i ≤ a, IsZero (W.quotient (bot_le : ⊥ ≤ f i))) ∧
      ∀ i ≥ b, IsZero (W.quotient (le_top : f i ≤ ⊤))) :
    letI := Functor.ShiftSequence.tautological H ℤ
    ConvergesTo (((W.precomp hf.functor).mapHomologicalFunctor H).spectralSequence coreE₁)
      fun n ↦ H.obj ((W.quotient (bot_le : ⊥ ≤ ⊤))⟦n⟧) := by
  obtain ⟨a, b, ha, hb⟩ := hW
  have e {i j i' j' : EInt} (h : i ≤ j) (h' : i' ≤ j') (hi : f i = i') (hj : f j = j') :
      Nonempty ((W.precomp hf.functor).quotient h ≅ W.quotient h') := by
    subst hi hj
    exact nonempty_precomp_quotient_iso W hf h
  exact (convergesTo_mapHomologicalFunctor (W.precomp hf.functor) H ⟨a, b,
    fun i hi ↦ (ha i hi).of_iso (e bot_le bot_le h₁ rfl).some,
    fun i hi ↦ (hb i hi).of_iso (e le_top le_top rfl h₂).some⟩).of_iso fun n ↦
      (e bot_le bot_le h₁ h₂).map fun e ↦ H.mapIso ((shiftFunctor C n).mapIso e)

end Triangulated

end WebsterWilliamson.SpectralObject
