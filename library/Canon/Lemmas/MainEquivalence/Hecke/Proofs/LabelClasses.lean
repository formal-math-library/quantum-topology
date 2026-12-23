import Canon.Lemmas.MainEquivalence.Hecke.ChainTransfer
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.NearParts

/-!
# Classes of chains at their labels

A chain over an operation without order has a class at one of its labels.  Parts of the operation
that contain all the steps near the label have the same class.  So when the labels of a step are
identified along a map and those that are left are disjoint, the class at a label is that of the
one step there.

## Main definitions

* `SatakeTheory.MainEquivalence.HasLabelClass`: the class of a chain at one of its labels.

## Main results

* `SatakeTheory.MainEquivalence.hasLabelClass_iff_of_isMapOver`: parts have the classes of the whole.
* `SatakeTheory.MainEquivalence.hasLabelClass_step`: the steps at disjoint labels.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral SSet
  InfinityCat LanglandsTheory LanglandsTheory.Hecke
open LanglandsStatement.FactorisationOperation (colour identity labelMap Label)
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.LocalHecke SatakeTheory.HeckeKernel

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- A chain over an operation *has the class* `c` at a label, whose value is a given point over the
algebra of the chain. -/
def HasLabelClass {ρ : FactorisationOperation.{u + 1}} (a : (localFibre hL ρ).obj) (i : Label ρ)
    {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X} (c : PointClass (hopfGroup k H) x) : Prop :=
  ∃ (h : (colour a.1.chain.operation).isHecke = true) (e : a.1.chain.algebra = R),
    testHom (eqToHom e) ≫ LocalHecke.labelPoint hL i a = x ∧ HasDiscClass a.1.chain h (eqToHom e) c

variable {hL} {ρ σ : FactorisationOperation.{u + 1}} {o : ρ ⟶ σ}

/-- **Parts near their labels have the classes of the whole.** -/
theorem hasLabelClass_iff_of_isMapOver (ho : IsNearPart o) (hσ : (colour σ).isHecke = true)
    {a : (localFibre hL ρ).obj} {b : (localFibre hL σ).obj} {m : a.1 ⟶ b.1}
    (hm : IsMapOver (RootedChainPoint.toBase k H X) o m) (i : Label σ) {R : CommAlgCat.{u} k}
    {x : testScheme R ⟶ X} {c : PointClass (hopfGroup k H) x} :
    HasLabelClass hL a (labelMap o i) c ↔ HasLabelClass hL b i c := by
  have hi := labelPoint_of_isMapOver hL hm i
  obtain ⟨ha, hb, h, hm⟩ := hm
  have hB : (colour b.1.chain.operation).isHecke = true := isHecke_of_eq hb hσ
  have hA : (colour a.1.chain.operation).isHecke = true := isHecke_of_eq ha ho.isParallel.isHecke
  have hf : ChainPoint.Hom.operation (RootedChainPoint.Hom.chain m) =
    eqToHom ha ≫ o ≫ eqToHom hb.symm := congrArg Prod.fst hm
  have hf' : ChainPoint.Hom.map (RootedChainPoint.Hom.chain m) = eqToHom h := congrArg Prod.snd hm
  have ho' := ho.of_eq ha hb.symm
  rw [← hf] at ho'
  rw [hf'] at hi
  have hx {e : b.1.chain.algebra = R} : testHom (eqToHom (h.trans e)) ≫
      LocalHecke.labelPoint hL (labelMap o i) a = testHom (eqToHom e) ≫ LocalHecke.labelPoint hL i b := by
    refine Eq.trans ?_ (congrArg (testHom (eqToHom e) ≫ ·) hi)
    refine (congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _)
    exact (congrArg testHom (eqToHom_trans h e).symm).trans (PuncturedDiscData.testHom_comp _ _)
  have key {e : b.1.chain.algebra = R}
      (hx : testHom (eqToHom e) ≫ LocalHecke.labelPoint hL i b = x) :
      HasDiscClass a.1.chain hA (eqToHom (h.trans e)) c ↔
        HasDiscClass b.1.chain hB (eqToHom e) c :=
    hasDiscClass_iff_of_hom (RootedChainPoint.Hom.chain m) hA hB ho'.isParallel.not_precedes
      ho'.mem_range (fun a ha i => ho'.mem_inputsBelow a ha i)
      ((congrArg (· ≫ _) hf').trans (eqToHom_trans _ _)) ⟨_, hx⟩
  refine ⟨fun ⟨_, e, hx', hc⟩ => ?_, fun ⟨_, e, hx', hc⟩ => ?_⟩
  · have e' : b.1.chain.algebra = R := h.symm.trans e
    exact ⟨hB, e', hx.symm.trans hx', (key (hx.symm.trans hx')).1 hc⟩
  · exact ⟨hA, h.trans e, hx.trans hx', (key hx').2 hc⟩

variable {n r : ℕ} {q : Fin (n + 1) → Fin (r + 1)} {hq : Function.Surjective q}

/-- **The step at a label has the class of the whole chain there.** -/
theorem hasLabelClass_step {d : (localFibre hL (identity (heckeColour.{u} n))).obj}
    {w : (localFibre hL (identifyApart.{u} hq)).obj} {m₀ : w.1 ⟶ d.1}
    (h₀ : IsMapOver (RootedChainPoint.toBase k H X) (identifyStep hq) m₀)
    {o : (localFibre hL (colourIdentity (.single ⟨r, ⊥, true⟩) (0 : Fin 1))).obj} {m₁ : w.1 ⟶ o.1}
    (h₁ : IsMapOver (RootedChainPoint.toBase k H X) (toOutputIdentity (0 : Fin 1)
      (identifyLabels q hq ≫ separateLabels r)) m₁)
    {x : (localFibre hL (apartSteps.{u} r)).obj} {m₂ : x.1 ⟶ o.1}
    (h₂ : IsMapOver (RootedChainPoint.toBase k H X)
      (toOutputIdentity (0 : Fin 1) (separateSteps r)) m₂)
    (i : Fin (n + 1)) {z : (localFibre hL (colourIdentity (steps (r + 1)) (q i))).obj}
    {m₃ : x.1 ⟶ z.1} (h₃ : IsMapOver (RootedChainPoint.toBase k H X) (toStep r (q i)) m₃)
    {w' : (localFibre hL (memberOperation.{u} r (q i))).obj} {m₄ : w'.1 ⟶ z.1}
    (h₄ : IsMapOver (RootedChainPoint.toBase k H X) (memberStep r (q i)) m₄)
    {a : (localFibre hL (identity (heckeColour.{u} 0))).obj} {m₅ : w'.1 ⟶ a.1}
    (h₅ : IsMapOver (RootedChainPoint.toBase k H X) (aloneStep r (q i)) m₅)
    {R : CommAlgCat.{u} k} {y : testScheme R ⟶ X} {c : PointClass (hopfGroup k H) y}
    (h : HasLabelClass hL d i c) : HasLabelClass hL a (0 : Fin 1) c := by
  have h' := (hasLabelClass_iff_of_isMapOver (.of_reachesSteps (isParallel_identifyApart hq)
    ((isUnaryMap_identifyApart hq).reachesSteps_toInputIdentity _)) rfl h₀ i).2 h
  have h' := (congrArg (fun l : Fin (r + 1) => HasLabelClass hL w l c)
    (labelMap_identifyStep hq i)).mp h'
  have h' := (hasLabelClass_iff_of_isMapOver
    (isNearPart_toOutputIdentity (isParallel_identifyApart hq)) rfl h₁ (q i)).1 h'
  have h' := (hasLabelClass_iff_of_isMapOver
    (isNearPart_toOutputIdentity (isParallel_apartSteps r)) rfl h₂ (q i)).2 h'
  have h' := (hasLabelClass_iff_of_isMapOver (isNearPart_toStep r (q i)) rfl h₃ (0 : Fin 1)).1
    ((labelMap_toStep.{u} r (q i) (0 : Fin 1)).symm ▸ h')
  have h' := (hasLabelClass_iff_of_isMapOver (.of_reachesSteps (isParallel_memberOperation r (q i))
    (reachesSteps_memberStep r (q i))) rfl h₄ (0 : Fin 1)).2 h'
  exact (hasLabelClass_iff_of_isMapOver (.of_reachesSteps (isParallel_memberOperation r (q i))
    (reachesSteps_aloneStep r (q i))) rfl h₅ (0 : Fin 1)).1 h'

end SatakeTheory.MainEquivalence

end
