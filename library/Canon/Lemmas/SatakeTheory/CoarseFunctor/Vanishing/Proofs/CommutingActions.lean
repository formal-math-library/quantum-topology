import Canon.Lemmas.InfinityCat.Operators.TensorComm
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.BaseTensorAction
import Canon.Lemmas.SatakeTheory.Tori.Mates.LabelledIteration
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.SheafProducts
import Canon.Lemmas.SatakeTheory.Tori.Orbit.FurtherColour

/-!
# Colours of sheaves act in any order

The colours that sheaves on the spread prestacks give act in turn on a module with labels as their
exterior product does.  This is symmetric, so the order of the two colours does not matter.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `SatakeTheory.ModuleFibre.IsAction.of_colourDiagonal`: a colour restricted along a map of its labels
  acts as the colour at the images of these.
* `SatakeTheory.CoarseFunctor.areNaturallyEquivalent_of_isAction`: colours of sheaves commute.
-/

universe u w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat Limits
  AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  LanglandsStatement.HeckeActionOperad LanglandsTheory LanglandsSpectral SatakeTheory.ModuleFibre
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory

/-- A colour restricted along a map of its labels, acting on a module. -/
theorem ModuleFibre.colourDiagonal_comp_colourAction {n r s : ℕ} {p : Fin (n + 1) → Fin (r + 1)}
    (hp : Function.Surjective p) (e : Fin (r + 1) → Fin s) :
    ofPoints (Hom.points (colourDiagonal.{w} p hp)) id ≫ colourAction r e =
      colourAction n (e ∘ p) :=
  hom_moduleObject_ext rfl (fun (a : Fin 1) =>
    compAct_of_index (ofPoints (Hom.points (colourDiagonal p hp)) id) (colourAction r e) (a := a)
      (b := (0 : Fin 1)) rfl) rfl fun (a : Fin 1) a' _ _ => Subsingleton.elim a a'

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) {K : SSet.{u + 1}} {n r s : ℕ}

include hG hL hA

/-- **A colour restricted along a map of its labels** acts as the colour at the images of these. -/
theorem ModuleFibre.IsAction.of_colourDiagonal {p : Fin (n + 1) → Fin (r + 1)}
    (hp : Function.Surjective p) {e : Fin (r + 1) → Fin s}
    {c : K ⟶ (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (heckeObject n).points) : SSet)}
    {c' : K ⟶ (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (heckeObject r).points) :
      SSet)}
    (hc : Carries (automorphicFamily.proj k H X) (Hom.points (colourDiagonal p hp)) c c')
    {m a : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (moduleObject s)) :
      SSet)} (h : IsAction χ hχ e c' m a) : IsAction χ hχ (e ∘ p) c m a := by
  have := hA.1
  obtain ⟨g, hg⟩ := exists_isColoured hG hL hA c m
  obtain ⟨g', hg', h⟩ := h
  have hgg : Carries (globalAutomorphicFamily.proj χ hχ)
      (ofPoints (Hom.points (colourDiagonal p hp)) id) g g' :=
    hg.carries hG hL hA hg' hc (by rw [relabelModule_id]; exact .id m)
  exact ⟨g, hg, colourDiagonal_comp_colourAction hp e ▸ hgg.comp h⟩

namespace CoarseFunctor

/-- **Colours of sheaves act in any order**, at any labels. -/
theorem areNaturallyEquivalent_of_isAction {e : Fin (n + 1) → Fin s} {e' : Fin (r + 1) → Fin s}
    {V : K ⟶ (Prestack.QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1})}
    {V' : K ⟶ (Prestack.QCoh (spreadPrestack X BG (Labels.{u} r)) : SSet.{u + 1})}
    {m a a' b b' : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (moduleObject s)) : SSet)}
    (ha : IsAction χ hχ e (V ≫ fromSpreadSheaves X BG n ≫ fibreMap S hS.choose _) m a)
    (hb : IsAction χ hχ e' (V' ≫ fromSpreadSheaves X BG r ≫ fibreMap S hS.choose _) a b)
    (ha' : IsAction χ hχ e' (V' ≫ fromSpreadSheaves X BG r ≫ fibreMap S hS.choose _) m a')
    (hb' : IsAction χ hχ e (V ≫ fromSpreadSheaves X BG n ≫ fibreMap S hS.choose _) a' b') :
    AreNaturallyEquivalent b b' := by
  have := quasicategory_dgAlgebra k
  have hR := isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA
  -- the labels of both colours, in the two orders
  let p : Fin (n + r + 1 + 1) → Fin (r + n + 1 + 1) :=
    unionLabels r n ∘ Sum.swap ∘ (unionLabels n r).symm
  have hp : Function.Surjective p := (unionLabels r n).surjective.comp
    ((Equiv.sumComm _ _).surjective.comp (unionLabels n r).symm.surjective)
  have hpl (i : Fin (n + 1)) : p (leftLabel n r i) = rightLabel r n i :=
    congrArg (unionLabels r n ∘ Sum.swap) ((unionLabels n r).symm_apply_apply (.inl i))
  have hpr (i : Fin (r + 1)) : p (rightLabel n r i) = leftLabel r n i :=
    congrArg (unionLabels r n ∘ Sum.swap) ((unionLabels n r).symm_apply_apply (.inr i))
  obtain ⟨f, hfl, hfr⟩ : ∃ f : Fin (r + n + 1 + 1) → Fin s,
      f ∘ leftLabel r n = e' ∧ f ∘ rightLabel r n = e :=
    ⟨Sum.elim e' e ∘ (unionLabels r n).symm, funext fun i => congrArg (Sum.elim e' e)
      ((unionLabels r n).symm_apply_apply (.inl i)), funext fun i => congrArg (Sum.elim e' e)
        ((unionLabels r n).symm_apply_apply (.inr i))⟩
  have hfl' : (f ∘ p) ∘ leftLabel n r = e := by
    rw [← hfr]
    exact funext fun i => congrArg f (hpl i)
  have hfr' : (f ∘ p) ∘ rightLabel n r = e' := by
    rw [← hfl]
    exact funext fun i => congrArg f (hpr i)
  -- the exterior products
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct (Prestack.qcohMonoidal
    (isCoCartesianFamily_moduleFamilyProj k) (spreadPrestack X BG (Labels.{u} (n + r + 1))))
  let P := V ≫ Prestack.underlyingPullback (spreadDiagonal X BG fun i : Labels.{u} n =>
    (ULift.up (leftLabel n r i.down) : Labels.{u} (n + r + 1)))
  let P' := V' ≫ Prestack.underlyingPullback (spreadDiagonal X BG fun i : Labels.{u} r =>
    (ULift.up (rightLabel n r i.down) : Labels.{u} (n + r + 1)))
  let φ : Labels.{u} (n + r + 1) → Labels.{u} (r + n + 1) := fun i => ULift.up (p i.down)
  have hN := isTensorOfSheaves_pullback (𝟙 _) hT P P'
  have hN' := isTensorOfSheaves_pullback (spreadDiagonal X BG φ) hT P' P
  have comp {a b c : ℕ} {M : K ⟶ (Prestack.QCoh (spreadPrestack X BG (Labels.{u} a)) : SSet)}
      (φ : Labels.{u} a → Labels.{u} b) (ψ : Labels.{u} b → Labels.{u} c) :
      (M ≫ Prestack.underlyingPullback (spreadDiagonal X BG φ)) ≫
        Prestack.underlyingPullback (spreadDiagonal X BG ψ) =
          M ≫ Prestack.underlyingPullback (spreadDiagonal X BG (ψ ∘ φ)) := by
    rw [Category.assoc, ← Prestack.underlyingPullback_comp, ← spreadDiagonal_comp]
  rw [comp, comp] at hN'
  rw [Prestack.underlyingPullback_id, Category.comp_id, Category.comp_id, Category.comp_id] at hN
  obtain ⟨d, hd₁, hd₂, hd₃⟩ := exists_exteriorColours hN
  have hφl : (φ ∘ fun i : Labels.{u} n => (ULift.up (leftLabel n r i.down) : Labels.{u} _)) =
      fun i => ULift.up (rightLabel r n i.down) := funext fun i => congrArg ULift.up (hpl i.down)
  have hφr : (φ ∘ fun i : Labels.{u} r => (ULift.up (rightLabel n r i.down) : Labels.{u} _)) =
      fun i => ULift.up (leftLabel r n i.down) := funext fun i => congrArg ULift.up (hpr i.down)
  rw [hφl, hφr] at hN'
  obtain ⟨d', hd₁', hd₂', hd₃'⟩ := exists_exteriorColours hN'
  have hd := carries_spreadDiagonal (f := Hom.points (colourDiagonal p hp)) rfl (φ := φ)
    (fun _ => rfl) (areNaturallyEquivalent_refl ((lift P' P ≫ T) ≫
      Prestack.underlyingPullback (spreadDiagonal X BG φ)))
  have := hA.1
  have : Quasicategory (fibre (globalAutomorphicFamily.proj χ hχ)
    (nerveEquiv.symm (moduleObject.{u + 1} s)) : SSet.{u + 1}) := quasicategory_fibre _ _
  have src {l : ℕ} {Q : FactorisationOperad.{u + 1}} {g : Q ⟶ (heckeObject l).points}
      {M : K ⟶ (Prestack.QCoh (spreadPrestack X BG (Labels.{u} l)) : SSet.{u + 1})} {w}
      (h : Carries (representationFamily.proj X BG) g w (M ≫ fromSpreadSheaves X BG l)) :
      Carries (automorphicFamily.proj k H X) g (w ≫ fibreMap S hS.choose _)
        (M ≫ fromSpreadSheaves X BG l ≫ fibreMap S hS.choose _) :=
    (congrArg (Carries _ g _) (Category.assoc _ _ _)).mp (carries_source hS hR h)
  -- the convolution acts at once, in both orders
  obtain ⟨a'', h⟩ := exists_isAction hG hL hA f (((lift P' P ≫ T) ≫ Prestack.underlyingPullback
    (spreadDiagonal X BG φ)) ≫ fromSpreadSheaves X BG _ ≫ fibreMap S hS.choose _) m
  have h' := (h.of_colourDiagonal hG hL hA hp (carries_source hS hR hd)).of_areNaturallyEquivalent
    hA hR.1 (((Operators.areNaturallyEquivalent_tensor_comm hT P' P).comp_right _).comp_right _)
      (areNaturallyEquivalent_refl _) (areNaturallyEquivalent_refl _)
  exact (IsAction.iterate_at hG hL hA (src hd₁) (src hd₂) (src hd₃) (hfl' ▸ ha) (hfr' ▸ hb)
    h').symm.trans (IsAction.iterate_at hG hL hA (src hd₁') (src hd₂') (src hd₃') (hfl ▸ ha')
      (hfr ▸ hb') h)

end CoarseFunctor

end SatakeTheory
