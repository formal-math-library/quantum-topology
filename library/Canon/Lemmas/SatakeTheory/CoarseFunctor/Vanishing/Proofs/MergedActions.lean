import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CommutingActions
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.HeckeColours

/-!
# Two colours acting in turn at labels that meet

Let Hecke colours over two powers of the curve act on a module with labels, one after the other, at
labels which may meet.  This is the action of one colour: the tensor product of their pullbacks
along the maps of labels.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main definitions and results

* `SatakeTheory.ModuleFibre.elimLabels`: two maps of labels on the union of the labels.
* `SatakeTheory.ModuleFibre.IsAction.diagonal_at`: a colour restricted to a diagonal.
* `SatakeTheory.ModuleFibre.IsAction.merge`: two colours that act in turn.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsStatement.HeckeActionOperad
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.ModuleFibre

section Labels

variable {n r s : ℕ} (φ : Fin (n + 1) → Fin s) (ψ : Fin (r + 1) → Fin s)

/-- Two maps of labels on the union of the labels. -/
def elimLabels : Fin (n + r + 1 + 1) → Fin s :=
  Sum.elim φ ψ ∘ (unionLabels n r).symm

theorem elimLabels_comp_leftLabel : elimLabels φ ψ ∘ leftLabel n r = φ :=
  funext fun i => congrArg (Sum.elim φ ψ) ((unionLabels n r).symm_apply_apply (.inl i))

theorem elimLabels_comp_rightLabel : elimLabels φ ψ ∘ rightLabel n r = ψ :=
  funext fun i => congrArg (Sum.elim φ ψ) ((unionLabels n r).symm_apply_apply (.inr i))

end Labels

section Colours

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {n r t : ℕ} {K : SSet.{u + 1}}

/-- **Two colours and the tensor product of their pullbacks** along maps of labels. -/
theorem exists_mergedColours {φ : Fin (n + 1) → Fin (t + 1)} {ψ : Fin (r + 1) → Fin (t + 1)}
    (hq : Function.Surjective (elimLabels φ ψ))
    {V : K ⟶ (Prestack.QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1})}
    {V' : K ⟶ (Prestack.QCoh (spreadPrestack X W (Labels.{u} r)) : SSet.{u + 1})}
    {N : K ⟶ (Prestack.QCoh (spreadPrestack X W (Labels.{u} t)) : SSet.{u + 1})}
    (h : IsTensorOfSheaves ![V ≫ Prestack.underlyingPullback (spreadDiagonal X W
        fun i : Labels.{u} n => (ULift.up (φ i.down) : Labels.{u} t)),
      V' ≫ Prestack.underlyingPullback (spreadDiagonal X W
        fun i : Labels.{u} r => (ULift.up (ψ i.down) : Labels.{u} t))] N) :
    ∃ d : K ⟶ (fibre (representationFamily.proj X W) (nerveEquiv.symm (pairObject n r).points) :
        SSet.{u + 1}),
      Carries (representationFamily.proj X W) (LanglandsTheory.keepFirst n r) d
        (V ≫ fromSpreadSheaves X W n) ∧
      Carries (representationFamily.proj X W)
        (HeckeActionOperad.Hom.points (actFirstMap n r)) d (V' ≫ fromSpreadSheaves X W r) ∧
      Carries (representationFamily.proj X W)
        (HeckeActionOperad.Hom.points (convolveMap n r) ≫ HeckeActionOperad.Hom.points
          (colourDiagonal (elimLabels φ ψ) hq)) d (N ≫ fromSpreadSheaves X W t) := by
  let Y : FactorisationOperad.{u + 1} := (pairObject n r).points
  obtain ⟨d, hd⟩ := exists_heckeColours (X := X) (W := W) (Y := Y)
    (J := fun i => Labels.{u} (Y.colour i).size) (fun (i : Fin 2) _ _ => by
      match i with
      | 0 => trivial
      | 1 => trivial) (fun (i : Fin 2) => by
      match i with
      | 0 => rfl
      | 1 => rfl) (fun i => Equiv.ulift.symm)
    (Fin.cases (motive := fun i : Fin 2 => K ⟶ (Prestack.QCoh (spreadPrestack X W
      (Labels.{u} (Y.colour i).size)) : SSet.{u + 1})) V fun _ => V')
  have hid {m : ℕ} (V : K ⟶ (Prestack.QCoh (spreadPrestack X W (Labels.{u} m)) : SSet.{u + 1})) :
      V ≫ Prestack.underlyingPullback (spreadDiagonal X W id) = V :=
    (congrArg (V ≫ ·) ((congrArg _ (spreadDiagonal_id X W)).trans
      (Prestack.underlyingPullback_id _))).trans (Category.comp_id _)
  refine ⟨d, hd (f := LanglandsTheory.keepFirst n r) (φ := Fin.cases (motive := fun i : Fin 2 =>
      Labels.{u} (Y.colour i).size → Labels.{u} n) id fun _ _ => ULift.up 0)
      (fun (i : Fin 2) h j => ?_) (Subsingleton.strictMono fun _ : Fin 1 => (0 : Fin 2))
      (fun (i : Fin 2) => ?_)
      (isTensorOfSheaves_one ((hid V).symm ▸ areNaturallyEquivalent_refl _)),
    hd (f := HeckeActionOperad.Hom.points (actFirstMap n r)) (φ := Fin.cases (motive := fun i :
      Fin 2 => Labels.{u} (Y.colour i).size → Labels.{u} r) (fun _ => ULift.up 0) fun _ => id)
      (fun (i : Fin 2) h j => ?_) (Subsingleton.strictMono fun _ : Fin 1 => (1 : Fin 2))
      (fun (i : Fin 2) => ?_)
      (isTensorOfSheaves_one ((hid V').symm ▸ areNaturallyEquivalent_refl _)),
    hd (f := HeckeActionOperad.Hom.points (convolveMap n r) ≫ HeckeActionOperad.Hom.points
        (colourDiagonal (elimLabels φ ψ) hq))
      (φ := Fin.cases (motive := fun i : Fin 2 => Labels.{u} (Y.colour i).size → Labels.{u} t)
        (fun i => ULift.up (φ i.down)) fun _ i => ULift.up (ψ i.down))
      (fun (i : Fin 2) h j => ?_) (i₀ := id) strictMono_id
      (fun a => ⟨fun _ => ⟨a, rfl⟩, fun _ => rfl⟩) ?_⟩
  · match i, h with
    | 0, _ => rfl
  · match i with
    | 0 => exact ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
    | 1 => exact ⟨(nomatch ·), fun ⟨_, h⟩ => nomatch h⟩
  · match i, h with
    | 1, _ => rfl
  · match i with
    | 0 => exact ⟨(nomatch ·), fun ⟨_, h⟩ => nomatch h⟩
    | 1 => exact ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  · match i with
    | 0 => exact congrArg ULift.up (congrFun (elimLabels_comp_leftLabel φ ψ) _)
    | 1 => exact congrArg ULift.up (congrFun (elimLabels_comp_rightLabel φ ψ) _)
  · refine (congrArg (fun F => IsTensorOfSheaves F N) (funext fun (i : Fin 2) => ?_)).mp h
    match i with
    | 0 => rfl
    | 1 => rfl

end Colours

variable {n r s t : ℕ} {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) {K : SSet.{u + 1}}

include hG hL hA in
/-- **A colour restricted to a diagonal** acts at some labels as the colour does at the composites
with the map of labels. -/
theorem IsAction.diagonal_at {q : Fin (n + 1) → Fin (r + 1)} (hq : Function.Surjective q)
    {e : Fin (r + 1) → Fin s}
    {c : K ⟶ (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (heckeObject n).points) :
      SSet)}
    {c' : K ⟶ (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (heckeObject r).points) :
      SSet)} (hc : Carries (automorphicFamily.proj k H X) (Hom.points (colourDiagonal q hq)) c c')
    {m a : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (moduleObject s)) :
      SSet)} (h : IsAction χ hχ (e ∘ q) c m a) : IsAction χ hχ e c' m a := by
  have := hA.1
  have := (isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA).1
  obtain ⟨g, hg, h⟩ := h
  obtain ⟨g', hg'⟩ := exists_isColoured hG hL hA c' m
  refine ⟨g', hg', ?_⟩
  have hgg : Carries (globalAutomorphicFamily.proj χ hχ)
      (ofPoints (Hom.points (colourDiagonal q hq)) id) g g' :=
    hg.carries hG hL hA (l := id) hg' hc (by rw [relabelModule_id]; exact .id m)
  refine hgg.right_of_comp hA ?_
  rw [colourDiagonal_comp_colourAction]
  exact h

variable {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)

include hG hL hA in
/-- **Two colours that act in turn** on a module, at labels which may meet, act as one colour: the
tensor product of their pullbacks along the maps of labels. -/
theorem IsAction.merge {e : Fin (t + 1) → Fin s} {φ : Fin (n + 1) → Fin (t + 1)}
    {ψ : Fin (r + 1) → Fin (t + 1)} (hq : Function.Surjective (elimLabels φ ψ))
    {V : K ⟶ (Prestack.QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1})}
    {V' : K ⟶ (Prestack.QCoh (spreadPrestack X BG (Labels.{u} r)) : SSet.{u + 1})}
    {N : K ⟶ (Prestack.QCoh (spreadPrestack X BG (Labels.{u} t)) : SSet.{u + 1})}
    (h : IsTensorOfSheaves ![V ≫ Prestack.underlyingPullback (spreadDiagonal X BG
        fun i : Labels.{u} n => (ULift.up (φ i.down) : Labels.{u} t)),
      V' ≫ Prestack.underlyingPullback (spreadDiagonal X BG
        fun i : Labels.{u} r => (ULift.up (ψ i.down) : Labels.{u} t))] N)
    {m a a' : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (moduleObject s)) :
      SSet)}
    (h₁ : IsAction χ hχ (e ∘ φ) (V ≫ fromSpreadSheaves X BG n ≫ fibreMap S hS.choose _) m a)
    (h₂ : IsAction χ hχ (e ∘ ψ) (V' ≫ fromSpreadSheaves X BG r ≫ fibreMap S hS.choose _) a a') :
    IsAction χ hχ e (N ≫ fromSpreadSheaves X BG t ≫ fibreMap S hS.choose _) m a' := by
  have hR := isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA
  obtain ⟨d, hd₁, hd₂, hd₃⟩ := exists_mergedColours hq h
  have hd₁ := carries_source hS hR hd₁
  have hd₂ := carries_source hS hR hd₂
  have hd₃ := carries_source hS hR hd₃
  obtain ⟨c, hc⟩ := exists_carries hR (Hom.points (convolveMap n r)) (d ≫ fibreMap S hS.choose _)
  have hc' := hc.right_of_comp hR hd₃
  obtain ⟨b, hb⟩ := exists_isAction hG hL hA (e ∘ elimLabels φ ψ) c m
  have e₁ : (e ∘ elimLabels φ ψ) ∘ leftLabel n r = e ∘ φ :=
    congrArg (e ∘ ·) (elimLabels_comp_leftLabel φ ψ)
  have e₂ : (e ∘ elimLabels φ ψ) ∘ rightLabel n r = e ∘ ψ :=
    congrArg (e ∘ ·) (elimLabels_comp_rightLabel φ ψ)
  exact (hb.diagonal_at hG hL hA hq hc').of_areNaturallyEquivalent hA hR.1
    (areNaturallyEquivalent_refl _) (areNaturallyEquivalent_refl _)
    (IsAction.iterate_at hG hL hA hd₁ hd₂ hc (e₁.symm ▸ h₁) (e₂.symm ▸ h₂) hb)

end SatakeTheory.ModuleFibre

end
