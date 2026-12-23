import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ConvolvedKernels
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.KernelClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.MergedActions

/-!
# Kernels of products of sheaves

Colours of sheaves on the prestacks spread over the powers of the curve act by their kernels.  If a
sheaf is the product of two sheaves that are pulled back along maps of labels, its kernel is the
homology of the product of their kernels, along the chains of two steps with given ends.  An
exterior product of representations is an example, since its class is a product over the labels.

## Main results

* `MainEquivalence.exists_joinedSheafColours`: colours of sheaves are joined to that of the product.
* `MainEquivalence.IsActionKernelClass.isPushedClass`: the kernel of a product.
* `MainEquivalence.IsActionKernelClass.isPushedClass_prod`: that of an exterior product.
-/

universe u

open CategoryTheory Simplicial SSet DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsStatement.HeckeActionOperad
  SatakeTheory SatakeTheory.MainEquivalence AlgebraicGeometry SatakeTheory.ModuleFibre
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (SheafClasses sheafClass pullbackClass)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace MainEquivalence

/-- The classes at all labels are those at the first and those at the later labels. -/
theorem prod_entryValue {k : Type u} [Field k] [CharZero k] {BG : Prestack k}
    (X : Over (Spec (CommRingCat.of k))) {n r : ℕ} (c : Fin (n + r + 1 + 1) → SheafClasses BG) :
    ∏ i, pullbackClass (Tori.entryValue X BG (⟨i⟩ : Labels.{u} (n + r + 1))) (c i) =
      pullbackClass (spreadDiagonal X BG fun i : Labels.{u} n =>
            (⟨leftLabel n r i.down⟩ : Labels.{u} (n + r + 1)))
          (∏ i, pullbackClass (Tori.entryValue X BG (⟨i⟩ : Labels.{u} n)) (c (leftLabel n r i))) *
        pullbackClass (spreadDiagonal X BG fun i : Labels.{u} r =>
            (⟨rightLabel n r i.down⟩ : Labels.{u} (n + r + 1)))
          (∏ i, pullbackClass (Tori.entryValue X BG (⟨i⟩ : Labels.{u} r))
            (c (rightLabel n r i))) := by
  refine ((unionLabels n r).prod_comp _).symm.trans ((Fintype.prod_sum_type _).trans
    (congrArg₂ (· * ·) ?_ ?_))
  all_goals
    refine Eq.trans (Finset.prod_congr rfl fun i _ => ?_) (map_prod _ _ _).symm
    rw [Prestack.pullbackClass_pullbackClass, Tori.spreadDiagonal_entryValue]
    rfl

section Colours

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hR : IsCoCartesianFibration (automorphicFamily.proj k H X)) {n r t : ℕ}
  {q : Fin (n + r + 1 + 1) → Fin (t + 1)} (hq : Function.Surjective q)
  {A : (Prestack.QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌}
  {A' : (Prestack.QCoh (spreadPrestack X BG (Labels.{u} r)) : SSet.{u + 1}) _⦋0⦌}
  {A'' : (Prestack.QCoh (spreadPrestack X BG (Labels.{u} t)) : SSet.{u + 1}) _⦋0⦌}

include hR in
/-- **Two colours of sheaves are joined to the colour of the product** of the sheaves, pulled back
along maps of labels. -/
theorem exists_joinedSheafColours
    (h : sheafClass A'' = pullbackClass (spreadDiagonal X BG fun i : Labels.{u} n =>
        (⟨q (leftLabel n r i.down)⟩ : Labels.{u} t)) (sheafClass A) *
      pullbackClass (spreadDiagonal X BG fun i : Labels.{u} r =>
        (⟨q (rightLabel n r i.down)⟩ : Labels.{u} t)) (sheafClass A')) :
    ∃ d : (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (pairObject n r).points) :
        SSet.{u + 1}) _⦋0⦌,
      Carries (K := Δ[0]) (automorphicFamily.proj k H X) (keepFirst n r) (SSet.const d)
        (SSet.const ((fibreMap S hS.choose _).app _ ((fromSpreadSheaves X BG n).app _ A))) ∧
      Carries (K := Δ[0]) (automorphicFamily.proj k H X) (Hom.points (actFirstMap n r))
        (SSet.const d)
        (SSet.const ((fibreMap S hS.choose _).app _ ((fromSpreadSheaves X BG r).app _ A'))) ∧
      Carries (K := Δ[0]) (automorphicFamily.proj k H X) (pairJoin q hq) (SSet.const d)
        (SSet.const ((fibreMap S hS.choose _).app _ ((fromSpreadSheaves X BG t).app _ A''))) := by
  obtain ⟨φ, ψ, rfl⟩ : ∃ φ ψ, q = elimLabels φ ψ := by
    refine ⟨q ∘ leftLabel n r, q ∘ rightLabel n r, funext fun x => ?_⟩
    obtain ⟨y, rfl⟩ := (unionLabels n r).surjective x
    refine Eq.trans ?_ (congrArg (Sum.elim _ _) ((unionLabels n r).symm_apply_apply y)).symm
    cases y <;> rfl
  have e₁ : (fun i : Labels.{u} n => (⟨φ i.down⟩ : Labels.{u} t)) =
      fun i => ⟨elimLabels φ ψ (leftLabel n r i.down)⟩ :=
    funext fun i => congrArg ULift.up (congrFun (elimLabels_comp_leftLabel φ ψ) i.down).symm
  have e₂ : (fun i : Labels.{u} r => (⟨ψ i.down⟩ : Labels.{u} t)) =
      fun i => ⟨elimLabels φ ψ (rightLabel n r i.down)⟩ :=
    funext fun i => congrArg ULift.up (congrFun (elimLabels_comp_rightLabel φ ψ) i.down).symm
  rw [← e₁, ← e₂, Prestack.pullbackClass_sheafClass, Prestack.pullbackClass_sheafClass] at h
  have h' := Tori.isTensorOfSheaves_const (K := Δ[0]) h
  rw [← SSet.const_comp, ← SSet.const_comp] at h'
  obtain ⟨d, h₁, h₂, h₃⟩ := exists_mergedColours (X := X) (W := BG) (K := Δ[0]) hq h'
  obtain ⟨d, rfl⟩ : ∃ d₀, d = SSet.const d₀ :=
    ⟨yonedaEquiv d, (yonedaEquiv.symm_apply_apply d).symm.trans (yonedaEquiv_symm_zero _)⟩
  have key {l : ℕ} {g : (pairObject n r).points ⟶ (heckeObject l).points}
      {M : (Prestack.QCoh (spreadPrestack X BG (Labels.{u} l)) : SSet.{u + 1}) _⦋0⦌}
      (h : Carries (K := Δ[0]) (representationFamily.proj X BG) g (SSet.const d)
        (SSet.const M ≫ fromSpreadSheaves X BG l)) :
      Carries (K := Δ[0]) (automorphicFamily.proj k H X) g
        (SSet.const ((fibreMap S hS.choose _).app _ d))
        (SSet.const ((fibreMap S hS.choose _).app _ ((fromSpreadSheaves X BG l).app _ M))) := by
    have e := (congrArg (· ≫ fibreMap S hS.choose _)
      (SSet.const_comp (X := Δ[0]) M (fromSpreadSheaves X BG l))).trans (SSet.const_comp _ _)
    exact (congrArg₂ (Carries (automorphicFamily.proj k H X) g) (SSet.const_comp _ _) e).mp
      (carries_source hS hR h)
  exact ⟨_, key h₁, key h₂, key h₃⟩

end Colours

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hH : HopfAlgebra.IsReductive k H) (hS : PreservesValuesAndColimits
    (representationFamily.proj X BG) (automorphicFamily.proj k H X) S) {n r t s : ℕ}

include hH hS

/-- **The kernel of a product of sheaves** with several labels is the homology of the product of
their kernels, along the chains of two steps with given ends. -/
theorem IsActionKernelClass.isPushedClass {q : Fin (n + r + 1 + 1) → Fin (t + 1)}
    (hq : Function.Surjective q) {e : Fin (t + 1) → Fin s}
    {a : SheafClasses (spreadPrestack X BG (Labels.{u} n))}
    {a' : SheafClasses (spreadPrestack X BG (Labels.{u} r))}
    {a'' : SheafClasses (spreadPrestack X BG (Labels.{u} t))}
    {f : SheafClasses (labelsActionFibre L (e ∘ q ∘ leftLabel n r)).deRham}
    {f' : SheafClasses (labelsActionFibre L (e ∘ q ∘ rightLabel n r)).deRham}
    {f'' : SheafClasses (labelsActionFibre L e).deRham}
    (h : IsActionKernelClass S hG (e ∘ q ∘ leftLabel n r) a f)
    (h' : IsActionKernelClass S hG (e ∘ q ∘ rightLabel n r) a' f')
    (h'' : IsActionKernelClass S hG e a'' f'')
    (ha : a'' = pullbackClass (spreadDiagonal X BG fun i : Labels.{u} n =>
        (⟨q (leftLabel n r i.down)⟩ : Labels.{u} t)) a *
      pullbackClass (spreadDiagonal X BG fun i : Labels.{u} r =>
        (⟨q (rightLabel n r i.down)⟩ : Labels.{u} t)) a') :
    IsPushedClass (deRhamMap (joinOfPair L q hq e))
      (pullbackClass (deRhamMap (firstOfPair L q hq e)) f *
        pullbackClass (deRhamMap (laterOfPair L q hq e)) f') f'' := by
  obtain ⟨A, c, rfl, hc, rfl⟩ := h
  obtain ⟨A', c', rfl, hc', rfl⟩ := h'
  obtain ⟨A'', c'', rfl, hc'', rfl⟩ := h''
  obtain ⟨d, h₁, h₂, h₃⟩ := exists_joinedSheafColours hS (isCoCartesianFibration_fullSubfamily
    (isCoCartesianFibration_localHeckeSheaves hH) (isPushforwardClosed_isHalfTwisted hH)) hq ha
  have key {l : ℕ} {g : (pairObject n r).points ⟶ (heckeObject l).points}
      {x y : (fibre (automorphicFamily.proj k H X) (ComposableArrows.mk₀ (heckeObject l).points) :
        SSet.{u + 1}) _⦋0⦌}
      (h : Carries (K := Δ[0]) (automorphicFamily.proj k H X) g (SSet.const d) (SSet.const y))
      (hx : x.1 = y.1) :
      Carries (K := Δ[0]) (automorphicFamily.proj k H X) g (SSet.const d) (SSet.const x) :=
    Subtype.ext hx ▸ h
  exact isPushedClass_chainSheaves hH hG q hq e (key h₁ hc) (key h₂ hc') (key h₃ hc'')

/-- **The kernel of an exterior product** is the homology of the product of those of its first and
of its later factors. -/
theorem IsActionKernelClass.isPushedClass_prod {e : Fin (n + r + 1 + 1) → Fin s}
    {c : Fin (n + r + 1 + 1) → SheafClasses BG}
    {f : SheafClasses (labelsActionFibre L (e ∘ leftLabel n r)).deRham}
    {f' : SheafClasses (labelsActionFibre L (e ∘ rightLabel n r)).deRham}
    {f'' : SheafClasses (labelsActionFibre L e).deRham}
    (h : IsActionKernelClass S hG (e ∘ leftLabel n r)
      (∏ i, pullbackClass (Tori.entryValue X BG ⟨i⟩) (c (leftLabel n r i))) f)
    (h' : IsActionKernelClass S hG (e ∘ rightLabel n r)
      (∏ i, pullbackClass (Tori.entryValue X BG ⟨i⟩) (c (rightLabel n r i))) f')
    (h'' : IsActionKernelClass S hG e (∏ i, pullbackClass (Tori.entryValue X BG ⟨i⟩) (c i)) f'') :
    IsPushedClass (deRhamMap (joinOfPair L id Function.surjective_id e))
      (pullbackClass (deRhamMap (firstOfPair L id Function.surjective_id e)) f *
        pullbackClass (deRhamMap (laterOfPair L id Function.surjective_id e)) f') f'' :=
  IsActionKernelClass.isPushedClass hH hS Function.surjective_id h h' h'' (prod_entryValue X c)

end MainEquivalence

end
