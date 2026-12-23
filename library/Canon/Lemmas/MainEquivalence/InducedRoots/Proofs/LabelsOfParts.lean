import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelProducts
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.IsomorphicColours
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LosingLabels
import Canon.Lemmas.MainEquivalence.Kernels.CompositeValues
import Canon.Lemmas.MainEquivalence.Reducible.BraidedDuals
import Canon.Lemmas.MainEquivalence.Reducible.RestrictedDuals
import Canon.Lemmas.MainEquivalence.Reducible.UniqueDuals

/-!
# Comparisons of labels from maps of the kernels of highest parts

Natural maps from the kernels of the duals of highest parts to those of graded representations give
comparisons of the colours of labels, for all functors with these dual values.

## Main result

* `MainEquivalence.exists_comparedLabels_of_parts`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory HopfAlgebra DerivedGeometry Opposite
  InfinityCat LanglandsStatement LanglandsSpectral LanglandsTheory SatakeTheory FDComod
  SatakeTheory.MainEquivalence SatakeTheory.Tori SatakeTheory.CoarseFunctor Functor.LaxMonoidal
  LanglandsStatement.HeckeActionOperad SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre
open ClassicalLanglands hiding schemePrestack
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (point isStableCategory_qcoh)
open LanglandsTheory.RanTuples (Labels)

namespace MainEquivalence

open SatakeTheory.MainEquivalence.ColourComparison LetterKernels LabelWord

attribute [local instance] Functor.monoidalOp

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂]
  [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {L R : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X φ))}
  {χ : RatioFamily.{u, u + 1} L₂} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L}
  {hχ' : IsDetRatio χ'} (hG : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))
  {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂] {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}}
  {R₁ : ColourReadings (InducedPair.exists_isHomLift (i := i) hG hM)
    (InducedPair.existsUnique_factor (i := i) hG hM) P₁}
  {R₂ : ColourReadings (InducedPair.exists_isHomLift (i := i) hG hM)
    (InducedPair.existsUnique_factor (i := i) hG hM) P₂}
  (hE : ∀ {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ), IsNodeBijective o →
    (pullImaged (hlift := InducedPair.exists_isHomLift (i := i) hG hM)
      (hfac := InducedPair.existsUnique_factor (i := i) hG hM)
        (ModuleOperation.toOperation.map o)).IsEquivalence)
  (hR₁ : R₁.IsRead) (hR₂ : R₂.IsRead) (hP : R₁.HasProducts) (hP₁ : SplitsColours P₁)
  (hP₂ : SplitsColours P₂) [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {B₁ B₂ : Prestack k}
  {K₁ : SheafColours P₁ (colourPullbacks hm) (labelledSpreads X B₁) (firstLabels X B₁)
    (secondLabels X B₁)}
  {K₂ : SheafColours P₂ (colourPullbacks hm) (labelledSpreads X B₂) (firstLabels X B₂)
    (secondLabels X B₂)}
  {𝒦₁ : sheafColours (spreadPrestack X B₁ (Labels.{u} 0)) ⥤
    StableHomotopy (isStableCategory_qcoh (labelsActionFibre L (id : Fin (0 + 1) → _)).deRham)}
  {𝒦₂ : sheafColours (spreadPrestack X B₂ (Labels.{u} 0)) ⥤
    StableHomotopy (isStableCategory_qcoh (labelsActionFibre L (id : Fin (0 + 1) → _)).deRham)}
  (l₁ : LetterKernels R₁ (K₁.colour ⟨0, Fin.elim0⟩) 𝒦₁ (kernelSheaves i hG hM 0))
  (l₂ : LetterKernels R₂ (K₂.colour ⟨0, Fin.elim0⟩) 𝒦₂ (kernelSheaves i hG hM 0))
  {v : ValueTensor 𝒦₁} {t : v.CrossTensor 𝒦₂}
  (ht : ∀ {A B A' B'} {c : SheafComparison R₁ R₂ K₁ K₂ A B} {c' : SheafComparison R₁ R₂ K₁ K₂ A' B'}
    {d}, ColourComparison.IsProduct c c' d →
    t.tensor (kernelMap (isKernelFunctor_kernelSheaves i hG hM 0) l₁ l₂ c)
      (kernelMap (isKernelFunctor_kernelSheaves i hG hM 0) l₁ l₂ c') =
        kernelMap (isKernelFunctor_kernelSheaves i hG hM 0) l₁ l₂ d)
  -- graded representations
  {A A' : Type u} [CommRing A] [HopfAlgebra k A] [CommRing A'] [HopfAlgebra k A']
  {ψ : A →ₐc[k] AddMonoidAlgebra k ℤ} {j : A →ₐc[k] A'} (D : HighestPart ψ j)
  -- dual values
  {S : FDComod.{u, u} k A' ⥤ sheafColours B₁} [S.Braided]
  {V₀ : (FDComod.{u, u} k A')ᵒᵖ ⥤ sheafColours B₁} [V₀.Monoidal] (hV₀ : DualPairing S V₀)
  {V₁ : (levelRepresentations ψ).FullSubcategoryᵒᵖ ⥤ sheafColours B₁} [V₁.Braided]
  (hV₁ : DualPairing (D.functor ⋙ S) V₁)
  {V₂ : (levelRepresentations ψ).FullSubcategoryᵒᵖ ⥤ sheafColours B₂} [V₂.Braided]
  {J : Discrete ℕ ⥤ sheafColours (point k)} [J.Monoidal]
  -- maps of kernels
  {κ : (ofBounded ψ ⋙ D.functor).op ⋙
    (V₀ ⋙ colourPullback (entryValue X B₁ (⟨0⟩ : Labels.{u} 0))) ⋙ 𝒦₁ ⟶
      factoredValues X (ofBounded ψ) (representationDegree ψ) V₂ J ⋙ 𝒦₂} {W : FDComod.{u, u} k H₁}
  (hκ : ∀ q, IsIso ((hoPull (deRhamMap (losesDegreeι L id W q.obj.1.as))).map (κ.app (op q))))
  {U : (levelRepresentations ψ).FullSubcategory} {m : ℕ}
  (hU : HasWeight (degreeCocharacter k A) m U.obj) {q₀ : (boundedRepresentations ψ).FullSubcategory}
  (i₀ : (ofBounded ψ).obj q₀ ≅ U) (e₀ : ⟨m⟩ ⟶ (representationDegree ψ).obj q₀)
  (h₀ : ∀ q, (t.comap (V₀ ⋙ colourPullback (entryValue X B₁ (⟨0⟩ : Labels.{u} 0)))
      (factoredValues X (ofBounded ψ) (representationDegree ψ) V₂ J)).tensor (κ.app (op q₀))
        (κ.app q) = ((V₀ ⋙ colourPullback (entryValue X B₁ (⟨0⟩ : Labels.{u} 0))) ⋙ 𝒦₁).map
          (μ (ofBounded ψ ⋙ D.functor).op (op q₀) q) ≫ κ.app (op q₀ ⊗ q))
  -- labels whose products with the others are of the same kind
  {I : ℕ → (levelRepresentations ψ).FullSubcategory → Prop}
  {P : ObjectProperty (boundedRepresentations ψ).FullSubcategoryᵒᵖ} (h₁ : P (𝟙_ _))
  (h₂ : ∀ {d V} (_ : I d V), ∃ (q : _) (_ : (ofBounded ψ).obj q ≅ V),
    Nonempty (⟨d⟩ ⟶ (representationDegree ψ).obj q) ∧
      ∀ q', P q' → P (op q ⊗ q') ∧ ∃ x : 𝒦₁.obj _ ≅ 𝒦₁.obj _,
        (t.comap (V₀ ⋙ colourPullback (entryValue X B₁ (⟨0⟩ : Labels.{u} 0)))
          (factoredValues X (ofBounded ψ) (representationDegree ψ) V₂ J)).tensor
            (x.hom ≫ κ.app (op q)) (κ.app q') =
          ((V₀ ⋙ colourPullback (entryValue X B₁ (⟨0⟩ : Labels.{u} 0))) ⋙ 𝒦₁).map
            (μ (ofBounded ψ ⋙ D.functor).op (op q) q') ≫ κ.app (op q ⊗ q'))

include hE hR₁ hR₂ hP hP₁ hP₂ ht hV₀ hV₁ hκ i₀ e₀ h₀ h₁ h₂ in
/-- **Comparisons of labels** from maps of the kernels of highest parts. -/
theorem exists_comparedLabels_of_parts : ∃ c : ComparedLabels R₁ R₂ K₁ K₂ V₁ V₂ J
    (fun w p => HasWeight (degreeCocharacter k A) w p.obj) hU,
      c.HasProducts (fun w {_ _} c => c.IsIsoLosing hG hM W w) I := by
  let := DualPairing.braided (V := D.functor ⋙ S) (hV₀.precomp D.functor)
  refine (hV₁.exists_iso (hV₀.precomp D.functor)).elim fun j hj => ?_
  refine (exists_losingLabels (V₁ := D.functor.op ⋙ V₀) (I := I) (P := fun q => P (op q)) hG hM hE
    hR₁ hR₂ hP hP₁ hP₂ l₁ l₂ ht κ hκ hU i₀ e₀ (fun q => ?_) h₁ fun hV => ?_).elim fun c hc =>
      hc.exists_of_iso (fun hf => fun {_} h => IsIsoLosing.precomp hG hM h hf) j
  · exact tensor_comp_of_comap (E := ofBounded ψ) (N := D.functor) (W := V₀)
      (L := colourPullback (entryValue X B₁ (⟨0⟩ : Labels.{u} 0)))
      (G := factoredValues X (ofBounded ψ) (representationDegree ψ) V₂ J) (q := q₀) (q' := q) t
        (h₀ (op q))
  · refine (h₂ hV).imp fun q hV => hV.imp fun j hV => hV.imp_right fun hV q' hq' =>
      (hV (op q') hq').imp_right fun hx => hx.imp fun x hx => ?_
    exact tensor_comp_of_comap (E := ofBounded ψ) (N := D.functor) (W := V₀)
      (L := colourPullback (entryValue X B₁ (⟨0⟩ : Labels.{u} 0)))
      (G := factoredValues X (ofBounded ψ) (representationDegree ψ) V₂ J) (q := q) (q' := q') t hx

end MainEquivalence

end
