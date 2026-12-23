import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelProducts
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelsOfMaps
import Canon.Lemmas.MainEquivalence.HighestParts.DegreeRepresentatives
import Canon.Lemmas.MainEquivalence.HighestParts.TwistedLabels
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LosingTensors

/-!
# Comparisons of labels on the chains that lose their degrees

Let the labels be the graded representations with bounded weights.  Natural maps between the kernels
of the values at the representations in one degree, which are isomorphisms on the chains that lose
this degree, give comparisons of the colours of labels with the same property.

## Main result

* `MainEquivalence.exists_losingLabels`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory HopfAlgebra DerivedGeometry Opposite
  InfinityCat LanglandsStatement LanglandsSpectral LanglandsTheory SatakeTheory FDComod
  SatakeTheory.MainEquivalence SatakeTheory.Tori SatakeTheory.CoarseFunctor Functor.LaxMonoidal
  Functor.OplaxMonoidal LanglandsStatement.HeckeActionOperad SatakeTheory.HeckeKernel
  SatakeTheory.ModuleFibre
open ClassicalLanglands hiding schemePrestack
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (point isStableCategory_qcoh)
open LanglandsTheory.RanTuples (Labels)

namespace MainEquivalence

open SatakeTheory.MainEquivalence.ColourComparison LetterKernels LabelWord

/-- Maps that agree with an isomorphism after isomorphisms. -/
private theorem isIso_map_of_comp {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {A B A' B' : C} {f : A ⟶ B} {j : B ⟶ B'} {i : A ⟶ A'} {g : A' ⟶ B'} (hj : IsIso j)
    (hi : IsIso i) (h : f ≫ j = i ≫ g) (hg : IsIso (F.map g)) : IsIso (F.map f) := by
  have h₁ : IsIso (F.map f ≫ F.map j) := by
    rw [← F.map_comp, h, F.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right (F.map f) (F.map j)

section Degrees

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A] {ψ : A →ₐc[k] AddMonoidAlgebra k ℤ}

/-- **Representations with a representative of degree `w`** have this weight. -/
theorem hasWeight_of_iso {q : (boundedRepresentations ψ).FullSubcategory}
    {V : (levelRepresentations ψ).FullSubcategory} {w : ℕ} (j : (ofBounded ψ).obj q ≅ V)
    (e : ⟨w⟩ ⟶ (representationDegree ψ).obj q) : HasWeight (degreeCocharacter k A) w V.obj := by
  obtain rfl : w = q.obj.1.as := Discrete.eq_of_hom e
  intro v
  have h := SatakeCategory.map_mem_weightSpace (degreeCocharacter k A) j.hom.hom
    (mem_weightSpace.2 (hasWeight_ofDegree (q.obj.1.as : ℤ) q.obj.2 (Hom.toLinearMap j.inv.hom v)))
  have h₁ : Hom.toLinearMap j.hom.hom (Hom.toLinearMap j.inv.hom v) = v :=
    LinearMap.congr_fun (congrArg (fun f => Hom.toLinearMap f.hom) j.inv_hom_id) v
  exact mem_weightSpace.1 (h₁ ▸ h)

end Degrees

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
  {A : Type u} [CommRing A] [HopfAlgebra k A] {ψ : A →ₐc[k] AddMonoidAlgebra k ℤ}
  {V₁ : (levelRepresentations ψ).FullSubcategoryᵒᵖ ⥤ sheafColours B₁}
  {V₂ : (levelRepresentations ψ).FullSubcategoryᵒᵖ ⥤ sheafColours B₂}
  {J : Discrete ℕ ⥤ sheafColours (point k)} {W : FDComod.{u, u} k H₁}

/-- Comparisons of labels are isomorphisms where the maps at their representatives are. -/
private theorem isIsoLosing_of_comp {q : (boundedRepresentations ψ).FullSubcategory}
    {p : (levelRepresentations ψ).FullSubcategory} {w : ℕ} (j : (ofBounded ψ).obj q ≅ p)
    (e : ⟨w⟩ ⟶ (representationDegree ψ).obj q)
    {x : SheafComparison R₁ R₂ K₁ K₂ (n := 0) (pointValue V₁ p)
      (withFactor (J.obj ⟨w⟩) (pointValue V₂ p))}
    {y : 𝒦₁.obj (pointValue V₁ ((ofBounded ψ).obj q)) ⟶ 𝒦₂.obj ((factoredValues X (ofBounded ψ)
      (representationDegree ψ) V₂ J).obj (op q))}
    (hx : kernelMap (isKernelFunctor_kernelSheaves i hG hM 0) l₁ l₂ x ≫
      𝒦₂.map (toFactored X V₂ (representationDegree ψ) J j.hom e) =
        𝒦₁.map ((V₁ ⋙ colourPullback (entryValue X B₁ (⟨0⟩ : Labels.{u} 0))).map j.hom.op) ≫ y)
    (hy : IsIso ((hoPull (deRhamMap (losesDegreeι L id W q.obj.1.as))).map y)) :
    x.IsIsoLosing hG hM W w := by
  obtain rfl : w = q.obj.1.as := Discrete.eq_of_hom e
  have h₁ := isIso_toFactored (X := X) (V := V₂) (J := J) j.hom e
  have h₂ : IsIso ((V₁ ⋙ colourPullback (entryValue X B₁ (⟨0⟩ : Labels.{u} 0))).map j.hom.op) :=
    inferInstance
  have h₃ := isIso_map_of_comp _ (@Functor.map_isIso _ _ _ _ _ _ 𝒦₂ _ h₁)
    (@Functor.map_isIso _ _ _ _ _ _ 𝒦₁ _ h₂) hx hy
  exact fun {_} => isIsoLosing_of_letter hG hM
    ((isIso_hoPull_kernelMap_iff i hG hM l₁ l₂ W q.obj.1.as x).1 h₃)

variable [V₁.Braided] [V₂.Braided] [J.Monoidal] {v : ValueTensor 𝒦₁} {t : v.CrossTensor 𝒦₂}
  (ht : ∀ {A B A' B'} {c : SheafComparison R₁ R₂ K₁ K₂ A B} {c' : SheafComparison R₁ R₂ K₁ K₂ A' B'}
    {d}, ColourComparison.IsProduct c c' d →
    t.tensor (kernelMap (isKernelFunctor_kernelSheaves i hG hM 0) l₁ l₂ c)
      (kernelMap (isKernelFunctor_kernelSheaves i hG hM 0) l₁ l₂ c') =
        kernelMap (isKernelFunctor_kernelSheaves i hG hM 0) l₁ l₂ d)
  (κ : (ofBounded ψ).op ⋙ (V₁ ⋙ colourPullback (entryValue X B₁ (⟨0⟩ : Labels.{u} 0))) ⋙ 𝒦₁ ⟶
      factoredValues X (ofBounded ψ) (representationDegree ψ) V₂ J ⋙ 𝒦₂)
  (hκ : ∀ q, IsIso ((hoPull (deRhamMap (losesDegreeι L id W q.obj.1.as))).map (κ.app (op q))))
  {U : (levelRepresentations ψ).FullSubcategory} {m : ℕ}
  (hU : HasWeight (degreeCocharacter k A) m U.obj) {q₀ : (boundedRepresentations ψ).FullSubcategory}
  (i₀ : (ofBounded ψ).obj q₀ ≅ U) (e₀ : ⟨m⟩ ⟶ (representationDegree ψ).obj q₀)
  (h₀ : ∀ q, t.tensor (κ.app (op q₀)) (κ.app (op q)) ≫
      𝒦₂.map (μ (factoredValues X (ofBounded ψ) (representationDegree ψ) V₂ J) (op q₀) (op q)) =
    𝒦₁.map ((pointProduct V₁ ((ofBounded ψ).obj q₀) ((ofBounded ψ).obj q)).hom ≫
      (V₁ ⋙ colourPullback (entryValue X B₁ (⟨0⟩ : Labels.{u} 0))).map (δ (ofBounded ψ) q₀ q).op) ≫
        κ.app (op (q₀ ⊗ q)))
  -- labels whose products with the others are of the same kind
  {I : ℕ → (levelRepresentations ψ).FullSubcategory → Prop}
  {P : ObjectProperty (boundedRepresentations ψ).FullSubcategory} (h₁ : P (𝟙_ _))
  (h₂ : ∀ {d V} (_ : I d V), ∃ (q : _) (_ : (ofBounded ψ).obj q ≅ V),
    Nonempty (⟨d⟩ ⟶ (representationDegree ψ).obj q) ∧
      ∀ q', P q' → P (q ⊗ q') ∧ ∃ x : 𝒦₁.obj _ ≅ 𝒦₁.obj _,
        t.tensor (x.hom ≫ κ.app (op q)) (κ.app (op q')) ≫ 𝒦₂.map
            (μ (factoredValues X (ofBounded ψ) (representationDegree ψ) V₂ J) (op q) (op q')) =
          𝒦₁.map ((pointProduct V₁ ((ofBounded ψ).obj q) ((ofBounded ψ).obj q')).hom ≫
            (V₁ ⋙ colourPullback (entryValue X B₁ (⟨0⟩ : Labels.{u} 0))).map
              (δ (ofBounded ψ) q q').op) ≫ κ.app (op (q ⊗ q')))

include hE hR₁ hR₂ hP hP₁ hP₂ ht hκ i₀ e₀ h₀ h₁ h₂ in
/-- **Comparisons of labels on the chains that lose their degrees**, from those of
representatives. -/
theorem exists_losingLabels : ∃ c : ComparedLabels R₁ R₂ K₁ K₂ V₁ V₂ J
    (fun w p => HasWeight (degreeCocharacter k A) w p.obj) hU,
      c.HasProducts (fun w {_ _} c => c.IsIsoLosing hG hM W w) I := by
  obtain ⟨c, hc⟩ := exists_comparedLabels_of_maps (𝒢 := fun w p =>
    HasWeight (degreeCocharacter k A) w p.obj) hE hR₁ hR₂ hP hP₁ hP₂
      (isKernelFunctor_kernelSheaves i hG hM 0) l₁ l₂ ht exists_ofBounded_iso exists_ofBounded_map κ
        hU i₀ e₀ h₀
  refine ⟨c, fun {w p} h => ?_, fun w p => ∃ (q : _) (_ : (ofBounded ψ).obj q ≅ p),
    Nonempty (⟨w⟩ ⟶ (representationDegree ψ).obj q) ∧ P q, ⟨𝟙_ _,
      (Functor.Monoidal.εIso (ofBounded ψ)).symm, ⟨ε (representationDegree ψ)⟩, h₁⟩, ?_⟩
  · exact (exists_ofBounded_iso h).elim fun q hq => hq.elim fun j he => he.elim fun e =>
      isIsoLosing_of_comp hG hM l₁ l₂ j e (hc h j.hom e) (hκ q)
  · intro d w V p hV h h'
    refine (h₂ hV).elim fun q hV => hV.elim fun j hV => hV.1.elim fun e => ?_
    refine h'.elim fun q' h' => h'.elim fun j' h' => h'.1.elim fun e' => ?_
    have h₃ := hV.2 q' h'.2
    let j'' : (ofBounded ψ).obj (q ⊗ q') ≅ V ⊗ p :=
      (Functor.Monoidal.μIso (ofBounded ψ) q q').symm ≪≫ (j ⊗ᵢ j')
    let e'' : ⟨w + d⟩ ⟶ (representationDegree ψ).obj (q ⊗ q') :=
      Discrete.eqToHom (add_comm w d) ≫ (e ⊗ₘ e') ≫ μ (representationDegree ψ) q q'
    refine ⟨⟨q ⊗ q', j'', ⟨e''⟩, h₃.1⟩, hasWeight_of_iso j'' e'', h₃.2.elim fun x hx => ?_⟩
    refine (exists_multiplies (𝒢 := fun w p => HasWeight (degreeCocharacter k A) w p.obj) hE hR₁ hR₂
      hP hP₁ hP₂ (isKernelFunctor_kernelSheaves i hG hM 0) l₁ l₂ ht κ hc j e j' e' h
        (hasWeight_of_iso j'' e'') hx).imp fun x' hx' => ⟨?_, hx'.1⟩
    refine isIsoLosing_of_comp hG hM l₁ l₂ j e hx'.2 ?_
    have := hκ q
    rw [Functor.map_comp]
    infer_instance

end MainEquivalence

end
