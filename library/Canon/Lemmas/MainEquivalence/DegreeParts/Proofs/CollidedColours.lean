import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.SeparatedLabels
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ChainSheafClasses
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColourValues
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SatakeLines
import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.TupleCrystals
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.RepresentationJoins

/-!
# Colours whose points collide

A sheaf near tuples of points gives a Hecke colour.  Let its restriction to the tuples whose points
agree along a map of labels, and are distinct otherwise, be a product of sheaves near one point.
Then the colour has values along this map: the images of these sheaves.  If they are given by
representations, the values are the kernels of the representations.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `MainEquivalence.exists_separateLabels_values`: representations over the colours.
* `MainEquivalence.hasValuesAlong_of_prod`: the values of the image of a sheaf.
* `MainEquivalence.hasValuesAlong_of_representations`: its values are kernels of representations.
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsStatement LanglandsTheory AlgebraicGeometry ClassicalLanglands SatakeTheory SatakeTheory.Tori
  SatakeTheory.OneLabel SatakeTheory.LocalHecke SatakeTheory.MainEquivalence
open LanglandsTheory.RanTuples (Labels)
open LanglandsTheory.UnitAssociative (steps)
open LanglandsStatement.FactorisationOperation (identity)
open SSet.Truncated (HomotopyCategory)
open DerivedGeometry.ClassicalPrestack (deRhamMap)

noncomputable section

namespace MainEquivalence

section Representations

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

private theorem exists_arrow_of_carries {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z}
    {F : (Δ[0] : SSet.{u + 1}) ⟶ fibre (representationFamily.proj X W) (nerveEquiv.symm Y)}
    {G : (Δ[0] : SSet.{u + 1}) ⟶ fibre (representationFamily.proj X W) (nerveEquiv.symm Z)}
    (h : Carries (representationFamily.proj X W) f F G) {l : (Δ[0] : SSet.{u + 1}) _⦋0⦌} {x y}
    (hx : F.app _ l = x) (hy : G.app _ l = y) :
    ∃ φ : HomotopyCategory.mk (V := (truncation 2).obj (representationFamily X W)) x.1 ⟶
      HomotopyCategory.mk y.1,
        (indexFunctor (representationFamily.proj X W)).IsStronglyCocartesian f φ := by
  subst hx hy
  have := (LanglandsSpectral.isCoCartesianFibration_representationFamily X W).1
  have := quasicategory_of_innerFibration (representationFamily.proj X W)
  exact h.exists_isStronglyCocartesian l

private theorem const_comp_app {A B : SSet.{u + 1}} (F : A ⟶ B) (a : A _⦋0⦌)
    (l : (Δ[0] : SSet.{u + 1}) _⦋0⦌) : (SSet.const a ≫ F).app _ l = F.app _ a :=
  congrArg (F.app (op ⦋0⦌)) (InfinityCat.const_app_vertex a l)

variable [IsSmoothProjectiveCurve X.hom] {n r : ℕ} {q : Fin (n + 1) → Fin (r + 1)}

/-- **Values at distinct points**: if a sheaf near tuples, restricted to those whose points agree
along `q` and are distinct otherwise, is a product of sheaves near one point, so is its object over
the colour. -/
theorem exists_separateLabels_values (hq : Function.Surjective q)
    {N : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌}
    {V : Fin (r + 1) → (QCoh (spreadPrestack X W (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (h : pullbackClass (distinctSpreadInclusion X W _ ≫ spreadDiagonal X W
        fun i : Labels.{u} n => (⟨q i.down⟩ : Labels.{u} r)) (sheafClass N) =
      ∏ j, pullbackClass (distinctSpreadInclusion X W _ ≫ spreadDiagonal X W
        fun _ : Labels.{u} 0 => (⟨j⟩ : Labels.{u} r)) (sheafClass (V j))) :
    ∃ (x y : ((truncation 2).obj (representationFamily X W)).HomotopyCategory)
      (θ : representationObject ((fromSpreadSheaves X W n).app _ N) ⟶ y) (θ' : x ⟶ y),
      (indexFunctor (representationFamily.proj X W)).IsStronglyCocartesian
          (identifyLabels q hq ≫ separateLabels r) θ ∧
        (indexFunctor (representationFamily.proj X W)).IsStronglyCocartesian (separateSteps r) θ' ∧
        ∀ j, ∃ χ : x ⟶ representationObject ((fromSpreadSheaves X W 0).app _ (V j)),
          (indexFunctor (representationFamily.proj X W)).IsStronglyCocartesian
            (SatakeTheory.positionMap (steps (r + 1)) j) χ := by
  have := LanglandsSpectral.quasicategory_moduleBase k
  let φ : Labels.{u} n → Labels.{u} r := fun i => ⟨q i.down⟩
  let N₁ := (underlyingPullback (spreadDiagonal X W φ)).app _ N
  obtain ⟨M, hM⟩ := exists_sheafClass_eq (∏ j, pullbackClass (spreadDiagonal X W
    fun _ : Labels.{u} 0 => (⟨j⟩ : Labels.{u} r)) (sheafClass (V j)))
  obtain ⟨y, θ, θ', hθ, hθ'⟩ := exists_separateLabels_of_distinct (N := N₁) (N' := M) (by
    rw [hM, map_prod, ← pullbackClass_sheafClass, pullbackClass_pullbackClass]
    exact h.trans (Finset.prod_congr rfl fun j _ => (pullbackClass_pullbackClass _ _ _).symm))
  obtain ⟨w, hw⟩ := exists_heckeColours (X := X) (W := W) (K := Δ[0]) (Y := steps (r + 1))
    (J := fun _ => Labels.{u} 0) (fun _ _ _ => trivial) (fun _ => rfl)
    (fun _ => Equiv.ulift.symm) fun i => SSet.const (V i)
  let l : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)
  have hj : Carries (representationFamily.proj X W) (joinSteps r (Equiv.refl _)) w
      (SSet.const M ≫ fromSpreadSheaves X W r) := by
    refine hw (φ := fun i _ => (⟨i⟩ : Labels.{u} r)) (fun i h j => rfl) (i₀ := id) strictMono_id
      (fun a => ⟨fun _ => ⟨a, rfl⟩, fun _ => rfl⟩) ?_
    simp only [SSet.const_comp]
    exact isTensorOfSheaves_of_prod (hM.trans (Finset.prod_congr rfl fun i _ =>
      pullbackClass_sheafClass _ _))
  obtain ⟨α, hα⟩ := exists_arrow_of_carries hj (l := l) rfl (const_comp_app _ _ _)
  obtain ⟨β, hβ⟩ := exists_arrow_of_carries (carries_spreadDiagonal (X := X) (W := W)
    (f := identifyLabels q hq) rfl (φ := φ) (fun _ => rfl) (V := SSet.const N) (N := SSet.const N₁)
      ((congrArg (AreNaturallyEquivalent · (SSet.const N₁)) (SSet.const_comp _ _)).mpr
        (areNaturallyEquivalent_refl _))) (l := l) (const_comp_app _ _ _) (const_comp_app _ _ _)
  refine ⟨_, y, β ≫ θ, α ≫ θ', isStronglyCocartesian_comp hβ hθ rfl,
    isStronglyCocartesian_comp hα hθ' rfl, fun i => ?_⟩
  have hi : Carries (representationFamily.proj X W) (SatakeTheory.positionMap (steps (r + 1)) i) w
      (SSet.const (V i) ≫ fromSpreadSheaves X W 0) := by
    refine hw (φ := fun _ => id) (fun a h j => ?_) (i₀ := fun _ : Fin 1 => i)
      (Subsingleton.strictMono _) (fun a => ?_) ?_
    · exact Subsingleton.elim (α := ULift (Fin 1)) _ _
    · exact ⟨fun h => ⟨0, (eq_of_positionIndex h).symm⟩, fun ⟨_, h⟩ => h ▸ positionIndex_self _ _⟩
    · simp only [SSet.const_comp, spreadDiagonal_id, Prestack.underlyingPullback_id]
      exact isTensorOfSheaves_one (areNaturallyEquivalent_refl _)
  exact exists_arrow_of_carries hi rfl (const_comp_app _ _ _)

end Representations

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [InnerFibration (automorphicFamily.proj k H X)]
  (hA : IsCoCartesianFibration (automorphicFamily.proj k H X)) {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S) {n r : ℕ} {q : Fin (n + 1) → Fin (r + 1)}

include hA in
/-- **The values of the image of a sheaf** where points agree along `q` are the images of the
sheaves near one point whose product the sheaf is there. -/
theorem hasValuesAlong_of_prod (hq : Function.Surjective q)
    {N : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌}
    {V : Fin (r + 1) → (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (h : pullbackClass (distinctSpreadInclusion X BG _ ≫ spreadDiagonal X BG
        fun i : Labels.{u} n => (⟨q i.down⟩ : Labels.{u} r)) (sheafClass N) =
      ∏ j, pullbackClass (distinctSpreadInclusion X BG _ ≫ spreadDiagonal X BG
        fun _ : Labels.{u} 0 => (⟨j⟩ : Labels.{u} r)) (sheafClass (V j))) :
    HasValuesAlong hL (S.app _ ((fromSpreadSheaves X BG n).app _ N).1) hq
      fun j => pullbackClass (chainsIso hL (identity (heckeColour.{u} 0))).hom
        (valueClass hL hS (V j)) := by
  have hq' := LanglandsSpectral.isCoCartesianFibration_representationFamily X BG
  have := LanglandsSpectral.quasicategory_moduleBase k
  have := hq'.1
  have : Quasicategory (representationFamily X BG) :=
    quasicategory_of_innerFibration (representationFamily.proj X BG)
  have : Quasicategory (automorphicFamily k H X : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  obtain ⟨x, y, θ, θ', hθ, hθ', h⟩ := exists_separateLabels_values hq h
  have hk := keepsAt_of_preservesValuesAndColimits hq' hA hS
  refine ⟨_, _, _, _, hk _ _ _ hθ, hk _ _ _ hθ', fun j => ?_⟩
  obtain ⟨χ, hχ⟩ := h j
  exact ⟨_, _, twistedIndex_value hS _, hk _ _ _ hχ, rfl⟩

variable {A : Type u} [CommRing A] [HopfAlgebra k A] {η : classifyingPoints k A ⟶ BG.obj}

/-- **The value at a representation** has the class of its kernel. -/
theorem pullbackClass_valueClass {U : FDComod.{u, u} k A}
    {l : SheafClasses (LanglandsStatement.schemeDeRham X)}
    {J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))} (hJ : IsKernelUpTo hL η S U l J)
    {V : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hV : IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule U)
      ((fromSpreadSheaves X BG 0).app _ V).1) :
    pullbackClass (chainsIso hL (identity (heckeColour.{u} 0))).hom (valueClass hL hS V) =
      pullbackClass (deRhamMap (stepPoint hL)) l * sheafClass J.as.as := by
  let v := (fromSpreadSheaves X BG 0).app _ V
  obtain ⟨v₀, hv₀, h⟩ := exists_labelsSection (n := 0) ((fibreMap S hS.choose _).app _ v)
  have h' : (S.app _ v.1).1 = ⟨_, v₀, hv₀⟩ := h
  have hi := twistedIndex_value hS v
  exact (sheafClass_stepCrystals hL ⟨_, hi⟩).symm.trans
    ((sheafClass_discSheaf hL hv₀ h' hi).symm.trans (hJ _ hV v₀ hv₀ h'))

include hA hS in
/-- **The values of a colour whose points collide** are kernels of representations, if its sheaf is
a product of representations there. -/
theorem hasValuesAlong_of_representations (hq : Function.Surjective q)
    {N : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌}
    {U : Fin (r + 1) → FDComod.{u, u} k A} {c : Fin (r + 1) → SheafClasses BG}
    (hc : ∀ j, IsRepresentationClass η (degreeZero (U j)) (c j))
    (h : pullbackClass (distinctSpreadInclusion X BG _ ≫ spreadDiagonal X BG
        fun i : Labels.{u} n => (⟨q i.down⟩ : Labels.{u} r)) (sheafClass N) =
      ∏ j, pullbackClass (distinctSpreadInclusion X BG (Labels.{u} r) ≫ entryValue X BG ⟨j⟩) (c j))
    {l : Fin (r + 1) → SheafClasses (LanglandsStatement.schemeDeRham X)}
    {J : Fin (r + 1) → HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))}
    (hJ : ∀ j, IsKernelUpTo hL η S (U j) (l j) (J j)) :
    HasValuesAlong hL (S.app _ ((fromSpreadSheaves X BG n).app _ N).1) hq
      fun j => pullbackClass (deRhamMap (stepPoint hL)) (l j) * sheafClass (J j).as.as := by
  choose V hV using fun j => (exists_sheafClass_eq (pullbackClass (entryValue X BG ⟨0⟩) (c j)) :
    ∃ V : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌, _)
  have hV' (j) : pullbackClass (distinctSpreadInclusion X BG _ ≫ spreadDiagonal X BG
      fun _ : Labels.{u} 0 => (⟨j⟩ : Labels.{u} r)) (sheafClass (V j)) =
        pullbackClass (distinctSpreadInclusion X BG _ ≫ entryValue X BG ⟨j⟩) (c j) := by
    rw [hV, pullbackClass_pullbackClass, Category.assoc, spreadDiagonal_entryValue]
  have h' := hasValuesAlong_of_prod hL hA hS hq (V := V)
    (h.trans (Finset.prod_congr rfl fun j _ => (hV' j).symm))
  have e (j) := pullbackClass_valueClass hL hS (hJ j)
    (isGivenByRepresentation_ofComodule (hc j) (hV j))
  exact (congrArg (HasValuesAlong hL _ hq) (funext e)).mp h'

end MainEquivalence

end
