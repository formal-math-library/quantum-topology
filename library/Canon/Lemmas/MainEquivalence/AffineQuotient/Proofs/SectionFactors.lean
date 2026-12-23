import Canon.Lemmas.MainEquivalence.AffineQuotient.DualSections
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.Functions
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.RepresentationSections
import Canon.Lemmas.MainEquivalence.ParabolicComodules.FactoredFunctions

/-!
# Sections on an affine quotient

Let `Y` be the classifying stack of a group with functions `B`, and `f : Z ⟶ Y` the quotient of the
group by a subgroup with functions `A`.  Sections over `Z` of the sheaf of a representation are
given by maps from its dual to the functions on the quotient, hence by fixed vectors.  If each fixed
vector of `U` is the image of each fixed vector of `V` that is not zero, then sections of the sheaf
of `U` factor through each section of that of `V` that is not zero.

## Main results

* `MainEquivalence.exists_dual_representationClass`: duals of sheaves of representations.
* `MainEquivalence.IsAffineQuotient.exists_map_comp_eq`: maps to the structure sheaf.
* `MainEquivalence.IsAffineQuotient.exists_comp_map_eq`: sections.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory
  SatakeTheory.CoarseFunctor SatakeTheory.DerivedFoundations HopfAlgebra FDComod
open scoped TensorProduct

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {B : Type u} [CommRing B] [HopfAlgebra k B]
  [Algebra.FiniteType k B] {Y : Prestack k} {θ : classifyingPoints k B ⟶ Y.obj}
  (hθ : IsClassifyingStack k B θ)

include hθ

omit [Algebra.FiniteType k B] in
/-- The dual of the sheaf of a representation is that of a dual representation. -/
theorem exists_dual_representationClass {V : FDComod.{u, u} k B} {O O' : ColoursQCoh hm Y}
    [ExactPairing O O'] (hO : IsRepresentationClass θ (degreeZero V) (toSkeleton O)) :
    ∃ V' : FDComod.{u, u} k B, Nonempty (ExactPairing V V') ∧
      IsRepresentationClass θ (degreeZero V') (toSkeleton O') := by
  obtain ⟨V', p, hV⟩ := exists_exactPairing_of_isRepresentationClass hθ V
  obtain ⟨x, hx, -⟩ := exists_isRepresentationClass hθ
  obtain ⟨E, hE⟩ : ∃ E : ColoursQCoh hm Y, toSkeleton E = x (degreeZero V') := Quotient.exists_rep _
  obtain ⟨q⟩ := hV (x := O) (x' := E) hO (hE ▸ hx _)
  refine ⟨V', p, ?_⟩
  rw [show toSkeleton O' = toSkeleton E from CategoryTheory.toSkeleton_eq_toSkeleton_iff.2
    ⟨rightDualIso ‹ExactPairing O O'› q⟩, hE]
  exact hx _

omit [Algebra.FiniteType k B] in
/-- Sheaves of representations have duals. -/
theorem exists_exactPairing_sheaf {V : FDComod.{u, u} k B} {O : ColoursQCoh hm Y}
    (hO : IsRepresentationClass θ (degreeZero V) (toSkeleton O)) :
    ∃ O' : ColoursQCoh hm Y, Nonempty (ExactPairing O O') := by
  obtain ⟨V', -, hV⟩ := exists_exactPairing_of_isRepresentationClass hθ V
  obtain ⟨x, hx, -⟩ := exists_isRepresentationClass hθ
  obtain ⟨E, hE⟩ : ∃ E : ColoursQCoh hm Y, toSkeleton E = x (degreeZero V') := Quotient.exists_rep _
  exact ⟨E, hV (x := O) (x' := E) hO (hE ▸ hx _)⟩

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftPullback
  isTriangulated_pullbackColourMap

section Functions

variable {A : Type u} [CommRing A] [HopfAlgebra k A] {π : B →ₐc[k] A} {V U : FDComod.{u, u} k B}
  (h : ∀ (v : V) (w : U), v ≠ 0 →
    (π : B →ₐ[k] A).toLinearMap.lTensor V (V.coact v) = v ⊗ₜ 1 →
      (π : B →ₐ[k] A).toLinearMap.lTensor U (U.coact w) = w ⊗ₜ 1 →
        ∃ i : V ⟶ U, FDComod.Hom.toLinearMap i v = w)
  {O O' E E' : ColoursQCoh hm Y} [ExactPairing O O'] [ExactPairing E E']
  (hO : IsRepresentationClass θ (degreeZero V) (toSkeleton O))
  (hE : IsRepresentationClass θ (degreeZero U) (toSkeleton E))

include h hO hE

/-- **Maps to the sheaf of the functions on a quotient** factor as the fixed vectors do. -/
theorem exists_comp_eq_functionSheaf {F : ColoursQCoh hm Y} (hF : IsRepresentationClass θ
    (inDegreeZero (functionComodule (invariantCoaction π))) (toSkeleton F)) {u : O' ⟶ F}
    (hu : u ≠ 0) (t : E' ⟶ F) : ∃ i : E' ⟶ O', i ≫ u = t := by
  obtain ⟨Ψ, _, _, -, hcop, hclass⟩ := exists_representationColours (hm := hm) hθ
  have : Ψ.Additive := additive_of_preservesCoproducts.{u}
  obtain ⟨V', ⟨p⟩, hV⟩ := exists_dual_representationClass (O' := O') hθ hO
  obtain ⟨U', ⟨q⟩, hU⟩ := exists_dual_representationClass (O' := E') hθ hE
  obtain ⟨a⟩ := hclass V'.toComod O' hV
  obtain ⟨b⟩ := hclass U'.toComod E' hU
  obtain ⟨c⟩ := hclass _ F hF
  obtain ⟨ψ, hψ⟩ := Ψ.map_surjective (a.hom ≫ u ≫ c.inv)
  obtain ⟨φ, hφ⟩ := Ψ.map_surjective (b.hom ≫ t ≫ c.inv)
  have hψ' : ψ ≠ 0 := fun h₀ => hu (by
    rw [h₀, Ψ.map_zero] at hψ
    simpa using congr(a.inv ≫ $hψ ≫ c.hom).symm)
  obtain ⟨τ, hτ⟩ := exists_comp_eq_of_fixedVectors h p q hψ' φ
  refine ⟨b.inv ≫ Ψ.map τ ≫ a.hom, ?_⟩
  have h₁ := congrArg Ψ.map hτ
  rw [Ψ.map_comp, hψ, hφ] at h₁
  simpa using congr(b.inv ≫ $h₁ ≫ c.hom)

variable {Z : Prestack k}
  {ζ : (ClassicalPrestack.quotient (affineAction (invariantCoaction π))).animatedPoints ⟶ Z.obj}
  {f : Z ⟶ Y} (hf : IsAffineQuotient θ (invariantCoaction π) ζ f)

include hf

/-- **Maps to the structure sheaf of an affine quotient** factor as the fixed vectors do. -/
theorem IsAffineQuotient.exists_map_comp_eq {w : (pullbackColourMap hm f).obj O' ⟶ 𝟙_ _}
    (hw : w ≠ 0) (s : (pullbackColourMap hm f).obj E' ⟶ 𝟙_ _) :
    ∃ i : E' ⟶ O', (pullbackColourMap hm f).map i ≫ w = s := by
  obtain ⟨x, hx, -⟩ := exists_isRepresentationClass hθ
  obtain ⟨M, hM⟩ := exists_sheafClass_eq (x (inDegreeZero (functionComodule (invariantCoaction π))))
  obtain ⟨F, hF⟩ : ∃ F : ColoursQCoh hm Y, toSkeleton F = sheafClass M := Quotient.exists_rep _
  obtain ⟨α, hα⟩ := exists_couniversal_colours f (hf.exists_functions hθ (hM ▸ hx _)) hF
  obtain ⟨u, rfl⟩ := (hα _).2 w
  obtain ⟨t, rfl⟩ := (hα _).2 s
  obtain ⟨i, rfl⟩ := exists_comp_eq_functionSheaf hθ h hO hE (hF ▸ hM ▸ hx _)
    (u := u) (fun hu => hw (by simp [hu])) t
  exact ⟨i, by simp⟩

omit [ExactPairing O O'] [ExactPairing E E'] in
/-- **Sections on an affine quotient factor as the fixed vectors do.** -/
theorem IsAffineQuotient.exists_comp_map_eq {κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj O}
    (hκ : κ ≠ 0) (s : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj E) :
    ∃ i : O ⟶ E, κ ≫ (pullbackColourMap hm f).map i = s := by
  let P := pullbackColourMap hm f
  obtain ⟨O', ⟨_⟩⟩ := exists_exactPairing_sheaf hθ hO
  obtain ⟨E', ⟨_⟩⟩ := exists_exactPairing_sheaf hθ hE
  let _ := Functor.Monoidal.mapExactPairing P O O'
  let _ := Functor.Monoidal.mapExactPairing P E E'
  obtain ⟨w, rfl⟩ := (sectionEquiv (P.obj O) (P.obj O')).surjective κ
  obtain ⟨t, rfl⟩ := (sectionEquiv (P.obj E) (P.obj E')).surjective s
  obtain ⟨θ, rfl⟩ := hf.exists_map_comp_eq hθ h hO hE (sectionEquiv_ne_zero.1 hκ) t
  obtain ⟨i, hi⟩ := Functor.Monoidal.exists_sectionEquiv_map_comp P (O := O) (E := E) θ
  exact ⟨i, (hi w).symm⟩

end Functions

end MainEquivalence
